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

/-- `lvl` writes a level. -/
def ELeaf.show (lvl : ELvl → SLvl) : ELeaf → CoreExpr
  | .empty => .empty | .unit => .unit | .bool => .bool | .nat => .nat | .s1 => .s1
  | .u l => .u (lvl l)
  | .cEmpty l => .cEmpty (lvl l)
  | .cUnit l => .cUnit (lvl l)
  | .cBool l => .cBool (lvl l)
  | .cNat l => .cNat (lvl l)
  | .cS1 l => .cS1 (lvl l)
  | .cU l j => .cU (lvl l) (lvl j)
  | .tt => .tt | .true => .true | .false => .false | .zero => .zero
  | .natLit k => .natLit k
  | .nil => .nil | .base => .base | .north => .north | .south => .south | .abort => .abort
  | .gvar none nm ls => .var nm (ls.map lvl)
  | .gvar (some m) nm ls => .qvar m nm (ls.map lvl)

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

Unused since core has numbers (`ETm.toCore` below); step 3 of ADR-31 removes it.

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

/-! ### Names for readers

Core has numbers for variables, and each binder keeps the author's name. A reader sees names, so a binder
whose name would be read as another variable gets a new one here. -/

/-- `x`, or a new name such as `x1` if a reader could take one variable for another: under the binder `x`,
    a variable of the same name outside it (`scope`) is used, or a declaration of that name is (`isDecl`),
    or the binder is `_` and is itself used. `used k` says whether the variable `k` is used under it. -/
def showName (wild : Name) (scope : List Name) (x : Name) (used : Nat → Bool) (isDecl : Name → Bool) : Name :=
  if (nameEq x wildcardName && used 0) || (scope.zipIdx.any fun p => nameEq p.1 x && used (p.2 + 1)) || isDecl x then
    let base := if nameEq x wildcardName then wild else x
    let rec go : Nat → Nat → Name
      | 0, k => base ++ natToChars k
      | fuel + 1, k => let y := base ++ natToChars k; if memName y scope || isDecl y then go fuel (k + 1) else y
    go 1000 1
  else x

/-- The name to show for a term binder. `body` is under it and `k` binders inside it. -/
def showVar (scope : List Name) (x : Name) (body : ETm) (k : Nat) : Name :=
  showName ['x'] scope x (fun j => body.countVar (j + k) != 0)
    fun y => body.anyLeaf fun | .gvar none g _ => nameEq g y | _ => false

/-- The name to show for a dimension binder. A term uses a dimension if `0` and `1` for it differ. -/
def showDim (scope : List Name) (i : Name) (bodies : List ETm) : Name :=
  showName ['i'] scope i (fun j => bodies.any fun b => !(b.dsubst1 j .zero).beq (b.dsubst1 j .one)) fun _ => false

/-- `t` with names, under binders that are shown as `dNames` and `tNames`. `lvl` writes a level. A
    metavariable is shown as `?_<id>`. -/
def ETm.show (lvl : ELvl → SLvl) (dNames tNames : List Name) : ETm → CoreExpr
  | .leaf l => l.show lvl
  | .unOp op a => eunOpToCoreExpr op (a.show lvl dNames tNames)
  | .binOp op a b => ebinOpToCoreExpr op (a.show lvl dNames tNames) (b.show lvl dNames tNames)
  | .lvar idx => .var (tNames.getD idx ['_', 'v'])
  | .loop r => .loop (edimToSDim dNames r)
  | .merid a r => .merid (a.show lvl dNames tNames) (edimToSDim dNames r)
  | .squash x y r => .squash (x.show lvl dNames tNames) (y.show lvl dNames tNames) (edimToSDim dNames r)
  | .pi _ x A B =>
      let x := showVar tNames x B 0
      .pi x (A.show lvl dNames tNames) (B.show lvl dNames (x :: tNames))
  | .sigma x A B =>
      let x := showVar tNames x B 0
      .sigma x (A.show lvl dNames tNames) (B.show lvl dNames (x :: tNames))
  | .pathP i A a0 a1 =>
      let i := showDim dNames i [A]
      .pathP i (A.show lvl (i :: dNames) tNames) (a0.show lvl dNames tNames) (a1.show lvl dNames tNames)
  | .cPi x a b =>
      let x := showVar tNames x b 0
      .cPi x (a.show lvl dNames tNames) (b.show lvl dNames (x :: tNames))
  | .cSigma x a b =>
      let x := showVar tNames x b 0
      .cSigma x (a.show lvl dNames tNames) (b.show lvl dNames (x :: tNames))
  | .cPathP i a a0 a1 =>
      let i := showDim dNames i [a]
      .cPathP i (a.show lvl (i :: dNames) tNames) (a0.show lvl dNames tNames) (a1.show lvl dNames tNames)
  | .id A a0 a1 => .id (A.show lvl dNames tNames) (a0.show lvl dNames tNames) (a1.show lvl dNames tNames)
  | .cId a a0 a1 => .cId (a.show lvl dNames tNames) (a0.show lvl dNames tNames) (a1.show lvl dNames tNames)
  | .idIn φ p => .idIn (ecofToSCof dNames φ) (p.show lvl dNames tNames)
  | .quot A x y R =>
      let x := showVar tNames x R 1; let y := showVar (x :: tNames) y R 0
      .quot (A.show lvl dNames tNames) x y (R.show lvl dNames (y :: x :: tNames))
  | .cQuot a x y r =>
      let x := showVar tNames x r 1; let y := showVar (x :: tNames) y r 0
      .cQuot (a.show lvl dNames tNames) x y (r.show lvl dNames (y :: x :: tNames))
  | .quotEq a0 a1 rel r =>
      .quotEq (a0.show lvl dNames tNames) (a1.show lvl dNames tNames) (rel.show lvl dNames tNames) (edimToSDim dNames r)
  | .quotTrunc x y p q r s =>
      .quotTrunc (x.show lvl dNames tNames) (y.show lvl dNames tNames) (p.show lvl dNames tNames) (q.show lvl dNames tNames)
        (edimToSDim dNames r) (edimToSDim dNames s)
  | .pushout A B C f g =>
      .pushout (A.show lvl dNames tNames) (B.show lvl dNames tNames) (C.show lvl dNames tNames)
        (f.show lvl dNames tNames) (g.show lvl dNames tNames)
  | .cPushout a b c f g =>
      .cPushout (a.show lvl dNames tNames) (b.show lvl dNames tNames) (c.show lvl dNames tNames)
        (f.show lvl dNames tNames) (g.show lvl dNames tNames)
  | .glueP f g c r =>
      .glueP (f.show lvl dNames tNames) (g.show lvl dNames tNames) (c.show lvl dNames tNames) (edimToSDim dNames r)
  | .lam x A b =>
      let x := showVar tNames x b 0
      .lam x (A.show lvl dNames tNames) (b.show lvl dNames (x :: tNames))
  | .plam i b =>
      let i := showDim dNames i [b]
      .plam i (b.show lvl (i :: dNames) tNames)
  | .papp p r => .papp (p.show lvl dNames tNames) (edimToSDim dNames r)
  | .split φ a ψ b => .split (ecofToSCof dNames φ) (a.show lvl dNames tNames) (ecofToSCof dNames ψ) (b.show lvl dNames tNames)
  | .glue φ T e B => .glue (ecofToSCof dNames φ) (T.show lvl dNames tNames) (e.show lvl dNames tNames) (B.show lvl dNames tNames)
  | .cGlue φ a e b => .cGlue (ecofToSCof dNames φ) (a.show lvl dNames tNames) (e.show lvl dNames tNames) (b.show lvl dNames tNames)
  | .glueTm φ T e u B a =>
      .glueTm (ecofToSCof dNames φ) (T.show lvl dNames tNames) (e.show lvl dNames tNames)
        (u.show lvl dNames tNames) (B.show lvl dNames tNames) (a.show lvl dNames tNames)
  | .unglue φ e B g => .unglue (ecofToSCof dNames φ) (e.show lvl dNames tNames) (B.show lvl dNames tNames) (g.show lvl dNames tNames)
  | .com i A r r' φ j u b =>
      let i := showDim dNames i [A]; let j := showDim dNames j [u]
      .com i (A.show lvl (i :: dNames) tNames) (edimToSDim dNames r) (edimToSDim dNames r')
        (ecofToSCof dNames φ) j (u.show lvl (j :: dNames) tNames) (b.show lvl dNames tNames)
  | .fhcom A r r' φ j u b =>
      let j := showDim dNames j [u]
      .fhcom (A.show lvl dNames tNames) (edimToSDim dNames r) (edimToSDim dNames r')
        (ecofToSCof dNames φ) j (u.show lvl (j :: dNames) tNames) (b.show lvl dNames tNames)
  | .coe i A r r' b =>
      let i := showDim dNames i [A]
      .coe i (A.show lvl (i :: dNames) tNames) (edimToSDim dNames r) (edimToSDim dNames r') (b.show lvl dNames tNames)
  | .coeSusp i A r r' b =>
      let i := showDim dNames i [A]
      .coeSusp i (A.show lvl (i :: dNames) tNames) (edimToSDim dNames r) (edimToSDim dNames r') (b.show lvl dNames tNames)
  | .coeTrunc i A r r' b =>
      let i := showDim dNames i [A]
      .coeTrunc i (A.show lvl (i :: dNames) tNames) (edimToSDim dNames r) (edimToSDim dNames r') (b.show lvl dNames tNames)
  | .coeId i A a0 a1 r r' b =>
      let i := showDim dNames i [A, a0, a1]
      .coeId i (A.show lvl (i :: dNames) tNames) (a0.show lvl (i :: dNames) tNames) (a1.show lvl (i :: dNames) tNames)
        (edimToSDim dNames r) (edimToSDim dNames r') (b.show lvl dNames tNames)
  | .coeQuot i A x y R r r' b =>
      let i := showDim dNames i [A, R]; let x := showVar tNames x R 1
      let y := showVar (x :: tNames) y R 0
      .coeQuot i (A.show lvl (i :: dNames) tNames) x y (R.show lvl (i :: dNames) (y :: x :: tNames))
        (edimToSDim dNames r) (edimToSDim dNames r') (b.show lvl dNames tNames)
  | .coePushout i A B C f g r r' b =>
      let i := showDim dNames i [A, B, C, f, g]
      .coePushout i (A.show lvl (i :: dNames) tNames) (B.show lvl (i :: dNames) tNames) (C.show lvl (i :: dNames) tNames)
        (f.show lvl (i :: dNames) tNames) (g.show lvl (i :: dNames) tNames)
        (edimToSDim dNames r) (edimToSDim dNames r') (b.show lvl dNames tNames)
  | .hcom A r r' φ j u b =>
      let j := showDim dNames j [u]
      .hcom (A.show lvl dNames tNames) (edimToSDim dNames r) (edimToSDim dNames r')
        (ecofToSCof dNames φ) j (u.show lvl (j :: dNames) tNames) (b.show lvl dNames tNames)
  | .emptyRec x C u =>
      let x := showVar tNames x C 0
      .emptyRec x (C.show lvl dNames (x :: tNames)) (u.show lvl dNames tNames)
  | .boolRec x C u u0 u1 =>
      let x := showVar tNames x C 0
      .boolRec x (C.show lvl dNames (x :: tNames)) (u.show lvl dNames tNames) (u0.show lvl dNames tNames) (u1.show lvl dNames tNames)
  | .natRec x C z k r s u =>
      let x := showVar tNames x C 0; let k := showVar tNames k s 1; let r := showVar (k :: tNames) r s 0
      .natRec x (C.show lvl dNames (x :: tNames)) (z.show lvl dNames tNames) k r (s.show lvl dNames (r :: k :: tNames)) (u.show lvl dNames tNames)
  | .sumRec x C a u0 b v u =>
      let x := showVar tNames x C 0; let a := showVar tNames a u0 0; let b := showVar tNames b v 0
      .sumRec x (C.show lvl dNames (x :: tNames)) a (u0.show lvl dNames (a :: tNames)) b (v.show lvl dNames (b :: tNames)) (u.show lvl dNames tNames)
  | .listRec x C z h t' r col xs =>
      let x := showVar tNames x C 0; let h := showVar tNames h col 2
      let t' := showVar (h :: tNames) t' col 1; let r := showVar (t' :: h :: tNames) r col 0
      .listRec x (C.show lvl dNames (x :: tNames)) (z.show lvl dNames tNames) h t' r
        (col.show lvl dNames (r :: t' :: h :: tNames)) (xs.show lvl dNames tNames)
  | .s1Rec x C b i l sc =>
      let x := showVar tNames x C 0; let i := showDim dNames i [l]
      .s1Rec x (C.show lvl dNames (x :: tNames)) (b.show lvl dNames tNames) i (l.show lvl (i :: dNames) tNames) (sc.show lvl dNames tNames)
  | .suspRec x C nT sT a i m sc =>
      let x := showVar tNames x C 0; let a := showVar tNames a m 0; let i := showDim dNames i [m]
      .suspRec x (C.show lvl dNames (x :: tNames)) (nT.show lvl dNames tNames) (sT.show lvl dNames tNames)
        a i (m.show lvl (i :: dNames) (a :: tNames)) (sc.show lvl dNames tNames)
  | .truncRec x C a f sq sc =>
      let x := showVar tNames x C 0; let a := showVar tNames a f 0
      .truncRec x (C.show lvl dNames (x :: tNames)) a (f.show lvl dNames (a :: tNames))
        (sq.show lvl dNames tNames) (sc.show lvl dNames tNames)
  | .idRec y p C A a0 d e =>
      let y := showVar tNames y C 1; let p := showVar (y :: tNames) p C 0
      .idRec y p (C.show lvl dNames (p :: y :: tNames)) (A.show lvl dNames tNames)
        (a0.show lvl dNames tNames) (d.show lvl dNames tNames) (e.show lvl dNames tNames)
  | .quotRec x C a f eq tr sc =>
      let x := showVar tNames x C 0; let a := showVar tNames a f 0
      .quotRec x (C.show lvl dNames (x :: tNames)) a (f.show lvl dNames (a :: tNames))
        (eq.show lvl dNames tNames) (tr.show lvl dNames tNames) (sc.show lvl dNames tNames)
  | .pushoutRec x M a fl b fr cp i fg sc =>
      let x := showVar tNames x M 0; let a := showVar tNames a fl 0; let b := showVar tNames b fr 0
      let cp := showVar tNames cp fg 0; let i := showDim dNames i [fg]
      .pushoutRec x (M.show lvl dNames (x :: tNames)) a (fl.show lvl dNames (a :: tNames))
        b (fr.show lvl dNames (b :: tNames)) cp i (fg.show lvl (i :: dNames) (cp :: tNames)) (sc.show lvl dNames tNames)
  | .emeta mid _ _ => .var ('?' :: '_' :: natToChars mid)

/-- A term of a goal or an error message with names. What `st` has solved is filled in. -/
def etmToCoreExprDisplay (st : ElabState) (dNames tNames : List Name) (t : ETm) : CoreExpr :=
  ((zonk 16 st t).getD t).show (fun l => ((zonkLvl 16 st l).getD l).toSLvlDisplay) dNames tNames

/-- An error about a metavariable with what `st` knows of it: the parameter it stands for and its
    type. With `move`, the error also moves to where the metavariable was made; without it, the
    error stays where unification met the metavariable. -/
def SurfaceElabErr.describeMeta (st : ElabState) (move : Bool) (e : SurfaceElabErr) : SurfaceElabErr :=
  match st.places? with
  | none => e
  | some p =>
      let place (o : MetaOrigin) (sp : Span) : Span := if move then o.span else sp
      let term (mk : Span → MetaRef → SurfaceElabErr) (sp : Span) (r : MetaRef) : SurfaceElabErr :=
        match p.metas.find? (·.1 == r.id) with
        | none => e
        | some (_, o) =>
            let ty? := (lookupMeta st r.id).bind (·.ty?)
            -- The type is shown only where the context is recorded, and if something is known of it.
            let ty? := match o.arg?, ty?.map fun t => (zonk 16 st t).getD t with
              | none, _ | _, some (.emeta ..) => none
              | _, ty? => ty?.map (etmToCoreExprDisplay st [] o.ctx)
            mk (place o sp) { r with arg? := o.arg?, fn? := o.fn?, ty? }
      match e with
      | .unsolvedMeta m d sp r => term (.unsolvedMeta m d) sp r
      | .metaScopeEscape m d sp r => term (.metaScopeEscape m d) sp r
      | .metaFaceEscape m d sp r => term (.metaFaceEscape m d) sp r
      | .unsolvedLvlMeta m d sp r =>
          match p.lvls.find? (·.1 == r.id) with
          | none => e
          | some (_, o) => .unsolvedLvlMeta m d (place o sp) { r with fn? := o.fn? }
      | _ => e

/-- `r`, with an error described by `SurfaceElabErr.describeMeta`. -/
def describeMetaIn {α : Type} (st : ElabState) (move : Bool) (r : Except SurfaceElabErr α) :
    Except SurfaceElabErr α :=
  match r with
  | .ok a => .ok a
  | .error e => .error (e.describeMeta st move)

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
          let modes := declModes vd
          let ty := applyBinderModes modes sd.ty
          let body? := match sd.kind with | .defDecl => sd.body | _ => none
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

/-! ## 7. Core from the Elaborator's Terms -/

/-- The first level metavariable in `l`. -/
def ELvl.firstMeta? : ELvl → Option Nat
  | .zero | .lparam _ => none
  | .lmeta id => some id
  | .succ l => l.firstMeta?
  | .lmax a b => a.firstMeta?.orElse fun _ => b.firstMeta?

/-- A level of core: normalized, without a metavariable. -/
def ELvl.toCore (mod : ModName) (decl : Name) (sp : Span) (l : ELvl) : Except SurfaceElabErr ELvl :=
  match l.norm.firstMeta? with
  | some id => .error (.unsolvedLvlMeta mod decl sp id)
  | none => .ok l.norm

def ELeaf.toCore (mod : ModName) (decl : Name) (sp : Span) : ELeaf → Except SurfaceElabErr ELeaf
  | .u l => return .u (← l.toCore mod decl sp)
  | .cEmpty l => return .cEmpty (← l.toCore mod decl sp)
  | .cUnit l => return .cUnit (← l.toCore mod decl sp)
  | .cBool l => return .cBool (← l.toCore mod decl sp)
  | .cNat l => return .cNat (← l.toCore mod decl sp)
  | .cS1 l => return .cS1 (← l.toCore mod decl sp)
  | .cU l j => return .cU (← l.toCore mod decl sp) (← j.toCore mod decl sp)
  | .gvar m? nm ls => return .gvar m? nm (← ls.mapM (·.toCore mod decl sp))
  | l => .ok l

/-- Core from a zonked term. Core is the same tree without metavariables, so a metavariable that is left
    is the error `metaFaceEscape`, `metaScopeEscape`, `unsolvedMeta` or `unsolvedLvlMeta`. Core has no
    binder modes: each `Pi` is `.explicit`. -/
def ETm.toCore (mod : ModName) (decl : Name) (sp : Span) (st : ElabState) : ETm → Except SurfaceElabErr ETm
  | .leaf l => return .leaf (← l.toCore mod decl sp)
  | .unOp op a => return .unOp op (← a.toCore mod decl sp st)
  | .binOp op a b => return .binOp op (← a.toCore mod decl sp st) (← b.toCore mod decl sp st)
  | .lvar idx => .ok (.lvar idx)
  | .loop r => .ok (.loop r)
  | .merid a r => return .merid (← a.toCore mod decl sp st) r
  | .squash x y r => return .squash (← x.toCore mod decl sp st) (← y.toCore mod decl sp st) r
  | .pi _ x A B => return .pi .explicit x (← A.toCore mod decl sp st) (← B.toCore mod decl sp st)
  | .sigma x A B => return .sigma x (← A.toCore mod decl sp st) (← B.toCore mod decl sp st)
  | .pathP i A a0 a1 => do
      return .pathP i (← A.toCore mod decl sp st) (← a0.toCore mod decl sp st) (← a1.toCore mod decl sp st)
  | .cPi x a b => return .cPi x (← a.toCore mod decl sp st) (← b.toCore mod decl sp st)
  | .cSigma x a b => return .cSigma x (← a.toCore mod decl sp st) (← b.toCore mod decl sp st)
  | .cPathP i a a0 a1 => do
      return .cPathP i (← a.toCore mod decl sp st) (← a0.toCore mod decl sp st) (← a1.toCore mod decl sp st)
  | .id A a0 a1 => do
      return .id (← A.toCore mod decl sp st) (← a0.toCore mod decl sp st) (← a1.toCore mod decl sp st)
  | .cId a a0 a1 => do
      return .cId (← a.toCore mod decl sp st) (← a0.toCore mod decl sp st) (← a1.toCore mod decl sp st)
  | .idIn φ p => return .idIn φ (← p.toCore mod decl sp st)
  | .quot A x y R => return .quot (← A.toCore mod decl sp st) x y (← R.toCore mod decl sp st)
  | .cQuot a x y r => return .cQuot (← a.toCore mod decl sp st) x y (← r.toCore mod decl sp st)
  | .quotEq a0 a1 rel r => do
      return .quotEq (← a0.toCore mod decl sp st) (← a1.toCore mod decl sp st) (← rel.toCore mod decl sp st) r
  | .quotTrunc x y p q r s => do
      return .quotTrunc (← x.toCore mod decl sp st) (← y.toCore mod decl sp st) (← p.toCore mod decl sp st)
        (← q.toCore mod decl sp st) r s
  | .pushout A B C f g => do
      return .pushout (← A.toCore mod decl sp st) (← B.toCore mod decl sp st) (← C.toCore mod decl sp st)
        (← f.toCore mod decl sp st) (← g.toCore mod decl sp st)
  | .cPushout a b c f g => do
      return .cPushout (← a.toCore mod decl sp st) (← b.toCore mod decl sp st) (← c.toCore mod decl sp st)
        (← f.toCore mod decl sp st) (← g.toCore mod decl sp st)
  | .glueP f g c r => do
      return .glueP (← f.toCore mod decl sp st) (← g.toCore mod decl sp st) (← c.toCore mod decl sp st) r
  | .lam x A b => return .lam x (← A.toCore mod decl sp st) (← b.toCore mod decl sp st)
  | .plam i b => return .plam i (← b.toCore mod decl sp st)
  | .papp p r => return .papp (← p.toCore mod decl sp st) r
  | .split φ a ψ b => return .split φ (← a.toCore mod decl sp st) ψ (← b.toCore mod decl sp st)
  | .glue φ T e B => do
      return .glue φ (← T.toCore mod decl sp st) (← e.toCore mod decl sp st) (← B.toCore mod decl sp st)
  | .cGlue φ a e b => do
      return .cGlue φ (← a.toCore mod decl sp st) (← e.toCore mod decl sp st) (← b.toCore mod decl sp st)
  | .glueTm φ T e u B a => do
      return .glueTm φ (← T.toCore mod decl sp st) (← e.toCore mod decl sp st) (← u.toCore mod decl sp st)
        (← B.toCore mod decl sp st) (← a.toCore mod decl sp st)
  | .unglue φ e B g => do
      return .unglue φ (← e.toCore mod decl sp st) (← B.toCore mod decl sp st) (← g.toCore mod decl sp st)
  | .com i A r r' φ j u b => do
      return .com i (← A.toCore mod decl sp st) r r' φ j (← u.toCore mod decl sp st)
        (← b.toCore mod decl sp st)
  | .fhcom A r r' φ j u b => do
      return .fhcom (← A.toCore mod decl sp st) r r' φ j (← u.toCore mod decl sp st)
        (← b.toCore mod decl sp st)
  | .coe i A r r' b => return .coe i (← A.toCore mod decl sp st) r r' (← b.toCore mod decl sp st)
  | .coeSusp i A r r' b => return .coeSusp i (← A.toCore mod decl sp st) r r' (← b.toCore mod decl sp st)
  | .coeTrunc i A r r' b => return .coeTrunc i (← A.toCore mod decl sp st) r r' (← b.toCore mod decl sp st)
  | .coeId i A a0 a1 r r' b => do
      return .coeId i (← A.toCore mod decl sp st) (← a0.toCore mod decl sp st) (← a1.toCore mod decl sp st) r
        r' (← b.toCore mod decl sp st)
  | .coeQuot i A x y R r r' b => do
      return .coeQuot i (← A.toCore mod decl sp st) x y (← R.toCore mod decl sp st) r r'
        (← b.toCore mod decl sp st)
  | .coePushout i A B C f g r r' b => do
      return .coePushout i (← A.toCore mod decl sp st) (← B.toCore mod decl sp st) (← C.toCore mod decl sp st)
        (← f.toCore mod decl sp st) (← g.toCore mod decl sp st) r r' (← b.toCore mod decl sp st)
  | .hcom A r r' φ j u b => do
      return .hcom (← A.toCore mod decl sp st) r r' φ j (← u.toCore mod decl sp st)
        (← b.toCore mod decl sp st)
  | .emptyRec x C u => return .emptyRec x (← C.toCore mod decl sp st) (← u.toCore mod decl sp st)
  | .boolRec x C u u0 u1 => do
      return .boolRec x (← C.toCore mod decl sp st) (← u.toCore mod decl sp st) (← u0.toCore mod decl sp st)
        (← u1.toCore mod decl sp st)
  | .natRec x C z k r s u => do
      return .natRec x (← C.toCore mod decl sp st) (← z.toCore mod decl sp st) k r (← s.toCore mod decl sp st)
        (← u.toCore mod decl sp st)
  | .sumRec x C a u0 b v u => do
      return .sumRec x (← C.toCore mod decl sp st) a (← u0.toCore mod decl sp st) b
        (← v.toCore mod decl sp st) (← u.toCore mod decl sp st)
  | .listRec x C z h t' r col xs => do
      return .listRec x (← C.toCore mod decl sp st) (← z.toCore mod decl sp st) h t' r
        (← col.toCore mod decl sp st) (← xs.toCore mod decl sp st)
  | .s1Rec x C b i l sc => do
      return .s1Rec x (← C.toCore mod decl sp st) (← b.toCore mod decl sp st) i (← l.toCore mod decl sp st)
        (← sc.toCore mod decl sp st)
  | .suspRec x C nT sT a i m sc => do
      return .suspRec x (← C.toCore mod decl sp st) (← nT.toCore mod decl sp st) (← sT.toCore mod decl sp st)
        a i (← m.toCore mod decl sp st) (← sc.toCore mod decl sp st)
  | .truncRec x C a f sq sc => do
      return .truncRec x (← C.toCore mod decl sp st) a (← f.toCore mod decl sp st)
        (← sq.toCore mod decl sp st) (← sc.toCore mod decl sp st)
  | .idRec y p C A a0 d e => do
      return .idRec y p (← C.toCore mod decl sp st) (← A.toCore mod decl sp st) (← a0.toCore mod decl sp st)
        (← d.toCore mod decl sp st) (← e.toCore mod decl sp st)
  | .quotRec x C a f eq tr sc => do
      return .quotRec x (← C.toCore mod decl sp st) a (← f.toCore mod decl sp st) (← eq.toCore mod decl sp st)
        (← tr.toCore mod decl sp st) (← sc.toCore mod decl sp st)
  | .pushoutRec x M a fl b fr cp i fg sc => do
      return .pushoutRec x (← M.toCore mod decl sp st) a (← fl.toCore mod decl sp st) b
        (← fr.toCore mod decl sp st) cp i (← fg.toCore mod decl sp st) (← sc.toCore mod decl sp st)
  | .emeta mid _ _ =>
      if st.sawFaceBlock then .error (.metaFaceEscape mod decl sp mid)
      else if st.sawScopeEscape then .error (.metaScopeEscape mod decl sp mid)
      else .error (.unsolvedMeta mod decl sp mid)

end Feijoa.Frontend.Surface
