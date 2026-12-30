import Feijoa.Frontend.Surface.Parser
import Feijoa.Frontend.Surface.ElabIR.Emit
import Feijoa.Frontend.Resolve.Check.Defs

/-!
# Core Modules Written as Text, for Tests (`FeijoaTests.CoreText`)

Feijoa prints the core language but does not read it back. Tests still want to
write a core module as text, above all the adversarial ones that hand the validator or the kernel a
tampered module that no elaborator run would produce.

`coreOfSurfaceModule` serves them. The surface grammar contains every form the core printer writes, so
the surface parser reads the text and this file copies the tree over, constructor by constructor. The
text has names for variables; `core` replaces them by numbers.
It elaborates nothing: a form with no core counterpart (an implicit binder, an omitted motive,
`let`, `match`, a tactic block, a hole) is refused, never filled in.

`checkCoreCharModules` and `checkCoreFiles` give such modules to the resolver and the kernel without
the elaborator or the validator. None of this is part of the `feijoa` binary.
-/

namespace Feijoa.CoreText

open Feijoa.Frontend
open Feijoa.Frontend.Surface

def coreOfLeaf : SurfaceLeaf → CoreExpr
  | .empty => .empty | .unit => .unit | .bool => .bool | .nat => .nat | .s1 => .s1
  | .u l => .u l
  | .cEmpty l => .cEmpty l | .cUnit l => .cUnit l | .cBool l => .cBool l | .cNat l => .cNat l
  | .cS1 l => .cS1 l | .cU l j => .cU l j
  | .tt => .tt | .true => .true | .false => .false | .zero => .zero | .nil => .nil
  | .base => .base | .north => .north | .south => .south | .abort => .abort
  | .natLit k => .natLit k
  | .loop r => .loop r

def coreOfUnOp (a : CoreExpr) : SurfaceUnOp → Option CoreExpr
  | .el => some (.el a) | .lift => some (.lift a)
  | .list => some (.list a) | .cList => some (.cList a)
  | .susp => some (.susp a) | .cSusp => some (.cSusp a)
  | .trunc => some (.trunc a) | .cTrunc => some (.cTrunc a) | .inTrunc => some (.inTrunc a)
  | .quotIn => some (.quotIn a) | .inlP => some (.inlP a) | .inrP => some (.inrP a)
  | .succ => some (.succ a) | .inl => some (.inl a) | .inr => some (.inr a)
  | .fst => some (.fst a) | .snd => some (.snd a)
  | .papp r => some (.papp a r)
  | .merid r => some (.merid a r)
  | .idIn φ => some (.idIn φ a)
  | .instArg | .at _ => none

def coreOfBinOp (a b : CoreExpr) : SurfaceBinOp → CoreExpr
  | .sum => .sum a b | .cSum => .cSum a b | .cons => .cons a b
  | .pair => .pair a b | .ann => .ann a b
  | .squash r => .squash a b r

/-- The components of `A.B.x`, which the surface parser reads as nested field projections, last
    first; `none` if `e` is anything else. -/
def projChain : SurfaceExpr → Option (List Name)
  | .var m none => some [m]
  | .proj e x => do some (x :: (← projChain e))
  | _ => none

/-- The core expression that `e` spells out in full, or `none` if `e` leaves anything to infer or
    uses a surface-only form. -/
def coreOfExpr : SurfaceExpr → Option CoreExpr
  | .leaf k => some (coreOfLeaf k)
  | .unOp op a => do coreOfUnOp (← coreOfExpr a) op
  | .binOp op a b => do some (coreOfBinOp (← coreOfExpr a) (← coreOfExpr b) op)
  | .var x ls => some (.var x (ls.getD []))
  | .qvar m x ls => some (.qvar m x (ls.getD []))
  -- `A.B.x` where the module does not import `A.B`: the surface parser reads field projections, and
  -- core has none, so it can only be a qualified name (which the resolver will refuse).
  | .proj e x => do some (.qvar (← projChain e).reverse x [])
  | .pi .explicit x A B => do some (.pi x (← coreOfExpr A) (← coreOfExpr B))
  | .sigma x A B => do some (.sigma x (← coreOfExpr A) (← coreOfExpr B))
  | .pathP i A a0 a1 => do
      some (.pathP i (← coreOfExpr A) (← coreOfExpr a0) (← coreOfExpr a1))
  | .cPi x a b => do some (.cPi x (← coreOfExpr a) (← coreOfExpr b))
  | .cSigma x a b => do some (.cSigma x (← coreOfExpr a) (← coreOfExpr b))
  | .cPathP i a a0 a1 => do
      some (.cPathP i (← coreOfExpr a) (← coreOfExpr a0) (← coreOfExpr a1))
  | .id A a0 a1 => do some (.id (← coreOfExpr A) (← coreOfExpr a0) (← coreOfExpr a1))
  | .cId a a0 a1 => do some (.cId (← coreOfExpr a) (← coreOfExpr a0) (← coreOfExpr a1))
  | .quot A x y R => do some (.quot (← coreOfExpr A) x y (← coreOfExpr R))
  | .cQuot a x y r => do some (.cQuot (← coreOfExpr a) x y (← coreOfExpr r))
  | .quotEq a0 a1 rel r => do
      some (.quotEq (← coreOfExpr a0) (← coreOfExpr a1) (← coreOfExpr rel) r)
  | .quotTrunc x y p q r s => do
      some (.quotTrunc (← coreOfExpr x) (← coreOfExpr y) (← coreOfExpr p) (← coreOfExpr q) r s)
  | .pushout A B C f g => do
      some (.pushout (← coreOfExpr A) (← coreOfExpr B) (← coreOfExpr C) (← coreOfExpr f)
        (← coreOfExpr g))
  | .cPushout a b c f g => do
      some (.cPushout (← coreOfExpr a) (← coreOfExpr b) (← coreOfExpr c) (← coreOfExpr f)
        (← coreOfExpr g))
  | .glueP (some f) (some g) c r => do
      some (.glueP (← coreOfExpr f) (← coreOfExpr g) (← coreOfExpr c) r)
  | .lam x (some A) b => do some (.lam x (← coreOfExpr A) (← coreOfExpr b))
  | .app f u => do some (.app (← coreOfExpr f) (← coreOfExpr u))
  | .plam i b => do some (.plam i (← coreOfExpr b))
  | .split φ t ψ u => do some (.split φ (← coreOfExpr t) ψ (← coreOfExpr u))
  | .glue φ T e B => do some (.glue φ (← coreOfExpr T) (← coreOfExpr e) (← coreOfExpr B))
  | .cGlue φ t e b => do some (.cGlue φ (← coreOfExpr t) (← coreOfExpr e) (← coreOfExpr b))
  | .glueTm φ T e t B a => do
      some (.glueTm φ (← coreOfExpr T) (← coreOfExpr e) (← coreOfExpr t) (← coreOfExpr B)
        (← coreOfExpr a))
  | .unglue φ e B g => do some (.unglue φ (← coreOfExpr e) (← coreOfExpr B) (← coreOfExpr g))
  | .com i A r r' φ j t b => do
      some (.com i (← coreOfExpr A) r r' φ j (← coreOfExpr t) (← coreOfExpr b))
  | .fhcom A r r' φ j t b => do
      some (.fhcom (← coreOfExpr A) r r' φ j (← coreOfExpr t) (← coreOfExpr b))
  | .hcom A r r' φ j t b => do
      some (.hcom (← coreOfExpr A) r r' φ j (← coreOfExpr t) (← coreOfExpr b))
  | .coe i A r r' b => do some (.coe i (← coreOfExpr A) r r' (← coreOfExpr b))
  | .coeSusp i A r r' b => do some (.coeSusp i (← coreOfExpr A) r r' (← coreOfExpr b))
  | .coeTrunc i A r r' b => do some (.coeTrunc i (← coreOfExpr A) r r' (← coreOfExpr b))
  | .coeId i A a0 a1 r r' b => do
      some (.coeId i (← coreOfExpr A) (← coreOfExpr a0) (← coreOfExpr a1) r r' (← coreOfExpr b))
  | .coeQuot i A x y R r r' b => do
      some (.coeQuot i (← coreOfExpr A) x y (← coreOfExpr R) r r' (← coreOfExpr b))
  | .coePushout i A B C f g r r' b => do
      some (.coePushout i (← coreOfExpr A) (← coreOfExpr B) (← coreOfExpr C) (← coreOfExpr f)
        (← coreOfExpr g) r r' (← coreOfExpr b))
  | .emptyRec (some (x, C)) t => do some (.emptyRec x (← coreOfExpr C) (← coreOfExpr t))
  | .boolRec (some (x, C)) t u0 u1 => do
      some (.boolRec x (← coreOfExpr C) (← coreOfExpr t) (← coreOfExpr u0) (← coreOfExpr u1))
  | .natRec (some (x, C)) z k r s t => do
      some (.natRec x (← coreOfExpr C) (← coreOfExpr z) k r (← coreOfExpr s) (← coreOfExpr t))
  | .sumRec (some (x, C)) a u b v t => do
      some (.sumRec x (← coreOfExpr C) a (← coreOfExpr u) b (← coreOfExpr v) (← coreOfExpr t))
  | .listRec (some (x, C)) z h t r c xs => do
      some (.listRec x (← coreOfExpr C) (← coreOfExpr z) h t r (← coreOfExpr c) (← coreOfExpr xs))
  | .s1Rec (some (x, C)) b i l sc => do
      some (.s1Rec x (← coreOfExpr C) (← coreOfExpr b) i (← coreOfExpr l) (← coreOfExpr sc))
  | .suspRec (some (x, C)) nT sT a i m sc => do
      some (.suspRec x (← coreOfExpr C) (← coreOfExpr nT) (← coreOfExpr sT) a i (← coreOfExpr m)
        (← coreOfExpr sc))
  | .truncRec (some (x, C)) a f sq sc => do
      some (.truncRec x (← coreOfExpr C) a (← coreOfExpr f) (← coreOfExpr sq) (← coreOfExpr sc))
  | .idRec y p C A a0 d e => do
      some (.idRec y p (← coreOfExpr C) (← coreOfExpr A) (← coreOfExpr a0) (← coreOfExpr d)
        (← coreOfExpr e))
  | .quotRec (some (x, C)) a f eq tr sc => do
      some (.quotRec x (← coreOfExpr C) a (← coreOfExpr f) (← coreOfExpr eq) (← coreOfExpr tr)
        (← coreOfExpr sc))
  | .pushoutRec (some (x, M)) a fl b fr c i fg sc => do
      some (.pushoutRec x (← coreOfExpr M) a (← coreOfExpr fl) b (← coreOfExpr fr) c i
        (← coreOfExpr fg) (← coreOfExpr sc))
  | _ => none

/-- Core as the tests write it, with names. A dimension that no binder binds becomes a variable that no
    binder binds, which the resolver refuses. -/
def core (e : CoreExpr) : ETm := (coreExprToETm [] [] e).getD (.lvar 0)

/-- A declaration with a parameter telescope has no core counterpart. -/
def coreOfDecl (d : SurfaceDecl) : Option CoreDecl :=
  if d.params.isEmpty && !d.isInstance then do
    let ty ← coreOfExpr d.retTy
    let body ← match d.body with
      | none => some none
      | some b => (coreOfExpr b).map some
    some { span := d.span, kind := d.kind, name := d.name, levelParams := d.levelParams,
           ty := core ty, body := body.map core }
  else none

def coreOfSurfaceModule (m : SurfaceModule) : Option CoreModule := do
  if m.effectiveImportSpecs.all (fun s => s.alias?.isNone && s.filter == .all) then
    some { name := m.name, imports := m.imports, decls := ← m.decls.mapM coreOfDecl }
  else none

/-- Read core text. A surface-only form is reported as an unexpected token at the origin. -/
def parseCoreChars (cs : List Char) : Except FrontErr CoreModule := do
  match coreOfSurfaceModule (← parseSurfaceChars cs) with
  | some m => .ok m
  | none => .error (.expectedToken ⟨0, 0⟩)

/-- `m` with every source position set to the origin. Positions are the only part of a module that
    depends on the text it was read from. -/
def eraseModSpans (m : CoreModule) : CoreModule :=
  { m with
    imports := m.imports.map fun p => (⟨0, 0⟩, p.2)
    decls := m.decls.map fun d => { d with span := ⟨0, 0⟩ } }

/-- Load the core modules that `root` reaches and check them with the resolver and the kernel. -/
def checkCoreCharModules (files : ModName → Option (List Char)) (root : ModName) (fuel : Nat) :
    Except FrontErr CheckCharReport := do
  let surfaceMods ← loadSurfaceModuleGraph (fuel + 64) files root
  match surfaceMods.mapM coreOfSurfaceModule with
  | some mods => checkCoreModules mods fuel
  | none => .error (.expectedToken ⟨0, 0⟩)

end Feijoa.CoreText
