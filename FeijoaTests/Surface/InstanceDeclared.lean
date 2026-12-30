import FeijoaTests.Surface.Base

/-! # Instance arguments, stage 3: declared instances (ADR-19, issue #385)

The validator admits an elaborator-filled instance slot only through `SurfaceInstFill`. Stage 3 adds its
third case, `SurfaceInstFill.inst`: a global declared with `instance def` (`SurfaceMetaEntry.isInstance`) of
the current or an imported module, applied to one argument per binder, each instance argument again
an admitted fill (`checkSurfaceInstFill_sound`). Each adversarial core below is kernel-valid
(`coreChecksOk`), so its rejection is the validator's (`bodyMismatch`, verdict `1`), not the
kernel's. The elaborator tests pin the search's tiers (rule 5) and the errors it reports. -/

namespace Feijoa.Surface.Tests

open Feijoa.Frontend
open Feijoa.Frontend.Surface
open Feijoa.CLI

private def declSrc : String :=
  "module InstDecl\n\
   structure IsMag {A : U 0} (op : A -> A -> A) : U 0 where\n\
     mag_l : Pi (x : A) -> op x x = op x x\n\
   end\n\
   structure IsCo {A : U 0} (op : A -> A -> A) : U 0 where\n\
     co_l : Pi (x : A) -> op x x = op x x;\n\
     co_r : Pi (x y : A) -> op x y = op x y\n\
   end\n\
   def first (x y : Nat) : Nat := x\n\
   instance def magOfCo {A : U 0} {op : A -> A -> A} [C : IsCo op] : IsMag op := IsMag_mk C.co_l\n\
   def plainMag {A : U 0} {op : A -> A -> A} [C : IsCo op] : IsMag op := IsMag_mk C.co_l\n\
   instance def magFirst : IsMag first := IsMag_mk (fun x => <i> x)\n\
   def plainFirst : IsMag first := IsMag_mk (fun x => <i> x)\n\
   def useMag {A : U 0} {op : A -> A -> A} [M : IsMag op] (x : A) : A := x\n\
   def viaTier3 {A : U 0} {op : A -> A -> A} [C : IsCo op] (x : A) : A := useMag x\n\
   def viaTier2 (x : Nat) : Nat := useMag x\n\
   def viaTier1 {A : U 0} {op : A -> A -> A} [C : IsCo op] [M : IsMag op] (x : A) : A := useMag x\n"

/-- The elaborator's own output for `declSrc` (`feijoa check --emit-core`). -/
private def declCore : String :=
  "module InstDecl\n\
   def IsMag : Pi (A : U 0) -> Pi (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) -> U 0 :=\n\
     fun (A : U 0) => fun (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) => cPi (x : A) -> cPathP (_. A) ((op x) x) ((op x) x)\n\
   def IsMag_mk : Pi (A : U 0) -> Pi (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) -> Pi (mag_l : Pi (x : El A) -> PathP (_. El A) ((op x) x) ((op x) x)) -> El ((IsMag A) op) :=\n\
     fun (A : U 0) => fun (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) => fun (mag_l : Pi (x : El A) -> PathP (_. El A) ((op x) x) ((op x) x)) => mag_l\n\
   def IsMag_mag_l : Pi (A : U 0) -> Pi (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) -> Pi (self : El ((IsMag A) op)) -> Pi (x : El A) -> PathP (_. El A) ((op x) x) ((op x) x) :=\n\
     fun (A : U 0) => fun (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) => fun (self : El ((IsMag A) op)) => self\n\
   def IsCo : Pi (A : U 0) -> Pi (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) -> U 0 :=\n\
     fun (A : U 0) => fun (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) => cSigma (co_l : cPi (x : A) -> cPathP (_. A) ((op x) x) ((op x) x)) * cPi (x : A) -> cPi (y : A) -> cPathP (_. A) ((op x) y) ((op x) y)\n\
   def IsCo_mk : Pi (A : U 0) -> Pi (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) -> Pi (co_l : Pi (x : El A) -> PathP (_. El A) ((op x) x) ((op x) x)) -> Pi (co_r : Pi (x : El A) -> Pi (y : El A) -> PathP (_. El A) ((op x) y) ((op x) y)) -> El ((IsCo A) op) :=\n\
     fun (A : U 0) => fun (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) => fun (co_l : Pi (x : El A) -> PathP (_. El A) ((op x) x) ((op x) x)) => fun (co_r : Pi (x : El A) -> Pi (y : El A) -> PathP (_. El A) ((op x) y) ((op x) y)) => (co_l, co_r)\n\
   def IsCo_co_l : Pi (A : U 0) -> Pi (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) -> Pi (self : El ((IsCo A) op)) -> Pi (x : El A) -> PathP (_. El A) ((op x) x) ((op x) x) :=\n\
     fun (A : U 0) => fun (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) => fun (self : El ((IsCo A) op)) => fst self\n\
   def IsCo_co_r : Pi (A : U 0) -> Pi (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) -> Pi (self : El ((IsCo A) op)) -> Pi (x : El A) -> Pi (y : El A) -> PathP (_. El A) ((op x) y) ((op x) y) :=\n\
     fun (A : U 0) => fun (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) => fun (self : El ((IsCo A) op)) => snd self\n\
   def first : Pi (x : Nat) -> Pi (y : Nat) -> Nat :=\n\
     fun (x : Nat) => fun (y : Nat) => x\n\
   def magOfCo : Pi (A : U 0) -> Pi (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) -> Pi (C : El ((IsCo A) op)) -> El ((IsMag A) op) :=\n\
     fun (A : U 0) => fun (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) => fun (C : El ((IsCo A) op)) => ((IsMag_mk A) op) (((InstDecl.IsCo_co_l A) op) C)\n\
   def plainMag : Pi (A : U 0) -> Pi (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) -> Pi (C : El ((IsCo A) op)) -> El ((IsMag A) op) :=\n\
     fun (A : U 0) => fun (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) => fun (C : El ((IsCo A) op)) => ((IsMag_mk A) op) (((InstDecl.IsCo_co_l A) op) C)\n\
   def magFirst : El ((IsMag (cNat 0)) first) :=\n\
     ((IsMag_mk (cNat 0)) first) (fun (x : El (cNat 0)) => <i> x)\n\
   def plainFirst : El ((IsMag (cNat 0)) first) :=\n\
     ((IsMag_mk (cNat 0)) first) (fun (x : El (cNat 0)) => <i> x)\n\
   def useMag : Pi (A : U 0) -> Pi (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) -> Pi (M : El ((IsMag A) op)) -> Pi (x : El A) -> El A :=\n\
     fun (A : U 0) => fun (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) => fun (M : El ((IsMag A) op)) => fun (x : El A) => x\n\
   def viaTier3 : Pi (A : U 0) -> Pi (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) -> Pi (C : El ((IsCo A) op)) -> Pi (x : El A) -> El A :=\n\
     fun (A : U 0) => fun (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) => fun (C : El ((IsCo A) op)) => fun (x : El A) => (((useMag A) op) (((InstDecl.magOfCo A) op) C)) x\n\
   def viaTier2 : Pi (x : Nat) -> Nat :=\n\
     fun (x : Nat) => (((useMag (cNat 0)) InstDecl.first) InstDecl.magFirst) x\n\
   def viaTier1 : Pi (A : U 0) -> Pi (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) -> Pi (C : El ((IsCo A) op)) -> Pi (M : El ((IsMag A) op)) -> Pi (x : El A) -> El A :=\n\
     fun (A : U 0) => fun (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) => fun (C : El ((IsCo A) op)) => fun (M : El ((IsMag A) op)) => fun (x : El A) => (((useMag A) op) M) x\n"

private def declSurface : SurfaceModule := mustParseSurface declSrc

-- The source parses, elaborates and checks, and the validator accepts the elaborator's output.
-- Two structures (type former, constructor and projections each) and nine declarations.
#guard declSurface.decls.length == 16
#guard (declSurface.decls.filter (·.isInstance)).map (·.name) == [['m','a','g','O','f','C','o'], ['m','a','g','F','i','r','s','t']]
#guard match hygFile "InstDecl" declSrc with
  | .ok _ => true
  | .error _ => false
#guard coreChecksOk (mustParseCore declCore)
#guard hygVerdict declSurface (mustParseCore declCore) == 0

/-- `declCore` with the core text `old` (which occurs once) replaced by `new`. -/
private def tamperDecl (old new : String) : CoreModule :=
  mustParseCore (declCore.replace old new)

-- The elaborator's fills: tier 3 (`magOfCo` applied to the hypothesis `C`), tier 2 (`magFirst`)
-- and tier 1 (the hypothesis `M`, chosen before the tier-3 candidate `magOfCo C`).
private def t3Slot : String := "(((useMag A) op) (((InstDecl.magOfCo A) op) C)) x"
private def t2Slot : String := "(((useMag (cNat 0)) InstDecl.first) InstDecl.magFirst) x"
private def t1Slot : String := "(((useMag A) op) M) x"

-- Positive controls for the tamper helper: replacing a slot by itself changes nothing.
#guard hygVerdict declSurface (tamperDecl t3Slot t3Slot) == 0
#guard hygVerdict declSurface (tamperDecl t2Slot t2Slot) == 0
#guard hygVerdict declSurface (tamperDecl t1Slot t1Slot) == 0

-- A tier-3 slot filled by `plainMag`, which has `magOfCo`'s type and body but is not declared an
-- instance.
private def advNotInst3 : CoreModule := tamperDecl t3Slot "(((useMag A) op) (((InstDecl.plainMag A) op) C)) x"
#guard coreChecksOk advNotInst3
#guard hygVerdict declSurface advNotInst3 == 1
-- A tier-2 slot filled by `plainFirst`, `magFirst`'s twin that is not declared an instance.
private def advNotInst2 : CoreModule := tamperDecl t2Slot "(((useMag (cNat 0)) InstDecl.first) InstDecl.plainFirst) x"
#guard coreChecksOk advNotInst2
#guard hygVerdict declSurface advNotInst2 == 1
-- ...and unqualified, as core may name a global of the current module.
private def advNotInst2U : CoreModule := tamperDecl t2Slot "(((useMag (cNat 0)) InstDecl.first) plainFirst) x"
#guard coreChecksOk advNotInst2U
#guard hygVerdict declSurface advNotInst2U == 1
-- A declared instance applied, at its instance binder, to a term that is not an admitted fill.
private def advInstOfRedex : CoreModule :=
  tamperDecl t3Slot "(((useMag A) op) (((InstDecl.magOfCo A) op) ((fun (c : El ((IsCo A) op)) => c) C))) x"
#guard coreChecksOk advInstOfRedex
#guard hygVerdict declSurface advInstOfRedex == 1
-- ...or to a constructor application.
private def advInstOfMk : CoreModule :=
  tamperDecl t3Slot
    "(((useMag A) op) (((InstDecl.magOfCo A) op) ((((IsCo_mk A) op) (((InstDecl.IsCo_co_l A) op) C)) (((InstDecl.IsCo_co_r A) op) C)))) x"
#guard coreChecksOk advInstOfMk
#guard hygVerdict declSurface advInstOfMk == 1
-- A tier-1 slot whose hypothesis is swapped for an admitted tier-3 fill: still admitted, as the
-- validator checks membership, not which tier the search would take (`docs/design/instance-args.md`).
#guard hygVerdict declSurface (tamperDecl t1Slot "(((useMag A) op) (((InstDecl.magOfCo A) op) C)) x") == 0

-- The flag decides: with `plainMag` declared an instance in the source, the same core is admitted...
private def declSurfacePlainInst : SurfaceModule :=
  mustParseSurface (declSrc.replace "def plainMag" "instance def plainMag")
#guard hygVerdict declSurfacePlainInst advNotInst3 == 0
-- ...but not when it takes its premise as an explicit binder: an instance's arguments are left to
-- the kernel only at implicit binders (`instArgsOk`).
private def declSurfacePlainExp : SurfaceModule :=
  mustParseSurface ((declSrc.replace "def plainMag" "instance def plainMag").replace
    "[C : IsCo op] : IsMag op := IsMag_mk C.co_l\ninstance def magFirst"
    "(C : IsCo op) : IsMag op := IsMag_mk C.co_l\ninstance def magFirst")
#guard (declSurfacePlainExp.decls.find? (·.name == ['p','l','a','i','n','M','a','g'])).map (declModes ·) ==
  some [.implicit, .implicit, .explicit]
#guard hygVerdict declSurfacePlainExp advNotInst3 == 1
-- A declared instance from a module that is not imported is no fill (`InstAppMatches`).
private def advOtherMod : CoreModule :=
  tamperDecl t2Slot "(((useMag (cNat 0)) InstDecl.first) Other.magFirst) x"
#guard hygVerdict declSurface advOtherMod == 1

-- The same for the rules for numbered variables, when some other module has loaded `Other`: `Here` finds the
-- instance for `Bool` there, and without the import its core is refused.
private def instMods : List SurfaceModule :=
  [declSurface,
   mustParseSurface "module Other\nimport InstDecl\ndef firstB (x y : Bool) : Bool := x\n\
     instance def magFirstB : InstDecl.IsMag firstB := InstDecl.IsMag_mk (fun x => <i> x)\n",
   mustParseSurface "module Here\nimport InstDecl\nimport Other\ndef g (x : Bool) : Bool := InstDecl.useMag x\n"]
private def instVerdict (imports : Nat) : Option Nat :=
  match elabSurfaceModules 1024 instMods with
  | .ok cores => some <| matchVerdict
      (instMods.map fun m => if m.name == mkMod "Here" then
        { m with imports := m.imports.take imports, importSpecs := m.importSpecs.take imports } else m)
      (cores.map fun m => if m.name == mkMod "Here" then { m with imports := m.imports.take imports } else m)
  | .error _ => none
#guard instVerdict 2 == some 0
#guard instVerdict 1 == some 1

-- And for a structure's projection.
private def seesProj (specs : List SurfaceImportSpec) : Bool :=
  let env : SurfaceMetaEnv := declSurface.decls.foldl (init := []) fun env d =>
    { mod := declSurface.name, name := d.name, modes := declModes d, levelArity := d.levelParams.length,
      structMeta? := d.structMeta?.map (resolveStructMetaParentsSpecs env declSurface.name []), isInstance := d.isInstance } :: env
  let proj : ETm := .binOp .app (.binOp .app (.binOp .app
    (.leaf (.gvar (some declSurface.name) (mkName "IsCo_co_l"))) (.lvar 2)) (.lvar 1)) (.lvar 0)
  (Numbered.projStep ⟨mkName "g", [], mkMod "Here", specs, env⟩ proj).isSome
#guard seesProj ((mustParseSurface "module Here\nimport InstDecl\n").effectiveImportSpecs)
#guard !seesProj []


/-! ## Elaborator -/

private def declPrelude : String :=
  "module InstDeclErr\n\
   structure IsMag {A : U 0} (op : A -> A -> A) : U 0 where\n\
     mag_l : Pi (x : A) -> op x x = op x x\n\
   end\n\
   structure IsCo {A : U 0} (op : A -> A -> A) : U 0 where\n\
     co_l : Pi (x : A) -> op x x = op x x;\n\
     co_r : Pi (x y : A) -> op x y = op x y\n\
   end\n\
   structure IsTri {A : U 0} (op : A -> A -> A) : U 0 where\n\
     tri_l : Pi (x : A) -> op x x = op x x;\n\
     tri_m : Pi (x : A) -> op x x = op x x;\n\
     tri_r : Pi (x y : A) -> op x y = op x y\n\
   end\n\
   def useMag {A : U 0} {op : A -> A -> A} [M : IsMag op] (x : A) : A := x\n"

private def coInst : String :=
  "instance def magOfCo {A : U 0} {op : A -> A -> A} [C : IsCo op] : IsMag op := IsMag_mk C.co_l\n"

private def declErrCode (body : String) : String :=
  match hygFile "InstDeclErr" (declPrelude ++ body) with
  | .ok _ => "ok"
  | .error (.elabErr (.instanceNotFound ..)) => "INSTANCE_NOT_FOUND"
  | .error (.elabErr (.instanceAmbiguous ..)) => "INSTANCE_AMBIGUOUS"
  | .error (.elabErr (.instanceDeclShape ..)) => "INSTANCE_DECL_SHAPE"
  | .error (.elabErr (.instanceNotHypothesis ..)) => "INSTANCE_NOT_HYPOTHESIS"
  | .error (.elabErr (.nameCapture ..)) => "NAME_CAPTURE"
  | .error (.parseOrGraph _) => "parse"
  | .error _ => "other"

-- Tier 3 fills a slot from a hypothesis that is a premise of a declared instance.
#guard declErrCode (coInst ++ "def ok {A : U 0} {op : A -> A -> A} [C : IsCo op] (x : A) : A := useMag x\n") == "ok"
-- Without the declaration, or with `def` in place of `instance def`, nothing fills it.
#guard declErrCode "def bad {A : U 0} {op : A -> A -> A} [C : IsCo op] (x : A) : A := useMag x\n" ==
  "INSTANCE_NOT_FOUND"
#guard declErrCode (coInst.replace "instance def" "def" ++
  "def bad {A : U 0} {op : A -> A -> A} [C : IsCo op] (x : A) : A := useMag x\n") == "INSTANCE_NOT_FOUND"
-- Tier 3 applies a declared instance to tier-1 candidates only, one level deep: a premise that
-- would itself need a declared instance is not searched for.
#guard declErrCode (coInst ++
  "instance def coOfTri {A : U 0} {op : A -> A -> A} [T : IsTri op] : IsCo op := IsCo_mk T.tri_l T.tri_r\n\
   def bad {A : U 0} {op : A -> A -> A} [T : IsTri op] (x : A) : A := useMag x\n") == "INSTANCE_NOT_FOUND"
-- ...and a parent projection of a hypothesis is a tier-1 candidate for a premise.
#guard declErrCode ("structure HasCo {A : U 0} (op : A -> A -> A) : U 0 extends IsCo op where\n\
     hc : Nat\n\
   end\n" ++ coInst ++
  "def ok {A : U 0} {op : A -> A -> A} [H : HasCo op] (x : A) : A := useMag x\n") == "ok"
-- Two declared instances that both match, in one tier: ambiguous, without an `ishprop_*` proof...
private def twoInsts : String :=
  coInst ++ "instance def magOfTri {A : U 0} {op : A -> A -> A} [T : IsTri op] : IsMag op := IsMag_mk T.tri_m\n"
#guard declErrCode (twoInsts ++
  "def bad {A : U 0} {op : A -> A -> A} [C : IsCo op] [T : IsTri op] (x : A) : A := useMag x\n") ==
  "INSTANCE_AMBIGUOUS"
-- ...and `{{e}}` chooses.
#guard declErrCode (twoInsts ++
  "def ok {A : U 0} {op : A -> A -> A} [C : IsCo op] [T : IsTri op] (x : A) : A := useMag {{magOfTri}} x\n") ==
  "ok"
-- With one of the premises absent, the other instance is the only match.
#guard declErrCode (twoInsts ++
  "def ok {A : U 0} {op : A -> A -> A} [T : IsTri op] (x : A) : A := useMag x\n") == "ok"
-- Tier 1 is decided in before tier 3: a hypothesis of the class wins over a declared instance.
#guard declErrCode (coInst ++
  "def ok {A : U 0} {op : A -> A -> A} [C : IsCo op] [M : IsMag op] (x : A) : A := useMag x\n") == "ok"
-- Tier 2: a declared instance without premises, at a slot whose class index it fixes.
private def firstInst : String :=
  "def first (x y : Nat) : Nat := x\n\
   instance def magFirst : IsMag first := IsMag_mk (fun x => <i> x)\n"
#guard declErrCode (firstInst ++ "def ok (x : Nat) : Nat := useMag x\n") == "ok"
-- ...two of them for one goal are ambiguous...
#guard declErrCode (firstInst ++ "def second (x y : Nat) : Nat := y\n\
   instance def magSecond : IsMag second := IsMag_mk (fun x => <i> x)\n\
   def bad (x : Nat) : Nat := useMag x\n") == "INSTANCE_AMBIGUOUS"
-- ...and tier 2 is decided in before tier 3.
#guard declErrCode (firstInst ++ coInst ++ "def ok [C : IsCo first] (x : Nat) : Nat := useMag x\n") == "ok"
-- A declared instance's parent projections are candidates of its tier.
#guard declErrCode ("structure IsBig {A : U 0} (op : A -> A -> A) : U 0 extends IsMag op where\n\
     big : Nat\n\
   end\n\
   def first (x y : Nat) : Nat := x\n\
   instance def bigFirst : IsBig first := IsBig_mk (IsMag_mk (fun x => <i> x)) zero\n\
   def ok (x : Nat) : Nat := useMag x\n") == "ok"
-- A declared instance takes only implicit and instance binders, and has a class type.
#guard declErrCode "instance def bad {A : U 0} {op : A -> A -> A} (C : IsCo op) : IsMag op := IsMag_mk C.co_l\n" ==
  "INSTANCE_DECL_SHAPE"
#guard declErrCode "instance def bad : Nat := zero\n" == "INSTANCE_DECL_SHAPE"
#guard declErrCode "instance def bad {A : U 0} {op : A -> A -> A} : IsCo op -> IsMag op := fun C => IsMag_mk C.co_l\n" ==
  "INSTANCE_DECL_SHAPE"
-- `instance` precedes `def` only, and is a keyword.
#guard declErrCode "instance theorem bad : Nat := zero\n" == "parse"
#guard declErrCode "def instance : Nat := zero\n" == "parse"
-- A tier-3 fill rooted at a hypothesis that an inner binder of its name shadows is a name capture,
-- so renaming an unrelated binder onto the hypothesis changes no verdict silently.
#guard declErrCode (coInst ++ "def ok {A : U 0} {op : A -> A -> A} [C : IsCo op] (x : A) : A :=\n\
    (fun (Y : Nat) => useMag x) zero\n") == "ok"
#guard declErrCode (coInst ++ "def bad {A : U 0} {op : A -> A -> A} [C : IsCo op] (x : A) : A :=\n\
    (fun (C : Nat) => useMag x) zero\n") == "NAME_CAPTURE"
-- A slot that unification solves with a declared instance applied to a hypothesis is admitted
-- (it is reported as `INSTANCE_NOT_HYPOTHESIS` without the shape check `instFillShapeE`).
private def solvedDecl : String :=
  "structure Box (n : Nat) : U 0 where\n  box_val : Nat;\n  box_two : Nat\nend\n\
   structure Crate (n : Nat) : U 0 where\n  crate_val : Nat;\n  crate_two : Nat\nend\n\
   instance def boxOfCrate [K : Crate zero] : Box zero := Box_mk K.crate_val K.crate_two\n\
   def get [B : Box zero] : Nat := B.box_val\n\
   def wit [B : Box zero] : get {{B}} = B.box_val := <i> B.box_val\n"
#guard declErrCode (solvedDecl ++ "def ok [K : Crate zero] : get {{boxOfCrate}} = (boxOfCrate {{K}}).box_val := wit\n") ==
  "ok"
-- ...and one it solves with a declared instance applied to a term outside the tiers is not.
#guard declErrCode (solvedDecl ++
  "def bad : get {{boxOfCrate {{Crate_mk zero zero}}}} = (boxOfCrate {{Crate_mk zero zero}}).box_val := wit\n") ==
  "INSTANCE_NOT_HYPOTHESIS"

end Feijoa.Surface.Tests
