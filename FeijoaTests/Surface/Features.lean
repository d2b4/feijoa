import FeijoaTests.Surface.Base

/-! # Surface Quotients, Structures, Sections, Pushouts, Shadowing `let` & Import Controls (§50–§57) -/

namespace Feijoa.Surface.Tests

open Feijoa.Frontend
open Feijoa.Frontend.Surface
open Feijoa.CLI
open Feijoa.CoreText

-- 50. Indirect-import type-alias unfolding (`Issue #50`):
--     A lambda, pair, path abstraction, or `let` checked against a type alias defined in a
--     transitively imported module (`Client` imports `TB`, `TB` imports `TA`) unfolds cleanly
--     even when `TA`/`TB` used unqualified alias names, when `Client` shadows those names,
--     or when `TB` is supplied via a cached core hint; the printed core checks again.
private def indTASrc : String :=
  "module IndTA\n\
   def MyNat : U 0 := Nat\n\
   def Fn : U 0 := MyNat -> MyNat\n\
   def Pt : U 0 := Path MyNat zero zero\n\
   def Pr : U 0 := Sigma (n : MyNat) * MyNat\n\
   def mkPr : Pr := (zero, succ zero)\n"

private def indTBSrc : String :=
  "module IndTB\n\
   import IndTA\n\
   def applyF (f : IndTA.Fn) : Nat := f zero\n\
   def applyFUnqual (f : Fn) : Nat := f zero\n\
   def usePt (p : IndTA.Pt) : Nat := zero\n\
   def usePr (p : IndTA.Pr) : Nat := fst p\n\
   def makePr : IndTA.Pr := IndTA.mkPr\n"

private def indClientSrc : String :=
  "module IndClient\n\
   import IndTB\n\
   def MyNat : U 0 := Bool\n\
   def Fn : U 0 := Bool\n\
   def t1 : Nat := IndTB.applyF (fun x => x)\n\
   def t1u : Nat := IndTB.applyFUnqual (fun x => x)\n\
   def t2 : Nat := IndTB.usePt (<i> zero)\n\
   def t3 : Nat := IndTB.usePr (zero, zero)\n\
   def t4 : Nat := let p := IndTB.makePr in fst p\n"

private def indFiles (clientSrc : String) : String → Option String
  | "IndTA" => some indTASrc
  | "IndTB" => some indTBSrc
  | "IndClient" => some clientSrc
  | _ => none

-- Positive check + printed core → `checkCoreFiles` round-trip + hint round-trip.
#guard match checkSurfaceFiles (indFiles indClientSrc) "IndClient" 128 with
  | .ok rep =>
      let coreMap : String → Option String := fun m =>
        match rep.coreReport.modules.find? (fun sm => modNameToPath sm.name == m) with
        | some sm => some (prettyCoreModule sm)
        | none => none
      let coreOk := match checkCoreFiles coreMap "IndClient" 128 with
        | .ok _ => true
        | .error _ => false
      let hintMap : ModName → Option CoreModule := fun m =>
        if modNameEq m ["IndClient".toList] then none
        else rep.coreReport.modules.find? (fun sm => modNameEq sm.name m)
      let hintOk := match checkSurfaceFilesWithHintsStrict (indFiles indClientSrc) hintMap "IndClient" 128 with
        | .ok _ => true
        | .error _ => false
      coreOk && hintOk
  | .error _ => false

-- Negative controls: direct visibility still forbids naming `IndTA.Fn`, and false witnesses
-- for `Pi`, `Path`, and `Sigma` are rejected with the exact expected errors.
#guard match checkSurfaceFiles (indFiles "module IndClient\nimport IndTB\ndef bad : IndTA.Fn := fun x => x\n") "IndClient" 128 with
  | .error (.elabErr (.unknownQualName _ _ _ m nm)) => m == ["IndTA".toList] && nm == "Fn".toList
  | _ => false
#guard match checkFiles (indFiles "module IndClient\nimport IndTB\ndef bad : Nat := IndTB.applyF (fun x => true)\n") "IndClient" 128 with
  | .error (.certErr (.coreErr (.kernelError _ _ _ .typeMismatch))) => true
  | _ => false
#guard match checkFiles (indFiles "module IndClient\nimport IndTB\ndef bad : Nat := IndTB.usePt (<i> succ zero)\n") "IndClient" 128 with
  | .error (.certErr (.coreErr (.kernelError _ _ _ .leftBoundaryMismatch))) => true
  | _ => false
#guard match checkFiles (indFiles "module IndClient\nimport IndTB\ndef bad : Nat := IndTB.usePr (true, zero)\n") "IndClient" 128 with
  | .error (.certErr (.coreErr (.kernelError _ _ _ .typeMismatch))) => true
  | _ => false

-- 51. Fragment `F6a` (`M10.2`) Set Quotients (`Quot A R`): surface elaboration, code reification,
--     omitted motive (`quotRec _`), `cases` tactic, `coeQuot`, printed core → `checkCoreFiles`
--     round-trip, negative diagnostics, and adversarial `Validate.lean` binder-hygiene controls.
private def m102QuotSurfaceSrc : String :=
  "module M102Quot\n\
   def SetQuot.{u, v} (A : U u) (R : A -> A -> U v) : U (max u v) := Quot A (x y. R x y)\n\
   def Q : U 0 := Quot Bool (x y. Unit)\n\
   def qTrue : Q := quotIn true\n\
   def qFalse : Q := quotIn false\n\
   def qEq : qTrue = qFalse := <i> quotEq true false tt i\n\
   def qSq : Path (qTrue = qFalse) qEq qEq := <i> <j> quotTrunc qTrue qFalse qEq qEq i j\n\
   def qElim (q : Q) : Unit :=\n\
     quotRec _ (_. tt)\n\
       (fun a0 a1 r => <i> tt)\n\
       (fun x y p q2 cx cy cp cq => <i> <j> tt)\n\
       q\n\
   theorem qElimTac (q : Q) : Unit := by {\n\
     cases q;\n\
     exact tt;\n\
     intro a0 a1 r; exact <i> tt;\n\
     intro x y p q2 cx cy cp cq; exact <i> <j> tt\n\
   }\n\
   def qCoe (q : Q) : Q := coeQuot (_. Bool, (x y. Unit)) 0 1 q\n\
   theorem qElimBeta : qElim qTrue = tt := <i> tt\n\
   theorem qCoeRefl (q : Q) : coeQuot (_. Bool, (x y. Unit)) 0 0 q = q := <i> q\n"

-- 51a. Positive surface check + printed core → `checkCoreFiles` round-trip
#guard match checkSurfaceFiles (fun m => if m == "M102Quot" then some m102QuotSurfaceSrc else none) "M102Quot" 128 with
  | .ok rep =>
      rep.coreReport.decls.all (fun d => d.assumptions.isEmpty) &&
      match rep.coreReport.modules with
      | [sm] =>
          match checkCoreFiles (fun m => if m == "M102Quot" then some (prettyCoreModule sm) else none) "M102Quot" 128 with
          | .ok _ => true
          | .error _ => false
      | _ => false
  | .error _ => false

-- 51b. Negative surface elaboration (`NOT_QUOT`) and kernel boundary/type diagnostics
#guard match checkSurfaceFiles (fun m => if m == "BadQ1" then some "module BadQ1\ndef bad : Nat := quotIn zero\n" else none) "BadQ1" 64 with
  | .error (.elabErr (.expectedQuot _ _ _)) => true
  | _ => false
#guard match checkSurfaceFiles (fun m => if m == "BadQ2" then some "module BadQ2\ndef bad : Nat := quotEq zero zero tt 0\n" else none) "BadQ2" 64 with
  | .error (.elabErr (.expectedQuot _ _ _)) => true
  | _ => false
#guard match checkSurfaceFiles (fun m => if m == "BadQ3" then some "module BadQ3\ndef bad (p : Path Nat zero zero) : Nat := quotTrunc zero zero p p 0 0\n" else none) "BadQ3" 64 with
  | .error (.elabErr (.expectedQuot _ _ _)) => true
  | _ => false
#guard match checkSurfaceFiles (fun m => if m == "BadQ4" then some "module BadQ4\ndef bad (n : Nat) : Unit := quotRec _ (_. tt) (fun a b r => <i> tt) (fun x y p q cx cy cp cq => <i> <j> tt) n\n" else none) "BadQ4" 64 with
  | .error (.elabErr (.expectedQuot _ _ _)) => true
  | _ => false
#guard match checkFiles (fun m => if m == "BadQ5" then some "module BadQ5\ndef bad : Path (Quot Bool (x y. Unit)) (quotIn true) (quotIn true) := <i> quotEq true false tt i\n" else none) "BadQ5" 64 with
  | .error (.certErr (.coreErr (.kernelError _ _ _ .rightBoundaryMismatch))) => true
  | _ => false

-- 51c. Adversarial kernel-valid `Validate.lean` bypass pairs for `Quot` / `cQuot` / `quotIn` /
--      `quotEq` / `quotTrunc` / `quotRec` / `coeQuot` + zeta-`let` capture under 2-sided binders.
-- 51c.1 Swapped relation binders in `Quot A (x y. R)` (statement tampering)
private def advQuotSwapSurface : SurfaceModule := mustParseSurface
  "module AdvQuotSwap\n\
   theorem t (q : Quot Nat (x y. Path Nat x zero)) : Unit := tt\n"
private def advQuotSwapCore : CoreModule := mustParseCore
  "module AdvQuotSwap\n\
   theorem t : Pi (q : Quot Nat (x y. PathP (_. Nat) y zero)) -> Unit := fun (q : Quot Nat (x y. PathP (_. Nat) y zero)) => tt\n"
#guard coreChecksOk advQuotSwapCore
#guard hygVerdict advQuotSwapSurface advQuotSwapCore == 2

-- 51c.2 Swapped relation binders in `cQuot` (transparent `def` body tampering)
private def advCQuotSwapSurface : SurfaceModule := mustParseSurface
  "module AdvCQuotSwap\n\
   def q : U 0 := cQuot (cNat 0) (x y. cPathP (_. cNat 0) x zero)\n"
private def advCQuotSwapCore : CoreModule := mustParseCore
  "module AdvCQuotSwap\n\
   def q : U 0 := cQuot (cNat 0) (x y. cPathP (_. cNat 0) y zero)\n"
#guard coreChecksOk advCQuotSwapCore
#guard hygVerdict advCQuotSwapSurface advCQuotSwapCore == 1

-- 51c.3 Tampered `quotIn` argument in transparent `def` body
private def advQuotInSurface : SurfaceModule := mustParseSurface
  "module AdvQuotIn\n\
   def q : Quot Nat (x y. Unit) := quotIn (succ zero)\n"
private def advQuotInCore : CoreModule := mustParseCore
  "module AdvQuotIn\n\
   def q : Quot Nat (x y. Unit) := quotIn zero\n"
#guard coreChecksOk advQuotInCore
#guard hygVerdict advQuotInSurface advQuotInCore == 1

-- 51c.4 Tampered `quotEq` dimension (`i` -> `0`) in transparent `def` body
private def advQuotEqDimSurface : SurfaceModule := mustParseSurface
  "module AdvQuotEqDim\n\
   def p : Path (Quot Nat (x y. Unit)) (quotIn zero) (quotIn zero) := <i> quotEq zero zero tt i\n"
private def advQuotEqDimCore : CoreModule := mustParseCore
  "module AdvQuotEqDim\n\
   def p : PathP (_. Quot Nat (x y. Unit)) (quotIn zero) (quotIn zero) := <i> quotEq zero zero tt 0\n"
#guard coreChecksOk advQuotEqDimCore
#guard hygVerdict advQuotEqDimSurface advQuotEqDimCore == 1

-- 51c.5 Swapped `quotTrunc` dimensions (`i j` -> `j i`) in transparent `def` body
private def advQuotTruncDimSurface : SurfaceModule := mustParseSurface
  "module AdvQuotTruncDim\n\
   def sq : Path (Path (Quot Nat (x y. Unit)) (quotIn zero) (quotIn zero)) (<i> quotIn zero) (<i> quotIn zero) :=\n\
     <i> <j> quotTrunc (quotIn zero) (quotIn zero) (<k> quotIn zero) (<k> quotIn zero) i j\n"
private def advQuotTruncDimCore : CoreModule := mustParseCore
  "module AdvQuotTruncDim\n\
   def sq : PathP (_. PathP (_. Quot Nat (x y. Unit)) (quotIn zero) (quotIn zero)) (<i> quotIn zero) (<i> quotIn zero) :=\n\
     <i> <j> quotTrunc (quotIn zero) (quotIn zero) (<k> quotIn zero) (<k> quotIn zero) j i\n"
#guard coreChecksOk advQuotTruncDimCore
#guard hygVerdict advQuotTruncDimSurface advQuotTruncDimCore == 1

-- 51c.6 Tampered `quotRec` branch (dropping `quotRec` or altering `f` under omitted motive `_`)
private def advQuotRecDropSurface : SurfaceModule := mustParseSurface
  "module AdvQuotRecDrop\n\
   def f (q : Quot Bool (x y. Unit)) : Unit :=\n\
     quotRec _ (_. tt) (fun a0 a1 r => <i> tt) (fun x y p q2 cx cy cp cq => <i> <j> tt) q\n"
private def advQuotRecDropCore : CoreModule := mustParseCore
  "module AdvQuotRecDrop\n\
   def f : Pi (q : Quot Bool (x y. Unit)) -> Unit := fun (q : Quot Bool (x y. Unit)) => tt\n"
#guard coreChecksOk advQuotRecDropCore
#guard hygVerdict advQuotRecDropSurface advQuotRecDropCore == 1

-- 51c.7 Tampered `coeQuot` endpoints (`0 1` -> `0 0`) in transparent `def` body
private def advCoeQuotEndSurface : SurfaceModule := mustParseSurface
  "module AdvCoeQuotEnd\n\
   def f (q : Quot Nat (x y. Unit)) : Quot Nat (x y. Unit) := coeQuot (i. Nat, (x y. Unit)) 0 1 q\n"
private def advCoeQuotEndCore : CoreModule := mustParseCore
  "module AdvCoeQuotEnd\n\
   def f : Pi (q : Quot Nat (x y. Unit)) -> Quot Nat (x y. Unit) :=\n\
     fun (q : Quot Nat (x y. Unit)) => coeQuot (i. Nat, (x y. Unit)) 0 0 q\n"
#guard coreChecksOk advCoeQuotEndCore
#guard hygVerdict advCoeQuotEndSurface advCoeQuotEndCore == 1

-- 51c.8 Adversarial zeta-`let` capture under `Quot` 2-binder `(x y. R)` (must be shadowed by `Ctx.bind`)
private def advQuotLetCapSurface : SurfaceModule := mustParseSurface
  "module AdvQuotLetCap\n\
   def f (a : Nat) : U 0 := let v := a in Quot Nat (x a. Path Nat x v)\n"
private def advQuotLetCapCore : CoreModule := mustParseCore
  "module AdvQuotLetCap\n\
   def f : Pi (a : Nat) -> U 0 := fun (a : Nat) => cQuot (cNat 0) (x a. cPathP (_. cNat 0) x a)\n"
#guard coreChecksOk advQuotLetCapCore
#guard hygVerdict advQuotLetCapSurface advQuotLetCapCore == 1
#guard match hygFile "AdvQuotLetCapE"
    "module AdvQuotLetCapE\n\
     def f (a : Nat) : U 0 := let v := a in Quot Nat (x a. Path Nat x v)\n" with
  | .ok _ => true
  | _ => false

-- 51c.9 Adversarial zeta-`let` capture under `quotRec` point-branch binder `(a. f)` (100% kernel-valid!)
private def advQuotRecLetCapSurface : SurfaceModule := mustParseSurface
  "module AdvQuotRecLetCap\n\
   def f (a : Nat) (q : Quot Nat (x y. Empty)) : Quot Nat (x y. Empty) :=\n\
     let v := a in\n\
     quotRec (_. Quot Nat (x y. Empty)) (a. quotIn v)\n\
       (fun a0 a1 r => emptyRec _ r)\n\
       (fun x y p q2 cx cy cp cq => <i> <j> quotTrunc cx cy cp cq i j)\n\
       q\n"
private def advQuotRecLetCapCore : CoreModule := mustParseCore
  "module AdvQuotRecLetCap\n\
   def f : Pi (a : Nat) -> Pi (q : Quot Nat (x y. Empty)) -> Quot Nat (x y. Empty) :=\n\
     fun (a : Nat) => fun (q : Quot Nat (x y. Empty)) =>\n\
       quotRec (_. Quot Nat (x y. Empty)) (a. quotIn a)\n\
         (fun (a0 : Nat) => fun (a1 : Nat) => fun (r : Empty) =>\n\
           emptyRec (_. PathP (_. Quot Nat (x y. Empty)) (quotIn a0) (quotIn a1)) r)\n\
         (fun (x : Quot Nat (x y. Empty)) => fun (y : Quot Nat (x y. Empty)) =>\n\
          fun (p : PathP (_. Quot Nat (x y. Empty)) x y) =>\n\
          fun (q2 : PathP (_. Quot Nat (x y. Empty)) x y) =>\n\
          fun (cx : Quot Nat (x y. Empty)) => fun (cy : Quot Nat (x y. Empty)) =>\n\
          fun (cp : PathP (_. Quot Nat (x y. Empty)) cx cy) =>\n\
          fun (cq : PathP (_. Quot Nat (x y. Empty)) cx cy) =>\n\
            <i> <j> quotTrunc cx cy cp cq i j)\n\
         q\n"
#guard coreChecksOk advQuotRecLetCapCore
#guard hygVerdict advQuotRecLetCapSurface advQuotRecLetCapCore == 1
-- Note: `emptyRec _ r`'s inferred motive `Path _ (quotIn v) (quotIn v)` depends on `v`, so core has
-- `a` for `v` under the binder `a`. With numbers the two are different variables (ADR-31).
#guard match hygFile "AdvQuotRecLetCapE"
    "module AdvQuotRecLetCapE\n\
     def f (a : Nat) (q : Quot Nat (x y. Empty)) : Quot Nat (x y. Empty) :=\n\
       let v := a in\n\
       quotRec (_. Quot Nat (x y. Empty)) (a. quotIn v)\n\
         (fun a0 a1 r => emptyRec _ r)\n\
         (fun x y p q2 cx cy cp cq => <i> <j> quotTrunc cx cy cp cq i j)\n\
         q\n" with
  | .ok _ => true
  | _ => false

-- 51c.10 Adversarial zeta-`let` capture under `coeQuot` binder `(i. A, (x y. R))` (100% kernel-valid!)
private def advCoeQuotLetCapSurface : SurfaceModule := mustParseSurface
  "module AdvCoeQuotLetCap\n\
   def f (a : Nat) (q : Quot Nat (x a. Path Nat x a)) : Quot Nat (x a. Path Nat x a) :=\n\
     let v := a in coeQuot (i. Nat, (x a. Path Nat x v)) 0 0 q\n"
private def advCoeQuotLetCapCore : CoreModule := mustParseCore
  "module AdvCoeQuotLetCap\n\
   def f : Pi (a : Nat) -> Pi (q : Quot Nat (x a. PathP (_. Nat) x a)) -> Quot Nat (x a. PathP (_. Nat) x a) :=\n\
     fun (a : Nat) => fun (q : Quot Nat (x a. PathP (_. Nat) x a)) =>\n\
       coeQuot (i. Nat, (x a. PathP (_. Nat) x a)) 0 0 q\n"
#guard coreChecksOk advCoeQuotLetCapCore
#guard hygVerdict advCoeQuotLetCapSurface advCoeQuotLetCapCore == 1
-- Without capture, the text has the wrong type.
#guard match hygFile "AdvCoeQuotLetCapE"
    "module AdvCoeQuotLetCapE\n\
     def f (a : Nat) (q : Quot Nat (x a. Path Nat x a)) : Quot Nat (x a. Path Nat x a) :=\n\
       let v := a in coeQuot (i. Nat, (x a. Path Nat x v)) 0 0 q\n" with
  | .error (.certErr (.coreErr (.kernelError _ _ _ .typeMismatch))) => true
  | _ => false

/-! ## 52. Named Structures (`structure` / `extends` / `.field`) & Adversarial Validation (`M10.3`) -/

private def m103StructBaseSrc : String :=
  "module M103Base\n\
   structure EmptyS : U 0 where end\n\
   structure Box (A : U 0) : U 0 where val : A end\n\
   structure Magma.{u} : U (succ u) where\n\
     carrier : U u;\n\
     op : carrier -> carrier -> carrier;\n\
   end\n\
   structure Parent (A : U 0) : U 0 where\n\
     init : A;\n\
     step : A -> A\n\
   end\n\
   structure Child (A : U 0) : U 0 extends Parent A where\n\
     extra : A\n\
   end\n\
   structure Left (A : U 0) : U 0 extends Parent A where ltag : Bool end\n\
   structure Right (A : U 0) : U 0 extends Parent A where rtag : Bool end\n\
   structure Diamond (A : U 0) : U 0 extends Left A, Right A where dtag : Nat end\n\
   structure SelfParam (self : Nat) : U 0 where eq : Path Nat self self end\n"

private def m103StructClientSrc : String :=
  "module M103Client\n\
   import M103Base\n\
   def e0 : EmptyS := EmptyS_mk\n\
   def b0 : Box Nat := Box_mk 42\n\
   theorem box_val : b0.val = 42 := <i> 42\n\
   def add (m n : Nat) : Nat := match m with | zero => n | succ k => succ (add k n) end\n\
   def natMagma : Magma.{0} := Magma_mk Nat add\n\
   theorem magma_eval : natMagma.op 2 3 = 5 := <i> 5\n\
   def c0 : Child Nat := Child_mk (Parent_mk 1 (fun n => succ n)) 9\n\
   theorem child_inherited : c0.step c0.init = 2 := <i> 2\n\
   theorem child_parent_proj : (Child_toParent c0).init = 1 := <i> 1\n\
   def d0 : Diamond Nat :=\n\
     Diamond_mk (Left_mk (Parent_mk 1 (fun n => succ n)) true)\n\
                (Right_mk (Parent_mk 2 (fun n => succ n)) false) 7\n\
   theorem diamond_disambig : (d0.toLeft.init = 1) * (d0.toRight.init = 2) := (<i> 1, <i> 2)\n\
   theorem diamond_unique : (d0.ltag = true) * (d0.rtag = false) := (<i> true, <i> false)\n\
   def sp0 : SelfParam 3 := SelfParam_mk (<i> 3)\n\
   theorem sp0_eq : sp0.eq = (<i> 3) := <j> <i> 3\n\
   def localShadowProj (Box_val : Box Nat -> Nat) (b : Box Nat) : Nat := b.val\n\
   theorem localShadowProj_ok : localShadowProj (fun _ => 99) (Box_mk 5) = 5 := <i> 5\n"

-- 52a. Positive cross-module surface check + printed core → `checkCoreFiles` + strict hint round-trip
private def m103Files : ModulePath → Option String
  | "M103Base" => some m103StructBaseSrc
  | "M103Client" => some m103StructClientSrc
  | _ => none

#guard match checkSurfaceFiles m103Files "M103Client" 128 with
  | .ok rep =>
      rep.coreReport.decls.all (fun d => d.assumptions.isEmpty) &&
      (match rep.coreReport.modules with
       | [smBase, smClient] =>
           let coreFiles : ModulePath → Option String
             | "M103Base" => some (prettyCoreModule smBase)
             | "M103Client" => some (prettyCoreModule smClient)
             | _ => none
           let coreOk := match checkCoreFiles coreFiles "M103Client" 128 with
             | .ok _ => true | .error _ => false
           let hintOk := match checkSurfaceFilesWithHintsStrict m103Files
               (fun m => if m == ["M103Base".toList] then some smBase else if m == ["M103Client".toList] then some smClient else none)
               "M103Client" 128 with
             | .ok _ => true | .error _ => false
           coreOk && hintOk
       | _ => false)
  | .error _ => false

-- 52b. Negative diagnostics: NOT_STRUCT, UNKNOWN_FIELD, AMBIGUOUS_FIELD, UNKNOWN_QUAL_NAME,
--      and parser rejections (wildcard/duplicate params & fields, field colliding with param).
#guard match checkSurfaceFiles (fun m => if m == "BadS1" then some
    "module BadS1\ndef bad (n : Nat) : Nat := n.x\n" else none) "BadS1" 64 with
  | .error (.elabErr (.expectedStruct _ _ _)) => true
  | _ => false

#guard match checkSurfaceFiles (fun m => if m == "BadS2" then some
    "module BadS2\ndef NotAStruct : U 0 := Sigma (x : Nat) * Nat\ndef bad (p : NotAStruct) : Nat := p.x\n" else none) "BadS2" 64 with
  | .error (.elabErr (.expectedStruct _ _ _)) => true
  | _ => false

#guard match checkSurfaceFiles (fun m => if m == "BadS3" then some
    "module BadS3\nstructure P : U 0 where a : Nat end\ndef bad (p : P) : Nat := p.nope\n" else none) "BadS3" 64 with
  | .error (.elabErr (.unknownField _ _ _ _ _)) => true
  | _ => false

#guard match checkSurfaceFiles (fun m => if m == "BadS4" then some
    "module BadS4\n\
     structure Base : U 0 where x : Nat end\n\
     structure L : U 0 extends Base where l : Bool end\n\
     structure R : U 0 extends Base where r : Bool end\n\
     structure D : U 0 extends L, R where d : Nat end\n\
     def bad (d : D) : Nat := d.x\n" else none) "BadS4" 64 with
  | .error (.elabErr (.ambiguousField _ _ _ _ _)) => true
  | _ => false

-- Structures that extend two at each level: the ways up to a field double, and following each took 4 s at 20 levels.
private def diamonds (n : Nat) (e : String) : String :=
  "module Diamonds\nstructure A0 : U 0 where x : Nat end\nstructure B0 : U 0 where y : Nat end\n" ++
  String.join ((List.range n).map fun i =>
    s!"structure A{i + 1} : U 0 extends A{i}, B{i} where a{i} : Nat end\n\
       structure B{i + 1} : U 0 extends A{i}, B{i} where b{i} : Nat end\n") ++
  s!"def f (s : A{n}) : Nat := s.{e}\n"
private def diamondField (e : String) : String :=
  match checkSurfaceFiles (fun m => if m == "Diamonds" then some (diamonds 40 e) else none) "Diamonds" 1024 with
  | .ok _ => "ok"
  | .error (.elabErr (.unknownField ..)) => "unknown"
  | .error (.elabErr (.ambiguousField ..)) => "ambiguous"
  | .error _ => "other"
#guard diamondField "x" == "ambiguous"
#guard diamondField "nothing" == "unknown"
#guard diamondField "a39" == "ok"
#guard diamondField "b38" == "ok"

#guard match checkSurfaceFiles (fun m => if m == "BadS5" then some
    "module BadS5\ndef bad : Nat := NoSuchMod.Fn\n" else none) "BadS5" 64 with
  | .error (.elabErr (.unknownQualName _ _ _ _ _)) => true
  | _ => false

#guard match parseSurfaceChars "module BadP1\nstructure S (_ : Nat) : U 0 where x : Nat end\n".toList with
  | .error (.expectedIdent _) => true | _ => false
#guard match parseSurfaceChars "module BadP2\nstructure S (a a : Nat) : U 0 where x : Nat end\n".toList with
  | .error (.duplicateParam _ nm) => nm == "a".toList | _ => false
#guard match parseSurfaceChars "module BadP3\nstructure S : U 0 where _ : Nat end\n".toList with
  | .error (.expectedIdent _) => true | _ => false
#guard match parseSurfaceChars "module BadP4\nstructure S : U 0 where x : Nat; x : Bool end\n".toList with
  | .error (.duplicateParam _ nm) => nm == "x".toList | _ => false
#guard match parseSurfaceChars "module BadP5\nstructure S (x : Nat) : U 0 where x : Nat end\n".toList with
  | .error (.duplicateParam _ nm) => nm == "x".toList | _ => false

-- 52c. Adversarial kernel-valid `Validate.lean` bypass pairs for `structure` / `.field`
private def advPairHeaderSurface (m : String) : String :=
  "module " ++ m ++ "\nstructure Pair : U 0 where a : Nat; b : Nat end\n"

private def advPairHeaderCore (m : String) : String :=
  "module " ++ m ++ "\n\
   def Pair : U 0 := cSigma (a : cNat 0) * cNat 0\n\
   def Pair_mk : Pi (a : Nat) -> Pi (b : Nat) -> El Pair := fun (a : Nat) => fun (b : Nat) => (a, b)\n\
   def Pair_a : Pi (self : El Pair) -> Nat := fun (self : El Pair) => fst self\n\
   def Pair_b : Pi (self : El Pair) -> Nat := fun (self : El Pair) => snd self\n"

-- 52c.1 Forged projection picking the wrong field of the same type (`Pair_b` for `p.a`)
private def advProjWrongFieldSurface : SurfaceModule := mustParseSurface
  (advPairHeaderSurface "AdvProjWrongField" ++ "def f (p : Pair) : Nat := p.a\n")
private def advProjWrongFieldCore : CoreModule := mustParseCore
  (advPairHeaderCore "AdvProjWrongField" ++ "def f : Pi (p : El Pair) -> Nat := fun (p : El Pair) => AdvProjWrongField.Pair_b p\n")
#guard coreChecksOk advProjWrongFieldCore
#guard hygVerdict advProjWrongFieldSurface advProjWrongFieldCore == 1

-- 52c.2 Forged projection dropping `.field` and returning another variable of the same type
private def advProjDropSurface : SurfaceModule := mustParseSurface
  (advPairHeaderSurface "AdvProjDrop" ++ "def f (p : Pair) (n : Nat) : Nat := p.a\n")
private def advProjDropCore : CoreModule := mustParseCore
  (advPairHeaderCore "AdvProjDrop" ++ "def f : Pi (p : El Pair) -> Pi (n : Nat) -> Nat := fun (p : El Pair) => fun (n : Nat) => n\n")
#guard coreChecksOk advProjDropCore
#guard hygVerdict advProjDropSurface advProjDropCore == 1

-- 52c.3 Forged ambiguous diamond projection bypassing `AMBIGUOUS_FIELD`
private def advProjDiamondSurface : SurfaceModule := mustParseSurface
  "module AdvProjDiamond\n\
   structure Base : U 0 where x : Nat end\n\
   structure L : U 0 extends Base where l : Bool end\n\
   structure R : U 0 extends Base where r : Bool end\n\
   structure D : U 0 extends L, R where d : Nat end\n\
   def f (d : D) : Nat := d.x\n"
private def advProjDiamondCore : CoreModule := mustParseCore
  "module AdvProjDiamond\n\
   def Base : U 0 := cNat 0\n\
   def Base_mk : Pi (x : Nat) -> El Base := fun (x : Nat) => x\n\
   def Base_x : Pi (self : El Base) -> Nat := fun (self : El Base) => self\n\
   def L : U 0 := cSigma (toBase : Base) * cBool 0\n\
   def L_mk : Pi (toBase : El Base) -> Pi (l : Bool) -> El L := fun (toBase : El Base) => fun (l : Bool) => (toBase, l)\n\
   def L_toBase : Pi (self : El L) -> El Base := fun (self : El L) => fst self\n\
   def L_l : Pi (self : El L) -> Bool := fun (self : El L) => snd self\n\
   def R : U 0 := cSigma (toBase : Base) * cBool 0\n\
   def R_mk : Pi (toBase : El Base) -> Pi (r : Bool) -> El R := fun (toBase : El Base) => fun (r : Bool) => (toBase, r)\n\
   def R_toBase : Pi (self : El R) -> El Base := fun (self : El R) => fst self\n\
   def R_r : Pi (self : El R) -> Bool := fun (self : El R) => snd self\n\
   def D : U 0 := cSigma (toL : L) * cSigma (toR : R) * cNat 0\n\
   def D_mk : Pi (toL : El L) -> Pi (toR : El R) -> Pi (d : Nat) -> El D := fun (toL : El L) => fun (toR : El R) => fun (d : Nat) => (toL, (toR, d))\n\
   def D_toL : Pi (self : El D) -> El L := fun (self : El D) => fst self\n\
   def D_toR : Pi (self : El D) -> El R := fun (self : El D) => fst (snd self)\n\
   def D_d : Pi (self : El D) -> Nat := fun (self : El D) => snd (snd self)\n\
   def f : Pi (d : El D) -> Nat := fun (d : El D) => AdvProjDiamond.Base_x (AdvProjDiamond.L_toBase (AdvProjDiamond.D_toL d))\n"
#guard coreChecksOk advProjDiamondCore
#guard hygVerdict advProjDiamondSurface advProjDiamondCore == 1

-- 52c.4 Forged raw `fst p` instead of declared qualified projection `Pair_a p`
private def advProjRawFstSurface : SurfaceModule := mustParseSurface
  (advPairHeaderSurface "AdvProjRawFst" ++ "def f (p : Pair) : Nat := p.a\n")
private def advProjRawFstCore : CoreModule := mustParseCore
  (advPairHeaderCore "AdvProjRawFst" ++ "def f : Pi (p : El Pair) -> Nat := fun (p : El Pair) => fst p\n")
#guard coreChecksOk advProjRawFstCore
#guard hygVerdict advProjRawFstSurface advProjRawFstCore == 1

-- 52c.5 Forged wrong receiver (`q` instead of `p`) on `.a`
private def advProjWrongRecvSurface : SurfaceModule := mustParseSurface
  (advPairHeaderSurface "AdvProjWrongRecv" ++ "def f (p q : Pair) : Nat := p.a\n")
private def advProjWrongRecvCore : CoreModule := mustParseCore
  (advPairHeaderCore "AdvProjWrongRecv" ++ "def f : Pi (p : El Pair) -> Pi (q : El Pair) -> Nat := fun (p : El Pair) => fun (q : El Pair) => AdvProjWrongRecv.Pair_a q\n")
#guard coreChecksOk advProjWrongRecvCore
#guard hygVerdict advProjWrongRecvSurface advProjWrongRecvCore == 1

-- 52c.6 Forged statement tampering on `.field` (`p.a` swapped to `p.b` in theorem type)
private def advProjStmtSwapSurface : SurfaceModule := mustParseSurface
  (advPairHeaderSurface "AdvProjStmtSwap" ++ "theorem t (p : Pair) : Path Nat p.a p.a := <i> p.a\n")
private def advProjStmtSwapCore : CoreModule := mustParseCore
  (advPairHeaderCore "AdvProjStmtSwap" ++
   "theorem t : Pi (p : El Pair) -> PathP (_. Nat) (AdvProjStmtSwap.Pair_b p) (AdvProjStmtSwap.Pair_b p) :=\n\
    fun (p : El Pair) => <i> AdvProjStmtSwap.Pair_b p\n")
#guard coreChecksOk advProjStmtSwapCore
#guard hygVerdict advProjStmtSwapSurface advProjStmtSwapCore == 2

-- 52c.7 Forged swapped projection body in expanded `structure` declaration (`Pair_a` returning `snd self`)
private def advStructBodySwapSurface : SurfaceModule := mustParseSurface (advPairHeaderSurface "AdvStructBodySwap")
private def advStructBodySwapCore : CoreModule := mustParseCore
  "module AdvStructBodySwap\n\
   def Pair : U 0 := cSigma (a : cNat 0) * cNat 0\n\
   def Pair_mk : Pi (a : Nat) -> Pi (b : Nat) -> El Pair := fun (a : Nat) => fun (b : Nat) => (a, b)\n\
   def Pair_a : Pi (self : El Pair) -> Nat := fun (self : El Pair) => snd self\n\
   def Pair_b : Pi (self : El Pair) -> Nat := fun (self : El Pair) => snd self\n"
#guard coreChecksOk advStructBodySwapCore
#guard hygVerdict advStructBodySwapSurface advStructBodySwapCore == 1

-- 52c.8 Adversarial zeta-`let` capture under `.proj` receiver (100% kernel-valid forged core!)
private def advProjLetCapSurface : SurfaceModule := mustParseSurface
  (advPairHeaderSurface "AdvProjLetCap" ++ "def f (p : Pair) : Pair -> Nat := let v := p in fun (p : Pair) => v.a\n")
private def advProjLetCapCore : CoreModule := mustParseCore
  (advPairHeaderCore "AdvProjLetCap" ++ "def f : Pi (p : El Pair) -> Pi (p : El Pair) -> Nat := fun (p : El Pair) => fun (p : El Pair) => AdvProjLetCap.Pair_a p\n")
#guard coreChecksOk advProjLetCapCore
#guard hygVerdict advProjLetCapSurface advProjLetCapCore == 1
#guard match hygFile "AdvProjLetCapE"
    (advPairHeaderSurface "AdvProjLetCapE" ++
     "def f (p : Pair) : Pair -> Nat := let v := p in fun (p : Pair) => v.a\n\
      theorem ok : f (Pair_mk 2 0) (Pair_mk 0 0) = 2 := <i> 2\n") with
  | .ok rep => rep.coreReport.decls.length == 6
  | .error _ => false
#guard match hygFile "AdvProjLetCapFalse"
    (advPairHeaderSurface "AdvProjLetCapFalse" ++
     "def f (p : Pair) : Pair -> Nat := let v := p in fun (p : Pair) => v.a\n\
      theorem bogus : f (Pair_mk 2 0) (Pair_mk 0 0) = 0 := <i> 0\n") with
  | .error (.certErr (.coreErr _)) => true
  | _ => false
#guard match hygFile "AdvProjLetCapDepE"
    (advPairHeaderSurface "AdvProjLetCapDepE" ++
     "def f (p : Pair) : Pair -> Path Nat p.a p.a := let v := p in fun (p : Pair) => <i> v.a\n") with
  | .ok _ => true
  | _ => false

-- 52c.9 Adversarial local variable shadowing `Pair_a` (forged unqualified `Pair_a p` captured by param!)
private def advProjLocalCapSurface : SurfaceModule := mustParseSurface
  (advPairHeaderSurface "AdvProjLocalCap" ++ "def f (Pair_a : Pair -> Nat) (p : Pair) : Nat := p.a\n")
private def advProjLocalCapCore : CoreModule := mustParseCore
  (advPairHeaderCore "AdvProjLocalCap" ++
   "def f : Pi (Pair_a : Pi (_ : El Pair) -> Nat) -> Pi (p : El Pair) -> Nat :=\n\
    fun (Pair_a : Pi (_ : El Pair) -> Nat) => fun (p : El Pair) => Pair_a p\n")
#guard coreChecksOk advProjLocalCapCore
#guard hygVerdict advProjLocalCapSurface advProjLocalCapCore == 1

-- 52c.10 Forged wrong chain step on inherited `.field` (bypassing `Child_toParent c` with another `Parent`)
private def advProjChainSkipSurface : SurfaceModule := mustParseSurface
  "module AdvProjChainSkip\n\
   structure Parent : U 0 where x : Nat end\n\
   structure Child : U 0 extends Parent where y : Nat end\n\
   def f (c : Child) (p : Parent) : Nat := c.x\n"
private def advProjChainSkipCore : CoreModule := mustParseCore
  "module AdvProjChainSkip\n\
   def Parent : U 0 := cNat 0\n\
   def Parent_mk : Pi (x : Nat) -> El Parent := fun (x : Nat) => x\n\
   def Parent_x : Pi (self : El Parent) -> Nat := fun (self : El Parent) => self\n\
   def Child : U 0 := cSigma (toParent : Parent) * cNat 0\n\
   def Child_mk : Pi (toParent : El Parent) -> Pi (y : Nat) -> El Child := fun (toParent : El Parent) => fun (y : Nat) => (toParent, y)\n\
   def Child_toParent : Pi (self : El Child) -> El Parent := fun (self : El Child) => fst self\n\
   def Child_y : Pi (self : El Child) -> Nat := fun (self : El Child) => snd self\n\
   def f : Pi (c : El Child) -> Pi (p : El Parent) -> Nat := fun (c : El Child) => fun (p : El Parent) => AdvProjChainSkip.Parent_x p\n"
#guard coreChecksOk advProjChainSkipCore
#guard hygVerdict advProjChainSkipSurface advProjChainSkipCore == 1

-- 52c.11 Issue #154: a projection swapped between two structures whose fields have the same types
-- in the same order. Both elaborate to the same transparent `Σ`, so the kernel accepts the swap,
-- and the matcher (`Numbered.projs`) does not tie a projection to its receiver's structure. The `hygVerdict`
-- guard records that gap and flips when the validator checks projections against their receiver;
-- the `coreChecksOk` guard shows the kernel accepts the forged module. No
-- `feijoa` command reads hints, so none can be made to accept it.
private def i154Core : CoreModule := mustParseCore
  "module I154\n\
   def Pair1 : U 0 := cSigma (val : cNat 0) * cNat 0\n\
   def Pair1_mk : Pi (val : Nat) -> Pi (other1 : Nat) -> El Pair1 := fun (val : Nat) => fun (other1 : Nat) => (val, other1)\n\
   def Pair1_val : Pi (self : El Pair1) -> Nat := fun (self : El Pair1) => fst self\n\
   def Pair1_other1 : Pi (self : El Pair1) -> Nat := fun (self : El Pair1) => snd self\n\
   def Pair2 : U 0 := cSigma (other2 : cNat 0) * cNat 0\n\
   def Pair2_mk : Pi (other2 : Nat) -> Pi (val : Nat) -> El Pair2 := fun (other2 : Nat) => fun (val : Nat) => (other2, val)\n\
   def Pair2_other2 : Pi (self : El Pair2) -> Nat := fun (self : El Pair2) => fst self\n\
   def Pair2_val : Pi (self : El Pair2) -> Nat := fun (self : El Pair2) => snd self\n\
   def steal : Pi (p : El Pair1) -> Nat := fun (p : El Pair1) => I154.Pair2_val p\n\
   def steal2 : Pi (q : El Pair1) -> Nat := fun (q : El Pair2) => I154.Pair2_val q\n\
   theorem lie : PathP (_. Nat) (I154.Pair2_val ((Pair1_mk zero) (succ zero))) (succ zero) := <i> succ zero\n"
private def i154Surface : SurfaceModule := mustParseSurface
  "module I154\n\
   structure Pair1 : U 0 where val : Nat; other1 : Nat end\n\
   structure Pair2 : U 0 where other2 : Nat; val : Nat end\n\
   def steal (p : Pair1) : Nat := p.val\n\
   def steal2 : Pi (q : Pair1) -> Nat := fun q => q.val\n\
   theorem lie : Path Nat (Pair1_mk zero (succ zero)).val (succ zero) := <i> succ zero\n"
#guard coreChecksOk i154Core
#guard hygVerdict i154Surface i154Core == 0

/-! ## 53. Surface Sections (`section` / `universe` / `variable` / `include` / `end`) (`M10.3s`) -/

private def m103sSectionSrc : String :=
  "module M103sSec\n\
   section OrderSec\n\
     universe u\n\
     variable {A : U u} (op : A -> A -> A) (e : A)\n\
     structure MiniMonoid : U u where\n\
       id_l : Pi (x : A) -> op e x = x;\n\
       id_r : Pi (x : A) -> op x e = x\n\
     end\n\
     section Laws\n\
       variable (m : MiniMonoid.{u} op e)\n\
       theorem id_l_from_proj (x : A) : m.id_l x = m.id_l x := <i> m.id_l x\n\
       section OnlyWithInclude\n\
         include m\n\
         theorem left_id (x : A) : op e x = x := m.id_l x\n\
         theorem right_id (x : A) : op x e = x := m.id_r x\n\
       end OnlyWithInclude\n\
     end Laws\n\
     -- Shadowing own parameter `(e : Bool)` does NOT pull section `(e : A)`\n\
     theorem shadowOwnParam (e : Bool) : e = e := <i> e\n\
   end OrderSec\n\
   -- Anonymous section after named section\n\
   section\n\
     variable (n : Nat)\n\
     include n\n\
     def bump : Nat := succ n\n\
   end\n\
   -- Outside sections: verify expanded calling conventions directly!\n\
   def add (m n : Nat) : Nat := match m with | zero => n | succ k => succ (add k n) end\n\
   def addZeroR (n : Nat) : add n zero = n :=\n\
     match n with | zero => <i> zero | succ k => <i> succ ((addZeroR k) @ i) end\n\
   def natMini : MiniMonoid.{0} add zero := MiniMonoid_mk (fun x => <i> x) addZeroR\n\
   theorem useLeftId (n : Nat) : add zero n = n := left_id.{0} add zero natMini n\n\
   theorem useRightId (n : Nat) : add n zero = n := right_id.{0} add zero natMini n\n\
   theorem useShadow : true = true := shadowOwnParam true\n\
   theorem useBump : bump 4 = 5 := <i> 5\n"

-- 53a. Positive surface check + printed core → `checkCoreFiles` + strict hint round-trip
#guard match checkSurfaceFiles (fun m => if m == "M103sSec" then some m103sSectionSrc else none) "M103sSec" 128 with
  | .ok rep =>
      rep.coreReport.decls.all (fun d => d.assumptions.isEmpty) &&
      (match rep.coreReport.modules with
       | [sm] =>
           let coreOk := match checkCoreFiles (fun m => if m == "M103sSec" then some (prettyCoreModule sm) else none) "M103sSec" 128 with
             | .ok _ => true | .error _ => false
           let hintOk := match checkSurfaceFilesWithHintsStrict
               (fun m => if m == "M103sSec" then some m103sSectionSrc else none)
               (fun m => if m == ["M103sSec".toList] then some sm else none)
               "M103sSec" 128 with
             | .ok _ => true | .error _ => false
           coreOk && hintOk
       | _ => false)
  | .error _ => false

-- 53b. Exact telescope & universe ordering specification check (transitive closure in declared order)
private def m103sOrderSrc : String :=
  "module M103sOrder\n\
   section T\n\
     universe u v\n\
     variable {A : U u} (x : A) (B : U v) (y : B) (p : A -> B)\n\
     theorem onlyY : y = y := <i> y\n\
     theorem onlyP (a : A) : p a = p a := <i> p a\n\
   end T\n"

#guard match parseSurfaceChars m103sOrderSrc.toList with
  | .ok m =>
      match m.decls with
      | [dY, dP] =>
          dY.levelParams == ["v".toList] &&
          dY.params.map (·.name) == ["B".toList, "y".toList] &&
          dP.levelParams == ["u".toList, "v".toList] &&
          dP.params.map (·.name) == ["A".toList, "B".toList, "p".toList, "a".toList] &&
          dP.params.map (·.mode) == [.implicit, .explicit, .explicit, .explicit]
      | _ => false
  | .error _ => false

-- 53c. Adversarial: a proof CANNOT change a statement!
-- 53c.1 Un-included `variable (boom : Empty)` used only in proof MUST fail with UNKNOWN_NAME
--       (never silently turn `theorem false_claim : Empty` into `Empty -> Empty`!).
#guard match checkSurfaceFiles (fun m => if m == "AdvSec1" then some
    "module AdvSec1\n\
     section S\n\
       variable (boom : Empty)\n\
       theorem false_claim : Empty := boom\n\
     end S\n" else none) "AdvSec1" 64 with
  | .error (.elabErr (.unknownName _ _ _ nm)) => nm == "boom".toList
  | _ => false

-- 53c.2 Un-included `universe u` used only in proof MUST fail with UNKNOWN_LEVEL_VAR
--       (never silently add `.{u}` to the theorem's level telescope!).
#guard match checkSurfaceFiles (fun m => if m == "AdvSec2" then some
    "module AdvSec2\n\
     def idU.{u} (A : U u) (x : A) : A := x\n\
     section S\n\
       universe u\n\
       theorem t : zero = zero := <i> idU.{u} Nat zero\n\
     end S\n" else none) "AdvSec2" 64 with
  | .error (.elabErr (.unknownLevelVar _ _ _ nm)) => nm == "u".toList
  | _ => false

-- 53c.3 Two versions of the same theorem with completely different proofs (one referencing
--       multiple un-included section variables & universes, one not) expand to the EXACT same
--       statement (`levelParams`, `params`, `retTy`).
#guard match parseSurfaceChars
      "module AdvSec3\nsection S\nuniverse u\nvariable (A : U u) (h : Empty)\ntheorem t : Nat = Nat := <i> zero\nend S\n".toList,
    parseSurfaceChars
      "module AdvSec3\nsection S\nuniverse u\nvariable (A : U u) (h : Empty)\ntheorem t : Nat = Nat := emptyRec (_. Path Nat (id A) (id A)) h\nend S\n".toList with
  | .ok m1, .ok m2 =>
      match m1.decls, m2.decls with
      | [d1], [d2] =>
          d1.levelParams == [] && d2.levelParams == [] &&
          d1.params.isEmpty && d2.params.isEmpty
      | _, _ => false
  | _, _ => false

-- 53c.4 `include` is strictly scoped to its enclosing `section ... end` and never leaks past `end`.
#guard match checkSurfaceFiles (fun m => if m == "AdvSec4" then some
    "module AdvSec4\n\
     section S\n\
       variable (boom : Empty)\n\
       section Inner\n\
         include boom\n\
         theorem ok_in : Empty := boom\n\
       end Inner\n\
       theorem leaked : Empty := boom\n\
     end S\n" else none) "AdvSec4" 64 with
  | .error (.elabErr (.unknownName _ d _ nm)) => d == "leaked".toList && nm == "boom".toList
  | _ => false

-- 53d. Negative parser & section-expansion diagnostics
-- Issue #94: a mismatched or unclosed section names the conflict, at a real 1-based span.
#guard match parseSurfaceChars "module BadSec1\nsection Foo\nend Bar\n".toList with
  | .error (.sectionNameMismatch sp (some o) c) =>
      sp == ⟨3, 1⟩ && o == "Foo".toList && c == "Bar".toList
  | _ => false
#guard match parseSurfaceChars "module BadSec2\nsection\nend Foo\n".toList with
  | .error (.sectionNameMismatch _ none c) => c == "Foo".toList | _ => false
#guard match parseSurfaceChars "module BadSec3\nsection Foo\ndef x : Nat := zero\n".toList with
  | .error (.unclosedSection sp (some n)) => sp == ⟨2, 1⟩ && n == "Foo".toList | _ => false
#guard match parseSurfaceChars "module BadSec4\nsection\ninclude nope\nend\n".toList with
  | .error (.unknownName _ nm) => nm == "nope".toList | _ => false
#guard match parseSurfaceChars "module BadSec5\nsection\nvariable (_ : Nat)\nend\n".toList with
  | .error (.expectedIdent _) => true | _ => false
#guard match parseSurfaceChars "module BadSec6\nsection\nuniverse _\nend\n".toList with
  | .error (.expectedIdent _) => true | _ => false
#guard match parseSurfaceChars "module BadSec7\nsection\nvariable (x : Nat) (x : Bool)\nend\n".toList with
  | .error (.duplicateParam _ nm) => nm == "x".toList | _ => false
#guard match parseSurfaceChars "module BadSec8\nsection\nvariable (x : Nat)\nsection\nvariable (x : Bool)\nend\nend\n".toList with
  | .error (.duplicateParam _ nm) => nm == "x".toList | _ => false
#guard match parseSurfaceChars "module BadSec9\nsection\nuniverse u u\nend\n".toList with
  | .error (.duplicateLevelParam _ nm) => nm == "u".toList | _ => false
#guard match parseSurfaceChars "module BadSec10\nsection\nvariable (x : Nat)\ninclude x\ntheorem t (x : Bool) : x = x := <i> x\nend\n".toList with
  | .error (.duplicateParam _ nm) => nm == "x".toList | _ => false
#guard match parseSurfaceChars "module BadSec11\nsection\nuniverse u\ninclude u\ntheorem t.{u} (A : U u) : A = A := <i> A\nend\n".toList with
  | .error (.duplicateLevelParam _ nm) => nm == "u".toList | _ => false

/-! ## 54. Fragment `F6b` Homotopy Pushouts (`Pushout A B C f g`) & Adversarial Validation (`M10.4b`) -/

private def m104bPushoutSrc : String :=
  "module M104bPushout\n\
   def PushoutTy.{u, v, w} (A : U u) (B : U v) (C : U w) (f : C -> A) (g : C -> B) : U (max u (max v w)) :=\n\
     Pushout A B C f g\n\
   def SuspP.{u} (A : U u) : U u := Pushout Unit Unit A (fun _ => tt) (fun _ => tt)\n\
   def gShort (b : Bool) : Path (SuspP.{0} Bool) (inlP tt) (inrP tt) := <i> glueP b i\n\
   def gExplicit (b : Bool) : Path (SuspP.{0} Bool) (inlP tt) (inrP tt) :=\n\
     <i> glueP (fun _ => tt) (fun _ => tt) b i\n\
   def gWild (b : Bool) : Path (SuspP.{0} Bool) (inlP tt) (inrP tt) := <i> glueP _ _ b i\n\
   theorem gFormsEq (b : Bool) : gShort b = gExplicit b := <i> gShort b\n\
   def toS1 (x : SuspP.{0} Bool) : S1 :=\n\
     pushoutRec _ (_. base) (_. base)\n\
       (b i. (boolRec (_. Path S1 base base) b (<j> loop j) (<j> base)) @ i) x\n\
   theorem toS1_inl : toS1 (inlP tt) = base := <i> base\n\
   theorem toS1_glue_t : (<i> toS1 ((gShort true) @ i)) = (<i> loop i) := <j> <i> loop i\n\
   def toUnit (x : SuspP.{0} Bool) : Unit := pushoutRec _ (_. tt) (_. tt) (_ _. tt) x\n\
   theorem toUnit_tac (x : SuspP.{0} Bool) : toUnit x = tt := by { cases x; rfl; rfl; rfl }\n\
   def coeP (x : SuspP.{0} Bool) : SuspP.{0} Bool :=\n\
     coePushout (_. Unit, Unit, Bool, fun _ => tt, fun _ => tt) 0 1 x\n\
   theorem coeP_refl (x : SuspP.{0} Bool) :\n\
     coePushout (_. Unit, Unit, Bool, fun _ => tt, fun _ => tt) 0 0 x = x := <i> x\n"

-- 54a. Positive surface check + printed core → `checkCoreFiles` + strict hint round-trip
#guard match checkSurfaceFiles (fun m => if m == "M104bPushout" then some m104bPushoutSrc else none) "M104bPushout" 128 with
  | .ok rep =>
      rep.coreReport.decls.all (fun d => d.assumptions.isEmpty) &&
      (match rep.coreReport.modules with
       | [sm] =>
           let coreOk := match checkCoreFiles (fun m => if m == "M104bPushout" then some (prettyCoreModule sm) else none) "M104bPushout" 128 with
             | .ok _ => true | .error _ => false
           let hintOk := match checkSurfaceFilesWithHintsStrict
               (fun m => if m == "M104bPushout" then some m104bPushoutSrc else none)
               (fun m => if m == ["M104bPushout".toList] then some sm else none)
               "M104bPushout" 128 with
             | .ok _ => true | .error _ => false
           coreOk && hintOk
       | _ => false)
  | .error _ => false

-- 54b. Negative surface Pushout diagnostics (`NOT_PUSHOUT`, `PATH_BOUNDARY_MISMATCH`)
#guard match checkSurfaceFiles (fun m => if m == "BadP1" then some
    "module BadP1\ndef bad : Nat := inlP zero\n" else none) "BadP1" 64 with
  | .error (.elabErr (.expectedPushout _ _ _)) => true
  | _ => false

#guard match checkSurfaceFiles (fun m => if m == "BadP2" then some
    "module BadP2\ndef bad : Nat := inrP zero\n" else none) "BadP2" 64 with
  | .error (.elabErr (.expectedPushout _ _ _)) => true
  | _ => false

#guard match checkSurfaceFiles (fun m => if m == "BadP3" then some
    "module BadP3\ndef bad : Nat := glueP zero 0\n" else none) "BadP3" 64 with
  | .error (.elabErr (.expectedPushout _ _ _)) => true
  | _ => false

#guard match checkSurfaceFiles (fun m => if m == "BadP4" then some
    "module BadP4\ndef bad (n : Nat) : Nat := pushoutRec (_. Nat) (a. a) (b. b) (_ _. zero) n\n" else none) "BadP4" 64 with
  | .error (.elabErr (.expectedPushout _ _ _)) => true
  | _ => false

#guard match checkFiles (fun m => if m == "BadP5" then some
    "module BadP5\ndef bad : Path (Pushout Bool Bool Unit (fun _ => true) (fun _ => false)) (inlP true) (inrP true) := <i> glueP tt i\n"
    else none) "BadP5" 64 with
  | .error (.certErr (.coreErr (.kernelError _ _ _ .rightBoundaryMismatch))) => true
  | _ => false

-- 54c. Adversarial kernel-valid `Validate.lean` bypass pairs for `Pushout` (`F6b`)

-- 54c.1 Swapped span maps `f` / `g` in `Pushout` statement tampering
private def advPushoutSwapSpanSurface : SurfaceModule := mustParseSurface
  "module AdvPSwapSpan\n\
   def P : U 0 := Pushout Bool Bool Unit (fun _ => true) (fun _ => false)\n\
   theorem t : Path P (inlP true) (inrP false) := <i> glueP tt i\n"
private def advPushoutSwapSpanCore : CoreModule := mustParseCore
  "module AdvPSwapSpan\n\
   def P : U 0 := cPushout (cBool 0) (cBool 0) (cUnit 0) (fun (_w0 : Unit) => false) (fun (_w0 : Unit) => true)\n\
   theorem t : PathP (_. El P) (inlP false) (inrP true) :=\n\
     <i> glueP (fun (_w0 : Unit) => false) (fun (_w0 : Unit) => true) tt i\n"
#guard coreChecksOk advPushoutSwapSpanCore
#guard hygVerdict advPushoutSwapSpanSurface advPushoutSwapSpanCore == 1

-- 54c.2 Tampered `cPushout` swapping `f` and `g` in `def` body
private def advCPushoutSwapSurface : SurfaceModule := mustParseSurface
  "module AdvCPSwap\n\
   def P : U 0 := cPushout (cBool 0) (cBool 0) (cUnit 0) (fun (u : Unit) => true) (fun (u : Unit) => false)\n"
private def advCPushoutSwapCore : CoreModule := mustParseCore
  "module AdvCPSwap\n\
   def P : U 0 := cPushout (cBool 0) (cBool 0) (cUnit 0) (fun (u : Unit) => false) (fun (u : Unit) => true)\n"
#guard coreChecksOk advCPushoutSwapCore
#guard hygVerdict advCPushoutSwapSurface advCPushoutSwapCore == 1

-- 54c.3 Tampered `inlP a` swapped to `inrP a` in `def` body
private def advInlSwapSurface : SurfaceModule := mustParseSurface
  "module AdvInlSwap\n\
   def P : U 0 := Pushout Nat Nat Empty (fun e => emptyRec _ e) (fun e => emptyRec _ e)\n\
   def f (n : Nat) : P := inlP n\n"
private def advInlSwapCore : CoreModule := mustParseCore
  "module AdvInlSwap\n\
   def P : U 0 := cPushout (cNat 0) (cNat 0) (cEmpty 0) (fun (e : Empty) => emptyRec (_. Nat) e) (fun (e : Empty) => emptyRec (_. Nat) e)\n\
   def f : Pi (n : Nat) -> El P := fun (n : Nat) => inrP n\n"
#guard coreChecksOk advInlSwapCore
#guard hygVerdict advInlSwapSurface advInlSwapCore == 1

-- 54c.4 Tampered explicit 4-arg `glueP f g c i` where `c` is swapped (`true` vs `false`)
private def advGlueExpSwapSurface : SurfaceModule := mustParseSurface
  "module AdvGlueExpSwap\n\
   def c1 : Bool -> Unit := fun (b : Bool) => tt\n\
   def P : U 0 := Pushout Unit Unit Bool c1 c1\n\
   def p : Path P (inlP tt) (inrP tt) := <i> glueP c1 c1 true i\n"
private def advGlueExpSwapCore : CoreModule := mustParseCore
  "module AdvGlueExpSwap\n\
   def c1 : Pi (_ : Bool) -> Unit := fun (b : Bool) => tt\n\
   def P : U 0 := cPushout (cUnit 0) (cUnit 0) (cBool 0) c1 c1\n\
   def p : PathP (_. El P) (inlP tt) (inrP tt) := <i> glueP c1 c1 false i\n"
#guard coreChecksOk advGlueExpSwapCore
#guard hygVerdict advGlueExpSwapSurface advGlueExpSwapCore == 1

-- 54c.5 Tampered short 2-arg `glueP c i` where `c` is swapped (`true` vs `false`)
private def advGlueShortSwapSurface : SurfaceModule := mustParseSurface
  "module AdvGlueShortSwap\n\
   def c1 : Bool -> Unit := fun (b : Bool) => tt\n\
   def P : U 0 := Pushout Unit Unit Bool c1 c1\n\
   def p : Path P (inlP tt) (inrP tt) := <i> glueP true i\n"
private def advGlueShortSwapCore : CoreModule := mustParseCore
  "module AdvGlueShortSwap\n\
   def c1 : Pi (_ : Bool) -> Unit := fun (b : Bool) => tt\n\
   def P : U 0 := cPushout (cUnit 0) (cUnit 0) (cBool 0) c1 c1\n\
   def p : PathP (_. El P) (inlP tt) (inrP tt) := <i> glueP c1 c1 false i\n"
#guard coreChecksOk advGlueShortSwapCore
#guard hygVerdict advGlueShortSwapSurface advGlueShortSwapCore == 1

-- 54c.6 Tampered `pushoutRec` swapping `fl` and `fr` branches
private def advPushoutRecBranchSwapSurface : SurfaceModule := mustParseSurface
  "module AdvPRecSwap\n\
   def c1 : Bool -> Unit := fun (b : Bool) => tt\n\
   def P : U 0 := Pushout Unit Unit Bool c1 c1\n\
   def f (x : P) : Bool := pushoutRec (_. Bool) (a. true) (b. true) (c i. true) x\n"
private def advPushoutRecBranchSwapCore : CoreModule := mustParseCore
  "module AdvPRecSwap\n\
   def c1 : Pi (_ : Bool) -> Unit := fun (b : Bool) => tt\n\
   def P : U 0 := cPushout (cUnit 0) (cUnit 0) (cBool 0) c1 c1\n\
   def f : Pi (x : El P) -> Bool := fun (x : El P) => pushoutRec (_. Bool) (a. false) (b. false) (c i. false) x\n"
#guard coreChecksOk advPushoutRecBranchSwapCore
#guard hygVerdict advPushoutRecBranchSwapSurface advPushoutRecBranchSwapCore == 1

-- 54c.7 Tampered `pushoutRec` glue branch binder name (`c` -> `d`)
private def advPushoutRecBinderSurface : SurfaceModule := mustParseSurface
  "module AdvPRecBind\n\
   def c1 : Bool -> Unit := fun (b : Bool) => tt\n\
   def P : U 0 := Pushout Unit Unit Bool c1 c1\n\
   def f (x : P) : Unit := pushoutRec (_. Unit) (a. tt) (b. tt) (c i. tt) x\n"
private def advPushoutRecBinderCore : CoreModule := mustParseCore
  "module AdvPRecBind\n\
   def c1 : Pi (_ : Bool) -> Unit := fun (b : Bool) => tt\n\
   def P : U 0 := cPushout (cUnit 0) (cUnit 0) (cBool 0) c1 c1\n\
   def f : Pi (x : El P) -> Unit := fun (x : El P) => pushoutRec (_. Unit) (a. tt) (b. tt) (d i. tt) x\n"
#guard coreChecksOk advPushoutRecBinderCore
#guard matchVerdict [advPushoutRecBinderSurface] [advPushoutRecBinderCore] == 0

-- 54c.8 Tampered `coePushout` swapping `r` and `r'` (`0 1` -> `1 0`)
private def advCoePushoutDirSurface : SurfaceModule := mustParseSurface
  "module AdvCoePDir\n\
   def c1 : Bool -> Unit := fun (b : Bool) => tt\n\
   def P : U 0 := Pushout Unit Unit Bool c1 c1\n\
   def f (x : P) : P := coePushout (i. Unit, Unit, Bool, c1, c1) 0 1 x\n"
private def advCoePushoutDirCore : CoreModule := mustParseCore
  "module AdvCoePDir\n\
   def c1 : Pi (_ : Bool) -> Unit := fun (b : Bool) => tt\n\
   def P : U 0 := cPushout (cUnit 0) (cUnit 0) (cBool 0) c1 c1\n\
   def f : Pi (x : El P) -> El P := fun (x : El P) => coePushout (i. Unit, Unit, Bool, c1, c1) 1 0 x\n"
#guard coreChecksOk advCoePushoutDirCore
#guard hygVerdict advCoePushoutDirSurface advCoePushoutDirCore == 1

-- 54c.9 Adversarial zeta-`let` capture under `pushoutRec` binder `(a. ...)` (100% kernel-valid!)
-- With span `fun _ => a`, captured `(a. a)` still satisfies both glue boundaries (`a ≡ a`) while
-- silently miscompiling `f 5 (inlP 0)` from `5` to `0` if `Validate.lean` did not block `v`.
private def advPushoutRecLetCapSurface : SurfaceModule := mustParseSurface
  "module AdvPRecLetCap\n\
   def f (a : Nat) (x : Pushout Nat Nat Unit (fun (_ : Unit) => a) (fun (_ : Unit) => a)) : Nat :=\n\
     let v := a in pushoutRec (_. Nat) (a. v) (b. v) (c i. v) x\n"
private def advPushoutRecLetCapCore : CoreModule := mustParseCore
  "module AdvPRecLetCap\n\
   def f : Pi (a : Nat) -> Pi (x : Pushout Nat Nat Unit (fun (_ : Unit) => a) (fun (_ : Unit) => a)) -> Nat :=\n\
     fun (a : Nat) => fun (x : Pushout Nat Nat Unit (fun (_ : Unit) => a) (fun (_ : Unit) => a)) =>\n\
       pushoutRec (_. Nat) (a. a) (b. a) (c i. a) x\n"
#guard coreChecksOk advPushoutRecLetCapCore
#guard hygVerdict advPushoutRecLetCapSurface advPushoutRecLetCapCore == 1
#guard match hygFile "AdvPRecLetCapE"
    "module AdvPRecLetCapE\n\
     def f (a : Nat) (x : Pushout Nat Nat Unit (fun (_ : Unit) => a) (fun (_ : Unit) => a)) : Nat :=\n\
       let v := a in pushoutRec (_. Nat) (a. v) (b. v) (c i. v) x\n" with
  | .ok _ => true
  | _ => false

-- 54c.10 Adversarial zeta-`let` capture under `coePushout` dimension binder `(i. ...)` (100% kernel-valid!)
private def advCoePushoutLetCapSurface : SurfaceModule := mustParseSurface
  "module AdvCoePLetCap\n\
   def f (p : Path (U 0) Nat Nat) (x : Pushout Nat Nat Empty (fun (e : Empty) => emptyRec (_. Nat) e) (fun (e : Empty) => emptyRec (_. Nat) e)) :\n\
       Path (Pushout (p @ 0) (p @ 0) Empty (fun (e : Empty) => emptyRec (_. El (p @ 0)) e) (fun (e : Empty) => emptyRec (_. El (p @ 0)) e)) x x :=\n\
     <i> let T := p @ i in\n\
       coePushout (i. El T, El T, Empty, fun (e : Empty) => emptyRec (_. El T) e, fun (e : Empty) => emptyRec (_. El T) e) 0 0 x\n"
private def advCoePushoutLetCapCore : CoreModule := mustParseCore
  "module AdvCoePLetCap\n\
   def f : Pi (p : PathP (_. U 0) (cNat 0) (cNat 0)) ->\n\
     Pi (x : Pushout Nat Nat Empty (fun (e : Empty) => emptyRec (_. Nat) e) (fun (e : Empty) => emptyRec (_. Nat) e)) ->\n\
     PathP (_. Pushout (El (p @ 0)) (El (p @ 0)) Empty (fun (e : Empty) => emptyRec (_. El (p @ 0)) e) (fun (e : Empty) => emptyRec (_. El (p @ 0)) e)) x x :=\n\
     fun (p : PathP (_. U 0) (cNat 0) (cNat 0)) =>\n\
     fun (x : Pushout Nat Nat Empty (fun (e : Empty) => emptyRec (_. Nat) e) (fun (e : Empty) => emptyRec (_. Nat) e)) =>\n\
       <i> coePushout (i. El (p @ i), El (p @ i), Empty, fun (e : Empty) => emptyRec (_. El (p @ i)) e, fun (e : Empty) => emptyRec (_. El (p @ i)) e) 0 0 x\n"
#guard coreChecksOk advCoePushoutLetCapCore
#guard hygVerdict advCoePushoutLetCapSurface advCoePushoutLetCapCore == 1
-- Without capture, the text has the wrong type.
#guard match hygFile "AdvCoePLetCapE"
    "module AdvCoePLetCapE\n\
     def f (p : Path (U 0) Nat Nat) (x : Pushout Nat Nat Empty (fun (e : Empty) => emptyRec (_. Nat) e) (fun (e : Empty) => emptyRec (_. Nat) e)) :\n\
         Path (Pushout (p @ 0) (p @ 0) Empty (fun (e : Empty) => emptyRec (_. El (p @ 0)) e) (fun (e : Empty) => emptyRec (_. El (p @ 0)) e)) x x :=\n\
       <i> let T := p @ i in\n\
         coePushout (i. El T, El T, Empty, fun (e : Empty) => emptyRec (_. El T) e, fun (e : Empty) => emptyRec (_. El T) e) 0 0 x\n" with
  | .error (.certErr (.coreErr (.kernelError _ _ _ .typeMismatch))) => true
  | _ => false

-- 55. A `let` whose value names something that a binder below hides. Core has the outer thing under that
--     binder, which numbers tell apart (ADR-31). Covers unqualified global shadowing, outer
--     type-variable shadowing, Nat/Sum/List pattern binder shadowing, root `let` above a recursive
--     `match`, and `--emit-core` round-trip through `checkCoreFiles`.

-- 55a. Unqualified global shadowing (`let y := g in fun (g : Nat) => y`)
#guard match hygFile "P112GlobalShadow"
    "module P112GlobalShadow\n\
     def g : Nat := 2\n\
     def f : Nat -> Nat := let y := g in fun (g : Nat) => y\n\
     theorem ok : f 0 = 2 := <i> 2\n" with
  | .ok rep => rep.coreReport.decls.length == 3
  | .error _ => false
#guard match hygFile "P112GlobalShadowFalse"
    "module P112GlobalShadowFalse\n\
     def g : Nat := 2\n\
     def f : Nat -> Nat := let y := g in fun (g : Nat) => y\n\
     theorem bogus : f 0 = 0 := <i> 0\n" with
  | .error (.certErr (.coreErr _)) => true
  | _ => false

-- 55b. Outer type-variable shadowing (`let T := x in x` where the body's type is the outer `T`)
#guard match hygFile "P112TypeVarShadow"
    "module P112TypeVarShadow\n\
     def f (T : U 0) (x : T) : T := let T := x in x\n\
     def g (T : U 0) (x : T) : Bool -> T := let T := x in fun (_ : Bool) => x\n\
     theorem ok1 : f Nat 2 = 2 := <i> 2\n\
     theorem ok2 : g Nat 2 true = 2 := <i> 2\n" with
  | .ok rep => rep.coreReport.decls.length == 4
  | .error _ => false

-- 55c. Pattern binder shadowing across `Nat`, `Sum`, and `List` matches
#guard match hygFile "P112PatternShadow"
    "module P112PatternShadow\n\
     def fNat (a n : Nat) : Nat := let y := a in match n with | zero => zero | succ a => y end\n\
     def fSum (a : Nat) (s : Sum Nat Nat) : Nat := let y := a in match s with | inl a => y | inr b => b end\n\
     def fList (a : Nat) (xs : List Nat) : Nat := let y := a in match xs with | nil => zero | cons a t => y end\n\
     theorem okNat : fNat 2 1 = 2 := <i> 2\n\
     theorem okSum : fSum 2 (inl 0) = 2 := <i> 2\n\
     theorem okList : fList 2 (cons 0 nil) = 2 := <i> 2\n" with
  | .ok rep => rep.coreReport.decls.length == 6
  | .error _ => false
#guard match hygFile "P112PatternShadowFalse"
    "module P112PatternShadowFalse\n\
     def fNat (a n : Nat) : Nat := let y := a in match n with | zero => zero | succ a => y end\n\
     theorem bogus : fNat 2 1 = 0 := <i> 0\n" with
  | .error (.certErr (.coreErr _)) => true
  | _ => false

-- 55d. Root `let` above a recursive `match` shadowing a non-parameter global (`g`)
#guard match hygFile "P112RecRootLet"
    "module P112RecRootLet\n\
     def g : Nat := 3\n\
     def add (m n : Nat) : Nat := match n with | zero => m | succ k => succ (add m k) end\n\
     def f (n : Nat) : Nat :=\n\
       let y := g in\n\
       match n with\n\
       | zero => zero\n\
       | succ g => add y (f g)\n\
       end\n\
     theorem ok : f 2 = 6 := <i> 6\n" with
  | .ok rep => rep.coreReport.decls.length == 4
  | .error _ => false

-- 55e. Emitted core text round-trips cleanly through `checkCoreFiles` and strict hint revalidation
private def p112EmitSrc : String :=
  "module P112Emit\n\
   def g : Nat := 2\n\
   def f (a : Bool) : Bool -> Bool := let y := a in fun (a : Bool) => y\n\
   def h : Nat -> Nat := let y := g in fun (g : Nat) => y\n\
   theorem ok1 : f true false = true := <i> true\n\
   theorem ok2 : h 0 = 2 := <i> 2\n"

#guard match checkSurfaceFiles (fun m => if m == "P112Emit" then some p112EmitSrc else none) "P112Emit" 128 with
  | .ok rep =>
      rep.coreReport.decls.length == 5 &&
      rep.coreReport.decls.all (fun d => d.assumptions.isEmpty) &&
      (match rep.coreReport.modules with
       | [sm] =>
           let coreOk := match checkCoreFiles (fun m => if m == "P112Emit" then some (prettyCoreModule sm) else none) "P112Emit" 128 with
             | .ok _ => true | .error _ => false
           let hintOk := match checkSurfaceFilesWithHintsStrict
               (fun m => if m == "P112Emit" then some p112EmitSrc else none)
               (fun m => if m == ["P112Emit".toList] then some sm else none)
               "P112Emit" 128 with
             | .ok _ => true | .error _ => false
           coreOk && hintOk
       | _ => false)
  | .error _ => false

-- 56. Phase 11.4: Selective, Hiding, Qualified & Aliased Import Controls (surface).
--     Tests all surface import forms, contextual keyword backwards-compatibility, implicit-arg
--     & universe-polymorphic selective imports, structures/sections through aliases, negative
--     diagnostics (`UNKNOWN_NAME`, `AMBIGUOUS_NAME`, `UNKNOWN_IMPORT_NAME`, parse/alias errors),
--     kernel-valid adversarial `Validate.lean` cache-tampering bypass pairs, and core/hint round-trip.

private def p114ModA : String :=
  "module P114.A\n\
   def shared : Nat := 1\n\
   def onlyA : Nat := 10\n\
   def polyId.{u} {T : U u} (x : T) : T := x\n\
   structure Box : U 0 where\n\
     val : Nat\n\
   end\n"

private def p114ModB : String :=
  "module P114.B\n\
   def shared : Nat := 2\n\
   def onlyB : Nat := 20\n\
   def polyId.{u} {T : U u} (x : T) : T := x\n"

private def p114Files (clientName clientSrc : String) : String → Option String := fun m =>
  if m == "P114.A" then some p114ModA
  else if m == "P114.B" then some p114ModB
  else if m == clientName then some clientSrc
  else none

-- 56a. Positive: selective `(shared, polyId)`, `hiding (shared, polyId)`, `qualified as`,
--      plain `as Alias`, `@polyId`, `Alias.polyId.{0}`, `Alias.Box` + `.val`, `import M ()`,
--      and contextual keywords `as`, `qualified`, `hiding` as ordinary parameter names!
private def p114PosSrc : String :=
  "module P114.Client\n\
   import P114.A as MA (shared, polyId)\n\
   import P114.B as MB hiding (shared, polyId)\n\
   def useSel : Nat := shared\n\
   def useHid : Nat := onlyB\n\
   def useImpSel : Nat := polyId 7\n\
   def useAtSel : Nat := @polyId.{0} Nat 8\n\
   def useAliasA : Nat := MA.onlyA\n\
   def useAliasB : Nat := MB.shared\n\
   def useAtAlias : Nat := @MB.polyId.{0} Nat 9\n\
   def useBox (b : MA.Box) : Nat := b.val\n\
   def ctxKw (as qualified hiding : Nat) : Nat := as\n\
   theorem t1 : useSel = 1 := <i> 1\n\
   theorem t2 : useHid = 20 := <i> 20\n\
   theorem t3 : useImpSel = 7 := <i> 7\n\
   theorem t4 : useAtSel = 8 := <i> 8\n\
   theorem t5 : useAliasA = 10 := <i> 10\n\
   theorem t6 : useAliasB = 2 := <i> 2\n\
   theorem t7 : useAtAlias = 9 := <i> 9\n\
   theorem t8 : useBox (MA.Box_mk 4) = 4 := <i> 4\n\
   theorem t9 : ctxKw 3 4 5 = 3 := <i> 3\n"

#guard match checkSurfaceFiles (p114Files "P114.Client" p114PosSrc) "P114.Client" 128 with
  | .ok rep =>
      rep.coreReport.decls.all (fun d => d.assumptions.isEmpty) &&
      (match rep.coreReport.modules with
       | [smA, smB, smC] =>
           let coreMap : String → Option String := fun m =>
             if m == "P114.A" then some (prettyCoreModule smA)
             else if m == "P114.B" then some (prettyCoreModule smB)
             else if m == "P114.Client" then some (prettyCoreModule smC)
             else none
           let coreOk := match checkCoreFiles coreMap "P114.Client" 128 with | .ok _ => true | .error _ => false
           let hintMap : ModName → Option CoreModule := fun m =>
             if m == ["P114".toList, "A".toList] then some smA
             else if m == ["P114".toList, "B".toList] then some smB
             else if m == ["P114".toList, "Client".toList] then some smC
             else none
           let hintOk := match checkSurfaceFilesWithHintsStrict (p114Files "P114.Client" p114PosSrc) hintMap "P114.Client" 128 with
             | .ok _ => true | .error _ => false
           coreOk && hintOk
       | _ => false)
  | .error _ => false

-- 56b. Positive: `import qualified P114.A as QA`, `import P114.B ()`, and `structure extends QA.Box`
private def p114QualStructSrc : String :=
  "module P114.QualClient\n\
   import qualified P114.A as QA\n\
   import P114.B ()\n\
   structure NamedBox : U 0 extends QA.Box where\n\
     tag : Nat\n\
   end\n\
   def getVal (nb : NamedBox) : Nat := nb.val\n\
   def useQualB : Nat := P114.B.shared\n\
   theorem tVal : getVal (NamedBox_mk (QA.Box_mk 5) 9) = 5 := <i> 5\n\
   theorem tB : useQualB = 2 := <i> 2\n"

#guard match checkSurfaceFiles (p114Files "P114.QualClient" p114QualStructSrc) "P114.QualClient" 128 with
  | .ok rep => rep.coreReport.decls.all (fun d => d.assumptions.isEmpty)
  | .error _ => false

-- 56c. Negative controls: hidden / unselected / qualified unqualified access, ambiguity, unknown import name, parse/alias collisions
#guard match checkSurfaceFiles (p114Files "P114.NegQual"
    "module P114.NegQual\nimport qualified P114.A as QA\ndef bad : Nat := onlyA\n") "P114.NegQual" 128 with
  | .error (.elabErr (.unknownName _ _ _ nm)) => nm == "onlyA".toList
  | _ => false

#guard match checkSurfaceFiles (p114Files "P114.NegHiding"
    "module P114.NegHiding\nimport P114.A hiding (onlyA)\ndef bad : Nat := onlyA\n") "P114.NegHiding" 128 with
  | .error (.elabErr (.unknownName _ _ _ nm)) => nm == "onlyA".toList
  | _ => false

#guard match checkSurfaceFiles (p114Files "P114.NegOnly"
    "module P114.NegOnly\nimport P114.A (shared)\ndef bad : Nat := onlyA\n") "P114.NegOnly" 128 with
  | .error (.elabErr (.unknownName _ _ _ nm)) => nm == "onlyA".toList
  | _ => false

#guard match checkSurfaceFiles (p114Files "P114.NegEmptyOnly"
    "module P114.NegEmptyOnly\nimport P114.A ()\ndef bad : Nat := onlyA\n") "P114.NegEmptyOnly" 128 with
  | .error (.elabErr (.unknownName _ _ _ nm)) => nm == "onlyA".toList
  | _ => false

#guard match checkSurfaceFiles (p114Files "P114.NegAmbig"
    "module P114.NegAmbig\nimport P114.A (shared)\nimport P114.B (shared)\ndef bad : Nat := shared\n") "P114.NegAmbig" 128 with
  | .error (.elabErr (.ambiguousName _ _ _ nm)) => nm == "shared".toList
  | _ => false

#guard match checkSurfaceFiles (p114Files "P114.NegGhostOnly"
    "module P114.NegGhostOnly\nimport P114.A (nonexistent)\ndef ok : Nat := 0\n") "P114.NegGhostOnly" 128 with
  | .error (.elabErr (.unknownImportName _ _ _ nm)) => nm == "nonexistent".toList
  | _ => false

#guard match checkSurfaceFiles (p114Files "P114.NegGhostHide"
    "module P114.NegGhostHide\nimport P114.A hiding (nonexistent)\ndef ok : Nat := 0\n") "P114.NegGhostHide" 128 with
  | .error (.elabErr (.unknownImportName _ _ _ nm)) => nm == "nonexistent".toList
  | _ => false

-- Parse-time rejections: `qualified` + filter list, conflicting aliases, alias colliding with curMod or another import
#guard match parseSurfaceChars "module P114.Bad1\nimport qualified P114.A (onlyA)\ndef x : Nat := 0\n".toList with
  | .error (.expectedToken _) => true | _ => false
#guard match parseSurfaceChars "module P114.Bad2\nimport qualified P114.A hiding (onlyA)\ndef x : Nat := 0\n".toList with
  | .error (.expectedToken _) => true | _ => false
#guard match parseSurfaceChars "module P114.Bad3\nimport P114.A as X\nimport P114.B as X\ndef x : Nat := 0\n".toList with
  | .error (.conflictingImportAlias _ al) => al == ["X".toList] | _ => false
#guard match parseSurfaceChars "module P114.Bad4\nimport P114.A as P114.Bad4\ndef x : Nat := 0\n".toList with
  | .error (.conflictingImportAlias _ al) => al == ["P114".toList, "Bad4".toList] | _ => false
#guard match parseSurfaceChars "module P114.Bad5\nimport P114.A as P114.B\nimport P114.B\ndef x : Nat := 0\n".toList with
  | .error (.conflictingImportAlias _ al) => al == ["P114".toList, "B".toList] | _ => false

-- 56d. Adversarial kernel-valid `Validate.lean` cache-tampering bypass pairs:
--      Every forged core module below passes `checkCoreModules` on its own, yet `checkSurfaceValidatedModules`
--      must reject every one because it violates the surface language's import controls or local/curMod shadowing!
private def p114AdvModASurface : SurfaceModule := mustParseSurface "module AdvA\ndef foo : Nat := 1\ndef bar : Nat := 10\n"
private def p114AdvModACore : CoreModule := mustParseCore "module AdvA\ndef foo : Nat := 1\ndef bar : Nat := 10\n"
private def p114AdvModBSurface : SurfaceModule := mustParseSurface "module AdvB\ndef foo : Nat := 2\ndef baz : Nat := 20\n"
private def p114AdvModBCore : CoreModule := mustParseCore "module AdvB\ndef foo : Nat := 2\ndef baz : Nat := 20\n"

private def p114AdvCheck (v2s : List SurfaceModule) (v1s : List CoreModule) : Bool :=
  match checkCoreModules v1s 64 with
  | .ok _ =>
      match checkSurfaceValidatedModules 64 v2s v1s with
      | .error (.valErr (.bodyMismatch _ _ _)) => true
      | _ => false
  | .error _ => false

-- (1) Tampered core smuggles unqualified `foo` despite `import qualified AdvA`
#guard p114AdvCheck
  [p114AdvModASurface, mustParseSurface "module AdvC1\nimport qualified AdvA\ndef bad : Nat := foo\n"]
  [p114AdvModACore, mustParseCore "module AdvC1\nimport AdvA\ndef bad : Nat := foo\n"]
-- (2) Tampered core smuggles qualified `AdvA.foo` for author's unqualified `foo` despite `import AdvA hiding (foo)`
#guard p114AdvCheck
  [p114AdvModASurface, mustParseSurface "module AdvC2\nimport AdvA hiding (foo)\ndef bad : Nat := foo\n"]
  [p114AdvModACore, mustParseCore "module AdvC2\nimport AdvA\ndef bad : Nat := AdvA.foo\n"]
-- (3) Tampered core smuggles `foo` despite `import AdvA (bar)`
#guard p114AdvCheck
  [p114AdvModASurface, mustParseSurface "module AdvC3\nimport AdvA (bar)\ndef bad : Nat := foo\n"]
  [p114AdvModACore, mustParseCore "module AdvC3\nimport AdvA\ndef bad : Nat := foo\n"]
-- (4) Tampered core hijacks local parameter `foo` to `AdvA.foo` under `import AdvA (foo)`
#guard p114AdvCheck
  [p114AdvModASurface, mustParseSurface "module AdvC4\nimport AdvA (foo)\ndef bad (foo : Nat) : Nat := foo\n"]
  [p114AdvModACore, mustParseCore "module AdvC4\nimport AdvA\ndef bad : Pi (foo : Nat) -> Nat := fun (foo : Nat) => AdvA.foo\n"]
-- (5) Tampered core hijacks current-module decl `foo` to `AdvA.foo` under `import AdvA (foo)`
#guard p114AdvCheck
  [p114AdvModASurface, mustParseSurface "module AdvC5\nimport AdvA (foo)\ndef foo : Nat := 9\ndef bad : Nat := foo\n"]
  [p114AdvModACore, mustParseCore "module AdvC5\nimport AdvA\ndef foo : Nat := 9\ndef bad : Nat := AdvA.foo\n"]
-- (6) Tampered core substitutes hidden `AdvB.foo` instead of selected `AdvA.foo`
#guard p114AdvCheck
  [p114AdvModASurface, p114AdvModBSurface, mustParseSurface "module AdvC6\nimport AdvA (foo)\nimport AdvB (baz)\ndef bad : Nat := foo\n"]
  [p114AdvModACore, p114AdvModBCore, mustParseCore "module AdvC6\nimport AdvA\nimport AdvB\ndef bad : Nat := AdvB.foo\n"]
-- Positive control: faithful `AdvA.foo` for `AdvC6` IS accepted!
#guard match checkSurfaceValidatedModules 64
    [p114AdvModASurface, p114AdvModBSurface, mustParseSurface "module AdvC6\nimport AdvA (foo)\nimport AdvB (baz)\ndef ok : Nat := foo\n"]
    [p114AdvModACore, p114AdvModBCore, mustParseCore "module AdvC6\nimport AdvA\nimport AdvB\ndef ok : Nat := AdvA.foo\n"] with
  | .ok _ => true | .error _ => false

-- 57. Nested `let` elaboration (issue #97). A zeta-expanded `let` zonks its body before
-- 57. Issues #97 & #98: `.letIn` zonks before inspecting or substituting, shares multi-use
--     non-dependent `let`s via an annotated β-redex even when the body allocates implicit/level
--     metavariables (`scanVarUsage`), and falls back to zeta-expansion whenever the bound variable
--     enters a dependent type, motive, scrutinee, `Sigma` witness, or cell boundary.
private def letPathPrelude : String :=
  "def refl.{u} {A : U u} {x : A} : x = x := <i> x\n\
   def trans.{u} {A : U u} {x y z : A} (p : x = y) (q : y = z) : x = z :=\n\
     <i> hcom A 0 1 [i = 0 \\/ i = 1 -> j. split [i = 0 -> x | i = 1 -> q @ j]] (p @ i)\n\
   def ap.{u, v} {A : U u} {B : U v} (f : A -> B) {x y : A} (p : x = y) : f x = f y :=\n\
     <i> f (p @ i)\n\
   def k2 (m n : Nat) : Nat := m\n"

-- `probeZeta` only typechecks while `a` and `b` are definitional (`trans` needs them to agree);
-- its values appear in dependent implicit slots `{x y z : A}` of `refl`/`trans`, so `scanVarUsage`
-- marks `depUse = true` and zeta-expands both `let`s. By contrast, `probeShareImp`,
-- `probeShareImpPoly`, and `probeShareAnn` allocate implicit/level metavariables in the body while
-- using `a` only in non-dependent value slots `(p : x = y) (q : y = z)`, so `#98` shares `a` as an
-- annotated β-redex.
private def letProbeSrc : String :=
  "module LetProbe\n" ++ letPathPrelude ++
  "theorem probeZeta (x : Nat) : Path Nat (succ x) (succ x) :=\n\
     let a : Nat := succ x in\n\
     let b : Nat := succ x in\n\
     trans.{0} (@refl.{0} Nat b) (trans.{0} (@refl.{0} Nat a) (@refl.{0} Nat b))\n\
   def probeBeta (x : Nat) : Nat :=\n\
     let a : Nat := succ x in\n\
     k2 a a\n\
   def probeInFun (x : Nat) : Nat -> Nat :=\n\
     let a : Nat := succ x in\n\
     fun (y : Nat) => k2 a y\n\
   def probeInFunHidden (x : Nat) : Nat -> Nat :=\n\
     let a : Nat := succ x in\n\
     fun (x : Nat) => k2 a x\n\
   def probeInStep (x n : Nat) : Nat :=\n\
     let a : Nat := succ x in\n\
     match n with | zero => zero | succ k => k2 a k end\n\
   def probeInListStep (x : Nat) (l : List Nat) : Nat :=\n\
     let a : Nat := succ x in\n\
     match l with | nil => zero | cons h t => k2 a h end\n\
   def probeInLet (x : Nat) : Nat -> Nat :=\n\
     let a : Nat := succ x in\n\
     let b : Nat := succ x in\n\
     fun (y : Nat) => k2 (k2 b b) (k2 a y)\n\
   def probeOnce (x : Nat) : Nat :=\n\
     let a : Nat := succ x in\n\
     k2 a x\n\
   def probeOnceInBranch (x : Nat) (s : Sum Nat Nat) : Nat :=\n\
     let a : Nat := succ x in\n\
     match s with | inl y => k2 a y | inr z => z end\n\
   def probeOnceInLet (x : Nat) : Nat :=\n\
     let a : Nat := succ x in\n\
     let b : Nat := succ x in\n\
     k2 (k2 b b) a\n\
   def probeFreeVar (x : Nat) : Nat -> Nat :=\n\
     let a : Nat := x in\n\
     fun (y : Nat) => k2 a y\n\
   def probeFreeFun (x : Nat) : Nat -> Nat :=\n\
     let a : Nat -> Nat := fun (w : Nat) => k2 w x in\n\
     fun (y : Nat) => a y\n\
   theorem probeShareImp (x : Nat) (p : x = x) : x = x :=\n\
     let a := trans.{0} p p in\n\
     trans.{0} a a\n\
   theorem probeShareImpPoly (x : Nat) (p : x = x) : x = x :=\n\
     let a := trans p p in\n\
     trans a a\n\
   theorem probeShareAnn (x : Nat) (p : x = x) : x = x :=\n\
     let a := trans p p in\n\
     (trans a a : x = x)\n\
   def idBool (w : Bool) : Bool := match w with | true => true | false => false end\n\
   def probeDepMatchScrut : Bool * Path Bool true true :=\n\
     let b : Bool := true in\n\
     (b, match b return (w. Path Bool (idBool w) w) with\n\
         | true => <i> true\n\
         | false => <i> false\n\
         end)\n\
   def probeDepSigma : Sigma (b0 : Bool) * (Bool * Path Bool b0 true) :=\n\
     let b : Bool := true in\n\
     let p : Sigma (w : Bool) * Path Bool w true := (b, <i> true) in\n\
     (fst p, (b, snd p))\n\
   def probeHitBoundary : Path S1 base base :=\n\
     let l : Path S1 base base := <j> loop j in\n\
     let f : S1 -> S1 := fun (z : S1) =>\n\
       match z with\n\
       | base => l @ 0\n\
       | loop k => l @ k\n\
       end in\n\
     <i> f (l @ i)\n"

private def letProbeReport? : Option CheckSurfaceReport :=
  match checkSurfaceCharModules (fun mn => if mn == pathToModName "LetProbe" then some letProbeSrc.toList else none)
      (pathToModName "LetProbe") 512 with
  | .ok rep => some rep
  | .error _ => none

private def letProbeBody? (nm : String) : Option ETm :=
  letProbeReport?.bind fun rep =>
    ((rep.coreReport.modules.flatMap (·.decls)).find? (fun d => d.name == nm.toList)).bind (·.body)

#guard letProbeReport?.isSome
-- No lambda binds `a` or `b` in `probeZeta`: both were substituted.
private def letProbeMentions (nm pat : String) : Bool :=
  match letProbeBody? nm with
  | some b => ((prettyCoreExpr b.named).splitOn pat).length > 1
  | none => false

#guard (letProbeBody? "probeZeta").isSome && !letProbeMentions "probeZeta" "fun (a" &&
  !letProbeMentions "probeZeta" "fun (b"
-- `probeBeta`, `probeShareImp`, `probeShareImpPoly`, and `probeShareAnn` all share `a` via β-redex (#98).
#guard letProbeMentions "probeBeta" "(fun (a : Nat) =>"
#guard letProbeMentions "probeShareImp" "(fun (a :"
#guard letProbeMentions "probeShareImpPoly" "(fun (a :"
#guard letProbeMentions "probeShareAnn" "(fun (a :"
-- A value whose one use can run again stays shared (#593): in a function, in the step of a recursion, and
-- under an inner `let`.
#guard ["probeInFun", "probeInFunHidden", "probeInStep", "probeInListStep", "probeInLet"].all
  (letProbeMentions · "(fun (a : Nat) =>")
-- One use that runs at most once is expanded, and so is a value that costs nothing.
#guard ["probeOnce", "probeOnceInBranch", "probeOnceInLet", "probeFreeVar", "probeFreeFun"].all fun nm =>
  (letProbeBody? nm).isSome && !letProbeMentions nm "fun (a"
-- Dependent match-scrutinee, dependent `Sigma` projection, and HIT boundary uses zeta-expand cleanly.
#guard (letProbeBody? "probeDepMatchScrut").isSome && !letProbeMentions "probeDepMatchScrut" "fun (b"
#guard (letProbeBody? "probeDepSigma").isSome && !letProbeMentions "probeDepSigma" "fun (b"
#guard (letProbeBody? "probeHitBoundary").isSome && !letProbeMentions "probeHitBoundary" "fun (l"

-- 57b. Issue #593: a value is shared too when both parts of a pair are used, inside a pair, and when its one
--      use may run many times. Each shape that is shared has a twin that is not. In `openType` (#711) the type of
--      `f` has a metavariable for `A` when `f` comes into scope.
private def letOnceSrc : String :=
  "module LetOnce\n\
   def dup (n : Nat) : Nat * Nat := (n, n)\n\
   def k2 (m n : Nat) : Nat := m\n\
   def app3 (f : Nat -> Nat) : Nat := f 3\n\
   def bothParts (n : Nat) : Nat := let a : Nat * Nat := dup n in k2 (fst a) (snd a)\n\
   def onePart (n : Nat) : Nat := let a : Nat * Nat := dup n in snd a\n\
   def swapped (n : Nat) : Nat * Nat := let a : Nat * Nat := dup n in (snd a, fst a)\n\
   def underLam (n : Nat) : Nat -> Nat := let a : Nat := k2 n n in fun b => k2 a b\n\
   def passedOn (n : Nat) : Nat := let a : Nat := k2 n n in app3 (fun b => k2 a b)\n\
   def inStep (n m : Nat) : Nat :=\n\
     let a : Nat := k2 n n in match m with | zero => zero | succ k => k2 (inStep n k) a end\n\
   def inCase (n : Nat) (b : Bool) : Nat :=\n\
     let a : Nat := k2 n n in match b with | true => k2 n a | false => zero end\n\
   def Num {A : U 0} (x : A) : U 0 := Nat\n\
   def openType (f : Num zero -> Num zero -> Nat) (n : Nat) : Nat := let a : Nat := k2 n n in f a a\n"

private def letOnceShares? (nm : String) : Option Bool := do
  let rep ← (checkSurfaceCharModules
    (fun mn => if mn == pathToModName "LetOnce" then some letOnceSrc.toList else none)
    (pathToModName "LetOnce") 512).toOption
  let d ← (rep.coreReport.modules.flatMap (·.decls)).find? (fun d => d.name == nm.toList)
  let b ← d.body
  return ((prettyCoreExpr b.named).splitOn "(fun (a :").length > 1

#guard ["bothParts", "swapped", "underLam", "passedOn", "inStep", "openType"].all (letOnceShares? · == some true)
#guard ["onePart", "inCase"].all (letOnceShares? · == some false)

-- Negative control: wrong endpoint under shared `let` chain must fail typechecking.
private def letShareBadSrc : String :=
  "module LetShareBad\n" ++ letPathPrelude ++
  "theorem bad (x : Nat) (p : x = succ x) : x = x :=\n\
     let a := p in\n\
     trans a a\n"

#guard match checkSurfaceCharModules
    (fun mn => if mn == pathToModName "LetShareBad" then some letShareBadSrc.toList else none)
    (pathToModName "LetShareBad") 512 with
  | .error _ => true
  | .ok _ => false

-- Smoke test: a chain of eight `let`s, each `ap succ` of the previous one, elaborates.
private def letChainSrc (n : Nat) : String :=
  let succs (k : Nat) (v : String) : String :=
    String.join (List.replicate k "succ (") ++ v ++ String.join (List.replicate k ")")
  "module LetChain\n" ++ letPathPrelude ++
  s!"theorem t (x y : Nat) (p : x = y) : {succs n "x"} = {succs n "y"} :=\n" ++
  "  let a1 := ap.{0, 0} (fun (w : Nat) => succ w) p in\n" ++
  String.join ((List.range (n - 1)).map fun i =>
    s!"  let a{i + 2} := ap.\{0, 0} (fun (w : Nat) => succ w) a{i + 1} in\n") ++
  s!"  a{n}\n"

#guard match checkSurfaceCharModules (fun mn => if mn == pathToModName "LetChain" then some (letChainSrc 8).toList else none)
    (pathToModName "LetChain") 512 with
  | .ok rep => rep.coreReport.decls.length == 5
  | .error _ => false

-- 58. Issue #252: Zeta-expanded `let` whose right-hand side binds dimension `i` (`<i>`, `(i. A)`,
--     `coe (i. A)`, `hcom ... -> i.`, `match ... | loop i => ...`, `pushoutRec ... (b i. ...)`)
--     validates cleanly under a later `i` dimension binder, whereas free `i` occurrences in a
--     zeta-expanded `let` RHS or free endpoints remain rejected by both `Elab` and `Validate`.
private def letBoundDimSrc : String :=
  "module LetBoundDim\n" ++
  "def plamSame : Path S1 base base :=\n\
     let l : Path S1 base base := <i> loop i in\n\
     <i> l @ i\n\
   def hitBoundSame : Path S1 base base :=\n\
     let l : Path S1 base base := <i> loop i in\n\
     let f : S1 -> S1 := fun (z : S1) =>\n\
       match z with\n\
       | base => l @ 0\n\
       | loop i => l @ i\n\
       end in\n\
     <i> f (l @ i)\n\
   def pathPBoundSame : U 0 -> U 0 :=\n\
     let T : U 0 := PathP (i. S1) base base in\n\
     fun (A : U 0) => PathP (i. T) (<i> base) (<i> base)\n\
   def coeBoundSame : Path Bool true true :=\n\
     let c : Bool := coe (i. Bool) 0 1 true in\n\
     <i> c\n\
   def hcomBoundSame : Path S1 base base :=\n\
     let h : S1 := hcom S1 0 0 [0 = 1 -> i. base] base in\n\
     <i> h\n\
   def suspBoundSame : Path S1 base base :=\n\
     let m : S1 := pushoutRec (_. S1) (_. base) (_. base) (b i. loop i)\n\
       (inlP tt : Pushout Unit Unit Bool (fun _ => tt) (fun _ => tt)) in\n\
     <i> m\n"

private def letBoundDimReport? : Option CheckSurfaceReport :=
  match checkSurfaceCharModules
      (fun mn => if mn == pathToModName "LetBoundDim" then some letBoundDimSrc.toList else none)
      (pathToModName "LetBoundDim") 512 with
  | .ok rep => some rep
  | .error _ => none

#guard match letBoundDimReport? with
  | some rep => rep.coreReport.decls.length == 6
  | none => false

-- Verify `plamSame` and `hitBoundSame` truly zeta-expanded `l` (no `fun (l` wrapper).
private def letBoundDimBody? (nm : String) : Option ETm :=
  letBoundDimReport?.bind fun rep =>
    ((rep.coreReport.modules.flatMap (·.decls)).find? (fun d => d.name == nm.toList)).bind (·.body)

#guard match letBoundDimBody? "plamSame", letBoundDimBody? "hitBoundSame" with
  | some b1, some b2 =>
      ((prettyCoreExpr b1.named).splitOn "fun (l").length == 1 &&
      ((prettyCoreExpr b2.named).splitOn "fun (l").length == 1
  | _, _ => false

-- A free dimension `i` in a dependent `let`, whose value core has under another binder `i`. `p` keeps the
-- outer `i`: the two versions differ in which boundary is constant.
private def letFreeDim (ty : String) : Bool :=
  match hygFile "LetFreeDim" ("module LetFreeDim\n\
     def f : " ++ ty ++ " := <i> let p : S1 := loop i in <i> p\n") with
  | .ok _ => true
  | _ => false
#guard letFreeDim "PathP (i. Path S1 (loop i) (loop i)) (<i> base) (<i> base)"
#guard !letFreeDim "PathP (i. Path S1 base base) (<i> loop i) (<i> loop i)"

-- Negative control 2: the matcher itself refuses core `<i> <i> loop i` for `<i> let p := loop i in <i> p`,
-- where the author's `i` is the outer binder, and accepts core with that binder.
private def letDimSurface252 : SurfaceExpr :=
  .plam ['i'] (.letIn ['p'] none (.leaf (.loop (.var ['i']))) (.plam ['i'] (.var ['p'] none)))
private def globals252 : Numbered.Globals := ⟨['d'], [], [['M']], [], []⟩
#guard !Numbered.check globals252 {} letDimSurface252 (.plam ['i'] (.plam ['i'] (.loop (.var 0))))
#guard Numbered.check globals252 {} letDimSurface252 (.plam ['i'] (.plam ['i'] (.loop (.var 1))))

end Feijoa.Surface.Tests
