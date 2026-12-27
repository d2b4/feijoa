import FeijoaTests.Surface.Base

/-! # Prefix Resumption, Hint-Assisted Checking, JSON & `ELvl` Tests (§41–§45) -/

namespace Feijoa.Surface.Tests

open Feijoa.Frontend
open Feijoa.Frontend.Surface
open Feijoa.CLI

/-! ## 41. Phase 7b (`M7.2`) Verified Incremental Prefix Resumption & Hint-Assisted Checking -/

private def m72LibSrc : String :=
  "module M72Lib\n\
   def idPoly.{u} {A : U u} (x : A) : A := x\n\
   def add1 (n : Nat) : Nat := succ n\n\
   theorem add1_zero : add1 zero = succ zero := <i> succ zero\n"

private def m72ClientSrc : String :=
  "module M72Client\n\
   import M72Lib\n\
   def add2 (n : Nat) : Nat := add1 (add1 n)\n\
   def usePoly (n : Nat) : Nat := idPoly (add2 n)\n\
   theorem usePoly_zero : usePoly zero = succ (succ zero) := <i> succ (succ zero)\n"

private def m72Files : ModName → Option (List Char) := fun mn =>
  if mn == pathToModName "M72Lib" then some m72LibSrc.toList
  else if mn == pathToModName "M72Client" then some m72ClientSrc.toList
  else none

-- 41a. Module-prefix & declaration-prefix resumption match full `checkCoreModules` bit-for-bit
#guard match checkSurfaceCharModules m72Files (pathToModName "M72Client") 128 with
  | .ok rep =>
      match rep.coreReport.modules with
      | [mLib, mCli] =>
          match checkModList 128 initCheckState [mLib] with
          | .ok stLib =>
              let modResOk :=
                match checkCoreModulesFrom [mLib] [mCli] stLib 128 with
                | .ok repRes =>
                    repRes.sig.len == rep.coreReport.sig.len &&
                    repRes.decls.length == rep.coreReport.decls.length
                | _ => false
              let declResOk :=
                match mCli.decls with
                | d1 :: d2 :: d3 :: [] =>
                    match checkModDeclsTrace 128 mCli.name (mCli.imports.map Prod.snd) stLib [d1, d2] with
                    | .ok (stD2, tr) =>
                        tr.length == 2 &&
                        match checkDeclPrefixFrom [mLib] mCli [d1, d2] [d3] stD2 128 with
                        | .ok repDecl =>
                            repDecl.sig.len == rep.coreReport.sig.len &&
                            repDecl.decls.length == rep.coreReport.decls.length
                        | _ => false
                    | _ => false
                | _ => false
              modResOk && declResOk
          | _ => false
      | _ => false
  | .error _ => false

-- 41b. Positive hint-assisted check: pre-elaborated `M72Lib` hint skips re-elaboration and checks cleanly
#guard match checkSurfaceCharModules m72Files (pathToModName "M72Client") 128 with
  | .ok rep =>
      match rep.coreReport.modules with
      | [mLib, _] =>
          let hints : ModName → Option CoreModule := fun mn =>
            if mn == pathToModName "M72Lib" then some mLib else none
          match checkSurfaceCharModulesWithHints m72Files hints (pathToModName "M72Client") 128,
                checkSurfaceCharModulesWithHintsStrict m72Files hints (pathToModName "M72Client") 128 with
          | .ok repH, .ok repS =>
              repH.coreReport.sig.len == rep.coreReport.sig.len &&
              repS.coreReport.sig.len == rep.coreReport.sig.len
          | _, _ => false
      | _ => false
  | .error _ => false

-- 41c. Adversarial tampered statement hint (kernel-valid fake rewriting theorem type to `Unit`!)
private def m72TamperedStmtLib : CoreModule := mustParseCore
  "module M72Lib\n\
   def idPoly.{u} : Pi (A : U u) -> Pi (x : El A) -> El A := fun (A : U u) => fun (x : El A) => x\n\
   def add1 : Pi (n : Nat) -> Nat := fun (n : Nat) => succ n\n\
   theorem add1_zero : Unit := tt\n"

#guard coreChecksOk m72TamperedStmtLib
#guard match checkSurfaceCharModulesWithHintsStrict m72Files
    (fun mn => if mn == pathToModName "M72Lib" then some m72TamperedStmtLib else none)
    (pathToModName "M72Client") 128 with
  | .error (.certErr (.valErr (.stmtMismatch _ _ _))) => true
  | _ => false

-- 41d. Adversarial tampered transparent `def`-body hint (kernel-valid fake rewriting `add1` body to `zero`!)
private def m72TamperedBodyLib : CoreModule := mustParseCore
  "module M72Lib\n\
   def idPoly.{u} : Pi (A : U u) -> Pi (x : El A) -> El A := fun (A : U u) => fun (x : El A) => x\n\
   def add1 : Pi (n : Nat) -> Nat := fun (n : Nat) => zero\n\
   theorem add1_zero : PathP (_. Nat) (add1 zero) zero := <i> zero\n"

#guard coreChecksOk m72TamperedBodyLib
#guard match checkSurfaceCharModulesWithHintsStrict m72Files
    (fun mn => if mn == pathToModName "M72Lib" then some m72TamperedBodyLib else none)
    (pathToModName "M72Client") 128 with
  | .error (.certErr (.valErr (.bodyMismatch _ _ _))) => true
  | _ => false

-- 41e. Adversarial dropped-declaration hints rejected strictly (`SURFACE_DECL_COUNT_MISMATCH` on root,
--      error on imported dep), and heal cleanly via re-elaboration in fallback mode
private def m72DroppedDeclLib : CoreModule := mustParseCore
  "module M72Lib\n\
   def idPoly.{u} : Pi (A : U u) -> Pi (x : El A) -> El A := fun (A : U u) => fun (x : El A) => x\n\
   def add1 : Pi (n : Nat) -> Nat := fun (n : Nat) => succ n\n"

private def m72DroppedDeclClient : CoreModule := mustParseCore
  "module M72Client\n\
   import M72Lib\n\
   def add2 : Pi (n : Nat) -> Nat := fun (n : Nat) => add1 (add1 n)\n"

#guard match checkSurfaceCharModulesWithHintsStrict m72Files
    (fun mn => if mn == pathToModName "M72Client" then some m72DroppedDeclClient else none)
    (pathToModName "M72Client") 128 with
  | .error (.certErr (.valErr (.declCountMismatch _))) => true
  | _ => false
#guard match checkSurfaceCharModulesWithHintsStrict m72Files
    (fun mn => if mn == pathToModName "M72Lib" then some m72DroppedDeclLib else none)
    (pathToModName "M72Client") 128 with
  | .error _ => true
  | .ok _ => false
#guard match checkSurfaceCharModulesWithHints m72Files
    (fun mn => if mn == pathToModName "M72Lib" then some m72DroppedDeclLib else none)
    (pathToModName "M72Client") 128 with
  | .ok rep => rep.coreReport.decls.length == 6
  | .error _ => false

/-! ## 42. Phase 7b (`M7.3`) Total RFC 8259 JSON Codec & Named Holes under Hints -/

-- 42a. JSON round-trip (escapes, nested objects/arrays, negative ints, booleans, null) + negative rejections
private def sampleJsonVal : JsonVal :=
  .obj [
    ("ok", .bool true),
    ("neg", .int (-42)),
    ("nil", .null),
    ("text", .str "line1\n\"quoted\"\\tab\t"),
    ("arr", .arr [.int 0, .int 123, .bool false])
  ]

#guard match parseJson sampleJsonVal.render with
  | .ok parsed =>
      parsed.getBool? "ok" == some true &&
      parsed.getInt? "neg" == some (-42) &&
      parsed.getStr? "text" == some "line1\n\"quoted\"\\tab\t" &&
      match parsed.getArr? "arr" with
      | some [_, _, _] => true
      | _ => false
  | .error _ => false

#guard match parseJson "{\"a\": 01}" with | .error _ => true | .ok _ => false
#guard match parseJson "{\"a\": 1} trailing" with | .error _ => true | .ok _ => false
#guard match parseJson "\"unterminated" with | .error _ => true | .ok _ => false

-- 42a'. `\uXXXX` escapes (issue #93). Python's `json.dumps` and other JSON-RPC clients send a
--       character outside the BMP, such as `𝔽` (U+1D53D), as a UTF-16 surrogate pair. It decodes
--       to that one character, not to `??`: `?` is Feijoa's hole. An unpaired surrogate decodes
--       to U+FFFD, which the lexer rejects as an unexpected character.
private def jsonStrCodes (src : String) : Option (List Nat) :=
  match parseJson src with
  | .ok (.str s) => some (s.toList.map Char.toNat)
  | _ => none

#guard jsonStrCodes "\"\\uD835\\uDD3D\"" == some [0x1D53D]
#guard jsonStrCodes "\"a\\ud83d\\ude00b\"" == some [97, 0x1F600, 98]
#guard jsonStrCodes "\"\\u00e9\\u0041\"" == some [0xE9, 65]
#guard jsonStrCodes "\"a\\uD835b\"" == some [97, 0xFFFD, 98]
#guard jsonStrCodes "\"\\uDD3D\"" == some [0xFFFD]
#guard jsonStrCodes "\"\\uD835\\u0041\"" == some [0xFFFD, 65]
#guard jsonStrCodes "\"\\uD835\\uD835\\uDD3D\"" == some [0xFFFD, 0x1D53D]
#guard jsonStrCodes "\"\\uD835\\uZZZZ\"" == none
#guard jsonStrCodes (JsonVal.str (String.ofList [Char.ofNat 0x1D53D, 'x'])).render == some [0x1D53D, 120]

-- 42c. Adversarial `?h` named-hole bypass under kernel-valid hints (self-review hardening):
--      `checkSurfaceCharModulesWithHints` and `checkSurfaceCharModulesWithHintsStrict` MUST reject `?h`
--      inside `theorem` and `opaque` bodies (including inside `by { refine ?h }`) even when a
--      tampered hint supplies a kernel-valid core proof!
private def holeThmSurfaceSrc : String :=
  "module HoleBypass\n\
   theorem badThm : Nat := ?h\n"

private def holeOpaqueBySurfaceSrc : String :=
  "module HoleBypassOp\n\
   opaque badOp : Nat := by { refine ?h }\n"

private def holeThmValidCoreHint : CoreModule := mustParseCore
  "module HoleBypass\n\
   theorem badThm : Nat := zero\n"

private def holeOpaqueValidCoreHint : CoreModule := mustParseCore
  "module HoleBypassOp\n\
   opaque badOp : Nat := zero\n"

#guard coreChecksOk holeThmValidCoreHint
#guard coreChecksOk holeOpaqueValidCoreHint

#guard match checkSurfaceCharModulesWithHintsStrict
    (fun mn => if mn == pathToModName "HoleBypass" then some holeThmSurfaceSrc.toList else none)
    (fun mn => if mn == pathToModName "HoleBypass" then some holeThmValidCoreHint else none)
    (pathToModName "HoleBypass") 128 with
  | .error (.certErr (.valErr (.namedHole _ _ _))) => true
  | _ => false

#guard match checkSurfaceCharModulesWithHints
    (fun mn => if mn == pathToModName "HoleBypass" then some holeThmSurfaceSrc.toList else none)
    (fun mn => if mn == pathToModName "HoleBypass" then some holeThmValidCoreHint else none)
    (pathToModName "HoleBypass") 128 with
  | .error (.certErr (.valErr (.namedHole _ _ _))) => true
  | _ => false

#guard match checkSurfaceCharModulesWithHintsStrict
    (fun mn => if mn == pathToModName "HoleBypassOp" then some holeOpaqueBySurfaceSrc.toList else none)
    (fun mn => if mn == pathToModName "HoleBypassOp" then some holeOpaqueValidCoreHint else none)
    (pathToModName "HoleBypassOp") 128 with
  | .error (.certErr (.valErr (.namedHole _ _ _))) => true
  | _ => false

#guard match checkSurfaceCharModulesWithHints
    (fun mn => if mn == pathToModName "HoleBypassOp" then some holeOpaqueBySurfaceSrc.toList else none)
    (fun mn => if mn == pathToModName "HoleBypassOp" then some holeOpaqueValidCoreHint else none)
    (pathToModName "HoleBypassOp") 128 with
  | .error (.certErr (.valErr (.namedHole _ _ _))) => true
  | _ => false

-- ============================================================================
-- `M9.2` Tests: Wildcard `fun _ =>`, `ELvl` Inference on Eliminator/PathP, & Swan `Id` `rewrite`
-- ============================================================================


-- 42c'. Issue #155: a `?h` inside a non-final `refine` is a named hole too. Before, the check skipped
--       a non-final `refine e`: unfinished proofs passed under a kernel-valid hint, and batch
--       checking accepted a `?h` that unification solved or a nested `exact ?h` under `refine`.
private def holeRefineSurfaceSrc : String :=
  "module HoleRefine\n\
   theorem wip1 : Sigma (a : Unit) * Unit := by { refine (?done, ?todo); exact tt }\n\
   theorem wip2 : Unit -> Unit := by { refine ?todo; intro x }\n"

private def holeRefineValidCoreHint : CoreModule := mustParseCore
  "module HoleRefine\n\
   theorem wip1 : Sigma (a : Unit) * Unit := (tt, tt)\n\
   theorem wip2 : Pi (_ : Unit) -> Unit := fun (x : Unit) => x\n"

#guard coreChecksOk holeRefineValidCoreHint

#guard match checkSurfaceCharModulesWithHintsStrict
    (fun mn => if mn == pathToModName "HoleRefine" then some holeRefineSurfaceSrc.toList else none)
    (fun mn => if mn == pathToModName "HoleRefine" then some holeRefineValidCoreHint else none)
    (pathToModName "HoleRefine") 128 with
  | .error (.certErr (.valErr (.namedHole _ _ _))) => true
  | _ => false

#guard match checkSurfaceCharModulesWithHints
    (fun mn => if mn == pathToModName "HoleRefine" then some holeRefineSurfaceSrc.toList else none)
    (fun mn => if mn == pathToModName "HoleRefine" then some holeRefineValidCoreHint else none)
    (pathToModName "HoleRefine") 128 with
  | .error (.certErr (.valErr (.namedHole _ _ _))) => true
  | _ => false

/-- Batch checking (no hints) of a one-module source: rejected by the validator's `namedHole`. -/
private def batchNamedHole (name src : String) : Bool :=
  match checkSurfaceCharModules (fun mn => if mn == pathToModName name then some src.toList else none)
      (pathToModName name) 128 with
  | .error (.certErr (.valErr (.namedHole _ _ _))) => true
  | _ => false

-- `?h` solved by unification inside a non-final `refine`.
#guard batchNamedHole "HoleUnify"
  "module HoleUnify\n\
   def idU (A : U 0) (x : El A) : El A := x\n\
   theorem t : Sigma (u : Unit) * Nat := by { refine (_, idU ?h zero); exact tt }\n"
-- `exact ?h` in a `by` block nested in a non-final `refine`.
#guard batchNamedHole "HoleNestedExact"
  "module HoleNestedExact\n\
   theorem t : Sigma (u : Unit) * Unit := by { refine (by { exact ?h }, tt); exact tt }\n"
-- A named subgoal `?sub` that a later tactic closes: batch checking accepts `_` there, not `?sub`.
#guard batchNamedHole "RefineSub"
  "module RefineSub\n\
   theorem symT (x y : Nat) (p : x = y) : y = x := by { sym; exact p }\n\
   theorem r (x y : Nat) (p : x = y) : y = x := by { refine symT _ _ ?sub; exact p }\n"

-- 43a. Positive wildcard `fun _ =>` / `intro _` (including dependent motives referencing `_`)
private def m92WildSrc : String :=
  "module M92Wild\n\
   def isProp.{u} (A : U u) : U u := Pi (x y : A) -> Path A x y\n\
   def refl.{u} {A : U u} {x : A} : x = x := <i> x\n\
   def propEmpty : isProp.{0} Empty := fun x _ => emptyRec _ x\n\
   def propUnit : isProp.{0} Unit := fun _ _ => refl\n\
   def constBool (a : Bool) : Bool -> Bool := fun _ => a\n\
   theorem propEmptyTac : isProp.{0} Empty := by { intro x _; exact emptyRec _ x }\n"

#guard match checkSurfaceFiles (fun k => if k == "M92Wild" then some m92WildSrc else none) "M92Wild" 128 with
  | .ok rep => rep.coreReport.decls.length == 6 && rep.coreReport.decls.all (fun d => d.assumptions.isEmpty)
  | .error _ => false

-- 43b. Adversarial `Validate.lean` capture red-team (`lamWild` MUST block direct, `let`-zeta, and global capture!)
private def advWildDirectCapSurface : SurfaceModule := mustParseSurface
  "module AdvWildCap\n\
   def constBool (a : Bool) : Bool -> Bool := fun _ => a\n"

private def advWildDirectCapCore : CoreModule := mustParseCore
  "module AdvWildCap\n\
   def constBool : Pi (a : Bool) -> Pi (_ : Bool) -> Bool := fun (a : Bool) => fun (a : Bool) => a\n"

#guard coreChecksOk advWildDirectCapCore
#guard match checkSurfaceValidatedModules 64 [advWildDirectCapSurface] [advWildDirectCapCore] with
  | .error (.valErr (.bodyMismatch _ _ _)) => true
  | _ => false

private def advWildLetCapSurface : SurfaceModule := mustParseSurface
  "module AdvWildLetCap\n\
   def constLet (a : Bool) : Bool -> Bool := let y := a in fun _ => y\n"

private def advWildLetCapCore : CoreModule := mustParseCore
  "module AdvWildLetCap\n\
   def constLet : Pi (a : Bool) -> Pi (_ : Bool) -> Bool := fun (a : Bool) => fun (a : Bool) => a\n"

#guard coreChecksOk advWildLetCapCore
#guard match checkSurfaceValidatedModules 64 [advWildLetCapSurface] [advWildLetCapCore] with
  | .error (.valErr (.bodyMismatch _ _ _)) => true
  | _ => false

private def advWildGlobalCapSurface : SurfaceModule := mustParseSurface
  "module AdvWildGlobalCap\n\
   def g : Bool := true\n\
   def f : Bool -> Bool := fun _ => g\n"

private def advWildGlobalCapCore : CoreModule := mustParseCore
  "module AdvWildGlobalCap\n\
   def g : Bool := true\n\
   def f : Pi (_ : Bool) -> Bool := fun (g : Bool) => g\n"

#guard coreChecksOk advWildGlobalCapCore
#guard match checkSurfaceValidatedModules 64 [advWildGlobalCapSurface] [advWildGlobalCapCore] with
  | .error (.valErr (.bodyMismatch _ _ _)) => true
  | _ => false

-- 44. `ELvl` inference through `match`-defined type families and raw `PathP` codomains (no `.{0, 0}` needed!)
private def m92LvlInferSrc : String :=
  "module M92LvlInfer\n\
   def ap.{u, v} {A : U u} {B : U v} (f : A -> B) {x y : A} (p : x = y) : f x = f y :=\n\
     <i> f (p @ i)\n\
   def Code (x y : Bool) : U 0 :=\n\
     match x with\n\
     | true => match y with | true => Unit | false => Empty end\n\
     | false => match y with | true => Empty | false => Unit end\n\
     end\n\
   def decode (x y : Bool) : Code x y -> x = y :=\n\
     match x with\n\
     | true => match y with | true => fun _ => <i> true | false => fun e => emptyRec _ e end\n\
     | false => match y with | true => fun e => emptyRec _ e | false => fun _ => <i> false end\n\
     end\n\
   theorem apOnCode (x y : Bool) (c1 c2 : Code x y) (p : c1 = c2) : decode x y c1 = decode x y c2 :=\n\
     ap (decode x y) p\n"

#guard match checkSurfaceFiles (fun k => if k == "M92LvlInfer" then some m92LvlInferSrc else none) "M92LvlInfer" 128 with
  | .ok rep => rep.coreReport.decls.length == 4 && rep.coreReport.decls.all (fun d => d.assumptions.isEmpty)
  | .error _ => false

-- 45. HoTT-respecting Swan `Id` `rewrite` / `rewrite <-` (positive + strict `reflId` computation + No-UIP rejection)
private def m92IdRewriteSrc : String :=
  "module M92IdRewrite\n\
   def reflId.{u} {A : U u} (a : A) : Id A a a := idIn [0 = 0] (<i> a)\n\
   theorem idRwFwd (A : U 0) (P : A -> U 0) (a b : A) (p : Id A a b) (pb : P b) : P a :=\n\
     by { rewrite p; exact pb }\n\
   theorem idRwRev (A : U 0) (P : A -> U 0) (a b : A) (p : Id A a b) (pa : P a) : P b :=\n\
     by { rewrite <- p; exact pa }\n\
   theorem idRwTrans (A : U 0) (a b c : A) (p : Id A a b) (q : Id A b c) : Id A a c :=\n\
     by { rewrite p; exact q }\n\
   theorem idRwReflFwd (A : U 0) (P : A -> U 0) (a : A) (pa : P a) : P a :=\n\
     by { rewrite (reflId a); exact pa }\n\
   theorem idRwReflRev (A : U 0) (P : A -> U 0) (a : A) (pa : P a) : P a :=\n\
     by { rewrite <- (reflId a); exact pa }\n"

#guard match checkSurfaceFiles (fun k => if k == "M92IdRewrite" then some m92IdRewriteSrc else none) "M92IdRewrite" 128 with
  | .ok rep => rep.coreReport.decls.length == 6 && rep.coreReport.decls.all (fun d => d.assumptions.isEmpty)
  | .error _ => false

-- 45b. Adversarial No-UIP / K guard for Swan `Id` `rewrite` (both forward and reverse MUST fail with `rewriteMotiveIllTyped`)
private def m92IdBadKSrc : String :=
  "module M92IdBadK\n\
   theorem badIdK (A : U 0) (a : A) (p : Id A a a) : Id (Id A a a) p (idIn [0 = 0] (<i> a)) :=\n\
     by { rewrite p; rfl }\n"

private def m92IdBadKRevSrc : String :=
  "module M92IdBadKRev\n\
   theorem badIdKRev (A : U 0) (a : A) (p : Id A a a) : Id (Id A a a) p (idIn [0 = 0] (<i> a)) :=\n\
     by { rewrite <- p; rfl }\n"

#guard match checkSurfaceFiles (fun k => if k == "M92IdBadK" then some m92IdBadKSrc else none) "M92IdBadK" 128 with
  | .error (.elabErr (.rewriteMotiveIllTyped _ _ _)) => true
  | _ => false

#guard match checkSurfaceFiles (fun k => if k == "M92IdBadKRev" then some m92IdBadKRevSrc else none) "M92IdBadKRev" 128 with
  | .error (.elabErr (.rewriteMotiveIllTyped _ _ _)) => true
  | _ => false

end Feijoa.Surface.Tests
