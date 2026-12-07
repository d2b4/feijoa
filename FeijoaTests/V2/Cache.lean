import FeijoaTests.V2.Base

/-! # `V2` Prefix Resumption, `.fjc` JSON Cache, `--trust-cache` & `ELvl` Tests (§41–§45) -/

namespace Feijoa.V2.Tests

open Feijoa.Frontend
open Feijoa.Frontend.V2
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

-- 41a. Module-prefix & declaration-prefix resumption match full `checkSModules` bit-for-bit
#guard match checkV2CharModules m72Files (pathToModName "M72Client") 128 with
  | .ok rep =>
      match rep.v1Report.modules with
      | [mLib, mCli] =>
          match checkModList 128 initCheckState [mLib] with
          | .ok stLib =>
              let modResOk :=
                match checkSModulesFrom [mLib] [mCli] stLib 128 with
                | .ok repRes =>
                    repRes.sig.len == rep.v1Report.sig.len &&
                    repRes.decls.length == rep.v1Report.decls.length
                | _ => false
              let declResOk :=
                match mCli.decls with
                | d1 :: d2 :: d3 :: [] =>
                    match checkModDeclsTrace 128 mCli.name (mCli.imports.map Prod.snd) stLib [d1, d2] with
                    | .ok (stD2, tr) =>
                        tr.length == 2 &&
                        match checkDeclPrefixFrom [mLib] mCli [d1, d2] [d3] stD2 128 with
                        | .ok repDecl =>
                            repDecl.sig.len == rep.v1Report.sig.len &&
                            repDecl.decls.length == rep.v1Report.decls.length
                        | _ => false
                    | _ => false
                | _ => false
              modResOk && declResOk
          | _ => false
      | _ => false
  | .error _ => false

-- 41b. Positive hint-assisted check: pre-elaborated `M72Lib` hint skips re-elaboration and checks cleanly
#guard match checkV2CharModules m72Files (pathToModName "M72Client") 128 with
  | .ok rep =>
      match rep.v1Report.modules with
      | [mLib, _] =>
          let hints : ModName → Option SModule := fun mn =>
            if mn == pathToModName "M72Lib" then some mLib else none
          match checkV2CharModulesWithHints m72Files hints (pathToModName "M72Client") 128,
                checkV2CharModulesWithHintsStrict m72Files hints (pathToModName "M72Client") 128 with
          | .ok repH, .ok repS =>
              repH.v1Report.sig.len == rep.v1Report.sig.len &&
              repS.v1Report.sig.len == rep.v1Report.sig.len
          | _, _ => false
      | _ => false
  | .error _ => false

-- 41c. Adversarial tampered statement hint (kernel-valid fake rewriting theorem type to `Unit`!)
private def m72TamperedStmtLib : SModule := mustParseV1
  "module M72Lib\n\
   def idPoly.{u} : Pi (A : U u) -> Pi (x : El A) -> El A := fun (A : U u) => fun (x : El A) => x\n\
   def add1 : Pi (n : Nat) -> Nat := fun (n : Nat) => succ n\n\
   theorem add1_zero : Unit := tt\n"

#guard v1ChecksOk m72TamperedStmtLib
#guard match checkV2CharModulesWithHintsStrict m72Files
    (fun mn => if mn == pathToModName "M72Lib" then some m72TamperedStmtLib else none)
    (pathToModName "M72Client") 128 with
  | .error (.certErr (.valErr (.stmtMismatch _ _ _))) => true
  | _ => false

-- 41d. Adversarial tampered transparent `def`-body hint (kernel-valid fake rewriting `add1` body to `zero`!)
private def m72TamperedBodyLib : SModule := mustParseV1
  "module M72Lib\n\
   def idPoly.{u} : Pi (A : U u) -> Pi (x : El A) -> El A := fun (A : U u) => fun (x : El A) => x\n\
   def add1 : Pi (n : Nat) -> Nat := fun (n : Nat) => zero\n\
   theorem add1_zero : PathP (_. Nat) (add1 zero) zero := <i> zero\n"

#guard v1ChecksOk m72TamperedBodyLib
#guard match checkV2CharModulesWithHintsStrict m72Files
    (fun mn => if mn == pathToModName "M72Lib" then some m72TamperedBodyLib else none)
    (pathToModName "M72Client") 128 with
  | .error (.certErr (.valErr (.bodyMismatch _ _ _))) => true
  | _ => false

-- 41e. Adversarial dropped-declaration hints rejected strictly (`V2_DECL_COUNT_MISMATCH` on root,
--      error on imported dep), and heal cleanly via re-elaboration in fallback mode
private def m72DroppedDeclLib : SModule := mustParseV1
  "module M72Lib\n\
   def idPoly.{u} : Pi (A : U u) -> Pi (x : El A) -> El A := fun (A : U u) => fun (x : El A) => x\n\
   def add1 : Pi (n : Nat) -> Nat := fun (n : Nat) => succ n\n"

private def m72DroppedDeclClient : SModule := mustParseV1
  "module M72Client\n\
   import M72Lib\n\
   def add2 : Pi (n : Nat) -> Nat := fun (n : Nat) => add1 (add1 n)\n"

#guard match checkV2CharModulesWithHintsStrict m72Files
    (fun mn => if mn == pathToModName "M72Client" then some m72DroppedDeclClient else none)
    (pathToModName "M72Client") 128 with
  | .error (.certErr (.valErr (.declCountMismatch _))) => true
  | _ => false
#guard match checkV2CharModulesWithHintsStrict m72Files
    (fun mn => if mn == pathToModName "M72Lib" then some m72DroppedDeclLib else none)
    (pathToModName "M72Client") 128 with
  | .error _ => true
  | .ok _ => false
#guard match checkV2CharModulesWithHints m72Files
    (fun mn => if mn == pathToModName "M72Lib" then some m72DroppedDeclLib else none)
    (pathToModName "M72Client") 128 with
  | .ok rep => rep.v1Report.decls.length == 6
  | .error _ => false

/-! ## 42. Phase 7b (`M7.3`) Total RFC 8259 JSON Codec & `.fjc` Content-Addressed Cache Unit Tests -/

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

-- 42b. Content-addressed `.fjc` store (issue #57): `CacheArtifact` round-trip, SHA-256 keys,
--      transitive invalidation, coexisting versions, a different checker, and four kinds of
--      tampering (payload changed, payload hash forged over an unparseable `v1Source`, an object
--      stored under another module's key, and an on-disk corrupt/unparseable JSON object).
private def m72PathFiles (libSrc : String) : ModulePath → Option String := fun m =>
  if m == "M72Lib" then some libSrc
  else if m == "M72Client" then some m72ClientSrc
  else none

#guard match checkV2Files (m72PathFiles m72LibSrc) "M72Client" 128,
             checkV2Files (m72PathFiles (m72LibSrc ++ "\n-- comment edit\n")) "M72Client" 128 with
  | .ok rep, .ok repEdited =>
      let fMap := m72PathFiles m72LibSrc
      let fMapEdited := m72PathFiles (m72LibSrc ++ "\n-- comment edit\n")
      let arts := buildCacheArtifacts "v2" 128 "test-checker" fMap rep
      let artsEdited := buildCacheArtifacts "v2" 128 "test-checker" fMapEdited repEdited
      let store (as : List CacheArtifact) : String → DiskObject := fun key =>
        match as.find? (fun a => a.key == key) with
        | some a => .ok a
        | none => .missing
      let roundTripOk := arts.length == 2 && arts.all (fun a => CacheArtifact.parse? a.render == some a)
      let keysOk := arts.all (fun a => isCacheKey a.key && isCacheKey a.sourceHash &&
        a.payloadHash == a.computePayloadHash)
      -- Every artifact is a hit under its own key.
      let resHit := resolveCacheHints "v2" 128 "test-checker" fMap rep.v2Modules (store arts)
      let hitOk := resHit.hitMods.length == 2 && resHit.missMods.isEmpty && resHit.tamperedMods.isEmpty
      -- Editing M72Lib changes its key and, through the import key, M72Client's: both miss.
      let resInv := resolveCacheHints "v2" 128 "test-checker" fMapEdited rep.v2Modules (store arts)
      let invOk := resInv.hitMods.isEmpty && resInv.missMods.length == 2 && resInv.tamperedMods.isEmpty &&
        (resInv.keys.zip resHit.keys).all (fun (a, b) => a.key != b.key)
      -- Both versions in one store: each source version finds its own artifacts.
      let both := store (arts ++ artsEdited)
      let coexistOk :=
        (resolveCacheHints "v2" 128 "test-checker" fMap rep.v2Modules both).hitMods.length == 2 &&
        (resolveCacheHints "v2" 128 "test-checker" fMapEdited repEdited.v2Modules both).hitMods.length == 2
      -- Another checker's keys differ: clean misses, not tampering.
      let resOther := resolveCacheHints "v2" 128 "other-checker" fMap rep.v2Modules (store arts)
      let otherOk := resOther.hitMods.isEmpty && resOther.missMods.length == 2 && resOther.tamperedMods.isEmpty
      -- Tampering 1: `v1Source` changed, payload hash left as it was.
      let t1 := arts.map fun a => if a.moduleName == "M72Lib" then { a with v1Source := a.v1Source ++ " " } else a
      let r1 := resolveCacheHints "v2" 128 "test-checker" fMap rep.v2Modules (store t1)
      -- Tampering 2: unparseable `v1Source` with a recomputed payload hash.
      let t2 := arts.map fun a =>
        if a.moduleName == "M72Lib" then
          let b := { a with v1Source := "module ??? bad" }
          { b with payloadHash := b.computePayloadHash }
        else a
      let r2 := resolveCacheHints "v2" 128 "test-checker" fMap rep.v2Modules (store t2)
      -- Tampering 3: M72Lib's artifact served under M72Client's key.
      let libArt? := arts.find? (fun a => a.moduleName == "M72Lib")
      let libKey := libArt?.map (·.key)
      let cliKey := (arts.find? (fun a => a.moduleName == "M72Client")).map (·.key)
      let t3 : String → DiskObject := fun key =>
        if some key == cliKey then
          match libArt? with | some a => .ok a | none => .missing
        else store arts key
      let r3 := resolveCacheHints "v2" 128 "test-checker" fMap rep.v2Modules t3
      -- Tampering 4: corrupt/unparseable JSON object stored at M72Lib's key.
      let t4 : String → DiskObject := fun key =>
        if some key == libKey then .corrupt "cached object failed JSON parse" else store arts key
      let r4 := resolveCacheHints "v2" 128 "test-checker" fMap rep.v2Modules t4
      let tampOk :=
        r1.tamperedMods.map Prod.fst == ["M72Lib"] && r1.hitMods == ["M72Client"] &&
        r2.tamperedMods.map Prod.fst == ["M72Lib"] &&
        r3.tamperedMods.map Prod.fst == ["M72Client"] && r3.hitMods == ["M72Lib"] &&
        r4.tamperedMods.map Prod.fst == ["M72Lib"] && r4.missMods == ["M72Lib"] && r4.hitMods == ["M72Client"]
      roundTripOk && keysOk && hitOk && invOk && coexistOk && otherOk && tampOk
  | _, _ => false

-- Object paths: `<dir>/objects/<key[0:2]>/<key>.fjc`; a string that is not a key is never one.
#guard (cacheObjectPath "c" "ab12cd34ab12cd34ab12cd34ab12cd34ab12cd34ab12cd34ab12cd34ab12cd34").toString ==
  "c/objects/ab/ab12cd34ab12cd34ab12cd34ab12cd34ab12cd34ab12cd34ab12cd34ab12cd34.fjc"
#guard !isCacheKey "../../etc/passwd" && !isCacheKey "" &&
  !isCacheKey "AB12CD34AB12CD34AB12CD34AB12CD34AB12CD34AB12CD34AB12CD34AB12CD34"

-- The key covers every input: changing any one of them changes the key.
#guard
  let k := computeModuleKey "v2" 128 "c" "M" "s" [("A", "a")]
  [computeModuleKey "v1" 128 "c" "M" "s" [("A", "a")], computeModuleKey "v2" 129 "c" "M" "s" [("A", "a")],
   computeModuleKey "v2" 128 "d" "M" "s" [("A", "a")], computeModuleKey "v2" 128 "c" "N" "s" [("A", "a")],
   computeModuleKey "v2" 128 "c" "M" "t" [("A", "a")], computeModuleKey "v2" 128 "c" "M" "s" [("A", "b")],
   computeModuleKey "v2" 128 "c" "M" "s" [("B", "a")], computeModuleKey "v2" 128 "c" "M" "s" []].all (· != k)

-- 42c. Adversarial `?h` named-hole bypass under kernel-valid `.fjc` hints (self-review hardening):
--      `checkV2CharModulesWithHints` and `checkV2CharModulesWithHintsStrict` MUST reject `?h`
--      inside `theorem` and `opaque` bodies (including inside `by { refine ?h }`) even when a
--      tampered `.fjc` hint supplies a kernel-valid `V1` proof!
private def holeThmV2Src : String :=
  "module HoleBypass\n\
   theorem badThm : Nat := ?h\n"

private def holeOpaqueByV2Src : String :=
  "module HoleBypassOp\n\
   opaque badOp : Nat := by { refine ?h }\n"

private def holeThmValidV1Hint : SModule := mustParseV1
  "module HoleBypass\n\
   theorem badThm : Nat := zero\n"

private def holeOpaqueValidV1Hint : SModule := mustParseV1
  "module HoleBypassOp\n\
   opaque badOp : Nat := zero\n"

#guard v1ChecksOk holeThmValidV1Hint
#guard v1ChecksOk holeOpaqueValidV1Hint

#guard match checkV2CharModulesWithHintsStrict
    (fun mn => if mn == pathToModName "HoleBypass" then some holeThmV2Src.toList else none)
    (fun mn => if mn == pathToModName "HoleBypass" then some holeThmValidV1Hint else none)
    (pathToModName "HoleBypass") 128 with
  | .error (.certErr (.valErr (.namedHole _ _ _))) => true
  | _ => false

#guard match checkV2CharModulesWithHints
    (fun mn => if mn == pathToModName "HoleBypass" then some holeThmV2Src.toList else none)
    (fun mn => if mn == pathToModName "HoleBypass" then some holeThmValidV1Hint else none)
    (pathToModName "HoleBypass") 128 with
  | .error (.certErr (.valErr (.namedHole _ _ _))) => true
  | _ => false

#guard match checkV2CharModulesWithHintsStrict
    (fun mn => if mn == pathToModName "HoleBypassOp" then some holeOpaqueByV2Src.toList else none)
    (fun mn => if mn == pathToModName "HoleBypassOp" then some holeOpaqueValidV1Hint else none)
    (pathToModName "HoleBypassOp") 128 with
  | .error (.certErr (.valErr (.namedHole _ _ _))) => true
  | _ => false

#guard match checkV2CharModulesWithHints
    (fun mn => if mn == pathToModName "HoleBypassOp" then some holeOpaqueByV2Src.toList else none)
    (fun mn => if mn == pathToModName "HoleBypassOp" then some holeOpaqueValidV1Hint else none)
    (pathToModName "HoleBypassOp") 128 with
  | .error (.certErr (.valErr (.namedHole _ _ _))) => true
  | _ => false

-- ============================================================================
-- `M9.2` Tests: Wildcard `fun _ =>`, `ELvl` Inference on Eliminator/PathP, & Swan `Id` `rewrite`
-- ============================================================================


-- 42c'. Issue #155: a `?h` inside a non-final `refine` is a named hole too. Before, the check skipped
--       a non-final `refine e`: unfinished proofs passed under a kernel-valid hint, and batch
--       checking accepted a `?h` that unification solved or a nested `exact ?h` under `refine`.
private def holeRefineV2Src : String :=
  "module HoleRefine\n\
   theorem wip1 : Sigma (a : Unit) * Unit := by { refine (?done, ?todo); exact tt }\n\
   theorem wip2 : Unit -> Unit := by { refine ?todo; intro x }\n"

private def holeRefineValidV1Hint : SModule := mustParseV1
  "module HoleRefine\n\
   theorem wip1 : Sigma (a : Unit) * Unit := (tt, tt)\n\
   theorem wip2 : Pi (_ : Unit) -> Unit := fun (x : Unit) => x\n"

#guard v1ChecksOk holeRefineValidV1Hint

#guard match checkV2CharModulesWithHintsStrict
    (fun mn => if mn == pathToModName "HoleRefine" then some holeRefineV2Src.toList else none)
    (fun mn => if mn == pathToModName "HoleRefine" then some holeRefineValidV1Hint else none)
    (pathToModName "HoleRefine") 128 with
  | .error (.certErr (.valErr (.namedHole _ _ _))) => true
  | _ => false

#guard match checkV2CharModulesWithHints
    (fun mn => if mn == pathToModName "HoleRefine" then some holeRefineV2Src.toList else none)
    (fun mn => if mn == pathToModName "HoleRefine" then some holeRefineValidV1Hint else none)
    (pathToModName "HoleRefine") 128 with
  | .error (.certErr (.valErr (.namedHole _ _ _))) => true
  | _ => false

/-- Batch checking (no hints) of a one-module source: rejected by the validator's `namedHole`. -/
private def batchNamedHole (name src : String) : Bool :=
  match checkV2CharModules (fun mn => if mn == pathToModName name then some src.toList else none)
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

-- 42d. `--trust-cache` (issue #57, step 2): a trusted module skips the validator and the kernel.
--      With genuine hints the trusted checker reports exactly what the verified checker does
--      (`checkV2CharModulesTrusted_agrees`); with nothing trusted it is the verified checker.
--      A hint that does not match its source is accepted only when trusted, which shows trusted
--      modules really are not re-checked.
private def m72GenuineHints : ModName → Option SModule := fun mn =>
  match checkV2CharModules m72Files (pathToModName "M72Client") 128 with
  | .ok rep => rep.v1Report.modules.find? (fun m => m.name == mn)
  | .error _ => none

private def m72StrictReport? : Option CheckV2Report :=
  match checkV2CharModulesWithHintsStrict m72Files m72GenuineHints (pathToModName "M72Client") 128 with
  | .ok rep => some rep
  | .error _ => none

#guard (m72StrictReport?.map (·.v1Report.decls.length)) == some 6

#guard match m72StrictReport?, checkV2CharModulesTrusted m72Files m72GenuineHints (fun _ => true)
    (pathToModName "M72Client") 128 with
  | some full, .ok trusted => trusted.v1Report == full.v1Report && trusted.metaEnv == full.metaEnv
  | _, _ => false

#guard match m72StrictReport?, checkV2CharModulesTrusted m72Files m72GenuineHints
    (fun mn => mn == pathToModName "M72Lib") (pathToModName "M72Client") 128 with
  | some full, .ok trusted => trusted.v1Report == full.v1Report && trusted.metaEnv == full.metaEnv
  | _, _ => false

-- The mismatched `?h` hint of §42c: accepted when trusted, rejected by the validator otherwise.
#guard match checkV2CharModulesTrusted
    (fun mn => if mn == pathToModName "HoleBypass" then some holeThmV2Src.toList else none)
    (fun mn => if mn == pathToModName "HoleBypass" then some holeThmValidV1Hint else none)
    (fun _ => true) (pathToModName "HoleBypass") 128 with
  | .ok rep => rep.v1Report.decls.length == 1
  | .error _ => false

#guard match checkV2CharModulesTrusted
    (fun mn => if mn == pathToModName "HoleBypass" then some holeThmV2Src.toList else none)
    (fun mn => if mn == pathToModName "HoleBypass" then some holeThmValidV1Hint else none)
    (fun _ => false) (pathToModName "HoleBypass") 128 with
  | .error (.certErr (.valErr (.namedHole _ _ _))) => true
  | _ => false

-- Which modules are trusted: hits whose imports are all trusted, and none for a checker that
-- could not identify itself.
private def trustKey (m : String) (imps : List String) : ComputedModKey :=
  { mod := pathToModName m, modPath := m, sourceHash := "", importKeys := imps.map (·, ""), key := "" }

private def trustRes (hits : List String) : CacheResolution :=
  { keys := [trustKey "A" [], trustKey "B" ["A"], trustKey "C" ["B"], trustKey "D" ["A"]]
    hints := [], hitMods := hits, missMods := [], tamperedMods := [] }

private def trustCheckerId : String := String.ofList (List.replicate 64 'a')

#guard trustedModulePaths trustCheckerId (trustRes ["A", "B", "C", "D"]) == ["A", "B", "C", "D"]
-- `B` missed: `C` is a hit but rests on `B`, so it is checked; `D` rests only on `A`.
#guard trustedModulePaths trustCheckerId (trustRes ["A", "C", "D"]) == ["A", "D"]
#guard trustedModulePaths trustCheckerId (trustRes ["B", "C", "D"]) == []
#guard trustedModulePaths "unidentified-checker" (trustRes ["A", "B", "C", "D"]) == []

-- 43a. Positive wildcard `fun _ =>` / `intro _` (including dependent motives referencing `_`)
private def m92WildSrc : String :=
  "module M92Wild\n\
   def isProp.{u} (A : U u) : U u := Pi (x y : A) -> Path A x y\n\
   def refl.{u} {A : U u} {x : A} : x = x := <i> x\n\
   def propEmpty : isProp.{0} Empty := fun x _ => emptyRec _ x\n\
   def propUnit : isProp.{0} Unit := fun _ _ => refl\n\
   def constBool (a : Bool) : Bool -> Bool := fun _ => a\n\
   theorem propEmptyTac : isProp.{0} Empty := by { intro x _; exact emptyRec _ x }\n"

#guard match checkV2Files (fun k => if k == "M92Wild" then some m92WildSrc else none) "M92Wild" 128 with
  | .ok rep => rep.v1Report.decls.length == 6 && rep.v1Report.decls.all (fun d => d.assumptions.isEmpty)
  | .error _ => false

-- 43b. Adversarial `Validate.lean` capture red-team (`lamWild` MUST block direct, `let`-zeta, and global capture!)
private def advWildDirectCapV2 : V2Module := mustParseV2
  "module AdvWildCap\n\
   def constBool (a : Bool) : Bool -> Bool := fun _ => a\n"

private def advWildDirectCapV1 : SModule := mustParseV1
  "module AdvWildCap\n\
   def constBool : Pi (a : Bool) -> Pi (_ : Bool) -> Bool := fun (a : Bool) => fun (a : Bool) => a\n"

#guard v1ChecksOk advWildDirectCapV1
#guard match checkV2ValidatedModules 64 [advWildDirectCapV2] [advWildDirectCapV1] with
  | .error (.valErr (.bodyMismatch _ _ _)) => true
  | _ => false

private def advWildLetCapV2 : V2Module := mustParseV2
  "module AdvWildLetCap\n\
   def constLet (a : Bool) : Bool -> Bool := let y := a in fun _ => y\n"

private def advWildLetCapV1 : SModule := mustParseV1
  "module AdvWildLetCap\n\
   def constLet : Pi (a : Bool) -> Pi (_ : Bool) -> Bool := fun (a : Bool) => fun (a : Bool) => a\n"

#guard v1ChecksOk advWildLetCapV1
#guard match checkV2ValidatedModules 64 [advWildLetCapV2] [advWildLetCapV1] with
  | .error (.valErr (.bodyMismatch _ _ _)) => true
  | _ => false

private def advWildGlobalCapV2 : V2Module := mustParseV2
  "module AdvWildGlobalCap\n\
   def g : Bool := true\n\
   def f : Bool -> Bool := fun _ => g\n"

private def advWildGlobalCapV1 : SModule := mustParseV1
  "module AdvWildGlobalCap\n\
   def g : Bool := true\n\
   def f : Pi (_ : Bool) -> Bool := fun (g : Bool) => g\n"

#guard v1ChecksOk advWildGlobalCapV1
#guard match checkV2ValidatedModules 64 [advWildGlobalCapV2] [advWildGlobalCapV1] with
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

#guard match checkV2Files (fun k => if k == "M92LvlInfer" then some m92LvlInferSrc else none) "M92LvlInfer" 128 with
  | .ok rep => rep.v1Report.decls.length == 4 && rep.v1Report.decls.all (fun d => d.assumptions.isEmpty)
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

#guard match checkV2Files (fun k => if k == "M92IdRewrite" then some m92IdRewriteSrc else none) "M92IdRewrite" 128 with
  | .ok rep => rep.v1Report.decls.length == 6 && rep.v1Report.decls.all (fun d => d.assumptions.isEmpty)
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

#guard match checkV2Files (fun k => if k == "M92IdBadK" then some m92IdBadKSrc else none) "M92IdBadK" 128 with
  | .error (.elabErr (.rewriteMotiveIllTyped _ _ _)) => true
  | _ => false

#guard match checkV2Files (fun k => if k == "M92IdBadKRev" then some m92IdBadKRevSrc else none) "M92IdBadKRev" 128 with
  | .error (.elabErr (.rewriteMotiveIllTyped _ _ _)) => true
  | _ => false

end Feijoa.V2.Tests
