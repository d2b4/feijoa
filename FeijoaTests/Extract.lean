import Feijoa.Kernel
import Feijoa.Extract
import Feijoa.CLI
import Feijoa.Bridge

namespace Feijoa.Extract.Tests

open Feijoa.Syntax
open Feijoa.Rules
open Feijoa.Kernel
open Feijoa.Model
open Feijoa.Frontend
open Feijoa.Frontend.V2
open Feijoa.Extract
open Feijoa.CLI
open Feijoa.Bridge

private def modN (segs : List String) : ModName := segs.map String.toList

/-! ## 1. `F1` Extraction (`add`, proof-erased `certAdd`, `cleanDouble` beside `unusedAx`, `dataDemo`) -/

private def extractF1Sig : Sig :=
  -- 0: axiom unusedAx : Bool
  let s0 := Sig.nil.snoc ⟨.bool, .axiomDecl, 0⟩
  -- 1: def add : Nat -> Nat -> Nat
  let addTy : Ty 0 0 := .pi .nat (.pi .nat .nat)
  let addBody : Tm 0 0 :=
    .lam .nat (.lam .nat (.natRec .nat (.var 0) (.succ (.var 0)) (.var 1)))
  let s1 := s0.snoc ⟨addTy, .defDecl addBody, 0⟩
  -- 2: def certAdd : Pi (m n : Nat) -> Sigma (s : Nat) * PathP (_. Nat) s (add m n)
  let certAddTy : Ty 0 0 :=
    .pi .nat (.pi .nat (.sigma .nat (.pathP .nat (.var 0) (.app (.app (.const 1) (.var 2)) (.var 1)))))
  let certAddBody : Tm 0 0 :=
    .lam .nat (.lam .nat
      (.pair (.app (.app (.const 1) (.var 1)) (.var 0))
        (.plam (.app (.app (.const 1) (.var 1)) (.var 0)))))
  let s2 := s1.snoc ⟨certAddTy, .defDecl certAddBody, 0⟩
  -- 3: def cleanDouble : Nat -> Nat := fun n => add n n
  let s3 := s2.snoc ⟨.pi .nat .nat, .defDecl (.lam .nat (.app (.app (.const 1) (.var 0)) (.var 0))), 0⟩
  -- 4: def dataDemo : Sigma (Sum Nat Bool) * Unit -> Sum (Sigma Bool * Nat) Unit
  let inTy : Ty 0 0 := .sigma (.sum .nat .bool) .unit
  let outTy : Ty 0 0 := .sum (.sigma .bool .nat) .unit
  let dataBody : Tm 0 0 :=
    .lam inTy
      (.sumRec outTy.tshift.tshift
        (.inl (.pair .true (.succ (.var 0))))
        (.boolRec outTy.tshift.tshift.tshift (.var 0)
          (.inl (.pair .false .zero))
          (.inr (.snd (.var 1))))
        (.fst (.var 0)))
  s3.snoc ⟨.pi inTy outTy.tshift, .defDecl dataBody, 0⟩

example : checkSig 32 extractF1Sig = .ok () := rfl

example :
    let rAdd :=
      match extractToIR 32 extractF1Sig 1 with
      | .ok prog =>
          if h : prog.sig = { inputs := [.nat, .nat], output := .nat } then
            let f : Nat → Nat → Nat := (h ▸ prog.ir).eval ()
            some (f 17 25, f 0 7, f 5 0)
          else none
      | .error _ => none
    let rCert :=
      match extractToIR 32 extractF1Sig 2 with
      | .ok prog =>
          if h : prog.sig = { inputs := [.nat, .nat], output := .nat } then
            let f : Nat → Nat → Nat := (h ▸ prog.ir).eval ()
            some (f 17 25, prog.hasErasedInputPreconds)
          else none
      | .error _ => none
    let rDouble :=
      match extractToIR 32 extractF1Sig 3 with
      | .ok prog =>
          if h : prog.sig = { inputs := [.nat], output := .nat } then
            let f : Nat → Nat := (h ▸ prog.ir).eval ()
            some (f 21)
          else none
      | .error _ => none
    let rData :=
      match extractToIR 32 extractF1Sig 4 with
      | .ok prog =>
          if h : prog.sig =
              { inputs := [.pair (.sum .nat .bool) .unit]
                output := .sum (.pair .bool .nat) .unit } then
            let f := (h ▸ prog.ir).eval ()
            some (f (.inl 41, ()), f (.inr true, ()), f (.inr false, ()))
          else none
      | .error _ => none
    (rAdd, rCert, rDouble, rData) =
      (some (42, 7, 5), some (42, false), some 42,
       some (.inl (true, 42), .inl (false, 0), .inr ())) := rfl

/-! ## 2. Verified Strict RFC 8259 JSON Codecs -/

example :
    (decodeJsonChars .unit (encodeJsonChars .unit ()),
     decodeJsonChars .bool (encodeJsonChars .bool true),
     decodeJsonChars .nat (encodeJsonChars .nat 500001),
     decodeJsonChars (.pair .nat .bool) (encodeJsonChars (.pair .nat .bool) (42, false)),
     decodeJsonChars (.sum .nat .unit) (encodeJsonChars (.sum .nat .unit) (.inl 9)),
     decodeJsonChars (.sum .nat .unit) (encodeJsonChars (.sum .nat .unit) (.inr ()))) =
    (.ok (), .ok true, .ok 500001, .ok (42, false), .ok (.inl 9), .ok (.inr ())) := rfl

example :
    decodeArgsChars [.nat, .nat] (" [ 17 , 25 ] ".toList) = .ok (17, (25, ())) := rfl

example :
    decodeArgsChars [] (" [ ] ".toList) = .ok () := rfl

example :
    decodeJsonChars (.sum .nat .bool) (" { \"inl\" : 42 } ".toList) = .ok (.inl 42) := rfl

/-! ## 3. `F2` Static Cubical Extraction (`coe`, `com`, `fhcom`, `split`, `transportCert`) -/

private def extractF2Sig : Sig :=
  -- 0: coeNat : Nat -> Nat
  let s0 := Sig.nil.snoc ⟨.pi .nat .nat, .defDecl (.lam .nat (Tm.coe .nat .zero .one (.var 0))), 0⟩
  -- 1: coeSum : Sum Nat Bool -> Sum Nat Bool
  let sumTy : Ty 0 0 := .sum .nat .bool
  let s1 := s0.snoc ⟨.pi sumTy sumTy.tshift, .defDecl (.lam sumTy (Tm.coe sumTy.tshift.dshift .zero .one (.var 0))), 0⟩
  -- 2: coePiApp : Nat -> Nat
  let s2 := s1.snoc ⟨.pi .nat .nat,
    .defDecl (.lam .nat (.app (Tm.coe (.pi .nat .nat) .zero .one (.lam .nat (.succ (.var 0)))) (.var 0))), 0⟩
  -- 3: transportCert : Pi (x y : Nat) (p : PathP Nat x y) (s : Sigma (n : Nat) * PathP Nat x n) -> Sigma (n : Nat) * PathP Nat y n
  let sigX : Ty 0 3 := .sigma .nat (.pathP .nat (.var 3) (.var 0))
  let sigY : Ty 0 4 := .sigma .nat (.pathP .nat (.var 3) (.var 0))
  let sigLine : Ty 1 4 := .sigma .nat (.pathP .nat (.papp (.var 2) (.var 1)) (.var 0))
  let transportTy : Ty 0 0 :=
    .pi .nat (.pi .nat (.pi (.pathP .nat (.var 1) (.var 0)) (.pi sigX sigY)))
  let transportBody : Tm 0 0 :=
    .lam .nat (.lam .nat (.lam (.pathP .nat (.var 1) (.var 0))
      (.lam sigX (Tm.coe sigLine .zero .one (.var 0)))))
  let s3 := s2.snoc ⟨transportTy, .defDecl transportBody, 0⟩
  -- 4: comRefl : Nat -> Nat
  let s4 := s3.snoc ⟨.pi .nat .nat,
    .defDecl (.lam .nat (.com .nat .zero .zero (.ceq .zero .zero) (.succ (.var 0)) (.succ (.var 0)))), 0⟩
  -- 5: comFace : Nat -> Nat
  let s5 := s4.snoc ⟨.pi .nat .nat,
    .defDecl (.lam .nat (.com .nat .zero .one (.ceq .zero .zero) (.succ (.var 0)) (.succ (.var 0)))), 0⟩
  -- 6: fhcomRefut : Nat -> Nat
  let s6 := s5.snoc ⟨.pi .nat .nat,
    .defDecl (.lam .nat (.fhcom .nat .zero .one (.ceq .zero .one) .abort (.succ (.var 0)))), 0⟩
  -- 7: splitStatic : Nat -> Nat
  s6.snoc ⟨.pi .nat .nat,
    .defDecl (.lam .nat (.split (.ceq .zero .zero) (.succ (.var 0)) (.ceq .zero .one) .zero)), 0⟩

example : checkSig 32 extractF2Sig = .ok () := rfl

example :
    let evalNat1 (id : DeclId) (arg : Nat) : Option Nat :=
      match extractToIR 32 extractF2Sig id with
      | .ok prog =>
          if h : prog.sig = { inputs := [.nat], output := .nat } then
            some (((h ▸ prog.ir).eval ()) arg)
          else none
      | .error _ => none
    let rCoeSum :=
      match extractToIR 32 extractF2Sig 1 with
      | .ok prog =>
          if h : prog.sig = { inputs := [.sum .nat .bool], output := .sum .nat .bool } then
            let f := (h ▸ prog.ir).eval ()
            some (f (.inl 7), f (.inr true))
          else none
      | .error _ => none
    let rTransport :=
      match extractToIR 32 extractF2Sig 3 with
      | .ok prog =>
          if h : prog.sig = { inputs := [.nat, .nat, .nat], output := .nat } then
            let f : Nat → Nat → Nat → Nat := (h ▸ prog.ir).eval ()
            some (f 10 20 99, prog.hasErasedInputPreconds)
          else none
      | .error _ => none
    (evalNat1 0 42, rCoeSum, evalNat1 2 41, rTransport,
     evalNat1 4 41, evalNat1 5 41, evalNat1 6 41, evalNat1 7 41) =
      (some 42, some (.inl 7, .inr true), some 42, some (99, true),
       some 42, some 42, some 42, some 42) := rfl

/-! ## 4. Compact End-to-End `checkCharModules` → `extractToIR` Smoke Test -/

private def smokeSrc : List Char :=
  String.toList "module Smoke\ndef inc : Pi (n : Nat) -> Nat := fun (n : Nat) => succ n\n"

private def smokeFiles : ModName → Option (List Char) := fun m =>
  if m = modN ["Smoke"] then some smokeSrc else none

set_option maxRecDepth 8192 in
example :
    (match checkCharModules smokeFiles (modN ["Smoke"]) 32 with
     | .error _ => none
     | .ok r =>
         match extractToIR 32 r.sig 0 with
         | .ok prog =>
             if h : prog.sig = { inputs := [.nat], output := .nat } then
               let f : Nat → Nat := (h ▸ prog.ir).eval ()
               some (f 41)
             else none
         | .error _ => none) = some 42 := rfl

/-! ## 5. End-to-End Semantic Extraction Bridge (`Feijoa.Bridge`) Concrete Instantiations -/

private theorem extractF2Sig_assumptionFree : AssumptionFree extractF2Sig := by
  simp [extractF2Sig]

private theorem extractF2Sig_wf : SigWf extractF2Sig :=
  checkSig_sound 32 (S := extractF2Sig) (by rfl)

/-- Concrete instantiation of `Feijoa.Bridge.extractWith_semantic_adequacy`:
    for `coeNat` (`id = 0` in `extractF2Sig`), the extracted `CoreIR` program proves
    `EvalObs` and uniqueness for **every** natural number `n : Nat`. -/
example (n : Nat) :
    ∃ prog : ExtractedProg,
      extractToIRWith 32 extractF2Sig 0 false = .ok prog ∧
      ∃ (hSigEq : prog.sig = { inputs := [.nat], output := .nat }),
        let outHost := evalArgs [.nat] .nat ((hSigEq ▸ prog.ir).eval ()) (n, ())
        EvalObs extractF2Sig .nat (.app (.const 0 []) (reifyNat n)) outHost ∧
        ∀ w : Nat,
          EvalObs extractF2Sig .nat (.app (.const 0 []) (reifyNat n)) w →
          w = outHost := by
  cases hExt : extractToIRWith 32 extractF2Sig 0 false with
  | error e =>
      have hOk : (extractToIRWith 32 extractF2Sig 0 false).isOk = true := by rfl
      rw [hExt] at hOk; cases hOk
  | ok prog =>
      have hEntry : extractF2Sig.lookup 0 =
          some ⟨ExportSig.toCoreTy { inputs := [.nat], output := .nat },
            .defDecl (.lam .nat (Tm.coe .nat .zero .one (.var 0))), 0⟩ := rfl
      obtain ⟨hSigEq, hAll⟩ :=
        extractWith_semantic_adequacy extractF2Sig_assumptionFree extractF2Sig_wf hEntry hExt
      refine ⟨prog, rfl, hSigEq, ?_⟩
      exact hAll (n, ()) (.cons (D := .nat) (reifyNat n) .nil) ⟨Rep.reifyNat n, trivial⟩

/-- Concrete nested `Sum Nat Bool` instantiation of `Feijoa.Bridge.extractWith_semantic_adequacy`
    on `coeSum` (`id = 1` in `extractF2Sig`): for every `x : Nat ⊕ Bool`, `EvalObs` and
    uniqueness hold at `dataTyToObs (.sum .nat .bool) = .sum .nat .bool`. -/
example (x : Nat ⊕ Bool) :
    ∃ prog : ExtractedProg,
      extractToIRWith 32 extractF2Sig 1 false = .ok prog ∧
      ∃ (hSigEq : prog.sig = { inputs := [.sum .nat .bool], output := .sum .nat .bool }),
        let outHost := evalArgs [.sum .nat .bool] (.sum .nat .bool)
          ((hSigEq ▸ prog.ir).eval ()) (x, ())
        EvalObs extractF2Sig (.sum .nat .bool)
          (.app (.const 1 []) (DataTy.reify (.sum .nat .bool) x)) outHost ∧
        ∀ w : Nat ⊕ Bool,
          EvalObs extractF2Sig (.sum .nat .bool)
            (.app (.const 1 []) (DataTy.reify (.sum .nat .bool) x)) w →
          w = outHost := by
  cases hExt : extractToIRWith 32 extractF2Sig 1 false with
  | error e =>
      have hOk : (extractToIRWith 32 extractF2Sig 1 false).isOk = true := by rfl
      rw [hExt] at hOk; cases hOk
  | ok prog =>
      have hEntry : extractF2Sig.lookup 1 =
          some ⟨ExportSig.toCoreTy { inputs := [.sum .nat .bool], output := .sum .nat .bool },
            .defDecl (.lam (.sum .nat .bool)
              (Tm.coe ((.sum .nat .bool : Ty 0 0).tshift.dshift) .zero .one (.var 0))), 0⟩ := rfl
      obtain ⟨hSigEq, hAll⟩ :=
        extractWith_semantic_adequacy extractF2Sig_assumptionFree extractF2Sig_wf hEntry hExt
      have hRep : Rep (.sum .nat .bool) (DataTy.reify (.sum .nat .bool) x) x := by
        cases x with
        | inl n => exact .inl (Rep.reifyNat n)
        | inr b => cases b <;> exact .inr (by constructor)
      have hId : ∀ y : Nat ⊕ Bool, hostToObs (.sum .nat .bool) y = y := by
        intro y; cases y <;> rfl
      refine ⟨prog, rfl, hSigEq, ?_⟩
      simpa [applyArgs, dataTyToObs, ObsTy.Host, hId] using
        hAll (x, ()) (.cons (D := .sum .nat .bool) (DataTy.reify (.sum .nat .bool) x) .nil)
          ⟨hRep, trivial⟩

private def bridgeV2Src : String :=
  "module BridgeV2\ndef inc (n : Nat) : Nat := succ n\n"

private def bridgeV2CharFiles : ModName → Option (List Char) := fun m =>
  if m = modN ["BridgeV2"] then some bridgeV2Src.toList else none

private def bridgeV2StrFiles : ModulePath → Option String := fun m =>
  if m = "BridgeV2" then some bridgeV2Src else none

#guard
  match checkV2CharModules bridgeV2CharFiles (modN ["BridgeV2"]) 32 with
  | .error _ => false
  | .ok rep =>
      match extractToIRWith 32 rep.v1Report.sig 0 false with
      | .error _ => false
      | .ok prog =>
          if h : prog.sig = { inputs := [.nat], output := .nat } then
            ((h ▸ prog.ir).eval ()) 41 == 42
          else false

#guard
  match extractV2FromFiles bridgeV2StrFiles "BridgeV2" "BridgeV2.inc" 32 false false false with
  | .error _ => false
  | .ok out =>
      out.assumptions.isEmpty &&
      !out.hasErasedInputPreconds &&
      (if h : out.prog.sig = { inputs := [.nat], output := .nat } then
         ((h ▸ out.prog.ir).eval ()) 41 == 42
       else false)

/-- End-to-end instantiation of `Feijoa.Bridge.extractV2CharModules_semantic_adequacy`
    and `Feijoa.Bridge.extractV2FromFiles_semantic_adequacy` on a `Nat → Nat` `V2` export. -/
example {rep : CheckV2Report} {body : Tm 0 0} {prog : ExtractedProg}
    (hChk : checkV2CharModules bridgeV2CharFiles (modN ["BridgeV2"]) 32 = .ok rep)
    (hAF : AssumptionFree rep.v1Report.sig)
    (hEntry : rep.v1Report.sig.lookup 0 =
      some ⟨ExportSig.toCoreTy { inputs := [.nat], output := .nat }, .defDecl body, 0⟩)
    (hExt : extractToIRWith 32 rep.v1Report.sig 0 false = .ok prog) :
    V2ModuleGraphValid bridgeV2CharFiles (modN ["BridgeV2"]) rep.v2Modules ∧
    V2ModsMatch [] rep.v2Modules rep.v1Report.modules rep.metaEnv ∧
    SigWf rep.v1Report.sig ∧
    ∃ (hSigEq : prog.sig = { inputs := [.nat], output := .nat }),
      ∀ n : Nat,
        let outHost := evalArgs [.nat] .nat ((hSigEq ▸ prog.ir).eval ()) (n, ())
        EvalObs rep.v1Report.sig .nat (.app (.const 0 []) (reifyNat n)) outHost ∧
        ∀ w : Nat, EvalObs rep.v1Report.sig .nat (.app (.const 0 []) (reifyNat n)) w → w = outHost := by
  obtain ⟨hGraph, _, hMatch, hSigWf, hSigEq, hAll⟩ :=
    extractV2CharModules_semantic_adequacy hChk hAF hEntry hExt
  exact ⟨hGraph, hMatch, hSigWf, hSigEq, fun n =>
    hAll (n, ()) (.cons (reifyNat n) .nil) ⟨Rep.reifyNat n, trivial⟩⟩

example {out : ExtractV2FileOutput}
    (h : extractV2FromFiles bridgeV2StrFiles "BridgeV2" "BridgeV2.inc" 32 false false false = .ok out)
    (hAF : AssumptionFree out.v2Report.v1Report.sig)
    (hTy : out.entryDecl.core.ty = ExportSig.toCoreTy { inputs := [.nat], output := .nat }) :
    SigWf out.v2Report.v1Report.sig ∧
    ∃ (hSigEq : out.prog.sig = { inputs := [.nat], output := .nat }),
      ∀ n : Nat,
        let outHost := evalArgs [.nat] .nat ((hSigEq ▸ out.prog.ir).eval ()) (n, ())
        EvalObs out.v2Report.v1Report.sig .nat
          (.app (.const out.entryDecl.declId []) (reifyNat n)) outHost ∧
        ∀ w : Nat,
          EvalObs out.v2Report.v1Report.sig .nat
            (.app (.const out.entryDecl.declId []) (reifyNat n)) w →
          w = outHost := by
  obtain ⟨_, _, _, hSigWf, _, _, hSigEq, hAll⟩ :=
    extractV2FromFiles_semantic_adequacy h hAF hTy
  exact ⟨hSigWf, hSigEq, fun n =>
    hAll (n, ()) (.cons (reifyNat n) .nil) ⟨Rep.reifyNat n, trivial⟩⟩

/-- Regression: `IRExpr.sumCase` uses `Sum.casesOn` in both `IRExpr.eval` and `emitIRExpr`
    so `--verify` files with `sumCase` under binders check `exported = IRExpr.eval exportedIR ()`
    by `rfl` without auxiliary-matcher mismatch. -/
example :
    (fun (s : Sum Nat Nat) => Sum.casesOn s (fun (x : Nat) => x) (fun (x : Nat) => Nat.succ x)) =
    IRExpr.eval
      (IRExpr.lam (Γ := []) (.sumCase (.var .here) (.succ (.var .here)) (.var .here))) () :=
  rfl

#guard emitIRExpr 0 .nil (IRExpr.lam (Γ := []) (A := .sum .nat .nat)
    (.sumCase (.var .here) (.succ (.var .here)) (.var .here))) ==
  "(fun (_v0 : (Sum Nat Nat)) => (Sum.casesOn _v0 (fun (_v1 : Nat) => _v1) (fun (_v1 : Nat) => (Nat.succ _v1))))"

-- Issue #151: `EnvNames` enforces exact multi-binder ordering (`listFold` pushes `vih : B`,
-- `vt : List A`, `vh : A` onto `Γ`, and nested `letIn` advances `depth` strictly so `_v<k>`
-- never shadows outer binders), while `emitIRExpr` matches `IRExpr.eval` by `rfl`.
private def listFoldOrderIR : IRExpr [] (.arr (.list .bool) (.pair .nat (.list .bool))) :=
  .lam (
    .letIn (.nLit 7) (
      .listFold
        (.pair (.var .here) .nil)
        -- Γ inside step: (.pair .nat (.list .bool)) :: (.list .bool) :: .bool :: .nat :: (.list .bool) :: []
        -- `.here` = vih (`Nat × List Bool`), `.there .here` = vt (`List Bool`),
        -- `.there (.there .here)` = vh (`Bool`), `.there^3 .here` = let-bound `7` (`Nat`).
        (.ite (.var (.there (.there .here)))
          (.pair (.succ (.fst (.var .here))) (.cons (.var (.there (.there .here))) (.var (.there .here))))
          (.pair (.var (.there (.there (.there .here)))) (.snd (.var .here))))
        (.var (.there .here))))

#guard emitIRExpr 0 .nil listFoldOrderIR ==
  emitIRExprSpec 0 .nil listFoldOrderIR

#guard emitIRExprAST listFoldOrderIR ==
  emitIRExprASTSpec listFoldOrderIR

example :
    (fun (_v0 : List Bool) =>
      let _v1 : Nat := (7 : Nat);
      Feijoa.Extract.listFoldHost (_v1, ([] : List Bool))
        (fun (_v2 : Bool) (_v3 : List Bool) (_v4 : (Nat × (List Bool))) =>
          if _v2 then ((Nat.succ (_v4.1)), ((_v2 :: _v3))) else (_v1, (_v4.2)))
        _v0) =
    IRExpr.eval listFoldOrderIR () :=
  rfl

/-! ### Counted level instantiation and structural equality (issue #124, row 2)

`extWhnfTm` instantiates a `defDecl` body's levels with `Tm.lsubstFast`, compares the `coe*`/`com`/
`fhcom` endpoints with `Dim.beq`, and compares a `glue` term's fields in its `unglue` check with
`{Cof,Ty,Tm}.beqFast`. Each positive guard has a negative twin that differs in one field the
comparison must look at. -/

private def eqBase : Tm 1 1 :=
  .glueTm (.cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one)) (.u (.lmax (.lvar 0) (.succ .zero)))
    (.var 0) .nat (.papp (.var 0) (.var 0)) (.const 3 [.lvar 1, .zero])

/-- `eqBase` changed in one place each: a level deep in a `U`, a level in a constant's list, the
    list's length, a cofibration, a dimension, a variable index, a `natLit`, an operator. -/
private def eqVariants : List (Tm 1 1) := [
  .glueTm (.cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one)) (.u (.lmax (.lvar 0) (.succ (.lvar 0))))
    (.var 0) .nat (.papp (.var 0) (.var 0)) (.const 3 [.lvar 1, .zero]),
  .glueTm (.cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one)) (.u (.lmax (.lvar 0) (.succ .zero)))
    (.var 0) .nat (.papp (.var 0) (.var 0)) (.const 3 [.lvar 2, .zero]),
  .glueTm (.cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one)) (.u (.lmax (.lvar 0) (.succ .zero)))
    (.var 0) .nat (.papp (.var 0) (.var 0)) (.const 3 [.lvar 1]),
  .glueTm (.cor (.ceq (.var 0) .zero) (.ceq (.var 0) .zero)) (.u (.lmax (.lvar 0) (.succ .zero)))
    (.var 0) .nat (.papp (.var 0) (.var 0)) (.const 3 [.lvar 1, .zero]),
  .glueTm (.cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one)) (.u (.lmax (.lvar 0) (.succ .zero)))
    (.var 0) .nat (.papp (.var 0) .one) (.const 3 [.lvar 1, .zero]),
  .glueTm (.cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one)) (.u (.lmax (.lvar 0) (.succ .zero)))
    (.natLit 0) .nat (.papp (.var 0) (.var 0)) (.const 3 [.lvar 1, .zero]),
  .glueTm (.cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one)) (.u (.lmax (.lvar 0) (.succ .zero)))
    (.var 0) .nat (.merid (.var 0) (.var 0)) (.const 3 [.lvar 1, .zero]),
  .glueTm (.cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one)) (.u (.lmax (.lvar 0) (.succ .zero)))
    (.var 0) .bool (.papp (.var 0) (.var 0)) (.const 3 [.lvar 1, .zero])]

#guard Tm.beqFast eqBase eqBase
#guard eqVariants.all fun t => !Tm.beqFast eqBase t && !Tm.beqFast t eqBase && Tm.beqFast t t
#guard (eqBase :: eqVariants).all fun a => (eqBase :: eqVariants).all fun b =>
  Tm.beqFast a b == decide (a = b)

/-- `unglue` reduces on a `glue` term with the same cofibration, equivalence and base type, and
    stays stuck when one of the three differs. `φ = (0 = 1)` is false, so no face fires. -/
private def unglueOf (φ φ' : Cof 0) (e e' : Tm 0 0) (B B' : Ty 0 0) : Tm 0 0 :=
  .unglue φ e B (.glueTm φ' .unit e' B' .tt .false)

#guard extWhnfTm 8 Sig.nil (unglueOf .cbot .cbot .tt .tt .nat .nat) == some .false
#guard extWhnfTm 8 Sig.nil (unglueOf .cbot (.cor .cbot .cbot) .tt .tt .nat .nat) ==
  some (unglueOf .cbot (.cor .cbot .cbot) .tt .tt .nat .nat)
#guard extWhnfTm 8 Sig.nil (unglueOf .cbot .cbot .tt .zero .nat .nat) ==
  some (unglueOf .cbot .cbot .tt .zero .nat .nat)
#guard extWhnfTm 8 Sig.nil (unglueOf .cbot .cbot .tt .tt .nat .bool) ==
  some (unglueOf .cbot .cbot .tt .tt .nat .bool)

-- Equal endpoints reduce `coe` on a `Susp` to its argument; distinct ones leave it stuck.
#guard extWhnfTm 8 Sig.nil (Tm.coeSusp (d := 1) (n := 0) .nat (.var 0) (.var 0) .tt) == some .tt
#guard extWhnfTm 8 Sig.nil (Tm.coeSusp (d := 1) (n := 0) .nat (.var 0) .one .tt) ==
  some (Tm.coeSusp .nat (.var 0) .one .tt)

/-- Unfolding a constant instantiates its body's level variables from the instance list. -/
private def lvlSig : Sig :=
  Sig.nil.snoc { ty := .u (.succ (.lmax (.lvar 0) (.lvar 1))),
                 kind := .defDecl (.cU (.lvar 0) (.succ (.lvar 1))), levelParams := 2 }

#guard extWhnfTm 8 lvlSig (Tm.const (d := 0) (n := 0) 0 [.zero, .lvar 5]) ==
  some (.cU .zero (.succ (.lvar 5)))
#guard extWhnfTm 8 lvlSig (Tm.const (d := 0) (n := 0) 0 [.zero]) == some (.const 0 [.zero])
#guard (eqBase :: eqVariants).all fun t =>
  [[], [.zero], [.succ .zero, .lvar 4], [.lvar 0, .lvar 1, .lvar 2]].all fun ls =>
    Tm.lsubstFast ls t == Tm.lsubst ls t

/-! ### Production runs the counted reducer (issue #124, row 2)

`extWhnfTmFast`/`extNormTyFast` are `extWhnfTmM`/`extNormTyM` run in `Id`; `extWhnfTmFast_eq` and
`extNormTyFast_eq` prove them equal to `extWhnfTm`/`extNormTy`. These guards compare the two on the
inputs above and at the boundaries of the counted `ls.length = u` check (one level short, exact,
one level long), at fuel `0`, and on an `F2` skeleton and a type that needs `El` decoding. -/

#guard (List.range 10).all fun fuel =>
  [unglueOf .cbot .cbot .tt .tt .nat .nat, unglueOf .cbot (.cor .cbot .cbot) .tt .tt .nat .nat,
   unglueOf .cbot .cbot .tt .zero .nat .nat, unglueOf .cbot .cbot .tt .tt .nat .bool].all fun t =>
    extWhnfTmFast fuel Sig.nil t == extWhnfTm fuel Sig.nil t
#guard [[], [.zero], [.zero, .lvar 5], [.zero, .lvar 5, .lvar 6]].all fun ls =>
  (List.range 4).all fun fuel =>
    extWhnfTmFast fuel lvlSig (Tm.const (d := 0) (n := 0) 0 ls) ==
      extWhnfTm fuel lvlSig (Tm.const (d := 0) (n := 0) 0 ls)
#guard extWhnfTmFast 8 lvlSig (Tm.const (d := 0) (n := 0) 0 [.zero, .lvar 5, .lvar 6]) ==
  some (.const 0 [.zero, .lvar 5, .lvar 6])
#guard extWhnfTmFast 0 Sig.nil (Tm.true : Tm 0 0) == none
#guard extWhnfTmFast 8 Sig.nil
    (Tm.app (.lam .bool (.boolRec .bool (.var 0) .false .true)) .true : Tm 0 0) == some .false
#guard (List.range 4).all fun fuel =>
  [(Ty.pi .bool .nat : Ty 0 0), .el (.cPi (.cBool .zero) (.cNat .zero)), .el (.lift (.cNat .zero)),
   .sum (.el (.cBool .zero)) .unit, .el (.const 0 [])].all fun A =>
    extNormTyFast fuel Sig.nil A == extNormTy fuel Sig.nil A

end Feijoa.Extract.Tests
