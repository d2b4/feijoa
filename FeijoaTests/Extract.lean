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
open Feijoa.Frontend.Surface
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

/-! ## 4. Compact End-to-End `checkCoreModules` → `extractToIR` Smoke Test -/

private def smokeModule : CoreModule :=
  { name := modN ["Smoke"], imports := []
    decls := [{ span := ⟨2, 1⟩, kind := .defDecl, name := "inc".toList
                ty := .pi .explicit "n".toList (.leaf .nat) (.leaf .nat)
                body := some (.lam "n".toList (.leaf .nat) (.unOp .succ (.lvar 0))) }] }

set_option maxRecDepth 8192 in
example :
    (match checkCoreModules [smokeModule] 32 with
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

private def bridgeSurfaceSrc : String :=
  "module BridgeSurface\ndef inc (n : Nat) : Nat := succ n\n"

private def bridgeSurfaceCharFiles : ModName → Option (List Char) := fun m =>
  if m = modN ["BridgeSurface"] then some bridgeSurfaceSrc.toList else none

private def bridgeSurfaceStrFiles : ModulePath → Option String := fun m =>
  if m = "BridgeSurface" then some bridgeSurfaceSrc else none

#guard
  match checkSurfaceCharModules bridgeSurfaceCharFiles (modN ["BridgeSurface"]) 32 with
  | .error _ => false
  | .ok rep =>
      match extractToIRWith 32 rep.coreReport.sig 0 false with
      | .error _ => false
      | .ok prog =>
          if h : prog.sig = { inputs := [.nat], output := .nat } then
            ((h ▸ prog.ir).eval ()) 41 == 42
          else false

#guard
  match extractSurfaceFromFiles bridgeSurfaceStrFiles "BridgeSurface" "BridgeSurface.inc" 32 false false false with
  | .error _ => false
  | .ok out =>
      out.assumptions.isEmpty &&
      !out.hasErasedInputPreconds &&
      (if h : out.prog.sig = { inputs := [.nat], output := .nat } then
         ((h ▸ out.prog.ir).eval ()) 41 == 42
       else false)

/-- End-to-end instantiation of `Feijoa.Bridge.extractSurfaceCharModules_semantic_adequacy`
    and `Feijoa.Bridge.extractSurfaceFromFiles_semantic_adequacy` on a `Nat → Nat` surface export. -/
example {rep : CheckSurfaceReport} {body : Tm 0 0} {prog : ExtractedProg}
    (hChk : checkSurfaceCharModules bridgeSurfaceCharFiles (modN ["BridgeSurface"]) 32 = .ok rep)
    (hAF : AssumptionFree rep.coreReport.sig)
    (hEntry : rep.coreReport.sig.lookup 0 =
      some ⟨ExportSig.toCoreTy { inputs := [.nat], output := .nat }, .defDecl body, 0⟩)
    (hExt : extractToIRWith 32 rep.coreReport.sig 0 false = .ok prog) :
    SurfaceModuleGraphValid bridgeSurfaceCharFiles (modN ["BridgeSurface"]) rep.surfaceModules ∧
    SurfaceModsMatch [] rep.surfaceModules rep.coreReport.modules rep.metaEnv ∧
    SigWf rep.coreReport.sig ∧
    ∃ (hSigEq : prog.sig = { inputs := [.nat], output := .nat }),
      ∀ n : Nat,
        let outHost := evalArgs [.nat] .nat ((hSigEq ▸ prog.ir).eval ()) (n, ())
        EvalObs rep.coreReport.sig .nat (.app (.const 0 []) (reifyNat n)) outHost ∧
        ∀ w : Nat, EvalObs rep.coreReport.sig .nat (.app (.const 0 []) (reifyNat n)) w → w = outHost := by
  obtain ⟨hGraph, _, hMatch, hSigWf, hSigEq, hAll⟩ :=
    extractSurfaceCharModules_semantic_adequacy hChk hAF hEntry hExt
  exact ⟨hGraph, hMatch, hSigWf, hSigEq, fun n =>
    hAll (n, ()) (.cons (reifyNat n) .nil) ⟨Rep.reifyNat n, trivial⟩⟩

example {out : ExtractSurfaceFileOutput}
    (h : extractSurfaceFromFiles bridgeSurfaceStrFiles "BridgeSurface" "BridgeSurface.inc" 32 false false false = .ok out)
    (hAF : AssumptionFree out.surfaceReport.coreReport.sig)
    (hTy : out.entryDecl.core.ty = ExportSig.toCoreTy { inputs := [.nat], output := .nat }) :
    SigWf out.surfaceReport.coreReport.sig ∧
    ∃ (hSigEq : out.prog.sig = { inputs := [.nat], output := .nat }),
      ∀ n : Nat,
        let outHost := evalArgs [.nat] .nat ((hSigEq ▸ out.prog.ir).eval ()) (n, ())
        EvalObs out.surfaceReport.coreReport.sig .nat
          (.app (.const out.entryDecl.declId []) (reifyNat n)) outHost ∧
        ∀ w : Nat,
          EvalObs out.surfaceReport.coreReport.sig .nat
            (.app (.const out.entryDecl.declId []) (reifyNat n)) w →
          w = outHost := by
  obtain ⟨_, _, _, hSigWf, _, _, hSigEq, hAll⟩ :=
    extractSurfaceFromFiles_semantic_adequacy h hAF hTy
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
  "(fun (_v0 : (Sum Nat Nat)) => (Sum.casesOn _v0 (fun (_v1 : Nat) => _v1) (fun (_v1 : Nat) => (Nat.succ _v1)) : Nat))"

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

/-! ### Specialization of folds over `Nat` (issue #568)

`optNat` by shape, with a twin beside each shape that must stay a fold. `eval_optNat` proves that the value
never changes, so these check only which expressions it produces. -/

private abbrev NN : IRTy := .arr .nat .nat

-- `add`: the step `succ ih` becomes a sum. The step `succ k`, on the counter, does not.
#guard (IRExpr.natFold (Γ := [.nat]) (.var .here) (.succ (.var .here)) (.nLit 5)).optNat =
  .natOp .add (.nLit 5) (.var .here)
#guard (IRExpr.natFold (Γ := [.nat]) (.var .here) (.succ (.var (.there .here))) (.nLit 5)).optNat =
  .natFold (.var .here) (.succ (.var (.there .here))) (.nLit 5)

-- `mul`: a sum in the step becomes a product, through the function `add` applied to both arguments, and
-- on either side of the sum. A summand that uses the counter does not.
#guard (IRExpr.natFold (Γ := [.nat]) (.nLit 0)
    (.app (.app (.lam (.lam (.natFold (.var .here) (.succ (.var .here)) (.var (.there .here)))))
      (.var (.there (.there .here)))) (.var .here)) (.nLit 5)).optNat =
  .natOp .mul (.nLit 5) (.var .here)
#guard (IRExpr.natFold (Γ := [.nat]) (.nLit 2)
    (.natOp .add (.var .here) (.var (.there (.there .here)))) (.nLit 5)).optNat =
  .natOp .add (.natOp .mul (.nLit 5) (.var .here)) (.nLit 2)
#guard (IRExpr.natFold (Γ := [.nat]) (.nLit 0)
    (.natOp .add (.var (.there .here)) (.var .here)) (.nLit 5)).optNat =
  .natFold (.nLit 0) (.natOp .add (.var (.there .here)) (.var .here)) (.nLit 5)

-- `nat_pow`: a product in the step becomes a power, on either side of the product. A factor that uses the
-- counter, as in a factorial, does not.
#guard (IRExpr.natFold (Γ := [.nat]) (.nLit 1)
    (.natOp .mul (.var (.there (.there .here))) (.var .here)) (.nLit 5)).optNat =
  .natOp .pow (.var .here) (.nLit 5)
#guard (IRExpr.natFold (Γ := [.nat]) (.nLit 3)
    (.natOp .mul (.var .here) (.var (.there (.there .here)))) (.nLit 5)).optNat =
  .natOp .mul (.natOp .pow (.var .here) (.nLit 5)) (.nLit 3)
-- A start value of 0 gives 0 without the power, which can be too large for the memory.
#guard (IRExpr.natFold (Γ := [.nat]) (.nLit 0)
    (.natOp .mul (.var (.there (.there .here))) (.var .here)) (.nLit 5)).optNat = .nLit 0
#guard (IRExpr.natFold (Γ := [.nat]) (.var .here)
    (.natOp .mul (.nLit 2) (.var .here)) (.nLit 5)).optNat =
  .natCase (.nLit 0) (.natOp .mul (.natOp .pow (.nLit 2) (.nLit 5)) (.succ (.var .here))) (.var .here)
-- A factor that takes work is computed only if there is a step.
#guard (IRExpr.natFold (Γ := [.nat]) (.nLit 0)
    (.natOp .add (.natOp .pow (.nLit 2) (.var (.there (.there .here)))) (.var .here)) (.var .here)).optNat =
  .natCase (.nLit 0) (.natOp .mul (.succ (.var .here)) (.natOp .pow (.nLit 2) (.var (.there .here)))) (.var .here)
#guard natPowHost 7 0 = 1 && natPowHost 0 0 = 1 && natPowHost 0 5 = 0 && natPowHost 3 201 = 3 ^ 201
#guard natPowHost 1 (2 ^ 70) = 1 && natPowHost 0 (2 ^ 70) = 0
#guard (IRExpr.natFold (Γ := []) (.nLit 1)
    (.natOp .mul (.succ (.var (.there .here))) (.var .here)) (.nLit 5)).optNat =
  .natFold (.nLit 1) (.natOp .mul (.succ (.var (.there .here))) (.var .here)) (.nLit 5)

/-- `nat_div_mod` in `lib/`, with the step given. -/
private def divModIR (s : IRExpr [.nat, .arr .nat (.arr .nat (.arr .nat (.pair .nat .nat))), .nat, .nat]
    (.arr .nat (.arr .nat (.pair .nat .nat)))) :
    IRExpr [] (.arr .nat (.arr .nat (.arr .nat (.arr .nat (.pair .nat .nat))))) :=
  .lam (.natFold (.lam (.lam (.lam (.pair (.var (.there .here)) (.var .here))))) (.lam s) (.var .here))

-- `nat_div_mod`: no fold is left, and the result is that of the recursion, also from the middle of a block.
#guard !(emitIRExprAST (divModIR .divModStep).optNat).contains "Fold"
#guard (List.range 40).all fun x => (List.range 5).all fun y => (List.range 7).all fun u =>
  (divModIR .divModStep).optNat.eval () x y 2 u == (divModIR .divModStep).eval () x y 2 u

-- A step that starts the next block from `q` and not from `y` stays a recursion.
#guard (emitIRExprAST (divModIR (.lam (.lam (.natCase
    (.app (.app (.app (.var (.there (.there (.there .here)))) (.var (.there (.there .here))))
      (.succ (.var (.there .here)))) (.var (.there .here)))
    (.app (.app (.app (.var (.there (.there (.there (.there .here)))))
      (.var (.there (.there (.there .here))))) (.var (.there (.there .here)))) (.var .here))
    (.var .here))))).optNat).contains "IRExpr.natFoldFun"

/-- `fun a b => match a, b with | 0, _ => 0 | succ k, 0 => u | succ k, succ j => t`, where `u` may use the
    counter `k`, and `t` also the recursive result, which is a function of `j`. -/
private def twoNats (u : IRExpr [.nat, NN, .nat, .nat] .nat)
    (t : IRExpr [.nat, .nat, NN, .nat, .nat] .nat) : IRExpr [] (.arr .nat NN) :=
  .lam (.natFold (.lam (.nLit 0)) (.lam (.natCase u t (.var .here))) (.var .here))

-- `sub`: the numbers are counted down together, so no fold is left, and the result is right on both sides.
private def subIR := (twoNats (.succ (.var (.there (.there .here))))
  (.app (.var (.there (.there .here))) (.var .here))).optNat
#guard !(emitIRExprAST subIR).contains "Fold"
#guard [(7, 3), (3, 7), (5, 5), (0, 2), (2, 0)].map (fun (a, b) => subIR.eval () a b) = [4, 0, 0, 0, 2]

-- `nat_min`: the step also adds one each time, so the count is added at the end. The second guard has a
-- maximum, whose other branch uses the counter.
private def minIR := (twoNats (.nLit 0)
  (.succ (.app (.var (.there (.there .here))) (.var .here)))).optNat
#guard !(emitIRExprAST minIR).contains "Fold"
#guard [(7, 3), (3, 7), (5, 5), (0, 2), (2, 0)].map (fun (a, b) => minIR.eval () a b) = [3, 3, 5, 0, 0]
private def maxIR := (IRExpr.lam (Γ := []) (.natFold (.lam (.var .here)) (.lam (.natCase
  (.succ (.var (.there (.there .here))))
  (.succ (.app (.var (.there (.there .here))) (.var .here))) (.var .here))) (.var .here))).optNat
#guard !(emitIRExprAST maxIR).contains "Fold"
#guard [(7, 3), (3, 7), (5, 5), (0, 2), (2, 0)].map (fun (a, b) => maxIR.eval () a b) = [7, 7, 5, 2, 2]

-- A step that adds two each time stays a recursion, and runs from the top down.
private def minTwiceIR := (twoNats (.nLit 0)
  (.succ (.succ (.app (.var (.there (.there .here))) (.var .here))))).optNat
#guard (emitIRExprAST minTwiceIR).contains "IRExpr.natFoldFun"
#guard [(7, 3), (3, 7), (5, 5), (0, 2), (2, 0)].map (fun (a, b) => minTwiceIR.eval () a b) =
  [6, 6, 10, 0, 0]

-- A step that is not a `lam` may compute something before it returns its function, so it stays as it is.
#guard (IRExpr.natFold (Γ := []) (A := NN) (.lam (.var .here)) (.var .here) (.nLit 5)).optNat =
  .natFold (.lam (.var .here)) (.var .here) (.nLit 5)

-- The two new forms print as terms that `eval` agrees with by `rfl`, as `--verify` needs.
#guard emitIRExpr 0 .nil minTwiceIR = emitIRExprSpec 0 .nil minTwiceIR
#guard emitIRExprAST minTwiceIR = emitIRExprASTSpec minTwiceIR
example :
    (fun (a : Nat) => Feijoa.Extract.natFoldFunHost (fun (b : Nat) => b)
      (fun (_ : Nat) (ih : Nat → Nat) (b : Nat) => Nat.sub (ih b) (1 : Nat)) a) =
    IRExpr.eval (IRExpr.lam (Γ := []) (.natFoldFun (.lam (.var .here))
      (.natOp .sub (.app (.var (.there .here)) (.var .here)) (.nLit 1)) (.var .here))) () :=
  rfl

/-! ### Values only where they are used (#592, #599) -/

/-- Insert into a sorted list: `match h - x with | 0 => cons h ih | succ _ => cons x (cons h t)`, where
    `ih` is the insertion into `t`. -/
private def insertIR : IRExpr [] (.arr .nat (.arr (.list .nat) (.list .nat))) :=
  .lam (.lam (.listFold (.cons (.var (.there .here)) .nil)
    (.natCase (.cons (.var (.there (.there .here))) (.var .here))
      (.cons (.var (.there (.there (.there (.there (.there .here))))))
        (.cons (.var (.there (.there (.there .here)))) (.var (.there (.there .here)))))
      (.natOp .sub (.var (.there (.there .here))) (.var (.there (.there (.there (.there .here)))))))
    (.var .here)))

-- One branch does not use the recursive result, so the fold stops there.
#guard (emitIRExprAST insertIR.optDemand).contains "IRExpr.listFoldStop"
#guard [(0, [1, 2]), (2, [1, 3]), (9, [1, 3]), (4, [])].map (fun (x, l) => insertIR.optDemand.eval () x l) =
  [[0, 1, 2], [1, 2, 3], [1, 3, 9], [4]]
#guard emitIRExpr 0 .nil insertIR.optDemand = emitIRExprSpec 0 .nil insertIR.optDemand
#guard emitIRExprAST insertIR.optDemand = emitIRExprASTSpec insertIR.optDemand

/-- `fun n => natFold 5 (match a with | 0 => b | succ _ => c) n`, where the counter is variable 1. -/
private def natStep (a b : IRExpr [.nat, .nat, .nat] .nat) (c : IRExpr [.nat, .nat, .nat, .nat] .nat) :
    IRExpr [] (.arr .nat .nat) :=
  .lam (.natFold (.nLit 5) (.natCase b c a) (.var .here))

-- A branch without the recursive result makes the fold stop, unless only the last step takes that branch.
-- A step that always uses the result, and one that uses it to choose the branch, keep the loop.
#guard (emitIRExprAST (natStep (.natOp .sub (.var (.there .here)) (.nLit 3))
  (.var (.there .here)) (.natOp .mul (.var (.there .here)) (.var (.there .here)))).optDemand).contains
  "IRExpr.natFoldStop"
#guard (emitIRExprAST (natStep (.var (.there .here))
  (.nLit 1) (.natOp .mul (.var (.there .here)) (.var (.there .here)))).optDemand).contains "IRExpr.natFold "
#guard (emitIRExprAST (natStep (.natOp .sub (.var (.there .here)) (.nLit 3))
  (.var .here) (.natOp .mul (.var (.there .here)) (.var (.there .here)))).optDemand).contains
  "IRExpr.natFold "
#guard (emitIRExprAST (natStep (.var .here)
  (.var (.there .here)) (.var .here)).optDemand).contains "IRExpr.natFold "
#guard (List.range 12).all fun n =>
  let e := natStep (.natOp .sub (.var (.there .here)) (.nLit 3))
    (.var (.there .here)) (.natOp .mul (.var (.there .here)) (.var (.there .here)))
  e.optDemand.eval () n == e.eval () n

-- A branch that is the recursive result itself goes on without a function to keep, so a search needs no memory
-- for its steps.
#guard (natStep (.natOp .sub (.var (.there .here)) (.nLit 3))
    (.var (.there .here)) (.var (.there .here))).optDemand =
  .lam (.natFoldStop (.nLit 5) (.natCase (.inl (.var .here)) (.inr (.inl .unitLit))
    (.natOp .sub (.var .here) (.nLit 3))) (.var .here))

-- A fold over a list to functions whose step is a `lam` starts at the front.
private def zipSumIR : IRExpr [] (.arr (.list .nat) (.arr .nat .nat)) :=
  .lam (.listFold (.lam (.var .here)) (.lam (.natCase (.nLit 0)
    (.natOp .add (.var (.there (.there (.there (.there .here)))))
      (.app (.var (.there (.there .here))) (.var .here))) (.var .here))) (.var .here))
#guard (emitIRExprAST zipSumIR.optDemand).contains "IRExpr.listFoldFun"
#guard [0, 2, 9].map (zipSumIR.optDemand.eval () [10, 20, 30]) = [0, 30, 66]
#guard emitIRExpr 0 .nil zipSumIR.optDemand = emitIRExprSpec 0 .nil zipSumIR.optDemand
#guard emitIRExprAST zipSumIR.optDemand = emitIRExprASTSpec zipSumIR.optDemand

-- A value is computed in the one branch that uses it, also the argument of a function that is applied. It gets a `let`
-- where every branch uses it, and where the use is in a `lam` or a fold, which may run many times.
private abbrev G1 : List IRTy := [.nat, .bool, .arr .nat .nat]
private def slow : IRExpr G1 .nat := .app (.var (.there (.there .here))) (.var .here)
private def pick (t e : IRExpr (.nat :: G1) .nat) : IRExpr G1 .nat := .letIn slow (.ite (.var (.there (.there .here))) t e)
#guard (pick (.nLit 1) (.succ (.var .here))).optDemand =
  .ite (.var (.there .here)) (.nLit 1) (.succ slow)
#guard (IRExpr.app (.lam (.ite (.var (.there (.there .here))) (.nLit 1) (.var .here))) slow).optDemand =
  .ite (.var (.there .here)) (.nLit 1) slow
#guard (pick (.var .here) (.succ (.var .here))).optDemand = pick (.var .here) (.succ (.var .here))
#guard (IRExpr.letIn slow (.ite (.var (.there (.there .here))) (.lam (.var .here))
    (.lam (.var (.there .here))))).optDemand =
  .ite (.var (.there .here)) (.lam (.var .here)) (.letIn slow (.lam (.var (.there .here))))

-- Where two branches of three use it, a small value is copied, and a large one is computed where only the two are left.
private def pick3 (e : IRExpr G1 .nat) : IRExpr G1 .nat :=
  .letIn e (.ite (.var (.there (.there .here))) (.nLit 1)
    (.natCase (.succ (.var .here)) (.natOp .add (.var .here) (.var (.there .here))) (.var (.there .here))))
#guard (pick3 (.var .here)).optDemand = .ite (.var (.there .here)) (.nLit 1)
  (.natCase (.succ (.var .here)) (.natOp .add (.var .here) (.var (.there .here))) (.var .here))
#guard (pick3 slow).optDemand = .ite (.var (.there .here)) (.nLit 1) (.letIn slow
  (.natCase (.succ (.var .here)) (.natOp .add (.var .here) (.var (.there .here))) (.var (.there .here))))
#guard [0, 1, 5].all fun n => [true, false].all fun b =>
  (pick3 slow).optDemand.eval (n, b, (· * 7), ()) == (pick3 slow).eval (n, b, (· * 7), ())

-- Where no node has just the branches that use it, a function computes it. A value that only such a value uses goes
-- into the function.
private def apart : IRExpr G1 .nat :=
  .letIn slow (.letIn (.natOp .mul (.var .here) (.app (.var (.there (.there (.there .here)))) (.var .here)))
    (.ite (.var (.there (.there (.there .here)))) (.natCase (.nLit 1) (.var (.there .here)) (.var (.there (.there .here))))
      (.natCase (.succ (.var .here)) (.nLit 2) (.var (.there (.there .here))))))
#guard apart.optDemand = .letIn (.lam (.letIn slow.weaken1
    (.natOp .mul (.var .here) (.app (.var (.there (.there (.there (.there .here))))) (.var .here)))))
  (.ite (.var (.there (.there .here)))
    (.natCase (.nLit 1) (.app (.var (.there .here)) .unitLit) (.var (.there .here)))
    (.natCase (.succ (.app (.var .here) .unitLit)) (.nLit 2) (.var (.there .here))))
#guard [0, 1, 5].all fun n => [true, false].all fun b =>
  apart.optDemand.eval (n, b, (· * 7), ()) == apart.eval (n, b, (· * 7), ())

-- The walk ends well for each of these programs. Otherwise `optDemand` would leave a program as it was.
#guard insertIR.placeAll.isSome && zipSumIR.placeAll.isSome && (pick3 slow).placeAll.isSome && apart.placeAll.isSome

-- Two values are computed at the last node. One uses the first value, and the other uses the second value, which uses the
-- first. So the first is computed there too, once, and not in each of the two.
private def bothUse : IRExpr G1 .nat :=
  .letIn slow (.letIn (.app (.var (.there (.there (.there .here)))) (.var .here))
    (.letIn (.app (.var (.there (.there (.there (.there .here))))) (.var .here))
      (.letIn (.app (.var (.there (.there (.there (.there (.there .here)))))) (.succ (.var (.there (.there .here)))))
        (.natOp .mul (.natOp .add (.var .here) (.var (.there .here))) (.natOp .sub (.var .here) (.var (.there .here)))))))
#guard bothUse.optDemand = .letIn slow
  (.letIn (.app (.var (.there (.there (.there .here)))) (.app (.var (.there (.there (.there .here)))) (.var .here)))
    (.letIn (.app (.var (.there (.there (.there (.there .here))))) (.succ (.var (.there .here))))
      (.natOp .mul (.natOp .add (.var .here) (.var (.there .here))) (.natOp .sub (.var .here) (.var (.there .here))))))

-- A part of a pair is taken in the branches that build the pair, and a value that only the other part used goes
-- (#593). A pair that is not in sight stays whole.
private def pairUp (c : IRExpr [.nat, .bool, .arr .nat .nat] (.pair .nat .nat)) :
    IRExpr [.nat, .bool, .arr .nat .nat] (.pair .nat .nat) :=
  .letIn slow (.ite (.var (.there (.there .here))) (.pair (.var (.there .here)) (.var .here)) c.weaken1)
#guard (IRExpr.fst (pairUp (.pair (.nLit 1) (.nLit 2)))).optDemand =
  .ite (.var (.there .here)) (.var .here) (.nLit 1)
#guard (IRExpr.snd (pairUp (.pair (.nLit 1) (.nLit 2)))).optDemand =
  .ite (.var (.there .here)) slow (.nLit 2)
#guard (IRExpr.fst (IRExpr.var (Γ := [.pair .nat .nat]) .here)).optDemand = .fst (.var .here)

/-! ### Structural equality and the evaluator (issue #124, row 2)

The evaluator compares the annotations of `unglue` and `glueTm` with `{Ty,Tm}.beqFast`. Each positive guard has a negative twin that differs in one field the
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
    (.var 0) .nat (.squash (.var 0) (.var 0) (.var 0)) (.const 3 [.lvar 1, .zero]),
  .glueTm (.cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one)) (.u (.lmax (.lvar 0) (.succ .zero)))
    (.var 0) .bool (.papp (.var 0) (.var 0)) (.const 3 [.lvar 1, .zero])]

#guard Tm.beqFast eqBase eqBase
#guard eqVariants.all fun t => !Tm.beqFast eqBase t && !Tm.beqFast t eqBase && Tm.beqFast t t
#guard (eqBase :: eqVariants).all fun a => (eqBase :: eqVariants).all fun b =>
  Tm.beqFast a b == decide (a = b)

/-- `unglue` on a `glue` term whose annotations need not be written the same way (issue #544). -/
private def unglueOf {d : Nat} (φ φ' : Cof d) (e e' : Tm d 0) (B B' : Ty d 0) : Tm d 0 :=
  .unglue φ e B (.glueTm φ' .unit e' B' .tt .false)

-- It reduces when the faces are equal and the base types agree after evaluation.
#guard extWhnfTm 8 Sig.nil .nil (d := 0) (unglueOf .cbot .cbot .tt .tt .nat .nat) == some .false
#guard extWhnfTm 8 Sig.nil .nil (d := 0) (unglueOf .cbot (.cor .cbot .cbot) .tt .tt .nat .nat) ==
  some .false
#guard extWhnfTm 8 Sig.nil .nil (d := 0)
    (unglueOf .cbot .cbot .tt .tt (.list .nat) (.list (.el (.lift (.cNat 0))))) == some .false
-- On a face that cannot hold, the equivalences do not matter.
#guard extWhnfTm 8 Sig.nil .nil (d := 0) (unglueOf .cbot .cbot .tt .zero .nat .nat) == some .false
-- It stays stuck when the base types, the faces, or the equivalences on a live face differ.
#guard
  let t : Tm 0 0 := unglueOf .cbot .cbot .tt .tt .nat .bool
  extWhnfTm 8 Sig.nil .nil t == some t
#guard
  let t : Tm 1 0 := unglueOf (.ceq (.var 0) .zero) (.ceq (.var 0) .one) .tt .tt .nat .nat
  extWhnfTm 8 Sig.nil .nil t == some t
#guard
  let t : Tm 1 0 := unglueOf (.ceq (.var 0) .zero) (.ceq (.var 0) .zero) .tt .zero .nat .nat
  extWhnfTm 8 Sig.nil .nil t == some t

-- Equal endpoints reduce `coe` on a `Trunc` to its argument; distinct ones leave it stuck.
#guard extWhnfTm 8 Sig.nil .nil (Tm.coeTrunc (d := 1) (n := 0) .nat (.var 0) (.var 0) .tt) == some .tt
#guard extWhnfTm 8 Sig.nil .nil (Tm.coeTrunc (d := 1) (n := 0) .nat (.var 0) .one .tt) ==
  some (Tm.coeTrunc .nat (.var 0) .one .tt)

/-- Unfolding a constant instantiates its body's level variables from the instance list. -/
private def lvlSig : Sig :=
  Sig.nil.snoc { ty := .u (.succ (.lmax (.lvar 0) (.lvar 1))),
                 kind := .defDecl (.cU (.lvar 0) (.succ (.lvar 1))), levelParams := 2 }

#guard extWhnfTm 8 lvlSig .nil (Tm.const (d := 0) (n := 0) 0 [.zero, .lvar 5]) ==
  some (.cU .zero (.succ (.lvar 5)))
#guard extWhnfTm 8 lvlSig .nil (Tm.const (d := 0) (n := 0) 0 [.zero]) == some (.const 0 [.zero])

/-! ## The table of failed terms (#698, #690, #703) -/

/-- A term with `2 ^ k` pairs written out, and `k` in memory. -/
private def sharedTm : Nat → Tm 0 1
  | 0 => .var 0
  | k + 1 => let t := sharedTm k; .binOp .pair t t

private def oneVar : Ctx 0 1 := .snoc .nil .nat

-- A failed term is found again, also in a longer context, and another term is not.
#guard
  let failed := Failed.add {} oneVar (sharedTm 3) none .cannotInfer
  (failed.why? oneVar (sharedTm 3) none).isSome && (failed.why? oneVar (sharedTm 4) none).isNone &&
    (failed.why? (oneVar.snoc .bool) ((sharedTm 3).tshift) none).isSome && failed.saved == 1

-- A lookup stops after a fixed number of nodes. Reading all `2 ^ 200` nodes would never end. The term is not remembered.
#guard
  let failed := Failed.add {} oneVar (sharedTm 3) none .cannotInfer
  let failed := failed.add oneVar (sharedTm 200) none .cannotInfer
  (failed.why? oneVar (sharedTm 200) none).isNone && failed.saved == 1 && failed.unsaved == 1

-- After so many failures of terms that are too large to remember, the search gives up. One less, and it goes on.
private def lowerOne (unsaved : Nat) : Except ExtractErr (LowerRes 0 []) × Search :=
  lowerTm false 8 Sig.nil { chain := [7] } .nil .zero none { terms := { unsaved } }
#guard match lowerOne Search.maxMissed with
  | (.error (.gaveUp [7]), _) => true
  | _ => false
#guard match lowerOne (Search.maxMissed - 1) with
  | (.ok _, s) => s.asked == 1 && s.parts == 1 && s.largest == 1
  | _ => false

end Feijoa.Extract.Tests
