import Feijoa.Kernel
import Feijoa.Extract.Residualize.EntryDefs
import Feijoa.Model

/-!
# Fragment `F6` (`F6a` Set Quotients `Quot A R` & `F6b` Homotopy Pushouts `Pushout A B C f g`) Tests (`FeijoaTests.F6`)
-/

-- The guards below compare the annotations of `unglue` and `glueTm` after evaluation (`GlueCmp`).
attribute [local instance] Feijoa.Kernel.GlueCmp.evaluated

namespace Feijoa.F6.Tests

open Feijoa.Syntax
open Feijoa.Kernel
open Feijoa.Model

private abbrev nil0 : Ctx 0 0 := .nil

-- Polymorphic closed helpers so binders at any depth `(d, n)` stay cast-free.
private def parityRel {d n : Nat} : Ty d (n + 2) :=
  .el (.boolRec (.u .zero) (isEvenTm (.var 1))
    (.boolRec (.u .zero) (isEvenTm (.var 0)) (.cUnit .zero) (.cEmpty .zero))
    (.boolRec (.u .zero) (isEvenTm (.var 0)) (.cEmpty .zero) (.cUnit .zero)))

private def qBoolUnit {d n : Nat} : Ty d n := .quot .bool .unit
private def qBoolEmpty {d n : Nat} : Ty d n := .quot .bool .empty
private def qNatParity {d n : Nat} : Ty d n := .quot .nat parityRel

private def qPathTF {d n : Nat} : Tm d n := .plam (.quotEq .true .false .tt (.var 0))

/-! ## 1. Type Formation, Tarski `cQuot` Codes, `El`/`lift` & Injectivity -/

#guard checkTyWf 32 .nil (d := 0) [] nil0 qBoolEmpty = .ok ()
#guard checkTyWf 32 .nil (d := 0) [] nil0 (.quot .nat parityRelTy) = .ok ()

-- Universe code `cQuot` with homogeneous and heterogeneous levels (`lmax l1 l2`).
#guard
    checkType 32 .nil (d := 0) [] nil0 (.cQuot (.cNat .zero) (.cUnit .zero)) (.u .zero) = .ok ()

#guard
    checkType 32 .nil (d := 0) [] nil0
      (.cQuot (.cNat .zero) (.cUnit (.succ .zero))) (.u (.succ .zero)) = .ok ()

#guard
    checkType 32 .nil (d := 0) [] nil0
      (.cQuot (.cNat (.succ .zero)) (.cUnit .zero)) (.u (.succ .zero)) = .ok ()

#guard
    convTy 32 .nil (d := 0) [] nil0
      (.el (.cQuot (.cNat .zero) (.cUnit .zero))) (.quot .nat .unit) = .ok true

#guard
    convTm 32 .nil (d := 0) [] nil0
      (.lift (.cQuot (.cNat .zero) (.cUnit .zero)))
      (.cQuot (.cNat (.succ .zero)) (.cUnit (.succ .zero)))
      (.u (.succ .zero)) = .ok true

-- Type-former injectivity / disjointness in `convTy`.
#guard
    convTy 32 .nil (d := 0) [] nil0 (.quot .bool .empty) (.quot .nat .empty) = .ok false

#guard
    convTy 32 .nil (d := 0) [] nil0 (.quot .bool .empty) (.quot .bool .unit) = .ok false

#guard
    convTy 32 .nil (d := 0) [] nil0 (.quot .bool .empty) .bool = .ok false

/-! ## 2. Constructors `quotIn`, `quotEq`, `quotTrunc` & All Boundary Equations -/

#guard
    checkType 32 .nil (d := 0) [] nil0 (.quotIn .true) qBoolEmpty = .ok ()

#guard
    checkType 32 .nil (d := 0) [] nil0 (.quotIn .zero) qNatParity = .ok ()

-- `quotEq` boundary reductions (`0 ↦ quotIn a0`, `1 ↦ quotIn a1`) and path introduction.
#guard
    checkType 64 .nil (d := 0) [] nil0
      (.plam (.quotEq .zero (.succ (.succ .zero)) .tt (.var 0)))
      (.pathP qNatParity (.quotIn .zero) (.quotIn (.succ (.succ .zero)))) = .ok ()

#guard
    convTm 64 .nil (d := 0) [] nil0
      (.quotEq .zero (.succ (.succ .zero)) .tt .zero)
      (.quotIn .zero) qNatParity = .ok true

#guard
    convTm 64 .nil (d := 0) [] nil0
      (.quotEq .zero (.succ (.succ .zero)) .tt .one)
      (.quotIn (.succ (.succ .zero))) qNatParity = .ok true

-- `isSet (Quot Bool Unit)` witnessed directly by `quotTrunc`.
private def isSetQuotBoolUnit : Tm 0 0 :=
  .lam qBoolUnit
    (.lam qBoolUnit
      (.lam (.pathP qBoolUnit (.var 1) (.var 0))
        (.lam (.pathP qBoolUnit (.var 2) (.var 1))
          (.plam (.plam (.quotTrunc (.var 3) (.var 2) (.var 1) (.var 0) (.var 1) (.var 0)))))))

#guard
    checkType 64 .nil (d := 0) [] nil0 isSetQuotBoolUnit
      (.pi qBoolUnit (.pi qBoolUnit
        (.pi (.pathP qBoolUnit (.var 1) (.var 0))
          (.pi (.pathP qBoolUnit (.var 2) (.var 1))
            (.pathP (.pathP qBoolUnit (.var 3) (.var 2)) (.var 1) (.var 0)))))) = .ok ()

-- All 4 boundary equations of `quotTrunc x y p q r s`:
--   r = 0 ↦ p @ s, r = 1 ↦ q @ s, s = 0 ↦ x, s = 1 ↦ y.
#guard
    convTm 64 .nil (d := 0) [] nil0
      (.plam (.quotTrunc (.quotIn .true) (.quotIn .false) qPathTF qPathTF .zero (.var 0)))
      qPathTF (.pathP qBoolUnit (.quotIn .true) (.quotIn .false)) = .ok true

#guard
    convTm 64 .nil (d := 0) [] nil0
      (.plam (.quotTrunc (.quotIn .true) (.quotIn .false) qPathTF qPathTF .one (.var 0)))
      qPathTF (.pathP qBoolUnit (.quotIn .true) (.quotIn .false)) = .ok true

#guard
    convTm 64 .nil (d := 0) [] nil0
      (.plam (.quotTrunc (.quotIn .true) (.quotIn .false) qPathTF qPathTF (.var 0) .zero))
      (.plam (.quotIn .true)) (.pathP qBoolUnit (.quotIn .true) (.quotIn .true)) = .ok true

#guard
    convTm 64 .nil (d := 0) [] nil0
      (.plam (.quotTrunc (.quotIn .true) (.quotIn .false) qPathTF qPathTF (.var 0) .one))
      (.plam (.quotIn .false)) (.pathP qBoolUnit (.quotIn .false) (.quotIn .false)) = .ok true

/-! ## 3. `quotRec` Typing & β-Reductions (`quotIn`, `quotEq`, `quotTrunc`, `fhcom`) -/

-- Constant zero-assumption `quotRec` into `Unit` (using judgmental `unit_eta`).
private def quotUnitEq {d n : Nat} (A : Ty d n) (R : Ty d (n + 2)) : Tm d n :=
  .lam A (.lam A.tshift (.lam R (.plam .tt)))

private def quotUnitTr {d n : Nat} (A : Ty d n) (R : Ty d (n + 2)) : Tm d n :=
  let Q : Ty d n := .quot A R
  .lam Q (.lam Q.tshift
    (.lam (.pathP (Q.dshift.tren TRen.shift2) (.var 1) (.var 0))
      (.lam (.pathP (Q.dshift.tren TRen.shift3) (.var 2) (.var 1))
        (.lam .unit (.lam .unit
          (.lam (.pathP .unit (.var 1) (.var 0))
            (.lam (.pathP .unit (.var 2) (.var 1))
              (.plam (.plam .tt)))))))))

private def quotParityToUnit {d n : Nat} : Tm d n :=
  .lam qNatParity
    (.quotRec .unit .tt (quotUnitEq .nat parityRel) (quotUnitTr .nat parityRel) (.var 0))

#guard
    checkType 64 .nil (d := 0) [] nil0 quotParityToUnit
      (.pi qNatParity .unit) = .ok ()

#guard
    convTm 64 .nil (d := 0) [] nil0
      (.app quotParityToUnit (.quotIn .zero)) .tt .unit = .ok true

#guard
    convTm 64 .nil (d := 0) [] nil0
      (.quotRec .unit .tt (quotUnitEq .nat parityRel) (quotUnitTr .nat parityRel)
        (.fhcom qNatParity .zero .one .cbot .abort (.quotIn .zero)))
      .tt .unit = .ok true

-- Non-trivial zero-assumption map `Quot Nat Parity → Quot Bool Empty` via `quotRec`,
-- eliminating `parityRel` with `boolRec` + `emptyRec` and discharging `quotSetTy` with `quotTrunc`.
private def quotParityToBoolQuot {d n : Nat} : Tm d n :=
  -- Under (x : Nat, y : Nat, r : parityRel[x, y]):
  --   x = var 2, y = var 1, r = var 0
  let eqPf : Tm d (n + 1) :=
    .lam .nat
      (.lam .nat
        (.lam parityRel
          (.app
            (.boolRec
              (.pi (.el (.boolRec (.u .zero) (.var 0)
                      (.boolRec (.u .zero) (isEvenTm (.var 2)) (.cUnit .zero) (.cEmpty .zero))
                      (.boolRec (.u .zero) (isEvenTm (.var 2)) (.cEmpty .zero) (.cUnit .zero))))
                (.pathP qBoolEmpty (.quotIn (.var 1)) (.quotIn (isEvenTm (.var 3)))))
              (isEvenTm (.var 2))
              (.lam (.el (.boolRec (.u .zero) (isEvenTm (.var 1)) (.cUnit .zero) (.cEmpty .zero)))
                (.app
                  (.boolRec
                    (.pi (.el (.boolRec (.u .zero) (.var 0) (.cUnit .zero) (.cEmpty .zero)))
                      (.pathP qBoolEmpty (.quotIn .true) (.quotIn (.var 1))))
                    (isEvenTm (.var 2))
                    (.lam .unit (.plam (.quotIn .true)))
                    (.lam .empty (.emptyRec (.pathP qBoolEmpty (.quotIn .true) (.quotIn .false)) (.var 0))))
                  (.var 0)))
              (.lam (.el (.boolRec (.u .zero) (isEvenTm (.var 1)) (.cEmpty .zero) (.cUnit .zero)))
                (.app
                  (.boolRec
                    (.pi (.el (.boolRec (.u .zero) (.var 0) (.cEmpty .zero) (.cUnit .zero)))
                      (.pathP qBoolEmpty (.quotIn .false) (.quotIn (.var 1))))
                    (isEvenTm (.var 2))
                    (.lam .empty (.emptyRec (.pathP qBoolEmpty (.quotIn .false) (.quotIn .true)) (.var 0)))
                    (.lam .unit (.plam (.quotIn .false))))
                  (.var 0))))
            (.var 0))))
  let trPf : Tm d (n + 1) :=
    .lam qNatParity (.lam qNatParity
      (.lam (.pathP qNatParity (.var 1) (.var 0))
        (.lam (.pathP qNatParity (.var 2) (.var 1))
          (.lam qBoolEmpty (.lam qBoolEmpty
            (.lam (.pathP qBoolEmpty (.var 1) (.var 0))
              (.lam (.pathP qBoolEmpty (.var 2) (.var 1))
                (.plam (.plam (.quotTrunc (.var 3) (.var 2) (.var 1) (.var 0) (.var 1) (.var 0)))))))))))
  .lam qNatParity (.quotRec qBoolEmpty (.quotIn (isEvenTm (.var 0))) eqPf trPf (.var 0))

#guard
    checkType 64 .nil (d := 0) [] nil0 quotParityToBoolQuot
      (.pi qNatParity qBoolEmpty) = .ok ()

-- `quotRec` β-reduction on `quotIn 0`, `quotIn 1`, `quotIn 2`, `quotIn 3`:
#guard
    convTm 64 .nil (d := 0) [] nil0
      (.app quotParityToBoolQuot (.quotIn .zero))
      (.quotIn .true) qBoolEmpty = .ok true

#guard
    convTm 64 .nil (d := 0) [] nil0
      (.app quotParityToBoolQuot (.quotIn (.succ .zero)))
      (.quotIn .false) qBoolEmpty = .ok true

#guard
    convTm 64 .nil (d := 0) [] nil0
      (.app quotParityToBoolQuot (.quotIn (.succ (.succ .zero))))
      (.quotIn .true) qBoolEmpty = .ok true

#guard
    convTm 64 .nil (d := 0) [] nil0
      (.app quotParityToBoolQuot (.quotIn (.succ (.succ (.succ .zero)))))
      (.quotIn .false) qBoolEmpty = .ok true

-- `quotRec` β-reduction on `quotEq`: maps `quotEq 0 2 tt i` to constant path `<i> quotIn true`.
#guard
    convTm 64 .nil (d := 0) [] nil0
      (.plam (.app quotParityToBoolQuot (.quotEq .zero (.succ (.succ .zero)) .tt (.var 0))))
      (.plam (.quotIn .true))
      (.pathP qBoolEmpty (.quotIn .true) (.quotIn .true)) = .ok true

-- `quotRec` β-reduction on `quotTrunc`: preserves the h-set filler square.
#guard
    let p2 : Tm 2 0 := .plam (.quotEq .zero (.succ (.succ .zero)) .tt (.var 0))
    convTm 64 .nil (d := 0) [] nil0
      (.plam (.plam (.app quotParityToBoolQuot
        (.quotTrunc (.quotIn .zero) (.quotIn (.succ (.succ .zero))) p2 p2 (.var 1) (.var 0)))))
      (.plam (.plam (.quotTrunc (.quotIn .true) (.quotIn .true) (.plam (.quotIn .true)) (.plam (.quotIn .true)) (.var 1) (.var 0))))
      (.pathP (.pathP qBoolEmpty (.quotIn .true) (.quotIn .true))
        (.plam (.quotIn .true)) (.plam (.quotIn .true))) = .ok true

-- `ℤ/2ℤ` parity elimination directly into `Bool` (using `isSetBool` axiom in a small test `Sig`),
-- checking `quotIn 0 ↦ true`, `quotIn 1 ↦ false`, `quotIn 2 ↦ true`, and `quotEq 0 2 tt i ↦ true`.
private def isSetBoolDecl : Decl :=
  { ty := .pi .bool (.pi .bool
      (.pi (.pathP .bool (.var 1) (.var 0))
        (.pi (.pathP .bool (.var 2) (.var 1))
          (.pathP (.pathP .bool (.var 3) (.var 2)) (.var 1) (.var 0)))))
    kind := .axiomDecl }

private def quotParityToBoolDecl : Decl :=
  let eqPf : Tm 0 1 :=
    .lam .nat
      (.lam .nat
        (.lam parityRel
          (.app
            (.boolRec
              (.pi (.el (.boolRec (.u .zero) (.var 0)
                      (.boolRec (.u .zero) (isEvenTm (.var 2)) (.cUnit .zero) (.cEmpty .zero))
                      (.boolRec (.u .zero) (isEvenTm (.var 2)) (.cEmpty .zero) (.cUnit .zero))))
                (.pathP .bool (.var 1) (isEvenTm (.var 3))))
              (isEvenTm (.var 2))
              (.lam (.el (.boolRec (.u .zero) (isEvenTm (.var 1)) (.cUnit .zero) (.cEmpty .zero)))
                (.app
                  (.boolRec
                    (.pi (.el (.boolRec (.u .zero) (.var 0) (.cUnit .zero) (.cEmpty .zero)))
                      (.pathP .bool .true (.var 1)))
                    (isEvenTm (.var 2))
                    (.lam .unit (.plam .true))
                    (.lam .empty (.emptyRec (.pathP .bool .true .false) (.var 0))))
                  (.var 0)))
              (.lam (.el (.boolRec (.u .zero) (isEvenTm (.var 1)) (.cEmpty .zero) (.cUnit .zero)))
                (.app
                  (.boolRec
                    (.pi (.el (.boolRec (.u .zero) (.var 0) (.cEmpty .zero) (.cUnit .zero)))
                      (.pathP .bool .false (.var 1)))
                    (isEvenTm (.var 2))
                    (.lam .empty (.emptyRec (.pathP .bool .false .true) (.var 0)))
                    (.lam .unit (.plam .false)))
                  (.var 0))))
            (.var 0))))
  let trPf : Tm 0 1 :=
    .lam qNatParity (.lam qNatParity
      (.lam (.pathP qNatParity (.var 1) (.var 0))
        (.lam (.pathP qNatParity (.var 2) (.var 1))
          (.lam .bool (.lam .bool
            (.lam (.pathP .bool (.var 1) (.var 0))
              (.lam (.pathP .bool (.var 2) (.var 1))
                (.app (.app (.app (.app (.const 0) (.var 3)) (.var 2)) (.var 1)) (.var 0)))))))))
  { ty := .pi qNatParity .bool
    kind := .defDecl (.lam qNatParity (.quotRec .bool (isEvenTm (.var 0)) eqPf trPf (.var 0))) }

private def quotParitySig : Sig :=
  ((Sig.nil.snoc isSetBoolDecl).snoc quotParityToBoolDecl).snoc
    ⟨.bool, .defDecl (.app (.const 1) (.quotIn (.succ (.succ .zero)))), 0⟩

#guard checkSig 64 quotParitySig = .ok ()

#guard
    convTm 64 quotParitySig (d := 0) [] nil0
      (.app (.const 1) (.quotIn .zero)) .true .bool = .ok true

#guard
    convTm 64 quotParitySig (d := 0) [] nil0
      (.app (.const 1) (.quotIn (.succ .zero))) .false .bool = .ok true

#guard
    convTm 64 quotParitySig (d := 0) [] nil0
      (.app (.const 1) (.quotIn (.succ (.succ .zero)))) .true .bool = .ok true

#guard
    convTm 64 quotParitySig (d := 0) [] nil0
      (.plam (.app (.const 1) (.quotEq .zero (.succ (.succ .zero)) .tt (.var 0))))
      (.plam .true) (.pathP .bool .true .true) = .ok true

/-! ## 4. `coeQuot` (`refl`, `quotIn`, `quotEq`, `quotTrunc`, `fhcom`) & `com_quot` -/

-- `coeQuot` at `r = r'` reduces to `b`.
#guard
    convTm 64 .nil (d := 0) [] nil0
      (.lam qBoolUnit (.coeQuot .bool .unit .zero .zero (.var 0)))
      (.lam qBoolUnit (.var 0))
      (.pi qBoolUnit qBoolUnit) = .ok true

-- `coeQuot` on `quotIn a` reduces to `quotIn (coe A r r' a)`.
#guard
    convTm 64 .nil (d := 0) [] nil0
      (.coeQuot .bool .unit .zero .one (.quotIn .true))
      (.quotIn .true) qBoolUnit = .ok true

-- `coeQuot` on `quotEq a0 a1 rel s`.
#guard
    convTm 64 .nil (d := 0) [] nil0
      (.plam (.coeQuot .bool .unit .zero .one (.quotEq .true .false .tt (.var 0))))
      (.plam (.quotEq .true .false .tt (.var 0)))
      (.pathP qBoolUnit (.quotIn .true) (.quotIn .false)) = .ok true

-- `coeQuot` on `quotTrunc x y p q r s`.
#guard
    convTm 64 .nil (d := 0) [] nil0
      (.plam (.plam (.coeQuot .bool .unit .zero .one
        (.quotTrunc (.quotIn .true) (.quotIn .false) qPathTF qPathTF (.var 1) (.var 0)))))
      (.plam (.plam (.quotTrunc (.quotIn .true) (.quotIn .false) qPathTF qPathTF (.var 1) (.var 0))))
      (.pathP (.pathP qBoolUnit (.quotIn .true) (.quotIn .false)) qPathTF qPathTF) = .ok true

-- `coeQuot` pushes through `fhcom`.
#guard
    checkType 64 .nil (d := 0) [] nil0
      (.coeQuot .bool .unit .zero .one (.fhcom qBoolUnit .zero .one .cbot .abort (.quotIn .true)))
      qBoolUnit = .ok ()

-- `com` on `Quot` decomposes into `fhcom` via `coeQuot` and satisfies `com_face`.
#guard
    checkType 64 .nil (d := 0) [] nil0
      (.com qBoolUnit .zero .one .ctop (.quotEq .true .false .tt (.var 0)) (.quotIn .true))
      qBoolUnit = .ok ()

#guard
    convTm 64 .nil (d := 0) [] nil0
      (.com qBoolUnit .zero .one .ctop (.quotEq .true .false .tt (.var 0)) (.quotIn .true))
      (.quotIn .false) qBoolUnit = .ok true

/-! ## 5. Semantic Model Separation Theorems (`F6a`) -/

example :
    ¬ Feijoa.Rules.TmEq .nil (d := 0) [] nil0 (.quotIn .true) (.quotIn .false) qBoolEmpty :=
  quot_empty_rel_disjoint (S := .nil) Feijoa.Rules.AssumptionFree.nil .nil

example (p : Tm 0 0) :
    ¬ Feijoa.Rules.HasType .nil (d := 0) [] nil0 p
      (.pathP (Ty.quot .nat parityRelTy).dshift (.quotIn .zero) (.quotIn (.succ .zero))) :=
  quot_parity_zero_ne_one (S := .nil) Feijoa.Rules.AssumptionFree.nil .nil p

/-! ## 6. Annotated Completeness (`CanonSig`) with `Quot` -/

private def canonQuotSig : Sig :=
  ((Sig.nil.snoc ⟨qNatParity, .defDecl (.quotIn .zero), 0⟩).snoc
    ⟨.unit, .defDecl (.quotRec .unit .tt (quotUnitEq .nat parityRel) (quotUnitTr .nat parityRel) (.const 0)), 0⟩).snoc
    ⟨qBoolUnit, .defDecl (.coeQuot .bool .unit .zero .one (.ann (.quotIn .true) qBoolUnit)), 0⟩

#guard checkSig 64 canonQuotSig = .ok ()

/-! ## 7. Static `Quot` Extraction & `LIVE_CUBICAL_OP` / `erasedExportType` Boundary Tests -/

-- Zero-assumption closed `quotRec` into `Unit` extracts cleanly to `IRExpr.tt`.
private def quotUnitExtractSig : Sig :=
  (Sig.nil.snoc ⟨.pi qNatParity .unit, .defDecl quotParityToUnit, 0⟩).snoc
    ⟨.unit, .defDecl (.app (.const 0) (.quotIn .zero)), 0⟩

#guard checkSig 64 quotUnitExtractSig = .ok ()

#guard
    (match Feijoa.Extract.extractToIR 24 quotUnitExtractSig 1 with
     | .ok prog =>
         match h : prog.sig with
         | ⟨[], .unit⟩ => (h ▸ prog.ir).eval () == ()
         | _ => false
     | .error _ => false) = true

-- Closed `quotRec` into `Bool` (`quotParitySig` entry 2) reduces `quotIn 2 ↦ true` in `CoreIR`.
#guard
    (match Feijoa.Extract.extractToIR 24 quotParitySig 2 with
     | .ok prog =>
         match h : prog.sig with
         | ⟨[], .bool⟩ => (h ▸ prog.ir).eval () == true
         | _ => false
     | .error _ => false) = true

-- Open `quotRec` over an erased `Quot` parameter (`quotParitySig` entry 1) is rejected as `liveCubicalOp`.
#guard
    (match Feijoa.Extract.extractToIR 24 quotParitySig 1 with
     | .error (.liveCubicalOp _) => true
     | _ => false) = true

-- Non-data `Quot` return type is rejected at extraction (`liveCubicalOp`, since `Quot` is not an `F2` data skeleton).
private def quotRetSig : Sig :=
  Sig.nil.snoc ⟨qBoolEmpty, .defDecl (.quotIn .true), 0⟩

#guard checkSig 32 quotRetSig = .ok ()

#guard
    (match Feijoa.Extract.extractToIR 24 quotRetSig 0 with
     | .error (.liveCubicalOp _) => true
     | _ => false) = true

/-! ## 8. Adversarial Negative Kernel Tests for `Quot` -/

-- 8.1 Unannotated `quotIn`, `quotEq`, `quotTrunc` cannot synthesize their type.
#guard inferType 32 .nil (d := 0) [] nil0 (.quotIn .true) = .error .cannotInfer
#guard
    inferType 32 .nil (d := 0) [] nil0 (.quotEq .true .false .tt .zero) = .error .cannotInfer
#guard
    inferType 32 .nil (d := 0) [] nil0
      (.quotTrunc (.quotIn .true) (.quotIn .false) qPathTF qPathTF .zero .zero) =
      .error .cannotInfer

-- 8.2 Checking `quotIn`, `quotEq`, `quotTrunc` against a non-`Quot` expected type fails with `.notQuot`.
#guard checkType 32 .nil (d := 0) [] nil0 (.quotIn .true) .bool = .error .notQuot
#guard
    checkType 32 .nil (d := 0) [] nil0 (.quotEq .true .false .tt .zero) .bool = .error .notQuot
#guard
    checkType 32 .nil (d := 0) [] nil0
      (.quotTrunc (.quotIn .true) (.quotIn .false) qPathTF qPathTF .zero .zero) .nat =
      .error .notQuot

-- 8.3 `quotRec` on a non-`Quot` scrutinee fails with `.notQuot`.
#guard
    inferType 32 .nil (d := 0) [] nil0
      (.quotRec .unit .tt (quotUnitEq .bool .empty) (quotUnitTr .bool .empty) .true) =
      .error .notQuot

-- 8.4 `quotIn` with wrong carrier element type fails with `.typeMismatch`.
#guard
    checkType 32 .nil (d := 0) [] nil0 (.quotIn .zero) qBoolEmpty =
      .error .typeMismatch

-- 8.5 `quotEq` with empty relation proof (`tt : Empty`) fails with `.typeMismatch`.
#guard
    checkType 32 .nil (d := 0) [] nil0
      (.quotEq .true .false .tt .zero) qBoolEmpty = .error .typeMismatch

-- 8.6 `quotEq` asymmetric binder-order check:
--     `R(x, y) := if x then (if y then Empty else Unit) else Empty` relates `(true, false)` ONLY,
--     NOT `(false, true)`. Verifies `tsubst2` maps `a0 ↦ var 1` and `a1 ↦ var 0` without swapping.
private def asymRelTy : Ty 0 2 :=
  .el (.boolRec (.u .zero) (.var 1)
    (.boolRec (.u .zero) (.var 0) (.cEmpty .zero) (.cUnit .zero))
    (.cEmpty .zero))

#guard
    checkType 64 .nil (d := 0) [] nil0
      (.quotEq .true .false .tt .zero) (.quot .bool asymRelTy) = .ok ()

#guard
    checkType 64 .nil (d := 0) [] nil0
      (.quotEq .false .true .tt .zero) (.quot .bool asymRelTy) = .error .typeMismatch

-- 8.7 `quotTrunc` with mismatched path endpoints fails with `.rightBoundaryMismatch`.
#guard
    checkType 64 .nil (d := 0) [] nil0
      (.quotTrunc (.quotIn .true) (.quotIn .true) qPathTF qPathTF .zero .zero)
      qBoolUnit = .error .rightBoundaryMismatch

-- 8.8 `quotRec` with wrong `eq` obligation (wrong path endpoints) fails with `.leftBoundaryMismatch`.
#guard
    inferType 64 .nil (d := 0) [] nil0
      (.quotRec .bool .true
        (.lam .bool (.lam .bool (.lam .unit (.plam .false))))
        (.lam qBoolUnit (.lam qBoolUnit
          (.lam (.pathP qBoolUnit (.var 1) (.var 0))
            (.lam (.pathP qBoolUnit (.var 2) (.var 1))
              (.lam .bool (.lam .bool
                (.lam (.pathP .bool (.var 1) (.var 0))
                  (.lam (.pathP .bool (.var 2) (.var 1))
                    (.plam (.plam .true))))))))))
        (.ann (.quotIn .true) qBoolUnit)) = .error .leftBoundaryMismatch

-- 8.9 `quotRec` with wrong `tr` obligation fails with `.typeMismatch`.
#guard
    inferType 64 .nil (d := 0) [] nil0
      (.quotRec .unit .tt (quotUnitEq .bool .empty) .tt
        (.ann (.quotIn .true) qBoolEmpty)) = .error .typeMismatch

-- 8.10 `coeQuot` with wrong base type fails with `.typeMismatch`.
#guard
    inferType 32 .nil (d := 0) [] nil0
      (.coeQuot .bool .unit .zero .one .true) = .error .typeMismatch

-- 8.11 `cQuot` with ill-typed relation code fails with `.notUniverse`.
#guard
    checkType 32 .nil (d := 0) [] nil0
      (.cQuot (.cBool .zero) .true) (.u .zero) = .error .notUniverse

/-! ## 9. Fragment `F6b` (`Pushout A B C f g`): Formation, `cPushout` Codes, `El`/`lift` & Injectivity -/

private def pSpanEmptyF {d n : Nat} : Tm d n := .lam .empty .tt
private def pUnitEmpty {d n : Nat} : Ty d n := .pushout .unit .unit .empty pSpanEmptyF pSpanEmptyF
private def pSpanBoolF {d n : Nat} : Tm d n := .lam .bool .tt
private def pUnitBool {d n : Nat} : Ty d n := .pushout .unit .unit .bool pSpanBoolF pSpanBoolF
private def pBoolId {d n : Nat} : Tm d n := .lam .bool (.var 0)
private def pBoolNot {d n : Nat} : Tm d n := .lam .bool (.boolRec .bool (.var 0) .false .true)
private def pBoolSpan {d n : Nat} : Ty d n := .pushout .bool .bool .bool pBoolId pBoolNot

#guard checkTyWf 32 .nil (d := 0) [] nil0 pUnitEmpty = .ok ()
#guard checkTyWf 32 .nil (d := 0) [] nil0 pUnitBool = .ok ()
#guard checkTyWf 32 .nil (d := 0) [] nil0 pBoolSpan = .ok ()

-- Universe code `cPushout` with homogeneous and heterogeneous levels (`lmax lA (lmax lB lC)`).
#guard
    checkType 32 .nil (d := 0) [] nil0
      (.cPushout (.cUnit .zero) (.cUnit .zero) (.cBool .zero) pSpanBoolF pSpanBoolF)
      (.u .zero) = .ok ()

#guard
    checkType 32 .nil (d := 0) [] nil0
      (.cPushout (.cUnit (.succ .zero)) (.cUnit .zero) (.cBool .zero) pSpanBoolF pSpanBoolF)
      (.u (.succ .zero)) = .ok ()

#guard
    checkType 32 .nil (d := 0) [] nil0
      (.cPushout (.cUnit .zero) (.cUnit .zero) (.cBool (.succ .zero)) pSpanBoolF pSpanBoolF)
      (.u (.succ .zero)) = .ok ()

#guard
    convTy 32 .nil (d := 0) [] nil0
      (.el (.cPushout (.cUnit .zero) (.cUnit .zero) (.cBool .zero) pSpanBoolF pSpanBoolF))
      pUnitBool = .ok true

#guard
    convTm 32 .nil (d := 0) [] nil0
      (.lift (.cPushout (.cUnit .zero) (.cUnit .zero) (.cBool .zero) pSpanBoolF pSpanBoolF))
      (.cPushout (.cUnit (.succ .zero)) (.cUnit (.succ .zero)) (.cBool (.succ .zero)) pSpanBoolF pSpanBoolF)
      (.u (.succ .zero)) = .ok true

-- Type-former injectivity / disjointness in `convTy`.
#guard
    convTy 32 .nil (d := 0) [] nil0 pUnitEmpty pUnitBool = .ok false

#guard
    convTy 32 .nil (d := 0) [] nil0
      (.pushout .bool .bool .bool pBoolId pBoolId)
      pBoolSpan = .ok false

#guard
    convTy 32 .nil (d := 0) [] nil0 pUnitBool .s1 = .ok false

/-! ## 10. Pushout Constructors `inlP`, `inrP`, `glueP` & Boundary Equations -/

#guard checkType 32 .nil (d := 0) [] nil0 (.inlP .tt) pUnitBool = .ok ()
#guard checkType 32 .nil (d := 0) [] nil0 (.inrP .tt) pUnitBool = .ok ()

-- `glueP f g c r` path introduction and boundary reductions (`0 ↦ inlP (f c)`, `1 ↦ inrP (g c)`).
#guard
    checkType 64 .nil (d := 0) [] nil0
      (.plam (.glueP pSpanBoolF pSpanBoolF .true (.var 0)))
      (.pathP pUnitBool (.inlP .tt) (.inrP .tt)) = .ok ()

#guard
    checkType 64 .nil (d := 0) [] nil0
      (.plam (.glueP pBoolId pBoolNot .true (.var 0)))
      (.pathP pBoolSpan (.inlP .true) (.inrP .false)) = .ok ()

#guard
    convTm 64 .nil (d := 0) [] nil0
      (.glueP pBoolId pBoolNot .true .zero)
      (.inlP .true) pBoolSpan = .ok true

#guard
    convTm 64 .nil (d := 0) [] nil0
      (.glueP pBoolId pBoolNot .true .one)
      (.inrP .false) pBoolSpan = .ok true

/-! ## 11. `pushoutRec` Typing & β-Reductions (`inlP`, `inrP`, `glueP`, `fhcom`) -/

-- Diagonal span `Pushout Bool Bool Bool id id → Bool` sending `inlP a ↦ a`, `inrP b ↦ b`, `glueP _ _ c i ↦ c`.
private def pBoolDiag {d n : Nat} : Ty d n := .pushout .bool .bool .bool pBoolId pBoolId

private def pushoutBoolDiagToBool {d n : Nat} : Tm d n :=
  .lam pBoolDiag (.pushoutRec .bool (.var 0) (.var 0) (.var 0) (.var 0))

#guard
    checkType 64 .nil (d := 0) [] nil0 pushoutBoolDiagToBool (.pi pBoolDiag .bool) = .ok ()

#guard
    convTm 64 .nil (d := 0) [] nil0
      (.app pushoutBoolDiagToBool (.inlP .true)) .true .bool = .ok true

#guard
    convTm 64 .nil (d := 0) [] nil0
      (.app pushoutBoolDiagToBool (.inrP .false)) .false .bool = .ok true

#guard
    convTm 64 .nil (d := 0) [] nil0
      (.plam (.app pushoutBoolDiagToBool (.glueP pBoolId pBoolId .true (.var 0))))
      (.plam .true) (.pathP .bool .true .true) = .ok true

-- Non-trivial path-level `pushoutRec`: `Pushout Unit Unit Unit → S¹` sending `glueP _ _ u i ↦ loop i`!
private def pSpanUnitF {d n : Nat} : Tm d n := .lam .unit .tt
private def pUnitUnit {d n : Nat} : Ty d n := .pushout .unit .unit .unit pSpanUnitF pSpanUnitF

private def pushoutUnitToS1 {d n : Nat} : Tm d n :=
  .lam pUnitUnit (.pushoutRec .s1 .base .base (.loop (.var 0)) (.var 0))

#guard
    checkType 64 .nil (d := 0) [] nil0 pushoutUnitToS1 (.pi pUnitUnit .s1) = .ok ()

#guard
    convTm 64 .nil (d := 0) [] nil0
      (.app pushoutUnitToS1 (.inlP .tt)) .base .s1 = .ok true

#guard
    convTm 64 .nil (d := 0) [] nil0
      (.app pushoutUnitToS1 (.inrP .tt)) .base .s1 = .ok true

#guard
    convTm 64 .nil (d := 0) [] nil0
      (.plam (.app pushoutUnitToS1 (.glueP pSpanUnitF pSpanUnitF .tt (.var 0))))
      (.plam (.loop (.var 0))) (.pathP .s1 .base .base) = .ok true

-- `pushoutRec` on `fhcom`:
#guard
    convTm 64 .nil (d := 0) [] nil0
      (.pushoutRec .unit .tt .tt .tt (.fhcom pUnitBool .zero .one .cbot .abort (.inlP .tt)))
      .tt .unit = .ok true

/-! ## 12. `coePushout` (`refl`, `inlP`, `inrP`, `glueP`, `fhcom`) & `com_pushout` -/

#guard
    convTm 64 .nil (d := 0) [] nil0
      (.lam pUnitBool (.coePushout .unit .unit .bool pSpanBoolF pSpanBoolF .zero .zero (.var 0)))
      (.lam pUnitBool (.var 0))
      (.pi pUnitBool pUnitBool) = .ok true

#guard
    convTm 64 .nil (d := 0) [] nil0
      (.coePushout .bool .bool .bool pBoolId pBoolId .zero .one (.inlP .true))
      (.inlP .true) pBoolDiag = .ok true

#guard
    convTm 64 .nil (d := 0) [] nil0
      (.coePushout .bool .bool .bool pBoolId pBoolId .zero .one (.inrP .false))
      (.inrP .false) pBoolDiag = .ok true

#guard
    checkType 64 .nil (d := 0) [] nil0
      (.plam (.coePushout .bool .bool .bool pBoolId pBoolId .zero .one
        (.glueP pBoolId pBoolId .true (.var 0))))
      (.pathP pBoolDiag (.inlP .true) (.inrP .true)) = .ok ()

#guard
    convTm 64 .nil (d := 0) [] nil0
      (.papp (.plam (.coePushout .bool .bool .bool pBoolId pBoolId .zero .one
        (.glueP pBoolId pBoolId .true (.var 0)))) .zero)
      (.inlP .true) pBoolDiag = .ok true

#guard
    convTm 64 .nil (d := 0) [] nil0
      (.papp (.plam (.coePushout .bool .bool .bool pBoolId pBoolId .zero .one
        (.glueP pBoolId pBoolId .true (.var 0)))) .one)
      (.inrP .true) pBoolDiag = .ok true

#guard
    checkType 64 .nil (d := 0) [] nil0
      (.coePushout .unit .unit .bool pSpanBoolF pSpanBoolF .zero .one
        (.fhcom pUnitBool .zero .one .cbot .abort (.inlP .tt)))
      pUnitBool = .ok ()

#guard
    checkType 64 .nil (d := 0) [] nil0
      (.com pUnitBool .zero .one .ctop (.glueP pSpanBoolF pSpanBoolF .true (.var 0)) (.inlP .tt))
      pUnitBool = .ok ()

#guard
    convTm 64 .nil (d := 0) [] nil0
      (.com pUnitBool .zero .one .ctop (.glueP pSpanBoolF pSpanBoolF .true (.var 0)) (.inlP .tt))
      (.inrP .tt) pUnitBool = .ok true

/-! ## 13. Semantic Model Separation Theorems (`F6b`) -/

example (p : Tm 0 0) :
    ¬ Feijoa.Rules.HasType .nil (d := 0) [] nil0 p
      (.pathP
        (Ty.pushout .unit .unit .empty (.lam .empty .tt) (.lam .empty .tt)).dshift
        (.inlP .tt) (.inrP .tt)) :=
  pushout_empty_inl_ne_inr (S := .nil) Feijoa.Rules.AssumptionFree.nil .nil p

example (p : Tm 0 0) :
    ¬ Feijoa.Rules.HasType .nil (d := 0) [] nil0 p
      (.pathP
        (.pathP
          (Ty.pushout .unit .unit .bool (.lam .bool .tt) (.lam .bool .tt)).dshift
          (.inlP .tt) (.inrP .tt))
        (.plam (.glueP (.lam .bool .tt) (.lam .bool .tt) .true (.var 0)))
        (.plam (.glueP (.lam .bool .tt) (.lam .bool .tt) .false (.var 0)))) :=
  pushout_bool_loop_ne_refl (S := .nil) Feijoa.Rules.AssumptionFree.nil .nil p

/-! ## 14. Annotated Completeness (`CanonSig`) & Static Extraction with `Pushout` -/

private def pushoutExtractSig : Sig :=
  ((Sig.nil.snoc ⟨.pi pBoolDiag .bool, .defDecl pushoutBoolDiagToBool, 0⟩).snoc
    ⟨.bool, .defDecl (.app (.const 0) (.inlP .true)), 0⟩).snoc
    ⟨.bool, .defDecl (.app (.const 0) (.inrP .false)), 0⟩

#guard checkSig 64 pushoutExtractSig = .ok ()

-- Closed `pushoutRec` into `Bool` reduces `inlP true ↦ true` and `inrP false ↦ false` in `CoreIR`.
#guard
    (match Feijoa.Extract.extractToIR 24 pushoutExtractSig 1 with
     | .ok prog =>
         match h : prog.sig with
         | ⟨[], .bool⟩ => (h ▸ prog.ir).eval () == true
         | _ => false
     | .error _ => false) = true

#guard
    (match Feijoa.Extract.extractToIR 24 pushoutExtractSig 2 with
     | .ok prog =>
         match h : prog.sig with
         | ⟨[], .bool⟩ => (h ▸ prog.ir).eval () == false
         | _ => false
     | .error _ => false) = true

-- Open `pushoutRec` over an erased `Pushout` parameter (`entry 0`) is rejected as `liveCubicalOp`.
#guard
    (match Feijoa.Extract.extractToIR 24 pushoutExtractSig 0 with
     | .error (.liveCubicalOp _) => true
     | _ => false) = true

-- Non-data `Pushout` return type is rejected at extraction (`liveCubicalOp`).
private def pushoutRetSig : Sig :=
  Sig.nil.snoc ⟨pUnitBool, .defDecl (.inlP .tt), 0⟩

#guard checkSig 32 pushoutRetSig = .ok ()

#guard
    (match Feijoa.Extract.extractToIR 24 pushoutRetSig 0 with
     | .error (.liveCubicalOp _) => true
     | _ => false) = true

/-! ## 15. Adversarial Negative Kernel Tests for `Pushout` -/

-- 15.1 Unannotated `inlP`, `inrP`, `glueP` cannot synthesize their type.
#guard inferType 32 .nil (d := 0) [] nil0 (.inlP .tt) = .error .cannotInfer
#guard inferType 32 .nil (d := 0) [] nil0 (.inrP .tt) = .error .cannotInfer
#guard inferType 32 .nil (d := 0) [] nil0 (.glueP pSpanBoolF pSpanBoolF .true .zero) = .error .cannotInfer

-- 15.2 Checking `inlP`, `inrP`, `glueP` against a non-`Pushout` type fails with `.notPushout`.
#guard checkType 32 .nil (d := 0) [] nil0 (.inlP .tt) .unit = .error .notPushout
#guard checkType 32 .nil (d := 0) [] nil0 (.inrP .tt) .bool = .error .notPushout
#guard checkType 32 .nil (d := 0) [] nil0 (.glueP pSpanBoolF pSpanBoolF .true .zero) .s1 = .error .notPushout

-- 15.3 `pushoutRec` on a non-`Pushout` scrutinee fails with `.notPushout`.
#guard
    inferType 32 .nil (d := 0) [] nil0
      (.pushoutRec .unit .tt .tt .tt .true) = .error .notPushout

-- 15.4 `inlP`/`inrP` with wrong payload type fails with `.typeMismatch`.
#guard checkType 32 .nil (d := 0) [] nil0 (.inlP .zero) pUnitBool = .error .typeMismatch
#guard checkType 32 .nil (d := 0) [] nil0 (.inrP .true) pUnitBool = .error .typeMismatch

-- 15.5 `glueP` with wrong span map `f` or `g` fails with `.termMismatch`.
#guard
    checkType 64 .nil (d := 0) [] nil0
      (.glueP pBoolNot pBoolNot .true .zero) pBoolSpan = .error .termMismatch

#guard
    checkType 64 .nil (d := 0) [] nil0
      (.glueP pBoolId pBoolId .true .zero) pBoolSpan = .error .termMismatch

-- 15.6 `glueP` with wrong `c` type fails with `.typeMismatch`.
#guard
    checkType 32 .nil (d := 0) [] nil0
      (.glueP pSpanBoolF pSpanBoolF .zero .zero) pUnitBool = .error .typeMismatch

-- 15.7 `pushoutRec` with mismatched `0`-boundary fails with `.leftBoundaryMismatch`.
#guard
    inferType 64 .nil (d := 0) [] nil0
      (.pushoutRec .bool .true .false .false (.ann (.inlP .tt) pUnitBool)) =
      .error .leftBoundaryMismatch

-- 15.8 `pushoutRec` with mismatched `1`-boundary fails with `.rightBoundaryMismatch`.
#guard
    inferType 64 .nil (d := 0) [] nil0
      (.pushoutRec .bool .true .false .true (.ann (.inlP .tt) pUnitBool)) =
      .error .rightBoundaryMismatch

-- 15.9 `Pushout` type with ill-typed span map `f` or `g` fails with `.typeMismatch`.
#guard
    checkTyWf 32 .nil (d := 0) [] nil0
      (.pushout .unit .unit .bool (.lam .nat .tt) pSpanBoolF) = .error .typeMismatch

#guard
    checkTyWf 32 .nil (d := 0) [] nil0
      (.pushout .unit .unit .bool pSpanBoolF (.lam .bool .zero)) = .error .typeMismatch

-- 15.10 `coePushout` with wrong base type fails with `.typeMismatch`.
#guard
    inferType 32 .nil (d := 0) [] nil0
      (.coePushout .unit .unit .bool pSpanBoolF pSpanBoolF .zero .one .true) = .error .typeMismatch

-- 15.11 Ill-formed `.coeHit` with a non-HIT type argument fails with `.typeMismatch`.
#guard
    inferType 32 .nil (d := 0) [] nil0
      (.coeHit .bool .zero .one .true) = .error .typeMismatch

-- 15.12 `cPushout` with non-code component fails with `.notUniverse`.
#guard
    checkType 32 .nil (d := 0) [] nil0
      (.cPushout (.cUnit .zero) .true (.cBool .zero) pSpanBoolF pSpanBoolF) (.u .zero) =
      .error .notUniverse

end Feijoa.F6.Tests
