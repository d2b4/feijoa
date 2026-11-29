import Feijoa.Kernel
import Feijoa.Extract
import Feijoa.Model

/-!
# Fragment `F6a` (`Quot A R`) Core, Kernel, Model, Completeness & Extraction Tests (`FeijoaTests.F6`)
-/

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

example : checkTyWf 32 .nil (d := 0) [] nil0 qBoolEmpty = .ok () := rfl
example : checkTyWf 32 .nil (d := 0) [] nil0 (.quot .nat parityRelTy) = .ok () := rfl

-- Universe code `cQuot` with homogeneous and heterogeneous levels (`lmax l1 l2`).
example :
    checkType 32 .nil (d := 0) [] nil0 (.cQuot (.cNat .zero) (.cUnit .zero)) (.u .zero) = .ok () := rfl

example :
    checkType 32 .nil (d := 0) [] nil0
      (.cQuot (.cNat .zero) (.cUnit (.succ .zero))) (.u (.succ .zero)) = .ok () := rfl

example :
    checkType 32 .nil (d := 0) [] nil0
      (.cQuot (.cNat (.succ .zero)) (.cUnit .zero)) (.u (.succ .zero)) = .ok () := rfl

example :
    convTy 32 .nil (d := 0) [] nil0
      (.el (.cQuot (.cNat .zero) (.cUnit .zero))) (.quot .nat .unit) = .ok true := rfl

example :
    convTm 32 .nil (d := 0) [] nil0
      (.lift (.cQuot (.cNat .zero) (.cUnit .zero)))
      (.cQuot (.cNat (.succ .zero)) (.cUnit (.succ .zero)))
      (.u (.succ .zero)) = .ok true := rfl

-- Type-former injectivity / disjointness in `convTy`.
example :
    convTy 32 .nil (d := 0) [] nil0 (.quot .bool .empty) (.quot .nat .empty) = .ok false := rfl

example :
    convTy 32 .nil (d := 0) [] nil0 (.quot .bool .empty) (.quot .bool .unit) = .ok false := rfl

example :
    convTy 32 .nil (d := 0) [] nil0 (.quot .bool .empty) .bool = .ok false := rfl

/-! ## 2. Constructors `quotIn`, `quotEq`, `quotTrunc` & All Boundary Equations -/

example :
    checkType 32 .nil (d := 0) [] nil0 (.quotIn .true) qBoolEmpty = .ok () := rfl

example :
    checkType 32 .nil (d := 0) [] nil0 (.quotIn .zero) qNatParity = .ok () := rfl

-- `quotEq` boundary reductions (`0 ↦ quotIn a0`, `1 ↦ quotIn a1`) and path introduction.
example :
    checkType 64 .nil (d := 0) [] nil0
      (.plam (.quotEq .zero (.succ (.succ .zero)) .tt (.var 0)))
      (.pathP qNatParity (.quotIn .zero) (.quotIn (.succ (.succ .zero)))) = .ok () := rfl

example :
    convTm 64 .nil (d := 0) [] nil0
      (.quotEq .zero (.succ (.succ .zero)) .tt .zero)
      (.quotIn .zero) qNatParity = .ok true := rfl

example :
    convTm 64 .nil (d := 0) [] nil0
      (.quotEq .zero (.succ (.succ .zero)) .tt .one)
      (.quotIn (.succ (.succ .zero))) qNatParity = .ok true := rfl

-- `isSet (Quot Bool Unit)` witnessed directly by `quotTrunc`.
private def isSetQuotBoolUnit : Tm 0 0 :=
  .lam qBoolUnit
    (.lam qBoolUnit
      (.lam (.pathP qBoolUnit (.var 1) (.var 0))
        (.lam (.pathP qBoolUnit (.var 2) (.var 1))
          (.plam (.plam (.quotTrunc (.var 3) (.var 2) (.var 1) (.var 0) (.var 1) (.var 0)))))))

example :
    checkType 64 .nil (d := 0) [] nil0 isSetQuotBoolUnit
      (.pi qBoolUnit (.pi qBoolUnit
        (.pi (.pathP qBoolUnit (.var 1) (.var 0))
          (.pi (.pathP qBoolUnit (.var 2) (.var 1))
            (.pathP (.pathP qBoolUnit (.var 3) (.var 2)) (.var 1) (.var 0)))))) = .ok () := rfl

-- All 4 boundary equations of `quotTrunc x y p q r s`:
--   r = 0 ↦ p @ s, r = 1 ↦ q @ s, s = 0 ↦ x, s = 1 ↦ y.
example :
    convTm 64 .nil (d := 0) [] nil0
      (.plam (.quotTrunc (.quotIn .true) (.quotIn .false) qPathTF qPathTF .zero (.var 0)))
      qPathTF (.pathP qBoolUnit (.quotIn .true) (.quotIn .false)) = .ok true := rfl

example :
    convTm 64 .nil (d := 0) [] nil0
      (.plam (.quotTrunc (.quotIn .true) (.quotIn .false) qPathTF qPathTF .one (.var 0)))
      qPathTF (.pathP qBoolUnit (.quotIn .true) (.quotIn .false)) = .ok true := rfl

example :
    convTm 64 .nil (d := 0) [] nil0
      (.plam (.quotTrunc (.quotIn .true) (.quotIn .false) qPathTF qPathTF (.var 0) .zero))
      (.plam (.quotIn .true)) (.pathP qBoolUnit (.quotIn .true) (.quotIn .true)) = .ok true := rfl

example :
    convTm 64 .nil (d := 0) [] nil0
      (.plam (.quotTrunc (.quotIn .true) (.quotIn .false) qPathTF qPathTF (.var 0) .one))
      (.plam (.quotIn .false)) (.pathP qBoolUnit (.quotIn .false) (.quotIn .false)) = .ok true := rfl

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

example :
    checkType 64 .nil (d := 0) [] nil0 quotParityToUnit
      (.pi qNatParity .unit) = .ok () := rfl

example :
    convTm 64 .nil (d := 0) [] nil0
      (.app quotParityToUnit (.quotIn .zero)) .tt .unit = .ok true := rfl

example :
    convTm 64 .nil (d := 0) [] nil0
      (.quotRec .unit .tt (quotUnitEq .nat parityRel) (quotUnitTr .nat parityRel)
        (.fhcom qNatParity .zero .one .cbot .abort (.quotIn .zero)))
      .tt .unit = .ok true := rfl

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

example :
    checkType 64 .nil (d := 0) [] nil0 quotParityToBoolQuot
      (.pi qNatParity qBoolEmpty) = .ok () := rfl

-- `quotRec` β-reduction on `quotIn 0`, `quotIn 1`, `quotIn 2`, `quotIn 3`:
example :
    convTm 64 .nil (d := 0) [] nil0
      (.app quotParityToBoolQuot (.quotIn .zero))
      (.quotIn .true) qBoolEmpty = .ok true := rfl

example :
    convTm 64 .nil (d := 0) [] nil0
      (.app quotParityToBoolQuot (.quotIn (.succ .zero)))
      (.quotIn .false) qBoolEmpty = .ok true := rfl

example :
    convTm 64 .nil (d := 0) [] nil0
      (.app quotParityToBoolQuot (.quotIn (.succ (.succ .zero))))
      (.quotIn .true) qBoolEmpty = .ok true := rfl

example :
    convTm 64 .nil (d := 0) [] nil0
      (.app quotParityToBoolQuot (.quotIn (.succ (.succ (.succ .zero)))))
      (.quotIn .false) qBoolEmpty = .ok true := rfl

-- `quotRec` β-reduction on `quotEq`: maps `quotEq 0 2 tt i` to constant path `<i> quotIn true`.
example :
    convTm 64 .nil (d := 0) [] nil0
      (.plam (.app quotParityToBoolQuot (.quotEq .zero (.succ (.succ .zero)) .tt (.var 0))))
      (.plam (.quotIn .true))
      (.pathP qBoolEmpty (.quotIn .true) (.quotIn .true)) = .ok true := rfl

-- `quotRec` β-reduction on `quotTrunc`: preserves the h-set filler square.
example :
    let p2 : Tm 2 0 := .plam (.quotEq .zero (.succ (.succ .zero)) .tt (.var 0))
    convTm 64 .nil (d := 0) [] nil0
      (.plam (.plam (.app quotParityToBoolQuot
        (.quotTrunc (.quotIn .zero) (.quotIn (.succ (.succ .zero))) p2 p2 (.var 1) (.var 0)))))
      (.plam (.plam (.quotTrunc (.quotIn .true) (.quotIn .true) (.plam (.quotIn .true)) (.plam (.quotIn .true)) (.var 1) (.var 0))))
      (.pathP (.pathP qBoolEmpty (.quotIn .true) (.quotIn .true))
        (.plam (.quotIn .true)) (.plam (.quotIn .true))) = .ok true := rfl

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

example : checkSig 64 quotParitySig = .ok () := rfl

example :
    convTm 64 quotParitySig (d := 0) [] nil0
      (.app (.const 1) (.quotIn .zero)) .true .bool = .ok true := rfl

example :
    convTm 64 quotParitySig (d := 0) [] nil0
      (.app (.const 1) (.quotIn (.succ .zero))) .false .bool = .ok true := rfl

example :
    convTm 64 quotParitySig (d := 0) [] nil0
      (.app (.const 1) (.quotIn (.succ (.succ .zero)))) .true .bool = .ok true := rfl

example :
    convTm 64 quotParitySig (d := 0) [] nil0
      (.plam (.app (.const 1) (.quotEq .zero (.succ (.succ .zero)) .tt (.var 0))))
      (.plam .true) (.pathP .bool .true .true) = .ok true := rfl

/-! ## 4. `coeQuot` (`refl`, `quotIn`, `quotEq`, `quotTrunc`, `fhcom`) & `com_quot` -/

-- `coeQuot` at `r = r'` reduces to `b`.
example :
    convTm 64 .nil (d := 0) [] nil0
      (.lam qBoolUnit (.coeQuot .bool .unit .zero .zero (.var 0)))
      (.lam qBoolUnit (.var 0))
      (.pi qBoolUnit qBoolUnit) = .ok true := rfl

-- `coeQuot` on `quotIn a` reduces to `quotIn (coe A r r' a)`.
example :
    convTm 64 .nil (d := 0) [] nil0
      (.coeQuot .bool .unit .zero .one (.quotIn .true))
      (.quotIn .true) qBoolUnit = .ok true := rfl

-- `coeQuot` on `quotEq a0 a1 rel s`.
example :
    convTm 64 .nil (d := 0) [] nil0
      (.plam (.coeQuot .bool .unit .zero .one (.quotEq .true .false .tt (.var 0))))
      (.plam (.quotEq .true .false .tt (.var 0)))
      (.pathP qBoolUnit (.quotIn .true) (.quotIn .false)) = .ok true := rfl

-- `coeQuot` on `quotTrunc x y p q r s`.
example :
    convTm 64 .nil (d := 0) [] nil0
      (.plam (.plam (.coeQuot .bool .unit .zero .one
        (.quotTrunc (.quotIn .true) (.quotIn .false) qPathTF qPathTF (.var 1) (.var 0)))))
      (.plam (.plam (.quotTrunc (.quotIn .true) (.quotIn .false) qPathTF qPathTF (.var 1) (.var 0))))
      (.pathP (.pathP qBoolUnit (.quotIn .true) (.quotIn .false)) qPathTF qPathTF) = .ok true := rfl

-- `coeQuot` pushes through `fhcom`.
example :
    checkType 64 .nil (d := 0) [] nil0
      (.coeQuot .bool .unit .zero .one (.fhcom qBoolUnit .zero .one .cbot .abort (.quotIn .true)))
      qBoolUnit = .ok () := rfl

-- `com` on `Quot` decomposes into `fhcom` via `coeQuot` and satisfies `com_face`.
example :
    checkType 64 .nil (d := 0) [] nil0
      (.com qBoolUnit .zero .one .ctop (.quotEq .true .false .tt (.var 0)) (.quotIn .true))
      qBoolUnit = .ok () := rfl

example :
    convTm 64 .nil (d := 0) [] nil0
      (.com qBoolUnit .zero .one .ctop (.quotEq .true .false .tt (.var 0)) (.quotIn .true))
      (.quotIn .false) qBoolUnit = .ok true := rfl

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

example : checkSig 64 canonQuotSig = .ok () := rfl

/-! ## 7. Static `Quot` Extraction & `LIVE_CUBICAL_OP` / `erasedExportType` Boundary Tests -/

-- Zero-assumption closed `quotRec` into `Unit` extracts cleanly to `IRExpr.tt`.
private def quotUnitExtractSig : Sig :=
  (Sig.nil.snoc ⟨.pi qNatParity .unit, .defDecl quotParityToUnit, 0⟩).snoc
    ⟨.unit, .defDecl (.app (.const 0) (.quotIn .zero)), 0⟩

example : checkSig 64 quotUnitExtractSig = .ok () := rfl

example :
    (match Feijoa.Extract.extractToIR 24 quotUnitExtractSig 1 with
     | .ok prog =>
         match h : prog.sig with
         | ⟨[], .unit⟩ => (h ▸ prog.ir).eval () == ()
         | _ => false
     | .error _ => false) = true := rfl

-- Closed `quotRec` into `Bool` (`quotParitySig` entry 2) reduces `quotIn 2 ↦ true` in `CoreIR`.
example :
    (match Feijoa.Extract.extractToIR 24 quotParitySig 2 with
     | .ok prog =>
         match h : prog.sig with
         | ⟨[], .bool⟩ => (h ▸ prog.ir).eval () == true
         | _ => false
     | .error _ => false) = true := rfl

-- Open `quotRec` over an erased `Quot` parameter (`quotParitySig` entry 1) is rejected as `liveCubicalOp`.
example :
    (match Feijoa.Extract.extractToIR 24 quotParitySig 1 with
     | .error (.liveCubicalOp _) => true
     | _ => false) = true := rfl

-- Non-data `Quot` return type is rejected at extraction (`liveCubicalOp`, since `Quot` is not an `F2` data skeleton).
private def quotRetSig : Sig :=
  Sig.nil.snoc ⟨qBoolEmpty, .defDecl (.quotIn .true), 0⟩

example : checkSig 32 quotRetSig = .ok () := rfl

example :
    (match Feijoa.Extract.extractToIR 24 quotRetSig 0 with
     | .error (.liveCubicalOp _) => true
     | _ => false) = true := rfl

/-! ## 8. Adversarial Negative Kernel Tests for `Quot` -/

-- 8.1 Unannotated `quotIn`, `quotEq`, `quotTrunc` cannot synthesize their type.
example : inferType 32 .nil (d := 0) [] nil0 (.quotIn .true) = .error .cannotInfer := rfl
example :
    inferType 32 .nil (d := 0) [] nil0 (.quotEq .true .false .tt .zero) = .error .cannotInfer := rfl
example :
    inferType 32 .nil (d := 0) [] nil0
      (.quotTrunc (.quotIn .true) (.quotIn .false) qPathTF qPathTF .zero .zero) =
      .error .cannotInfer := rfl

-- 8.2 Checking `quotIn`, `quotEq`, `quotTrunc` against a non-`Quot` expected type fails with `.notQuot`.
example : checkType 32 .nil (d := 0) [] nil0 (.quotIn .true) .bool = .error .notQuot := rfl
example :
    checkType 32 .nil (d := 0) [] nil0 (.quotEq .true .false .tt .zero) .bool = .error .notQuot := rfl
example :
    checkType 32 .nil (d := 0) [] nil0
      (.quotTrunc (.quotIn .true) (.quotIn .false) qPathTF qPathTF .zero .zero) .nat =
      .error .notQuot := rfl

-- 8.3 `quotRec` on a non-`Quot` scrutinee fails with `.notQuot`.
example :
    inferType 32 .nil (d := 0) [] nil0
      (.quotRec .unit .tt (quotUnitEq .bool .empty) (quotUnitTr .bool .empty) .true) =
      .error .notQuot := rfl

-- 8.4 `quotIn` with wrong carrier element type fails with `.typeMismatch`.
example :
    checkType 32 .nil (d := 0) [] nil0 (.quotIn .zero) qBoolEmpty =
      .error .typeMismatch := rfl

-- 8.5 `quotEq` with empty relation proof (`tt : Empty`) fails with `.typeMismatch`.
example :
    checkType 32 .nil (d := 0) [] nil0
      (.quotEq .true .false .tt .zero) qBoolEmpty = .error .typeMismatch := rfl

-- 8.6 `quotEq` asymmetric binder-order check:
--     `R(x, y) := if x then (if y then Empty else Unit) else Empty` relates `(true, false)` ONLY,
--     NOT `(false, true)`. Verifies `tsubst2` maps `a0 ↦ var 1` and `a1 ↦ var 0` without swapping.
private def asymRelTy : Ty 0 2 :=
  .el (.boolRec (.u .zero) (.var 1)
    (.boolRec (.u .zero) (.var 0) (.cEmpty .zero) (.cUnit .zero))
    (.cEmpty .zero))

example :
    checkType 64 .nil (d := 0) [] nil0
      (.quotEq .true .false .tt .zero) (.quot .bool asymRelTy) = .ok () := rfl

example :
    checkType 64 .nil (d := 0) [] nil0
      (.quotEq .false .true .tt .zero) (.quot .bool asymRelTy) = .error .typeMismatch := rfl

-- 8.7 `quotTrunc` with mismatched path endpoints fails with `.rightBoundaryMismatch`.
example :
    checkType 64 .nil (d := 0) [] nil0
      (.quotTrunc (.quotIn .true) (.quotIn .true) qPathTF qPathTF .zero .zero)
      qBoolUnit = .error .rightBoundaryMismatch := rfl

-- 8.8 `quotRec` with wrong `eq` obligation (wrong path endpoints) fails with `.leftBoundaryMismatch`.
example :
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
        (.ann (.quotIn .true) qBoolUnit)) = .error .leftBoundaryMismatch := rfl

-- 8.9 `quotRec` with wrong `tr` obligation fails with `.typeMismatch`.
example :
    inferType 64 .nil (d := 0) [] nil0
      (.quotRec .unit .tt (quotUnitEq .bool .empty) .tt
        (.ann (.quotIn .true) qBoolEmpty)) = .error .typeMismatch := rfl

-- 8.10 `coeQuot` with wrong base type fails with `.typeMismatch`.
example :
    inferType 32 .nil (d := 0) [] nil0
      (.coeQuot .bool .unit .zero .one .true) = .error .typeMismatch := rfl

-- 8.11 `cQuot` with ill-typed relation code fails with `.notUniverse`.
example :
    checkType 32 .nil (d := 0) [] nil0
      (.cQuot (.cBool .zero) .true) (.u .zero) = .error .notUniverse := rfl

end Feijoa.F6.Tests
