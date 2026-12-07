import Feijoa.Kernel
import Feijoa.Extract.Residualize.EntryDefs
import Feijoa.Model

/-!
# Fragment `F5` (`Susp A` & `Trunc A`) Kernel, Model, Completeness & Extraction Tests (`FeijoaTests.F5`)
-/

namespace Feijoa.F5.Tests

open Feijoa.Syntax
open Feijoa.Kernel
open Feijoa.Model

private abbrev nil0 : Ctx 0 0 := .nil

/-! ## 1. `Susp Empty` & `Susp Bool` Core Typing and β-Reduction -/

-- `Susp Empty` poles check cleanly; `suspRec` maps `north ↦ true`, `south ↦ false`.
-- Note: without judgmental `Empty`-η, the meridian uses `papp (emptyRec (_. PathP (_. Bool) true false) a) i`,
-- whose `0`/`1` endpoints reduce judgmentally to `true`/`false` by `papp_zero`/`papp_one`.
private def suspEmptyToBool : Tm 0 0 :=
  .lam (.susp .empty)
    (.suspRec .bool .true .false
      (.papp (.emptyRec (.pathP .bool .true .false) (.var 0)) (.var 0))
      (.var 0))

private def boolToSuspEmpty : Tm 0 0 :=
  .lam .bool (.boolRec (.susp .empty) (.var 0) .north .south)

example : checkType 64 .nil (d := 0) [] nil0 suspEmptyToBool (.pi (.susp .empty) .bool) = .ok () := rfl
example : checkType 64 .nil (d := 0) [] nil0 boolToSuspEmpty (.pi .bool (.susp .empty)) = .ok () := rfl

example :
    convTm 64 .nil (d := 0) [] nil0
      (.app suspEmptyToBool .north) .true .bool = .ok true := rfl

example :
    convTm 64 .nil (d := 0) [] nil0
      (.app suspEmptyToBool .south) .false .bool = .ok true := rfl

example :
    convTm 64 .nil (d := 0) [] nil0
      (.app boolToSuspEmpty .true) .north (.susp .empty) = .ok true := rfl

example :
    convTm 64 .nil (d := 0) [] nil0
      (.app boolToSuspEmpty .false) .south (.susp .empty) = .ok true := rfl

-- `Susp Bool → S¹`: `north ↦ base`, `south ↦ base`, `merid true i ↦ loop i`, `merid false i ↦ base`.
private def suspBoolToS1 : Tm 0 0 :=
  .lam (.susp .bool)
    (.suspRec .s1 .base .base
      (.papp (.boolRec (.pathP .s1 .base .base) (.var 0) (.plam (.loop (.var 0))) (.plam .base)) (.var 0))
      (.var 0))

example : checkType 64 .nil (d := 0) [] nil0 suspBoolToS1 (.pi (.susp .bool) .s1) = .ok () := rfl

example :
    convTm 64 .nil (d := 0) [] nil0
      (.plam (.app suspBoolToS1.dshift (.merid .true (.var 0))))
      (.plam (.loop (.var 0)))
      (.pathP .s1 .base .base) = .ok true := rfl

example :
    convTm 64 .nil (d := 0) [] nil0
      (.plam (.app suspBoolToS1.dshift (.merid .false (.var 0))))
      (.plam .base)
      (.pathP .s1 .base .base) = .ok true := rfl

-- Meridian boundary equations (`merid a 0 ≡ north`, `merid a 1 ≡ south`).
example :
    convTm 64 .nil (d := 0) [] nil0
      (.merid .true .zero) .north (.susp .bool) = .ok true := rfl

example :
    convTm 64 .nil (d := 0) [] nil0
      (.merid .true .one) .south (.susp .bool) = .ok true := rfl

/-! ## 2. 2-Sphere (`S² := Susp S¹`) Surface Generator & Constructive `π₂(S²) ≠ 0` -/

example :
    checkType 64 .nil (d := 0) [] nil0 s2MeridBase (.pathP (.susp .s1) .north .south) = .ok () := rfl

example : checkType 64 .nil (d := 0) [] nil0 s2Surf s2LoopTy = .ok () := rfl
example : checkType 64 .nil (d := 0) [] nil0 s2SurfRefl s2LoopTy = .ok () := rfl

-- Semantic model separation theorems on empty assumption-free signature:
example : ¬ Feijoa.Rules.TmEq .nil (d := 0) [] nil0 .north .south (.susp .empty) :=
  susp_empty_north_ne_south (S := .nil) Feijoa.Rules.AssumptionFree.nil .nil

example : ¬ Feijoa.Rules.TmEq .nil (d := 0) [] nil0 s2Surf s2SurfRefl s2LoopTy :=
  susp_s1_surf_ne_refl (S := .nil) Feijoa.Rules.AssumptionFree.nil .nil

example (p : Tm 0 0) :
    ¬ Feijoa.Rules.HasType .nil (d := 0) [] nil0 p (.pathP s2LoopTy s2Surf s2SurfRefl) :=
  susp_s1_surf_refl_path_empty (S := .nil) Feijoa.Rules.AssumptionFree.nil .nil p

/-! ## 3. `coeSusp`, `com_susp`, `fhcom` & Tarski `cSusp` Codes -/

-- `coeSusp` computation on `north`, `south`, `merid`, and `r = r'`.
example :
    convTm 64 .nil (d := 0) [] nil0
      (.coeSusp .bool .zero .one .north) .north (.susp .bool) = .ok true := rfl

example :
    convTm 64 .nil (d := 0) [] nil0
      (.coeSusp .bool .zero .one .south) .south (.susp .bool) = .ok true := rfl

example :
    convTm 64 .nil (d := 0) [] nil0
      (.plam (.coeSusp .bool .zero .one (.merid .true (.var 0))))
      (.plam (.merid (Tm.coe .bool .zero .one .true) (.var 0)))
      (.pathP (.susp .bool) .north .south) = .ok true := rfl

example :
    checkType 64 .nil (d := 0) [] nil0
      (.lam (.susp .s1) (.coeSusp .s1 .zero .zero (.var 0)))
      (.pi (.susp .s1) (.susp .s1)) = .ok () := rfl

example :
    convTm 64 .nil (d := 0) [] nil0
      (.lam (.susp .s1) (.coeSusp .s1 .zero .zero (.var 0)))
      (.lam (.susp .s1) (.var 0))
      (.pi (.susp .s1) (.susp .s1)) = .ok true := rfl

-- `com (.susp A)` decomposes into `fhcom` via `coeSusp` and satisfies `com_refl` and `com_face`.
example :
    checkType 64 .nil (d := 0) [] nil0
      (.com (.susp .bool) .zero .one .ctop (.merid .true (.var 0)) .north)
      (.susp .bool) = .ok () := rfl

example :
    convTm 64 .nil (d := 0) [] nil0
      (.com (.susp .bool) .zero .one .ctop (.merid .true (.var 0)) .north)
      .south (.susp .bool) = .ok true := rfl

-- `suspRec` computes through `fhcom` on `Susp S1`.
example :
    checkType 64 .nil (d := 0) [] nil0
      (.suspRec .nat .zero .zero .zero
        (.fhcom (.susp .s1) .zero .one .cbot .abort .north))
      .nat = .ok () := rfl

example :
    convTm 64 .nil (d := 0) [] nil0
      (.suspRec .nat .zero .zero .zero
        (.fhcom (.susp .s1) .zero .one .cbot .abort .north))
      .zero .nat = .ok true := rfl

-- Tarski `cSusp` decoding and `lift` commutation.
example :
    checkType 64 .nil (d := 0) [] nil0 (.cSusp (.cS1 0)) (.u 0) = .ok () := rfl

example :
    convTy 64 .nil (d := 0) [] nil0 (.el (.cSusp (.cS1 0))) (.susp .s1) = .ok true := rfl

example :
    convTm 64 .nil (d := 0) [] nil0
      (.lift (.cSusp (.cBool 0))) (.cSusp (.cBool 1)) (.u 1) = .ok true := rfl

/-! ## 4. Closed `suspRec` Extraction to Canonical Ground Values -/

private def suspExtractSig : Sig :=
  (Sig.nil.snoc ⟨.pi (.susp .empty) .bool, .defDecl suspEmptyToBool, 0⟩).snoc
    ⟨.bool, .defDecl (.app (.const 0) .north), 0⟩

example : checkSig 64 suspExtractSig = .ok () := rfl

example :
    (match Feijoa.Extract.extractToIR 64 suspExtractSig 1 with
     | .ok prog =>
         match h : prog.sig with
         | ⟨[], .bool⟩ => (h ▸ prog.ir).eval () == true
         | _ => false
     | .error _ => false) = true := rfl

/-! ## 5. Annotated Completeness (`CanonSig`) with `Susp` -/

private def canonSuspSig : Sig :=
  (Sig.nil.snoc ⟨.susp .bool, .defDecl .north, 0⟩).snoc
    ⟨.nat, .defDecl (.suspRec .nat .zero .zero .zero (.const 0)), 0⟩

private theorem canonSuspSig_canon : CanonSig canonSuspSig := by
  refine .snoc (.snoc .nil ?_) ?_
  · exact .defDecl rfl rfl (.susp .bool) .north
  · exact .defDecl rfl rfl .nat
      (.ofSynth rfl (.suspRec (.const (decl := ⟨.susp .bool, .defDecl .north, 0⟩) rfl rfl)
        .nat (.ofSynth rfl .zero) (.ofSynth rfl .zero) (.ofSynth rfl .zero) rfl rfl))

example : ∃ fuel, checkSig fuel canonSuspSig = .ok () :=
  canonSig_complete canonSuspSig_canon

/-! ## 6. Negative Kernel Tests for `Susp` -/

-- Unannotated poles and meridians cannot synthesize their type.
example : inferType 32 .nil (d := 0) [] nil0 .north = .error .cannotInfer := rfl
example : inferType 32 .nil (d := 0) [] nil0 .south = .error .cannotInfer := rfl
example : inferType 32 .nil (d := 0) [] nil0 (.merid .true .zero) = .error .cannotInfer := rfl

-- Poles and meridians checked against a non-`Susp` expected type fail with `.notSusp`.
example : checkType 32 .nil (d := 0) [] nil0 .north .bool = .error .notSusp := rfl
example : checkType 32 .nil (d := 0) [] nil0 .south .nat = .error .notSusp := rfl
example : checkType 32 .nil (d := 0) [] nil0 (.merid .true .zero) .s1 = .error .notSusp := rfl

-- Meridian with ill-typed payload fails with `.typeMismatch`.
example :
    checkType 32 .nil (d := 0) [] nil0 (.merid .true .zero) (.susp .nat) = .error .typeMismatch := rfl

-- `suspRec` on a non-`Susp` scrutinee fails with `.notSusp`.
example :
    inferType 32 .nil (d := 0) [] nil0 (.suspRec .bool .true .false .true .base) = .error .notSusp := rfl

-- `suspRec` with mismatched 0-boundary fails with `.leftBoundaryMismatch`.
example :
    inferType 32 .nil (d := 0) [] nil0
      (.suspRec .bool .true .false .false (.ann .north (.susp .bool))) =
      .error .leftBoundaryMismatch := rfl

-- `suspRec` with mismatched 1-boundary fails with `.rightBoundaryMismatch`.
example :
    inferType 32 .nil (d := 0) [] nil0
      (.suspRec .bool .true .false .true (.ann .north (.susp .bool))) =
      .error .rightBoundaryMismatch := rfl

-- `coeSusp` with wrong base type fails with `.typeMismatch`.
example :
    inferType 32 .nil (d := 0) [] nil0
      (.coeSusp .bool .zero .one .true) = .error .typeMismatch := rfl

/-! ## 7. Propositional Truncation (`Trunc A`) Core Typing, β-Reduction & Propositional Proofs -/

-- `squash` boundary equalities (`squash x y 0 ≡ x`, `squash x y 1 ≡ y`) and `isProp (Trunc Bool)`.
private def isPropTruncBool : Tm 0 0 :=
  .lam (.trunc .bool)
    (.lam (.trunc .bool)
      (.plam (.squash (.var 1) (.var 0) (.var 0))))

example :
    checkType 64 .nil (d := 0) [] nil0 isPropTruncBool
      (.pi (.trunc .bool) (.pi (.trunc .bool) (.pathP (.trunc .bool) (.var 1) (.var 0)))) = .ok () := rfl

example :
    convTm 64 .nil (d := 0) [] nil0
      (.squash (.inTrunc .true) (.inTrunc .false) .zero) (.inTrunc .true) (.trunc .bool) = .ok true := rfl

example :
    convTm 64 .nil (d := 0) [] nil0
      (.squash (.inTrunc .true) (.inTrunc .false) .one) (.inTrunc .false) (.trunc .bool) = .ok true := rfl

-- `truncEmpty : Trunc Empty → Empty` (using `emptyRec` in the `sq` proof!).
private def truncEmptyToEmpty : Tm 0 0 :=
  .lam (.trunc .empty)
    (.truncRec .empty (.var 0)
      (.lam (.trunc .empty)
        (.lam (.trunc .empty)
          (.lam .empty
            (.lam .empty
              (.emptyRec (.pathP .empty (.var 2) (.var 1)) (.var 1))))))
      (.var 0))

example : checkType 64 .nil (d := 0) [] nil0 truncEmptyToEmpty (.pi (.trunc .empty) .empty) = .ok () := rfl

-- `truncMap : (Bool → Nat) → Trunc Bool → Trunc Nat`.
private def truncMapBoolNat : Tm 0 0 :=
  .lam (.pi .bool .nat)
    (.lam (.trunc .bool)
      (.truncRec (.trunc .nat) (.inTrunc (.app (.var 2) (.var 0)))
        (.lam (.trunc .bool)
          (.lam (.trunc .bool)
            (.lam (.trunc .nat)
              (.lam (.trunc .nat)
                (.plam (.squash (.var 1) (.var 0) (.var 0)))))))
        (.var 0)))

example :
    checkType 64 .nil (d := 0) [] nil0 truncMapBoolNat
      (.pi (.pi .bool .nat) (.pi (.trunc .bool) (.trunc .nat))) = .ok () := rfl

example :
    convTm 64 .nil (d := 0) [] nil0
      (.app (.app truncMapBoolNat (.lam .bool .zero)) (.inTrunc .true))
      (.inTrunc .zero) (.trunc .nat) = .ok true := rfl

-- `truncRec` computation on `squash x y i` produces `sq x y (rec x) (rec y) @ i`.
example :
    convTm 64 .nil (d := 0) [] nil0
      (.plam (.app (.app truncMapBoolNat.dshift (.lam .bool (.boolRec .nat (.var 0) .zero (.succ .zero))))
        (.squash (.inTrunc .true) (.inTrunc .false) (.var 0))))
      (.plam (.squash (.inTrunc .zero) (.inTrunc (.succ .zero)) (.var 0)))
      (.pathP (.trunc .nat) (.inTrunc .zero) (.inTrunc (.succ .zero))) = .ok true := rfl

-- `truncJoin : Trunc (Trunc Bool) → Trunc Bool`.
private def truncJoinBool : Tm 0 0 :=
  .lam (.trunc (.trunc .bool))
    (.truncRec (.trunc .bool) (.var 0)
      (.lam (.trunc (.trunc .bool))
        (.lam (.trunc (.trunc .bool))
          (.lam (.trunc .bool)
            (.lam (.trunc .bool)
              (.plam (.squash (.var 1) (.var 0) (.var 0)))))))
      (.var 0))

example :
    checkType 64 .nil (d := 0) [] nil0 truncJoinBool
      (.pi (.trunc (.trunc .bool)) (.trunc .bool)) = .ok () := rfl

example :
    convTm 64 .nil (d := 0) [] nil0
      (.app truncJoinBool (.inTrunc (.inTrunc .true)))
      (.inTrunc .true) (.trunc .bool) = .ok true := rfl

-- Constant `truncRec` into `Bool` (all points map to `true`, joined by `refl`).
private def truncUnitToBool : Tm 0 0 :=
  .lam (.trunc .unit)
    (.truncRec .bool .true
      (.lam (.trunc .unit)
        (.lam (.trunc .unit)
          (.lam .bool
            (.lam .bool
              (.boolRec (.pathP .bool (.var 2) (.var 1)) (.var 1)
                (.boolRec (.pathP .bool .true (.var 1)) (.var 0) (.plam .true) (.plam .true))
                (.plam .false))))))
      (.var 0))

-- Clean constant `truncRec` into `Unit` (which IS a proposition, so `sq` is trivial!).
private def truncBoolToUnit : Tm 0 0 :=
  .lam (.trunc .bool)
    (.truncRec .unit .tt
      (.lam (.trunc .bool)
        (.lam (.trunc .bool)
          (.lam .unit
            (.lam .unit
              (.plam .tt)))))
      (.var 0))

example : checkType 64 .nil (d := 0) [] nil0 truncBoolToUnit (.pi (.trunc .bool) .unit) = .ok () := rfl

example :
    convTm 64 .nil (d := 0) [] nil0
      (.app truncBoolToUnit (.inTrunc .true)) .tt .unit = .ok true := rfl

/-! ## 8. Semantic Soundness Theorems for `Trunc A` -/

example (t : Tm 0 0) : ¬ Feijoa.Rules.HasType .nil (d := 0) [] nil0 t (.trunc .empty) :=
  trunc_empty_empty (S := .nil) Feijoa.Rules.AssumptionFree.nil .nil t

example (f : Tm 0 0)
    (hf : Feijoa.Rules.HasType .nil (d := 0) [] nil0 f (.pi (.trunc .bool) .bool))
    (ht : Feijoa.Rules.TmEq .nil (d := 0) [] nil0 (.app f (.inTrunc .true)) .true .bool)
    (hfl : Feijoa.Rules.TmEq .nil (d := 0) [] nil0 (.app f (.inTrunc .false)) .false .bool) : False :=
  trunc_no_choice_bool (S := .nil) Feijoa.Rules.AssumptionFree.nil .nil f hf ht hfl

/-! ## 9. `coeTrunc`, `com_trunc`, `fhcom` & Tarski `cTrunc` Codes -/

example :
    convTm 64 .nil (d := 0) [] nil0
      (.coeTrunc .bool .zero .one (.inTrunc .true))
      (.inTrunc (Tm.coe .bool .zero .one .true)) (.trunc .bool) = .ok true := rfl

example :
    convTm 64 .nil (d := 0) [] nil0
      (.plam (.coeTrunc .bool .zero .one (.squash (.inTrunc .true) (.inTrunc .false) (.var 0))))
      (.plam (.squash (.inTrunc .true) (.inTrunc .false) (.var 0)))
      (.pathP (.trunc .bool) (.inTrunc .true) (.inTrunc .false)) = .ok true := rfl

example :
    convTm 64 .nil (d := 0) [] nil0
      (.lam (.trunc .bool) (.coeTrunc .bool .zero .zero (.var 0)))
      (.lam (.trunc .bool) (.var 0))
      (.pi (.trunc .bool) (.trunc .bool)) = .ok true := rfl

-- `com (.trunc A)` decomposes into `fhcom` via `coeTrunc` and satisfies `com_face`.
example :
    checkType 64 .nil (d := 0) [] nil0
      (.com (.trunc .bool) .zero .one .ctop (.squash (.inTrunc .true) (.inTrunc .false) (.var 0)) (.inTrunc .true))
      (.trunc .bool) = .ok () := rfl

example :
    convTm 64 .nil (d := 0) [] nil0
      (.com (.trunc .bool) .zero .one .ctop (.squash (.inTrunc .true) (.inTrunc .false) (.var 0)) (.inTrunc .true))
      (.inTrunc .false) (.trunc .bool) = .ok true := rfl

-- `truncRec` computes through `fhcom` on `Trunc Bool`.
private def truncConstUnitSq : Tm 0 0 :=
  .lam (.trunc .bool)
    (.lam (.trunc .bool)
      (.lam .unit (.lam .unit (.plam .tt))))

example :
    checkType 64 .nil (d := 0) [] nil0
      (.truncRec .unit .tt truncConstUnitSq
        (.fhcom (.trunc .bool) .zero .one .cbot .abort (.inTrunc .true)))
      .unit = .ok () := rfl

example :
    convTm 64 .nil (d := 0) [] nil0
      (.truncRec .unit .tt truncConstUnitSq
        (.fhcom (.trunc .bool) .zero .one .cbot .abort (.inTrunc .true)))
      .tt .unit = .ok true := rfl

-- Tarski `cTrunc` decoding and `lift` commutation.
example :
    checkType 64 .nil (d := 0) [] nil0 (.cTrunc (.cBool 0)) (.u 0) = .ok () := rfl

example :
    convTy 64 .nil (d := 0) [] nil0 (.el (.cTrunc (.cBool 0))) (.trunc .bool) = .ok true := rfl

example :
    convTm 64 .nil (d := 0) [] nil0
      (.lift (.cTrunc (.cBool 0))) (.cTrunc (.cBool 1)) (.u 1) = .ok true := rfl

/-! ## 10. Closed `truncRec` Extraction & Annotated Completeness (`CanonSig`) -/

-- Erased `Trunc` payload reduces away during extraction: `truncBoolToUnit (inTrunc true) ↦ tt`.
private def truncExtractSig : Sig :=
  (Sig.nil.snoc ⟨.pi (.trunc .bool) .unit, .defDecl truncBoolToUnit, 0⟩).snoc
    ⟨.unit, .defDecl (.app (.const 0) (.inTrunc .true)), 0⟩

example : checkSig 64 truncExtractSig = .ok () := rfl

example :
    (match Feijoa.Extract.extractToIR 64 truncExtractSig 1 with
     | .ok prog =>
         match h : prog.sig with
         | ⟨[], .unit⟩ => (h ▸ prog.ir).eval () == ()
         | _ => false
     | .error _ => false) = true := rfl

-- Annotated completeness (`CanonSig`) with `Trunc` (`inTrunc`, `squash`, `truncRec`).
private def canonTruncSig : Sig :=
  ((Sig.nil.snoc ⟨.trunc .bool, .defDecl (.inTrunc .true), 0⟩).snoc
    ⟨.pi (.trunc .empty) .empty, .defDecl truncEmptyToEmpty, 0⟩).snoc
    ⟨.trunc .bool, .defDecl (.squash (.const 0) (.const 0) .zero), 0⟩

private theorem canonTruncSig_canon : CanonSig canonTruncSig := by
  refine .snoc (.snoc (.snoc .nil ?_) ?_) ?_
  · exact .defDecl rfl rfl (.trunc .bool) (.inTrunc (.ofSynth rfl .true))
  · refine .defDecl rfl rfl (.pi (.trunc .empty) .empty) (.lam (.trunc .empty) (.ofSynth rfl ?_))
    refine .truncRec (.var 0) .empty (.ofSynth rfl (.var 0)) ?_
    refine .lam (.trunc .empty) (.lam (.trunc .empty) (.lam .empty (.lam .empty ?_)))
    exact .ofSynth rfl (.emptyRec (.pathP .empty (.ofSynth rfl (.var 2)) (.ofSynth rfl (.var 1)))
      (.ofSynth rfl (.var 1)))
  · exact .defDecl rfl rfl (.trunc .bool)
      (.squash .zero (.ofSynth rfl (.const (decl := ⟨.trunc .bool, .defDecl (.inTrunc .true), 0⟩) rfl rfl))
                     (.ofSynth rfl (.const (decl := ⟨.trunc .bool, .defDecl (.inTrunc .true), 0⟩) rfl rfl)))

example : ∃ fuel, checkSig fuel canonTruncSig = .ok () :=
  canonSig_complete canonTruncSig_canon

/-! ## 11. Negative Kernel Tests for `Trunc` -/

-- Unannotated `inTrunc` and `squash` cannot synthesize their type.
example : inferType 32 .nil (d := 0) [] nil0 (.inTrunc .true) = .error .cannotInfer := rfl
example : inferType 32 .nil (d := 0) [] nil0 (.squash (.inTrunc .true) (.inTrunc .false) .zero) = .error .cannotInfer := rfl

-- `inTrunc` and `squash` checked against a non-`Trunc` expected type fail with `.notTrunc`.
example : checkType 32 .nil (d := 0) [] nil0 (.inTrunc .true) .bool = .error .notTrunc := rfl
example : checkType 32 .nil (d := 0) [] nil0 (.squash (.inTrunc .true) (.inTrunc .false) .zero) .bool = .error .notTrunc := rfl

-- `inTrunc` with ill-typed payload fails with `.typeMismatch`.
example : checkType 32 .nil (d := 0) [] nil0 (.inTrunc .true) (.trunc .nat) = .error .typeMismatch := rfl

-- `truncRec` on a non-`Trunc` scrutinee fails with `.notTrunc`.
example :
    inferType 32 .nil (d := 0) [] nil0
      (.truncRec .unit .tt truncConstUnitSq .true) = .error .notTrunc := rfl

-- `truncRec` with ill-typed `sq` (trying to extract `Bool` without a proof that `Bool` is a prop) fails.
example :
    checkType 64 .nil (d := 0) [] nil0 truncUnitToBool (.pi (.trunc .unit) .bool) = .error .rightBoundaryMismatch := rfl

-- `coeTrunc` with wrong base type fails with `.typeMismatch`.
example :
    inferType 32 .nil (d := 0) [] nil0
      (.coeTrunc .bool .zero .one .true) = .error .typeMismatch := rfl

/-! ## 12. `F5b` Declaration-Level Universe Polymorphism (`Lvl`, Polymorphic `Decl`, Heterogeneous `cPi`/`cSum`/`cSigma`, Extraction) -/

-- 1. Universe level algebra deciders (`leDec`, `eqDec`, `ltDec`) on open level variables.
example : Lvl.eqDec (.lmax (.lvar 0) (.lvar 1)) (.lmax (.lvar 1) (.lvar 0)) = true := rfl
example : Lvl.eqDec (.lmax (.lvar 0) (.succ (.lvar 0))) (.succ (.lvar 0)) = true := rfl
example : Lvl.eqDec (.lmax (.lvar 0) .zero) (.lvar 0) = true := rfl
example : Lvl.ltDec (.lvar 0) (.succ (.lvar 0)) = true := rfl
example : Lvl.ltDec (.lvar 0) (.lvar 0) = false := rfl
example : Lvl.eqDec (.lvar 0) (.lvar 1) = false := rfl

-- 2. Universe conversion respects `Lvl.Eqv` (`U (max u v) ≡ U (max v u)`).
example :
    convTy 16 .nil (d := 0) [] nil0
      (.u (.lmax (.lvar 0) (.lvar 1))) (.u (.lmax (.lvar 1) (.lvar 0))) = .ok true := rfl

-- 3. Heterogeneous `cSum`/`cPi`/`cSigma` infer `U (lmax l1 l2)` and preserve `El` decoding & `lift`.
example :
    checkType 16 .nil (d := 0) [] nil0 (.cSum (.cBool 0) (.cNat 1)) (.u 1) = .ok () := rfl
example :
    checkType 16 .nil (d := 0) [] nil0 (.cPi (.cU 1 0) (.var 0)) (.u 1) = .ok () := rfl
example :
    checkType 16 .nil (d := 0) [] nil0 (.cSigma (.cBool 0) (.cNat 1)) (.u 1) = .ok () := rfl
example :
    checkType 16 .nil (d := 0) [] nil0 (.cU (.succ (.lvar 0)) (.lvar 0)) (.u (.succ (.lvar 0))) = .ok () := rfl

-- 4. Semantic `universe_level_disjoint` holds on open level variables via constructive counterexample!
example : ¬ Feijoa.Rules.TyEq .nil (d := 0) [] nil0 (.u (.lvar 0)) (.u (.succ (.lvar 0))) :=
  universe_level_disjoint (S := .nil) Feijoa.Rules.AssumptionFree.nil .nil (fun h => by have := h (fun _ => 0); cases this)

example : ¬ Feijoa.Rules.TyEq .nil (d := 0) [] nil0 (.u (.lvar 0)) (.u (.lvar 1)) :=
  universe_level_disjoint (S := .nil) Feijoa.Rules.AssumptionFree.nil .nil (fun h => by
    have := h (fun i => if i = 0 then 0 else 1); cases this)

-- 5. Polymorphic `polyId.{u}` and `polyConst.{u, v}` instantiated at levels `0`, `1`, and `max u v`,
--    plus certified Stage 1 extraction through polymorphic helpers and rejection of polymorphic entries!
private def polySig : Sig :=
  -- #0: polyId.{u} : Π (A : U u). El A → El A
  let s0 := Sig.nil.snoc
    ⟨.pi (.u (.lvar 0)) (.pi (.el (.var 0)) (.el (.var 1))),
     .defDecl (.lam (.u (.lvar 0)) (.lam (.el (.var 0)) (.var 0))),
     1⟩
  -- #1: polyConst.{u, v} : Π (A : U u). Π (B : U v). El A → El B → El A
  let s1 := s0.snoc
    ⟨.pi (.u (.lvar 0)) (.pi (.u (.lvar 1)) (.pi (.el (.var 1)) (.pi (.el (.var 1)) (.el (.var 3))))),
     .defDecl (.lam (.u (.lvar 0)) (.lam (.u (.lvar 1)) (.lam (.el (.var 1)) (.lam (.el (.var 1)) (.var 1))))),
     2⟩
  -- #2: usePolyAt0And1 : Nat → Nat := fun n => polyConst.{0, 1} (cNat 0) (cU 1 0) (polyId.{0} (cNat 0) (succ n)) (cBool 0)
  let s2 := s1.snoc
    ⟨.pi .nat .nat,
     .defDecl (.lam .nat
       (.app (.app (.app (.app (.const 1 [0, 1]) (.cNat 0)) (.cU 1 0))
         (.app (.app (.const 0 [0]) (.cNat 0)) (.succ (.var 0)))) (.cBool 0))),
     0⟩
  -- #3: polyIdAt1 : U 0 := polyId.{1} (cU 1 0) (cNat 0)
  s2.snoc
    ⟨.u 0,
     .defDecl (.app (.app (.const 0 [1]) (.cU 1 0)) (.cNat 0)),
     0⟩

example : checkSig 32 polySig = .ok () := rfl

example :
    convTm 32 polySig (d := 0) [] nil0
      (.app (.const 2 []) (.succ .zero)) (.succ (.succ .zero)) .nat = .ok true := rfl

example :
    convTm 32 polySig (d := 0) [] nil0
      (.const 3 []) (.cNat 0) (.u 0) = .ok true := rfl

-- Certified extraction through polymorphic helpers `polyId.{0}` and `polyConst.{0, 1}` computes `n + 1`!
example :
    (match Feijoa.Extract.extractToIR 64 polySig 2 with
     | .ok prog =>
         match h : prog.sig with
         | ⟨[.nat], .nat⟩ =>
             let f : Nat → Nat := (h ▸ prog.ir).eval ()
             f 0 == 1 && f 41 == 42
         | _ => false
     | .error _ => false) = true := rfl

-- Certified extraction through library-defined polymorphic `Lift.{u, v}` (`liftOut.{0, 1} (cNat 0) (liftIn.{0, 1} (cNat 0) n)`)
-- exercises the `.app` whnf-monomorphization fallback when a polymorphic helper's uninstantiated return type is `El A`.
private def polyLiftSig : Sig :=
  -- #0: Lift.{u, v} : Π (A : U u). U (max u v) := fun A => cSigma (_ : A) * cUnit v
  let s0 := Sig.nil.snoc
    ⟨.pi (.u (.lvar 0)) (.u (.lmax (.lvar 0) (.lvar 1))),
     .defDecl (.lam (.u (.lvar 0)) (.cSigma (.var 0) (.cUnit (.lvar 1)))),
     2⟩
  -- #1: liftIn.{u, v} : Π (A : U u). El A → El (Lift.{u, v} A) := fun A x => (x, tt)
  let s1 := s0.snoc
    ⟨.pi (.u (.lvar 0)) (.pi (.el (.var 0)) (.el (.app (.const 0 [.lvar 0, .lvar 1]) (.var 1)))),
     .defDecl (.lam (.u (.lvar 0)) (.lam (.el (.var 0)) (.pair (.var 0) .tt))),
     2⟩
  -- #2: liftOut.{u, v} : Π (A : U u). El (Lift.{u, v} A) → El A := fun A p => fst p
  let s2 := s1.snoc
    ⟨.pi (.u (.lvar 0)) (.pi (.el (.app (.const 0 [.lvar 0, .lvar 1]) (.var 0))) (.el (.var 1))),
     .defDecl (.lam (.u (.lvar 0)) (.lam (.el (.app (.const 0 [.lvar 0, .lvar 1]) (.var 0))) (.fst (.var 0)))),
     2⟩
  -- #3: liftRoundTripNat : Nat → Nat := fun n => liftOut.{0, 1} (cNat 0) (liftIn.{0, 1} (cNat 0) n)
  s2.snoc
    ⟨.pi .nat .nat,
     .defDecl (.lam .nat
       (.app (.app (.const 2 [0, 1]) (.cNat 0))
         (.app (.app (.const 1 [0, 1]) (.cNat 0)) (.var 0)))),
     0⟩

example : checkSig 32 polyLiftSig = .ok () := rfl

example :
    (match Feijoa.Extract.extractToIR 64 polyLiftSig 3 with
     | .ok prog =>
         match h : prog.sig with
         | ⟨[.nat], .nat⟩ =>
             let f : Nat → Nat := (h ▸ prog.ir).eval ()
             f 0 == 0 && f 42 == 42
         | _ => false
     | .error _ => false) = true := rfl

-- Extracting a polymorphic declaration (`levelParams > 0`) is rejected with `.nonDataExportType`.
example :
    Feijoa.Extract.extractToIR 64 polySig 0 = .error .nonDataExportType := rfl

-- Polymorphic `CanonSig` completeness (`CanonDecl` with `levelParams = 1` and `CanonSynth.const` with `[0]`).
private def canonPolySig : Sig :=
  (Sig.nil.snoc
    ⟨.pi (.u (.lvar 0)) (.pi (.el (.var 0)) (.el (.var 1))),
     .defDecl (.lam (.u (.lvar 0)) (.lam (.el (.var 0)) (.var 0))),
     1⟩).snoc
    ⟨.pi (.el (.cNat 0)) (.el (.cNat 0)), .defDecl (.app (.const 0 [0]) (.cNat 0)), 0⟩

private theorem canonPolySig_canon : CanonSig canonPolySig := by
  refine .snoc (.snoc .nil ?_) ?_
  · exact .defDecl rfl rfl
      (.pi (.u (.lvar 0)) (.pi (.el (.var 0)) (.el (.var 1))))
      (.lam (.u (.lvar 0)) (.lam (.el (.var 0)) (.ofSynth rfl (.var 0))))
  · refine .defDecl rfl rfl (.pi (.el (.cNat 0)) (.el (.cNat 0))) (.ofSynth rfl ?_)
    refine .app (A := .u 0) (B := .pi (.el (.var 0)) (.el (.var 1))) ?_ (.ofSynth rfl (.cNat 0))
    exact .const (decl := ⟨.pi (.u (.lvar 0)) (.pi (.el (.var 0)) (.el (.var 1))),
      .defDecl (.lam (.u (.lvar 0)) (.lam (.el (.var 0)) (.var 0))), 1⟩) rfl rfl

example : ∃ fuel, checkSig fuel canonPolySig = .ok () :=
  canonSig_complete canonPolySig_canon

/-! ## 13. `F5c` Swan's Identity Type (`Id A a₀ a₁`, Strict Judgmental `J`, `coeId`, `cId`, `¬ UIP`, Extraction) -/

-- 1. `reflId` typing across discrete, HIT, and universe types.
example : checkType 32 .nil (d := 0) [] nil0 (.reflId .true) (.id .bool .true .true) = .ok () := rfl
example : checkType 32 .nil (d := 0) [] nil0 (.reflId .zero) (.id .nat .zero .zero) = .ok () := rfl
example : checkType 32 .nil (d := 0) [] nil0 (.reflId .base) (.id .s1 .base .base) = .ok () := rfl
example : checkType 32 .nil (d := 0) [] nil0 (.reflId (.cBool 0)) (.id (.u 0) (.cBool 0) (.cBool 0)) = .ok () := rfl

-- 2. Strict judgmental `J` β-reduction (`idRec A a0 C d (reflId a0) ≡ d`) by kernel `rfl`
--    on open variables and non-regular motives (`S1`, `Susp Bool`, `Trunc Bool`, `U 0`).
example :
    convTm 64 .nil (d := 0) [] (.snoc nil0 .bool)
      (.idRec .bool (.var 0) .bool (.var 2) (.reflId (.var 0)))
      (.var 0) .bool = .ok true := rfl

example :
    convTm 64 .nil (d := 0) [] (.snoc nil0 .nat)
      (.idRec .nat (.var 0) .nat (.succ (.var 2)) (.reflId (.var 0)))
      (.succ (.var 0)) .nat = .ok true := rfl

-- Non-regular motive `S1` (open variable `x : S1`, proves strict `J` β without regularity!).
example :
    convTm 64 .nil (d := 0) [] (.snoc nil0 .s1)
      (.idRec .s1 (.var 0) .s1 (.var 2) (.reflId (.var 0)))
      (.var 0) .s1 = .ok true := rfl

-- Non-regular motive `Susp Bool` (open variable `x : Susp Bool`).
example :
    convTm 64 .nil (d := 0) [] (.snoc nil0 (.susp .bool))
      (.idRec (.susp .bool) (.var 0) (.susp .bool) (.var 2) (.reflId (.var 0)))
      (.var 0) (.susp .bool) = .ok true := rfl

-- Non-regular motive `Trunc Bool` (open variable `x : Trunc Bool`).
example :
    convTm 64 .nil (d := 0) [] (.snoc nil0 (.trunc .bool))
      (.idRec (.trunc .bool) (.var 0) (.trunc .bool) (.var 2) (.reflId (.var 0)))
      (.var 0) (.trunc .bool) = .ok true := rfl

-- Non-regular motive `U 0` (open code `a : U 0`)!
example :
    convTm 64 .nil (d := 0) [] (.snoc nil0 (.u 0))
      (.idRec (.u 0) (.var 0) (.u 0) (.var 2) (.reflId (.var 0)))
      (.var 0) (.u 0) = .ok true := rfl

-- 3. `pathToId` and `idToPath` (round-trip endpoint check + judgmental `idToPath (reflId a) ≡ plam a`).
private def pathToIdBool : Tm 0 0 :=
  .lam .bool (.lam .bool (.lam (.pathP .bool (.var 1) (.var 0)) (.idIn .cbot (.var 0))))

private def idToPathBool : Tm 0 0 :=
  .lam .bool (.lam .bool (.lam (.id .bool (.var 1) (.var 0))
    (.idRec .bool (.var 2) (.pathP .bool (.var 4) (.var 1)) (.plam (.var 2)) (.var 0))))

example :
    checkType 64 .nil (d := 0) [] nil0 pathToIdBool
      (.pi .bool (.pi .bool (.pi (.pathP .bool (.var 1) (.var 0)) (.id .bool (.var 2) (.var 1))))) = .ok () := rfl

example :
    checkType 64 .nil (d := 0) [] nil0 idToPathBool
      (.pi .bool (.pi .bool (.pi (.id .bool (.var 1) (.var 0)) (.pathP .bool (.var 2) (.var 1))))) = .ok () := rfl

example :
    convTm 64 .nil (d := 0) [] nil0
      (.app (.app (.app idToPathBool .true) .true) (.reflId .true))
      (.plam .true) (.pathP .bool .true .true) = .ok true := rfl

-- 4. `coeId`, `com (.id ...)`, and `idRec` on `fhcom (.id ...)`.
example :
    convTm 64 .nil (d := 0) [] nil0
      (.lam (.id .s1 .base .base) (.coeId .s1 .base .base .zero .zero (.var 0)))
      (.lam (.id .s1 .base .base) (.var 0))
      (.pi (.id .s1 .base .base) (.id .s1 .base .base)) = .ok true := rfl

example :
    checkType 64 .nil (d := 0) [] nil0
      (.coeId .s1 .base .base .zero .one (.idIn .cbot (.plam (.loop (.var 0)))))
      (.id .s1 .base .base) = .ok () := rfl

example :
    checkType 64 .nil (d := 0) [] nil0
      (.com (.id .s1 .base .base) .zero .one .ctop (.reflId .base) (.reflId .base))
      (.id .s1 .base .base) = .ok () := rfl

example :
    convTm 64 .nil (d := 0) [] nil0
      (.com (.id .s1 .base .base) .zero .one .ctop (.reflId .base) (.reflId .base))
      (.reflId .base) (.id .s1 .base .base) = .ok true := rfl

example :
    checkType 64 .nil (d := 0) [] nil0
      (.idRec .s1 .base .nat .zero (.fhcom (.id .s1 .base .base) .zero .one .cbot .abort (.reflId .base)))
      .nat = .ok () := rfl

example :
    convTm 64 .nil (d := 0) [] nil0
      (.idRec .s1 .base .nat .zero (.fhcom (.id .s1 .base .base) .zero .one .cbot .abort (.reflId .base)))
      .zero .nat = .ok true := rfl

-- 5. Tarski `cId` decoding and `lift` commutation.
example :
    checkType 64 .nil (d := 0) [] nil0 (.cId (.cS1 0) .base .base) (.u 0) = .ok () := rfl

example :
    convTy 64 .nil (d := 0) [] nil0 (.el (.cId (.cS1 0) .base .base)) (.id .s1 .base .base) = .ok true := rfl

example :
    convTm 64 .nil (d := 0) [] nil0
      (.lift (.cId (.cS1 0) .base .base)) (.cId (.cS1 1) .base .base) (.u 1) = .ok true := rfl

-- 6. Semantic model soundness theorems: `id_bool_disjoint` and failure of UIP `id_s1_not_uip`.
example (p : Tm 0 0) :
    ¬ Feijoa.Rules.HasType .nil (d := 0) [] nil0 p (.id .bool .true .false) :=
  id_bool_disjoint (S := .nil) Feijoa.Rules.AssumptionFree.nil .nil p

example (q : Tm 0 0) :
    ¬ Feijoa.Rules.HasType .nil (d := 0) [] nil0 q
      (.id (.id .s1 .base .base) (.idIn .cbot (.plam (.loop (.var 0)))) (.reflId .base)) :=
  id_s1_not_uip (S := .nil) Feijoa.Rules.AssumptionFree.nil .nil q

-- 7. Negative kernel tests for `Id` (`cannotInfer`, `notId`, `badIdConstant`, `typeMismatch`).
example : inferType 32 .nil (d := 0) [] nil0 (.reflId .true) = .error .cannotInfer := rfl
example : checkType 32 .nil (d := 0) [] nil0 (.reflId .true) .bool = .error .notId := rfl
example :
    inferType 32 .nil (d := 0) [] nil0
      (.idRec .bool .true .nat .zero .true) = .error .notId := rfl
example :
    checkType 32 .nil (d := 0) [] nil0
      (.idIn .ctop (.plam (.loop (.var 0)))) (.id .s1 .base .base) = .error .badIdConstant := rfl
example :
    inferType 32 .nil (d := 0) [] nil0
      (.coeId .bool .true .true .zero .one .true) = .error .typeMismatch := rfl

-- 8. Certified Stage 1 extraction: erased `Id` proof argument + strict `idRec` reduction on `reflId`
--    and non-refl `idIn cbot` transport!
private def idExtractSig : Sig :=
  -- #0: useIdProof : Π (n : Nat). Id Nat n n → Nat := fun n p => idRec Nat n (_. _. Nat) (succ n) p
  let s0 := Sig.nil.snoc
    ⟨.pi .nat (.pi (.id .nat (.var 0) (.var 0)) .nat),
     .defDecl (.lam .nat (.lam (.id .nat (.var 0) (.var 0))
       (.idRec .nat (.var 1) .nat (.succ (.var 3)) (.var 0)))),
     0⟩
  -- #1: certIdRefl : Nat → Nat := fun n => useIdProof n (reflId n)
  let s1 := s0.snoc
    ⟨.pi .nat .nat,
     .defDecl (.lam .nat (.app (.app (.const 0 []) (.var 0)) (.reflId (.var 0)))),
     0⟩
  -- #2: certIdPath : Nat → Nat := fun n => useIdProof n (idIn cbot (plam n))
  s1.snoc
    ⟨.pi .nat .nat,
     .defDecl (.lam .nat (.app (.app (.const 0 []) (.var 0)) (.idIn .cbot (.plam (.var 0))))),
     0⟩

example : checkSig 64 idExtractSig = .ok () := rfl

example :
    (match Feijoa.Extract.extractToIR 64 idExtractSig 1 with
     | .ok prog =>
         match h : prog.sig with
         | ⟨[.nat], .nat⟩ =>
             let f : Nat → Nat := (h ▸ prog.ir).eval ()
             f 0 == 1 && f 41 == 42
         | _ => false
     | .error _ => false) = true := rfl

example :
    (match Feijoa.Extract.extractToIR 64 idExtractSig 2 with
     | .ok prog =>
         match h : prog.sig with
         | ⟨[.nat], .nat⟩ =>
             let f : Nat → Nat := (h ▸ prog.ir).eval ()
             f 0 == 1 && f 41 == 42
         | _ => false
     | .error _ => false) = true := rfl

-- 9. Annotated completeness (`CanonSig`) with `Id` (`idIn`, `idRec`, `cId`).
private def canonIdSig : Sig :=
  (((Sig.nil.snoc ⟨.pi (.u 0) (.pi (.el (.var 0)) (.u 0)),
      .defDecl (.lam (.u 0) (.lam (.el (.var 0)) (.cId (.var 1) (.var 0) (.var 0)))), 0⟩).snoc
    ⟨.id .s1 .base .base, .defDecl (.reflId .base), 0⟩).snoc
    ⟨.id .s1 .base .base, .defDecl (.idIn .cbot (.plam .base)), 0⟩).snoc
    ⟨.nat, .defDecl (.idRec .s1 .base .nat .zero (.const 1 [])), 0⟩

private theorem canonIdSig_canon : CanonSig canonIdSig := by
  refine .snoc (.snoc (.snoc (.snoc .nil ?_) ?_) ?_) ?_
  · exact .defDecl rfl rfl (.pi (.u 0) (.pi (.el (.var 0)) (.u 0)))
      (.lam (.u 0) (.lam (.el (.var 0))
        (.ofSynth rfl (.cId (.var 1) (.ofSynth rfl (.var 0)) (.ofSynth rfl (.var 0))))))
  · exact .defDecl rfl rfl (.id .s1 (.ofSynth rfl .base) (.ofSynth rfl .base))
      (.idInConst (.ofSynth rfl .base) rfl)
  · exact .defDecl rfl rfl (.id .s1 (.ofSynth rfl .base) (.ofSynth rfl .base))
      (.idInBot (.plam (.ofSynth rfl .base)))
  · exact .defDecl rfl rfl .nat
      (.ofSynth rfl (.idRec .s1 (.ofSynth rfl .base) .nat (.ofSynth rfl .zero)
        (.const (decl := ⟨.id .s1 .base .base, .defDecl (.reflId .base), 0⟩) rfl rfl)))

example : ∃ fuel, checkSig fuel canonIdSig = .ok () :=
  canonSig_complete canonIdSig_canon

end Feijoa.F5.Tests
