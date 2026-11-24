import Feijoa

/-!
# Fragment `F5` (`Susp A`) Kernel, Model, Completeness & Extraction Tests (`FeijoaTests.F5`)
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
  susp_empty_north_ne_south (S := .nil) trivial .nil

example : ¬ Feijoa.Rules.TmEq .nil (d := 0) [] nil0 s2Surf s2SurfRefl s2LoopTy :=
  susp_s1_surf_ne_refl (S := .nil) trivial .nil

example (p : Tm 0 0) :
    ¬ Feijoa.Rules.HasType .nil (d := 0) [] nil0 p (.pathP s2LoopTy s2Surf s2SurfRefl) :=
  susp_s1_surf_refl_path_empty (S := .nil) trivial .nil p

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
  (Sig.nil.snoc ⟨.pi (.susp .empty) .bool, .defDecl suspEmptyToBool⟩).snoc
    ⟨.bool, .defDecl (.app (.const 0) .north)⟩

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
  (Sig.nil.snoc ⟨.susp .bool, .defDecl .north⟩).snoc
    ⟨.nat, .defDecl (.suspRec .nat .zero .zero .zero (.const 0))⟩

private theorem canonSuspSig_canon : CanonSig canonSuspSig := by
  refine .snoc (.snoc .nil ?_) ?_
  · exact .defDecl (.susp .bool) .north
  · exact .defDecl .nat
      (.ofSynth rfl (.suspRec (.const (decl := ⟨.susp .bool, .defDecl .north⟩) rfl)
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

end Feijoa.F5.Tests
