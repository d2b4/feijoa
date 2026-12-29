import Feijoa.Kernel
import FeijoaTests.CoreText
import Feijoa.Extract.Residualize.EntryDefs
import Feijoa.Model

/-! ## Fragment `F4` (`M4.1`) Tests: Built-in Polymorphic `List A` (Core, Kernel & Model) -/

-- The guards below compare the annotations of `unglue` and `glueTm` after evaluation (`GlueCmp`).
attribute [local instance] Feijoa.Kernel.GlueCmp.evaluated

namespace Feijoa.List.Tests

open Feijoa.Syntax
open Feijoa.Kernel

private abbrev nil0 : Ctx 0 0 := .nil

-- 1. Type formation, universe code `cList`, `El` decoding, and `lift` commutation
#guard checkTyWf 16 .nil [] nil0 (.list .nat) = .ok ()
#guard checkTyWf 16 .nil [] nil0 (.list (.list .bool)) = .ok ()
#guard checkType 16 .nil [] nil0 (.cList (.cNat 0)) (.u 0) = .ok ()
#guard convTy 16 .nil [] nil0 (.el (.cList (.cNat 0))) (.list .nat) = .ok true
#guard
    convTm 16 .nil [] nil0 (.lift (.cList (.cNat 0))) (.cList (.cNat 1)) (.u 1) = .ok true

-- 2. Checking-mode `nil` / `cons` and `listRec` beta reductions
#guard checkType 16 .nil [] nil0 .nil (.list .nat) = .ok ()
#guard
    checkType 16 .nil [] nil0 (.cons .zero (.cons (.succ .zero) .nil)) (.list .nat) = .ok ()

private def lengthDecl : Decl :=
  { ty := .pi (.list .nat) .nat
    kind := .defDecl (.lam (.list .nat) (.listRec .nat .zero (.succ (.var 0)) (.var 0))) }

private def appendDecl : Decl :=
  { ty := .pi (.list .nat) (.pi (.list .nat) (.list .nat))
    kind := .defDecl
      (.lam (.list .nat)
        (.lam (.list .nat)
          (.listRec (.list .nat) (.var 0) (.cons (.var 2) (.var 0)) (.var 1)))) }

-- Dependent cubical path induction over `List Nat`: `∀ xs, Path (List Nat) (append xs nil) xs`.
private def appendNilRightDecl : Decl :=
  let motive : Ty 0 1 := .pathP (.list .nat) (.app (.app (.const 1) (.var 0)) .nil) (.var 0)
  let motive2 : Ty 0 2 := .pathP (.list .nat) (.app (.app (.const 1) (.var 0)) .nil) (.var 0)
  let nilPf : Tm 0 1 := .plam .nil
  let consPf : Tm 0 4 := .plam (.cons (.var 2) (.papp (.var 0) (.var 0)))
  { ty := .pi (.list .nat) motive
    kind := .defDecl (.lam (.list .nat) (.listRec motive2 nilPf consPf (.var 0))) }

private def listSig : Sig :=
  Sig.nil
    |> (·.snoc lengthDecl)
    |> (·.snoc appendDecl)
    |> (·.snoc appendNilRightDecl)

#guard checkSig 64 listSig = .ok ()

-- Kernel-checked witness (#54): `checkSig` accepts a signature, and `checkSig_sound` turns that
-- verdict into `Rules.SigWf`.
private theorem listSig_wf : Rules.SigWf listSig :=
  checkSig_sound 64 (by rfl)

#guard
    convTm 32 listSig [] nil0 (.app (.const 0) .nil) .zero .nat = .ok true

#guard
    let xs : Tm 0 0 := .cons .zero (.cons (.succ .zero) .nil)
    convTm 32 listSig [] nil0 (.app (.const 0) xs) (.succ (.succ .zero)) .nat = .ok true

#guard
    let xs : Tm 0 0 := .cons .zero .nil
    let ys : Tm 0 0 := .cons (.succ .zero) (.cons (.succ (.succ .zero)) .nil)
    let expected : Tm 0 0 := .cons .zero (.cons (.succ .zero) (.cons (.succ (.succ .zero)) .nil))
    convTm 32 listSig [] nil0 (.app (.app (.const 1) xs) ys) expected (.list .nat) = .ok true

-- 3. Open `com` and `fhcom` constructor computation on `List`
#guard
    let φ : Cof 1 := .ceq (.var 0) .zero
    convTm 32 .nil [] (.nil : Ctx 1 0)
      (.com (.list .nat) .zero .one φ .nil .nil) .nil (.list .nat) = .ok true

#guard
    let φ : Cof 1 := .ceq (.var 0) .zero
    convTm 32 .nil [] (.nil : Ctx 1 0)
      (.com (.list .nat) .zero .one φ (.cons .zero .nil) (.cons .zero .nil))
      (.cons .zero .nil) (.list .nat) = .ok true

#guard
    let φ : Cof 1 := .ceq (.var 0) .zero
    convTm 32 .nil [] (.nil : Ctx 1 0)
      (.fhcom (.list .nat) .zero .one φ .nil .nil) .nil (.list .nat) = .ok true

#guard
    let φ : Cof 1 := .ceq (.var 0) .zero
    convTm 32 .nil [] (.nil : Ctx 1 0)
      (.fhcom (.list .nat) .zero .one φ (.cons .zero .nil) (.cons .zero .nil))
      (.cons .zero .nil) (.list .nat) = .ok true

-- 4. Semantic model corollaries: adequacy and constructor disjointness for `List`
example :
    ¬ Rules.TmEq .nil (d := 0) [] nil0 .nil (.cons .zero .nil) (.list .nat) :=
  Feijoa.Model.list_nil_cons_disjoint (S := .nil) Rules.AssumptionFree.nil .nil

example :
    ∃ xs : List Nat, Feijoa.Model.EvalListNat listSig
      (.app (.app (.const 1) (.cons .zero .nil)) (.cons (.succ .zero) .nil)) xs :=
  Feijoa.Model.adequacy_list
    (by simp [listSig, lengthDecl, appendDecl, appendNilRightDecl])
    listSig_wf
    (checkType_sound listSig_wf 32 .nil (.list (.nat .nil)) (by rfl))

private theorem listSig_af : Feijoa.Rules.AssumptionFree listSig := by
  simp [listSig, lengthDecl, appendDecl, appendNilRightDecl]

-- The model's consistency corollaries, applied to the kernel-checked `listSig_wf` (#54).
example (t : Tm 0 0) : ¬ Feijoa.Rules.HasType listSig [] nil0 t .empty :=
  Feijoa.Model.consistency listSig_af listSig_wf t

example : ¬ Feijoa.Rules.TyEq listSig (d := 0) [] nil0 (.u 0) (.u 1) :=
  Feijoa.Model.universe_level_disjoint listSig_af listSig_wf (fun h => by cases h (fun _ => 0))

example (p : Tm 0 0) : ¬ Feijoa.Rules.HasType listSig [] nil0 p (.pathP (.u 0) (.cEmpty 0) (.cBool 0)) :=
  Feijoa.Model.path_empty_bool_disjoint listSig_af listSig_wf p

-- 5. `M4.2` Stage 1 `List` extraction, `CoreIR.listFold`, verified JSON list codec & core frontend
example :
    Feijoa.Extract.decodeJsonChars (.list .nat)
      (Feijoa.Extract.encodeJsonChars (.list .nat) [0, 1, 42]) = .ok [0, 1, 42] := rfl

example :
    Feijoa.Extract.decodeJsonChars (.list (.list .nat))
      (Feijoa.Extract.encodeJsonChars (.list (.list .nat)) [[1, 2], [], [3]]) = .ok [[1, 2], [], [3]] := rfl

example :
    Feijoa.Extract.decodeJsonChars (.list (.pair .bool .nat))
      (Feijoa.Extract.encodeJsonChars (.list (.pair .bool .nat)) [(true, 7), (false, 0)]) =
      .ok [(true, 7), (false, 0)] := rfl

#guard
    (match Feijoa.Extract.extractToIR 64 listSig 1 with
     | .ok prog =>
         match h : prog.sig with
         | ⟨[.list .nat, .list .nat], .list .nat⟩ =>
             let f : List Nat → List Nat → List Nat := (h ▸ prog.ir).eval ()
             f [1, 2] [3, 4, 5] == [1, 2, 3, 4, 5] && f [] [9] == [9]
         | _ => false
     | .error _ => false) = true

private def listFrontSrc : String :=
  "module ListSmoke\n" ++
  "def appPoly : Pi (A : U 0) -> Pi (xs : List (El A)) -> Pi (ys : List (El A)) -> List (El A) :=\n" ++
  "  fun (A : U 0) => fun (xs : List (El A)) => fun (ys : List (El A)) =>\n" ++
  "    listRec (_. List (El A)) ys (h t r. cons h r) xs\n" ++
  "def appNat : Pi (xs : List Nat) -> Pi (ys : List Nat) -> List Nat := appPoly (cNat 0)\n" ++
  "def codeTy : U 0 := cList (cNat 0)\n"

set_option maxRecDepth 8192 in
#guard
    (match Feijoa.CoreText.checkCoreCharModules
        (fun m => if m = ["ListSmoke".toList] then some listFrontSrc.toList else none)
        ["ListSmoke".toList] 64 with
     | .ok rep => rep.decls.length == 3
     | .error _ => false) = true

end Feijoa.List.Tests

/-! ## Fragment `F4` (`M4.3`) Circle HIT `S¹` Positive Tests -/

namespace Feijoa.S1.Tests

open Feijoa.Syntax
open Feijoa.Kernel

private abbrev nil0 : Ctx 0 0 := .nil

-- 1. Type formation, universe code `cS1`, `El (cS1 0) ≡ S1`, `lift (cS1 0) ≡ cS1 1`.
#guard checkTyWf 16 .nil [] nil0 .s1 = .ok ()
#guard inferType 16 .nil [] nil0 (.cS1 0) = .ok (.u 0)
#guard convTy 16 .nil [] nil0 (.el (.cS1 0)) .s1 = .ok true
#guard convTm 16 .nil [] nil0 (.lift (.cS1 0)) (.cS1 1) (.u 1) = .ok true

-- 2. Constructors `base`, `loop`, endpoint reductions `loop 0 ≡ base` and `loop 1 ≡ base`.
#guard inferType 16 .nil [] nil0 .base = .ok .s1
#guard checkType 16 .nil [] nil0 (.plam (.loop (.var 0))) (.pathP .s1 .base .base) = .ok ()
#guard convTm 16 .nil [] nil0 (.loop .zero) .base .s1 = .ok true
#guard convTm 16 .nil [] nil0 (.loop .one) .base .s1 = .ok true

-- 3. `s1Rec` typing and β-reductions on `base`, `loop`, and `fhcom S1`.
private def constS1ToNat : Tm 0 0 :=
  .lam .s1 (.s1Rec .nat (.succ .zero) (.succ .zero) (.var 0))

private def invLoopTm : Tm 0 0 :=
  .plam (.fhcom .s1 .zero .one (.cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one))
    (.split (.ceq (.var 1) .zero) (.loop (.var 0)) (.ceq (.var 1) .one) .base)
    .base)

#guard checkType 32 .nil [] nil0 constS1ToNat (.pi .s1 .nat) = .ok ()
#guard
    convTm 32 .nil [] nil0 (.app constS1ToNat .base) (.succ .zero) .nat = .ok true
#guard
    convTm 32 .nil [] nil0
      (.plam (.app constS1ToNat.dshift (.loop (.var 0))))
      (.plam (.succ .zero))
      (.pathP .nat (.succ .zero) (.succ .zero)) = .ok true
#guard checkType 32 .nil [] nil0 invLoopTm (.pathP .s1 .base .base) = .ok ()
#guard convTm 32 .nil [] nil0 (.papp invLoopTm .zero) .base .s1 = .ok true
#guard convTm 32 .nil [] nil0 (.papp invLoopTm .one) .base .s1 = .ok true
#guard
    convTm 64 .nil [] nil0
      (.plam (.app constS1ToNat.dshift
        (.fhcom .s1 .zero .one (.ceq (.var 0) .zero) (.loop (.var 0)) .base)))
      (.plam (.succ .zero))
      (.pathP .nat (.succ .zero) (.succ .zero)) = .ok true

-- 4. Semantic non-triviality `loop ≠ refl` (`Feijoa.Model.circle_loop_ne_refl`) and
--    higher-path separation / failure of UIP (`Feijoa.Model.circle_loop_refl_path_empty`).
example :
    ¬ Feijoa.Rules.TmEq .nil (d := 0) [] nil0
      (.plam (.loop (.var 0))) (.plam .base) (.pathP .s1 .base .base) :=
  Feijoa.Model.circle_loop_ne_refl (S := .nil) Rules.AssumptionFree.nil .nil

example (p : Tm 0 0) :
    ¬ Feijoa.Rules.HasType .nil (d := 0) [] nil0 p
      (.pathP (.pathP .s1 .base .base) (.plam (.loop (.var 0))) (.plam .base)) :=
  Feijoa.Model.circle_loop_refl_path_empty (S := .nil) Rules.AssumptionFree.nil .nil p

-- 5. Closed `s1Rec` application reduces and extracts cleanly to canonical `Nat`.
private def s1ExtractSig : Sig :=
  Sig.nil.snoc ⟨.nat, .defDecl (.s1Rec .nat (.succ .zero) (.succ .zero) .base), 0⟩

#guard checkSig 32 s1ExtractSig = .ok ()
#guard
    (match Feijoa.Extract.extractToIR 32 s1ExtractSig 0 with
     | .ok prog =>
         match h : prog.sig with
         | ⟨[], .nat⟩ => (h ▸ prog.ir).eval () == 1
         | _ => false
     | .error _ => false) = true

-- 6. Core front-end parsing, resolution, and checking for `S1`, `cS1`, `base`, `loop`, `s1Rec`.
private def s1FrontSrc : String :=
  "module S1Smoke\n" ++
  "def circleCode : U 0 := cS1 0\n" ++
  "def fundamental : PathP (_. S1) base base := <i> loop i\n" ++
  "def constOne : Pi (x : S1) -> Nat := fun (x : S1) => s1Rec (_. Nat) (succ zero) (_. succ zero) x\n" ++
  "theorem constOne_loop : PathP (_. Nat) (constOne (loop 0)) (succ zero) := <i> succ zero\n"

set_option maxRecDepth 8192 in
#guard
    (match Feijoa.CoreText.checkCoreCharModules
        (fun m => if m = ["S1Smoke".toList] then some s1FrontSrc.toList else none)
        ["S1Smoke".toList] 64 with
     | .ok rep => rep.decls.length == 4
     | .error _ => false) = true

end Feijoa.S1.Tests

/-! ## Layer `L5` (`M4.5`) Fuel Monotonicity & Annotated Bidirectional Completeness Tests -/

namespace Feijoa.L5.Tests

open Feijoa.Syntax
open Feijoa.Kernel

-- 1. Concrete `F1`–`F4` canonical signature (Nat + List + S1 + PathP) proves `CanonSig` → `∃ fuel, checkSig fuel = .ok ()`.
private def canonF4Sig : Sig :=
  ((Sig.nil.snoc ⟨.list .nat, .defDecl (.cons .zero .nil), 0⟩).snoc
    ⟨.pathP .s1 .base .base, .defDecl (.plam .base), 0⟩).snoc
    ⟨.nat, .defDecl (.s1Rec .nat .zero .zero .base), 0⟩

private theorem canonF4Sig_canon : CanonSig canonF4Sig := by
  refine .snoc (.snoc (.snoc .nil ?_) ?_) ?_
  · exact .defDecl rfl rfl (.list .nat) (.cons (.ofSynth rfl .zero) .nil)
  · exact .defDecl rfl rfl (.pathP .s1 (.ofSynth rfl .base) (.ofSynth rfl .base))
      (.plam (.ofSynth rfl .base))
  · exact .defDecl rfl rfl .nat
      (.ofSynth rfl (.s1Rec .nat (.ofSynth rfl .zero) (.ofSynth rfl .zero) rfl rfl (.ofSynth rfl .base)))

example : ∃ fuel, checkSig fuel canonF4Sig = .ok () :=
  canonSig_complete canonF4Sig_canon

-- 2. Bidirectional completeness on non-syntactic conversion (`loop 0 ≡ base`, `loop 1 ≡ base`).
private def bidirLoopSig : Sig :=
  Sig.nil.snoc ⟨.pathP .s1 .base .base, .defDecl (.plam (.loop (.var 0))), 0⟩

private theorem bidirLoopSig_ok : BidirSig bidirLoopSig :=
  .snoc .nil
    (.defDecl rfl rfl
      (.pathP .s1 (.ofSynth rfl .base (convTyOk_refl _ _ _ _))
        (.ofSynth rfl .base (convTyOk_refl _ _ _ _)))
      (.plam (whnfTyOk_pathP _ _ _ _ _ _)
        (.ofSynth rfl (.loop (.var 0)) (convTyOk_refl _ _ _ _))
        ⟨4, rfl⟩ ⟨4, rfl⟩))

example : ∃ fuel, checkSig fuel bidirLoopSig = .ok () :=
  checkSig_complete bidirLoopSig_ok

example : Feijoa.Rules.SigWf bidirLoopSig :=
  BidirSig_sound bidirLoopSig_ok

-- 3. Fuel monotonicity preserves `.ok ()` and `.error .cannotInfer` across increasing budgets.
example : ∀ f ≥ 8, checkSig f canonF4Sig = .ok () :=
  fun _ hf => checkSig_mono_ok hf (rfl : checkSig 8 canonF4Sig = .ok ())

example : ∀ f : Nat,
    checkType f .nil (d := 0) [] .nil (.fst (.pair .zero .zero)) .nat = .error .cannotInfer :=
  unannotated_beta_redex_uncheckable

example : ∃ f,
    checkType f .nil (d := 0) [] .nil
      (.fst (.ann (.pair .zero .zero) (.sigma .nat .nat))) .nat = .ok () :=
  annotated_beta_redex_checkable

-- 4. Phase 8 (`M8.4`) full observable-type adequacy (`ObsTy`), `sum_inl_inr_disjoint` & presupposition
private def nestedObsTy : Feijoa.Model.ObsTy :=
  .list (.pair .nat (.sum .bool .unit))

private def nestedObsVal : nestedObsTy.Host :=
  [((1 : Nat), .inl true), ((0 : Nat), .inr ())]

private theorem nestedObsTm_hasType :
    Feijoa.Rules.HasType .nil (d := 0) [] .nil (nestedObsTy.ofHost nestedObsVal) nestedObsTy.toTy := by
  have hΓ : Feijoa.Rules.CtxWf .nil (d := 0) [] .nil := .nil
  have hNat : Feijoa.Rules.TyWf .nil (d := 0) [] .nil .nat := .nat hΓ
  have hBool : Feijoa.Rules.TyWf .nil (d := 0) [] .nil .bool := .bool hΓ
  have hUnit : Feijoa.Rules.TyWf .nil (d := 0) [] .nil .unit := .unit hΓ
  have hSum : Feijoa.Rules.TyWf .nil (d := 0) [] (.snoc .nil .nat) (.sum .bool .unit) :=
    .sum (.bool (.snoc hΓ hNat)) (.unit (.snoc hΓ hNat))
  have hPair : Feijoa.Rules.TyWf .nil (d := 0) [] .nil (.sigma .nat (.sum .bool .unit)) :=
    .sigma hNat hSum
  refine .cons (.pair hNat hSum (.succ (.zero hΓ)) (.inl hBool hUnit (.true hΓ))) ?_
  refine .cons (.pair hNat hSum (.zero hΓ) (.inr hBool hUnit (.tt hΓ))) ?_
  exact .nil hPair

example : Feijoa.Rules.TyWf .nil (d := 0) [] .nil nestedObsTy.toTy :=
  Feijoa.Rules.HasType.tyWf .nil nestedObsTm_hasType

example : ∃ v : nestedObsTy.Host,
    Feijoa.Model.EvalObs .nil nestedObsTy (nestedObsTy.ofHost nestedObsVal) v ∧ v = nestedObsVal :=
  let ⟨v, hv⟩ := Feijoa.Model.adequacy_obs (S := .nil) Rules.AssumptionFree.nil .nil nestedObsTy nestedObsTm_hasType
  ⟨v, hv, Feijoa.Model.evalObs_det hv (Feijoa.Model.evalObs_ofHost nestedObsTy nestedObsVal)⟩

example : ¬ Feijoa.Rules.TmEq .nil (d := 0) [] .nil (.inl .zero) (.inr .true) (.sum .nat .bool) :=
  Feijoa.Model.sum_inl_inr_disjoint (S := .nil) Rules.AssumptionFree.nil .nil

end Feijoa.L5.Tests
