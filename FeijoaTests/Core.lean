import Feijoa.Kernel
import Feijoa.Model

open Feijoa

-- The guards below compare the annotations of `unglue` and `glueTm` after evaluation (`GlueCmp`).
attribute [local instance] Feijoa.Kernel.GlueCmp.evaluated

namespace Feijoa.Syntax.Tests

-- Diagonal substitution merges two distinct dimension variables cleanly.
private def twoDimApp : Tm 2 1 :=
  .papp (.papp (.var 0) (.var 1)) (.var 0)

example : twoDimApp.dsubst DSub.diag0 = .papp (.papp (.var 0) (.var 0)) (.var 0) := rfl

-- Commutation of term and dimension substitution under a path abstraction (`plam`).
private def plamVar : Tm 1 1 :=
  .plam (.papp (.var 0) (.var 0))

example (r : Dim 0) (u : Tm 1 0) :
    (plamVar.tsubst1 u).dsubst1 r = (plamVar.dsubst1 r).tsubst1 (u.dsubst1 r) :=
  Tm.tsubst1_dsubst (DSub.single r) plamVar u

-- Snoc signature lookup preserves earlier DeclIds after appending.
private def s0 : Sig := .snoc .nil { ty := .nat, kind := .defDecl .zero }
private def s1 : Sig := .snoc s0 { ty := .bool, kind := .defDecl .true }

example : s0.lookup 0 = some { ty := .nat, kind := .defDecl .zero } := rfl
example : s1.lookup 0 = some { ty := .nat, kind := .defDecl .zero } := rfl
example : s1.lookup 1 = some { ty := .bool, kind := .defDecl .true } := rfl
example : s1.lookup 2 = none := rfl

-- Verified zero-closure substitution (`Feijoa/Syntax/FastSubst.lean`, D17) agrees with
-- `Subst.lean` by kernel `rfl` across nested term and dimension binders.
private def nestedTm : Tm 2 3 :=
  .lam (.pathP (.id .nat (.var 0) (.var 1)) (.var 2) (.var 0))
    (.plam (.papp (.app (.var 1) (.var 0)) (.var 2)))

private def nestedTy : Ty 2 3 :=
  .pi (.id .nat (.var 0) (.var 2))
    (.pathP (.el (.papp (.var 0) (.var 1))) (.var 3) (.var 1))

private def sampleCtx : Ctx 1 3 :=
  .snoc (.snoc (.snoc .nil .nat) (.id .nat (.var 0) .zero))
    (.pathP (.id .nat (.var 1) (.var 0)) (.var 0) (.var 0))

-- Combined single-pass `shiftDT` (cut > 0, delta > 0 on both dim and term axes).
example :
    nestedTm.shiftDT 1 2 (by omega) 1 2 (by omega) =
      (nestedTm.dsubst (DSub.shiftAt (d' := 4) 1 2 (by omega))).tren
        (TRen.shiftAt (n' := 5) 1 2 (by omega)) := rfl

example :
    nestedTy.shiftDT 1 2 (by omega) 1 2 (by omega) =
      (nestedTy.dsubst (DSub.shiftAt (d' := 4) 1 2 (by omega))).tren
        (TRen.shiftAt (n' := 5) 1 2 (by omega)) := rfl

-- Specializations: `tshiftFast`, `dshiftFast`, `closedShiftFast`, `listMotiveFast`, `Ctx.lookupFast`, `Ctx.dshiftFast`.
example : nestedTy.tshiftFast = nestedTy.tshift := rfl
example : nestedTm.tshiftFast = nestedTm.tshift := rfl
example : nestedTy.dshiftFast = nestedTy.dshift := rfl
example : nestedTm.dshiftFast = nestedTm.dshift := rfl
example : (Ty.pi .nat (.id .nat (.var 0) .zero)).closedShiftFast (d := 0) (n := 0) =
    (Ty.pi .nat (.id .nat (.var 0) .zero)).closedShift := rfl
example : (Ty.pi .nat (.id .nat (.var 0) .zero)).closedShiftFast (d := 2) (n := 3) =
    (Ty.pi .nat (.id .nat (.var 0) .zero)).closedShift := rfl
example : (Tm.lam .nat (.plam (.var 0))).closedShiftFast (d := 2) (n := 3) =
    (Tm.lam .nat (.plam (.var 0))).closedShift := rfl
example : nestedTy.listMotiveFast = nestedTy.tren TRen.listMotive := rfl
example : sampleCtx.lookupFast 0 = sampleCtx.lookup 0 := rfl
example : sampleCtx.lookupFast 1 = sampleCtx.lookup 1 := rfl
example : sampleCtx.lookupFast 2 = sampleCtx.lookup 2 := rfl
example : sampleCtx.dshiftFast = sampleCtx.dshift := rfl

-- Every `FastTSub` constructor under nested term and dimension binders.
private def subArg0 : Tm 2 2 := .papp (.var 0) (.var 1)
private def subArg1 : Tm 2 1 := .succ (.papp (.var 0) (.var 0))
private def subArg2 : Tm 2 0 := .plam (.papp (.loop (.var 0)) (.var 2))

example : nestedTm.tsubst1Fast subArg0 = nestedTm.tsubst1 subArg0 := rfl
example : nestedTy.tsubst1Fast subArg0 = nestedTy.tsubst1 subArg0 := rfl
example : nestedTm.tsubst2Fast subArg1 (.var 0) = nestedTm.tsubst2 subArg1 (.var 0) := rfl
example : nestedTy.tsubst2Fast subArg1 (.var 0) = nestedTy.tsubst2 subArg1 (.var 0) := rfl
example : nestedTm.tsubst3Fast subArg2 .zero .true = nestedTm.tsubst3 subArg2 .zero .true := rfl
example : nestedTm.tsubstFast (.replace0 (.app (.var 1) (.var 0))) =
    nestedTm.tsubst (TSub.replace0 (.app (.var 1) (.var 0))) := rfl
example : nestedTy.tsubstFast .natStep = nestedTy.tsubst TSub.natStep := rfl
example : nestedTy.tsubstFast .listStep = nestedTy.tsubst TSub.listStep := rfl
example : nestedTy.tsubstFast .inlSub = nestedTy.tsubst TSub.inlSub := rfl
example : nestedTy.tsubstFast .inrSub = nestedTy.tsubst TSub.inrSub := rfl
example : nestedTy.tsubstFast .inTruncSub = nestedTy.tsubst TSub.inTruncSub := rfl
example : nestedTy.tsubstFast .quotInSub = nestedTy.tsubst TSub.quotInSub := rfl

-- `FastDSub` (`.single` and `.fn`) on `Ty`, `Tm`, and `Ctx` under nested binders.
example : nestedTm.dsubst1Fast (.var 0) = nestedTm.dsubst1 (.var 0) := rfl
example : nestedTy.dsubst1Fast .one = nestedTy.dsubst1 .one := rfl
example : nestedTm.dsubstFast (.fn DSub.diag0) = nestedTm.dsubst DSub.diag0 := rfl
example : nestedTy.dsubstFast (.fn DSub.diag0) = nestedTy.dsubst DSub.diag0 := rfl
example : sampleCtx.dsubstFast (.single .zero) = sampleCtx.dsubst (DSub.single .zero) := rfl

-- Issue #125: the `FastDSub` constructors `wk1`/`swap01` and `FastTSub.head` under nested
-- binders (dimension and term cuts above `0`), against the declarative maps they replace.
example : nestedTm.dsubstFast .wk1 = nestedTm.dsubst DSub.wk1 := rfl
example : nestedTy.dsubstFast .wk1 = nestedTy.dsubst DSub.wk1 := rfl
example : nestedTm.dsubstFast .swap01 = nestedTm.dsubst DSub.swap01 := rfl
example : nestedTy.dsubstFast .swap01 = nestedTy.dsubst DSub.swap01 := rfl
example : nestedTy.tsubstFast (.head 3 (.squash (.var 3) (.var 2) (.var 0))) =
    nestedTy.tsubst TSub.truncSquash := rfl
example : nestedTy.tsubstFast (.head 2 (.quotEq (.var 2) (.var 1) (.var 0) (.var 0))) =
    nestedTy.tsubst TSub.quotEqSub := rfl
example : nestedTy.tsubstFast (.head 7
      (.quotTrunc (.var 7) (.var 6) (.var 5) (.var 4) (.var 1) (.var 0))) =
    nestedTy.tsubst TSub.quotTruncSub := rfl
example : nestedTm.tsubstFast (.head 2 (.var 2)) = nestedTm.tren TRen.quotEqL := rfl
example : nestedTy.tsubstFast (.head 4 (.var 3)) = nestedTy.tren TRen.quotSetY := rfl
-- Negative control: `swap01` is not the identity on a term that mentions both dimensions.
example : nestedTm.dsubstFast .swap01 ≠ nestedTm := by decide
-- Negative control: a declarative map whose tail is off by one (`x + 1 ↦ x + 3`, not `x + 4`)
-- differs from `.head 3`, so the `truncSquash` `rfl` test above would catch a wrong offset.
example : nestedTy.tsubstFast (.head 3 (.squash (.var 3) (.var 2) (.var 0))) ≠
    nestedTy.tsubst (Fin.cases (.squash (.var 3) (.var 2) (.var 0))
      (fun x => .var x.succ.succ.succ.castSucc)) := by decide

end Feijoa.Syntax.Tests

namespace Feijoa.Kernel.Tests

open Feijoa.Syntax
open Feijoa.Kernel

private def natArr {d n : Nat} : Ty d n := .pi .nat .nat

-- DeclId 0: add : Nat → Nat → Nat
private def addDecl : Decl :=
  { ty := .pi .nat (.pi .nat .nat)
    kind := .defDecl (.lam .nat (.lam .nat (.natRec .nat (.var 0) (.succ (.var 0)) (.var 1)))) }

-- DeclId 1: add_zero_left : Π (n : Nat), PathP Nat (add 0 n) n
private def addZeroLeftDecl : Decl :=
  { ty := .pi .nat (.pathP .nat (.app (.app (.const 0) .zero) (.var 0)) (.var 0))
    kind := .defDecl (.lam .nat (.plam (.var 0))) }

-- DeclId 2: add_zero_right : Π (n : Nat), PathP Nat (add n 0) n
private def addZeroRightDecl : Decl :=
  let motive : Ty 0 2 := .pathP .nat (.app (.app (.const 0) (.var 0)) .zero) (.var 0)
  { ty := .pi .nat (.pathP .nat (.app (.app (.const 0) (.var 0)) .zero) (.var 0))
    kind := .defDecl (.lam .nat (.natRec motive (.plam .zero)
      (.plam (.succ (.papp (.var 0) (.var 0)))) (.var 0))) }

-- DeclId 3: funext on `Nat → Nat` using open neutral `PathP` endpoint reduction `(h x) @ 0 ↦ f x`.
private def funextDecl : Decl :=
  let hTy : Ty 0 2 := .pi .nat (.pathP .nat (.app (.var 2) (.var 0)) (.app (.var 1) (.var 0)))
  { ty := .pi natArr (.pi natArr (.pi hTy (.pathP natArr (.var 2) (.var 1))))
    kind := .defDecl (.lam natArr (.lam natArr (.lam hTy
      (.plam (.lam .nat (.papp (.app (.var 1) (.var 0)) (.var 0))))))) }

-- DeclId 4: ap on `Nat → Nat`
private def apDecl : Decl :=
  { ty := .pi natArr (.pi .nat (.pi .nat (.pi (.pathP .nat (.var 1) (.var 0))
      (.pathP .nat (.app (.var 3) (.var 2)) (.app (.var 3) (.var 1))))))
    kind := .defDecl (.lam natArr (.lam .nat (.lam .nat (.lam (.pathP .nat (.var 1) (.var 0))
      (.plam (.app (.var 3) (.papp (.var 0) (.var 0)))))))) }

-- DeclId 5: unit η via PathP
private def unitEtaDecl : Decl :=
  { ty := .pi .unit (.pathP .unit (.var 0) .tt)
    kind := .defDecl (.lam .unit (.plam .tt)) }

-- DeclId 6: Sum swap
private def sumSwapDecl : Decl :=
  { ty := .pi (.sum .nat .bool) (.sum .bool .nat)
    kind := .defDecl (.lam (.sum .nat .bool)
      (.sumRec (.sum .bool .nat) (.inr (.var 0)) (.inl (.var 0)) (.var 0))) }

-- DeclId 7: Dependent Sigma projection
private def sigmaProjDecl : Decl :=
  let sigTy : Ty 0 0 := .sigma .nat (.pathP .nat (.var 0) (.var 0))
  { ty := .pi sigTy (.pathP .nat (.fst (.var 0)) (.fst (.var 0)))
    kind := .defDecl (.lam sigTy (.snd (.var 0))) }

-- DeclId 8: Empty elimination
private def exfalsoDecl : Decl :=
  { ty := .pi .empty .nat
    kind := .defDecl (.lam .empty (.emptyRec .nat (.var 0))) }

-- DeclId 9: Opaque definition (type-checks, does not unfold)
private def opaqueZeroDecl : Decl :=
  { ty := .nat
    kind := .opaqueDecl .zero }

-- DeclId 10: Axiom declaration
private def axiomNatDecl : Decl :=
  { ty := .nat
    kind := .axiomDecl }

private def sampleSig : Sig :=
  Sig.nil
    |> (·.snoc addDecl)
    |> (·.snoc addZeroLeftDecl)
    |> (·.snoc addZeroRightDecl)
    |> (·.snoc funextDecl)
    |> (·.snoc apDecl)
    |> (·.snoc unitEtaDecl)
    |> (·.snoc sumSwapDecl)
    |> (·.snoc sigmaProjDecl)
    |> (·.snoc exfalsoDecl)
    |> (·.snoc opaqueZeroDecl)
    |> (·.snoc axiomNatDecl)

example : checkSig 64 sampleSig = .ok () := rfl

-- Closed arithmetic computation: add 2 3 ≡ 5
private def two : Tm 0 0 := .succ (.succ .zero)
private def three : Tm 0 0 := .succ (.succ (.succ .zero))
private def five : Tm 0 0 := .succ (.succ (.succ (.succ (.succ .zero))))

example : convTm 64 sampleSig [] .nil (.app (.app (.const 0) two) three) five .nat = .ok true := rfl

-- Assumption-free prefix (declarations 0..9, including opaqueZero, excluding axiomNat)
private def afSampleSig : Sig :=
  Sig.nil
    |> (·.snoc addDecl)
    |> (·.snoc addZeroLeftDecl)
    |> (·.snoc addZeroRightDecl)
    |> (·.snoc funextDecl)
    |> (·.snoc apDecl)
    |> (·.snoc unitEtaDecl)
    |> (·.snoc sumSwapDecl)
    |> (·.snoc sigmaProjDecl)
    |> (·.snoc exfalsoDecl)
    |> (·.snoc opaqueZeroDecl)

private theorem afSampleSig_af : Rules.AssumptionFree afSampleSig := by
  simp [afSampleSig, addDecl, addZeroLeftDecl, addZeroRightDecl, funextDecl, apDecl,
    unitEtaDecl, sumSwapDecl, sigmaProjDecl, exfalsoDecl, opaqueZeroDecl]

private theorem afSampleSig_wf : Rules.SigWf afSampleSig :=
  checkSig_sound 64 (by rfl)

-- Semantic model consequences directly on the kernel-checked assumption-free signature
example (t : Tm 0 0) : ¬ Rules.HasType afSampleSig [] .nil t .empty :=
  Model.consistency afSampleSig_af afSampleSig_wf t

example (p : Tm 0 0) : ¬ Rules.HasType afSampleSig [] .nil p (.pathP .bool .true .false) :=
  Model.path_bool_disjoint afSampleSig_af afSampleSig_wf p

example : ¬ Rules.TmEq afSampleSig (d := 0) [] .nil .true .false .bool :=
  Model.bool_disjoint afSampleSig_af afSampleSig_wf

example : ¬ Rules.TyEq afSampleSig (d := 0) [] .nil (.u 0) (.u 1) :=
  Model.universe_level_disjoint afSampleSig_af afSampleSig_wf (fun h => by cases h (fun _ => 0))

example (p : Tm 0 0) : ¬ Rules.HasType afSampleSig [] .nil p (.pathP (.u 0) (.cEmpty 0) (.cBool 0)) :=
  Model.path_empty_bool_disjoint afSampleSig_af afSampleSig_wf p

example : Model.EvalNat afSampleSig (.const 9) 0 :=
  Model.Steps.single (.const_opaque (A := .nat) (body := .zero) (u := 0) rfl rfl)

-- ============================================================================
-- Phase 7a: `convTm` head-first neutral & higher-DeclId 1-step δ-unfolding tests
-- ============================================================================

private def lazyDeltaSig : Sig :=
  .snoc (.snoc (.snoc (.snoc .nil
    -- #0: idNat : Nat -> Nat := fun n => n
    ⟨.pi .nat .nat, .defDecl (.lam .nat (.var 0)), 0⟩)
    -- #1: constZero : Nat -> Nat := fun _ => zero
    ⟨.pi .nat .nat, .defDecl (.lam .nat .zero), 0⟩)
    -- #2: wrapId : Nat -> Nat := fun n => idNat n
    ⟨.pi .nat .nat, .defDecl (.lam .nat (.app (.const 0) (.var 0))), 0⟩)
    -- #3: wrapOne : Nat -> Nat := fun _ => succ zero
    ⟨.pi .nat .nat, .defDecl (.lam .nat (.succ .zero)), 0⟩

example : checkSig 16 lazyDeltaSig = .ok () := rfl

-- Positive fast-path: higher-DeclId `wrapId` (#2) unfolds once to `idNat` (#0), then matches head
example :
    convTm 8 lazyDeltaSig (d := 0) [] (.snoc .nil .nat)
      (.app (.const 2) (.var 0)) (.app (.const 0) (.var 0)) .nat = .ok true := rfl

-- Positive fallback: same head `constZero` (#1) with unequal args falls back to δ-unfolding and succeeds
example :
    convTm 8 lazyDeltaSig (d := 0) [] .nil
      (.app (.const 1) .zero) (.app (.const 1) (.succ .zero)) .nat = .ok true := rfl

-- Negative control: same head `idNat` (#0) with unequal args must still reject (`false`)
example :
    convTm 8 lazyDeltaSig (d := 0) [] .nil
      (.app (.const 0) .zero) (.app (.const 0) (.succ .zero)) .nat = .ok false := rfl

-- Negative control: distinct heads (`constZero` #1 vs `wrapOne` #3) returning unequal values reject (`false`)
example :
    convTm 8 lazyDeltaSig (d := 0) [] .nil
      (.app (.const 1) .zero) (.app (.const 3) .zero) .nat = .ok false := rfl

-- Positive lazy `com` endpoint-reflexivity (`0 = 0`) + higher-DeclId unfolding without unfolding `idNat`
example :
    convTm 8 lazyDeltaSig (d := 0) [] (.snoc .nil .nat)
      (.com .nat .zero .zero .cbot .abort (.app (.const 0) (.var 0)))
      (.app (.const 2) (.var 0)) .nat = .ok true := rfl

/-! ## `M10.0n` literal evaluation and literal conversion -/

/-- `add m n` over literals, with `add` (#0) recursing on its first argument. -/
private def addLit (m n : Nat) : Tm 0 0 := .app (.app (.const 0) (.natLit m)) (.natLit n)

/-- `natRec Nat 0 (k ih. match ih with | zero => 1 | succ j => succ (succ j)) k`, whose value is `k`. -/
private def inspectRec (k : Nat) : Tm 0 0 :=
  .natRec .nat (.natLit 0) (.natRec .nat (.natLit 1) (.succ (.succ (.var 1))) (.var 0)) (.natLit k)

-- `add`'s step is `succ ih`, which adds one per unit: its value has a closed form, so it needs no
-- iteration however large the argument (the budget at fuel 8 is 8192 iterations).
#guard evalNatLit 8 sampleSig (d := 0) [] .nil (addLit 300 4) == .ok (some 304)
#guard evalNatLit 8 sampleSig (d := 0) [] .nil (addLit 1000000 1) == .ok (some 1000001)
-- A unary numeral is counted structurally, at no fuel cost.
#guard evalNatLit 2 sampleSig (d := 0) [] .nil (.succ (.succ (.natLit 5))) == .ok (some 7)
-- A neutral has no value, so the lazy path decides.
#guard evalNatLit 8 sampleSig (d := 0) [] (.snoc .nil .nat)
    (.app (.app (.const 0) (.var 0)) (.natLit 1)) == .ok none
-- The step budget is `fuel * 1024`: at fuel 8, 8192 iterations; past it, `.outOfFuel`. A step
-- that inspects its recursive result (`match ih with | zero => 1 | succ j => succ (succ j)`) is
-- iterated, one budget unit a step; the inner `match` ignores its own recursive result.
#guard evalNatLit 8 sampleSig (d := 0) [] .nil (inspectRec 8000) == .ok (some 8000)
#guard evalNatLit 8 sampleSig (d := 0) [] .nil (inspectRec 9000) == .outOfFuel .whnf
-- Conversion at `Nat` with a literal side compares values, in either order.
#guard convTm 8 sampleSig (d := 0) [] .nil (addLit 2 3) (.natLit 5) .nat == .ok true
#guard convTm 8 sampleSig (d := 0) [] .nil (.natLit 5) (addLit 2 3) .nat == .ok true
#guard convTm 8 sampleSig (d := 0) [] .nil (addLit 2 3) (.natLit 6) .nat == .ok false
-- A literal against a unary numeral, and against `succ` of a literal (canonical cases).
#guard convTm 8 sampleSig (d := 0) [] .nil (.natLit 2) (.succ (.succ .zero)) .nat == .ok true
#guard convTm 8 sampleSig (d := 0) [] .nil (.succ (.natLit 9)) (.natLit 10) .nat == .ok true
#guard convTm 8 sampleSig (d := 0) [] .nil (.natLit 0) .zero .nat == .ok true
-- A step that ignores its recursive result is evaluated once, not once per unit: the predecessor
-- `natRec Nat 0 (k _. k) 100000` needs one step, while the budget at fuel 8 is 8192 iterations.
#guard evalNatLit 8 sampleSig (d := 0) [] .nil
    (.natRec .nat (.natLit 0) (.var 1) (.natLit 100000)) == .ok (some 99999)
-- A step `succ^c ih` is computed in closed form, `z + c * n`; `c = 0` returns `z`.
#guard evalNatLit 8 sampleSig (d := 0) [] .nil
    (.natRec .nat (.natLit 0) (.succ (.succ (.var 0))) (.natLit 100000)) == .ok (some 200000)
#guard convTm 8 sampleSig (d := 0) [] .nil
    (.natRec .nat .zero (.var 0) (.natLit 1500)) (.natLit 0) .nat == .ok true
-- Both sides computed over literals: the evaluator decides, where peeling one `succ` per
-- conversion level would run out at fuel 8.
#guard convTm 8 sampleSig (d := 0) [] .nil (addLit 2000 3000) (addLit 3000 2000) .nat == .ok true
#guard convTm 8 sampleSig (d := 0) [] .nil (addLit 2000 3000) (addLit 3000 2001) .nat == .ok false
-- `fhcom` at `Nat` under an empty face returns a literal cap whole, so transport along a constant
-- family costs no fuel per unit of the value.
#guard evalNatLit 8 sampleSig (d := 0) [] .nil
    (.fhcom .nat .zero .one .cbot .abort (.natLit 5000)) == .ok (some 5000)
#guard convTm 8 sampleSig (d := 0) [] .nil
    (.fhcom .nat .zero .one .cbot .abort (.natLit 5000)) (.natLit 5000) .nat == .ok true

/-! ### Arithmetic recognized by its definition (#594) -/

/-- `add` (#0), `mul` (#1), `sub` (#2) and `nat_div_mod` (#3) as `lib/Foundations/Naturals.fj`
defines them, then four near misses: `mulSucc` (#4) adds `succ m` each time, `subTop` (#5) returns
its second argument at `0`, `divModOff` (#6) starts the next round one higher, and `mulLeft` (#7)
adds in the other order. -/
private def arithSig : Sig :=
  let nn := Ty.pi .nat (.pi .nat .nat)
  ((((((((Sig.nil
    |>.snoc ⟨nn, .defDecl (.lam .nat (.lam .nat (.natRec .nat (.var 0) (.succ (.var 0)) (.var 1)))), 0⟩)
    |>.snoc ⟨nn, .defDecl (.lam .nat (.lam .nat
        (.natRec .nat .zero (.app (.app (.const 0) (.var 2)) (.var 0)) (.var 1)))), 0⟩)
    |>.snoc ⟨nn, .defDecl (.lam .nat (.natRec (.pi .nat .nat) (.lam .nat .zero)
        (.lam .nat (.natRec .nat (.succ (.var 2)) (.app (.var 3) (.var 1)) (.var 0))) (.var 0))), 0⟩)
    |>.snoc ⟨.pi .nat (.pi .nat (.pi .nat (.pi .nat natPairTy))), .defDecl (.lam .nat
        (.natRec (.pi .nat (.pi .nat (.pi .nat natPairTy)))
          (.lam .nat (.lam .nat (.lam .nat (.pair (.var 1) (.var 0)))))
          (.lam .nat (.lam .nat (.lam .nat (.natRec natPairTy
            (.app (.app (.app (.var 3) (.var 2)) (.succ (.var 1))) (.var 2))
            (.app (.app (.app (.var 5) (.var 4)) (.var 3)) (.var 1)) (.var 0)))))
          (.var 0))), 0⟩)
    |>.snoc ⟨nn, .defDecl (.lam .nat (.lam .nat
        (.natRec .nat .zero (.app (.app (.const 0) (.succ (.var 2))) (.var 0)) (.var 1)))), 0⟩)
    |>.snoc ⟨nn, .defDecl (.lam .nat (.natRec (.pi .nat .nat) (.lam .nat (.var 0))
        (.lam .nat (.natRec .nat (.succ (.var 2)) (.app (.var 3) (.var 1)) (.var 0))) (.var 0))), 0⟩)
    |>.snoc ⟨.pi .nat (.pi .nat (.pi .nat (.pi .nat natPairTy))), .defDecl (.lam .nat
        (.natRec (.pi .nat (.pi .nat (.pi .nat natPairTy)))
          (.lam .nat (.lam .nat (.lam .nat (.pair (.var 1) (.var 0)))))
          (.lam .nat (.lam .nat (.lam .nat (.natRec natPairTy
            (.app (.app (.app (.var 3) (.var 2)) (.succ (.var 1))) (.succ (.var 2)))
            (.app (.app (.app (.var 5) (.var 4)) (.var 3)) (.var 1)) (.var 0)))))
          (.var 0))), 0⟩)
    |>.snoc ⟨nn, .defDecl (.lam .nat (.lam .nat
        (.natRec .nat .zero (.app (.app (.const 0) (.var 0)) (.var 2)) (.var 1)))), 0⟩)

example : checkSig 64 arithSig = .ok () := rfl

/-- `c a b` over literals. -/
private def arith2 (c a b : Nat) : Tm 0 0 := .app (.app (.const c) (.natLit a)) (.natLit b)

/-- `c a b 0 b` over literals, which divides `a` by `b + 1`. -/
private def arithDiv (c a b : Nat) : Tm 0 0 :=
  .app (.app (arith2 c a b) (.natLit 0)) (.natLit b)

private def arithVal (t : Tm 0 0) : CheckOutcome (Option Nat) :=
  evalNatLit 8 arithSig (d := 0) [] .nil t

-- Closed forms need no unit of budget per unit of a number: 8192 is the whole budget here.
#guard arithVal (arith2 1 1000000007 998244353) == .ok (some (1000000007 * 998244353))
#guard arithVal (arith2 1 0 5) == .ok (some 0)
#guard arithVal (arith2 2 1000000007 998244353) == .ok (some (1000000007 - 998244353))
#guard arithVal (arith2 2 998244353 1000000007) == .ok (some 0)
#guard arithVal (.fst (arithDiv 3 1000000007 9)) == .ok (some 100000000)
#guard arithVal (.snd (arithDiv 3 1000000007 9)) == .ok (some 2)
-- A power: the step multiplies by the base. The base 0 and the exponent 0 are the edge cases.
private def arithPow (a k : Nat) : Tm 0 0 :=
  .natRec .nat (.natLit 1) (.app (.app (.const 1) (.natLit a)) (.var 0)) (.natLit k)
#guard arithVal (arithPow 3 10000) == .ok (some (3 ^ 10000))
#guard arithVal (arithPow 0 5) == .ok (some 0)
#guard arithVal (arithPow 7 0) == .ok (some 1)
-- The budget also bounds the size of a result: `2^(10^12)` is refused, not computed.
#guard arithVal (arithPow 2 1000000000000) == .outOfFuel .whnf
-- An exponent of 2³² or more is split, because Lean's own power stops the program there.
#guard arithVal (arithPow 1 4294967301) == .ok (some 1)
#guard natPow 1 4294967301 == 1 && natPow 0 4294967301 == 0 && natPow 3 40 == 3 ^ 40
-- Every small case agrees with the host's arithmetic, and with unrolling the definition.
#guard (List.range 7).all fun a => (List.range 5).all fun b =>
  arithVal (arith2 1 a b) == .ok (some (a * b)) &&
  arithVal (arith2 2 a b) == .ok (some (a - b)) &&
  arithVal (.fst (arithDiv 3 a b)) == .ok (some (a / (b + 1))) &&
  arithVal (.snd (arithDiv 3 a b)) == .ok (some (b - a % (b + 1)))
#guard (List.range 7).all fun x => (List.range 4).all fun y => (List.range 6).all fun u =>
  let p : Tm 0 0 := .app (.app (arith2 3 x y) (.natLit 2)) (.natLit u)
  match headTm 64 true arithSig (d := 0) [] .nil p, arithVal (.fst p), arithVal (.snd p) with
  | .ok (.pair q r), .ok (some q'), .ok (some r') =>
      arithVal q == .ok (some q') && arithVal r == .ok (some r')
  | _, _, _ => false
-- Near misses are not taken for the operation.
#guard arithVal (arith2 4 3 5) == .ok (some 18)
#guard evalNatLit 64 arithSig (d := 0) [] .nil (arith2 5 3 5) == .ok (some 2)
#guard headTm 64 true arithSig (d := 0) [] .nil (.snd (arithDiv 6 4 2)) == .ok (.natLit 2)
#guard arithVal (arith2 7 3 5) == .ok (some 15)
#guard !isMulConst arithSig 4 [] && !isMulConst arithSig 7 [] && isMulConst arithSig 1 []
#guard (subArg? arithSig (.app (.const 5) .zero : Tm 0 0)).isNone
#guard (divModArgs? arithSig (arithDiv 6 4 2)).isNone
-- A step whose number is not fixed is iterated: `4!` multiplies by the index.
#guard arithVal (.natRec .nat (.natLit 1)
    (.app (.app (.const 1) (.succ (.var 1))) (.var 0)) (.natLit 4)) == .ok (some 24)
-- An argument without a value gives no value, except below `0 - _`.
#guard evalNatLit 8 arithSig (d := 0) [] (.snoc .nil .nat)
    (.app (.app (.const 2) (.natLit 3)) (.var 0)) == .ok none
#guard evalNatLit 8 arithSig (d := 0) [] (.snoc .nil .nat)
    (.app (.app (.const 2) (.natLit 0)) (.var 0)) == .ok (some 0)

/-! ## `D16` (Issue #4) & `D18` (Issue #3): `cPi` domain redexes and nested transparent mismatches -/

-- D16 witness 1: β-redex `(fun (A : U 0) => A) (cUnit 0)` inside a `cPi` domain.
private def d16BetaDom : Tm 0 0 := .app (.lam (.u 0) (.var 0)) (.cUnit 0)

-- D16 witness 2: unannotated pair projection `fst (cUnit 0, tt)` inside a `cPi` domain.
private def d16FstDom : Tm 0 0 := .fst (.pair (.cUnit 0) .tt)

example :
    ∃ fuel, convTm fuel .nil (d := 0) [] .nil
      (.cPi d16BetaDom (.cEmpty 0)) (.cPi (.cUnit 0) (.cEmpty 0)) (.u (.lmax 0 0)) = .ok true :=
  convTm_cPi_codeRed_complete
    (.beta_id (.ground .cUnit)) (.ground .cUnit) (.ground .cEmpty) (.ground .cEmpty)

example :
    ∃ fuel, convTm fuel .nil (d := 0) [] .nil
      (.cPi d16FstDom (.cEmpty 0)) (.cPi (.cUnit 0) (.cEmpty 0)) (.u (.lmax 0 0)) = .ok true :=
  convTm_cPi_codeRed_complete
    (.fst_pair (.ground .cUnit)) (.ground .cUnit) (.ground .cEmpty) (.ground .cEmpty)

example :
    ∃ fuel, convTy fuel .nil (d := 0) [] .nil
      (.el (.cPi d16FstDom (.cEmpty 0))) (.el (.cPi (.cUnit 0) (.cEmpty 0))) = .ok true :=
  convTy_el_cPi_codeRed_complete
    (.fst_pair (.ground .cUnit)) (.ground .cUnit) (.ground .cEmpty) (.ground .cEmpty)

#guard convTm 16 .nil (d := 0) [] .nil
    (.cPi d16BetaDom (.cEmpty 0)) (.cPi (.cUnit 0) (.cEmpty 0)) (.u 0) == .ok true
#guard convTm 16 .nil (d := 0) [] .nil
    (.cPi d16FstDom (.cEmpty 0)) (.cPi (.cUnit 0) (.cEmpty 0)) (.u 0) == .ok true
-- Nested cPi-valued domain β-redex + codomain β-redex.
#guard convTm 16 .nil (d := 0) [] .nil
    (.cPi (.app (.lam (.u 0) (.var 0)) (.cPi (.cBool 0) (.cNat 0)))
          (.app (.lam (.u 0) (.var 0)) (.cEmpty 0)))
    (.cPi (.cPi (.cBool 0) (.cNat 0)) (.cEmpty 0)) (.u 0) == .ok true

/-! ## #588: a codomain that is an application whose value is a function type, a sigma type or a quotient

To compare two function types, conversion needs the level of each part. It has to be found for
`(fun (x : Nat) => Nat -> Bool) y` too, also under several arguments, in a function applied in the body, and
where the type stands inside another one or in a `match`. -/

private def fun588 {d n : Nat} : Tm d n := .cPi (.cNat 0) (.cBool 0)
private def eq588 (t u : Tm 0 0) : Bool := convTm (cmp := .bodyLevels) 16 .nil (d := 0) [] .nil t u (.u 0) == .ok true

#guard eq588 (.cPi (.cNat 0) (.app (.lam .nat fun588) (.var 0))) (.cPi (.cNat 0) fun588)
#guard eq588 (.cPi (.cNat 0) fun588) (.cPi (.cNat 0) (.app (.lam .nat fun588) (.var 0)))
#guard eq588 (.cSigma (.cNat 0) (.app (.lam .nat fun588) (.var 0))) (.cSigma (.cNat 0) fun588)
#guard eq588 (.cPi (.cNat 0) (.app (.lam .nat (.cSigma (.cNat 0) fun588)) (.var 0)))
  (.cPi (.cNat 0) (.cSigma (.cNat 0) fun588))
#guard eq588 (.cPi (.cNat 0) (.app (.lam .nat (.cQuot (.cNat 0) (.cUnit 0))) (.var 0)))
  (.cPi (.cNat 0) (.cQuot (.cNat 0) (.cUnit 0)))
-- Two arguments, and a function applied in the body of another.
#guard eq588 (.cPi (.cNat 0) (.app (.app (.lam .nat (.lam .bool fun588)) (.var 0)) .true)) (.cPi (.cNat 0) fun588)
#guard eq588 (.cPi (.cNat 0) (.app (.lam .nat (.app (.lam .nat fun588) (.var 0))) (.var 0))) (.cPi (.cNat 0) fun588)
-- Each of the other type formers around the function type.
private def in588 (b : {n : Nat} → Tm 0 n) (l : Lvl) : Bool :=
  convTm (cmp := .bodyLevels) 16 .nil (d := 0) [] .nil (.cPi (.cNat 0) (.app (.lam .nat b) (.var 0)))
    (.cPi (.cNat 0) b) (.u l) == .ok true
#guard in588 (.cSum fun588 (.cNat 0)) 0
#guard in588 (.cSum (.cNat 0) fun588) 0
#guard in588 (.cList fun588) 0
#guard in588 (.cTrunc fun588) 0
#guard in588 (.cPathP fun588 (.lam .nat .true) (.lam .nat .true)) 0
#guard in588 (.cId fun588 (.lam .nat .true) (.lam .nat .true)) 0
#guard in588 (.cPushout fun588 (.cNat 0) (.cEmpty 0) (.lam .empty .abort) (.lam .empty .abort)) 0
#guard in588 (.lift fun588) 1
-- A family by cases, applied to a constructor.
#guard eq588 (.cPi (.cNat 0) (.app (.lam .bool (.boolRec (.u 0) (.var 0) fun588 (.cNat 0))) .true)) (.cPi (.cNat 0) fun588)
-- In the domain.
#guard eq588 (.cPi (.app (.lam .nat fun588) .zero) (.cNat 0)) (.cPi fun588 (.cNat 0))
-- The level comes from under the binder, and the rest is still compared.
#guard !eq588 (.cPi (.cNat 0) (.app (.lam .nat fun588) (.var 0))) (.cPi (.cNat 0) (.cPi (.cNat 0) (.cNat 0)))
#guard !eq588 (.cPi (.cNat 0) (.app (.lam .nat fun588) (.var 0))) (.cPi (.cNat 0) (.cSigma (.cNat 0) (.cBool 0)))

/-! Reading a level from a body can run out of fuel where unfolding a constant would have settled the
comparison. So `checkDecl` tries it last, and still accepts these two declarations: `c X := Nat`, applied to
two types whose levels take more fuel than there is. In the second, one level can't be found with any fuel. -/

private def id588 {n : Nat} : Nat → Tm 0 n
  | 0 => .cNat 0
  | k + 1 => .app (.lam (.u 0) (.var 0)) (id588 k)
private def loop588 {n : Nat} : Tm 0 n :=
  .app (.lam .nat (.app (.var 0) (.var 0))) (.lam .nat (.app (.var 0) (.var 0)))
private def arg588 (a : {n : Nat} → Tm 0 n) : Tm 0 0 :=
  .cPi (.cNat 0) (.app (.lam .nat (.cPi a (.cBool 0))) (.var 0))
private def sig588 (a b : {n : Nat} → Tm 0 n) : Sig :=
  ((Sig.nil.snoc ⟨.pi (.u 0) (.u 0), .defDecl (.lam (.u 0) (.cNat 0)), 0⟩).snoc
    ⟨.u 0, .defDecl (arg588 a), 0⟩).snoc ⟨.u 0, .defDecl (arg588 b), 0⟩
private def decl588 : Decl :=
  ⟨.pathP (.u 0) (.app (.const 0 []) (.const 1 [])) (.app (.const 0 []) (.const 2 [])),
    .defDecl (.plam (.app (.const 0 []) (.const 1 []))), 0⟩

#guard checkSig 200 (sig588 (id588 40) (id588 41)) == .ok ()
#guard checkDecl 16 (sig588 (id588 40) (id588 41)) decl588 == .ok ()
#guard checkDecl 16 (sig588 loop588 (.cBool 0)) decl588 == .ok ()
-- D16 negative control: unequal reduced domains (`cNat 0` vs `cUnit 0`) must still be rejected.
#guard convTm 16 .nil (d := 0) [] .nil
    (.cPi (.app (.lam (.u 0) (.var 0)) (.cNat 0)) (.cEmpty 0))
    (.cPi (.cUnit 0) (.cEmpty 0)) (.u 0) == .ok false

-- D18: nested transparent definition `wrap x := succ x` mismatch must not blow up exponentially.
private def d18WrapSig : Sig :=
  .snoc (.snoc .nil
    -- #0: wrap : Nat -> Nat := fun x => succ x
    ⟨.pi .nat .nat, .defDecl (.lam .nat (.succ (.var 0))), 0⟩)
    -- #1: constZero : Nat -> Nat := fun _ => zero
    ⟨.pi .nat .nat, .defDecl (.lam .nat .zero), 0⟩

private def d18WrapN : Nat → Tm 0 0 → Tm 0 0
  | 0, t => t
  | k + 1, t => .app (.const 0) (d18WrapN k t)

#guard checkSig 16 d18WrapSig == .ok ()
#guard convTm 128 d18WrapSig (d := 0) [] .nil (d18WrapN 30 .zero) (d18WrapN 30 (.succ .zero)) .nat == .ok false
#guard convTm 128 d18WrapSig (d := 0) [] .nil (d18WrapN 30 .zero) (d18WrapN 30 .zero) .nat == .ok true
-- Positive fallback: `constZero` ignores its argument so δ-unfolding still equates unequal `wrap^20` args.
#guard convTm 128 d18WrapSig (d := 0) [] .nil
    (.app (.const 1) (d18WrapN 20 .zero)) (.app (.const 1) (d18WrapN 20 (.succ .zero))) .nat == .ok true

-- Phase 11.3b: `FastTSub.spine` multi-argument parallel β-reduction (`headTm` & `stripLazyHead`)
-- Differential checks against iterated `tsubst1`, over-applied & under-applied spines, and binder capture safety.
private def p113bSpineBody : Tm 0 4 :=
  .pair (.pair (.var 3) (.var 2)) (.pair (.var 1) (.var 0))

private def p113bSpineArgs : Array (Tm 0 1) :=
  #[.zero, .succ .zero, .var 0]

#guard p113bSpineBody.tsubstFast (.spine p113bSpineArgs rfl) ==
  ((((p113bSpineBody.tsubst1 (.var 0)).tsubst1 (.succ .zero)).tsubst1 .zero)) |> fun _ =>
  -- Check exact index mapping: 0 -> var 0, 1 -> succ zero, 2 -> zero, 3 -> var 0 (shifted down by 3 from index 3!)
  let res := p113bSpineBody.tsubstFast (.spine p113bSpineArgs rfl)
  res == .pair (.pair (.var 0) .zero) (.pair (.succ .zero) (.var 0))

-- Exact 3-arg β-spine, under-applied 2-arg β-spine, and over-applied 4-arg β-spine in `headTm` & `stripLazyHead`
private def p113bLam3 : Tm 0 0 :=
  .lam .nat (.lam .nat (.lam .nat (.pair (.var 2) (.pair (.var 1) (.var 0)))))

#guard headTm 8 true .nil (d := 0) [] .nil
    (.app (.app (.app p113bLam3 .zero) (.succ .zero)) (.succ (.succ .zero))) ==
  .ok (.pair .zero (.pair (.succ .zero) (.succ (.succ .zero))))

#guard stripLazyHead (d := 0) []
    (.app (.app (.app p113bLam3 .zero) (.succ .zero)) (.succ (.succ .zero))) ==
  .pair .zero (.pair (.succ .zero) (.succ (.succ .zero)))

-- Under-applied spine: 2 args to a 3-lam leaves the inner lambda with outer 2 args substituted in one pass
#guard stripLazyHead (d := 0) [] (.app (.app p113bLam3 .zero) (.succ .zero)) ==
  .lam .nat (.pair .zero (.pair (.succ .zero) (.var 0)))

-- Over-applied spine: 2 args to a 1-lam returning `fun y => y` reduces in `headTm` and preserves remainder in `stripLazyHead`
private def p113bId2 : Tm 0 0 := .lam (.pi .nat .nat) (.var 0)
#guard headTm 8 true .nil (d := 0) [] .nil
    (.app (.app p113bId2 (.lam .nat (.succ (.var 0)))) .zero) ==
  .ok (.succ .zero)
#guard stripLazyHead (d := 0) []
    (.app (.app p113bId2 (.lam .nat (.succ (.var 0)))) .zero) ==
  .app (.lam .nat (.succ (.var 0))) .zero

-- Negative control: order of arguments in `FastTSub.spine` is preserved (`f 0 1 ≠ f 1 0`)
#guard convTm 16 .nil (d := 0) [] .nil
    (.app (.app (.lam .nat (.lam .nat (.var 1))) .zero) (.succ .zero))
    (.succ .zero) .nat == .ok false

-- Issue #249: `withLamExpected` thunks `kNone`, so checking `k` nested `.lam` binders against
-- `some (.pi ...)` runs in `O(k)` rather than `O(2^k)` (`k = 24` would take `2^24` steps before #249).
private def nestedCheckedLamBeta : Nat → ∀ {n : Nat}, Tm 0 (n + 1)
  | 0, _ => .succ (.var 0)
  | k + 1, _ =>
      .app (.ann (.lam .nat (nestedCheckedLamBeta k)) (.pi .nat .nat)) (.succ (.var 0))

#guard checkType 16 .nil (d := 0) [] (.snoc .nil .nat) (nestedCheckedLamBeta 24) .nat == .ok ()
#guard inferType 16 .nil (d := 0) [] .nil (.lam .nat (nestedCheckedLamBeta 24)) == .ok (.pi .nat .nat)
-- Negative control: wrong expected type on the 24-deep checked `.lam` chain fails with `.typeMismatch`
#guard checkType 16 .nil (d := 0) [] (.snoc .nil .nat) (nestedCheckedLamBeta 24) .bool == .error .typeMismatch

-- Issue #125: `tyDown0` (`dimDownAt` by index arithmetic) under a dimension binder. Inside
-- `pathP`, `var 1` is the dimension being removed and `var 2` the one above it.
private def downNone : Ty 2 1 := .pathP (.el (.papp (.var 0) (.var 1))) (.var 0) (.var 0)
private def downSome : Ty 2 1 := .pathP (.el (.papp (.var 0) (.var 2))) (.var 0) (.var 0)
#guard tyDown0 downNone == none
#guard tyDown0 downSome == some (.pathP (.el (.papp (.var 0) (.var 1))) (.var 0) (.var 0))
#guard tyDown0 (Ty.el (.papp (.var 0) (.var 0)) : Ty 2 1) == none
#guard tyDown0 (Ty.el (.papp (.var 0) (.var 1)) : Ty 2 1) == some (.el (.papp (.var 0) (.var 0)))

-- Issue #327: behaviour of the reducer on branches its counted run (reverted in #355) was tested on.
private def wfGamma : Ctx 0 1 := .snoc .nil (.sum .nat .bool)
private def wfPathCtx : Ctx 0 1 := .snoc .nil (.pathP .nat .zero (.succ .zero))
private def wfSig : Sig := .snoc .nil { ty := .nat, kind := .defDecl (.natLit 3) }
-- `com` at a constant `Sum` line lowers to `fhcom` through `tyDown0`; a line that mentions the
-- dimension (`Glue` on `i = 0`) does not, and stays stuck.
private def wfComConst : Tm 0 1 := .com (.sum .nat .bool) .zero .one .cbot .abort (.var 0)
private def wfComDep : Tm 0 1 :=
  .com (.sum (.glue (.ceq (.var 0) .zero) .nat .zero .nat) .bool) .zero .one .cbot .abort (.var 0)
#guard headTm 8 true .nil [] wfGamma wfComConst ==
  .ok (.fhcom (.sum .nat .bool) .zero .one .cbot .abort (.var 0))
#guard headTm 8 true .nil [] wfGamma wfComDep == .ok wfComDep
-- `fhcom` at `Nat` with no face returns a literal cap whole.
#guard headTm 8 true .nil (d := 0) [] .nil (.fhcom .nat .zero .one .cbot .abort (.natLit 5)) ==
  .ok (.natLit 5)
-- `unglue` computes on a `glueTm` whose annotations agree after evaluation (issue #544); the
-- rest of its tests are in `FeijoaTests/Kan.lean`.
private def wfGlue (e : Tm 0 0) : Tm 0 0 := .glueTm .cbot .nat e .nat .zero (.succ .zero)
#guard headTm 8 true .nil [] .nil (.unglue .cbot .zero .nat (wfGlue .zero)) == .ok (.succ .zero)
-- A path variable at endpoint `0` reduces to its boundary through neutral type synthesis.
#guard headTm 8 true .nil [] wfPathCtx (.papp (.var 0) .zero) == .ok .zero
-- δ-unfolding checks the level arity: right arity unfolds, wrong arity is stuck.
#guard headTm 8 true wfSig (d := 0) [] .nil (.const 0 []) == .ok (.natLit 3)
#guard headTm 8 true wfSig (d := 0) [] .nil (.const 0 [.zero]) == .ok (.const 0 [.zero])
#guard headTm 8 false wfSig (d := 0) [] .nil (.const 0 []) == .ok (.const 0 [])
-- Fuel: a step with zero fuel is out of fuel, and `El` of a code decodes.
#guard headTm 0 true .nil (d := 0) [] .nil (.fst (.pair .zero .zero)) == .outOfFuel .whnf
#guard headTy 4 .nil (d := 0) [] .nil (.el (.cNat .zero)) == .ok .nat

end Feijoa.Kernel.Tests
