import Feijoa.Kernel
import Feijoa.Extract.Residualize.EntryDefs
import Feijoa.Model

/-! ## Fragment `F3` Tests: Predicative Tarski Universes, `Glue`, and Computational Univalence -/

-- The guards below compare the annotations of `unglue` and `glueTm` after evaluation (`GlueCmp`).
attribute [local instance] Feijoa.Kernel.GlueCmp.evaluated

namespace Feijoa.F3.Tests

open Feijoa.Syntax
open Feijoa.Kernel

private abbrev nil0 : Ctx 0 0 := .nil

-- 1. Universe hierarchy & stratification
#guard checkTyWf 16 .nil [] nil0 (.u 0) = .ok ()
#guard checkTyWf 16 .nil [] nil0 (.u 1) = .ok ()
#guard checkType 16 .nil [] nil0 (.cEmpty 0) (.u 0) = .ok ()
#guard checkType 16 .nil [] nil0 (.cUnit 0) (.u 0) = .ok ()
-- Kernel-checked witness (#54): the kernel checker accepts a universe code.
example : checkType 16 .nil [] nil0 (.cBool 0) (.u 0) = .ok () := rfl
#guard checkType 16 .nil [] nil0 (.cNat 0) (.u 0) = .ok ()
#guard checkType 16 .nil [] nil0 (.cU 1 0) (.u 1) = .ok ()
#guard checkType 16 .nil [] nil0 (.cU 2 1) (.u 2) = .ok ()
-- Kernel-checked witness (#54): the kernel checker rejects `U 0 : U 0`.
example : inferType 16 .nil [] nil0 (.cU 0 0) = .error .invalidUniverseLevel := rfl
#guard inferType 16 .nil [] nil0 (.cU 1 2) = .error .invalidUniverseLevel
#guard checkType 16 .nil [] nil0 (.cSum (.cBool 0) (.cNat 1)) (.u 0) = .error .typeMismatch

-- 2. `El` decoding across all 10 code constructors & neutral `El (lift a) ≡ El a`
#guard convTy 16 .nil [] nil0 (.el (.cEmpty 0)) .empty = .ok true
#guard convTy 16 .nil [] nil0 (.el (.cUnit 0)) .unit = .ok true
#guard convTy 16 .nil [] nil0 (.el (.cBool 0)) .bool = .ok true
#guard convTy 16 .nil [] nil0 (.el (.cNat 0)) .nat = .ok true
#guard convTy 16 .nil [] nil0 (.el (.cU 1 0)) (.u 0) = .ok true
#guard convTy 16 .nil [] nil0 (.el (.cPi (.cBool 0) (.cNat 0))) (.pi .bool .nat) = .ok true
#guard convTy 16 .nil [] nil0 (.el (.cSum (.cBool 0) (.cUnit 0))) (.sum .bool .unit) = .ok true
#guard convTy 16 .nil [] nil0 (.el (.cSigma (.cNat 0) (.cBool 0))) (.sigma .nat .bool) = .ok true
#guard convTy 16 .nil [] nil0 (.el (.cPathP (.cBool 0) .true .true)) (.pathP .bool .true .true) = .ok true
#guard
    let φ : Cof 1 := .ceq (.var 0) .zero
    convTy 32 .nil [] (.nil : Ctx 1 0)
      (.el (.cGlue φ (.cNat 0) (idEquiv .nat) (.cNat 0)))
      (.glue φ .nat (idEquiv .nat) .nat) = .ok true
#guard
    convTy 16 .nil [] (.snoc nil0 (.u 0)) (.el (.lift (.var 0))) (.el (.var 0)) = .ok true

-- 3. `lift` cumulativity & commutation equations for all 10 code constructors
#guard checkType 16 .nil [] nil0 (.lift (.cBool 0)) (.u 1) = .ok ()
#guard convTm 16 .nil [] nil0 (.lift (.cEmpty 0)) (.cEmpty 1) (.u 1) = .ok true
#guard convTm 16 .nil [] nil0 (.lift (.cUnit 0)) (.cUnit 1) (.u 1) = .ok true
#guard convTm 16 .nil [] nil0 (.lift (.cBool 0)) (.cBool 1) (.u 1) = .ok true
#guard convTm 16 .nil [] nil0 (.lift (.cNat 0)) (.cNat 1) (.u 1) = .ok true
#guard convTm 16 .nil [] nil0 (.lift (.cU 1 0)) (.cU 2 0) (.u 2) = .ok true
#guard
    convTm 16 .nil [] nil0 (.lift (.cSum (.cBool 0) (.cNat 0))) (.cSum (.cBool 1) (.cNat 1)) (.u 1) = .ok true
#guard
    convTm 16 .nil [] nil0 (.lift (.cPi (.cBool 0) (.cNat 0))) (.cPi (.cBool 1) (.cNat 1)) (.u 1) = .ok true
#guard
    convTm 16 .nil [] nil0 (.lift (.cSigma (.cBool 0) (.cNat 0))) (.cSigma (.cBool 1) (.cNat 1)) (.u 1) = .ok true
#guard
    convTm 16 .nil [] nil0 (.lift (.cPathP (.cBool 0) .true .true)) (.cPathP (.cBool 1) .true .true) (.u 1) = .ok true
#guard
    let φ : Cof 1 := .ceq (.var 0) .zero
    convTm 32 .nil [] (.nil : Ctx 1 0)
      (.lift (.cGlue φ (.cNat 0) (idEquiv .nat) (.cNat 0)))
      (.cGlue φ (.cNat 1) (idEquiv .nat) (.cNat 1))
      (.u 1) = .ok true

-- 4. `idEquiv` checks at `equivTy A A`
#guard checkType 32 .nil [] nil0 (idEquiv .bool) (equivTy .bool .bool) = .ok ()
#guard checkType 32 .nil [] nil0 (idEquiv .nat) (equivTy .nat .nat) = .ok ()

-- 5. `Glue`, `glueTm`, `unglue` formation, face reduction, β, and η
#guard checkTyWf 32 .nil [] nil0 (.glue .ctop .nat (idEquiv .nat) .nat) = .ok ()
#guard convTy 32 .nil [] nil0 (.glue .ctop .nat (idEquiv .nat) .nat) .nat = .ok true
#guard checkTyWf 32 .nil [] nil0 (.glue .cbot .bool (idEquiv .bool) .nat) = .ok ()
#guard
    let g := Tm.glueTm .cbot .bool (idEquiv .bool) .nat .abort .zero
    checkType 32 .nil [] nil0 g (.glue .cbot .bool (idEquiv .bool) .nat) = .ok ()
#guard
    let g := Tm.glueTm .cbot .bool (idEquiv .bool) .nat .abort .zero
    convTm 32 .nil [] nil0 (.unglue .cbot (idEquiv .bool) .nat g) .zero .nat = .ok true
#guard
    let g := Tm.glueTm .ctop .nat (idEquiv .nat) .nat .zero .zero
    convTm 32 .nil [] nil0 g .zero .nat = .ok true
-- Open `Glue` η equation: `g ≡ glueTm φ T e B g (unglue φ e B g)`
#guard
    let φ : Cof 1 := .ceq (.var 0) .zero
    let G : Ty 1 0 := .glue φ .nat (idEquiv .nat) .nat
    let Γ : Ctx 1 1 := .snoc .nil G
    convTm 32 .nil [] Γ (.var 0)
      (.glueTm φ .nat (idEquiv .nat) .nat (.var 0) (.unglue φ (idEquiv .nat) .nat (.var 0)))
      G.tshift = .ok true

-- 6. Computational Univalence: `not : Bool → Bool` as a certified equivalence `negEquiv`
private def notTm {d n : Nat} : Tm d n :=
  .lam .bool (.boolRec .bool (.var 0) .false .true)

private def notNotEq {d n : Nat} (b : Tm d n) : Tm d n :=
  .boolRec (.pathP .bool (.app notTm (.app notTm (.var 0))) (.var 0)) b (.plam .true) (.plam .false)

-- Fiber contraction for `y = true` (center `false`) and `y = false` (center `true`)
private def negFiberContr (yCenter yVal : Tm 0 0) : Tm 0 0 :=
  let fib0 : Ty 0 0 := hfiber .bool .bool notTm yVal
  let mkPath : Tm 0 2 :=
    let p : Tm 0 2 := .var 0
    let φi : Cof 2 := .cor (.ceq (.var 1) .zero) (.ceq (.var 1) .one)
    let qSq : Tm 2 2 :=
      Tm.hcom .bool .one (.var 0) φi
        (.split (.ceq (.var 2) .zero) yVal.closedShift
                (.ceq (.var 2) .one) (.papp p.dshift.dshift.dshift (.var 0)))
        yVal.closedShift
    let qSq0 : Tm 1 2 :=
      Tm.hcom .bool .one .zero (.cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one))
        (.split (.ceq (.var 1) .zero) yVal.closedShift
                (.ceq (.var 1) .one) (.papp p.dshift.dshift (.var 0)))
        yVal.closedShift
    let xLine : Tm 1 2 := .app notTm qSq0
    let φij : Cof 2 :=
      .cor (.cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one))
           (.cor (.ceq (.var 1) .zero) (.ceq (.var 1) .one))
    let tubeIJ : Tm 3 2 :=
      .split (.cor (.ceq (.var 1) .zero) (.ceq (.var 1) .one))
        (.split (.ceq (.var 1) .zero) (.papp (notNotEq qSq0.dshift.dshift) (.var 0))
                (.ceq (.var 1) .one) yVal.closedShift)
        (.cor (.ceq (.var 2) .zero) (.ceq (.var 2) .one))
        (.split (.ceq (.var 2) .zero) yVal.closedShift
                (.ceq (.var 2) .one) (.papp p.dshift.dshift.dshift (.var 1)))
    let qSq' : Tm 2 2 := Tm.hcom .bool .one .zero φij tubeIJ qSq
    .plam (.pair xLine (.plam qSq'))
  let motive : Ty 0 2 :=
    .pi (.pathP .bool (.app notTm (.var 0)) yVal.closedShift)
      (.pathP fib0.closedShift
        (.pair yCenter.closedShift (.plam yVal.closedShift))
        (.pair (.var 1) (.var 0)))
  let contrFn : Tm 0 0 :=
    .lam fib0
      (.app (.boolRec motive (.fst (.var 0))
              (.lam (.pathP .bool (.app notTm .true) yVal.closedShift) mkPath)
              (.lam (.pathP .bool (.app notTm .false) yVal.closedShift) mkPath))
            (.snd (.var 0)))
  .pair (.pair yCenter (.plam yVal.closedShift)) contrFn

private def negEquiv : Tm 0 0 :=
  .pair notTm
    (.lam .bool
      (.boolRec (isContr (hfiber .bool .bool notTm (.var 0)))
        (.var 0)
        (negFiberContr .false .true).tshift
        (negFiberContr .true .false).tshift))

-- Signature storing `const 0 = negEquiv : Bool ≃ Bool` and `const 1 = uaNeg : PathP (_. U 0) cBool cBool`
private def uaNegViaConst : Tm 0 0 :=
  .plam
    (.cGlue (.cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one))
      (.cBool 0)
      (.split (.ceq (.var 0) .zero) (.const 0)
              (.ceq (.var 0) .one) (idEquiv .bool).dshift)
      (.cBool 0))

private def f3Sig : Sig :=
  .snoc
    (.snoc .nil ⟨equivTy .bool .bool, .defDecl negEquiv, 0⟩)
    ⟨.pathP (.u 0) (.cBool 0) (.cBool 0), .defDecl uaNegViaConst, 0⟩

-- Full-signature check of `negEquiv` and `uaNeg`. Run by `#guard` (#54); `listSig_wf` in
-- `FeijoaTests/F4.lean` keeps `checkSig_sound` kernel-checked and applies the model to it.
#guard checkSig 32 f3Sig = .ok ()

-- Forward Computational Univalence β-computation (`0 → 1`):
-- transporting `true` along `ua negEquiv` computes to `false`, and `false` computes to `true`!
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
#guard
    let transportTrue : Tm 0 0 := Tm.coe (.el (.papp (.const 1) (.var 0))) .zero .one .true
    convTm 32 f3Sig [] nil0 transportTrue .false .bool = .ok true

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
#guard
    let transportFalse : Tm 0 0 := Tm.coe (.el (.papp (.const 1) (.var 0))) .zero .one .false
    convTm 32 f3Sig [] nil0 transportFalse .true .bool = .ok true

-- Reverse Computational Univalence (`1 → 0`, exercising `contrExtend` / `wglue` / `negFiberContr`!):
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
#guard
    let revTrue : Tm 0 0 := Tm.coe (.el (.papp (.const 1) (.var 0))) .one .zero .true
    convTm 32 f3Sig [] nil0 revTrue .false .bool = .ok true

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
#guard
    let revFalse : Tm 0 0 := Tm.coe (.el (.papp (.const 1) (.var 0))) .one .zero .false
    convTm 32 f3Sig [] nil0 revFalse .true .bool = .ok true

-- 7. `coe` in `Π` along `uaNeg`: transporting `λ (_ : Bool). true` across `El (uaNeg @ i) → El (uaNeg @ i)`
-- flips its result to `false`!
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
#guard
    let uaTy : Ty 1 0 := .el (.papp (.const 1) (.var 0))
    let piLine : Ty 1 0 := .pi uaTy uaTy.tshift
    let constTrue : Tm 0 0 := .lam .bool .true
    let transported : Tm 0 0 := Tm.coe piLine .zero .one constTrue
    convTm 32 f3Sig [] nil0 (.app transported .true) .false .bool = .ok true

-- 8. `com` in `U 0`: typing, face reduction, and `coe` along `com` in `U 0` (Angiuli et al. §2.12).
-- `cUClosed` constructs symmetry of `uaNeg` in `U 0` via `com`; its endpoints at `i = 0, 1`
-- reduce to `cBool 0` (`El ≡ Bool`), and transporting along `El cUClosed` flips `Bool`!
private def cUClosed : Tm 1 0 :=
  .com (.u 0) .zero .one (.cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one))
    (.split (.ceq (.var 1) .zero) (.papp (.const 1) (.var 0))
            (.ceq (.var 1) .one) (.cBool 0))
    (.cBool 0)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
#guard checkType 32 f3Sig [] (.nil : Ctx 1 0) cUClosed (.u 0) = .ok ()

#guard
    convTy 32 .nil [] nil0
      (.el (.com (.u 0) .zero .one .ctop (.cNat 0) (.cNat 0))) .nat = .ok true

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
#guard
    convTm 32 f3Sig [] nil0 (Tm.coe (.el cUClosed) .zero .one .true) .false .bool = .ok true

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
#guard
    convTm 32 f3Sig [] nil0 (Tm.coe (.el cUClosed) .zero .one .false) .true .bool = .ok true

-- 9. `M3.5` Stage 1 `F3` static `Glue`/`ua` residualization, `∀ i` refutation, and `--lift-bool`.
#guard
    Feijoa.Extract.isRefutable0 (.call (.cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one))) = true

private def f3ExtractSig : Sig :=
  let uaLine : Ty 1 1 := .el (.papp (.const 1) (.var 0))
  let negByUABody : Tm 0 0 := .lam .bool (Tm.coe uaLine .zero .one (.var 0))
  let negByUARevBody : Tm 0 0 := .lam .bool (Tm.coe uaLine .one .zero (.var 0))
  let pathTy : Ty 1 3 := .pathP (.u 0) (.cBool 0) (.cBool 0)
  let dynLine : Ty 1 2 :=
    .el (.papp (.boolRec pathTy (.var 1) (.plam (.cBool 0)) (.const 1)) (.var 0))
  let dynUABody : Tm 0 0 := .lam .bool (.lam .bool (Tm.coe dynLine .zero .one (.var 0)))
  let s2 := f3Sig.snoc ⟨.pi .bool .bool, .defDecl negByUABody, 0⟩
  let s3 := s2.snoc ⟨.pi .bool .bool, .defDecl negByUARevBody, 0⟩
  s3.snoc ⟨.pi .bool (.pi .bool .bool), .defDecl dynUABody, 0⟩

-- `negByUA` (decl 2) residualizes in strict mode and computes Boolean negation.
#guard
    (match Feijoa.Extract.extractToIR 64 f3ExtractSig 2 with
     | .ok prog =>
         match h : prog.sig with
         | ⟨[.bool], .bool⟩ =>
             let f : Bool → Bool := (h ▸ prog.ir).eval ()
             f true == false && f false == true
         | _ => false
     | .error _ => false) = true

-- `negByUARev` (decl 3) residualizes in strict mode (reverse `Glue` transport) and computes negation.
#guard
    (match Feijoa.Extract.extractToIR 64 f3ExtractSig 3 with
     | .ok prog =>
         match h : prog.sig with
         | ⟨[.bool], .bool⟩ =>
             let f : Bool → Bool := (h ▸ prog.ir).eval ()
             f true == false && f false == true
         | _ => false
     | .error _ => false) = true

-- `dynUA` (decl 4) is rejected in strict mode, and succeeds under `liftBool = true`!
#guard
    (match Feijoa.Extract.extractToIR 64 f3ExtractSig 4 with
     | .error (.liveCubicalOp _) => true
     | _ => false) = true

#guard
    (match Feijoa.Extract.extractToIRWith 64 f3ExtractSig 4 true with
     | .ok prog =>
         match h : prog.sig with
         | ⟨[.bool, .bool], .bool⟩ =>
             let f : Bool → Bool → Bool := (h ▸ prog.ir).eval ()
             f true true == true && f true false == false &&
             f false true == false && f false false == true
         | _ => false
     | .error _ => false) = true

-- 10. Issue #147: Complete 0-dimensional cofibration refutation (`isRefutable0` via `entailsDec`)
-- and static `Glue` extraction under compound / nested universal cofibrations.
#guard
    -- Counterexample 1 from #147: ∀ i. ((i = 0 ∧ ⊤) ∨ (i = 1 ∧ ⊤))
    Feijoa.Extract.isRefutable0
      (.call (.cor (.cand (.ceq (.var 0) .zero) .ctop) (.cand (.ceq (.var 0) .one) .ctop))) = true

#guard
    -- Counterexample 2 from #147: ∀ j. ∀ i. (j = 0 ∨ j = 1)
    Feijoa.Extract.isRefutable0
      (.call (.call (.cor (.ceq (.var 1) .zero) (.ceq (.var 1) .one)))) = true

-- Negative controls: consistent 0-dimensional cofibrations are never refuted.
#guard Feijoa.Extract.isRefutable0 (.ceq .zero .zero) = false
#guard Feijoa.Extract.isRefutable0 (.call (.ceq (.var 0) (.var 0))) = false

-- Issue #503: `extLiveTube` drops the tube of a composition only when its face cannot hold. A face
-- that holds for some value of a dimension keeps its tube.
#guard ([.cbot, .cand (.ceq (.var 0) .zero) (.ceq (.var 0) .one), .call (.ceq (.var 0) .zero)]
  : List (Cof 1)).all fun φ => Feijoa.Extract.extLiveTube φ (n := 0) .tt == Feijoa.Extract.droppedTube
#guard ([.ctop, .ceq (.var 0) .zero, .cor .cbot (.ceq (.var 0) .one)]
  : List (Cof 1)).all fun φ => Feijoa.Extract.extLiveTube φ (n := 0) .tt == .tt
-- The reducer compares the two equivalences of `unglue` and `glueTm` only when neither has a dropped
-- tube. `whole` finds a dropped tube at any depth, in terms and in types. An `abort` from the source, alone
-- or in one branch of a split, is not a dropped tube.
#guard ([.pair .tt Feijoa.Extract.droppedTube, .lam (.el Feijoa.Extract.droppedTube) .tt,
  .com .bool .zero .one .cbot Feijoa.Extract.droppedTube .true] : List (Tm 0 0)).all (!·.whole)
#guard ([.abort, .com .bool .zero .one .cbot .abort .true, .split .ctop .tt .cbot .abort]
  : List (Tm 0 0)).all (·.whole)
#guard (Feijoa.Extract.extWhnfTm 5 f3ExtractSig (.unglue .cbot Feijoa.Extract.droppedTube .bool
    (.glueTm .cbot .bool Feijoa.Extract.droppedTube .bool .tt .true) : Tm 0 0)) ==
  some (.unglue .cbot Feijoa.Extract.droppedTube .bool
    (.glueTm .cbot .bool Feijoa.Extract.droppedTube .bool .tt .true))
#guard Feijoa.Extract.extWhnfTm 5 f3ExtractSig (.unglue .cbot .tt .bool
    (.glueTm .cbot .bool .tt .bool .tt .true) : Tm 0 0) == some .true

-- Issue #124: `extCofSatIdBool` compares dimensions
-- with the flat `Dim.beq`, which agrees with `decide` on every pair, and short-circuits `∨`/`∧`.
#guard (let ds : List (Dim 2) := [.zero, .one, .var 0, .var 1]
  ds.all fun r => ds.all fun s => Dim.beq r s == decide (r = s))
#guard Feijoa.Extract.extCofSatIdBool (d := 2) (.ceq (.var 1) (.var 1)) = true
#guard Feijoa.Extract.extCofSatIdBool (d := 2) (.ceq (.var 0) (.var 1)) = false
#guard Feijoa.Extract.extCofSatIdBool (d := 1) (.ceq (.var 0) .zero) = false
#guard Feijoa.Extract.extCofSatIdBool (d := 0) (.cor .cbot (.call (.ceq (.var 0) (.var 0)))) = true
#guard Feijoa.Extract.extCofSatIdBool (d := 0) (.cand .ctop (.ceq .one .zero)) = false

-- Compound-boundary `uaNegCompound`: `.cGlue ((i = 0 ∧ ⊤) ∨ (i = 1 ∧ ⊤)) ...`
-- Previously failed in `extractToIR` with `.liveCubicalOp` because `stripFresh0Aux` stopped at `.cand`.
private def uaNegCompound : Tm 0 0 :=
  let φ0 : Cof 1 := .cand (.ceq (.var 0) .zero) .ctop
  let φ1 : Cof 1 := .cand (.ceq (.var 0) .one) .ctop
  .plam
    (.cGlue (.cor φ0 φ1)
      (.cBool 0)
      (.split φ0 (.const 0) φ1 (idEquiv .bool).dshift)
      (.cBool 0))

private def uaNegCompoundDecl : Decl :=
  ⟨.pathP (.u 0) (.cBool 0) (.cBool 0), .defDecl uaNegCompound, 0⟩

private def negCompoundDecl : Decl :=
  ⟨.pi .bool .bool, .defDecl (.lam .bool (Tm.coe (.el (.papp (.const 2) (.var 0))) .zero .one (.var 0))), 0⟩

private def badTubeDecl : Decl :=
  ⟨.pi (.pathP .bool .true .false) .bool,
   .defDecl (.lam (.pathP .bool .true .false)
     (.com .bool .zero .one (.call (.ceq (.var 0) (.var 0)))
       (.papp (.var 0) (.var 0)) .true)), 0⟩

private def f3CompoundSig : Sig :=
  ((f3Sig.snoc uaNegCompoundDecl).snoc negCompoundDecl).snoc badTubeDecl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
#guard checkDecl 32 f3Sig uaNegCompoundDecl = .ok ()
#guard checkDecl 32 (f3Sig.snoc uaNegCompoundDecl) negCompoundDecl = .ok ()
#guard checkDecl 32 ((f3Sig.snoc uaNegCompoundDecl).snoc negCompoundDecl) badTubeDecl = .ok ()

#guard
    (match Feijoa.Extract.extractToIR 64 f3CompoundSig 3 with
     | .ok prog =>
         match h : prog.sig with
         | ⟨[.bool], .bool⟩ =>
             let f : Bool → Bool := (h ▸ prog.ir).eval ()
             f true == false && f false == true
         | _ => false
     | .error _ => false) = true

-- Negative control: consistent universal tube with live path application still rejects with `.liveCubicalOp`.
#guard
    (match Feijoa.Extract.extractToIR 64 f3CompoundSig 4 with
     | .error (.liveCubicalOp _) => true
     | _ => false) = true

end Feijoa.F3.Tests
