import Feijoa.Frontend.Surface.ElabIR.HintSound
import Feijoa.Frontend.Resolve.Elab.Sound

/-!
# Surface Elaboration IR De Bruijn Binder-Capture Freedom (`Feijoa.Frontend.Surface.ElabIR.EmitSound`)

Proves `etmToCoreExpr_elabTy_binding` and `etmToCoreExpr_elabTm_binding` for issue `#150`
(strictly within `[propext, Quot.sound]`, zero `Classical.choice`):
whenever `etmToCoreExpr` emits `s` under `(dNames, tNames)` and core `elabTy`/`elabTm` elaborates
`s` under `(dNames, tNames)`, the resulting core `Ty`/`Tm` satisfies `ETmMatchesTy`/`ETmMatchesTm`
across all `ETm` constructors (including unvalidated `theorem` and `opaque` bodies).
-/

namespace Feijoa.Frontend.Surface

open Feijoa.Syntax
open Feijoa.Kernel
open Feijoa.Frontend

private theorem elabLvls_length {lctx : List Name} :
    ∀ {sls : List SLvl} {ls : List Lvl}, ElabLvls lctx sls ls → ls.length = sls.length
  | _, _, .nil => rfl
  | _, _, .cons _ hRest => by simp only [List.length_cons, elabLvls_length hRest]

private theorem elabDim_toCore_of_edimCaptured_none {dNames : List Name} :
    ∀ {r : EDim} {dr : Dim dNames.length},
      edimCaptured dNames r = none →
      ElabDim dNames (edimToSDim dNames r) dr →
      r.toCore dNames.length = some dr
  | .zero, _, _, hElab => by cases hElab; rfl
  | .one, _, _, hElab => by cases hElab; rfl
  | .var i, _, hCap, hElab => by
      dsimp only [edimCaptured] at hCap
      obtain ⟨hLt, hLoc⟩ := lookupLocal_of_idxCaptureErr_none hCap
      dsimp only [edimToSDim] at hElab
      cases hElab with
      | var hL =>
          rw [hLoc] at hL
          injection hL with hEq; subst hEq
          simp [EDim.toCore, hLt]

private theorem elabDim_of_edimToSDimChecked {mod : ModName} {decl : Name} {sp : Span}
    {dNames : List Name} {r : EDim} {sr : SDim} {dr : Dim dNames.length}
    (h : edimToSDimChecked mod decl sp dNames r = .ok sr)
    (hElab : ElabDim dNames sr dr) :
    r.toCore dNames.length = some dr := by
  dsimp only [edimToSDimChecked] at h
  cases hc : edimCaptured dNames r with
  | some _ => rw [hc] at h; cases h
  | none =>
      rw [hc] at h
      injection h with hs; subst hs
      exact elabDim_toCore_of_edimCaptured_none hc hElab

private theorem elabCof_toCore_of_ecofCaptured_none :
    ∀ {dNames : List Name} {φ : ECof} {cφ : Cof dNames.length},
      ecofCaptured dNames φ = none →
      ElabCof dNames (ecofToSCof dNames φ) cφ →
      φ.toCore dNames.length = some cφ
  | dNames, .eq r s, _, hCap, hElab => by
      dsimp only [ecofCaptured] at hCap
      cases hr : edimCaptured dNames r with
      | some _ => rw [hr] at hCap; cases hCap
      | none =>
          rw [hr] at hCap
          cases hElab with
          | eq hR hS =>
              dsimp only [ECof.toCore, Bind.bind, Option.bind, Pure.pure]
              rw [elabDim_toCore_of_edimCaptured_none hr hR,
                  elabDim_toCore_of_edimCaptured_none hCap hS]
  | dNames, .or a b, _, hCap, hElab => by
      dsimp only [ecofCaptured] at hCap
      cases ha : ecofCaptured dNames a with
      | some _ => rw [ha] at hCap; cases hCap
      | none =>
          rw [ha] at hCap
          cases hElab with
          | or hA hB =>
              dsimp only [ECof.toCore, Bind.bind, Option.bind, Pure.pure]
              rw [elabCof_toCore_of_ecofCaptured_none ha hA,
                  elabCof_toCore_of_ecofCaptured_none hCap hB]
  | dNames, .and a b, _, hCap, hElab => by
      dsimp only [ecofCaptured] at hCap
      cases ha : ecofCaptured dNames a with
      | some _ => rw [ha] at hCap; cases hCap
      | none =>
          rw [ha] at hCap
          cases hElab with
          | and hA hB =>
              dsimp only [ECof.toCore, Bind.bind, Option.bind, Pure.pure]
              rw [elabCof_toCore_of_ecofCaptured_none ha hA,
                  elabCof_toCore_of_ecofCaptured_none hCap hB]
  | dNames, .all a, _, hCap, hElab => by
      dsimp only [ecofCaptured] at hCap
      cases hElab with
      | all hA =>
          dsimp only [ECof.toCore, Bind.bind, Option.bind, Pure.pure]
          have ih := elabCof_toCore_of_ecofCaptured_none hCap hA
          dsimp only [List.length_cons] at ih
          rw [ih]

private theorem elabCof_of_ecofToSCofChecked {mod : ModName} {decl : Name} {sp : Span}
    {dNames : List Name} {φ : ECof} {sφ : SCof} {cφ : Cof dNames.length}
    (h : ecofToSCofChecked mod decl sp dNames φ = .ok sφ)
    (hElab : ElabCof dNames sφ cφ) :
    φ.toCore dNames.length = some cφ := by
  dsimp only [ecofToSCofChecked] at h
  cases hc : ecofCaptured dNames φ with
  | some _ => rw [hc] at h; cases h
  | none =>
      rw [hc] at h
      injection h with hs; subst hs
      exact elabCof_toCore_of_ecofCaptured_none hc hElab

mutual
  /-- Exact structural and de Bruijn binding correspondence between `ETm` and core `Ty d n` (`#150`). -/
  inductive ETmMatchesTy (syms : List SymEntry) (curMod : ModName) (impMods : List ModName) :
      (d n : Nat) → ETm → Ty d n → Prop where
    | empty {d n} : ETmMatchesTy syms curMod impMods d n (.leaf .empty) .empty
    | unit {d n} : ETmMatchesTy syms curMod impMods d n (.leaf .unit) .unit
    | bool {d n} : ETmMatchesTy syms curMod impMods d n (.leaf .bool) .bool
    | nat {d n} : ETmMatchesTy syms curMod impMods d n (.leaf .nat) .nat
    | s1 {d n} : ETmMatchesTy syms curMod impMods d n (.leaf .s1) .s1
    | u {d n el cl} : ETmMatchesTy syms curMod impMods d n (.leaf (.u el)) (.u cl)
    | el {d n ea ca} :
        ETmMatchesTm syms curMod impMods d n ea ca →
        ETmMatchesTy syms curMod impMods d n (.unOp .el ea) (.el ca)
    | list {d n eA cA} :
        ETmMatchesTy syms curMod impMods d n eA cA →
        ETmMatchesTy syms curMod impMods d n (.unOp .list eA) (.list cA)
    | susp {d n eA cA} :
        ETmMatchesTy syms curMod impMods d n eA cA →
        ETmMatchesTy syms curMod impMods d n (.unOp .susp eA) (.susp cA)
    | trunc {d n eA cA} :
        ETmMatchesTy syms curMod impMods d n eA cA →
        ETmMatchesTy syms curMod impMods d n (.unOp .trunc eA) (.trunc cA)
    | sum {d n eA eB cA cB} :
        ETmMatchesTy syms curMod impMods d n eA cA →
        ETmMatchesTy syms curMod impMods d n eB cB →
        ETmMatchesTy syms curMod impMods d n (.binOp .sum eA eB) (.sum cA cB)
    | pi {d n mode x eA eB cA cB} :
        ETmMatchesTy syms curMod impMods d n eA cA →
        ETmMatchesTy syms curMod impMods d (n + 1) eB cB →
        ETmMatchesTy syms curMod impMods d n (.pi mode x eA eB) (.pi cA cB)
    | sigma {d n x eA eB cA cB} :
        ETmMatchesTy syms curMod impMods d n eA cA →
        ETmMatchesTy syms curMod impMods d (n + 1) eB cB →
        ETmMatchesTy syms curMod impMods d n (.sigma x eA eB) (.sigma cA cB)
    | pathP {d n i eA ea0 ea1 cA ca0 ca1} :
        ETmMatchesTy syms curMod impMods (d + 1) n eA cA →
        ETmMatchesTm syms curMod impMods d n ea0 ca0 →
        ETmMatchesTm syms curMod impMods d n ea1 ca1 →
        ETmMatchesTy syms curMod impMods d n (.pathP i eA ea0 ea1) (.pathP cA ca0 ca1)
    | glue {d n eφ eT ee eB cφ cT ce cB} :
        eφ.toCore d = some cφ →
        ETmMatchesTy syms curMod impMods d n eT cT →
        ETmMatchesTm syms curMod impMods d n ee ce →
        ETmMatchesTy syms curMod impMods d n eB cB →
        ETmMatchesTy syms curMod impMods d n (.glue eφ eT ee eB) (.glue cφ cT ce cB)
    | id {d n eA ea0 ea1 cA ca0 ca1} :
        ETmMatchesTy syms curMod impMods d n eA cA →
        ETmMatchesTm syms curMod impMods d n ea0 ca0 →
        ETmMatchesTm syms curMod impMods d n ea1 ca1 →
        ETmMatchesTy syms curMod impMods d n (.id eA ea0 ea1) (.id cA ca0 ca1)
    | quot {d n eA x y eR cA cR} :
        ETmMatchesTy syms curMod impMods d n eA cA →
        ETmMatchesTy syms curMod impMods d (n + 2) eR cR →
        ETmMatchesTy syms curMod impMods d n (.quot eA x y eR) (.quot cA cR)
    | pushout {d n eA eB eC ef eg cA cB cC cf cg} :
        ETmMatchesTy syms curMod impMods d n eA cA →
        ETmMatchesTy syms curMod impMods d n eB cB →
        ETmMatchesTy syms curMod impMods d n eC cC →
        ETmMatchesTm syms curMod impMods d n ef cf →
        ETmMatchesTm syms curMod impMods d n eg cg →
        ETmMatchesTy syms curMod impMods d n (.pushout eA eB eC ef eg) (.pushout cA cB cC cf cg)

  /-- Exact structural and de Bruijn binding correspondence between `ETm` and core `Tm d n` (`#150`). -/
  inductive ETmMatchesTm (syms : List SymEntry) (curMod : ModName) (impMods : List ModName) :
      (d n : Nat) → ETm → Tm d n → Prop where
    | lvar {d n idx} (h : idx < n) :
        ETmMatchesTm syms curMod impMods d n (.lvar idx) (.var ⟨idx, h⟩)
    | gvar_unqual {d n nm els c cls} :
        ResolvesGlobal syms curMod impMods nm c →
        cls.length = els.length →
        ETmMatchesTm syms curMod impMods d n (.leaf (.gvar none nm els)) (.const c cls)
    | gvar_qual {d n m nm els c cls} :
        ResolvesQualGlobal syms curMod impMods m nm c →
        cls.length = els.length →
        ETmMatchesTm syms curMod impMods d n (.leaf (.gvar (some m) nm els)) (.const c cls)
    | tt {d n} : ETmMatchesTm syms curMod impMods d n (.leaf .tt) .tt
    | true {d n} : ETmMatchesTm syms curMod impMods d n (.leaf .true) .true
    | false {d n} : ETmMatchesTm syms curMod impMods d n (.leaf .false) .false
    | zero {d n} : ETmMatchesTm syms curMod impMods d n (.leaf .zero) .zero
    | natLit {d n k} : ETmMatchesTm syms curMod impMods d n (.leaf (.natLit k)) (.natLit k)
    | nil {d n} : ETmMatchesTm syms curMod impMods d n (.leaf .nil) .nil
    | base {d n} : ETmMatchesTm syms curMod impMods d n (.leaf .base) .base
    | north {d n} : ETmMatchesTm syms curMod impMods d n (.leaf .north) .north
    | south {d n} : ETmMatchesTm syms curMod impMods d n (.leaf .south) .south
    | abort {d n} : ETmMatchesTm syms curMod impMods d n (.leaf .abort) .abort
    | cEmpty {d n el cl} : ETmMatchesTm syms curMod impMods d n (.leaf (.cEmpty el)) (.cEmpty cl)
    | cUnit {d n el cl} : ETmMatchesTm syms curMod impMods d n (.leaf (.cUnit el)) (.cUnit cl)
    | cBool {d n el cl} : ETmMatchesTm syms curMod impMods d n (.leaf (.cBool el)) (.cBool cl)
    | cNat {d n el cl} : ETmMatchesTm syms curMod impMods d n (.leaf (.cNat el)) (.cNat cl)
    | cS1 {d n el cl} : ETmMatchesTm syms curMod impMods d n (.leaf (.cS1 el)) (.cS1 cl)
    | cU {d n el ej cl cj} : ETmMatchesTm syms curMod impMods d n (.leaf (.cU el ej)) (.cU cl cj)
    | lift {d n ea ca} :
        ETmMatchesTm syms curMod impMods d n ea ca →
        ETmMatchesTm syms curMod impMods d n (.unOp .lift ea) (.lift ca)
    | cList {d n ea ca} :
        ETmMatchesTm syms curMod impMods d n ea ca →
        ETmMatchesTm syms curMod impMods d n (.unOp .cList ea) (.cList ca)
    | cSusp {d n ea ca} :
        ETmMatchesTm syms curMod impMods d n ea ca →
        ETmMatchesTm syms curMod impMods d n (.unOp .cSusp ea) (.cSusp ca)
    | cTrunc {d n ea ca} :
        ETmMatchesTm syms curMod impMods d n ea ca →
        ETmMatchesTm syms curMod impMods d n (.unOp .cTrunc ea) (.cTrunc ca)
    | inTrunc {d n ea ca} :
        ETmMatchesTm syms curMod impMods d n ea ca →
        ETmMatchesTm syms curMod impMods d n (.unOp .inTrunc ea) (.inTrunc ca)
    | quotIn {d n ea ca} :
        ETmMatchesTm syms curMod impMods d n ea ca →
        ETmMatchesTm syms curMod impMods d n (.unOp .quotIn ea) (.quotIn ca)
    | inlP {d n ea ca} :
        ETmMatchesTm syms curMod impMods d n ea ca →
        ETmMatchesTm syms curMod impMods d n (.unOp .inlP ea) (.inlP ca)
    | inrP {d n ea ca} :
        ETmMatchesTm syms curMod impMods d n ea ca →
        ETmMatchesTm syms curMod impMods d n (.unOp .inrP ea) (.inrP ca)
    | succ {d n ea ca} :
        ETmMatchesTm syms curMod impMods d n ea ca →
        ETmMatchesTm syms curMod impMods d n (.unOp .succ ea) (.succ ca)
    | inl {d n ea ca} :
        ETmMatchesTm syms curMod impMods d n ea ca →
        ETmMatchesTm syms curMod impMods d n (.unOp .inl ea) (.inl ca)
    | inr {d n ea ca} :
        ETmMatchesTm syms curMod impMods d n ea ca →
        ETmMatchesTm syms curMod impMods d n (.unOp .inr ea) (.inr ca)
    | fst {d n ea ca} :
        ETmMatchesTm syms curMod impMods d n ea ca →
        ETmMatchesTm syms curMod impMods d n (.unOp .fst ea) (.fst ca)
    | snd {d n ea ca} :
        ETmMatchesTm syms curMod impMods d n ea ca →
        ETmMatchesTm syms curMod impMods d n (.unOp .snd ea) (.snd ca)
    | cSum {d n ea eb ca cb} :
        ETmMatchesTm syms curMod impMods d n ea ca →
        ETmMatchesTm syms curMod impMods d n eb cb →
        ETmMatchesTm syms curMod impMods d n (.binOp .cSum ea eb) (.cSum ca cb)
    | cons {d n ea eb ca cb} :
        ETmMatchesTm syms curMod impMods d n ea ca →
        ETmMatchesTm syms curMod impMods d n eb cb →
        ETmMatchesTm syms curMod impMods d n (.binOp .cons ea eb) (.cons ca cb)
    | pair {d n ea eb ca cb} :
        ETmMatchesTm syms curMod impMods d n ea ca →
        ETmMatchesTm syms curMod impMods d n eb cb →
        ETmMatchesTm syms curMod impMods d n (.binOp .pair ea eb) (.pair ca cb)
    | app {d n ea eb ca cb} :
        ETmMatchesTm syms curMod impMods d n ea ca →
        ETmMatchesTm syms curMod impMods d n eb cb →
        ETmMatchesTm syms curMod impMods d n (.binOp .app ea eb) (.app ca cb)
    | ann {d n ea eA ca cA} :
        ETmMatchesTm syms curMod impMods d n ea ca →
        ETmMatchesTy syms curMod impMods d n eA cA →
        ETmMatchesTm syms curMod impMods d n (.binOp .ann ea eA) (.ann ca cA)
    | loop {d n er cr} :
        er.toCore d = some cr →
        ETmMatchesTm syms curMod impMods d n (.loop er) (.loop cr)
    | merid {d n ea er ca cr} :
        ETmMatchesTm syms curMod impMods d n ea ca →
        er.toCore d = some cr →
        ETmMatchesTm syms curMod impMods d n (.merid ea er) (.merid ca cr)
    | squash {d n ex ey er cx cy cr} :
        ETmMatchesTm syms curMod impMods d n ex cx →
        ETmMatchesTm syms curMod impMods d n ey cy →
        er.toCore d = some cr →
        ETmMatchesTm syms curMod impMods d n (.squash ex ey er) (.squash cx cy cr)
    | cPi {d n x ea eb ca cb} :
        ETmMatchesTm syms curMod impMods d n ea ca →
        ETmMatchesTm syms curMod impMods d (n + 1) eb cb →
        ETmMatchesTm syms curMod impMods d n (.cPi x ea eb) (.cPi ca cb)
    | cSigma {d n x ea eb ca cb} :
        ETmMatchesTm syms curMod impMods d n ea ca →
        ETmMatchesTm syms curMod impMods d (n + 1) eb cb →
        ETmMatchesTm syms curMod impMods d n (.cSigma x ea eb) (.cSigma ca cb)
    | cPathP {d n i ea ea0 ea1 ca ca0 ca1} :
        ETmMatchesTm syms curMod impMods (d + 1) n ea ca →
        ETmMatchesTm syms curMod impMods d n ea0 ca0 →
        ETmMatchesTm syms curMod impMods d n ea1 ca1 →
        ETmMatchesTm syms curMod impMods d n (.cPathP i ea ea0 ea1) (.cPathP ca ca0 ca1)
    | cId {d n ea ea0 ea1 ca ca0 ca1} :
        ETmMatchesTm syms curMod impMods d n ea ca →
        ETmMatchesTm syms curMod impMods d n ea0 ca0 →
        ETmMatchesTm syms curMod impMods d n ea1 ca1 →
        ETmMatchesTm syms curMod impMods d n (.cId ea ea0 ea1) (.cId ca ca0 ca1)
    | idIn {d n eφ ep cφ cp} :
        eφ.toCore d = some cφ →
        ETmMatchesTm syms curMod impMods d n ep cp →
        ETmMatchesTm syms curMod impMods d n (.idIn eφ ep) (.idIn cφ cp)
    | cQuot {d n ea x y er ca cr} :
        ETmMatchesTm syms curMod impMods d n ea ca →
        ETmMatchesTm syms curMod impMods d (n + 2) er cr →
        ETmMatchesTm syms curMod impMods d n (.cQuot ea x y er) (.cQuot ca cr)
    | quotEq {d n ea0 ea1 erel er ca0 ca1 crel cr} :
        ETmMatchesTm syms curMod impMods d n ea0 ca0 →
        ETmMatchesTm syms curMod impMods d n ea1 ca1 →
        ETmMatchesTm syms curMod impMods d n erel crel →
        er.toCore d = some cr →
        ETmMatchesTm syms curMod impMods d n (.quotEq ea0 ea1 erel er) (.quotEq ca0 ca1 crel cr)
    | quotTrunc {d n ex ey ep eq er es cx cy cp cq cr cs} :
        ETmMatchesTm syms curMod impMods d n ex cx →
        ETmMatchesTm syms curMod impMods d n ey cy →
        ETmMatchesTm syms curMod impMods d n ep cp →
        ETmMatchesTm syms curMod impMods d n eq cq →
        er.toCore d = some cr →
        es.toCore d = some cs →
        ETmMatchesTm syms curMod impMods d n (.quotTrunc ex ey ep eq er es) (.quotTrunc cx cy cp cq cr cs)
    | cPushout {d n ea eb ec ef eg ca cb cc cf cg} :
        ETmMatchesTm syms curMod impMods d n ea ca →
        ETmMatchesTm syms curMod impMods d n eb cb →
        ETmMatchesTm syms curMod impMods d n ec cc →
        ETmMatchesTm syms curMod impMods d n ef cf →
        ETmMatchesTm syms curMod impMods d n eg cg →
        ETmMatchesTm syms curMod impMods d n (.cPushout ea eb ec ef eg) (.cPushout ca cb cc cf cg)
    | glueP {d n ef eg ec er cf cg cc cr} :
        ETmMatchesTm syms curMod impMods d n ef cf →
        ETmMatchesTm syms curMod impMods d n eg cg →
        ETmMatchesTm syms curMod impMods d n ec cc →
        er.toCore d = some cr →
        ETmMatchesTm syms curMod impMods d n (.glueP ef eg ec er) (.glueP cf cg cc cr)
    | lam {d n x eA eb cA cb} :
        ETmMatchesTy syms curMod impMods d n eA cA →
        ETmMatchesTm syms curMod impMods d (n + 1) eb cb →
        ETmMatchesTm syms curMod impMods d n (.lam x eA eb) (.lam cA cb)
    | plam {d n i eb cb} :
        ETmMatchesTm syms curMod impMods (d + 1) n eb cb →
        ETmMatchesTm syms curMod impMods d n (.plam i eb) (.plam cb)
    | papp {d n ep er cp cr} :
        ETmMatchesTm syms curMod impMods d n ep cp →
        er.toCore d = some cr →
        ETmMatchesTm syms curMod impMods d n (.papp ep er) (.papp cp cr)
    | split {d n eφ ea eψ eb cφ ca cψ cb} :
        eφ.toCore d = some cφ →
        ETmMatchesTm syms curMod impMods d n ea ca →
        eψ.toCore d = some cψ →
        ETmMatchesTm syms curMod impMods d n eb cb →
        ETmMatchesTm syms curMod impMods d n (.split eφ ea eψ eb) (.split cφ ca cψ cb)
    | cGlue {d n eφ ea ee eb cφ ca ce cb} :
        eφ.toCore d = some cφ →
        ETmMatchesTm syms curMod impMods d n ea ca →
        ETmMatchesTm syms curMod impMods d n ee ce →
        ETmMatchesTm syms curMod impMods d n eb cb →
        ETmMatchesTm syms curMod impMods d n (.cGlue eφ ea ee eb) (.cGlue cφ ca ce cb)
    | glueTm {d n eφ eT ee eu eB ea cφ cT ce cu cB ca} :
        eφ.toCore d = some cφ →
        ETmMatchesTy syms curMod impMods d n eT cT →
        ETmMatchesTm syms curMod impMods d n ee ce →
        ETmMatchesTm syms curMod impMods d n eu cu →
        ETmMatchesTy syms curMod impMods d n eB cB →
        ETmMatchesTm syms curMod impMods d n ea ca →
        ETmMatchesTm syms curMod impMods d n (.glueTm eφ eT ee eu eB ea) (.glueTm cφ cT ce cB cu ca)
    | unglue {d n eφ ee eB eg cφ ce cB cg} :
        eφ.toCore d = some cφ →
        ETmMatchesTm syms curMod impMods d n ee ce →
        ETmMatchesTy syms curMod impMods d n eB cB →
        ETmMatchesTm syms curMod impMods d n eg cg →
        ETmMatchesTm syms curMod impMods d n (.unglue eφ ee eB eg) (.unglue cφ ce cB cg)
    | com {d n i eA er er' eφ j eu eb cA cr cr' cφ cu cb} :
        ETmMatchesTy syms curMod impMods (d + 1) n eA cA →
        er.toCore d = some cr →
        er'.toCore d = some cr' →
        eφ.toCore d = some cφ →
        ETmMatchesTm syms curMod impMods (d + 1) n eu cu →
        ETmMatchesTm syms curMod impMods d n eb cb →
        ETmMatchesTm syms curMod impMods d n (.com i eA er er' eφ j eu eb) (.com cA cr cr' cφ cu cb)
    | fhcom {d n eA er er' eφ j eu eb cA cr cr' cφ cu cb} :
        ETmMatchesTy syms curMod impMods d n eA cA →
        er.toCore d = some cr →
        er'.toCore d = some cr' →
        eφ.toCore d = some cφ →
        ETmMatchesTm syms curMod impMods (d + 1) n eu cu →
        ETmMatchesTm syms curMod impMods d n eb cb →
        ETmMatchesTm syms curMod impMods d n (.fhcom eA er er' eφ j eu eb) (.fhcom cA cr cr' cφ cu cb)
    | coe {d n i eA er er' eb cA cr cr' cb} :
        ETmMatchesTy syms curMod impMods (d + 1) n eA cA →
        er.toCore d = some cr →
        er'.toCore d = some cr' →
        ETmMatchesTm syms curMod impMods d n eb cb →
        ETmMatchesTm syms curMod impMods d n (.coe i eA er er' eb) (Tm.coe cA cr cr' cb)
    | coeSusp {d n i eA er er' eb cA cr cr' cb} :
        ETmMatchesTy syms curMod impMods (d + 1) n eA cA →
        er.toCore d = some cr →
        er'.toCore d = some cr' →
        ETmMatchesTm syms curMod impMods d n eb cb →
        ETmMatchesTm syms curMod impMods d n (.coeSusp i eA er er' eb) (.coeSusp cA cr cr' cb)
    | coeTrunc {d n i eA er er' eb cA cr cr' cb} :
        ETmMatchesTy syms curMod impMods (d + 1) n eA cA →
        er.toCore d = some cr →
        er'.toCore d = some cr' →
        ETmMatchesTm syms curMod impMods d n eb cb →
        ETmMatchesTm syms curMod impMods d n (.coeTrunc i eA er er' eb) (.coeTrunc cA cr cr' cb)
    | coeId {d n i eA ea0 ea1 er er' eb cA ca0 ca1 cr cr' cb} :
        ETmMatchesTy syms curMod impMods (d + 1) n eA cA →
        ETmMatchesTm syms curMod impMods (d + 1) n ea0 ca0 →
        ETmMatchesTm syms curMod impMods (d + 1) n ea1 ca1 →
        er.toCore d = some cr →
        er'.toCore d = some cr' →
        ETmMatchesTm syms curMod impMods d n eb cb →
        ETmMatchesTm syms curMod impMods d n (.coeId i eA ea0 ea1 er er' eb) (.coeId cA ca0 ca1 cr cr' cb)
    | coeQuot {d n i eA x y eR er er' eb cA cR cr cr' cb} :
        ETmMatchesTy syms curMod impMods (d + 1) n eA cA →
        ETmMatchesTy syms curMod impMods (d + 1) (n + 2) eR cR →
        er.toCore d = some cr →
        er'.toCore d = some cr' →
        ETmMatchesTm syms curMod impMods d n eb cb →
        ETmMatchesTm syms curMod impMods d n (.coeQuot i eA x y eR er er' eb) (.coeQuot cA cR cr cr' cb)
    | coePushout {d n i eA eB eC ef eg er er' eb cA cB cC cf cg cr cr' cb} :
        ETmMatchesTy syms curMod impMods (d + 1) n eA cA →
        ETmMatchesTy syms curMod impMods (d + 1) n eB cB →
        ETmMatchesTy syms curMod impMods (d + 1) n eC cC →
        ETmMatchesTm syms curMod impMods (d + 1) n ef cf →
        ETmMatchesTm syms curMod impMods (d + 1) n eg cg →
        er.toCore d = some cr →
        er'.toCore d = some cr' →
        ETmMatchesTm syms curMod impMods d n eb cb →
        ETmMatchesTm syms curMod impMods d n
          (.coePushout i eA eB eC ef eg er er' eb) (.coePushout cA cB cC cf cg cr cr' cb)
    | hcom {d n eA er er' eφ j eu eb cA cr cr' cφ cu cb} :
        ETmMatchesTy syms curMod impMods d n eA cA →
        er.toCore d = some cr →
        er'.toCore d = some cr' →
        eφ.toCore d = some cφ →
        ETmMatchesTm syms curMod impMods (d + 1) n eu cu →
        ETmMatchesTm syms curMod impMods d n eb cb →
        ETmMatchesTm syms curMod impMods d n (.hcom eA er er' eφ j eu eb) (Tm.hcom cA cr cr' cφ cu cb)
    | emptyRec {d n x eC eu cC cu} :
        ETmMatchesTy syms curMod impMods d (n + 1) eC cC →
        ETmMatchesTm syms curMod impMods d n eu cu →
        ETmMatchesTm syms curMod impMods d n (.emptyRec x eC eu) (.emptyRec cC cu)
    | boolRec {d n x eC eu eu0 eu1 cC cu cu0 cu1} :
        ETmMatchesTy syms curMod impMods d (n + 1) eC cC →
        ETmMatchesTm syms curMod impMods d n eu cu →
        ETmMatchesTm syms curMod impMods d n eu0 cu0 →
        ETmMatchesTm syms curMod impMods d n eu1 cu1 →
        ETmMatchesTm syms curMod impMods d n (.boolRec x eC eu eu0 eu1) (.boolRec cC cu cu0 cu1)
    | natRec {d n x eC ez k r es eu cC cz cs cu} :
        ETmMatchesTy syms curMod impMods d (n + 1) eC cC →
        ETmMatchesTm syms curMod impMods d n ez cz →
        ETmMatchesTm syms curMod impMods d (n + 2) es cs →
        ETmMatchesTm syms curMod impMods d n eu cu →
        ETmMatchesTm syms curMod impMods d n (.natRec x eC ez k r es eu) (.natRec cC cz cs cu)
    | sumRec {d n x eC a eu0 b ev eu cC cu0 cv cu} :
        ETmMatchesTy syms curMod impMods d (n + 1) eC cC →
        ETmMatchesTm syms curMod impMods d (n + 1) eu0 cu0 →
        ETmMatchesTm syms curMod impMods d (n + 1) ev cv →
        ETmMatchesTm syms curMod impMods d n eu cu →
        ETmMatchesTm syms curMod impMods d n (.sumRec x eC a eu0 b ev eu) (.sumRec cC cu0 cv cu)
    | listRec {d n x eC ez h t' r ecol exs cC cz ccol cxs} :
        ETmMatchesTy syms curMod impMods d (n + 1) eC cC →
        ETmMatchesTm syms curMod impMods d n ez cz →
        ETmMatchesTm syms curMod impMods d (n + 3) ecol ccol →
        ETmMatchesTm syms curMod impMods d n exs cxs →
        ETmMatchesTm syms curMod impMods d n (.listRec x eC ez h t' r ecol exs) (.listRec cC cz ccol cxs)
    | s1Rec {d n x eC eb i el esc cC cb cl csc} :
        ETmMatchesTy syms curMod impMods d (n + 1) eC cC →
        ETmMatchesTm syms curMod impMods d n eb cb →
        ETmMatchesTm syms curMod impMods (d + 1) n el cl →
        ETmMatchesTm syms curMod impMods d n esc csc →
        ETmMatchesTm syms curMod impMods d n (.s1Rec x eC eb i el esc) (.s1Rec cC cb cl csc)
    | suspRec {d n x eC enT esT a i em esc cC cnT csT cm csc} :
        ETmMatchesTy syms curMod impMods d (n + 1) eC cC →
        ETmMatchesTm syms curMod impMods d n enT cnT →
        ETmMatchesTm syms curMod impMods d n esT csT →
        ETmMatchesTm syms curMod impMods (d + 1) (n + 1) em cm →
        ETmMatchesTm syms curMod impMods d n esc csc →
        ETmMatchesTm syms curMod impMods d n (.suspRec x eC enT esT a i em esc) (.suspRec cC cnT csT cm csc)
    | truncRec {d n x eC a ef esq esc cC cf csq csc} :
        ETmMatchesTy syms curMod impMods d (n + 1) eC cC →
        ETmMatchesTm syms curMod impMods d (n + 1) ef cf →
        ETmMatchesTm syms curMod impMods d n esq csq →
        ETmMatchesTm syms curMod impMods d n esc csc →
        ETmMatchesTm syms curMod impMods d n (.truncRec x eC a ef esq esc) (.truncRec cC cf csq csc)
    | idRec {d n y p eC eA ea0 ed ee cC cA ca0 cd ce} :
        ETmMatchesTy syms curMod impMods d n eA cA →
        ETmMatchesTm syms curMod impMods d n ea0 ca0 →
        ETmMatchesTy syms curMod impMods d (n + 2) eC cC →
        ETmMatchesTm syms curMod impMods d n ed cd →
        ETmMatchesTm syms curMod impMods d n ee ce →
        ETmMatchesTm syms curMod impMods d n (.idRec y p eC eA ea0 ed ee) (.idRec cA ca0 cC cd ce)
    | quotRec {d n x eC a ef eeq etr esc cC cf ceq ctr csc} :
        ETmMatchesTy syms curMod impMods d (n + 1) eC cC →
        ETmMatchesTm syms curMod impMods d (n + 1) ef cf →
        ETmMatchesTm syms curMod impMods d n eeq ceq →
        ETmMatchesTm syms curMod impMods d n etr ctr →
        ETmMatchesTm syms curMod impMods d n esc csc →
        ETmMatchesTm syms curMod impMods d n (.quotRec x eC a ef eeq etr esc) (.quotRec cC cf ceq ctr csc)
    | pushoutRec {d n x eM a efl b efr cp i efg esc cM cfl cfr cfg csc} :
        ETmMatchesTy syms curMod impMods d (n + 1) eM cM →
        ETmMatchesTm syms curMod impMods d (n + 1) efl cfl →
        ETmMatchesTm syms curMod impMods d (n + 1) efr cfr →
        ETmMatchesTm syms curMod impMods (d + 1) (n + 1) efg cfg →
        ETmMatchesTm syms curMod impMods d n esc csc →
        ETmMatchesTm syms curMod impMods d n
          (.pushoutRec x eM a efl b efr cp i efg esc) (.pushoutRec cM cfl cfr cfg csc)
end

theorem ETmMatchesTm.lvar_eq {syms : List SymEntry} {curMod : ModName} {impMods : List ModName}
    {d n idx : Nat} {tm : Tm d n}
    (h : ETmMatchesTm syms curMod impMods d n (.lvar idx) tm) :
    ∃ hLt : idx < n, tm = .var ⟨idx, hLt⟩ := by
  cases h with
  | lvar hLt => exact ⟨hLt, rfl⟩

theorem ETmMatchesTm.unqual_global_eq {syms : List SymEntry} {curMod : ModName} {impMods : List ModName}
    {d n : Nat} {nm : Name} {els : List ELvl} {tm : Tm d n}
    (h : ETmMatchesTm syms curMod impMods d n (.leaf (.gvar none nm els)) tm) :
    ∃ c cls, tm = .const c cls ∧ ResolvesGlobal syms curMod impMods nm c ∧ cls.length = els.length := by
  cases h with
  | gvar_unqual hRes hLen => exact ⟨_, _, rfl, hRes, hLen⟩

theorem ETmMatchesTm.emeta_false {syms : List SymEntry} {curMod : ModName} {impMods : List ModName}
    {d n mid : Nat} {ds : List EDim} {ts : List ETm} {tm : Tm d n} :
    ¬ ETmMatchesTm syms curMod impMods d n (.emeta mid ds ts) tm :=
  nofun

theorem ETmMatchesTy.emeta_false {syms : List SymEntry} {curMod : ModName} {impMods : List ModName}
    {d n mid : Nat} {ds : List EDim} {ts : List ETm} {ty : Ty d n} :
    ¬ ETmMatchesTy syms curMod impMods d n (.emeta mid ds ts) ty :=
  nofun

private def isElabTyHead : CoreExpr → Bool
  | .empty | .unit | .bool | .nat | .sum .. | .pi .. | .sigma .. | .pathP ..
  | .u _ | .el _ | .glue .. | .list _ | .s1 | .susp _ | .trunc _ | .id ..
  | .quot .. | .pushout .. => true
  | _ => false

private theorem noTy {syms : List SymEntry} {curMod : ModName} {impMods : List ModName}
    {lctx dctx tctx : List Name} {s : CoreExpr} {α : Prop}
    (hF : isElabTyHead s = false)
    {A : Ty dctx.length tctx.length} (hE : ElabTy syms curMod impMods lctx dctx tctx s A) : α := by
  cases hE <;> cases hF

private theorem noTm {syms : List SymEntry} {curMod : ModName} {impMods : List ModName}
    {lctx dctx tctx : List Name} {s : CoreExpr} {α : Prop}
    (hT : isElabTyHead s = true)
    {u : Tm dctx.length tctx.length} (hE : ElabTm syms curMod impMods lctx dctx tctx s u) : α := by
  cases hE <;> cases hT

private theorem eleafToCoreExpr_binding {fuel : Nat} {mod : ModName} {decl : Name} {sp : Span}
    {st : ElabState} {syms : List SymEntry} {curMod : ModName} {impMods : List ModName}
    {lctx : List Name} (dNames tNames : List Name) {k : ELeaf} {s : CoreExpr}
    (hNoUnqual : ∀ nm ls, k = .gvar none nm ls → hasNameEq nm tNames = false)
    (h : eleafToCoreExpr fuel mod decl sp st k = .ok s) :
    (∀ {A : Ty dNames.length tNames.length},
      ElabTy syms curMod impMods lctx dNames tNames s A →
      ETmMatchesTy syms curMod impMods dNames.length tNames.length (.leaf k) A) ∧
    (∀ {u : Tm dNames.length tNames.length},
      ElabTm syms curMod impMods lctx dNames tNames s u →
      ETmMatchesTm syms curMod impMods dNames.length tNames.length (.leaf k) u) := by
  cases k with
  | empty => injection h with hs; subst hs; exact ⟨fun hE => by cases hE; exact .empty, noTm rfl⟩
  | unit => injection h with hs; subst hs; exact ⟨fun hE => by cases hE; exact .unit, noTm rfl⟩
  | bool => injection h with hs; subst hs; exact ⟨fun hE => by cases hE; exact .bool, noTm rfl⟩
  | nat => injection h with hs; subst hs; exact ⟨fun hE => by cases hE; exact .nat, noTm rfl⟩
  | s1 => injection h with hs; subst hs; exact ⟨fun hE => by cases hE; exact .s1, noTm rfl⟩
  | tt => injection h with hs; subst hs; exact ⟨noTy rfl, fun hE => by cases hE; exact .tt⟩
  | true => injection h with hs; subst hs; exact ⟨noTy rfl, fun hE => by cases hE; exact .true⟩
  | false => injection h with hs; subst hs; exact ⟨noTy rfl, fun hE => by cases hE; exact .false⟩
  | zero => injection h with hs; subst hs; exact ⟨noTy rfl, fun hE => by cases hE; exact .zero⟩
  | natLit _ => injection h with hs; subst hs; exact ⟨noTy rfl, fun hE => by cases hE; exact .natLit⟩
  | nil => injection h with hs; subst hs; exact ⟨noTy rfl, fun hE => by cases hE; exact .nil⟩
  | base => injection h with hs; subst hs; exact ⟨noTy rfl, fun hE => by cases hE; exact .base⟩
  | north => injection h with hs; subst hs; exact ⟨noTy rfl, fun hE => by cases hE; exact .north⟩
  | south => injection h with hs; subst hs; exact ⟨noTy rfl, fun hE => by cases hE; exact .south⟩
  | abort => injection h with hs; subst hs; exact ⟨noTy rfl, fun hE => by cases hE; exact .abort⟩
  | u _ =>
      dsimp only [eleafToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨_, _, h1⟩ := except_bind_eq_ok h
      injection h1 with hs; subst hs
      exact ⟨fun hE => by cases hE; exact .u, noTm rfl⟩
  | cEmpty _ =>
      dsimp only [eleafToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨_, _, h1⟩ := except_bind_eq_ok h
      injection h1 with hs; subst hs
      exact ⟨noTy rfl, fun hE => by cases hE; exact .cEmpty⟩
  | cUnit _ =>
      dsimp only [eleafToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨_, _, h1⟩ := except_bind_eq_ok h
      injection h1 with hs; subst hs
      exact ⟨noTy rfl, fun hE => by cases hE; exact .cUnit⟩
  | cBool _ =>
      dsimp only [eleafToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨_, _, h1⟩ := except_bind_eq_ok h
      injection h1 with hs; subst hs
      exact ⟨noTy rfl, fun hE => by cases hE; exact .cBool⟩
  | cNat _ =>
      dsimp only [eleafToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨_, _, h1⟩ := except_bind_eq_ok h
      injection h1 with hs; subst hs
      exact ⟨noTy rfl, fun hE => by cases hE; exact .cNat⟩
  | cS1 _ =>
      dsimp only [eleafToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨_, _, h1⟩ := except_bind_eq_ok h
      injection h1 with hs; subst hs
      exact ⟨noTy rfl, fun hE => by cases hE; exact .cS1⟩
  | cU _ _ =>
      dsimp only [eleafToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨_, _, h1⟩ := except_bind_eq_ok h
      obtain ⟨_, _, h2⟩ := except_bind_eq_ok h1
      injection h2 with hs; subst hs
      exact ⟨noTy rfl, fun hE => by cases hE; exact .cU⟩
  | gvar m? nm ls =>
      cases m? with
      | none =>
          have hNone := lookupLocal_of_hasNameEq_false (hNoUnqual nm ls rfl)
          dsimp only [eleafToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
          obtain ⟨sls, hsls, h1⟩ := except_bind_eq_ok h
          injection h1 with hs; subst hs
          refine ⟨noTy rfl, fun hE => ?_⟩
          cases hE with
          | var_local hLoc => rw [hNone] at hLoc; cases hLoc
          | var_global _ hRes hLvls =>
              exact .gvar_unqual hRes ((elabLvls_length hLvls).trans (slvlToELvl_elvlsToSLvlsZonked hsls).2)
      | some m =>
          dsimp only [eleafToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
          obtain ⟨sls, hsls, h1⟩ := except_bind_eq_ok h
          injection h1 with hs; subst hs
          refine ⟨noTy rfl, fun hE => ?_⟩
          cases hE with
          | qvar hRes hLvls =>
              exact .gvar_qual hRes ((elabLvls_length hLvls).trans (slvlToELvl_elvlsToSLvlsZonked hsls).2)

theorem etmToCoreExpr_binding {fuel : Nat} {mod : ModName} {decl : Name} {sp : Span}
    {st : ElabState} {syms : List SymEntry} {curMod : ModName} {impMods : List ModName}
    {lctx : List Name} :
    ∀ (t : ETm) {dNames tNames : List Name} {s : CoreExpr},
      etmToCoreExpr fuel mod decl sp st dNames tNames t = .ok s →
      (∀ {A : Ty dNames.length tNames.length},
        ElabTy syms curMod impMods lctx dNames tNames s A →
        ETmMatchesTy syms curMod impMods dNames.length tNames.length t A) ∧
      (∀ {u : Tm dNames.length tNames.length},
        ElabTm syms curMod impMods lctx dNames tNames s u →
        ETmMatchesTm syms curMod impMods dNames.length tNames.length t u)
  | .leaf k, dNames, tNames, s, h => by
      cases k with
      | gvar m? nm ls =>
          cases m? with
          | none =>
              dsimp only [etmToCoreExpr] at h
              cases hHas : hasNameEq nm tNames with
              | true => rw [hHas] at h; cases h
              | false =>
                  rw [hHas] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
                  exact eleafToCoreExpr_binding dNames tNames
                    (fun _ _ hEq => by injection hEq with _ hNm _; subst hNm; exact hHas) h
          | some m =>
              exact eleafToCoreExpr_binding dNames tNames (fun _ _ hEq => by cases hEq) h
      | empty | unit | bool | nat | s1 | u _ | cEmpty _ | cUnit _ | cBool _ | cNat _ | cS1 _
      | cU _ _ | tt | true | false | zero | natLit _ | nil | base | north | south | abort =>
          exact eleafToCoreExpr_binding dNames tNames (fun _ _ hEq => by cases hEq) h
  | .unOp op a, _, _, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sa, ha, h1⟩ := except_bind_eq_ok h
      injection h1 with hs; subst hs
      have ihA := etmToCoreExpr_binding (syms := syms) (curMod := curMod) (impMods := impMods) (lctx := lctx) a ha
      cases op with
      | el => exact ⟨fun hE => by cases hE with | el h1 => exact .el (ihA.2 h1), noTm rfl⟩
      | list => exact ⟨fun hE => by cases hE with | list h1 => exact .list (ihA.1 h1), noTm rfl⟩
      | susp => exact ⟨fun hE => by cases hE with | susp h1 => exact .susp (ihA.1 h1), noTm rfl⟩
      | trunc => exact ⟨fun hE => by cases hE with | trunc h1 => exact .trunc (ihA.1 h1), noTm rfl⟩
      | lift => exact ⟨noTy rfl, fun hE => by cases hE with | lift h1 => exact .lift (ihA.2 h1)⟩
      | cList => exact ⟨noTy rfl, fun hE => by cases hE with | cList h1 => exact .cList (ihA.2 h1)⟩
      | cSusp => exact ⟨noTy rfl, fun hE => by cases hE with | cSusp h1 => exact .cSusp (ihA.2 h1)⟩
      | cTrunc => exact ⟨noTy rfl, fun hE => by cases hE with | cTrunc h1 => exact .cTrunc (ihA.2 h1)⟩
      | inTrunc => exact ⟨noTy rfl, fun hE => by cases hE with | inTrunc h1 => exact .inTrunc (ihA.2 h1)⟩
      | quotIn => exact ⟨noTy rfl, fun hE => by cases hE with | quotIn h1 => exact .quotIn (ihA.2 h1)⟩
      | inlP => exact ⟨noTy rfl, fun hE => by cases hE with | inlP h1 => exact .inlP (ihA.2 h1)⟩
      | inrP => exact ⟨noTy rfl, fun hE => by cases hE with | inrP h1 => exact .inrP (ihA.2 h1)⟩
      | succ => exact ⟨noTy rfl, fun hE => by cases hE with | succ h1 => exact .succ (ihA.2 h1)⟩
      | inl => exact ⟨noTy rfl, fun hE => by cases hE with | inl h1 => exact .inl (ihA.2 h1)⟩
      | inr => exact ⟨noTy rfl, fun hE => by cases hE with | inr h1 => exact .inr (ihA.2 h1)⟩
      | fst => exact ⟨noTy rfl, fun hE => by cases hE with | fst h1 => exact .fst (ihA.2 h1)⟩
      | snd => exact ⟨noTy rfl, fun hE => by cases hE with | snd h1 => exact .snd (ihA.2 h1)⟩
  | .binOp op a b, _, _, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sa, ha, h1⟩ := except_bind_eq_ok h
      obtain ⟨sb, hb, h2⟩ := except_bind_eq_ok h1
      injection h2 with hs; subst hs
      have ihA := etmToCoreExpr_binding (syms := syms) (curMod := curMod) (impMods := impMods) (lctx := lctx) a ha
      have ihB := etmToCoreExpr_binding (syms := syms) (curMod := curMod) (impMods := impMods) (lctx := lctx) b hb
      cases op with
      | sum => exact ⟨fun hE => by cases hE with | sum h1 h2 => exact .sum (ihA.1 h1) (ihB.1 h2), noTm rfl⟩
      | cSum => exact ⟨noTy rfl, fun hE => by cases hE with | cSum h1 h2 => exact .cSum (ihA.2 h1) (ihB.2 h2)⟩
      | cons => exact ⟨noTy rfl, fun hE => by cases hE with | cons h1 h2 => exact .cons (ihA.2 h1) (ihB.2 h2)⟩
      | pair => exact ⟨noTy rfl, fun hE => by cases hE with | pair h1 h2 => exact .pair (ihA.2 h1) (ihB.2 h2)⟩
      | app => exact ⟨noTy rfl, fun hE => by cases hE with | app h1 h2 => exact .app (ihA.2 h1) (ihB.2 h2)⟩
      | ann => exact ⟨noTy rfl, fun hE => by cases hE with | ann h1 h2 => exact .ann (ihA.2 h1) (ihB.1 h2)⟩
  | .lvar idx, _, tNames, s, h => by
      dsimp only [etmToCoreExpr] at h
      cases hCap : idxCaptureErr ['_', 'v'] tNames idx with
      | some _ => rw [hCap] at h; cases h
      | none =>
          rw [hCap] at h
          injection h with hs; subst hs
          obtain ⟨hLt, hLoc⟩ := lookupLocal_of_idxCaptureErr_none hCap
          refine ⟨noTy rfl, fun hE => ?_⟩
          cases hE with
          | var_local hL =>
              rw [hLoc] at hL
              injection hL with hEq; subst hEq
              exact .lvar hLt
          | var_global hNone _ _ =>
              rw [hLoc] at hNone; cases hNone
  | .loop r, _, _, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sr, hr, h1⟩ := except_bind_eq_ok h
      injection h1 with hs; subst hs
      exact ⟨noTy rfl, fun hE => by cases hE with | loop hd => exact .loop (elabDim_of_edimToSDimChecked hr hd)⟩
  | .merid a r, _, _, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sa, ha, h1⟩ := except_bind_eq_ok h
      obtain ⟨sr, hr, h2⟩ := except_bind_eq_ok h1
      injection h2 with hs; subst hs
      exact ⟨noTy rfl, fun hE => by
        cases hE with | merid hA hd => exact .merid ((etmToCoreExpr_binding a ha).2 hA) (elabDim_of_edimToSDimChecked hr hd)⟩
  | .squash x y r, _, _, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sx, hx, h1⟩ := except_bind_eq_ok h
      obtain ⟨sy, hy, h2⟩ := except_bind_eq_ok h1
      obtain ⟨sr, hr, h3⟩ := except_bind_eq_ok h2
      injection h3 with hs; subst hs
      exact ⟨noTy rfl, fun hE => by
        cases hE with | squash hX hY hd =>
          exact .squash ((etmToCoreExpr_binding x hx).2 hX) ((etmToCoreExpr_binding y hy).2 hY) (elabDim_of_edimToSDimChecked hr hd)⟩
  | .pi _ x A B, _, _, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sA, hA, h1⟩ := except_bind_eq_ok h
      obtain ⟨sB, hB, h2⟩ := except_bind_eq_ok h1
      injection h2 with hs; subst hs
      exact ⟨fun hE => by cases hE with | pi h1 h2 => exact .pi ((etmToCoreExpr_binding A hA).1 h1) ((etmToCoreExpr_binding B hB).1 h2),
             noTm rfl⟩
  | .sigma x A B, _, _, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sA, hA, h1⟩ := except_bind_eq_ok h
      obtain ⟨sB, hB, h2⟩ := except_bind_eq_ok h1
      injection h2 with hs; subst hs
      exact ⟨fun hE => by cases hE with | sigma h1 h2 => exact .sigma ((etmToCoreExpr_binding A hA).1 h1) ((etmToCoreExpr_binding B hB).1 h2),
             noTm rfl⟩
  | .pathP i A a0 a1, _, _, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sA, hA, h1⟩ := except_bind_eq_ok h
      obtain ⟨sa0, ha0, h2⟩ := except_bind_eq_ok h1
      obtain ⟨sa1, ha1, h3⟩ := except_bind_eq_ok h2
      injection h3 with hs; subst hs
      exact ⟨fun hE => by cases hE with | pathP h1 h2 h3 =>
               exact .pathP ((etmToCoreExpr_binding A hA).1 h1) ((etmToCoreExpr_binding a0 ha0).2 h2) ((etmToCoreExpr_binding a1 ha1).2 h3),
             noTm rfl⟩
  | .cPi x a b, _, _, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sa, ha, h1⟩ := except_bind_eq_ok h
      obtain ⟨sb, hb, h2⟩ := except_bind_eq_ok h1
      injection h2 with hs; subst hs
      exact ⟨noTy rfl, fun hE => by
        cases hE with | cPi h1 h2 => exact .cPi ((etmToCoreExpr_binding a ha).2 h1) ((etmToCoreExpr_binding b hb).2 h2)⟩
  | .cSigma x a b, _, _, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sa, ha, h1⟩ := except_bind_eq_ok h
      obtain ⟨sb, hb, h2⟩ := except_bind_eq_ok h1
      injection h2 with hs; subst hs
      exact ⟨noTy rfl, fun hE => by
        cases hE with | cSigma h1 h2 => exact .cSigma ((etmToCoreExpr_binding a ha).2 h1) ((etmToCoreExpr_binding b hb).2 h2)⟩
  | .cPathP i a a0 a1, _, _, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sa, ha, h1⟩ := except_bind_eq_ok h
      obtain ⟨sa0, ha0, h2⟩ := except_bind_eq_ok h1
      obtain ⟨sa1, ha1, h3⟩ := except_bind_eq_ok h2
      injection h3 with hs; subst hs
      exact ⟨noTy rfl, fun hE => by
        cases hE with | cPathP h1 h2 h3 =>
          exact .cPathP ((etmToCoreExpr_binding a ha).2 h1) ((etmToCoreExpr_binding a0 ha0).2 h2) ((etmToCoreExpr_binding a1 ha1).2 h3)⟩
  | .id A a0 a1, _, _, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sA, hA, h1⟩ := except_bind_eq_ok h
      obtain ⟨sa0, ha0, h2⟩ := except_bind_eq_ok h1
      obtain ⟨sa1, ha1, h3⟩ := except_bind_eq_ok h2
      injection h3 with hs; subst hs
      exact ⟨fun hE => by cases hE with | id h1 h2 h3 =>
               exact .id ((etmToCoreExpr_binding A hA).1 h1) ((etmToCoreExpr_binding a0 ha0).2 h2) ((etmToCoreExpr_binding a1 ha1).2 h3),
             noTm rfl⟩
  | .cId a a0 a1, _, _, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sa, ha, h1⟩ := except_bind_eq_ok h
      obtain ⟨sa0, ha0, h2⟩ := except_bind_eq_ok h1
      obtain ⟨sa1, ha1, h3⟩ := except_bind_eq_ok h2
      injection h3 with hs; subst hs
      exact ⟨noTy rfl, fun hE => by
        cases hE with | cId h1 h2 h3 =>
          exact .cId ((etmToCoreExpr_binding a ha).2 h1) ((etmToCoreExpr_binding a0 ha0).2 h2) ((etmToCoreExpr_binding a1 ha1).2 h3)⟩
  | .idIn φ p, _, _, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sφ, hφ, h1⟩ := except_bind_eq_ok h
      obtain ⟨sp', hp, h2⟩ := except_bind_eq_ok h1
      injection h2 with hs; subst hs
      exact ⟨noTy rfl, fun hE => by
        cases hE with | idIn hc hp' => exact .idIn (elabCof_of_ecofToSCofChecked hφ hc) ((etmToCoreExpr_binding p hp).2 hp')⟩
  | .quot A x y R, _, _, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sA, hA, h1⟩ := except_bind_eq_ok h
      obtain ⟨sR, hR, h2⟩ := except_bind_eq_ok h1
      injection h2 with hs; subst hs
      exact ⟨fun hE => by cases hE with | quot h1 h2 =>
               exact .quot ((etmToCoreExpr_binding A hA).1 h1) ((etmToCoreExpr_binding R hR).1 h2),
             noTm rfl⟩
  | .cQuot a x y r, _, _, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sa, ha, h1⟩ := except_bind_eq_ok h
      obtain ⟨sr, hr, h2⟩ := except_bind_eq_ok h1
      injection h2 with hs; subst hs
      exact ⟨noTy rfl, fun hE => by
        cases hE with | cQuot h1 h2 => exact .cQuot ((etmToCoreExpr_binding a ha).2 h1) ((etmToCoreExpr_binding r hr).2 h2)⟩
  | .quotEq a0 a1 rel r, _, _, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sa0, ha0, h1⟩ := except_bind_eq_ok h
      obtain ⟨sa1, ha1, h2⟩ := except_bind_eq_ok h1
      obtain ⟨srel, hrel, h3⟩ := except_bind_eq_ok h2
      obtain ⟨sr, hr, h4⟩ := except_bind_eq_ok h3
      injection h4 with hs; subst hs
      exact ⟨noTy rfl, fun hE => by
        cases hE with | quotEq h1 h2 h3 hd =>
          exact .quotEq ((etmToCoreExpr_binding a0 ha0).2 h1) ((etmToCoreExpr_binding a1 ha1).2 h2)
            ((etmToCoreExpr_binding rel hrel).2 h3) (elabDim_of_edimToSDimChecked hr hd)⟩
  | .quotTrunc x y p q r s', _, _, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sx, hx, h1⟩ := except_bind_eq_ok h
      obtain ⟨sy, hy, h2⟩ := except_bind_eq_ok h1
      obtain ⟨sp', hp, h3⟩ := except_bind_eq_ok h2
      obtain ⟨sq, hq, h4⟩ := except_bind_eq_ok h3
      obtain ⟨sr, hr, h5⟩ := except_bind_eq_ok h4
      obtain ⟨ss, hss, h6⟩ := except_bind_eq_ok h5
      injection h6 with hs; subst hs
      exact ⟨noTy rfl, fun hE => by
        cases hE with | quotTrunc h1 h2 h3 h4 hd1 hd2 =>
          exact .quotTrunc ((etmToCoreExpr_binding x hx).2 h1) ((etmToCoreExpr_binding y hy).2 h2)
            ((etmToCoreExpr_binding p hp).2 h3) ((etmToCoreExpr_binding q hq).2 h4)
            (elabDim_of_edimToSDimChecked hr hd1) (elabDim_of_edimToSDimChecked hss hd2)⟩
  | .pushout A B C f g, _, _, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sA, hA, h1⟩ := except_bind_eq_ok h
      obtain ⟨sB, hB, h2⟩ := except_bind_eq_ok h1
      obtain ⟨sC, hC, h3⟩ := except_bind_eq_ok h2
      obtain ⟨sf, hf, h4⟩ := except_bind_eq_ok h3
      obtain ⟨sg, hg, h5⟩ := except_bind_eq_ok h4
      injection h5 with hs; subst hs
      exact ⟨fun hE => by cases hE with | pushout h1 h2 h3 h4 h5 =>
               exact .pushout ((etmToCoreExpr_binding A hA).1 h1) ((etmToCoreExpr_binding B hB).1 h2)
                 ((etmToCoreExpr_binding C hC).1 h3) ((etmToCoreExpr_binding f hf).2 h4) ((etmToCoreExpr_binding g hg).2 h5),
             noTm rfl⟩
  | .cPushout a b c f g, _, _, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sa, ha, h1⟩ := except_bind_eq_ok h
      obtain ⟨sb, hb, h2⟩ := except_bind_eq_ok h1
      obtain ⟨sc, hc, h3⟩ := except_bind_eq_ok h2
      obtain ⟨sf, hf, h4⟩ := except_bind_eq_ok h3
      obtain ⟨sg, hg, h5⟩ := except_bind_eq_ok h4
      injection h5 with hs; subst hs
      exact ⟨noTy rfl, fun hE => by
        cases hE with | cPushout h1 h2 h3 h4 h5 =>
          exact .cPushout ((etmToCoreExpr_binding a ha).2 h1) ((etmToCoreExpr_binding b hb).2 h2)
            ((etmToCoreExpr_binding c hc).2 h3) ((etmToCoreExpr_binding f hf).2 h4) ((etmToCoreExpr_binding g hg).2 h5)⟩
  | .glueP f g c r, _, _, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sf, hf, h1⟩ := except_bind_eq_ok h
      obtain ⟨sg, hg, h2⟩ := except_bind_eq_ok h1
      obtain ⟨sc, hc, h3⟩ := except_bind_eq_ok h2
      obtain ⟨sr, hr, h4⟩ := except_bind_eq_ok h3
      injection h4 with hs; subst hs
      exact ⟨noTy rfl, fun hE => by
        cases hE with | glueP h1 h2 h3 hd =>
          exact .glueP ((etmToCoreExpr_binding f hf).2 h1) ((etmToCoreExpr_binding g hg).2 h2)
            ((etmToCoreExpr_binding c hc).2 h3) (elabDim_of_edimToSDimChecked hr hd)⟩
  | .lam x A body, _, _, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sA, hA, h1⟩ := except_bind_eq_ok h
      obtain ⟨sb, hb, h2⟩ := except_bind_eq_ok h1
      injection h2 with hs; subst hs
      exact ⟨noTy rfl, fun hE => by
        cases hE with | lam h1 h2 => exact .lam ((etmToCoreExpr_binding A hA).1 h1) ((etmToCoreExpr_binding body hb).2 h2)⟩
  | .plam i body, _, _, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sb, hb, h1⟩ := except_bind_eq_ok h
      injection h1 with hs; subst hs
      exact ⟨noTy rfl, fun hE => by
        cases hE with | plam h1 => exact .plam ((etmToCoreExpr_binding body hb).2 h1)⟩
  | .papp p r, _, _, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sp', hp, h1⟩ := except_bind_eq_ok h
      obtain ⟨sr, hr, h2⟩ := except_bind_eq_ok h1
      injection h2 with hs; subst hs
      exact ⟨noTy rfl, fun hE => by
        cases hE with | papp h1 hd => exact .papp ((etmToCoreExpr_binding p hp).2 h1) (elabDim_of_edimToSDimChecked hr hd)⟩
  | .split φ a ψ b, _, _, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sφ, hφ, h1⟩ := except_bind_eq_ok h
      obtain ⟨sa, ha, h2⟩ := except_bind_eq_ok h1
      obtain ⟨sψ, hψ, h3⟩ := except_bind_eq_ok h2
      obtain ⟨sb, hb, h4⟩ := except_bind_eq_ok h3
      injection h4 with hs; subst hs
      exact ⟨noTy rfl, fun hE => by
        cases hE with | split hc1 h1 hc2 h2 =>
          exact .split (elabCof_of_ecofToSCofChecked hφ hc1) ((etmToCoreExpr_binding a ha).2 h1)
            (elabCof_of_ecofToSCofChecked hψ hc2) ((etmToCoreExpr_binding b hb).2 h2)⟩
  | .glue φ T e B, _, _, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sφ, hφ, h1⟩ := except_bind_eq_ok h
      obtain ⟨sT, hT, h2⟩ := except_bind_eq_ok h1
      obtain ⟨se, he, h3⟩ := except_bind_eq_ok h2
      obtain ⟨sB, hB, h4⟩ := except_bind_eq_ok h3
      injection h4 with hs; subst hs
      exact ⟨fun hE => by cases hE with | glue hc h1 h2 h3 =>
               exact .glue (elabCof_of_ecofToSCofChecked hφ hc) ((etmToCoreExpr_binding T hT).1 h1)
                 ((etmToCoreExpr_binding e he).2 h2) ((etmToCoreExpr_binding B hB).1 h3),
             noTm rfl⟩
  | .cGlue φ a e b, _, _, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sφ, hφ, h1⟩ := except_bind_eq_ok h
      obtain ⟨sa, ha, h2⟩ := except_bind_eq_ok h1
      obtain ⟨se, he, h3⟩ := except_bind_eq_ok h2
      obtain ⟨sb, hb, h4⟩ := except_bind_eq_ok h3
      injection h4 with hs; subst hs
      exact ⟨noTy rfl, fun hE => by
        cases hE with | cGlue hc h1 h2 h3 =>
          exact .cGlue (elabCof_of_ecofToSCofChecked hφ hc) ((etmToCoreExpr_binding a ha).2 h1)
            ((etmToCoreExpr_binding e he).2 h2) ((etmToCoreExpr_binding b hb).2 h3)⟩
  | .glueTm φ T e u B a, _, _, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sφ, hφ, h1⟩ := except_bind_eq_ok h
      obtain ⟨sT, hT, h2⟩ := except_bind_eq_ok h1
      obtain ⟨se, he, h3⟩ := except_bind_eq_ok h2
      obtain ⟨su, hu, h4⟩ := except_bind_eq_ok h3
      obtain ⟨sB, hB, h5⟩ := except_bind_eq_ok h4
      obtain ⟨sa, ha, h6⟩ := except_bind_eq_ok h5
      injection h6 with hs; subst hs
      exact ⟨noTy rfl, fun hE => by
        cases hE with | glueTm hc h1 h2 h3 h4 h5 =>
          exact .glueTm (elabCof_of_ecofToSCofChecked hφ hc) ((etmToCoreExpr_binding T hT).1 h1)
            ((etmToCoreExpr_binding e he).2 h2) ((etmToCoreExpr_binding u hu).2 h3)
            ((etmToCoreExpr_binding B hB).1 h4) ((etmToCoreExpr_binding a ha).2 h5)⟩
  | .unglue φ e B g, _, _, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sφ, hφ, h1⟩ := except_bind_eq_ok h
      obtain ⟨se, he, h2⟩ := except_bind_eq_ok h1
      obtain ⟨sB, hB, h3⟩ := except_bind_eq_ok h2
      obtain ⟨sg, hg, h4⟩ := except_bind_eq_ok h3
      injection h4 with hs; subst hs
      exact ⟨noTy rfl, fun hE => by
        cases hE with | unglue hc h1 h2 h3 =>
          exact .unglue (elabCof_of_ecofToSCofChecked hφ hc) ((etmToCoreExpr_binding e he).2 h1)
            ((etmToCoreExpr_binding B hB).1 h2) ((etmToCoreExpr_binding g hg).2 h3)⟩
  | .com i A r r' φ j u b, _, _, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sA, hA, h1⟩ := except_bind_eq_ok h
      obtain ⟨sr, hr, h2⟩ := except_bind_eq_ok h1
      obtain ⟨sr', hr', h3⟩ := except_bind_eq_ok h2
      obtain ⟨sφ, hφ, h4⟩ := except_bind_eq_ok h3
      obtain ⟨su, hu, h5⟩ := except_bind_eq_ok h4
      obtain ⟨sb, hb, h6⟩ := except_bind_eq_ok h5
      injection h6 with hs; subst hs
      exact ⟨noTy rfl, fun hE => by
        cases hE with | com h1 hd1 hd2 hc h2 h3 =>
          exact .com ((etmToCoreExpr_binding A hA).1 h1) (elabDim_of_edimToSDimChecked hr hd1)
            (elabDim_of_edimToSDimChecked hr' hd2) (elabCof_of_ecofToSCofChecked hφ hc)
            ((etmToCoreExpr_binding u hu).2 h2) ((etmToCoreExpr_binding b hb).2 h3)⟩
  | .fhcom A r r' φ j u b, _, _, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sA, hA, h1⟩ := except_bind_eq_ok h
      obtain ⟨sr, hr, h2⟩ := except_bind_eq_ok h1
      obtain ⟨sr', hr', h3⟩ := except_bind_eq_ok h2
      obtain ⟨sφ, hφ, h4⟩ := except_bind_eq_ok h3
      obtain ⟨su, hu, h5⟩ := except_bind_eq_ok h4
      obtain ⟨sb, hb, h6⟩ := except_bind_eq_ok h5
      injection h6 with hs; subst hs
      exact ⟨noTy rfl, fun hE => by
        cases hE with | fhcom h1 hd1 hd2 hc h2 h3 =>
          exact .fhcom ((etmToCoreExpr_binding A hA).1 h1) (elabDim_of_edimToSDimChecked hr hd1)
            (elabDim_of_edimToSDimChecked hr' hd2) (elabCof_of_ecofToSCofChecked hφ hc)
            ((etmToCoreExpr_binding u hu).2 h2) ((etmToCoreExpr_binding b hb).2 h3)⟩
  | .coe i A r r' b, _, _, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sA, hA, h1⟩ := except_bind_eq_ok h
      obtain ⟨sr, hr, h2⟩ := except_bind_eq_ok h1
      obtain ⟨sr', hr', h3⟩ := except_bind_eq_ok h2
      obtain ⟨sb, hb, h4⟩ := except_bind_eq_ok h3
      injection h4 with hs; subst hs
      exact ⟨noTy rfl, fun hE => by
        cases hE with | coe h1 hd1 hd2 h2 =>
          exact .coe ((etmToCoreExpr_binding A hA).1 h1) (elabDim_of_edimToSDimChecked hr hd1)
            (elabDim_of_edimToSDimChecked hr' hd2) ((etmToCoreExpr_binding b hb).2 h2)⟩
  | .coeSusp i A r r' b, _, _, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sA, hA, h1⟩ := except_bind_eq_ok h
      obtain ⟨sr, hr, h2⟩ := except_bind_eq_ok h1
      obtain ⟨sr', hr', h3⟩ := except_bind_eq_ok h2
      obtain ⟨sb, hb, h4⟩ := except_bind_eq_ok h3
      injection h4 with hs; subst hs
      exact ⟨noTy rfl, fun hE => by
        cases hE with | coeSusp h1 hd1 hd2 h2 =>
          exact .coeSusp ((etmToCoreExpr_binding A hA).1 h1) (elabDim_of_edimToSDimChecked hr hd1)
            (elabDim_of_edimToSDimChecked hr' hd2) ((etmToCoreExpr_binding b hb).2 h2)⟩
  | .coeTrunc i A r r' b, _, _, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sA, hA, h1⟩ := except_bind_eq_ok h
      obtain ⟨sr, hr, h2⟩ := except_bind_eq_ok h1
      obtain ⟨sr', hr', h3⟩ := except_bind_eq_ok h2
      obtain ⟨sb, hb, h4⟩ := except_bind_eq_ok h3
      injection h4 with hs; subst hs
      exact ⟨noTy rfl, fun hE => by
        cases hE with | coeTrunc h1 hd1 hd2 h2 =>
          exact .coeTrunc ((etmToCoreExpr_binding A hA).1 h1) (elabDim_of_edimToSDimChecked hr hd1)
            (elabDim_of_edimToSDimChecked hr' hd2) ((etmToCoreExpr_binding b hb).2 h2)⟩
  | .coeId i A a0 a1 r r' b, _, _, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sA, hA, h1⟩ := except_bind_eq_ok h
      obtain ⟨sa0, ha0, h2⟩ := except_bind_eq_ok h1
      obtain ⟨sa1, ha1, h3⟩ := except_bind_eq_ok h2
      obtain ⟨sr, hr, h4⟩ := except_bind_eq_ok h3
      obtain ⟨sr', hr', h5⟩ := except_bind_eq_ok h4
      obtain ⟨sb, hb, h6⟩ := except_bind_eq_ok h5
      injection h6 with hs; subst hs
      exact ⟨noTy rfl, fun hE => by
        cases hE with | coeId h1 h2 h3 hd1 hd2 h4 =>
          exact .coeId ((etmToCoreExpr_binding A hA).1 h1) ((etmToCoreExpr_binding a0 ha0).2 h2)
            ((etmToCoreExpr_binding a1 ha1).2 h3) (elabDim_of_edimToSDimChecked hr hd1)
            (elabDim_of_edimToSDimChecked hr' hd2) ((etmToCoreExpr_binding b hb).2 h4)⟩
  | .coeQuot i A x y R r r' b, _, _, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sA, hA, h1⟩ := except_bind_eq_ok h
      obtain ⟨sR, hR, h2⟩ := except_bind_eq_ok h1
      obtain ⟨sr, hr, h3⟩ := except_bind_eq_ok h2
      obtain ⟨sr', hr', h4⟩ := except_bind_eq_ok h3
      obtain ⟨sb, hb, h5⟩ := except_bind_eq_ok h4
      injection h5 with hs; subst hs
      exact ⟨noTy rfl, fun hE => by
        cases hE with | coeQuot h1 h2 hd1 hd2 h3 =>
          exact .coeQuot ((etmToCoreExpr_binding A hA).1 h1) ((etmToCoreExpr_binding R hR).1 h2)
            (elabDim_of_edimToSDimChecked hr hd1) (elabDim_of_edimToSDimChecked hr' hd2)
            ((etmToCoreExpr_binding b hb).2 h3)⟩
  | .coePushout i A B C f g r r' b, _, _, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sA, hA, h1⟩ := except_bind_eq_ok h
      obtain ⟨sB, hB, h2⟩ := except_bind_eq_ok h1
      obtain ⟨sC, hC, h3⟩ := except_bind_eq_ok h2
      obtain ⟨sf, hf, h4⟩ := except_bind_eq_ok h3
      obtain ⟨sg, hg, h5⟩ := except_bind_eq_ok h4
      obtain ⟨sr, hr, h6⟩ := except_bind_eq_ok h5
      obtain ⟨sr', hr', h7⟩ := except_bind_eq_ok h6
      obtain ⟨sb, hb, h8⟩ := except_bind_eq_ok h7
      injection h8 with hs; subst hs
      exact ⟨noTy rfl, fun hE => by
        cases hE with | coePushout h1 h2 h3 h4 h5 hd1 hd2 h6 =>
          exact .coePushout ((etmToCoreExpr_binding A hA).1 h1) ((etmToCoreExpr_binding B hB).1 h2)
            ((etmToCoreExpr_binding C hC).1 h3) ((etmToCoreExpr_binding f hf).2 h4)
            ((etmToCoreExpr_binding g hg).2 h5) (elabDim_of_edimToSDimChecked hr hd1)
            (elabDim_of_edimToSDimChecked hr' hd2) ((etmToCoreExpr_binding b hb).2 h6)⟩
  | .hcom A r r' φ j u b, _, _, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sA, hA, h1⟩ := except_bind_eq_ok h
      obtain ⟨sr, hr, h2⟩ := except_bind_eq_ok h1
      obtain ⟨sr', hr', h3⟩ := except_bind_eq_ok h2
      obtain ⟨sφ, hφ, h4⟩ := except_bind_eq_ok h3
      obtain ⟨su, hu, h5⟩ := except_bind_eq_ok h4
      obtain ⟨sb, hb, h6⟩ := except_bind_eq_ok h5
      injection h6 with hs; subst hs
      exact ⟨noTy rfl, fun hE => by
        cases hE with | hcom h1 hd1 hd2 hc h2 h3 =>
          exact .hcom ((etmToCoreExpr_binding A hA).1 h1) (elabDim_of_edimToSDimChecked hr hd1)
            (elabDim_of_edimToSDimChecked hr' hd2) (elabCof_of_ecofToSCofChecked hφ hc)
            ((etmToCoreExpr_binding u hu).2 h2) ((etmToCoreExpr_binding b hb).2 h3)⟩
  | .emptyRec x C u, _, _, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sC, hC, h1⟩ := except_bind_eq_ok h
      obtain ⟨su, hu, h2⟩ := except_bind_eq_ok h1
      injection h2 with hs; subst hs
      exact ⟨noTy rfl, fun hE => by
        cases hE with | emptyRec h1 h2 => exact .emptyRec ((etmToCoreExpr_binding C hC).1 h1) ((etmToCoreExpr_binding u hu).2 h2)⟩
  | .boolRec x C u u0 u1, _, _, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sC, hC, h1⟩ := except_bind_eq_ok h
      obtain ⟨su, hu, h2⟩ := except_bind_eq_ok h1
      obtain ⟨su0, hu0, h3⟩ := except_bind_eq_ok h2
      obtain ⟨su1, hu1, h4⟩ := except_bind_eq_ok h3
      injection h4 with hs; subst hs
      exact ⟨noTy rfl, fun hE => by
        cases hE with | boolRec h1 h2 h3 h4 =>
          exact .boolRec ((etmToCoreExpr_binding C hC).1 h1) ((etmToCoreExpr_binding u hu).2 h2)
            ((etmToCoreExpr_binding u0 hu0).2 h3) ((etmToCoreExpr_binding u1 hu1).2 h4)⟩
  | .natRec x C z k r s' u, _, _, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sC, hC, h1⟩ := except_bind_eq_ok h
      obtain ⟨sz, hz, h2⟩ := except_bind_eq_ok h1
      obtain ⟨ss, hss, h3⟩ := except_bind_eq_ok h2
      obtain ⟨su, hu, h4⟩ := except_bind_eq_ok h3
      injection h4 with hs; subst hs
      exact ⟨noTy rfl, fun hE => by
        cases hE with | natRec h1 h2 h3 h4 =>
          exact .natRec ((etmToCoreExpr_binding C hC).1 h1) ((etmToCoreExpr_binding z hz).2 h2)
            ((etmToCoreExpr_binding s' hss).2 h3) ((etmToCoreExpr_binding u hu).2 h4)⟩
  | .sumRec x C a u0 b v u, _, _, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sC, hC, h1⟩ := except_bind_eq_ok h
      obtain ⟨su0, hu0, h2⟩ := except_bind_eq_ok h1
      obtain ⟨sv, hv, h3⟩ := except_bind_eq_ok h2
      obtain ⟨su, hu, h4⟩ := except_bind_eq_ok h3
      injection h4 with hs; subst hs
      exact ⟨noTy rfl, fun hE => by
        cases hE with | sumRec h1 h2 h3 h4 =>
          exact .sumRec ((etmToCoreExpr_binding C hC).1 h1) ((etmToCoreExpr_binding u0 hu0).2 h2)
            ((etmToCoreExpr_binding v hv).2 h3) ((etmToCoreExpr_binding u hu).2 h4)⟩
  | .listRec x C z h' t' r col xs, _, _, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sC, hC, h1⟩ := except_bind_eq_ok h
      obtain ⟨sz, hz, h2⟩ := except_bind_eq_ok h1
      obtain ⟨scol, hcol, h3⟩ := except_bind_eq_ok h2
      obtain ⟨sxs, hxs, h4⟩ := except_bind_eq_ok h3
      injection h4 with hs; subst hs
      exact ⟨noTy rfl, fun hE => by
        cases hE with | listRec h1 h2 h3 h4 =>
          exact .listRec ((etmToCoreExpr_binding C hC).1 h1) ((etmToCoreExpr_binding z hz).2 h2)
            ((etmToCoreExpr_binding col hcol).2 h3) ((etmToCoreExpr_binding xs hxs).2 h4)⟩
  | .s1Rec x C b i l sc, _, _, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sC, hC, h1⟩ := except_bind_eq_ok h
      obtain ⟨sb, hb, h2⟩ := except_bind_eq_ok h1
      obtain ⟨sl, hl, h3⟩ := except_bind_eq_ok h2
      obtain ⟨ssc, hsc, h4⟩ := except_bind_eq_ok h3
      injection h4 with hs; subst hs
      exact ⟨noTy rfl, fun hE => by
        cases hE with | s1Rec h1 h2 h3 h4 =>
          exact .s1Rec ((etmToCoreExpr_binding C hC).1 h1) ((etmToCoreExpr_binding b hb).2 h2)
            ((etmToCoreExpr_binding l hl).2 h3) ((etmToCoreExpr_binding sc hsc).2 h4)⟩
  | .suspRec x C nT sT a i m sc, _, _, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sC, hC, h1⟩ := except_bind_eq_ok h
      obtain ⟨sn, hn, h2⟩ := except_bind_eq_ok h1
      obtain ⟨ss, hss, h3⟩ := except_bind_eq_ok h2
      obtain ⟨sm, hm, h4⟩ := except_bind_eq_ok h3
      obtain ⟨ssc, hsc, h5⟩ := except_bind_eq_ok h4
      injection h5 with hs; subst hs
      exact ⟨noTy rfl, fun hE => by
        cases hE with | suspRec h1 h2 h3 h4 h5 =>
          exact .suspRec ((etmToCoreExpr_binding C hC).1 h1) ((etmToCoreExpr_binding nT hn).2 h2)
            ((etmToCoreExpr_binding sT hss).2 h3) ((etmToCoreExpr_binding m hm).2 h4)
            ((etmToCoreExpr_binding sc hsc).2 h5)⟩
  | .truncRec x C a f sq sc, _, _, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sC, hC, h1⟩ := except_bind_eq_ok h
      obtain ⟨sf, hf, h2⟩ := except_bind_eq_ok h1
      obtain ⟨ssq, hsq, h3⟩ := except_bind_eq_ok h2
      obtain ⟨ssc, hsc, h4⟩ := except_bind_eq_ok h3
      injection h4 with hs; subst hs
      exact ⟨noTy rfl, fun hE => by
        cases hE with | truncRec h1 h2 h3 h4 =>
          exact .truncRec ((etmToCoreExpr_binding C hC).1 h1) ((etmToCoreExpr_binding f hf).2 h2)
            ((etmToCoreExpr_binding sq hsq).2 h3) ((etmToCoreExpr_binding sc hsc).2 h4)⟩
  | .idRec y p C A a0 d e, _, _, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sC, hC, h1⟩ := except_bind_eq_ok h
      obtain ⟨sA, hA, h2⟩ := except_bind_eq_ok h1
      obtain ⟨sa0, ha0, h3⟩ := except_bind_eq_ok h2
      obtain ⟨sd, hd, h4⟩ := except_bind_eq_ok h3
      obtain ⟨se, he, h5⟩ := except_bind_eq_ok h4
      injection h5 with hs; subst hs
      exact ⟨noTy rfl, fun hE => by
        cases hE with | idRec hA' ha0' hC' hd' he' =>
          exact .idRec ((etmToCoreExpr_binding A hA).1 hA') ((etmToCoreExpr_binding a0 ha0).2 ha0')
            ((etmToCoreExpr_binding C hC).1 hC') ((etmToCoreExpr_binding d hd).2 hd')
            ((etmToCoreExpr_binding e he).2 he')⟩
  | .quotRec x C a f eq tr sc, _, _, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sC, hC, h1⟩ := except_bind_eq_ok h
      obtain ⟨sf, hf, h2⟩ := except_bind_eq_ok h1
      obtain ⟨seq, heq, h3⟩ := except_bind_eq_ok h2
      obtain ⟨str, htr, h4⟩ := except_bind_eq_ok h3
      obtain ⟨ssc, hsc, h5⟩ := except_bind_eq_ok h4
      injection h5 with hs; subst hs
      exact ⟨noTy rfl, fun hE => by
        cases hE with | quotRec h1 h2 h3 h4 h5 =>
          exact .quotRec ((etmToCoreExpr_binding C hC).1 h1) ((etmToCoreExpr_binding f hf).2 h2)
            ((etmToCoreExpr_binding eq heq).2 h3) ((etmToCoreExpr_binding tr htr).2 h4)
            ((etmToCoreExpr_binding sc hsc).2 h5)⟩
  | .pushoutRec x M a fl b fr cp i fg sc, _, _, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sM, hM, h1⟩ := except_bind_eq_ok h
      obtain ⟨sfl, hfl, h2⟩ := except_bind_eq_ok h1
      obtain ⟨sfr, hfr, h3⟩ := except_bind_eq_ok h2
      obtain ⟨sfg, hfg, h4⟩ := except_bind_eq_ok h3
      obtain ⟨ssc, hsc, h5⟩ := except_bind_eq_ok h4
      injection h5 with hs; subst hs
      exact ⟨noTy rfl, fun hE => by
        cases hE with | pushoutRec h1 h2 h3 h4 h5 =>
          exact .pushoutRec ((etmToCoreExpr_binding M hM).1 h1) ((etmToCoreExpr_binding fl hfl).2 h2)
            ((etmToCoreExpr_binding fr hfr).2 h3) ((etmToCoreExpr_binding fg hfg).2 h4)
            ((etmToCoreExpr_binding sc hsc).2 h5)⟩
  | .emeta _ _ _, _, _, _, h => by
      cases h1 : st.sawFaceBlock <;> cases h2 : st.sawScopeEscape <;> simp [etmToCoreExpr, h1, h2] at h

/-- **`etmToCoreExpr` Type Binder-Capture Freedom (`#150`, strictly `[propext, Quot.sound]`):**
    Elaborating an emitted `CoreExpr` type `s` via core `elabTy` preserves exact de Bruijn term,
    dimension, cofibration, and global binding across every `ETm` constructor. -/
theorem etmToCoreExpr_elabTy_binding {fuel : Nat} {mod : ModName} {decl : Name} {sp sp1 : Span}
    {st : ElabState} {syms : List SymEntry} {curMod : ModName} {impMods : List ModName}
    {lctx dNames tNames : List Name} {t : ETm} {s : CoreExpr}
    {ty : Ty dNames.length tNames.length}
    (hEmit : etmToCoreExpr fuel mod decl sp st dNames tNames t = .ok s)
    (hElab : elabTy syms curMod impMods lctx sp1 dNames tNames s = .ok ty) :
    ETmMatchesTy syms curMod impMods dNames.length tNames.length t ty :=
  (etmToCoreExpr_binding t hEmit).1 (elabTy_sound hElab)

/-- **`etmToCoreExpr` Term Binder-Capture Freedom (`#150`, strictly `[propext, Quot.sound]`):**
    Elaborating an emitted `CoreExpr` term `s` via core `elabTm` preserves exact de Bruijn term,
    dimension, cofibration, and global binding across every `ETm` constructor — including inside
    unvalidated `theorem` and `opaque` bodies. -/
theorem etmToCoreExpr_elabTm_binding {fuel : Nat} {mod : ModName} {decl : Name} {sp sp1 : Span}
    {st : ElabState} {syms : List SymEntry} {curMod : ModName} {impMods : List ModName}
    {lctx dNames tNames : List Name} {t : ETm} {s : CoreExpr}
    {tm : Tm dNames.length tNames.length}
    (hEmit : etmToCoreExpr fuel mod decl sp st dNames tNames t = .ok s)
    (hElab : elabTm syms curMod impMods lctx sp1 dNames tNames s = .ok tm) :
    ETmMatchesTm syms curMod impMods dNames.length tNames.length t tm :=
  (etmToCoreExpr_binding t hEmit).2 (elabTm_sound hElab)

end Feijoa.Frontend.Surface
