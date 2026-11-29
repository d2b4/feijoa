import Feijoa.Extract.Residualize.Sound

namespace Feijoa.Extract

open Feijoa.Syntax
open Feijoa.Rules

/-! ## 8. Top-Level Entry-Point Extraction (`extractToIR`) & `extract_sound` -/

/-- Match an `IRTy` against a first-order observable `DataTy`. -/
def irTyToDataTy : IRTy → Option DataTy
  | .unit => some .unit
  | .bool => some .bool
  | .nat => some .nat
  | .pair A B => do
      let dA ← irTyToDataTy A
      let dB ← irTyToDataTy B
      some (.pair dA dB)
  | .sum A B => do
      let dA ← irTyToDataTy A
      let dB ← irTyToDataTy B
      some (.sum dA dB)
  | .list A => do
      let dA ← irTyToDataTy A
      some (.list dA)
  | .arr _ _ => none

theorem irTyToDataTy_toIR : ∀ {T : IRTy} {D : DataTy}, irTyToDataTy T = some D → T = D.toIR
  | .unit, _, h => by cases h; rfl
  | .bool, _, h => by cases h; rfl
  | .nat, _, h => by cases h; rfl
  | .pair A B, _, h => by
      cases hA : irTyToDataTy A with
      | none => simp [irTyToDataTy, hA] at h
      | some dA =>
          cases hB : irTyToDataTy B with
          | none => simp [irTyToDataTy, hA, hB] at h
          | some dB =>
              simp [irTyToDataTy, hA, hB] at h; subst h
              rw [irTyToDataTy_toIR hA, irTyToDataTy_toIR hB]
  | .sum A B, _, h => by
      cases hA : irTyToDataTy A with
      | none => simp [irTyToDataTy, hA] at h
      | some dA =>
          cases hB : irTyToDataTy B with
          | none => simp [irTyToDataTy, hA, hB] at h
          | some dB =>
              simp [irTyToDataTy, hA, hB] at h; subst h
              rw [irTyToDataTy_toIR hA, irTyToDataTy_toIR hB]
  | .list A, _, h => by
      cases hA : irTyToDataTy A with
      | none => simp [irTyToDataTy, hA] at h
      | some dA =>
          simp [irTyToDataTy, hA] at h; subst h
          rw [irTyToDataTy_toIR hA]
  | .arr _ _, _, h => by cases h

/-- Peel curried `DataTy` inputs and final `DataTy` output from an erased `IRTy`. -/
def irTyToExportSig : IRTy → Option ExportSig
  | .arr A B => do
      let dA ← irTyToDataTy A
      let es ← irTyToExportSig B
      some { inputs := dA :: es.inputs, output := es.output }
  | T => do
      let dOut ← irTyToDataTy T
      some { inputs := [], output := dOut }

theorem irTyToExportSig_toIRTy :
    ∀ {T : IRTy} {es : ExportSig}, irTyToExportSig T = some es → T = es.toIRTy
  | .arr A B, _, h => by
      cases hA : irTyToDataTy A with
      | none => simp [irTyToExportSig, hA] at h
      | some dA =>
          cases hB : irTyToExportSig B with
          | none => simp [irTyToExportSig, hA, hB] at h
          | some es' =>
              simp [irTyToExportSig, hA, hB] at h; subst h
              simp only [ExportSig.toIRTy, List.foldr_cons]
              rw [irTyToDataTy_toIR hA, irTyToExportSig_toIRTy hB]
  | .unit, _, h => by simp [irTyToExportSig, irTyToDataTy] at h; subst h; rfl
  | .bool, _, h => by simp [irTyToExportSig, irTyToDataTy] at h; subst h; rfl
  | .nat, _, h => by simp [irTyToExportSig, irTyToDataTy] at h; subst h; rfl
  | .pair A B, _, h => by
      cases hOut : irTyToDataTy (.pair A B) with
      | none => simp [irTyToExportSig, hOut] at h
      | some dOut =>
          simp [irTyToExportSig, hOut] at h; subst h
          exact irTyToDataTy_toIR hOut
  | .sum A B, _, h => by
      cases hOut : irTyToDataTy (.sum A B) with
      | none => simp [irTyToExportSig, hOut] at h
      | some dOut =>
          simp [irTyToExportSig, hOut] at h; subst h
          exact irTyToDataTy_toIR hOut
  | .list A, _, h => by
      cases hOut : irTyToDataTy (.list A) with
      | none => simp [irTyToExportSig, hOut] at h
      | some dOut =>
          simp [irTyToExportSig, hOut] at h; subst h
          exact irTyToDataTy_toIR hOut

/-- Packaged verified extraction output: inferred observable `ExportSig`, decoded
    erasure shape `shape` (computed from the same `extNormTy` + `eraseCoreShape` pass
    used for lowering), and closed `IRExpr`. -/
structure ExtractedProg where
  sig : ExportSig
  shape : EShape
  ir : IRExpr [] sig.toIRTy
  deriving DecidableEq, Repr

/-- True iff the decoded entry erasure shape carries caller-supplied erased proof
    obligations (guaranteed meaningful by `extractToIRWith_noPreconds_sound`). -/
def ExtractedProg.hasErasedInputPreconds (p : ExtractedProg) : Bool :=
  p.shape.hasErasedInput

private theorem lvl_lmap_of_inScope0 (f : Nat → Lvl) :
    ∀ {l : Lvl}, l.inScope 0 = true → l.lmap f = l
  | .zero, _ => rfl
  | .succ l, h => congrArg Lvl.succ (lvl_lmap_of_inScope0 f h)
  | .lmax _ _, h => by
      simp only [Lvl.inScope, Bool.and_eq_true] at h
      simp only [Lvl.lmap, lvl_lmap_of_inScope0 f h.1, lvl_lmap_of_inScope0 f h.2]
  | .lvar _, h => by simp [Lvl.inScope] at h

private theorem list_lmap_of_all_inScope0 (f : Nat → Lvl) :
    ∀ {ls : List Lvl}, ls.all (Lvl.inScope 0) = true → ls.map (Lvl.lmap f) = ls
  | [], _ => rfl
  | _ :: _, h => by
      simp only [List.all_cons, Bool.and_eq_true] at h
      simp only [List.map_cons, lvl_lmap_of_inScope0 f h.1, list_lmap_of_all_inScope0 f h.2]

mutual
  private theorem ty_lmap_of_lvlScoped0 (f : Nat → Lvl) {d n : Nat} :
      ∀ {A : Ty d n}, A.lvlScoped 0 = true → A.lmap f = A
    | .empty, _ | .unit, _ | .bool, _ | .nat, _ | .s1, _ => rfl
    | .u _, h => congrArg Ty.u (lvl_lmap_of_inScope0 f h)
    | .sum _ _, h => by
        simp only [Ty.lvlScoped, Bool.and_eq_true] at h
        simp only [Ty.lmap, ty_lmap_of_lvlScoped0 f h.1, ty_lmap_of_lvlScoped0 f h.2]
    | .pi _ _, h => by
        simp only [Ty.lvlScoped, Bool.and_eq_true] at h
        simp only [Ty.lmap, ty_lmap_of_lvlScoped0 f h.1, ty_lmap_of_lvlScoped0 f h.2]
    | .sigma _ _, h => by
        simp only [Ty.lvlScoped, Bool.and_eq_true] at h
        simp only [Ty.lmap, ty_lmap_of_lvlScoped0 f h.1, ty_lmap_of_lvlScoped0 f h.2]
    | .pathP _ _ _, h => by
        simp only [Ty.lvlScoped, Bool.and_eq_true] at h
        simp only [Ty.lmap, ty_lmap_of_lvlScoped0 f h.1.1, tm_lmap_of_lvlScoped0 f h.1.2, tm_lmap_of_lvlScoped0 f h.2]
    | .el _, h => congrArg Ty.el (tm_lmap_of_lvlScoped0 f h)
    | .glue _ _ _ _, h => by
        simp only [Ty.lvlScoped, Bool.and_eq_true] at h
        simp only [Ty.lmap, ty_lmap_of_lvlScoped0 f h.1.1, tm_lmap_of_lvlScoped0 f h.1.2, ty_lmap_of_lvlScoped0 f h.2]
    | .list _, h => congrArg Ty.list (ty_lmap_of_lvlScoped0 f h)
    | .susp _, h => congrArg Ty.susp (ty_lmap_of_lvlScoped0 f h)
    | .trunc _, h => congrArg Ty.trunc (ty_lmap_of_lvlScoped0 f h)
    | .id _ _ _, h => by
        simp only [Ty.lvlScoped, Bool.and_eq_true] at h
        simp only [Ty.lmap, ty_lmap_of_lvlScoped0 f h.1.1, tm_lmap_of_lvlScoped0 f h.1.2, tm_lmap_of_lvlScoped0 f h.2]
    | .quot _ _, h => by
        simp only [Ty.lvlScoped, Bool.and_eq_true] at h
        simp only [Ty.lmap, ty_lmap_of_lvlScoped0 f h.1, ty_lmap_of_lvlScoped0 f h.2]
    | .pushout _ _ _ _ _, h => by
        simp only [Ty.lvlScoped, Bool.and_eq_true] at h
        simp only [Ty.lmap, ty_lmap_of_lvlScoped0 f h.1.1.1.1, ty_lmap_of_lvlScoped0 f h.1.1.1.2,
          ty_lmap_of_lvlScoped0 f h.1.1.2, tm_lmap_of_lvlScoped0 f h.1.2, tm_lmap_of_lvlScoped0 f h.2]

  private theorem tm_lmap_of_lvlScoped0 (f : Nat → Lvl) {d n : Nat} :
      ∀ {t : Tm d n}, t.lvlScoped 0 = true → t.lmap f = t
    | .var _, _ | .tt, _ | .true, _ | .false, _ | .zero, _ | .natLit _, _ | .abort, _
    | .nil, _ | .base, _ | .loop _, _ | .north, _ | .south, _ => rfl
    | .const _ _, h => by simp only [Tm.lmap, list_lmap_of_all_inScope0 f h]
    | .emptyRec _ _, h => by
        simp only [Tm.lvlScoped, Bool.and_eq_true] at h
        simp only [Tm.lmap, ty_lmap_of_lvlScoped0 f h.1, tm_lmap_of_lvlScoped0 f h.2]
    | .boolRec _ _ _ _, h => by
        simp only [Tm.lvlScoped, Bool.and_eq_true] at h
        simp only [Tm.lmap, ty_lmap_of_lvlScoped0 f h.1.1.1, tm_lmap_of_lvlScoped0 f h.1.1.2,
          tm_lmap_of_lvlScoped0 f h.1.2, tm_lmap_of_lvlScoped0 f h.2]
    | .succ _, h => congrArg Tm.succ (tm_lmap_of_lvlScoped0 f h)
    | .natRec _ _ _ _, h => by
        simp only [Tm.lvlScoped, Bool.and_eq_true] at h
        simp only [Tm.lmap, ty_lmap_of_lvlScoped0 f h.1.1.1, tm_lmap_of_lvlScoped0 f h.1.1.2,
          tm_lmap_of_lvlScoped0 f h.1.2, tm_lmap_of_lvlScoped0 f h.2]
    | .inl _, h => congrArg Tm.inl (tm_lmap_of_lvlScoped0 f h)
    | .inr _, h => congrArg Tm.inr (tm_lmap_of_lvlScoped0 f h)
    | .sumRec _ _ _ _, h => by
        simp only [Tm.lvlScoped, Bool.and_eq_true] at h
        simp only [Tm.lmap, ty_lmap_of_lvlScoped0 f h.1.1.1, tm_lmap_of_lvlScoped0 f h.1.1.2,
          tm_lmap_of_lvlScoped0 f h.1.2, tm_lmap_of_lvlScoped0 f h.2]
    | .lam _ _, h => by
        simp only [Tm.lvlScoped, Bool.and_eq_true] at h
        simp only [Tm.lmap, ty_lmap_of_lvlScoped0 f h.1, tm_lmap_of_lvlScoped0 f h.2]
    | .app _ _, h => by
        simp only [Tm.lvlScoped, Bool.and_eq_true] at h
        simp only [Tm.lmap, tm_lmap_of_lvlScoped0 f h.1, tm_lmap_of_lvlScoped0 f h.2]
    | .pair _ _, h => by
        simp only [Tm.lvlScoped, Bool.and_eq_true] at h
        simp only [Tm.lmap, tm_lmap_of_lvlScoped0 f h.1, tm_lmap_of_lvlScoped0 f h.2]
    | .fst _, h => congrArg Tm.fst (tm_lmap_of_lvlScoped0 f h)
    | .snd _, h => congrArg Tm.snd (tm_lmap_of_lvlScoped0 f h)
    | .plam _, h => congrArg Tm.plam (tm_lmap_of_lvlScoped0 f h)
    | .papp _ r, h => congrArg (fun x => Tm.papp x r) (tm_lmap_of_lvlScoped0 f h)
    | .split _ _ _ _, h => by
        simp only [Tm.lvlScoped, Bool.and_eq_true] at h
        simp only [Tm.lmap, tm_lmap_of_lvlScoped0 f h.1, tm_lmap_of_lvlScoped0 f h.2]
    | .com _ _ _ _ _ _, h => by
        simp only [Tm.lvlScoped, Bool.and_eq_true] at h
        simp only [Tm.lmap, ty_lmap_of_lvlScoped0 f h.1.1, tm_lmap_of_lvlScoped0 f h.1.2, tm_lmap_of_lvlScoped0 f h.2]
    | .fhcom _ _ _ _ _ _, h => by
        simp only [Tm.lvlScoped, Bool.and_eq_true] at h
        simp only [Tm.lmap, ty_lmap_of_lvlScoped0 f h.1.1, tm_lmap_of_lvlScoped0 f h.1.2, tm_lmap_of_lvlScoped0 f h.2]
    | .ann _ _, h => by
        simp only [Tm.lvlScoped, Bool.and_eq_true] at h
        simp only [Tm.lmap, tm_lmap_of_lvlScoped0 f h.1, ty_lmap_of_lvlScoped0 f h.2]
    | .cEmpty _, h => congrArg Tm.cEmpty (lvl_lmap_of_inScope0 f h)
    | .cUnit _, h => congrArg Tm.cUnit (lvl_lmap_of_inScope0 f h)
    | .cBool _, h => congrArg Tm.cBool (lvl_lmap_of_inScope0 f h)
    | .cNat _, h => congrArg Tm.cNat (lvl_lmap_of_inScope0 f h)
    | .cU _ _, h => by
        simp only [Tm.lvlScoped, Bool.and_eq_true] at h
        simp only [Tm.lmap, lvl_lmap_of_inScope0 f h.1, lvl_lmap_of_inScope0 f h.2]
    | .cSum _ _, h => by
        simp only [Tm.lvlScoped, Bool.and_eq_true] at h
        simp only [Tm.lmap, tm_lmap_of_lvlScoped0 f h.1, tm_lmap_of_lvlScoped0 f h.2]
    | .cPi _ _, h => by
        simp only [Tm.lvlScoped, Bool.and_eq_true] at h
        simp only [Tm.lmap, tm_lmap_of_lvlScoped0 f h.1, tm_lmap_of_lvlScoped0 f h.2]
    | .cSigma _ _, h => by
        simp only [Tm.lvlScoped, Bool.and_eq_true] at h
        simp only [Tm.lmap, tm_lmap_of_lvlScoped0 f h.1, tm_lmap_of_lvlScoped0 f h.2]
    | .cPathP _ _ _, h => by
        simp only [Tm.lvlScoped, Bool.and_eq_true] at h
        simp only [Tm.lmap, tm_lmap_of_lvlScoped0 f h.1.1, tm_lmap_of_lvlScoped0 f h.1.2, tm_lmap_of_lvlScoped0 f h.2]
    | .cGlue _ _ _ _, h => by
        simp only [Tm.lvlScoped, Bool.and_eq_true] at h
        simp only [Tm.lmap, tm_lmap_of_lvlScoped0 f h.1.1, tm_lmap_of_lvlScoped0 f h.1.2, tm_lmap_of_lvlScoped0 f h.2]
    | .lift _, h => congrArg Tm.lift (tm_lmap_of_lvlScoped0 f h)
    | .glueTm _ _ _ _ _ _, h => by
        simp only [Tm.lvlScoped, Bool.and_eq_true] at h
        simp only [Tm.lmap, ty_lmap_of_lvlScoped0 f h.1.1.1.1, tm_lmap_of_lvlScoped0 f h.1.1.1.2,
          ty_lmap_of_lvlScoped0 f h.1.1.2, tm_lmap_of_lvlScoped0 f h.1.2, tm_lmap_of_lvlScoped0 f h.2]
    | .unglue _ _ _ _, h => by
        simp only [Tm.lvlScoped, Bool.and_eq_true] at h
        simp only [Tm.lmap, tm_lmap_of_lvlScoped0 f h.1.1, ty_lmap_of_lvlScoped0 f h.1.2, tm_lmap_of_lvlScoped0 f h.2]
    | .cons _ _, h => by
        simp only [Tm.lvlScoped, Bool.and_eq_true] at h
        simp only [Tm.lmap, tm_lmap_of_lvlScoped0 f h.1, tm_lmap_of_lvlScoped0 f h.2]
    | .listRec _ _ _ _, h => by
        simp only [Tm.lvlScoped, Bool.and_eq_true] at h
        simp only [Tm.lmap, ty_lmap_of_lvlScoped0 f h.1.1.1, tm_lmap_of_lvlScoped0 f h.1.1.2,
          tm_lmap_of_lvlScoped0 f h.1.2, tm_lmap_of_lvlScoped0 f h.2]
    | .cList _, h => congrArg Tm.cList (tm_lmap_of_lvlScoped0 f h)
    | .s1Rec _ _ _ _, h => by
        simp only [Tm.lvlScoped, Bool.and_eq_true] at h
        simp only [Tm.lmap, ty_lmap_of_lvlScoped0 f h.1.1.1, tm_lmap_of_lvlScoped0 f h.1.1.2,
          tm_lmap_of_lvlScoped0 f h.1.2, tm_lmap_of_lvlScoped0 f h.2]
    | .cS1 _, h => congrArg Tm.cS1 (lvl_lmap_of_inScope0 f h)
    | .merid _ r, h => congrArg (fun x => Tm.merid x r) (tm_lmap_of_lvlScoped0 f h)
    | .suspRec _ _ _ _ _, h => by
        simp only [Tm.lvlScoped, Bool.and_eq_true] at h
        simp only [Tm.lmap, ty_lmap_of_lvlScoped0 f h.1.1.1.1, tm_lmap_of_lvlScoped0 f h.1.1.1.2,
          tm_lmap_of_lvlScoped0 f h.1.1.2, tm_lmap_of_lvlScoped0 f h.1.2, tm_lmap_of_lvlScoped0 f h.2]
    | .cSusp _, h => congrArg Tm.cSusp (tm_lmap_of_lvlScoped0 f h)
    | .inTrunc _, h => congrArg Tm.inTrunc (tm_lmap_of_lvlScoped0 f h)
    | .squash _ _ _, h => by
        simp only [Tm.lvlScoped, Bool.and_eq_true] at h
        simp only [Tm.lmap, tm_lmap_of_lvlScoped0 f h.1, tm_lmap_of_lvlScoped0 f h.2]
    | .truncRec _ _ _ _, h => by
        simp only [Tm.lvlScoped, Bool.and_eq_true] at h
        simp only [Tm.lmap, ty_lmap_of_lvlScoped0 f h.1.1.1, tm_lmap_of_lvlScoped0 f h.1.1.2,
          tm_lmap_of_lvlScoped0 f h.1.2, tm_lmap_of_lvlScoped0 f h.2]
    | .cTrunc _, h => congrArg Tm.cTrunc (tm_lmap_of_lvlScoped0 f h)
    | .idIn φ _, h => congrArg (Tm.idIn φ) (tm_lmap_of_lvlScoped0 f h)
    | .idRec _ _ _ _ _, h => by
        simp only [Tm.lvlScoped, Bool.and_eq_true] at h
        simp only [Tm.lmap, ty_lmap_of_lvlScoped0 f h.1.1.1.1, tm_lmap_of_lvlScoped0 f h.1.1.1.2,
          ty_lmap_of_lvlScoped0 f h.1.1.2, tm_lmap_of_lvlScoped0 f h.1.2, tm_lmap_of_lvlScoped0 f h.2]
    | .cId _ _ _, h => by
        simp only [Tm.lvlScoped, Bool.and_eq_true] at h
        simp only [Tm.lmap, tm_lmap_of_lvlScoped0 f h.1.1, tm_lmap_of_lvlScoped0 f h.1.2, tm_lmap_of_lvlScoped0 f h.2]
    | .quotIn _, h => congrArg Tm.quotIn (tm_lmap_of_lvlScoped0 f h)
    | .quotEq _ _ _ _, h | .glueP _ _ _ _, h => by
        simp only [Tm.lvlScoped, Bool.and_eq_true] at h
        simp only [Tm.lmap, tm_lmap_of_lvlScoped0 f h.1.1, tm_lmap_of_lvlScoped0 f h.1.2, tm_lmap_of_lvlScoped0 f h.2]
    | .quotTrunc _ _ _ _ _ _, h => by
        simp only [Tm.lvlScoped, Bool.and_eq_true] at h
        simp only [Tm.lmap, tm_lmap_of_lvlScoped0 f h.1.1.1, tm_lmap_of_lvlScoped0 f h.1.1.2,
          tm_lmap_of_lvlScoped0 f h.1.2, tm_lmap_of_lvlScoped0 f h.2]
    | .quotRec _ _ _ _ _, h => by
        simp only [Tm.lvlScoped, Bool.and_eq_true] at h
        simp only [Tm.lmap, ty_lmap_of_lvlScoped0 f h.1.1.1.1, tm_lmap_of_lvlScoped0 f h.1.1.1.2,
          tm_lmap_of_lvlScoped0 f h.1.1.2, tm_lmap_of_lvlScoped0 f h.1.2, tm_lmap_of_lvlScoped0 f h.2]
    | .cQuot _ _, h => by
        simp only [Tm.lvlScoped, Bool.and_eq_true] at h
        simp only [Tm.lmap, tm_lmap_of_lvlScoped0 f h.1, tm_lmap_of_lvlScoped0 f h.2]
    | .inlP _, h => congrArg Tm.inlP (tm_lmap_of_lvlScoped0 f h)
    | .inrP _, h => congrArg Tm.inrP (tm_lmap_of_lvlScoped0 f h)
    | .pushoutRec _ _ _ _ _, h => by
        simp only [Tm.lvlScoped, Bool.and_eq_true] at h
        simp only [Tm.lmap, ty_lmap_of_lvlScoped0 f h.1.1.1.1, tm_lmap_of_lvlScoped0 f h.1.1.1.2,
          tm_lmap_of_lvlScoped0 f h.1.1.2, tm_lmap_of_lvlScoped0 f h.1.2, tm_lmap_of_lvlScoped0 f h.2]
    | .coeHit _ _ _ _, h => by
        simp only [Tm.lvlScoped, Bool.and_eq_true] at h
        simp only [Tm.lmap, ty_lmap_of_lvlScoped0 f h.1, tm_lmap_of_lvlScoped0 f h.2]
    | .cPushout _ _ _ _ _, h => by
        simp only [Tm.lvlScoped, Bool.and_eq_true] at h
        simp only [Tm.lmap, tm_lmap_of_lvlScoped0 f h.1.1.1.1, tm_lmap_of_lvlScoped0 f h.1.1.1.2,
          tm_lmap_of_lvlScoped0 f h.1.1.2, tm_lmap_of_lvlScoped0 f h.1.2, tm_lmap_of_lvlScoped0 f h.2]
end

/-- Parameterized Stage 1 extractor: checks entry admissibility (`defDecl`, zero reachable
    `axiomDecl` or `opaqueDecl`, monomorphic `levelParams = 0`), normalizes `F3` entry types
    (`El`/static `Glue`), erases `PathP` proofs, verifies observable `ExportSig`, and lowers
    to typed `CoreIR` (with optional `--lift-bool` hoisting when `liftBool = true`). -/
def extractToIRWith (fuel : Nat) (S : Sig) (entry : DeclId) (liftBool : Bool := false) :
    Except ExtractErr ExtractedProg :=
  match S.lookup entry with
  | none => .error (.unknownEntry entry)
  | some ⟨_, .axiomDecl, _⟩ => .error (.dependsOnAxiom [entry] entry)
  | some ⟨_, .opaqueDecl _, _⟩ => .error (.dependsOnOpaque [entry] entry)
  | some ⟨_, .defDecl _, _ + 1⟩ => .error .nonDataExportType
  | some ⟨A, .defDecl body, 0⟩ =>
      match extNormTy fuel S A with
      | none => .error (.fuelExhausted [entry])
      | some A' => do
          let sh ← eraseCoreShape A'
          match sh.toIR with
          | none => .error .erasedExportType
          | some T =>
              match irTyToExportSig T with
              | none => .error .nonDataExportType
              | some es => do
                  let res ← lowerTm liftBool fuel S [entry] .nil body (some A')
                  let ir ← expectIR es.toIRTy res
                  .ok { sig := es, shape := sh, ir := ir.optCase }

/-- Top-level Stage 1 extractor (strict mode, `liftBool = false`). -/
def extractToIR (fuel : Nat) (S : Sig) (entry : DeclId) : Except ExtractErr ExtractedProg :=
  extractToIRWith fuel S entry false

/-- Shape-indexed proof-erased extraction soundness (parameterized by `liftBool`). -/
private theorem extractToIRWith_sound_sh {S : Sig} (hSig : SigWf S)
    {fuel : Nat} {entry : DeclId} {liftBool : Bool}
    {A : Ty 0 0} {body : Tm 0 0} {prog : ExtractedProg}
    (hEntry : S.lookup entry = some ⟨A, .defDecl body, 0⟩)
    (hExt : extractToIRWith fuel S entry liftBool = .ok prog) :
    ∃ A', extNormTy fuel S A = some A' ∧
      hasEmpty A' = false ∧
      A'.isF2Skeleton = true ∧
      prog.shape = eraseShape A' ∧
      prog.shape.toIR = some prog.sig.toIRTy ∧
      ExtRelSh S A' (.const entry []) prog.shape (some prog.sig.toIRTy) (prog.ir.eval ()) ∧
      ExtRelSh S A (.const entry []) prog.shape (some prog.sig.toIRTy) (prog.ir.eval ()) := by
  unfold extractToIRWith at hExt
  rw [hEntry] at hExt; dsimp only at hExt
  cases hNormA : extNormTy fuel S A with
  | none => rw [hNormA] at hExt; cases hExt
  | some A' =>
      rw [hNormA] at hExt; dsimp only at hExt
      obtain ⟨sh, hSh, h1⟩ := except_ok_bind hExt
      obtain ⟨hShEq, hF2⟩ := eraseCoreShape_ok_eq hSh
      have hNoE := eraseCoreShape_ok_noEmpty hSh
      cases hToIR : sh.toIR with
      | none => rw [hToIR] at h1; cases h1
      | some T =>
          rw [hToIR] at h1; dsimp only at h1
          cases hES : irTyToExportSig T with
          | none => rw [hES] at h1; cases h1
          | some es =>
              rw [hES] at h1
              obtain ⟨res, hLow, h2⟩ := except_ok_bind h1
              obtain ⟨ir, hEx, h3⟩ := except_ok_bind h2
              injection h3 with hp; subst hp
              have hEqIR : T = es.toIRTy := irTyToExportSig_toIRTy hES
              obtain ⟨hScA, hScB, hBodyTy⟩ := sigWf_lookup_def hSig hEntry
              have hAlnil : A.lsubst [] = A := ty_lmap_of_lvlScoped0 _ hScA
              have hBlnil : body.lsubst [] = body := tm_lmap_of_lvlScoped0 _ hScB
              obtain ⟨hAA', _⟩ := (extNormTy_red fuel S hNormA).sound hSig (hBodyTy.tyWf hSig)
              have hBodyTy' : HasType S [] .nil body A' := .conv hBodyTy hAA'
              have hSound := lowerTm_sound hSig liftBool fuel hBodyTy'
                (fun _ h => by cases h; rfl) hLow
              have hRelBody := lowerRes_ir_extRelSh hSound hEx (γ := TSub.id) (ρ := ()) trivial
              rw [hSound.2.2.1 A' rfl hF2, Ty.tsubst_id, Tm.tsubst_id] at hRelBody
              have hcTy : HasType S [] .nil (.const entry []) A := by
                have h0 : HasType S [] .nil (.const entry []) (A.lsubst []).closedShift :=
                  HasType.const (S := S) (d := 0) (n := 0) (Φ := []) .nil hEntry rfl
                rw [hAlnil, ty_closedShift_zero] at h0; exact h0
              have hcTy' : HasType S [] .nil (.const entry []) A' := .conv hcTy hAA'
              have hdelta : TmEq S [] .nil (.const entry []) body A := by
                have h0 : TmEq S [] .nil (.const entry []) (body.lsubst []).closedShift (A.lsubst []).closedShift :=
                  TmEq.const_delta (S := S) (d := 0) (n := 0) (Φ := []) .nil hEntry rfl
                rw [hBlnil, hAlnil, tm_closedShift_zero, ty_closedShift_zero] at h0; exact h0
              have hdelta' : TmEq S [] .nil (.const entry []) body A' := .conv hdelta hAA'
              have hstep : CStep S (.const entry []) body := by
                rw [← hBlnil]; exact .const_def hEntry rfl
              have hRelA' := ExtRelSh.expand hSig hcTy' (.single hstep) hdelta' hRelBody
              have hRelA := ExtRelSh.conv hAA'.sym hRelA'
              rw [← hShEq] at hRelA' hRelA
              rw [hEqIR] at hToIR
              exact ⟨A', rfl, hNoE, hF2, hShEq, hToIR, by rw [IRExpr.eval_optCase]; exact hRelA',
                by rw [IRExpr.eval_optCase]; exact hRelA⟩

/-- **General Proof-Erased Extraction Soundness (`extractToIRWith`, strictly `[propext, Quot.sound]`):**
    Covers direct `DataTy` functions, proof-carrying certified functions, `F3` `Glue`/`ua`
    transports, and opt-in `--lift-bool` universe-path hoisting. -/
theorem extractToIRWith_sound_erased {S : Sig} (hSig : SigWf S)
    {fuel : Nat} {entry : DeclId} {liftBool : Bool}
    {A : Ty 0 0} {body : Tm 0 0} {prog : ExtractedProg}
    (hEntry : S.lookup entry = some ⟨A, .defDecl body, 0⟩)
    (hExt : extractToIRWith fuel S entry liftBool = .ok prog) :
    ExtRel S A (.const entry []) (some prog.sig.toIRTy) (prog.ir.eval ()) := by
  obtain ⟨_, _, _, _, _, _, _, hRel⟩ := extractToIRWith_sound_sh hSig hEntry hExt
  exact ⟨prog.shape, hRel⟩

/-- **General Proof-Erased Extraction Soundness (strictly `[propext, Quot.sound]`):**
    Covers both direct `DataTy` functions and proof-carrying certified functions such as
    `certAdd : Nat → Nat → Σ (s : Nat), PathP ...` (whose erased return type is `Nat`). -/
theorem extractToIR_sound_erased {S : Sig} (hSig : SigWf S) {fuel : Nat} {entry : DeclId}
    {A : Ty 0 0} {body : Tm 0 0} {prog : ExtractedProg}
    (hEntry : S.lookup entry = some ⟨A, .defDecl body, 0⟩)
    (hExt : extractToIR fuel S entry = .ok prog) :
    ExtRel S A (.const entry []) (some prog.sig.toIRTy) (prog.ir.eval ()) :=
  extractToIRWith_sound_erased hSig hEntry hExt

/-- Relating a source term `f` applied to host-represented arguments `xs_src`
    (optionally projecting through outer erased `Sigma` postcondition pairs via `.fst`/`.snd`,
    never supplying any erased proof argument). -/
inductive ApplyNoPrecond : {ins : List DataTy} → Tm 0 0 → SrcArgs ins → Tm 0 0 → Prop where
  | nil (t : Tm 0 0) : ApplyNoPrecond (ins := []) t .nil t
  | app {D : DataTy} {rest : List DataTy} {f a t_out : Tm 0 0} {ts : SrcArgs rest} :
      ApplyNoPrecond (.app f a) ts t_out →
      ApplyNoPrecond (ins := D :: rest) f (.cons a ts) t_out
  | fst {ins : List DataTy} {f t_out : Tm 0 0} {xs : SrcArgs ins} :
      ApplyNoPrecond (.fst f) xs t_out →
      ApplyNoPrecond f xs t_out
  | snd {ins : List DataTy} {f t_out : Tm 0 0} {xs : SrcArgs ins} :
      ApplyNoPrecond (.snd f) xs t_out →
      ApplyNoPrecond f xs t_out

private theorem dataTy_eq_of_noErased {d n : Nat} :
    ∀ (A : Ty d n) (D : DataTy),
      hasEmpty A = false →
      A.isF2Skeleton = true →
      (eraseShape A).hasErased = false →
      (eraseShape A).toIR = some D.toIR →
      A = D.toTy ∧ eraseShape A = D.toEShape
  | .empty, _, hE, _, _, _ => by cases hE
  | .pathP _ _ _, _, _, _, hEr, _ => by cases hEr
  | .id _ _ _, _, _, _, hEr, _ => by cases hEr
  | .u _, _, _, hF2, _, _ => by cases hF2
  | .el _, _, _, hF2, _, _ => by cases hF2
  | .glue _ _ _ _, _, _, hF2, _, _ => by cases hF2
  | .s1, _, _, hF2, _, _ => by cases hF2
  | .susp _, _, _, hF2, _, _ => by cases hF2
  | .trunc _, _, _, hF2, _, _ => by cases hF2
  | .quot _ _, _, _, hF2, _, _ => by cases hF2
  | .pushout _ _ _ _ _, _, _, hF2, _, _ => by cases hF2
  | .unit, D, _, _, _, hToIR => by
      cases D <;> simp [eraseShape, EShape.toIR, DataTy.toIR] at hToIR
      exact ⟨rfl, rfl⟩
  | .bool, D, _, _, _, hToIR => by
      cases D <;> simp [eraseShape, EShape.toIR, DataTy.toIR] at hToIR
      exact ⟨rfl, rfl⟩
  | .nat, D, _, _, _, hToIR => by
      cases D <;> simp [eraseShape, EShape.toIR, DataTy.toIR] at hToIR
      exact ⟨rfl, rfl⟩
  | .sum A1 A2, D, hE, hF2, hEr, hToIR => by
      simp only [hasEmpty, Bool.or_eq_false_iff] at hE
      simp only [Ty.isF2Skeleton, Bool.and_eq_true] at hF2
      simp only [eraseShape, EShape.hasErased, Bool.or_eq_false_iff] at hEr
      have hne1 : eraseShape A1 ≠ .erased := fun h => by rw [h] at hEr; cases hEr.1
      have hne2 : eraseShape A2 ≠ .erased := fun h => by rw [h] at hEr; cases hEr.2
      cases h1 : (eraseShape A1).toIR with
      | none => exact False.elim (hne1 ((eraseShape_toIR_none A1).mp h1))
      | some T1 =>
          cases h2 : (eraseShape A2).toIR with
          | none => exact False.elim (hne2 ((eraseShape_toIR_none A2).mp h2))
          | some T2 =>
              simp only [eraseShape, EShape.toIR, h1, h2, Option.getD_some] at hToIR
              cases D with
              | sum D1 D2 =>
                  simp only [DataTy.toIR, Option.some.injEq, IRTy.sum.injEq] at hToIR
                  obtain ⟨hT1, hT2⟩ := hToIR
                  obtain ⟨hA1, hS1⟩ := dataTy_eq_of_noErased A1 D1 hE.1 hF2.1 hEr.1 (hT1 ▸ h1)
                  obtain ⟨hA2, hS2⟩ := dataTy_eq_of_noErased A2 D2 hE.2 hF2.2 hEr.2 (hT2 ▸ h2)
                  exact ⟨by rw [hA1, hA2]; rfl, by simp [eraseShape, DataTy.toEShape, hS1, hS2]⟩
              | unit | bool | nat | pair _ _ | list _ =>
                  simp [DataTy.toIR] at hToIR
  | .list A1, D, hE, hF2, hEr, hToIR => by
      simp only [hasEmpty] at hE
      simp only [Ty.isF2Skeleton] at hF2
      simp only [eraseShape, EShape.hasErased] at hEr
      have hne1 : eraseShape A1 ≠ .erased := fun h => by rw [h] at hEr; cases hEr
      cases h1 : (eraseShape A1).toIR with
      | none => exact False.elim (hne1 ((eraseShape_toIR_none A1).mp h1))
      | some T1 =>
          simp only [eraseShape, EShape.toIR, h1, Option.getD_some] at hToIR
          cases D with
          | list D1 =>
              simp only [DataTy.toIR, Option.some.injEq, IRTy.list.injEq] at hToIR
              obtain ⟨hA1, hS1⟩ := dataTy_eq_of_noErased A1 D1 hE hF2 hEr (hToIR ▸ h1)
              exact ⟨by rw [hA1]; rfl, by simp [eraseShape, DataTy.toEShape, hS1]⟩
          | unit | bool | nat | pair _ _ | sum _ _ =>
              simp [DataTy.toIR] at hToIR
  | .sigma A1 A2, D, hE, hF2, hEr, hToIR => by
      simp only [hasEmpty, Bool.or_eq_false_iff] at hE
      simp only [Ty.isF2Skeleton, Bool.and_eq_true] at hF2
      by_cases h1e : eraseShape A1 = .erased
      · by_cases h2e : eraseShape A2 = .erased
        · simp [eraseShape, h1e, h2e, EShape.hasErased] at hEr
        · simp [eraseShape, h1e, h2e, EShape.hasErased] at hEr
      · by_cases h2e : eraseShape A2 = .erased
        · simp [eraseShape, h1e, h2e, EShape.hasErased] at hEr
        · have hSh : eraseShape (.sigma A1 A2) = .sigB (eraseShape A1) (eraseShape A2) := by
            simp [eraseShape, h1e, h2e]
          rw [hSh] at hEr hToIR
          simp only [EShape.hasErased, Bool.or_eq_false_iff] at hEr
          cases h1 : (eraseShape A1).toIR with
          | none => exact False.elim (h1e ((eraseShape_toIR_none A1).mp h1))
          | some T1 =>
              cases h2 : (eraseShape A2).toIR with
              | none => exact False.elim (h2e ((eraseShape_toIR_none A2).mp h2))
              | some T2 =>
                  simp only [EShape.toIR, h1, h2] at hToIR
                  cases D with
                  | pair D1 D2 =>
                      simp only [DataTy.toIR, Option.some.injEq, IRTy.pair.injEq] at hToIR
                      obtain ⟨hT1, hT2⟩ := hToIR
                      obtain ⟨hA1, hS1⟩ := dataTy_eq_of_noErased A1 D1 hE.1 hF2.1 hEr.1 (hT1 ▸ h1)
                      obtain ⟨hA2, hS2⟩ := dataTy_eq_of_noErased A2 D2 hE.2 hF2.2 hEr.2 (hT2 ▸ h2)
                      exact ⟨by rw [hA1, hA2]; rfl, by rw [hSh, hS1, hS2]; rfl⟩
                  | unit | bool | nat | sum _ _ | list _ =>
                      simp [DataTy.toIR] at hToIR
  | .pi A1 A2, D, _, _, hEr, hToIR => by
      by_cases h2e : eraseShape A2 = .erased
      · simp [eraseShape, h2e, EShape.hasErased] at hEr
      · by_cases h1e : eraseShape A1 = .erased
        · simp [eraseShape, h1e, h2e, EShape.hasErased] at hEr
        · have hSh : eraseShape (.pi A1 A2) = .piKeep (eraseShape A1) (eraseShape A2) := by
            simp [eraseShape, h1e, h2e]
          rw [hSh] at hToIR
          cases h1 : (eraseShape A1).toIR with
          | none => exact False.elim (h1e ((eraseShape_toIR_none A1).mp h1))
          | some T1 =>
              cases h2 : (eraseShape A2).toIR with
              | none => exact False.elim (h2e ((eraseShape_toIR_none A2).mp h2))
              | some T2 =>
                  simp only [EShape.toIR, h1, h2] at hToIR
                  cases D <;> simp [DataTy.toIR] at hToIR

private theorem extRelSh_peelSig_arr {S : Sig} (hSig : SigWf S) :
    ∀ (sh : EShape) {D : DataTy} {restIR : IRTy} {A : Ty 0 0} {f : Tm 0 0}
      {fv : (IRTy.arr D.toIR restIR).denote}
      {a : Tm 0 0} {x : HostTy D},
      sh = eraseShape A →
      hasEmpty A = false →
      A.isF2Skeleton = true →
      sh.hasErasedInput = false →
      sh.toIR = some (.arr D.toIR restIR) →
      ExtRelSh S A f sh (some (.arr D.toIR restIR)) fv →
      Rep D a x →
      ∃ (f_step : Tm 0 0) (B_next : Ty 0 0),
        (∀ {rest : List DataTy} {ts : SrcArgs rest} {t_out : Tm 0 0},
          ApplyNoPrecond f_step ts t_out → ApplyNoPrecond (ins := D :: rest) f (.cons a ts) t_out) ∧
        hasEmpty B_next = false ∧
        B_next.isF2Skeleton = true ∧
        (eraseShape B_next).hasErasedInput = false ∧
        (eraseShape B_next).toIR = some restIR ∧
        ExtRelSh S B_next f_step (eraseShape B_next) (some restIR) (fv x)
  | .erased, _, _, _, _, _, _, _, _, _, _, _, hToIR, _, _ => by cases hToIR
  | .unit, _, _, _, _, _, _, _, _, _, _, _, hToIR, _, _ => by cases hToIR
  | .bool, _, _, _, _, _, _, _, _, _, _, _, hToIR, _, _ => by cases hToIR
  | .nat, _, _, _, _, _, _, _, _, _, _, _, hToIR, _, _ => by cases hToIR
  | .sum _ _, _, _, _, _, _, _, _, _, _, _, _, hToIR, _, _ => by cases hToIR
  | .list _, _, _, _, _, _, _, _, _, _, _, _, hToIR, _, _ => by cases hToIR
  | .sigB s1 s2, _, _, _, _, _, _, _, _, _, _, _, hToIR, _, _ => by
      simp only [EShape.toIR] at hToIR
      cases h1 : s1.toIR <;> cases h2 : s2.toIR <;> simp [h1, h2] at hToIR
  | .piDrop _, _, _, _, _, _, _, _, _, _, _, hNoPre, _, _, _ => by cases hNoPre
  | .sigL s1, D, restIR, A, f, fv, a, x, hSh, hE, hF2, hNoPre, hToIR, hf, hRep => by
      cases A with
      | binder bk A1 A2 =>
        cases bk with
        | sigma =>
          simp only [hasEmpty, Bool.or_eq_false_iff] at hE
          simp only [Ty.isF2Skeleton, Bool.and_eq_true] at hF2
          have hSh1 : s1 = eraseShape A1 := by
            dsimp only [eraseShape] at hSh
            by_cases h1 : eraseShape A1 = .erased <;> by_cases h2 : eraseShape A2 = .erased <;>
              simp [h1, h2] at hSh
            exact hSh
          simp only [EShape.hasErasedInput] at hNoPre
          simp only [EShape.toIR] at hToIR
          have hf1 := ExtRelSh.elim_sigL hSig hf
          obtain ⟨f_step, B_next, hApp, hE', hF2', hNP', hIR', hRel'⟩ :=
            extRelSh_peelSig_arr hSig s1 hSh1 hE.1 hF2.1 hNoPre hToIR hf1 hRep
          exact ⟨f_step, B_next, fun h => ApplyNoPrecond.fst (hApp h), hE', hF2', hNP', hIR', hRel'⟩
        | pi =>
          dsimp only [eraseShape] at hSh
          by_cases h2 : eraseShape A2 = .erased <;> by_cases h1 : eraseShape A1 = .erased <;>
            simp [h1, h2] at hSh
      | leaf lk => cases lk <;> simp [eraseShape] at hSh
      | unOp op _ => cases op <;> simp [eraseShape] at hSh
      | sum _ _ | pathP _ _ _ | el _ | glue _ _ _ _ | id _ _ _ | quot _ _ | pushout _ _ _ _ _ =>
          simp [eraseShape] at hSh
  | .sigR s2, D, restIR, A, f, fv, a, x, hSh, hE, hF2, hNoPre, hToIR, hf, hRep => by
      cases A with
      | binder bk A1 A2 =>
        cases bk with
        | sigma =>
          simp only [hasEmpty, Bool.or_eq_false_iff] at hE
          simp only [Ty.isF2Skeleton, Bool.and_eq_true] at hF2
          have hSh2 : s2 = eraseShape A2 := by
            dsimp only [eraseShape] at hSh
            by_cases h1 : eraseShape A1 = .erased <;> by_cases h2 : eraseShape A2 = .erased <;>
              simp [h1, h2] at hSh
            exact hSh
          have hSh2' : s2 = eraseShape (A2.tsubst1 (.fst f)) := by
            rw [eraseShape_tsubst1, hSh2]
          have hE2' : hasEmpty (A2.tsubst1 (.fst f)) = false := by
            rw [Ty.tsubst1, hasEmpty_tsubst]; exact hE.2
          have hF2' : (A2.tsubst1 (.fst f)).isF2Skeleton = true := by
            rw [Ty.tsubst1, isF2Skeleton_tsubst]; exact hF2.2
          simp only [EShape.hasErasedInput] at hNoPre
          simp only [EShape.toIR] at hToIR
          have hf2 := ExtRelSh.elim_sigR hSig hf
          obtain ⟨f_step, B_next, hApp, hE'', hF2'', hNP', hIR', hRel'⟩ :=
            extRelSh_peelSig_arr hSig s2 hSh2' hE2' hF2' hNoPre hToIR hf2 hRep
          exact ⟨f_step, B_next, fun h => ApplyNoPrecond.snd (hApp h), hE'', hF2'', hNP', hIR', hRel'⟩
        | pi =>
          dsimp only [eraseShape] at hSh
          by_cases h2 : eraseShape A2 = .erased <;> by_cases h1 : eraseShape A1 = .erased <;>
            simp [h1, h2] at hSh
      | leaf lk => cases lk <;> simp [eraseShape] at hSh
      | unOp op _ => cases op <;> simp [eraseShape] at hSh
      | sum _ _ | pathP _ _ _ | el _ | glue _ _ _ _ | id _ _ _ | quot _ _ | pushout _ _ _ _ _ =>
          simp [eraseShape] at hSh
  | .piKeep s1 s2, D, restIR, A, f, fv, a, x, hSh, hE, hF2, hNoPre, hToIR, hf, hRep => by
      cases A with
      | binder bk A1 A2 =>
        cases bk with
        | pi =>
          simp only [hasEmpty, Bool.or_eq_false_iff] at hE
          simp only [Ty.isF2Skeleton, Bool.and_eq_true] at hF2
          have ⟨hSh1, hSh2⟩ : s1 = eraseShape A1 ∧ s2 = eraseShape A2 := by
            dsimp only [eraseShape] at hSh
            by_cases h2 : eraseShape A2 = .erased <;> by_cases h1 : eraseShape A1 = .erased <;>
              simp [h1, h2] at hSh
            exact hSh
          simp only [EShape.hasErasedInput, Bool.or_eq_false_iff] at hNoPre
          cases h1ir : s1.toIR with
          | none => simp [EShape.toIR, h1ir] at hToIR
          | some T1 =>
              cases h2ir : s2.toIR with
              | none => simp [EShape.toIR, h1ir, h2ir] at hToIR
              | some T2 =>
                  simp only [EShape.toIR, h1ir, h2ir, Option.some.injEq, IRTy.arr.injEq] at hToIR
                  obtain ⟨rfl, rfl⟩ := hToIR
                  obtain ⟨hA1, hD1⟩ := dataTy_eq_of_noErased A1 D hE.1 hF2.1
                    (hSh1 ▸ hNoPre.1) (hSh1 ▸ h1ir)
                  have hS1D : s1 = D.toEShape := by rw [hSh1, hD1]
                  subst hA1; subst hS1D
                  have hApp := ExtRelSh.elim_piKeep hSig hf a x hRep.extRelSh
                  have hSh2' : eraseShape (A2.tsubst1 a) = s2 := by
                    rw [eraseShape_tsubst1, ← hSh2]
                  refine ⟨.app f a, A2.tsubst1 a, fun h => ApplyNoPrecond.app h, ?_, ?_, ?_, ?_, ?_⟩
                  · rw [Ty.tsubst1, hasEmpty_tsubst]; exact hE.2
                  · rw [Ty.tsubst1, isF2Skeleton_tsubst]; exact hF2.2
                  · rw [hSh2']; exact hNoPre.2
                  · rw [hSh2']; exact h2ir
                  · rw [hSh2']; exact hApp
        | sigma =>
          dsimp only [eraseShape] at hSh
          by_cases h1 : eraseShape A1 = .erased <;> by_cases h2 : eraseShape A2 = .erased <;>
            simp [h1, h2] at hSh
      | leaf lk => cases lk <;> simp [eraseShape] at hSh
      | unOp op _ => cases op <;> simp [eraseShape] at hSh
      | sum _ _ | pathP _ _ _ | el _ | glue _ _ _ _ | id _ _ _ | quot _ _ | pushout _ _ _ _ _ =>
          simp [eraseShape] at hSh

private theorem extRelSh_applyArgs_noPreconds {S : Sig} (hSig : SigWf S) :
    ∀ (ins : List DataTy) (out : DataTy) {A : Ty 0 0} {f : Tm 0 0}
      {fv : (ins.foldr (fun D acc => .arr D.toIR acc) out.toIR).denote}
      (xs_src : SrcArgs ins) (xs_host : HostArgs ins),
      hasEmpty A = false →
      A.isF2Skeleton = true →
      (eraseShape A).hasErasedInput = false →
      (eraseShape A).toIR = some (ins.foldr (fun D acc => .arr D.toIR acc) out.toIR) →
      ExtRelSh S A f (eraseShape A)
        (some (ins.foldr (fun D acc => .arr D.toIR acc) out.toIR)) fv →
      RepArgs xs_src xs_host →
      ∃ (t_res : Tm 0 0) (B_out : Ty 0 0) (sh_out : EShape),
        ApplyNoPrecond f xs_src t_res ∧
        sh_out.hasErasedInput = false ∧
        sh_out.toIR = some out.toIR ∧
        ExtRelSh S B_out t_res sh_out (some out.toIR) (evalArgs ins out fv xs_host)
  | [], _, A, f, _, .nil, (), _, _, hNP, hIR, hf, _ =>
      ⟨f, A, eraseShape A, .nil f, hNP, hIR, hf⟩
  | D :: rest, out, A, f, fv, .cons a ts, (x, xs), hE, hF2, hNP, hIR, hf, ⟨hRep, hRest⟩ => by
      simp only [List.foldr_cons] at hIR hf
      obtain ⟨f_step, B_next, hWrap, hE', hF2', hNP', hIR', hRel'⟩ :=
        extRelSh_peelSig_arr hSig (eraseShape A) rfl hE hF2 hNP hIR hf hRep
      obtain ⟨t_res, B_out, sh_out, hApp, hNPout, hIRout, hRelOut⟩ :=
        extRelSh_applyArgs_noPreconds hSig rest out ts xs hE' hF2' hNP' hIR' hRel' hRest
      exact ⟨t_res, B_out, sh_out, hWrap hApp, hNPout, hIRout, hRelOut⟩

/-- **Verified Meaning of `hasErasedInputPreconds = false` (strictly `[propext, Quot.sound]`):**
    Whenever `extractToIRWith` succeeds with `prog.hasErasedInputPreconds = false`
    (derived from the exact `extNormTy`-decoded `EShape` used for lowering), **every**
    post-compilation runtime host input tuple `xs_host : HostArgs prog.sig.inputs`
    applies directly to `.const entry` via `ApplyNoPrecond` (with zero caller proof
    obligations, regardless of whether the source type was spelled directly or via `El`/codes
    or carries erased `Sigma` postconditions) and matches `CoreIR` via `ExtRelSh`. -/
theorem extractToIRWith_noPreconds_sound {S : Sig} (hSig : SigWf S)
    {fuel : Nat} {entry : DeclId} {liftBool : Bool}
    {A : Ty 0 0} {body : Tm 0 0} {prog : ExtractedProg}
    (hEntry : S.lookup entry = some ⟨A, .defDecl body, 0⟩)
    (hExt : extractToIRWith fuel S entry liftBool = .ok prog)
    (hNoPre : prog.hasErasedInputPreconds = false) :
    ∀ (xs_host : HostArgs prog.sig.inputs) (xs_src : SrcArgs prog.sig.inputs),
      RepArgs xs_src xs_host →
      ∃ (t_res : Tm 0 0) (B_out : Ty 0 0) (sh_out : EShape),
        ApplyNoPrecond (.const entry []) xs_src t_res ∧
        sh_out.hasErasedInput = false ∧
        sh_out.toIR = some prog.sig.output.toIR ∧
        ExtRelSh S B_out t_res sh_out (some prog.sig.output.toIR)
          (evalArgs prog.sig.inputs prog.sig.output (prog.ir.eval ()) xs_host) := by
  obtain ⟨A', _, hNoE, hF2, hShEq, hToIR, hRelA', _⟩ := extractToIRWith_sound_sh hSig hEntry hExt
  unfold ExtractedProg.hasErasedInputPreconds at hNoPre
  rw [hShEq] at hNoPre hToIR hRelA'
  intro xs_host xs_src hRep
  exact extRelSh_applyArgs_noPreconds hSig prog.sig.inputs prog.sig.output xs_src xs_host
    hNoE hF2 hNoPre hToIR hRelA' hRep

private def ExportSig.toEShapeAux (out : DataTy) : List DataTy → EShape
  | [] => out.toEShape
  | D :: rest => .piKeep D.toEShape (ExportSig.toEShapeAux out rest)

private theorem ExportSig.toEShapeAux_ne_erased (out : DataTy) :
    ∀ (ins : List DataTy), ExportSig.toEShapeAux out ins ≠ .erased
  | [] => out.toEShape_ne_erased
  | _ :: _ => fun h => by cases h

private theorem ExportSig.toEShapeAux_toIR (out : DataTy) :
    ∀ (ins : List DataTy),
      (ExportSig.toEShapeAux out ins).toIR =
        some (ins.foldr (fun D acc => .arr D.toIR acc) out.toIR)
  | [] => out.toEShape_toIR
  | D :: rest => by
      simp only [ExportSig.toEShapeAux, EShape.toIR, D.toEShape_toIR, List.foldr_cons]
      rw [ExportSig.toEShapeAux_toIR out rest]

private theorem isF2Skeleton_dataTy {d n : Nat} :
    ∀ (D : DataTy), (D.toTy (d := d) (n := n)).isF2Skeleton = true
  | .unit | .bool | .nat => rfl
  | .pair A B | .sum A B => by
      simp [DataTy.toTy, Ty.isF2Skeleton, isF2Skeleton_dataTy A, isF2Skeleton_dataTy B]
  | .list A => by
      simp [DataTy.toTy, Ty.isF2Skeleton, isF2Skeleton_dataTy A]

private theorem isF2Skeleton_toCoreTyAux (out : DataTy) :
    ∀ (ins : List DataTy) {d n : Nat},
      (ExportSig.toCoreTyAux (d := d) (n := n) out ins).isF2Skeleton = true
  | [], _, _ => isF2Skeleton_dataTy out
  | D :: rest, _, _ => by
      simp [ExportSig.toCoreTyAux, Ty.isF2Skeleton, isF2Skeleton_dataTy D,
        isF2Skeleton_toCoreTyAux out rest]

private theorem eraseShape_toCoreTyAux (out : DataTy) :
    ∀ (ins : List DataTy) {d n : Nat},
      eraseShape (ExportSig.toCoreTyAux (d := d) (n := n) out ins) =
        ExportSig.toEShapeAux out ins
  | [], _, _ => eraseShape_dataTy out
  | D :: rest, d, n => by
      simp [ExportSig.toCoreTyAux, ExportSig.toEShapeAux, eraseShape,
        eraseShape_dataTy D, eraseShape_toCoreTyAux out rest,
        D.toEShape_ne_erased, ExportSig.toEShapeAux_ne_erased out rest]

private theorem eraseTyOpt_toCoreTyAux (out : DataTy) (ins : List DataTy) {d n : Nat} :
    eraseTyOpt (ExportSig.toCoreTyAux (d := d) (n := n) out ins) =
      some (ins.foldr (fun D acc => .arr D.toIR acc) out.toIR) := by
  simp only [eraseTyOpt, eraseShape_toCoreTyAux, ExportSig.toEShapeAux_toIR]

private theorem extRelSh_applyArgs {S : Sig} (hSig : SigWf S) :
    ∀ (ins : List DataTy) (out : DataTy) {f : Tm 0 0}
      {fv : (ins.foldr (fun D acc => .arr D.toIR acc) out.toIR).denote}
      (xs_src : SrcArgs ins) (xs_host : HostArgs ins),
      ExtRelSh S (ExportSig.toCoreTyAux out ins) f (ExportSig.toEShapeAux out ins)
        (some (ins.foldr (fun D acc => .arr D.toIR acc) out.toIR)) fv →
      RepArgs xs_src xs_host →
      ExtRelSh S out.toTy (applyArgs f xs_src) out.toEShape (some out.toIR) (evalArgs ins out fv xs_host)
  | [], _, _, _, .nil, (), hf, _ => hf
  | D :: rest, out, f, fv, .cons t ts, (h, hs), hf, ⟨hRep, hRest⟩ => by
      have hfAll := ExtRelSh.elim_piKeep hSig hf
      have hApp := hfAll t h hRep.extRelSh
      rw [Ty.tsubst1, ExportSig.toCoreTyAux_tsubst] at hApp
      exact extRelSh_applyArgs hSig rest out ts hs hApp hRest

/-- **Parameterized Headline Extraction Correctness (`extractWith_sound`, strictly `[propext, Quot.sound]`):**
    Holds identically for both strict mode (`liftBool = false`) and `--lift-bool` (`liftBool = true`). -/
theorem extractWith_sound {S : Sig} (hSig : SigWf S) {fuel : Nat} {entry : DeclId} {liftBool : Bool}
    {es : ExportSig} {body : Tm 0 0} {prog : ExtractedProg}
    (hEntry : S.lookup entry = some ⟨es.toCoreTy, .defDecl body, 0⟩)
    (hExt : extractToIRWith fuel S entry liftBool = .ok prog) :
    ∃ (hSigEq : prog.sig = es),
      ∀ (xs_host : HostArgs es.inputs) (xs_src : SrcArgs es.inputs),
        RepArgs xs_src xs_host →
        ∃ (v_src : Tm 0 0),
          BigEval S es.output (applyArgs (.const entry []) xs_src) v_src ∧
          TmEq S [] .nil (applyArgs (.const entry []) xs_src) v_src es.output.toTy ∧
          Rep es.output v_src
            (evalArgs es.inputs es.output ((hSigEq ▸ prog.ir).eval ()) xs_host) := by
  have hF2Core : es.toCoreTy.isF2Skeleton = true := isF2Skeleton_toCoreTyAux es.output es.inputs
  have hNormId : extNormTy fuel S es.toCoreTy = some es.toCoreTy := extNormTy_id_of_f2 fuel S hF2Core
  obtain ⟨A', hNormA', _, _, hShEq, _, _, hErased⟩ := extractToIRWith_sound_sh hSig hEntry hExt
  rw [hNormId] at hNormA'; injection hNormA' with hA'eq; subst hA'eq
  have hSigEq : prog.sig = es := by
    unfold extractToIRWith at hExt
    rw [hEntry] at hExt; dsimp only at hExt
    rw [hNormId] at hExt; dsimp only at hExt
    obtain ⟨sh, hSh, h1⟩ := except_ok_bind hExt
    have hShCore : sh = eraseShape es.toCoreTy := (eraseCoreShape_ok_eq hSh).1
    have hCoreEr : sh.toIR = some es.toIRTy := by
      rw [hShCore]; exact eraseTyOpt_toCoreTyAux es.output es.inputs
    rw [hCoreEr] at h1; dsimp only at h1
    cases hES : irTyToExportSig es.toIRTy with
    | none => rw [hES] at h1; cases h1
    | some es' =>
        rw [hES] at h1
        obtain ⟨_, _, h2⟩ := except_ok_bind h1
        obtain ⟨_, _, h3⟩ := except_ok_bind h2
        injection h3 with hp; subst hp
        have hEqIR : es.toIRTy = es'.toIRTy := irTyToExportSig_toIRTy hES
        have hDataInj : ∀ {d1 d2 : DataTy}, d1.toIR = d2.toIR → d1 = d2 := by
          intro d1
          induction d1 with
          | unit => intro d2 h; cases d2 <;> first | rfl | cases h
          | bool => intro d2 h; cases d2 <;> first | rfl | cases h
          | nat => intro d2 h; cases d2 <;> first | rfl | cases h
          | pair a1 b1 iha ihb =>
              intro d2 h; cases d2 <;> first | cases h | (injection h with h1 h2; rw [iha h1, ihb h2])
          | sum a1 b1 iha ihb =>
              intro d2 h; cases d2 <;> first | cases h | (injection h with h1 h2; rw [iha h1, ihb h2])
          | list a1 iha =>
              intro d2 h; cases d2 <;> first | cases h | (injection h with h1; rw [iha h1])
        have hNotArr : ∀ (d : DataTy) (x y : IRTy), d.toIR ≠ .arr x y := by
          intro d; cases d <;> intro x y h <;> cases h
        have hSigInj : ∀ (l1 l2 : List DataTy) (o1 o2 : DataTy),
            l1.foldr (fun D acc => .arr D.toIR acc) o1.toIR =
              l2.foldr (fun D acc => .arr D.toIR acc) o2.toIR →
            l1 = l2 ∧ o1 = o2 := by
          intro l1
          induction l1 with
          | nil =>
              intro l2 o1 o2 h
              cases l2 with
              | nil => exact ⟨rfl, hDataInj h⟩
              | cons d2 r2 => exact False.elim (hNotArr o1 _ _ h)
          | cons d1 r1 ih =>
              intro l2 o1 o2 h
              cases l2 with
              | nil => exact False.elim (hNotArr o2 _ _ h.symm)
              | cons d2 r2 =>
                  simp only [List.foldr_cons] at h
                  injection h with hd hr
                  obtain ⟨hrl, ho⟩ := ih r2 o1 o2 hr
                  exact ⟨by rw [hDataInj hd, hrl], ho⟩
        obtain ⟨hIn, hOut⟩ := hSigInj es.inputs es'.inputs es.output es'.output hEqIR
        cases es; cases es'; simp only at hIn hOut; subst hIn; subst hOut; rfl
  refine ⟨hSigEq, fun xs_host xs_src hRep => ?_⟩
  cases prog with
  | mk psig psh pir =>
      simp only at hSigEq hShEq hErased ⊢
      subst hSigEq
      rw [hShEq, ExportSig.toCoreTy, eraseShape_toCoreTyAux] at hErased
      have hOutRel := extRelSh_applyArgs hSig psig.inputs psig.output xs_src xs_host hErased hRep
      obtain ⟨hBig, hTmEq, hRepOut⟩ := ExtRelSh.toData hSig psig.output hOutRel
      exact ⟨psig.output.reify (evalArgs psig.inputs psig.output (pir.eval ()) xs_host),
        hBig, hTmEq, hRepOut⟩

/-- **Headline Extraction Correctness Theorem (`extract_sound`, strictly `[propext, Quot.sound]`):**
    For any well-formed signature `S` and checked entry declaration `entry` whose type
    matches an observable `ExportSig` (`es.toCoreTy`), whenever `extractToIR fuel S entry = .ok prog`
    with `prog.sig = es`, then for **all** post-compilation host inputs `xs_host : HostArgs es.inputs`
    and canonical source inputs `xs_src` with `RepArgs xs_src xs_host`, there exists a canonical
    source value `v_src` such that:
    1. Strictly `defDecl`-only operational evaluation terminates:
       `BigEval S es.output (applyArgs (.const entry) xs_src) v_src`.
    2. Judgmental equality holds in `Feijoa.Rules`:
       `TmEq S [] .nil (applyArgs (.const entry) xs_src) v_src es.output.toTy`.
    3. Target `CoreIR` evaluation agrees with `v_src` via
       `Rep es.output v_src (evalArgs ... (prog.ir.eval ()) xs_host)`. -/
theorem extract_sound {S : Sig} (hSig : SigWf S) {fuel : Nat} {entry : DeclId}
    {es : ExportSig} {body : Tm 0 0} {prog : ExtractedProg}
    (hEntry : S.lookup entry = some ⟨es.toCoreTy, .defDecl body, 0⟩)
    (hExt : extractToIR fuel S entry = .ok prog) :
    ∃ (hSigEq : prog.sig = es),
      ∀ (xs_host : HostArgs es.inputs) (xs_src : SrcArgs es.inputs),
        RepArgs xs_src xs_host →
        ∃ (v_src : Tm 0 0),
          BigEval S es.output (applyArgs (.const entry []) xs_src) v_src ∧
          TmEq S [] .nil (applyArgs (.const entry []) xs_src) v_src es.output.toTy ∧
          Rep es.output v_src
            (evalArgs es.inputs es.output ((hSigEq ▸ prog.ir).eval ()) xs_host) :=
  extractWith_sound hSig hEntry hExt

end Feijoa.Extract
