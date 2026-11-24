import Feijoa.Kernel.Conv

/-!
# Fragment `F3` Verified Bidirectional Type Checker (`Feijoa.Kernel.Check`)

Provides total, fuel-bounded, structurally recursive bidirectional type checking
and global signature verification for Fragment `F3`:
- `checkTyWf` (`TyWf` checker under face context `Φ`, including `U l`, `El a`,
  and `Glue φ T e B`)
- `bidir`, `inferType`, `checkType` (`HasType` synthesis and checking, normalizing
  expected and synthesized type heads through `whnfTy`, including universe codes,
  `lift`, `glueTm`, and `unglue`)
- `checkDecl`, `checkSig` (`SigWf` verification at `Φ = []`)

Every acceptance result is backed by a machine-checked soundness theorem into
`Feijoa.Rules` (`checkTyWf_sound`, `inferType_sound`, `checkType_sound`,
`checkDecl_sound`, `checkSig_sound`), strictly within `[propext, Quot.sound]`.
-/

namespace Feijoa.Kernel

open Feijoa.Syntax
open Feijoa.Rules

/-! ## Helpers -/

/-- Finalize a synthesized type against an optional expected type via `convTy`. -/
def finish (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (expected : Option (Ty d n)) (inferred : Ty d n) : CheckOutcome (Ty d n) :=
  match expected with
  | none => .ok inferred
  | some E =>
      (convTy fuel S Φ Γ inferred E).bind fun eq =>
        if eq then .ok E else .error .typeMismatch

private theorem finish_sound {S : Sig} (hSig : SigWf S) (fuel : Nat)
    {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {inferred T : Ty d n}
    (expected : Option (Ty d n))
    (hExp : ∀ E, expected = some E → TyWf S Φ Γ E)
    (ht : HasType S Φ Γ t inferred)
    (h : finish fuel S Φ Γ expected inferred = .ok T) :
    HasType S Φ Γ t T ∧ (∀ E, expected = some E → T = E) := by
  cases expected with
  | none =>
      simp only [finish] at h; cases h
      exact ⟨ht, fun _ hE => nomatch hE⟩
  | some E =>
      simp only [finish] at h
      obtain ⟨eq, heq, hres⟩ := CheckOutcome.bind_ok h
      cases eq
      · cases hres
      · cases hres
        have hTyEq := convTy_sound hSig fuel (ht.tyWf hSig) (hExp T rfl) heq
        exact ⟨.conv ht hTyEq, fun _ hE => by cases hE; rfl⟩

def mapMismatchToLevel {α : Type} : CheckOutcome α → CheckOutcome α
  | .error .typeMismatch => .error .levelMismatch
  | o => o

private theorem mapMismatchToLevel_ok {α : Type} {o : CheckOutcome α} {v : α}
    (h : mapMismatchToLevel o = .ok v) : o = .ok v := by
  cases o with
  | ok _ => exact h
  | error e => cases e <;> cases h
  | outOfFuel _ => cases h

private theorem faceEntails_cons_of_cofEq {d : Nat} {Φ : FaceCtx d} {φ₁ φ₂ : Cof d}
    (h : CofEq Φ φ₁ φ₂) : FaceEntails (φ₂ :: Φ) (φ₁ :: Φ) := by
  intro χ hm
  cases hm with
  | head => exact h.2
  | tail _ h' => exact .hyp (List.mem_cons_of_mem _ h')

/-! ## `SubValid` Lemmas for Eliminator Motive Substitutions -/

private theorem subValid_natStep {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {C : Ty d (n + 1)}
    (hΓ : CtxWf S Φ Γ) (hC : TyWf S Φ (.snoc Γ .nat) C) :
    SubValid S Φ (.snoc (.snoc Γ .nat) C) (.snoc Γ .nat) TSub.natStep := by
  have hCtx : CtxWf S Φ (.snoc (.snoc Γ .nat) C) := .snoc (.snoc hΓ (.nat hΓ)) hC
  intro x
  refine Fin.cases ?_ (fun j => ?_) x
  · change HasType S Φ (.snoc (.snoc Γ .nat) C) (.succ (.var 1)) .nat
    have hv : HasType S Φ (.snoc (.snoc Γ .nat) C) (.var 1) .nat := .var hCtx 1
    exact .succ hv
  · change HasType S Φ (.snoc (.snoc Γ .nat) C) (.var j.succ.succ)
      ((Γ.lookup j).tshift.tsubst TSub.natStep)
    have hty : (Γ.lookup j).tshift.tsubst TSub.natStep = (Γ.lookup j).tshift.tshift := by
      rw [Ty.tshift, Ty.tshift, Ty.tsubst_tren, Ty.tren_comp]
      exact Ty.tsubst_ofRen (fun y => y.succ.succ) (Γ.lookup j)
    rw [hty]
    exact .var hCtx j.succ.succ

private theorem subValid_inlSub {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n}
    (hΓ : CtxWf S Φ Γ) (hA : TyWf S Φ Γ A) (hB : TyWf S Φ Γ B) :
    SubValid S Φ (.snoc Γ A) (.snoc Γ (.sum A B)) TSub.inlSub := by
  have hCtx : CtxWf S Φ (.snoc Γ A) := .snoc hΓ hA
  intro x
  refine Fin.cases ?_ (fun j => ?_) x
  · change HasType S Φ (.snoc Γ A) (.inl (.var 0)) ((Ty.sum A B).tshift.tsubst TSub.inlSub)
    have hty : (Ty.sum A B).tshift.tsubst TSub.inlSub = .sum A.tshift B.tshift := by
      rw [Ty.tshift, Ty.tsubst_tren]
      exact Ty.tsubst_ofRen TRen.shift (.sum A B)
    rw [hty]
    exact .inl (TyWf.tshift hΓ hA hA) (TyWf.tshift hΓ hA hB) (.var hCtx 0)
  · change HasType S Φ (.snoc Γ A) (.var j.succ) ((Γ.lookup j).tshift.tsubst TSub.inlSub)
    have hty : (Γ.lookup j).tshift.tsubst TSub.inlSub = (Γ.lookup j).tshift := by
      rw [Ty.tshift, Ty.tsubst_tren]
      exact Ty.tsubst_ofRen TRen.shift (Γ.lookup j)
    rw [hty]
    exact .var hCtx j.succ

private theorem subValid_inrSub {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n}
    (hΓ : CtxWf S Φ Γ) (hA : TyWf S Φ Γ A) (hB : TyWf S Φ Γ B) :
    SubValid S Φ (.snoc Γ B) (.snoc Γ (.sum A B)) TSub.inrSub := by
  have hCtx : CtxWf S Φ (.snoc Γ B) := .snoc hΓ hB
  intro x
  refine Fin.cases ?_ (fun j => ?_) x
  · change HasType S Φ (.snoc Γ B) (.inr (.var 0)) ((Ty.sum A B).tshift.tsubst TSub.inrSub)
    have hty : (Ty.sum A B).tshift.tsubst TSub.inrSub = .sum A.tshift B.tshift := by
      rw [Ty.tshift, Ty.tsubst_tren]
      exact Ty.tsubst_ofRen TRen.shift (.sum A B)
    rw [hty]
    exact .inr (TyWf.tshift hΓ hB hA) (TyWf.tshift hΓ hB hB) (.var hCtx 0)
  · change HasType S Φ (.snoc Γ B) (.var j.succ) ((Γ.lookup j).tshift.tsubst TSub.inrSub)
    have hty : (Γ.lookup j).tshift.tsubst TSub.inrSub = (Γ.lookup j).tshift := by
      rw [Ty.tshift, Ty.tsubst_tren]
      exact Ty.tsubst_ofRen TRen.shift (Γ.lookup j)
    rw [hty]
    exact .var hCtx j.succ

private theorem subValid_listStep {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {C : Ty d (n + 1)}
    (hΓ : CtxWf S Φ Γ) (hA : TyWf S Φ Γ A) (hC : TyWf S Φ (.snoc Γ (.list A)) C) :
    SubValid S Φ (.snoc (.snoc (.snoc Γ A) (.list A.tshift)) (C.tren TRen.listMotive))
      (.snoc Γ (.list A)) TSub.listStep := by
  have hAs := hA.tshift hΓ hA
  have hΓ2 : CtxWf S Φ (.snoc (.snoc Γ A) (.list A.tshift)) := .snoc (.snoc hΓ hA) (.list hAs)
  have hCm : TyWf S Φ (.snoc (.snoc Γ A) (.list A.tshift)) (C.tren TRen.listMotive) :=
    hC.tren hΓ2 (RenValid.listMotive Γ A)
  have hCtx : CtxWf S Φ (.snoc (.snoc (.snoc Γ A) (.list A.tshift)) (C.tren TRen.listMotive)) :=
    .snoc hΓ2 hCm
  intro x
  refine Fin.cases ?_ (fun j => ?_) x
  · change HasType S Φ _ (.cons (.var 2) (.var 1)) ((Ty.list A).tshift.tsubst TSub.listStep)
    have hrep : (Ty.list A).tshift.tsubst TSub.listStep = .list A.tshift.tshift.tshift := by
      simp only [Ty.tshift, Ty.tsubst_tren, Ty.tren_comp]
      exact Ty.tsubst_ofRen (TRen.comp (TRen.comp TRen.shift TRen.shift) TRen.shift) (.list A)
    rw [hrep]
    exact .cons (.var hCtx 2) (.var hCtx 1)
  · change HasType S Φ _ (.var j.succ.succ.succ) ((Γ.lookup j).tshift.tsubst TSub.listStep)
    have hrep : (Γ.lookup j).tshift.tsubst TSub.listStep = (Γ.lookup j).tshift.tshift.tshift := by
      simp only [Ty.tshift, Ty.tsubst_tren, Ty.tren_comp]
      exact Ty.tsubst_ofRen (TRen.comp (TRen.comp TRen.shift TRen.shift) TRen.shift) _
    rw [hrep]
    exact .var hCtx j.succ.succ.succ

private theorem subValid_suspMerid {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} (hΓ : CtxWf S Φ Γ) (hA : TyWf S Φ Γ A) :
    SubValid S Φ.dshift (.snoc Γ.dshift A.dshift)
      (.snoc Γ.dshift (.susp A.dshift)) TSub.suspMerid := by
  have hCtx : CtxWf S Φ.dshift (.snoc Γ.dshift A.dshift) := .snoc hΓ.dshift hA.dshift
  intro x
  refine Fin.cases ?_ (fun j => ?_) x
  · change HasType S Φ.dshift (.snoc Γ.dshift A.dshift)
      (.merid (.var 0) (.var 0)) ((Ty.susp A.dshift).tshift.tsubst TSub.suspMerid)
    have hrep : (Ty.susp A.dshift).tshift.tsubst TSub.suspMerid = .susp A.dshift.tshift := by
      simp only [Ty.tshift, Ty.tsubst_tren]
      exact Ty.tsubst_ofRen TRen.shift (.susp A.dshift)
    rw [hrep]
    exact .merid (.var 0) (.var hCtx 0)
  · change HasType S Φ.dshift (.snoc Γ.dshift A.dshift)
      (.var j.succ) ((Γ.dshift.lookup j).tshift.tsubst TSub.suspMerid)
    have hrep : (Γ.dshift.lookup j).tshift.tsubst TSub.suspMerid = (Γ.dshift.lookup j).tshift := by
      simp only [Ty.tshift, Ty.tsubst_tren]
      exact Ty.tsubst_ofRen TRen.shift _
    rw [hrep]
    exact .var hCtx j.succ

private theorem subValid_inTruncSub {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} (hΓ : CtxWf S Φ Γ) (hA : TyWf S Φ Γ A) :
    SubValid S Φ (.snoc Γ A) (.snoc Γ (.trunc A)) TSub.inTruncSub := by
  have hCtx : CtxWf S Φ (.snoc Γ A) := .snoc hΓ hA
  intro x
  refine Fin.cases ?_ (fun j => ?_) x
  · change HasType S Φ (.snoc Γ A)
      (.inTrunc (.var 0)) ((Ty.trunc A).tshift.tsubst TSub.inTruncSub)
    have hrep : (Ty.trunc A).tshift.tsubst TSub.inTruncSub = .trunc A.tshift := by
      simp only [Ty.tshift, Ty.tsubst_tren]
      exact Ty.tsubst_ofRen TRen.shift (.trunc A)
    rw [hrep]
    exact .inTrunc (.var hCtx 0)
  · change HasType S Φ (.snoc Γ A)
      (.var j.succ) ((Γ.lookup j).tshift.tsubst TSub.inTruncSub)
    have hrep : (Γ.lookup j).tshift.tsubst TSub.inTruncSub = (Γ.lookup j).tshift := by
      simp only [Ty.tshift, Ty.tsubst_tren]
      exact Ty.tsubst_ofRen TRen.shift _
    rw [hrep]
    exact .var hCtx j.succ

/-! ## Structurally Recursive Bidirectional Checker (`checkTyWf`, `bidir`) -/

mutual
  /-- Verify `S ∣ Ψ ∣ Φ ∣ Γ ⊢ A type` with conversion budget `fuel`. -/
  def checkTyWf (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) :
      Ty d n → CheckOutcome Unit
    | .empty | .unit | .bool | .nat => .ok ()
    | .sum A B =>
        (checkTyWf fuel S Φ Γ A).bind fun _ =>
        checkTyWf fuel S Φ Γ B
    | .pi A B =>
        (checkTyWf fuel S Φ Γ A).bind fun _ =>
        checkTyWf fuel S Φ (.snoc Γ A) B
    | .sigma A B =>
        (checkTyWf fuel S Φ Γ A).bind fun _ =>
        checkTyWf fuel S Φ (.snoc Γ A) B
    | .pathP A a0 a1 =>
        (checkTyWf fuel S Φ.dshift Γ.dshift A).bind fun _ =>
        (bidir fuel S Φ Γ a0 (some (A.dsubst1 .zero))).bind fun _ =>
        (bidir fuel S Φ Γ a1 (some (A.dsubst1 .one))).map fun _ => ()
    | .u _ => .ok ()
    | .el a =>
        (bidir fuel S Φ Γ a none).bind fun Ta =>
        (whnfTy fuel S Φ Γ Ta).bind fun
          | .u _ => .ok ()
          | _ => .error .notUniverse
    | .glue φ T e B =>
        (checkTyWf fuel S (φ :: Φ) Γ T).bind fun _ =>
        (checkTyWf fuel S Φ Γ B).bind fun _ =>
        (bidir fuel S (φ :: Φ) Γ e (some (equivTy T B))).map fun _ => ()
    | .list A => checkTyWf fuel S Φ Γ A
    | .s1 => .ok ()
    | .susp A => checkTyWf fuel S Φ Γ A
    | .trunc A => checkTyWf fuel S Φ Γ A

  /-- Single-pass structural bidirectional typing (`none` = infer, `some E` = check against `E`).
      When `expected = some E` and `bidir` returns `.ok T`, `T = E`. -/
  def bidir (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) :
      Tm d n → Option (Ty d n) → CheckOutcome (Ty d n)
    | .var x, expected =>
        finish fuel S Φ Γ expected (Γ.lookup x)
    | .const c ls, expected =>
        match S.lookup c with
        | some decl =>
            if ls.length = decl.levelParams then
              finish fuel S Φ Γ expected (decl.ty.lsubst ls).closedShift
            else
              .error .levelArityMismatch
        | none => .error (.unknownConst c)
    | .emptyRec C t, expected =>
        (checkTyWf fuel S Φ (.snoc Γ .empty) C).bind fun _ =>
        (bidir fuel S Φ Γ t (some .empty)).bind fun _ =>
        finish fuel S Φ Γ expected (C.tsubst1 t)
    | .tt, expected =>
        finish fuel S Φ Γ expected .unit
    | .true, expected =>
        finish fuel S Φ Γ expected .bool
    | .false, expected =>
        finish fuel S Φ Γ expected .bool
    | .boolRec C t u0 u1, expected =>
        (checkTyWf fuel S Φ (.snoc Γ .bool) C).bind fun _ =>
        (bidir fuel S Φ Γ t (some .bool)).bind fun _ =>
        (bidir fuel S Φ Γ u0 (some (C.tsubst1 .true))).bind fun _ =>
        (bidir fuel S Φ Γ u1 (some (C.tsubst1 .false))).bind fun _ =>
        finish fuel S Φ Γ expected (C.tsubst1 t)
    | .zero, expected =>
        finish fuel S Φ Γ expected .nat
    | .succ t, expected =>
        (bidir fuel S Φ Γ t (some .nat)).bind fun _ =>
        finish fuel S Φ Γ expected .nat
    | .natRec C z s t, expected =>
        (checkTyWf fuel S Φ (.snoc Γ .nat) C).bind fun _ =>
        (bidir fuel S Φ Γ z (some (C.tsubst1 .zero))).bind fun _ =>
        (bidir fuel S Φ (.snoc (.snoc Γ .nat) C) s (some (C.tsubst TSub.natStep))).bind fun _ =>
        (bidir fuel S Φ Γ t (some .nat)).bind fun _ =>
        finish fuel S Φ Γ expected (C.tsubst1 t)
    | .inl t, some E =>
        (whnfTy fuel S Φ Γ E).bind fun
          | .sum A _ => (bidir fuel S Φ Γ t (some A)).map fun _ => E
          | _ => .error .notSum
    | .inl _, none => .error .cannotInfer
    | .inr u, some E =>
        (whnfTy fuel S Φ Γ E).bind fun
          | .sum _ B => (bidir fuel S Φ Γ u (some B)).map fun _ => E
          | _ => .error .notSum
    | .inr _, none => .error .cannotInfer
    | .sumRec C u v t, expected =>
        (bidir fuel S Φ Γ t none).bind fun Tt =>
        (whnfTy fuel S Φ Γ Tt).bind fun
          | .sum A B =>
              (checkTyWf fuel S Φ (.snoc Γ (.sum A B)) C).bind fun _ =>
              (bidir fuel S Φ (.snoc Γ A) u (some (C.tsubst TSub.inlSub))).bind fun _ =>
              (bidir fuel S Φ (.snoc Γ B) v (some (C.tsubst TSub.inrSub))).bind fun _ =>
              finish fuel S Φ Γ expected (C.tsubst1 t)
          | _ => .error .notSum
    | .lam A t, none =>
        (checkTyWf fuel S Φ Γ A).bind fun _ =>
        (bidir fuel S Φ (.snoc Γ A) t none).map fun B => .pi A B
    | .lam A t, some E =>
        (whnfTy fuel S Φ Γ E).bind fun
          | .pi A' B' =>
              (checkTyWf fuel S Φ Γ A).bind fun _ =>
              (convTy fuel S Φ Γ A A').bind fun eq =>
                if eq then
                  (bidir fuel S Φ (.snoc Γ A) t (some B')).map fun _ => E
                else
                  .error .typeMismatch
          | _ => .error .notPi
    | .app f u, expected =>
        (bidir fuel S Φ Γ f none).bind fun Tf =>
        (whnfTy fuel S Φ Γ Tf).bind fun
          | .pi A B =>
              (bidir fuel S Φ Γ u (some A)).bind fun _ =>
              finish fuel S Φ Γ expected (B.tsubst1 u)
          | _ => .error .notPi
    | .pair t u, some E =>
        (whnfTy fuel S Φ Γ E).bind fun
          | .sigma A B =>
              (bidir fuel S Φ Γ t (some A)).bind fun _ =>
              (bidir fuel S Φ Γ u (some (B.tsubst1 t))).map fun _ => E
          | _ => .error .notSigma
    | .pair _ _, none => .error .cannotInfer
    | .fst p, expected =>
        (bidir fuel S Φ Γ p none).bind fun Tp =>
        (whnfTy fuel S Φ Γ Tp).bind fun
          | .sigma A _ => finish fuel S Φ Γ expected A
          | _ => .error .notSigma
    | .snd p, expected =>
        (bidir fuel S Φ Γ p none).bind fun Tp =>
        (whnfTy fuel S Φ Γ Tp).bind fun
          | .sigma _ B => finish fuel S Φ Γ expected (B.tsubst1 (.fst p))
          | _ => .error .notSigma
    | .plam t, some E =>
        (whnfTy fuel S Φ Γ E).bind fun
          | .pathP A a0 a1 =>
              (bidir fuel S Φ.dshift Γ.dshift t (some A)).bind fun _ =>
              (convTm fuel S Φ Γ (t.dsubst1 .zero) a0 (A.dsubst1 .zero)).bind fun ok0 =>
                if ok0 then
                  (convTm fuel S Φ Γ (t.dsubst1 .one) a1 (A.dsubst1 .one)).bind fun ok1 =>
                    if ok1 then
                      .ok E
                    else
                      .error .rightBoundaryMismatch
                else
                  .error .leftBoundaryMismatch
          | _ => .error .notPathP
    | .plam _, none => .error .cannotInfer
    | .papp p r, expected =>
        (bidir fuel S Φ Γ p none).bind fun Tp =>
        (whnfTy fuel S Φ Γ Tp).bind fun
          | .pathP A _ _ => finish fuel S Φ Γ expected (A.dsubst1 r)
          | _ => .error .notPathP
    | .abort, some E =>
        if entailsDec d Φ .cbot then .ok E else .error .notInconsistent
    | .abort, none => .error .cannotInfer
    | .split φ t ψ u, some E =>
        if entailsDec d Φ (.cor φ ψ) then
          (bidir fuel S (φ :: Φ) Γ t (some E)).bind fun _ =>
          (bidir fuel S (ψ :: Φ) Γ u (some E)).bind fun _ =>
          (convTm fuel S (φ :: ψ :: Φ) Γ t u E).bind fun ok =>
            if ok then .ok E else .error .badOverlap
        else
          .error .coverNotEntailed
    | .split _ _ _ _, none => .error .cannotInfer
    | .com A r r' φ t b, expected =>
        (checkTyWf fuel S Φ.dshift Γ.dshift A).bind fun _ =>
        (bidir fuel S (φ.dshift :: Φ.dshift) Γ.dshift t (some A)).bind fun _ =>
        (bidir fuel S Φ Γ b (some (A.dsubst1 r))).bind fun _ =>
        (convTm fuel S (φ :: Φ) Γ (t.dsubst1 r) b (A.dsubst1 r)).bind fun ok =>
          if ok then
            finish fuel S Φ Γ expected (A.dsubst1 r')
          else
            .error .badCap
    | .fhcom A r _ φ t b, expected =>
        if A.hasFhcom then
          (checkTyWf fuel S Φ Γ A).bind fun _ =>
          (bidir fuel S (φ.dshift :: Φ.dshift) Γ.dshift t (some A.dshift)).bind fun _ =>
          (bidir fuel S Φ Γ b (some A)).bind fun _ =>
          (convTm fuel S (φ :: Φ) Γ (t.dsubst1 r) b A).bind fun ok =>
            if ok then
              finish fuel S Φ Γ expected A
            else
              .error .badCap
        else
          .error .notDiscreteType
    | .ann t A, expected =>
        (checkTyWf fuel S Φ Γ A).bind fun _ =>
        (bidir fuel S Φ Γ t (some A)).bind fun _ =>
        finish fuel S Φ Γ expected A
    | .cEmpty l, expected =>
        finish fuel S Φ Γ expected (.u l)
    | .cUnit l, expected =>
        finish fuel S Φ Γ expected (.u l)
    | .cBool l, expected =>
        finish fuel S Φ Γ expected (.u l)
    | .cNat l, expected =>
        finish fuel S Φ Γ expected (.u l)
    | .cU l j, expected =>
        if Lvl.ltDec j l then
          finish fuel S Φ Γ expected (.u l)
        else
          .error .invalidUniverseLevel
    | .cSum a b, expected =>
        (bidir fuel S Φ Γ a none).bind fun Ta =>
        (whnfTy fuel S Φ Γ Ta).bind fun
          | .u l1 =>
              (bidir fuel S Φ Γ b none).bind fun Tb =>
              (whnfTy fuel S Φ Γ Tb).bind fun
                | .u l2 => finish fuel S Φ Γ expected (.u (.lmax l1 l2))
                | _ => .error .notUniverse
          | _ => .error .notUniverse
    | .cPi a b, expected =>
        (bidir fuel S Φ Γ a none).bind fun Ta =>
        (whnfTy fuel S Φ Γ Ta).bind fun
          | .u l1 =>
              (bidir fuel S Φ (.snoc Γ (.el a)) b none).bind fun Tb =>
              (whnfTy fuel S Φ (.snoc Γ (.el a)) Tb).bind fun
                | .u l2 => finish fuel S Φ Γ expected (.u (.lmax l1 l2))
                | _ => .error .notUniverse
          | _ => .error .notUniverse
    | .cSigma a b, expected =>
        (bidir fuel S Φ Γ a none).bind fun Ta =>
        (whnfTy fuel S Φ Γ Ta).bind fun
          | .u l1 =>
              (bidir fuel S Φ (.snoc Γ (.el a)) b none).bind fun Tb =>
              (whnfTy fuel S Φ (.snoc Γ (.el a)) Tb).bind fun
                | .u l2 => finish fuel S Φ Γ expected (.u (.lmax l1 l2))
                | _ => .error .notUniverse
          | _ => .error .notUniverse
    | .cPathP a a0 a1, expected =>
        (bidir fuel S Φ.dshift Γ.dshift a none).bind fun Ta =>
        (whnfTy fuel S Φ.dshift Γ.dshift Ta).bind fun
          | .u l =>
              (bidir fuel S Φ Γ a0 (some (.el (a.dsubst1 .zero)))).bind fun _ =>
              (bidir fuel S Φ Γ a1 (some (.el (a.dsubst1 .one)))).bind fun _ =>
              finish fuel S Φ Γ expected (.u l)
          | _ => .error .notUniverse
    | .cGlue φ t e b, expected =>
        (bidir fuel S Φ Γ b none).bind fun Tb =>
        (whnfTy fuel S Φ Γ Tb).bind fun
          | .u l =>
              (mapMismatchToLevel (bidir fuel S (φ :: Φ) Γ t (some (.u l)))).bind fun _ =>
              (bidir fuel S (φ :: Φ) Γ e (some (equivTy (.el t) (.el b)))).bind fun _ =>
              finish fuel S Φ Γ expected (.u l)
          | _ => .error .notUniverse
    | .lift a, expected =>
        (bidir fuel S Φ Γ a none).bind fun Ta =>
        (whnfTy fuel S Φ Γ Ta).bind fun
          | .u l => finish fuel S Φ Γ expected (.u (.succ l))
          | _ => .error .notUniverse
    | .glueTm φ U e B t a, expected =>
        (checkTyWf fuel S (φ :: Φ) Γ U).bind fun _ =>
        (checkTyWf fuel S Φ Γ B).bind fun _ =>
        (bidir fuel S (φ :: Φ) Γ e (some (equivTy U B))).bind fun _ =>
        (bidir fuel S (φ :: Φ) Γ t (some U)).bind fun _ =>
        (bidir fuel S Φ Γ a (some B)).bind fun _ =>
        (convTm fuel S (φ :: Φ) Γ (.app (.fst e) t) a B).bind fun ok =>
          if ok then
            finish fuel S Φ Γ expected (.glue φ U e B)
          else
            .error .badGlueBoundary
    | .unglue φ e B g, expected =>
        (checkTyWf fuel S Φ Γ B).bind fun _ =>
        (bidir fuel S Φ Γ g none).bind fun Tg =>
        (whnfTy fuel S Φ Γ Tg).bind fun Tg' =>
          if entailsDec d Φ φ then
            (bidir fuel S (φ :: Φ) Γ e (some (equivTy Tg' B))).bind fun _ =>
            finish fuel S Φ Γ expected B
          else
            match Tg' with
            | .glue φ' U' e' B' =>
                if cofEqDec d Φ φ' φ then
                  (convTy fuel S Φ Γ B' B).bind fun okB =>
                    if okB then
                      (bidir fuel S (φ :: Φ) Γ e (some (equivTy U' B))).bind fun _ =>
                      (convTm fuel S (φ' :: Φ) Γ e' e (equivTy U' B')).bind fun okE =>
                        if okE then
                          finish fuel S Φ Γ expected B
                        else
                          .error .glueEquivMismatch
                    else
                      .error .glueEquivMismatch
                else
                  .error .glueEquivMismatch
            | _ => .error .notGlue
    | .nil, some E =>
        (whnfTy fuel S Φ Γ E).bind fun
          | .list _ => .ok E
          | _ => .error .notList
    | .nil, none => .error .cannotInfer
    | .cons hd tl, some E =>
        (whnfTy fuel S Φ Γ E).bind fun
          | .list A =>
              (bidir fuel S Φ Γ hd (some A)).bind fun _ =>
              (bidir fuel S Φ Γ tl (some (.list A))).map fun _ => E
          | _ => .error .notList
    | .cons _ _, none => .error .cannotInfer
    | .listRec C z c xs, expected =>
        (bidir fuel S Φ Γ xs none).bind fun Txs =>
        (whnfTy fuel S Φ Γ Txs).bind fun
          | .list A =>
              (checkTyWf fuel S Φ (.snoc Γ (.list A)) C).bind fun _ =>
              (bidir fuel S Φ Γ z (some (C.tsubst1 .nil))).bind fun _ =>
              (bidir fuel S Φ (.snoc (.snoc (.snoc Γ A) (.list A.tshift)) (C.tren TRen.listMotive))
                c (some (C.tsubst TSub.listStep))).bind fun _ =>
              finish fuel S Φ Γ expected (C.tsubst1 xs)
          | _ => .error .notList
    | .cList a, expected =>
        (bidir fuel S Φ Γ a none).bind fun Ta =>
        (whnfTy fuel S Φ Γ Ta).bind fun
          | .u l => finish fuel S Φ Γ expected (.u l)
          | _ => .error .notUniverse
    | .base, expected => finish fuel S Φ Γ expected .s1
    | .loop _, expected => finish fuel S Φ Γ expected .s1
    | .s1Rec C b l x, expected =>
        (checkTyWf fuel S Φ (.snoc Γ .s1) C).bind fun _ =>
        (bidir fuel S Φ Γ b (some (C.tsubst1 .base))).bind fun _ =>
        (bidir fuel S Φ.dshift Γ.dshift l (some (C.dshift.tsubst1 (.loop (.var 0))))).bind fun _ =>
        (convTm fuel S Φ Γ (l.dsubst1 .zero) b (C.tsubst1 .base)).bind fun ok0 =>
          if !ok0 then .error .leftBoundaryMismatch
          else
            (convTm fuel S Φ Γ (l.dsubst1 .one) b (C.tsubst1 .base)).bind fun ok1 =>
              if !ok1 then .error .rightBoundaryMismatch
              else
                (bidir fuel S Φ Γ x (some .s1)).bind fun _ =>
                finish fuel S Φ Γ expected (C.tsubst1 x)
    | .cS1 l, expected => finish fuel S Φ Γ expected (.u l)
    | .north, some E =>
        (whnfTy fuel S Φ Γ E).bind fun
          | .susp _ => .ok E
          | _ => .error .notSusp
    | .north, none => .error .cannotInfer
    | .south, some E =>
        (whnfTy fuel S Φ Γ E).bind fun
          | .susp _ => .ok E
          | _ => .error .notSusp
    | .south, none => .error .cannotInfer
    | .merid a _, some E =>
        (whnfTy fuel S Φ Γ E).bind fun
          | .susp A => (bidir fuel S Φ Γ a (some A)).map fun _ => E
          | _ => .error .notSusp
    | .merid _ _, none => .error .cannotInfer
    | .suspRec C nTerm sTerm m x, expected =>
        (bidir fuel S Φ Γ x none).bind fun Tx =>
        (whnfTy fuel S Φ Γ Tx).bind fun
          | .susp A =>
              (checkTyWf fuel S Φ (.snoc Γ (.susp A)) C).bind fun _ =>
              (bidir fuel S Φ Γ nTerm (some (C.tsubst1 .north))).bind fun _ =>
              (bidir fuel S Φ Γ sTerm (some (C.tsubst1 .south))).bind fun _ =>
              (bidir fuel S Φ.dshift (.snoc Γ.dshift A.dshift) m
                (some (C.dshift.tsubst TSub.suspMerid))).bind fun _ =>
              (convTm fuel S Φ (.snoc Γ A) (m.dsubst1 .zero) nTerm.tshift (C.tsubst1 .north).tshift).bind fun ok0 =>
                if !ok0 then .error .leftBoundaryMismatch
                else
                  (convTm fuel S Φ (.snoc Γ A) (m.dsubst1 .one) sTerm.tshift (C.tsubst1 .south).tshift).bind fun ok1 =>
                    if !ok1 then .error .rightBoundaryMismatch
                    else
                      finish fuel S Φ Γ expected (C.tsubst1 x)
          | _ => .error .notSusp
    | .coeSusp A r r' b, expected =>
        (checkTyWf fuel S Φ.dshift Γ.dshift A).bind fun _ =>
        (bidir fuel S Φ Γ b (some (.susp (A.dsubst1 r)))).bind fun _ =>
        finish fuel S Φ Γ expected (.susp (A.dsubst1 r'))
    | .cSusp a, expected =>
        (bidir fuel S Φ Γ a none).bind fun Ta =>
        (whnfTy fuel S Φ Γ Ta).bind fun
          | .u l => finish fuel S Φ Γ expected (.u l)
          | _ => .error .notUniverse
    | .inTrunc a, some E =>
        (whnfTy fuel S Φ Γ E).bind fun
          | .trunc A => (bidir fuel S Φ Γ a (some A)).map fun _ => E
          | _ => .error .notTrunc
    | .inTrunc _, none => .error .cannotInfer
    | .squash x y _, some E =>
        (whnfTy fuel S Φ Γ E).bind fun
          | .trunc A =>
              (bidir fuel S Φ Γ x (some (.trunc A))).bind fun _ =>
              (bidir fuel S Φ Γ y (some (.trunc A))).map fun _ => E
          | _ => .error .notTrunc
    | .squash _ _ _, none => .error .cannotInfer
    | .truncRec C f sq x, expected =>
        (bidir fuel S Φ Γ x none).bind fun Tx =>
        (whnfTy fuel S Φ Γ Tx).bind fun
          | .trunc A =>
              (checkTyWf fuel S Φ (.snoc Γ (.trunc A)) C).bind fun _ =>
              (bidir fuel S Φ (.snoc Γ A) f (some (C.tsubst TSub.inTruncSub))).bind fun _ =>
              (bidir fuel S Φ Γ sq (some (truncSqTy A C))).bind fun _ =>
              finish fuel S Φ Γ expected (C.tsubst1 x)
          | _ => .error .notTrunc
    | .coeTrunc A r r' b, expected =>
        (checkTyWf fuel S Φ.dshift Γ.dshift A).bind fun _ =>
        (bidir fuel S Φ Γ b (some (.trunc (A.dsubst1 r)))).bind fun _ =>
        finish fuel S Φ Γ expected (.trunc (A.dsubst1 r'))
    | .cTrunc a, expected =>
        (bidir fuel S Φ Γ a none).bind fun Ta =>
        (whnfTy fuel S Φ Γ Ta).bind fun
          | .u l => finish fuel S Φ Γ expected (.u l)
          | _ => .error .notUniverse
end

/-- Synthesize a type for `t` in `(Φ, Γ)`. -/
def inferType (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n) :
    CheckOutcome (Ty d n) :=
  bidir fuel S Φ Γ t none

/-- Check `t` against well-formed type `A` in `(Φ, Γ)`. -/
def checkType (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n)
    (A : Ty d n) : CheckOutcome Unit :=
  (bidir fuel S Φ Γ t (some A)).map fun _ => ()

/-- Check a single global declaration `d` against an already verified signature `S`. -/
def checkDecl (fuel : Nat) (S : Sig) (d : Decl) : CheckOutcome Unit :=
  if !d.lvlScoped then .error .unboundLevelVar
  else
    (checkTyWf fuel S [] .nil d.ty).bind fun _ =>
      match d.kind with
      | .defDecl body => checkType fuel S [] .nil body d.ty
      | .opaqueDecl body => checkType fuel S [] .nil body d.ty
      | .axiomDecl => .ok ()

/-- Verify an entire chronological global signature `S`. -/
def checkSig (fuel : Nat) : Sig → CheckOutcome Unit
  | .nil => .ok ()
  | .snoc S d =>
      (checkSig fuel S).bind fun _ =>
      checkDecl fuel S d

/-! ## Soundness Proofs -/

mutual
  theorem checkTyWf_sound {S : Sig} (hSig : SigWf S) (fuel : Nat) {d n : Nat}
      {Φ : FaceCtx d} {Γ : Ctx d n} (hΓ : CtxWf S Φ Γ) (A : Ty d n)
      (h : checkTyWf fuel S Φ Γ A = .ok ()) : TyWf S Φ Γ A := by
    match A with
    | .empty => exact .empty hΓ
    | .unit => exact .unit hΓ
    | .bool => exact .bool hΓ
    | .nat => exact .nat hΓ
    | .sum A B =>
        simp only [checkTyWf] at h
        obtain ⟨_, h1, h2⟩ := CheckOutcome.bind_ok h
        exact .sum (checkTyWf_sound hSig fuel hΓ A h1) (checkTyWf_sound hSig fuel hΓ B h2)
    | .pi A B =>
        simp only [checkTyWf] at h
        obtain ⟨_, h1, h2⟩ := CheckOutcome.bind_ok h
        have hA := checkTyWf_sound hSig fuel hΓ A h1
        exact .pi hA (checkTyWf_sound hSig fuel (.snoc hΓ hA) B h2)
    | .sigma A B =>
        simp only [checkTyWf] at h
        obtain ⟨_, h1, h2⟩ := CheckOutcome.bind_ok h
        have hA := checkTyWf_sound hSig fuel hΓ A h1
        exact .sigma hA (checkTyWf_sound hSig fuel (.snoc hΓ hA) B h2)
    | .pathP A a0 a1 =>
        simp only [checkTyWf] at h
        obtain ⟨_, h1, h2⟩ := CheckOutcome.bind_ok h
        obtain ⟨_, h3, h4⟩ := CheckOutcome.bind_ok h2
        obtain ⟨_, h5, _⟩ := CheckOutcome.map_ok h4
        have hA := checkTyWf_sound hSig fuel hΓ.dshift A h1
        have ha0Wf := hA.dsubst1 .zero
        have ha1Wf := hA.dsubst1 .one
        obtain ⟨ha0, heq0⟩ := bidir_sound hSig fuel hΓ a0 (some (A.dsubst1 .zero))
          (fun _ hE => by cases hE; exact ha0Wf) h3
        obtain ⟨ha1, heq1⟩ := bidir_sound hSig fuel hΓ a1 (some (A.dsubst1 .one))
          (fun _ hE => by cases hE; exact ha1Wf) h5
        rw [heq0 _ rfl] at ha0
        rw [heq1 _ rfl] at ha1
        exact .pathP hA ha0 ha1
    | .u l => exact .u l hΓ
    | .el a =>
        simp only [checkTyWf] at h
        obtain ⟨Ta, h1, h2⟩ := CheckOutcome.bind_ok h
        obtain ⟨Ta', hwh, h3⟩ := CheckOutcome.bind_ok h2
        obtain ⟨ha, _⟩ := bidir_sound hSig fuel hΓ a none (fun _ hE => nomatch hE) h1
        obtain ⟨hTaEq, _⟩ := whnfTy_sound hSig fuel (ha.tyWf hSig) hwh
        cases Ta' with
        | u l => exact .el (.conv ha hTaEq)
        | _ => cases h3
    | .glue φ T e B =>
        simp only [checkTyWf] at h
        obtain ⟨_, h1, h2⟩ := CheckOutcome.bind_ok h
        obtain ⟨_, h3, h4⟩ := CheckOutcome.bind_ok h2
        obtain ⟨_, h5, _⟩ := CheckOutcome.map_ok h4
        have hT := checkTyWf_sound hSig fuel (hΓ.faceCons φ) T h1
        have hB := checkTyWf_sound hSig fuel hΓ B h3
        obtain ⟨he, heeq⟩ := bidir_sound hSig fuel (hΓ.faceCons φ) e (some (equivTy T B))
          (fun _ hE => by cases hE; exact equivTy_tyWf hT (hB.faceCons φ)) h5
        rw [heeq _ rfl] at he
        exact .glue hT hB he
    | .list A =>
        simp only [checkTyWf] at h
        exact .list (checkTyWf_sound hSig fuel hΓ A h)
    | .s1 => exact .s1 hΓ
    | .susp A =>
        simp only [checkTyWf] at h
        exact .susp (checkTyWf_sound hSig fuel hΓ A h)
    | .trunc A =>
        simp only [checkTyWf] at h
        exact .trunc (checkTyWf_sound hSig fuel hΓ A h)

  theorem bidir_sound {S : Sig} (hSig : SigWf S) (fuel : Nat) {d n : Nat}
      {Φ : FaceCtx d} {Γ : Ctx d n} (hΓ : CtxWf S Φ Γ) (t : Tm d n)
      (expected : Option (Ty d n)) (hExp : ∀ E, expected = some E → TyWf S Φ Γ E)
      {T : Ty d n} (h : bidir fuel S Φ Γ t expected = .ok T) :
      HasType S Φ Γ t T ∧ (∀ E, expected = some E → T = E) := by
    match t with
    | .var x =>
        simp only [bidir] at h
        exact finish_sound hSig fuel expected hExp (.var hΓ x) h
    | .const c ls =>
        simp only [bidir] at h
        cases hlu : S.lookup c with
        | none => rw [hlu] at h; cases h
        | some decl =>
            rw [hlu] at h
            dsimp only at h
            split at h
            · next hlen => exact finish_sound hSig fuel expected hExp (.const hΓ hlu hlen) h
            · cases h
    | .emptyRec C t =>
        simp only [bidir] at h
        obtain ⟨_, h1, h2⟩ := CheckOutcome.bind_ok h
        obtain ⟨_, h3, h4⟩ := CheckOutcome.bind_ok h2
        have hC := checkTyWf_sound hSig fuel (.snoc hΓ (.empty hΓ)) C h1
        obtain ⟨ht, hTeq⟩ := bidir_sound hSig fuel hΓ t (some .empty)
          (fun _ hE => by cases hE; exact .empty hΓ) h3
        rw [hTeq _ rfl] at ht
        exact finish_sound hSig fuel expected hExp (.emptyRec hC ht) h4
    | .tt =>
        simp only [bidir] at h
        exact finish_sound hSig fuel expected hExp (.tt hΓ) h
    | .true =>
        simp only [bidir] at h
        exact finish_sound hSig fuel expected hExp (.true hΓ) h
    | .false =>
        simp only [bidir] at h
        exact finish_sound hSig fuel expected hExp (.false hΓ) h
    | .boolRec C t u0 u1 =>
        simp only [bidir] at h
        obtain ⟨_, h1, h2⟩ := CheckOutcome.bind_ok h
        obtain ⟨_, h3, h4⟩ := CheckOutcome.bind_ok h2
        obtain ⟨_, h5, h6⟩ := CheckOutcome.bind_ok h4
        obtain ⟨_, h7, h8⟩ := CheckOutcome.bind_ok h6
        have hC := checkTyWf_sound hSig fuel (.snoc hΓ (.bool hΓ)) C h1
        obtain ⟨ht, hTeq⟩ := bidir_sound hSig fuel hΓ t (some .bool)
          (fun _ hE => by cases hE; exact .bool hΓ) h3
        rw [hTeq _ rfl] at ht
        obtain ⟨hu0, h0eq⟩ := bidir_sound hSig fuel hΓ u0 (some (C.tsubst1 .true))
          (fun _ hE => by cases hE; exact hC.tsubst1 hΓ (.true hΓ)) h5
        rw [h0eq _ rfl] at hu0
        obtain ⟨hu1, h1eq⟩ := bidir_sound hSig fuel hΓ u1 (some (C.tsubst1 .false))
          (fun _ hE => by cases hE; exact hC.tsubst1 hΓ (.false hΓ)) h7
        rw [h1eq _ rfl] at hu1
        exact finish_sound hSig fuel expected hExp (.boolRec hC ht hu0 hu1) h8
    | .zero =>
        simp only [bidir] at h
        exact finish_sound hSig fuel expected hExp (.zero hΓ) h
    | .succ t =>
        simp only [bidir] at h
        obtain ⟨_, h1, h2⟩ := CheckOutcome.bind_ok h
        obtain ⟨ht, hTeq⟩ := bidir_sound hSig fuel hΓ t (some .nat)
          (fun _ hE => by cases hE; exact .nat hΓ) h1
        rw [hTeq _ rfl] at ht
        exact finish_sound hSig fuel expected hExp (.succ ht) h2
    | .natRec C z s t =>
        simp only [bidir] at h
        obtain ⟨_, h1, h2⟩ := CheckOutcome.bind_ok h
        obtain ⟨_, h3, h4⟩ := CheckOutcome.bind_ok h2
        obtain ⟨_, h5, h6⟩ := CheckOutcome.bind_ok h4
        obtain ⟨_, h7, h8⟩ := CheckOutcome.bind_ok h6
        have hC := checkTyWf_sound hSig fuel (.snoc hΓ (.nat hΓ)) C h1
        obtain ⟨hz, hzeq⟩ := bidir_sound hSig fuel hΓ z (some (C.tsubst1 .zero))
          (fun _ hE => by cases hE; exact hC.tsubst1 hΓ (.zero hΓ)) h3
        rw [hzeq _ rfl] at hz
        have hStepCtx : CtxWf S Φ (.snoc (.snoc Γ .nat) C) := .snoc (.snoc hΓ (.nat hΓ)) hC
        have hStepWf : TyWf S Φ (.snoc (.snoc Γ .nat) C) (C.tsubst TSub.natStep) :=
          hC.tsubst hStepCtx (subValid_natStep hΓ hC)
        obtain ⟨hs, hseq⟩ := bidir_sound hSig fuel hStepCtx s (some (C.tsubst TSub.natStep))
          (fun _ hE => by cases hE; exact hStepWf) h5
        rw [hseq _ rfl] at hs
        obtain ⟨ht, hteq⟩ := bidir_sound hSig fuel hΓ t (some .nat)
          (fun _ hE => by cases hE; exact .nat hΓ) h7
        rw [hteq _ rfl] at ht
        exact finish_sound hSig fuel expected hExp (.natRec hC hz hs ht) h8
    | .inl t =>
        cases expected with
        | none => simp only [bidir] at h; cases h
        | some E =>
            simp only [bidir] at h
            obtain ⟨E', hwh, h1⟩ := CheckOutcome.bind_ok h
            obtain ⟨hEEq, hE'⟩ := whnfTy_sound hSig fuel (hExp E rfl) hwh
            cases E' with
            | sum A B =>
                obtain ⟨_, h2, h3⟩ := CheckOutcome.map_ok h1
                subst h3
                cases hE' with
                | sum hA hB =>
                    obtain ⟨ht, hteq⟩ := bidir_sound hSig fuel hΓ t (some A)
                      (fun _ hE => by cases hE; exact hA) h2
                    rw [hteq _ rfl] at ht
                    exact ⟨.conv (.inl hA hB ht) hEEq.sym, fun _ hE => by cases hE; rfl⟩
            | _ => cases h1
    | .inr u =>
        cases expected with
        | none => simp only [bidir] at h; cases h
        | some E =>
            simp only [bidir] at h
            obtain ⟨E', hwh, h1⟩ := CheckOutcome.bind_ok h
            obtain ⟨hEEq, hE'⟩ := whnfTy_sound hSig fuel (hExp E rfl) hwh
            cases E' with
            | sum A B =>
                obtain ⟨_, h2, h3⟩ := CheckOutcome.map_ok h1
                subst h3
                cases hE' with
                | sum hA hB =>
                    obtain ⟨hu, hueq⟩ := bidir_sound hSig fuel hΓ u (some B)
                      (fun _ hE => by cases hE; exact hB) h2
                    rw [hueq _ rfl] at hu
                    exact ⟨.conv (.inr hA hB hu) hEEq.sym, fun _ hE => by cases hE; rfl⟩
            | _ => cases h1
    | .sumRec C u v t =>
        simp only [bidir] at h
        obtain ⟨Tt, h1, h2⟩ := CheckOutcome.bind_ok h
        obtain ⟨Tt', hwh, h2⟩ := CheckOutcome.bind_ok h2
        obtain ⟨ht0, _⟩ := bidir_sound hSig fuel hΓ t none (fun _ hE => nomatch hE) h1
        obtain ⟨hTtEq, hTt'⟩ := whnfTy_sound hSig fuel (ht0.tyWf hSig) hwh
        cases Tt' with
        | sum A B =>
            have ht : HasType S Φ Γ t (.sum A B) := .conv ht0 hTtEq
            cases hTt' with
            | sum hA hB =>
                obtain ⟨_, h3, h4⟩ := CheckOutcome.bind_ok h2
                obtain ⟨_, h5, h6⟩ := CheckOutcome.bind_ok h4
                obtain ⟨_, h7, h8⟩ := CheckOutcome.bind_ok h6
                have hC := checkTyWf_sound hSig fuel (.snoc hΓ (.sum hA hB)) C h3
                have hInlWf : TyWf S Φ (.snoc Γ A) (C.tsubst TSub.inlSub) :=
                  hC.tsubst (.snoc hΓ hA) (subValid_inlSub hΓ hA hB)
                have hInrWf : TyWf S Φ (.snoc Γ B) (C.tsubst TSub.inrSub) :=
                  hC.tsubst (.snoc hΓ hB) (subValid_inrSub hΓ hA hB)
                obtain ⟨hu, hueq⟩ := bidir_sound hSig fuel (.snoc hΓ hA) u
                  (some (C.tsubst TSub.inlSub)) (fun _ hE => by cases hE; exact hInlWf) h5
                rw [hueq _ rfl] at hu
                obtain ⟨hv, hveq⟩ := bidir_sound hSig fuel (.snoc hΓ hB) v
                  (some (C.tsubst TSub.inrSub)) (fun _ hE => by cases hE; exact hInrWf) h7
                rw [hveq _ rfl] at hv
                exact finish_sound hSig fuel expected hExp (.sumRec hA hB hC hu hv ht) h8
        | _ => cases h2
    | .lam A t =>
        cases expected with
        | none =>
            simp only [bidir] at h
            obtain ⟨_, h1, h2⟩ := CheckOutcome.bind_ok h
            obtain ⟨B, h3, h4⟩ := CheckOutcome.map_ok h2
            subst h4
            have hA := checkTyWf_sound hSig fuel hΓ A h1
            obtain ⟨ht, _⟩ := bidir_sound hSig fuel (.snoc hΓ hA) t none
              (fun _ hE => nomatch hE) h3
            exact ⟨.lam hA ht, fun _ hE => nomatch hE⟩
        | some E =>
            simp only [bidir] at h
            obtain ⟨E', hwh, h⟩ := CheckOutcome.bind_ok h
            obtain ⟨hEEq, hE'⟩ := whnfTy_sound hSig fuel (hExp E rfl) hwh
            cases E' with
            | pi A' B' =>
                obtain ⟨_, h1, h2⟩ := CheckOutcome.bind_ok h
                obtain ⟨eq, h3, h4⟩ := CheckOutcome.bind_ok h2
                cases eq
                · cases h4
                · obtain ⟨_, h5, h6⟩ := CheckOutcome.map_ok h4
                  subst h6
                  have hA := checkTyWf_sound hSig fuel hΓ A h1
                  cases hE' with
                  | pi hA' hB' =>
                      have hAeq := convTy_sound hSig fuel hA hA' h3
                      have hB'_A : TyWf S Φ (.snoc Γ A) B' := hB'.ctxConv1 hA hAeq
                      obtain ⟨ht, hteq⟩ := bidir_sound hSig fuel (.snoc hΓ hA) t (some B')
                        (fun _ hE => by cases hE; exact hB'_A) h5
                      rw [hteq _ rfl] at ht
                      have hPiEq : TyEq S Φ Γ (.pi A B') (.pi A' B') :=
                        .pi hA hAeq (.refl hB'_A)
                      exact ⟨.conv (.lam hA ht) (hPiEq.trans hEEq.sym), fun _ hE => by cases hE; rfl⟩
            | _ => cases h
    | .app f u =>
        simp only [bidir] at h
        obtain ⟨Tf, h1, h2⟩ := CheckOutcome.bind_ok h
        obtain ⟨Tf', hwh, h2⟩ := CheckOutcome.bind_ok h2
        obtain ⟨hf0, _⟩ := bidir_sound hSig fuel hΓ f none (fun _ hE => nomatch hE) h1
        obtain ⟨hTfEq, hTf'⟩ := whnfTy_sound hSig fuel (hf0.tyWf hSig) hwh
        cases Tf' with
        | pi A B =>
            have hf : HasType S Φ Γ f (.pi A B) := .conv hf0 hTfEq
            cases hTf' with
            | pi hA _ =>
                obtain ⟨_, h3, h4⟩ := CheckOutcome.bind_ok h2
                obtain ⟨hu, hueq⟩ := bidir_sound hSig fuel hΓ u (some A)
                  (fun _ hE => by cases hE; exact hA) h3
                rw [hueq _ rfl] at hu
                exact finish_sound hSig fuel expected hExp (.app hf hu) h4
        | _ => cases h2
    | .pair t u =>
        cases expected with
        | none => simp only [bidir] at h; cases h
        | some E =>
            simp only [bidir] at h
            obtain ⟨E', hwh, h⟩ := CheckOutcome.bind_ok h
            obtain ⟨hEEq, hE'⟩ := whnfTy_sound hSig fuel (hExp E rfl) hwh
            cases E' with
            | sigma A B =>
                obtain ⟨_, h1, h2⟩ := CheckOutcome.bind_ok h
                obtain ⟨_, h3, h4⟩ := CheckOutcome.map_ok h2
                subst h4
                cases hE' with
                | sigma hA hB =>
                    obtain ⟨ht, hteq⟩ := bidir_sound hSig fuel hΓ t (some A)
                      (fun _ hE => by cases hE; exact hA) h1
                    rw [hteq _ rfl] at ht
                    have hBtWf : TyWf S Φ Γ (B.tsubst1 t) := hB.tsubst1 hΓ ht
                    obtain ⟨hu, hueq⟩ := bidir_sound hSig fuel hΓ u (some (B.tsubst1 t))
                      (fun _ hE => by cases hE; exact hBtWf) h3
                    rw [hueq _ rfl] at hu
                    exact ⟨.conv (.pair hA hB ht hu) hEEq.sym, fun _ hE => by cases hE; rfl⟩
            | _ => cases h
    | .fst p =>
        simp only [bidir] at h
        obtain ⟨Tp, h1, h2⟩ := CheckOutcome.bind_ok h
        obtain ⟨Tp', hwh, h2⟩ := CheckOutcome.bind_ok h2
        obtain ⟨hp0, _⟩ := bidir_sound hSig fuel hΓ p none (fun _ hE => nomatch hE) h1
        obtain ⟨hTpEq, _⟩ := whnfTy_sound hSig fuel (hp0.tyWf hSig) hwh
        cases Tp' with
        | sigma A B =>
            exact finish_sound hSig fuel expected hExp (.fst (.conv hp0 hTpEq)) h2
        | _ => cases h2
    | .snd p =>
        simp only [bidir] at h
        obtain ⟨Tp, h1, h2⟩ := CheckOutcome.bind_ok h
        obtain ⟨Tp', hwh, h2⟩ := CheckOutcome.bind_ok h2
        obtain ⟨hp0, _⟩ := bidir_sound hSig fuel hΓ p none (fun _ hE => nomatch hE) h1
        obtain ⟨hTpEq, _⟩ := whnfTy_sound hSig fuel (hp0.tyWf hSig) hwh
        cases Tp' with
        | sigma A B =>
            exact finish_sound hSig fuel expected hExp (.snd (.conv hp0 hTpEq)) h2
        | _ => cases h2
    | .plam t =>
        cases expected with
        | none => simp only [bidir] at h; cases h
        | some E =>
            simp only [bidir] at h
            obtain ⟨E', hwh, h⟩ := CheckOutcome.bind_ok h
            obtain ⟨hEEq, hE'⟩ := whnfTy_sound hSig fuel (hExp E rfl) hwh
            cases E' with
            | pathP A a0 a1 =>
                obtain ⟨_, h1, h2⟩ := CheckOutcome.bind_ok h
                obtain ⟨ok0, h3, h4⟩ := CheckOutcome.bind_ok h2
                cases ok0
                · cases h4
                · obtain ⟨ok1, h5, h6⟩ := CheckOutcome.bind_ok h4
                  cases ok1
                  · cases h6
                  · cases h6
                    cases hE' with
                    | pathP hA ha0 ha1 =>
                        obtain ⟨ht, hteq⟩ := bidir_sound hSig fuel hΓ.dshift t (some A)
                          (fun _ hE => by cases hE; exact hA) h1
                        rw [hteq _ rfl] at ht
                        have h0 := convTm_sound hSig fuel (ht.dsubst1 .zero) ha0 h3
                        have h1' := convTm_sound hSig fuel (ht.dsubst1 .one) ha1 h5
                        exact ⟨.conv (.plam hA ht h0 h1') hEEq.sym, fun _ hE => by cases hE; rfl⟩
            | _ => cases h
    | .papp p r =>
        simp only [bidir] at h
        obtain ⟨Tp, h1, h2⟩ := CheckOutcome.bind_ok h
        obtain ⟨Tp', hwh, h2⟩ := CheckOutcome.bind_ok h2
        obtain ⟨hp0, _⟩ := bidir_sound hSig fuel hΓ p none (fun _ hE => nomatch hE) h1
        obtain ⟨hTpEq, _⟩ := whnfTy_sound hSig fuel (hp0.tyWf hSig) hwh
        cases Tp' with
        | pathP A a0 a1 =>
            exact finish_sound hSig fuel expected hExp (.papp (.conv hp0 hTpEq) r) h2
        | _ => cases h2
    | .abort =>
        cases expected with
        | none => simp only [bidir] at h; cases h
        | some E =>
            simp only [bidir] at h
            cases hbot : entailsDec d Φ .cbot with
            | false => simp only [hbot, Bool.false_eq_true, ↓reduceIte] at h; cases h
            | true =>
                simp only [hbot, ↓reduceIte] at h; cases h
                exact ⟨.abort (entailsDec_sound Φ .cbot hbot) (hExp T rfl), fun _ hE => by cases hE; rfl⟩
    | .split φ t ψ u =>
        cases expected with
        | none => simp only [bidir] at h; cases h
        | some E =>
            simp only [bidir] at h
            cases hcov : entailsDec d Φ (.cor φ ψ) with
            | false => simp only [hcov, Bool.false_eq_true, ↓reduceIte] at h; cases h
            | true =>
                simp only [hcov, ↓reduceIte] at h
                obtain ⟨_, h1, h2⟩ := CheckOutcome.bind_ok h
                obtain ⟨_, h3, h4⟩ := CheckOutcome.bind_ok h2
                obtain ⟨ok, h5, h6⟩ := CheckOutcome.bind_ok h4
                cases ok
                · cases h6
                · cases h6
                  have hE := hExp T rfl
                  obtain ⟨ht, hteq⟩ := bidir_sound hSig fuel (hΓ.faceCons φ) t (some T)
                    (fun _ h' => by cases h'; exact hE.faceCons φ) h1
                  rw [hteq _ rfl] at ht
                  obtain ⟨hu, hueq⟩ := bidir_sound hSig fuel (hΓ.faceCons ψ) u (some T)
                    (fun _ h' => by cases h'; exact hE.faceCons ψ) h3
                  rw [hueq _ rfl] at hu
                  have ht' : HasType S (φ :: ψ :: Φ) Γ t T :=
                    ht.faceWeaken fun _ hm => by
                      cases hm with | head => exact .head _ | tail _ h' => exact .tail _ (.tail _ h')
                  have hu' : HasType S (φ :: ψ :: Φ) Γ u T := hu.faceCons φ
                  have hov := convTm_sound hSig fuel ht' hu' h5
                  exact ⟨.split (entailsDec_sound Φ (.cor φ ψ) hcov) hE ht hu hov,
                    fun _ h' => by cases h'; rfl⟩
    | .com A r r' φ t b =>
        simp only [bidir] at h
        obtain ⟨_, h1, h2⟩ := CheckOutcome.bind_ok h
        obtain ⟨_, h3, h4⟩ := CheckOutcome.bind_ok h2
        obtain ⟨_, h5, h6⟩ := CheckOutcome.bind_ok h4
        obtain ⟨ok, h7, h8⟩ := CheckOutcome.bind_ok h6
        cases ok
        · cases h8
        · have hA := checkTyWf_sound hSig fuel hΓ.dshift A h1
          obtain ⟨ht, hteq⟩ := bidir_sound hSig fuel (hΓ.dshift.faceCons φ.dshift) t (some A)
            (fun _ h' => by cases h'; exact hA.faceCons φ.dshift) h3
          rw [hteq _ rfl] at ht
          obtain ⟨hb, hbeq⟩ := bidir_sound hSig fuel hΓ b (some (A.dsubst1 r))
            (fun _ h' => by cases h'; exact hA.dsubst1 r) h5
          rw [hbeq _ rfl] at hb
          have hcap := convTm_sound hSig fuel (ht.dsubst1_face r) (hb.faceCons φ) h7
          exact finish_sound hSig fuel expected hExp (.com hA ht hb hcap) h8
    | .fhcom A r r' φ t b =>
        simp only [bidir] at h
        cases hd : A.hasFhcom with
        | false => simp only [hd, Bool.false_eq_true, ↓reduceIte] at h; cases h
        | true =>
            simp only [hd, ↓reduceIte] at h
            obtain ⟨_, h1, h2⟩ := CheckOutcome.bind_ok h
            obtain ⟨_, h3, h4⟩ := CheckOutcome.bind_ok h2
            obtain ⟨_, h5, h6⟩ := CheckOutcome.bind_ok h4
            obtain ⟨ok, h7, h8⟩ := CheckOutcome.bind_ok h6
            cases ok
            · cases h8
            · have hA := checkTyWf_sound hSig fuel hΓ A h1
              obtain ⟨ht, hteq⟩ := bidir_sound hSig fuel (hΓ.dshift.faceCons φ.dshift) t (some A.dshift)
                (fun _ h' => by cases h'; exact hA.dshift.faceCons φ.dshift) h3
              rw [hteq _ rfl] at ht
              obtain ⟨hb, hbeq⟩ := bidir_sound hSig fuel hΓ b (some A)
                (fun _ h' => by cases h'; exact hA) h5
              rw [hbeq _ rfl] at hb
              have htr := ht.dsubst1_face r; rw [Ty.dsubst1_dshift] at htr
              have hcap := convTm_sound hSig fuel htr (hb.faceCons φ) h7
              exact finish_sound hSig fuel expected hExp (.fhcom hd hA ht hb hcap) h8
    | .ann t A =>
        simp only [bidir] at h
        obtain ⟨_, h1, h2⟩ := CheckOutcome.bind_ok h
        obtain ⟨_, h3, h4⟩ := CheckOutcome.bind_ok h2
        have hA := checkTyWf_sound hSig fuel hΓ A h1
        obtain ⟨ht, hteq⟩ := bidir_sound hSig fuel hΓ t (some A)
          (fun _ hE => by cases hE; exact hA) h3
        rw [hteq _ rfl] at ht
        exact finish_sound hSig fuel expected hExp (.ann hA ht) h4
    | .cEmpty l =>
        simp only [bidir] at h
        exact finish_sound hSig fuel expected hExp (.cEmpty l hΓ) h
    | .cUnit l =>
        simp only [bidir] at h
        exact finish_sound hSig fuel expected hExp (.cUnit l hΓ) h
    | .cBool l =>
        simp only [bidir] at h
        exact finish_sound hSig fuel expected hExp (.cBool l hΓ) h
    | .cNat l =>
        simp only [bidir] at h
        exact finish_sound hSig fuel expected hExp (.cNat l hΓ) h
    | .cU l j =>
        simp only [bidir] at h
        split at h
        · next hjl => exact finish_sound hSig fuel expected hExp (.cU ((Lvl.ltDec_iff _ _).mp hjl) hΓ) h
        · cases h
    | .cSum a b =>
        simp only [bidir] at h
        obtain ⟨Ta, h1, h2⟩ := CheckOutcome.bind_ok h
        obtain ⟨Ta', hwh, h2⟩ := CheckOutcome.bind_ok h2
        obtain ⟨ha0, _⟩ := bidir_sound hSig fuel hΓ a none (fun _ hE => nomatch hE) h1
        obtain ⟨hTaEq, _⟩ := whnfTy_sound hSig fuel (ha0.tyWf hSig) hwh
        cases Ta' with
        | u l1 =>
            have ha : HasType S Φ Γ a (.u l1) := .conv ha0 hTaEq
            obtain ⟨Tb, h3, h4⟩ := CheckOutcome.bind_ok h2
            obtain ⟨Tb', hwhb, h4⟩ := CheckOutcome.bind_ok h4
            obtain ⟨hb0, _⟩ := bidir_sound hSig fuel hΓ b none (fun _ hE => nomatch hE) h3
            obtain ⟨hTbEq, _⟩ := whnfTy_sound hSig fuel (hb0.tyWf hSig) hwhb
            cases Tb' with
            | u l2 =>
                have hb : HasType S Φ Γ b (.u l2) := .conv hb0 hTbEq
                exact finish_sound hSig fuel expected hExp (.cSum ha hb) h4
            | _ => cases h4
        | _ => cases h2
    | .cPi a b =>
        simp only [bidir] at h
        obtain ⟨Ta, h1, h2⟩ := CheckOutcome.bind_ok h
        obtain ⟨Ta', hwh, h2⟩ := CheckOutcome.bind_ok h2
        obtain ⟨ha0, _⟩ := bidir_sound hSig fuel hΓ a none (fun _ hE => nomatch hE) h1
        obtain ⟨hTaEq, _⟩ := whnfTy_sound hSig fuel (ha0.tyWf hSig) hwh
        cases Ta' with
        | u l1 =>
            have ha : HasType S Φ Γ a (.u l1) := .conv ha0 hTaEq
            have hCtx' : CtxWf S Φ (.snoc Γ (.el a)) := .snoc hΓ (.el ha)
            obtain ⟨Tb, h3, h4⟩ := CheckOutcome.bind_ok h2
            obtain ⟨Tb', hwhb, h4⟩ := CheckOutcome.bind_ok h4
            obtain ⟨hb0, _⟩ := bidir_sound hSig fuel hCtx' b none (fun _ hE => nomatch hE) h3
            obtain ⟨hTbEq, _⟩ := whnfTy_sound hSig fuel (hb0.tyWf hSig) hwhb
            cases Tb' with
            | u l2 =>
                have hb : HasType S Φ (.snoc Γ (.el a)) b (.u l2) := .conv hb0 hTbEq
                exact finish_sound hSig fuel expected hExp (.cPi ha hb) h4
            | _ => cases h4
        | _ => cases h2
    | .cSigma a b =>
        simp only [bidir] at h
        obtain ⟨Ta, h1, h2⟩ := CheckOutcome.bind_ok h
        obtain ⟨Ta', hwh, h2⟩ := CheckOutcome.bind_ok h2
        obtain ⟨ha0, _⟩ := bidir_sound hSig fuel hΓ a none (fun _ hE => nomatch hE) h1
        obtain ⟨hTaEq, _⟩ := whnfTy_sound hSig fuel (ha0.tyWf hSig) hwh
        cases Ta' with
        | u l1 =>
            have ha : HasType S Φ Γ a (.u l1) := .conv ha0 hTaEq
            have hCtx' : CtxWf S Φ (.snoc Γ (.el a)) := .snoc hΓ (.el ha)
            obtain ⟨Tb, h3, h4⟩ := CheckOutcome.bind_ok h2
            obtain ⟨Tb', hwhb, h4⟩ := CheckOutcome.bind_ok h4
            obtain ⟨hb0, _⟩ := bidir_sound hSig fuel hCtx' b none (fun _ hE => nomatch hE) h3
            obtain ⟨hTbEq, _⟩ := whnfTy_sound hSig fuel (hb0.tyWf hSig) hwhb
            cases Tb' with
            | u l2 =>
                have hb : HasType S Φ (.snoc Γ (.el a)) b (.u l2) := .conv hb0 hTbEq
                exact finish_sound hSig fuel expected hExp (.cSigma ha hb) h4
            | _ => cases h4
        | _ => cases h2
    | .cPathP a a0 a1 =>
        simp only [bidir] at h
        obtain ⟨Ta, h1, h2⟩ := CheckOutcome.bind_ok h
        obtain ⟨Ta', hwh, h2⟩ := CheckOutcome.bind_ok h2
        obtain ⟨ha0, _⟩ := bidir_sound hSig fuel hΓ.dshift a none (fun _ hE => nomatch hE) h1
        obtain ⟨hTaEq, _⟩ := whnfTy_sound hSig fuel (ha0.tyWf hSig) hwh
        cases Ta' with
        | u l =>
            have ha : HasType S Φ.dshift Γ.dshift a (.u l) := .conv ha0 hTaEq
            obtain ⟨_, h3, h4⟩ := CheckOutcome.bind_ok h2
            obtain ⟨_, h5, h6⟩ := CheckOutcome.bind_ok h4
            obtain ⟨ha0', h0eq⟩ := bidir_sound hSig fuel hΓ a0 (some (.el (a.dsubst1 .zero)))
              (fun _ hE => by cases hE; exact .el (ha.dsubst1 .zero)) h3
            rw [h0eq _ rfl] at ha0'
            obtain ⟨ha1', h1eq⟩ := bidir_sound hSig fuel hΓ a1 (some (.el (a.dsubst1 .one)))
              (fun _ hE => by cases hE; exact .el (ha.dsubst1 .one)) h5
            rw [h1eq _ rfl] at ha1'
            exact finish_sound hSig fuel expected hExp (.cPathP ha ha0' ha1') h6
        | _ => cases h2
    | .cGlue φ t e b =>
        simp only [bidir] at h
        obtain ⟨Tb, h1, h2⟩ := CheckOutcome.bind_ok h
        obtain ⟨Tb', hwh, h2⟩ := CheckOutcome.bind_ok h2
        obtain ⟨hb0, _⟩ := bidir_sound hSig fuel hΓ b none (fun _ hE => nomatch hE) h1
        obtain ⟨hTbEq, _⟩ := whnfTy_sound hSig fuel (hb0.tyWf hSig) hwh
        cases Tb' with
        | u l =>
            have hb : HasType S Φ Γ b (.u l) := .conv hb0 hTbEq
            obtain ⟨_, h3, h4⟩ := CheckOutcome.bind_ok h2
            obtain ⟨_, h5, h6⟩ := CheckOutcome.bind_ok h4
            obtain ⟨ht, hteq⟩ := bidir_sound hSig fuel (hΓ.faceCons φ) t (some (.u l))
              (fun _ hE => by cases hE; exact .u l (hΓ.faceCons φ)) (mapMismatchToLevel_ok h3)
            rw [hteq _ rfl] at ht
            obtain ⟨he, heeq⟩ := bidir_sound hSig fuel (hΓ.faceCons φ) e (some (equivTy (.el t) (.el b)))
              (fun _ hE => by cases hE; exact equivTy_tyWf (.el ht) ((TyWf.el hb).faceCons φ)) h5
            rw [heeq _ rfl] at he
            exact finish_sound hSig fuel expected hExp (.cGlue ht hb he) h6
        | _ => cases h2
    | .lift a =>
        simp only [bidir] at h
        obtain ⟨Ta, h1, h2⟩ := CheckOutcome.bind_ok h
        obtain ⟨Ta', hwh, h2⟩ := CheckOutcome.bind_ok h2
        obtain ⟨ha0, _⟩ := bidir_sound hSig fuel hΓ a none (fun _ hE => nomatch hE) h1
        obtain ⟨hTaEq, _⟩ := whnfTy_sound hSig fuel (ha0.tyWf hSig) hwh
        cases Ta' with
        | u l =>
            exact finish_sound hSig fuel expected hExp (.lift (.conv ha0 hTaEq)) h2
        | _ => cases h2
    | .glueTm φ U e B t a =>
        simp only [bidir] at h
        obtain ⟨_, h1, h2⟩ := CheckOutcome.bind_ok h
        obtain ⟨_, h3, h4⟩ := CheckOutcome.bind_ok h2
        obtain ⟨_, h5, h6⟩ := CheckOutcome.bind_ok h4
        obtain ⟨_, h7, h8⟩ := CheckOutcome.bind_ok h6
        obtain ⟨_, h9, h10⟩ := CheckOutcome.bind_ok h8
        obtain ⟨ok, h11, h12⟩ := CheckOutcome.bind_ok h10
        cases ok
        · cases h12
        · have hU := checkTyWf_sound hSig fuel (hΓ.faceCons φ) U h1
          have hB := checkTyWf_sound hSig fuel hΓ B h3
          obtain ⟨he, heeq⟩ := bidir_sound hSig fuel (hΓ.faceCons φ) e (some (equivTy U B))
            (fun _ hE => by cases hE; exact equivTy_tyWf hU (hB.faceCons φ)) h5
          rw [heeq _ rfl] at he
          obtain ⟨ht, hteq⟩ := bidir_sound hSig fuel (hΓ.faceCons φ) t (some U)
            (fun _ hE => by cases hE; exact hU) h7
          rw [hteq _ rfl] at ht
          obtain ⟨ha, haeq⟩ := bidir_sound hSig fuel hΓ a (some B)
            (fun _ hE => by cases hE; exact hB) h9
          rw [haeq _ rfl] at ha
          have happ : HasType S (φ :: Φ) Γ (.app (.fst e) t) B := by
            have h0 := HasType.app (.fst he) ht
            rw [Ty.tsubst1_tshift] at h0; exact h0
          have hbd := convTm_sound hSig fuel happ (ha.faceCons φ) h11
          exact finish_sound hSig fuel expected hExp (.glueTm hU hB he ht ha hbd) h12
    | .unglue φ e B g =>
        simp only [bidir] at h
        obtain ⟨_, h1, h2⟩ := CheckOutcome.bind_ok h
        obtain ⟨Tg, h3, h4⟩ := CheckOutcome.bind_ok h2
        obtain ⟨Tg', hwh, h4⟩ := CheckOutcome.bind_ok h4
        have hB := checkTyWf_sound hSig fuel hΓ B h1
        obtain ⟨hg0, _⟩ := bidir_sound hSig fuel hΓ g none (fun _ hE => nomatch hE) h3
        obtain ⟨hTgEq, hTg'⟩ := whnfTy_sound hSig fuel (hg0.tyWf hSig) hwh
        have hg : HasType S Φ Γ g Tg' := .conv hg0 hTgEq
        cases hφDec : entailsDec d Φ φ with
        | true =>
            simp only [hφDec, ↓reduceIte] at h4
            obtain ⟨_, h5, h6⟩ := CheckOutcome.bind_ok h4
            obtain ⟨he, heeq⟩ := bidir_sound hSig fuel (hΓ.faceCons φ) e (some (equivTy Tg' B))
              (fun _ hE => by cases hE; exact equivTy_tyWf (hTg'.faceCons φ) (hB.faceCons φ)) h5
            rw [heeq _ rfl] at he
            have hFace : TyEq S Φ Γ (.glue φ Tg' e B) Tg' :=
              .glue_face (entailsDec_sound Φ φ hφDec) (hTg'.faceCons φ) hB he
            have hgGlue : HasType S Φ Γ g (.glue φ Tg' e B) := .conv hg hFace.sym
            exact finish_sound hSig fuel expected hExp (.unglue (hTg'.faceCons φ) hB he hgGlue) h6
        | false =>
            simp only [hφDec, Bool.false_eq_true, ↓reduceIte] at h4
            cases Tg' with
            | glue φ' U' e' B' =>
                cases hφEqDec : cofEqDec d Φ φ' φ with
                | false => simp only [hφEqDec, Bool.false_eq_true, ↓reduceIte] at h4; cases h4
                | true =>
                    simp only [hφEqDec, ↓reduceIte] at h4
                    obtain ⟨okB, hB_ok, h5⟩ := CheckOutcome.bind_ok h4
                    cases okB
                    · cases h5
                    · obtain ⟨_, h6, h7⟩ := CheckOutcome.bind_ok h5
                      obtain ⟨okE, hE_ok, h8⟩ := CheckOutcome.bind_ok h7
                      cases okE
                      · cases h8
                      · cases hTg' with
                        | glue hU' hB' he' =>
                            have hφ := cofEqDec_sound Φ φ' φ hφEqDec
                            have hBEq := convTy_sound hSig fuel hB' hB hB_ok
                            have hU'_φ := hU'.faceCut (faceEntails_cons_of_cofEq hφ)
                            obtain ⟨he_φ, heeq⟩ := bidir_sound hSig fuel (hΓ.faceCons φ) e (some (equivTy U' B))
                              (fun _ hE => by cases hE; exact equivTy_tyWf hU'_φ (hB.faceCons φ)) h6
                            rw [heeq _ rfl] at he_φ
                            have he_cut := he_φ.faceCut (faceEntails_cons_of_cofEq (CofEq.symm hφ))
                            have hEqTy := equivTy_cong hU' (hB'.faceCons φ') (.refl hU') (hBEq.faceCons φ')
                            have he_φ' : HasType S (φ' :: Φ) Γ e (equivTy U' B') := .conv he_cut hEqTy.sym
                            have heEq := convTm_sound hSig fuel he' he_φ' hE_ok
                            have hGlueEq : TyEq S Φ Γ (.glue φ' U' e' B') (.glue φ U' e B) :=
                              .glue_cong hφ (.refl hU') hBEq heEq
                            exact finish_sound hSig fuel expected hExp
                              (.unglue hU'_φ hB he_φ (.conv hg hGlueEq)) h8
            | _ => cases h4
    | .nil =>
        cases expected with
        | none => simp only [bidir] at h; cases h
        | some E =>
            simp only [bidir] at h
            obtain ⟨E', hwh, h1⟩ := CheckOutcome.bind_ok h
            obtain ⟨hEEq, hE'⟩ := whnfTy_sound hSig fuel (hExp E rfl) hwh
            cases E' with
            | list A =>
                cases h1
                cases hE' with
                | list hA =>
                    exact ⟨.conv (.nil hA) hEEq.sym, fun _ hE => by cases hE; rfl⟩
            | _ => cases h1
    | .cons hd tl =>
        cases expected with
        | none => simp only [bidir] at h; cases h
        | some E =>
            simp only [bidir] at h
            obtain ⟨E', hwh, h1⟩ := CheckOutcome.bind_ok h
            obtain ⟨hEEq, hE'⟩ := whnfTy_sound hSig fuel (hExp E rfl) hwh
            cases E' with
            | list A =>
                obtain ⟨_, h2, h3⟩ := CheckOutcome.bind_ok h1
                obtain ⟨_, h4, h5⟩ := CheckOutcome.map_ok h3
                subst h5
                cases hE' with
                | list hA =>
                    obtain ⟨hhd, hhdeq⟩ := bidir_sound hSig fuel hΓ hd (some A)
                      (fun _ hE => by cases hE; exact hA) h2
                    rw [hhdeq _ rfl] at hhd
                    obtain ⟨htl, htleq⟩ := bidir_sound hSig fuel hΓ tl (some (.list A))
                      (fun _ hE => by cases hE; exact .list hA) h4
                    rw [htleq _ rfl] at htl
                    exact ⟨.conv (.cons hhd htl) hEEq.sym, fun _ hE => by cases hE; rfl⟩
            | _ => cases h1
    | .listRec C z c xs =>
        simp only [bidir] at h
        obtain ⟨Txs, h1, h2⟩ := CheckOutcome.bind_ok h
        obtain ⟨Txs', hwh, h2⟩ := CheckOutcome.bind_ok h2
        obtain ⟨hxs0, _⟩ := bidir_sound hSig fuel hΓ xs none (fun _ hE => nomatch hE) h1
        obtain ⟨hTxsEq, hTxs'⟩ := whnfTy_sound hSig fuel (hxs0.tyWf hSig) hwh
        cases Txs' with
        | list A =>
            have hxs : HasType S Φ Γ xs (.list A) := .conv hxs0 hTxsEq
            cases hTxs' with
            | list hA =>
                obtain ⟨_, h3, h4⟩ := CheckOutcome.bind_ok h2
                obtain ⟨_, h5, h6⟩ := CheckOutcome.bind_ok h4
                obtain ⟨_, h7, h8⟩ := CheckOutcome.bind_ok h6
                have hC := checkTyWf_sound hSig fuel (.snoc hΓ (.list hA)) C h3
                obtain ⟨hz, hzeq⟩ := bidir_sound hSig fuel hΓ z (some (C.tsubst1 .nil))
                  (fun _ hE => by cases hE; exact hC.tsubst1 hΓ (.nil hA)) h5
                rw [hzeq _ rfl] at hz
                have hAs := hA.tshift hΓ hA
                have hΓ2 : CtxWf S Φ (.snoc (.snoc Γ A) (.list A.tshift)) := .snoc (.snoc hΓ hA) (.list hAs)
                have hCm : TyWf S Φ (.snoc (.snoc Γ A) (.list A.tshift)) (C.tren TRen.listMotive) :=
                  hC.tren hΓ2 (RenValid.listMotive Γ A)
                have hStepCtx : CtxWf S Φ (.snoc (.snoc (.snoc Γ A) (.list A.tshift)) (C.tren TRen.listMotive)) :=
                  .snoc hΓ2 hCm
                have hStepWf : TyWf S Φ (.snoc (.snoc (.snoc Γ A) (.list A.tshift)) (C.tren TRen.listMotive))
                    (C.tsubst TSub.listStep) :=
                  hC.tsubst hStepCtx (subValid_listStep hΓ hA hC)
                obtain ⟨hc, hceq⟩ := bidir_sound hSig fuel hStepCtx c (some (C.tsubst TSub.listStep))
                  (fun _ hE => by cases hE; exact hStepWf) h7
                rw [hceq _ rfl] at hc
                exact finish_sound hSig fuel expected hExp (.listRec hA hC hz hc hxs) h8
        | _ => cases h2
    | .cList a =>
        simp only [bidir] at h
        obtain ⟨Ta, h1, h2⟩ := CheckOutcome.bind_ok h
        obtain ⟨Ta', hwh, h2⟩ := CheckOutcome.bind_ok h2
        obtain ⟨ha0, _⟩ := bidir_sound hSig fuel hΓ a none (fun _ hE => nomatch hE) h1
        obtain ⟨hTaEq, _⟩ := whnfTy_sound hSig fuel (ha0.tyWf hSig) hwh
        cases Ta' with
        | u l =>
            exact finish_sound hSig fuel expected hExp (.cList (.conv ha0 hTaEq)) h2
        | _ => cases h2
    | .base =>
        simp only [bidir] at h
        exact finish_sound hSig fuel expected hExp (.base hΓ) h
    | .loop r =>
        simp only [bidir] at h
        exact finish_sound hSig fuel expected hExp (.loop r hΓ) h
    | .s1Rec C b l x =>
        simp only [bidir] at h
        obtain ⟨_, h1, h2⟩ := CheckOutcome.bind_ok h
        obtain ⟨_, h3, h4⟩ := CheckOutcome.bind_ok h2
        obtain ⟨_, h5, h6⟩ := CheckOutcome.bind_ok h4
        obtain ⟨ok0, h7, h8⟩ := CheckOutcome.bind_ok h6
        cases ok0 with
        | false => cases h8
        | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h8
            obtain ⟨ok1, h9, h10⟩ := CheckOutcome.bind_ok h8
            cases ok1 with
            | false => cases h10
            | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h10
                obtain ⟨_, h11, h12⟩ := CheckOutcome.bind_ok h10
                have hC := checkTyWf_sound hSig fuel (.snoc hΓ (.s1 hΓ)) C h1
                obtain ⟨hb, hbeq⟩ := bidir_sound hSig fuel hΓ b (some (C.tsubst1 .base))
                  (fun _ hE => by cases hE; exact hC.tsubst1 hΓ (.base hΓ)) h3
                rw [hbeq _ rfl] at hb
                obtain ⟨hl, hleq⟩ := bidir_sound hSig fuel hΓ.dshift l (some (C.dshift.tsubst1 (.loop (.var 0))))
                  (fun _ hE => by cases hE; exact hC.dshift.tsubst1 hΓ.dshift (.loop (.var 0) hΓ.dshift)) h5
                rw [hleq _ rfl] at hl
                have hl0_ty : HasType S Φ Γ (l.dsubst1 .zero) (C.tsubst1 .base) := by
                  have hh := hl.dsubst1 .zero
                  rw [Ty.dsubst1, Ty.tsubst1_dsubst, ← Ty.dsubst1, Ty.dsubst1_dshift] at hh
                  exact .conv hh (TyEq.tsubst1_cong hΓ hC (.loop .zero hΓ) (.loop_zero hΓ))
                have hl1_ty : HasType S Φ Γ (l.dsubst1 .one) (C.tsubst1 .base) := by
                  have hh := hl.dsubst1 .one
                  rw [Ty.dsubst1, Ty.tsubst1_dsubst, ← Ty.dsubst1, Ty.dsubst1_dshift] at hh
                  exact .conv hh (TyEq.tsubst1_cong hΓ hC (.loop .one hΓ) (.loop_one hΓ))
                have hl0 := convTm_sound hSig fuel hl0_ty hb h7
                have hl1 := convTm_sound hSig fuel hl1_ty hb h9
                obtain ⟨hx, hxeq⟩ := bidir_sound hSig fuel hΓ x (some .s1)
                  (fun _ hE => by cases hE; exact .s1 hΓ) h11
                rw [hxeq _ rfl] at hx
                exact finish_sound hSig fuel expected hExp (.s1Rec hC hb hl hl0 hl1 hx) h12
    | .cS1 l =>
        simp only [bidir] at h
        exact finish_sound hSig fuel expected hExp (.cS1 l hΓ) h
    | .north =>
        cases expected with
        | none => simp only [bidir] at h; cases h
        | some E =>
            simp only [bidir] at h
            obtain ⟨E', hwh, h1⟩ := CheckOutcome.bind_ok h
            obtain ⟨hEEq, hE'⟩ := whnfTy_sound hSig fuel (hExp E rfl) hwh
            cases E' with
            | susp A =>
                cases h1
                cases hE' with
                | susp hA =>
                    exact ⟨.conv (.north hA) hEEq.sym, fun _ hE => by cases hE; rfl⟩
            | _ => cases h1
    | .south =>
        cases expected with
        | none => simp only [bidir] at h; cases h
        | some E =>
            simp only [bidir] at h
            obtain ⟨E', hwh, h1⟩ := CheckOutcome.bind_ok h
            obtain ⟨hEEq, hE'⟩ := whnfTy_sound hSig fuel (hExp E rfl) hwh
            cases E' with
            | susp A =>
                cases h1
                cases hE' with
                | susp hA =>
                    exact ⟨.conv (.south hA) hEEq.sym, fun _ hE => by cases hE; rfl⟩
            | _ => cases h1
    | .merid a r =>
        cases expected with
        | none => simp only [bidir] at h; cases h
        | some E =>
            simp only [bidir] at h
            obtain ⟨E', hwh, h1⟩ := CheckOutcome.bind_ok h
            obtain ⟨hEEq, hE'⟩ := whnfTy_sound hSig fuel (hExp E rfl) hwh
            cases E' with
            | susp A =>
                obtain ⟨_, h2, h3⟩ := CheckOutcome.map_ok h1
                subst h3
                cases hE' with
                | susp hA =>
                    obtain ⟨ha, haeq⟩ := bidir_sound hSig fuel hΓ a (some A)
                      (fun _ hE => by cases hE; exact hA) h2
                    rw [haeq _ rfl] at ha
                    exact ⟨.conv (.merid r ha) hEEq.sym, fun _ hE => by cases hE; rfl⟩
            | _ => cases h1
    | .suspRec C nTerm sTerm m x =>
        simp only [bidir] at h
        obtain ⟨Tx, h1, h2⟩ := CheckOutcome.bind_ok h
        obtain ⟨Tx', hwh, h2⟩ := CheckOutcome.bind_ok h2
        obtain ⟨hx0, _⟩ := bidir_sound hSig fuel hΓ x none (fun _ hE => nomatch hE) h1
        obtain ⟨hTxEq, hTx'⟩ := whnfTy_sound hSig fuel (hx0.tyWf hSig) hwh
        cases Tx' with
        | susp A =>
            have hx : HasType S Φ Γ x (.susp A) := .conv hx0 hTxEq
            cases hTx' with
            | susp hA =>
                obtain ⟨_, h3, h4⟩ := CheckOutcome.bind_ok h2
                obtain ⟨_, h5, h6⟩ := CheckOutcome.bind_ok h4
                obtain ⟨_, h7, h8⟩ := CheckOutcome.bind_ok h6
                obtain ⟨_, h9, h10⟩ := CheckOutcome.bind_ok h8
                obtain ⟨ok0, h11, h12⟩ := CheckOutcome.bind_ok h10
                cases ok0 with
                | false => cases h12
                | true =>
                    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h12
                    obtain ⟨ok1, h13, h14⟩ := CheckOutcome.bind_ok h12
                    cases ok1 with
                    | false => cases h14
                    | true =>
                        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h14
                        have hC := checkTyWf_sound hSig fuel (.snoc hΓ (.susp hA)) C h3
                        obtain ⟨hn, hneq⟩ := bidir_sound hSig fuel hΓ nTerm (some (C.tsubst1 .north))
                          (fun _ hE => by cases hE; exact hC.tsubst1 hΓ (.north hA)) h5
                        rw [hneq _ rfl] at hn
                        obtain ⟨hs, hseq⟩ := bidir_sound hSig fuel hΓ sTerm (some (C.tsubst1 .south))
                          (fun _ hE => by cases hE; exact hC.tsubst1 hΓ (.south hA)) h7
                        rw [hseq _ rfl] at hs
                        have hMeridCtx : CtxWf S Φ.dshift (.snoc Γ.dshift A.dshift) := .snoc hΓ.dshift hA.dshift
                        have hMeridWf : TyWf S Φ.dshift (.snoc Γ.dshift A.dshift)
                            (C.dshift.tsubst TSub.suspMerid) :=
                          hC.dshift.tsubst hMeridCtx (subValid_suspMerid hΓ hA)
                        obtain ⟨hm, hmeq⟩ := bidir_sound hSig fuel hMeridCtx m
                          (some (C.dshift.tsubst TSub.suspMerid))
                          (fun _ hE => by cases hE; exact hMeridWf) h9
                        rw [hmeq _ rfl] at hm
                        have hΓA : CtxWf S Φ (.snoc Γ A) := .snoc hΓ hA
                        have hSubVal0 : SubValid S Φ (.snoc Γ A) (.snoc Γ (.susp A))
                            (TSub.replace0 (.merid (.var 0) .zero)) := by
                          intro idx
                          refine Fin.cases ?_ (fun j => ?_) idx
                          · change HasType S Φ (.snoc Γ A) (.merid (.var 0) .zero) ((Ty.susp A).tshift.tsubst _)
                            have hty : (Ty.susp A).tshift.tsubst (TSub.replace0 (.merid (.var 0) .zero)) = .susp A.tshift := by
                              rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift (.susp A)
                            rw [hty]; exact .merid .zero (.var hΓA 0)
                          · change HasType S Φ (.snoc Γ A) (.var j.succ) ((Γ.lookup j).tshift.tsubst _)
                            have hty : (Γ.lookup j).tshift.tsubst (TSub.replace0 (.merid (.var 0) .zero)) = (Γ.lookup j).tshift := by
                              rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift (Γ.lookup j)
                            rw [hty]; exact .var hΓA j.succ
                        have hSubEq0 : SubEq S Φ (.snoc Γ A) (.snoc Γ (.susp A))
                            (TSub.replace0 (.merid (.var 0) .zero)) (TSub.replace0 .north) := by
                          intro idx
                          refine Fin.cases ?_ (fun j => ?_) idx
                          · change TmEq S Φ (.snoc Γ A) (.merid (.var 0) .zero) .north ((Ty.susp A).tshift.tsubst _)
                            have hty : (Ty.susp A).tshift.tsubst (TSub.replace0 (.merid (.var 0) .zero)) = .susp A.tshift := by
                              rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift (.susp A)
                            rw [hty]; exact .merid_zero (.var hΓA 0)
                          · change TmEq S Φ (.snoc Γ A) (.var j.succ) (.var j.succ) ((Γ.lookup j).tshift.tsubst _)
                            have hty : (Γ.lookup j).tshift.tsubst (TSub.replace0 (.merid (.var 0) .zero)) = (Γ.lookup j).tshift := by
                              rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift (Γ.lookup j)
                            rw [hty]; exact .refl (.var hΓA j.succ)
                        have hSubVal1 : SubValid S Φ (.snoc Γ A) (.snoc Γ (.susp A))
                            (TSub.replace0 (.merid (.var 0) .one)) := by
                          intro idx
                          refine Fin.cases ?_ (fun j => ?_) idx
                          · change HasType S Φ (.snoc Γ A) (.merid (.var 0) .one) ((Ty.susp A).tshift.tsubst _)
                            have hty : (Ty.susp A).tshift.tsubst (TSub.replace0 (.merid (.var 0) .one)) = .susp A.tshift := by
                              rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift (.susp A)
                            rw [hty]; exact .merid .one (.var hΓA 0)
                          · change HasType S Φ (.snoc Γ A) (.var j.succ) ((Γ.lookup j).tshift.tsubst _)
                            have hty : (Γ.lookup j).tshift.tsubst (TSub.replace0 (.merid (.var 0) .one)) = (Γ.lookup j).tshift := by
                              rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift (Γ.lookup j)
                            rw [hty]; exact .var hΓA j.succ
                        have hSubEq1 : SubEq S Φ (.snoc Γ A) (.snoc Γ (.susp A))
                            (TSub.replace0 (.merid (.var 0) .one)) (TSub.replace0 .south) := by
                          intro idx
                          refine Fin.cases ?_ (fun j => ?_) idx
                          · change TmEq S Φ (.snoc Γ A) (.merid (.var 0) .one) .south ((Ty.susp A).tshift.tsubst _)
                            have hty : (Ty.susp A).tshift.tsubst (TSub.replace0 (.merid (.var 0) .one)) = .susp A.tshift := by
                              rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift (.susp A)
                            rw [hty]; exact .merid_one (.var hΓA 0)
                          · change TmEq S Φ (.snoc Γ A) (.var j.succ) (.var j.succ) ((Γ.lookup j).tshift.tsubst _)
                            have hty : (Γ.lookup j).tshift.tsubst (TSub.replace0 (.merid (.var 0) .one)) = (Γ.lookup j).tshift := by
                              rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift (Γ.lookup j)
                            rw [hty]; exact .refl (.var hΓA j.succ)
                        have hm0_ty : HasType S Φ (.snoc Γ A) (m.dsubst1 .zero) (C.tsubst1 .north).tshift := by
                          have hh : HasType S Φ (.snoc Γ A) (m.dsubst1 .zero)
                              ((C.dshift.tsubst TSub.suspMerid).dsubst1 .zero) := hm.dsubst1 .zero
                          rw [Ty.suspMerid_dsubst1_eq] at hh
                          have hty : TyEq S Φ (.snoc Γ A) (C.tsubst (TSub.replace0 (.merid (.var 0) .zero)))
                              (C.tsubst1 .north).tshift := by
                            rw [Ty.tshift_tsubst1_closed_tm]; exact hC.tsubst_cong hΓA hSubVal0 hSubEq0
                          exact .conv hh hty
                        have hm1_ty : HasType S Φ (.snoc Γ A) (m.dsubst1 .one) (C.tsubst1 .south).tshift := by
                          have hh : HasType S Φ (.snoc Γ A) (m.dsubst1 .one)
                              ((C.dshift.tsubst TSub.suspMerid).dsubst1 .one) := hm.dsubst1 .one
                          rw [Ty.suspMerid_dsubst1_eq] at hh
                          have hty : TyEq S Φ (.snoc Γ A) (C.tsubst (TSub.replace0 (.merid (.var 0) .one)))
                              (C.tsubst1 .south).tshift := by
                            rw [Ty.tshift_tsubst1_closed_tm]; exact hC.tsubst_cong hΓA hSubVal1 hSubEq1
                          exact .conv hh hty
                        have hm0 := convTm_sound hSig fuel hm0_ty (hn.tshift hΓ hA) h11
                        have hm1 := convTm_sound hSig fuel hm1_ty (hs.tshift hΓ hA) h13
                        exact finish_sound hSig fuel expected hExp (.suspRec hA hC hn hs hm hm0 hm1 hx) h14
        | _ => cases h2
    | .coeSusp A r r' b =>
        simp only [bidir] at h
        obtain ⟨_, h1, h2⟩ := CheckOutcome.bind_ok h
        obtain ⟨_, h3, h4⟩ := CheckOutcome.bind_ok h2
        have hA := checkTyWf_sound hSig fuel hΓ.dshift A h1
        obtain ⟨hb, hbeq⟩ := bidir_sound hSig fuel hΓ b (some (.susp (A.dsubst1 r)))
          (fun _ hE => by cases hE; exact .susp (hA.dsubst1 r)) h3
        rw [hbeq _ rfl] at hb
        exact finish_sound hSig fuel expected hExp (.coeSusp hA hb) h4
    | .cSusp a =>
        simp only [bidir] at h
        obtain ⟨Ta, h1, h2⟩ := CheckOutcome.bind_ok h
        obtain ⟨Ta', hwh, h2⟩ := CheckOutcome.bind_ok h2
        obtain ⟨ha0, _⟩ := bidir_sound hSig fuel hΓ a none (fun _ hE => nomatch hE) h1
        obtain ⟨hTaEq, _⟩ := whnfTy_sound hSig fuel (ha0.tyWf hSig) hwh
        cases Ta' with
        | u l =>
            exact finish_sound hSig fuel expected hExp (.cSusp (.conv ha0 hTaEq)) h2
        | _ => cases h2
    | .inTrunc a =>
        cases expected with
        | none => simp only [bidir] at h; cases h
        | some E =>
            simp only [bidir] at h
            obtain ⟨E', hwh, h1⟩ := CheckOutcome.bind_ok h
            obtain ⟨hEEq, hE'⟩ := whnfTy_sound hSig fuel (hExp E rfl) hwh
            cases E' with
            | trunc A =>
                obtain ⟨_, h2, h3⟩ := CheckOutcome.map_ok h1
                subst h3
                cases hE' with
                | trunc hA =>
                    obtain ⟨ha, haeq⟩ := bidir_sound hSig fuel hΓ a (some A)
                      (fun _ hE => by cases hE; exact hA) h2
                    rw [haeq _ rfl] at ha
                    exact ⟨.conv (.inTrunc ha) hEEq.sym, fun _ hE => by cases hE; rfl⟩
            | _ => cases h1
    | .squash x y r =>
        cases expected with
        | none => simp only [bidir] at h; cases h
        | some E =>
            simp only [bidir] at h
            obtain ⟨E', hwh, h1⟩ := CheckOutcome.bind_ok h
            obtain ⟨hEEq, hE'⟩ := whnfTy_sound hSig fuel (hExp E rfl) hwh
            cases E' with
            | trunc A =>
                obtain ⟨_, h2, h3⟩ := CheckOutcome.bind_ok h1
                obtain ⟨_, h4, h5⟩ := CheckOutcome.map_ok h3
                subst h5
                cases hE' with
                | trunc hA =>
                    obtain ⟨hx, hxeq⟩ := bidir_sound hSig fuel hΓ x (some (.trunc A))
                      (fun _ hE => by cases hE; exact .trunc hA) h2
                    rw [hxeq _ rfl] at hx
                    obtain ⟨hy, hyeq⟩ := bidir_sound hSig fuel hΓ y (some (.trunc A))
                      (fun _ hE => by cases hE; exact .trunc hA) h4
                    rw [hyeq _ rfl] at hy
                    exact ⟨.conv (.squash r hx hy) hEEq.sym, fun _ hE => by cases hE; rfl⟩
            | _ => cases h1
    | .truncRec C f sq x =>
        simp only [bidir] at h
        obtain ⟨Tx, h1, h2⟩ := CheckOutcome.bind_ok h
        obtain ⟨Tx', hwh, h2⟩ := CheckOutcome.bind_ok h2
        obtain ⟨hx0, _⟩ := bidir_sound hSig fuel hΓ x none (fun _ hE => nomatch hE) h1
        obtain ⟨hTxEq, hTx'⟩ := whnfTy_sound hSig fuel (hx0.tyWf hSig) hwh
        cases Tx' with
        | trunc A =>
            have hx : HasType S Φ Γ x (.trunc A) := .conv hx0 hTxEq
            cases hTx' with
            | trunc hA =>
                obtain ⟨_, h3, h4⟩ := CheckOutcome.bind_ok h2
                obtain ⟨_, h5, h6⟩ := CheckOutcome.bind_ok h4
                obtain ⟨_, h7, h8⟩ := CheckOutcome.bind_ok h6
                have hC := checkTyWf_sound hSig fuel (.snoc hΓ (.trunc hA)) C h3
                have hInCtx : CtxWf S Φ (.snoc Γ A) := .snoc hΓ hA
                have hInWf : TyWf S Φ (.snoc Γ A) (C.tsubst TSub.inTruncSub) :=
                  hC.tsubst hInCtx (subValid_inTruncSub hΓ hA)
                obtain ⟨hf, hfeq⟩ := bidir_sound hSig fuel hInCtx f
                  (some (C.tsubst TSub.inTruncSub))
                  (fun _ hE => by cases hE; exact hInWf) h5
                rw [hfeq _ rfl] at hf
                have hSqWf : TyWf S Φ Γ (truncSqTy A C) :=
                  ((truncSqTy_tyEq hA (.refl hA) hC (.refl hC)).tyWfs hSig).1
                obtain ⟨hsq, hsqeq⟩ := bidir_sound hSig fuel hΓ sq (some (truncSqTy A C))
                  (fun _ hE => by cases hE; exact hSqWf) h7
                rw [hsqeq _ rfl] at hsq
                exact finish_sound hSig fuel expected hExp (.truncRec hA hC hf hsq hx) h8
        | _ => cases h2
    | .coeTrunc A r r' b =>
        simp only [bidir] at h
        obtain ⟨_, h1, h2⟩ := CheckOutcome.bind_ok h
        obtain ⟨_, h3, h4⟩ := CheckOutcome.bind_ok h2
        have hA := checkTyWf_sound hSig fuel hΓ.dshift A h1
        obtain ⟨hb, hbeq⟩ := bidir_sound hSig fuel hΓ b (some (.trunc (A.dsubst1 r)))
          (fun _ hE => by cases hE; exact .trunc (hA.dsubst1 r)) h3
        rw [hbeq _ rfl] at hb
        exact finish_sound hSig fuel expected hExp (.coeTrunc hA hb) h4
    | .cTrunc a =>
        simp only [bidir] at h
        obtain ⟨Ta, h1, h2⟩ := CheckOutcome.bind_ok h
        obtain ⟨Ta', hwh, h2⟩ := CheckOutcome.bind_ok h2
        obtain ⟨ha0, _⟩ := bidir_sound hSig fuel hΓ a none (fun _ hE => nomatch hE) h1
        obtain ⟨hTaEq, _⟩ := whnfTy_sound hSig fuel (ha0.tyWf hSig) hwh
        cases Ta' with
        | u l =>
            exact finish_sound hSig fuel expected hExp (.cTrunc (.conv ha0 hTaEq)) h2
        | _ => cases h2
end

theorem inferType_sound {S : Sig} (hSig : SigWf S) (fuel : Nat) {d n : Nat}
    {Φ : FaceCtx d} {Γ : Ctx d n} (hΓ : CtxWf S Φ Γ) {t : Tm d n} {T : Ty d n}
    (h : inferType fuel S Φ Γ t = .ok T) : HasType S Φ Γ t T :=
  (bidir_sound hSig fuel hΓ t none (fun _ hE => nomatch hE) h).1

theorem checkType_sound {S : Sig} (hSig : SigWf S) (fuel : Nat) {d n : Nat}
    {Φ : FaceCtx d} {Γ : Ctx d n} (hΓ : CtxWf S Φ Γ) {t : Tm d n} {A : Ty d n}
    (hA : TyWf S Φ Γ A) (h : checkType fuel S Φ Γ t A = .ok ()) : HasType S Φ Γ t A := by
  obtain ⟨T, h1, _⟩ := CheckOutcome.map_ok h
  obtain ⟨ht, heq⟩ := bidir_sound hSig fuel hΓ t (some A) (fun _ hE => by cases hE; exact hA) h1
  rw [heq A rfl] at ht
  exact ht

theorem checkDecl_sound {S : Sig} (hSig : SigWf S) (fuel : Nat) (d : Decl)
    (h : checkDecl fuel S d = .ok ()) : SigWf (S.snoc d) := by
  simp only [checkDecl] at h
  cases hsc : d.lvlScoped with
  | false => simp only [hsc, Bool.not_false, ↓reduceIte] at h; cases h
  | true =>
      simp only [hsc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨_, h1, h2⟩ := CheckOutcome.bind_ok h
      have hTy := checkTyWf_sound hSig fuel .nil d.ty h1
      cases d with
      | mk ty kind u =>
          cases kind with
          | defDecl body =>
              simp only [Decl.lvlScoped, Bool.and_eq_true] at hsc
              exact .defDecl hSig hsc.1 hsc.2 hTy (checkType_sound hSig fuel .nil hTy h2)
          | opaqueDecl body =>
              simp only [Decl.lvlScoped, Bool.and_eq_true] at hsc
              exact .opaqueDecl hSig hsc.1 hsc.2 hTy (checkType_sound hSig fuel .nil hTy h2)
          | axiomDecl =>
              simp only [Decl.lvlScoped, Bool.and_true] at hsc
              exact .axiomDecl hSig hsc hTy

theorem checkSig_sound (fuel : Nat) : ∀ {S : Sig}, checkSig fuel S = .ok () → SigWf S
  | .nil, _ => .nil
  | .snoc S d, h => by
      simp only [checkSig] at h
      obtain ⟨_, h1, h2⟩ := CheckOutcome.bind_ok h
      exact checkDecl_sound (checkSig_sound fuel h1) fuel d h2

end Feijoa.Kernel
