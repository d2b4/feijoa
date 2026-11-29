import Feijoa.Kernel.Conv.Sound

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

private theorem subValid_quotInSub {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {R : Ty d (n + 2)} (hΓ : CtxWf S Φ Γ) (hA : TyWf S Φ Γ A)
    (hR : TyWf S Φ (.snoc (.snoc Γ A) A.tshift) R) :
    SubValid S Φ (.snoc Γ A) (.snoc Γ (.quot A R)) TSub.quotInSub := by
  have hCtx : CtxWf S Φ (.snoc Γ A) := .snoc hΓ hA
  intro x
  refine Fin.cases ?_ (fun j => ?_) x
  · change HasType S Φ (.snoc Γ A)
      (.quotIn (.var 0)) ((Ty.quot A R).tshift.tsubst TSub.quotInSub)
    have hrep : (Ty.quot A R).tshift.tsubst TSub.quotInSub = (Ty.quot A R).tshift := by
      simp only [Ty.tshift, Ty.tsubst_tren]
      exact Ty.tsubst_ofRen TRen.shift (.quot A R)
    rw [hrep]
    obtain ⟨hAs, hRs⟩ := (TyWf.tshift hΓ hA (.quot hA hR)).inv_quot
    exact .quotIn hAs hRs (.var hCtx 0)
  · change HasType S Φ (.snoc Γ A)
      (.var j.succ) ((Γ.lookup j).tshift.tsubst TSub.quotInSub)
    have hrep : (Γ.lookup j).tshift.tsubst TSub.quotInSub = (Γ.lookup j).tshift := by
      simp only [Ty.tshift, Ty.tsubst_tren]
      exact Ty.tsubst_ofRen TRen.shift _
    rw [hrep]
    exact .var hCtx j.succ

/-! ## Structurally Recursive Bidirectional Checker (`checkTyWf`, `bidir`) -/

/-- Guard a checking-only rule against `expected : Option (Ty d n)`, returning
    `.error .cannotInfer` when no expected type is provided. -/
def withExpected {d n : Nat} (expected : Option (Ty d n))
    (k : Ty d n → CheckOutcome (Ty d n)) : CheckOutcome (Ty d n) :=
  match expected with
  | some E => k E
  | none => .error .cannotInfer

/-- Dispatch `.lam` between synthesis (`none`) and checking (`some E`) without
    splitting `bidir`'s top-level structural matcher on `Option`. -/
def withLamExpected {d n : Nat} (expected : Option (Ty d n))
    (kNone : CheckOutcome (Ty d n))
    (kSome : Ty d n → CheckOutcome (Ty d n)) : CheckOutcome (Ty d n) :=
  match expected with
  | none => kNone
  | some E => kSome E

/-- Type-checker step function for `TyWf` parameterized by recursive callbacks. -/
def checkTyWfStep
    (recTy : ∀ {d n : Nat}, FaceCtx d → Ctx d n → Ty d n → CheckOutcome Unit)
    (recTm : ∀ {d n : Nat}, FaceCtx d → Ctx d n → Tm d n → Option (Ty d n) → CheckOutcome (Ty d n))
    (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (A : Ty d n) : CheckOutcome Unit :=
  match A with
  | .empty | .unit | .bool | .nat => .ok ()
  | .sum A B =>
      (recTy Φ Γ A).bind fun _ =>
      recTy Φ Γ B
  | .pi A B =>
      (recTy Φ Γ A).bind fun _ =>
      recTy Φ (.snoc Γ A) B
  | .sigma A B =>
      (recTy Φ Γ A).bind fun _ =>
      recTy Φ (.snoc Γ A) B
  | .pathP A a0 a1 =>
      (recTy Φ.dshift Γ.dshiftFast A).bind fun _ =>
      (recTm Φ Γ a0 (some (A.dsubst1Fast .zero))).bind fun _ =>
      (recTm Φ Γ a1 (some (A.dsubst1Fast .one))).map fun _ => ()
  | .u _ => .ok ()
  | .el a =>
      (recTm Φ Γ a none).bind fun Ta =>
      (whnfTy fuel S Φ Γ Ta).bind fun
        | .u _ => .ok ()
        | _ => .error .notUniverse
  | .glue φ T e B =>
      (recTy (φ :: Φ) Γ T).bind fun _ =>
      (recTy Φ Γ B).bind fun _ =>
      (recTm (φ :: Φ) Γ e (some (equivTy T B))).map fun _ => ()
  | .list A => recTy Φ Γ A
  | .s1 => .ok ()
  | .susp A => recTy Φ Γ A
  | .trunc A => recTy Φ Γ A
  | .id A a0 a1 =>
      (recTy Φ Γ A).bind fun _ =>
      (recTm Φ Γ a0 (some A)).bind fun _ =>
      (recTm Φ Γ a1 (some A)).map fun _ => ()
  | .quot A R =>
      (recTy Φ Γ A).bind fun _ =>
      recTy Φ (.snoc (.snoc Γ A) A.tshiftFast) R
  | .pushout A B C f g =>
      (recTy Φ Γ A).bind fun _ =>
      (recTy Φ Γ B).bind fun _ =>
      (recTy Φ Γ C).bind fun _ =>
      (recTm Φ Γ f (some (.pi C A.tshiftFast))).bind fun _ =>
      (recTm Φ Γ g (some (.pi C B.tshiftFast))).map fun _ => ()

/-- Single-pass bidirectional typing step function parameterized by recursive callbacks.
    When `expected = some E` and `bidirStep` returns `.ok T`, `T = E`. -/
def bidirStep
    (recTy : ∀ {d n : Nat}, FaceCtx d → Ctx d n → Ty d n → CheckOutcome Unit)
    (recTm : ∀ {d n : Nat}, FaceCtx d → Ctx d n → Tm d n → Option (Ty d n) → CheckOutcome (Ty d n))
    (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (t : Tm d n) (expected : Option (Ty d n)) : CheckOutcome (Ty d n) :=
  match t with
  | .var x =>
      finish fuel S Φ Γ expected (Γ.lookupFast x)
  | .const c ls =>
      match S.lookup c with
      | some decl =>
          if ls.length = decl.levelParams then
            finish fuel S Φ Γ expected (decl.ty.lsubst ls).closedShiftFast
          else
            .error .levelArityMismatch
      | none => .error (.unknownConst c)
  | .emptyRec C t =>
      (recTy Φ (.snoc Γ .empty) C).bind fun _ =>
      (recTm Φ Γ t (some .empty)).bind fun _ =>
      finish fuel S Φ Γ expected (C.tsubst1Fast t)
  | .tt =>
      finish fuel S Φ Γ expected .unit
  | .true =>
      finish fuel S Φ Γ expected .bool
  | .false =>
      finish fuel S Φ Γ expected .bool
  | .boolRec C t u0 u1 =>
      (recTy Φ (.snoc Γ .bool) C).bind fun _ =>
      (recTm Φ Γ t (some .bool)).bind fun _ =>
      (recTm Φ Γ u0 (some (C.tsubst1Fast .true))).bind fun _ =>
      (recTm Φ Γ u1 (some (C.tsubst1Fast .false))).bind fun _ =>
      finish fuel S Φ Γ expected (C.tsubst1Fast t)
  | .zero =>
      finish fuel S Φ Γ expected .nat
  | .natLit _ =>
      finish fuel S Φ Γ expected .nat
  | .succ t =>
      (recTm Φ Γ t (some .nat)).bind fun _ =>
      finish fuel S Φ Γ expected .nat
  | .natRec C z s t =>
      (recTy Φ (.snoc Γ .nat) C).bind fun _ =>
      (recTm Φ Γ z (some (C.tsubst1Fast .zero))).bind fun _ =>
      (recTm Φ (.snoc (.snoc Γ .nat) C) s (some (C.tsubstFast .natStep))).bind fun _ =>
      (recTm Φ Γ t (some .nat)).bind fun _ =>
      finish fuel S Φ Γ expected (C.tsubst1Fast t)
  | .inl t =>
      withExpected expected fun E =>
        (whnfTy fuel S Φ Γ E).bind fun
          | .sum A _ => (recTm Φ Γ t (some A)).map fun _ => E
          | _ => .error .notSum
  | .inr u =>
      withExpected expected fun E =>
        (whnfTy fuel S Φ Γ E).bind fun
          | .sum _ B => (recTm Φ Γ u (some B)).map fun _ => E
          | _ => .error .notSum
  | .sumRec C u v t =>
      (recTm Φ Γ t none).bind fun Tt =>
      (whnfTy fuel S Φ Γ Tt).bind fun
        | .sum A B =>
            (recTy Φ (.snoc Γ (.sum A B)) C).bind fun _ =>
            (recTm Φ (.snoc Γ A) u (some (C.tsubstFast .inlSub))).bind fun _ =>
            (recTm Φ (.snoc Γ B) v (some (C.tsubstFast .inrSub))).bind fun _ =>
            finish fuel S Φ Γ expected (C.tsubst1Fast t)
        | _ => .error .notSum
  | .lam A t =>
      withLamExpected expected
        ((recTy Φ Γ A).bind fun _ =>
         (recTm Φ (.snoc Γ A) t none).map fun B => .pi A B)
        (fun E =>
          (whnfTy fuel S Φ Γ E).bind fun
            | .pi A' B' =>
                (recTy Φ Γ A).bind fun _ =>
                (convTy fuel S Φ Γ A A').bind fun eq =>
                  if eq then
                    (recTm Φ (.snoc Γ A) t (some B')).map fun _ => E
                  else
                    .error .typeMismatch
            | _ => .error .notPi)
  | .app f u =>
      (recTm Φ Γ f none).bind fun Tf =>
      (whnfTy fuel S Φ Γ Tf).bind fun
        | .pi A B =>
            (recTm Φ Γ u (some A)).bind fun _ =>
            finish fuel S Φ Γ expected (B.tsubst1Fast u)
        | _ => .error .notPi
  | .pair t u =>
      withExpected expected fun E =>
        (whnfTy fuel S Φ Γ E).bind fun
          | .sigma A B =>
              (recTm Φ Γ t (some A)).bind fun _ =>
              (recTm Φ Γ u (some (B.tsubst1Fast t))).map fun _ => E
          | _ => .error .notSigma
  | .fst p =>
      (recTm Φ Γ p none).bind fun Tp =>
      (whnfTy fuel S Φ Γ Tp).bind fun
        | .sigma A _ => finish fuel S Φ Γ expected A
        | _ => .error .notSigma
  | .snd p =>
      (recTm Φ Γ p none).bind fun Tp =>
      (whnfTy fuel S Φ Γ Tp).bind fun
        | .sigma _ B => finish fuel S Φ Γ expected (B.tsubst1Fast (.fst p))
        | _ => .error .notSigma
  | .plam t =>
      withExpected expected fun E =>
        (whnfTy fuel S Φ Γ E).bind fun
          | .pathP A a0 a1 =>
              (recTm Φ.dshift Γ.dshiftFast t (some A)).bind fun _ =>
              (convTm fuel S Φ Γ (t.dsubst1Fast .zero) a0 (A.dsubst1Fast .zero)).bind fun ok0 =>
                if ok0 then
                  (convTm fuel S Φ Γ (t.dsubst1Fast .one) a1 (A.dsubst1Fast .one)).bind fun ok1 =>
                    if ok1 then
                      .ok E
                    else
                      .error .rightBoundaryMismatch
                else
                  .error .leftBoundaryMismatch
          | _ => .error .notPathP
  | .papp p r =>
      (recTm Φ Γ p none).bind fun Tp =>
      (whnfTy fuel S Φ Γ Tp).bind fun
        | .pathP A _ _ => finish fuel S Φ Γ expected (A.dsubst1Fast r)
        | _ => .error .notPathP
  | .abort =>
      withExpected expected fun E =>
        if entailsDec d Φ .cbot then .ok E else .error .notInconsistent
  | .split φ t ψ u =>
      withExpected expected fun E =>
        if entailsDec d Φ (.cor φ ψ) then
          (recTm (φ :: Φ) Γ t (some E)).bind fun _ =>
          (recTm (ψ :: Φ) Γ u (some E)).bind fun _ =>
          (convTm fuel S (φ :: ψ :: Φ) Γ t u E).bind fun ok =>
            if ok then .ok E else .error .badOverlap
        else
          .error .coverNotEntailed
  | .com A r r' φ t b =>
      (recTy Φ.dshift Γ.dshiftFast A).bind fun _ =>
      (recTm (φ.dshift :: Φ.dshift) Γ.dshiftFast t (some A)).bind fun _ =>
      (recTm Φ Γ b (some (A.dsubst1Fast r))).bind fun _ =>
      (convTm fuel S (φ :: Φ) Γ (t.dsubst1Fast r) b (A.dsubst1Fast r)).bind fun ok =>
        if ok then
          finish fuel S Φ Γ expected (A.dsubst1Fast r')
        else
          .error .badCap
  | .fhcom A r _ φ t b =>
      if A.hasFhcom then
        (recTy Φ Γ A).bind fun _ =>
        (recTm (φ.dshift :: Φ.dshift) Γ.dshiftFast t (some A.dshiftFast)).bind fun _ =>
        (recTm Φ Γ b (some A)).bind fun _ =>
        (convTm fuel S (φ :: Φ) Γ (t.dsubst1Fast r) b A).bind fun ok =>
          if ok then
            finish fuel S Φ Γ expected A
          else
            .error .badCap
      else
        .error .notDiscreteType
  | .ann t A =>
      (recTy Φ Γ A).bind fun _ =>
      (recTm Φ Γ t (some A)).bind fun _ =>
      finish fuel S Φ Γ expected A
  | .cEmpty l =>
      finish fuel S Φ Γ expected (.u l)
  | .cUnit l =>
      finish fuel S Φ Γ expected (.u l)
  | .cBool l =>
      finish fuel S Φ Γ expected (.u l)
  | .cNat l =>
      finish fuel S Φ Γ expected (.u l)
  | .cU l j =>
      if Lvl.ltDec j l then
        finish fuel S Φ Γ expected (.u l)
      else
        .error .invalidUniverseLevel
  | .cSum a b =>
      (recTm Φ Γ a none).bind fun Ta =>
      (whnfTy fuel S Φ Γ Ta).bind fun
        | .u l1 =>
            (recTm Φ Γ b none).bind fun Tb =>
            (whnfTy fuel S Φ Γ Tb).bind fun
              | .u l2 => finish fuel S Φ Γ expected (.u (.lmax l1 l2))
              | _ => .error .notUniverse
        | _ => .error .notUniverse
  | .cPi a b =>
      (recTm Φ Γ a none).bind fun Ta =>
      (whnfTy fuel S Φ Γ Ta).bind fun
        | .u l1 =>
            (recTm Φ (.snoc Γ (.el a)) b none).bind fun Tb =>
            (whnfTy fuel S Φ (.snoc Γ (.el a)) Tb).bind fun
              | .u l2 => finish fuel S Φ Γ expected (.u (.lmax l1 l2))
              | _ => .error .notUniverse
        | _ => .error .notUniverse
  | .cSigma a b =>
      (recTm Φ Γ a none).bind fun Ta =>
      (whnfTy fuel S Φ Γ Ta).bind fun
        | .u l1 =>
            (recTm Φ (.snoc Γ (.el a)) b none).bind fun Tb =>
            (whnfTy fuel S Φ (.snoc Γ (.el a)) Tb).bind fun
              | .u l2 => finish fuel S Φ Γ expected (.u (.lmax l1 l2))
              | _ => .error .notUniverse
        | _ => .error .notUniverse
  | .cPathP a a0 a1 =>
      (recTm Φ.dshift Γ.dshiftFast a none).bind fun Ta =>
      (whnfTy fuel S Φ.dshift Γ.dshiftFast Ta).bind fun
        | .u l =>
            (recTm Φ Γ a0 (some (.el (a.dsubst1Fast .zero)))).bind fun _ =>
            (recTm Φ Γ a1 (some (.el (a.dsubst1Fast .one)))).bind fun _ =>
            finish fuel S Φ Γ expected (.u l)
        | _ => .error .notUniverse
  | .cGlue φ t e b =>
      (recTm Φ Γ b none).bind fun Tb =>
      (whnfTy fuel S Φ Γ Tb).bind fun
        | .u l =>
            (mapMismatchToLevel (recTm (φ :: Φ) Γ t (some (.u l)))).bind fun _ =>
            (recTm (φ :: Φ) Γ e (some (equivTy (.el t) (.el b)))).bind fun _ =>
            finish fuel S Φ Γ expected (.u l)
        | _ => .error .notUniverse
  | .lift a =>
      (recTm Φ Γ a none).bind fun Ta =>
      (whnfTy fuel S Φ Γ Ta).bind fun
        | .u l => finish fuel S Φ Γ expected (.u (.succ l))
        | _ => .error .notUniverse
  | .glueTm φ U e B t a =>
      (recTy (φ :: Φ) Γ U).bind fun _ =>
      (recTy Φ Γ B).bind fun _ =>
      (recTm (φ :: Φ) Γ e (some (equivTy U B))).bind fun _ =>
      (recTm (φ :: Φ) Γ t (some U)).bind fun _ =>
      (recTm Φ Γ a (some B)).bind fun _ =>
      (convTm fuel S (φ :: Φ) Γ (.app (.fst e) t) a B).bind fun ok =>
        if ok then
          finish fuel S Φ Γ expected (.glue φ U e B)
        else
          .error .badGlueBoundary
  | .unglue φ e B g =>
      (recTy Φ Γ B).bind fun _ =>
      (recTm Φ Γ g none).bind fun Tg =>
      (whnfTy fuel S Φ Γ Tg).bind fun Tg' =>
        if entailsDec d Φ φ then
          (recTm (φ :: Φ) Γ e (some (equivTy Tg' B))).bind fun _ =>
          finish fuel S Φ Γ expected B
        else
          match Tg' with
          | .glue φ' U' e' B' =>
              if cofEqDec d Φ φ' φ then
                (convTy fuel S Φ Γ B' B).bind fun okB =>
                  if okB then
                    (recTm (φ :: Φ) Γ e (some (equivTy U' B))).bind fun _ =>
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
  | .nil =>
      withExpected expected fun E =>
        (whnfTy fuel S Φ Γ E).bind fun
          | .list _ => .ok E
          | _ => .error .notList
  | .cons hd tl =>
      withExpected expected fun E =>
        (whnfTy fuel S Φ Γ E).bind fun
          | .list A =>
              (recTm Φ Γ hd (some A)).bind fun _ =>
              (recTm Φ Γ tl (some (.list A))).map fun _ => E
          | _ => .error .notList
  | .listRec C z c xs =>
      (recTm Φ Γ xs none).bind fun Txs =>
      (whnfTy fuel S Φ Γ Txs).bind fun
        | .list A =>
            (recTy Φ (.snoc Γ (.list A)) C).bind fun _ =>
            (recTm Φ Γ z (some (C.tsubst1Fast .nil))).bind fun _ =>
            (recTm Φ (.snoc (.snoc (.snoc Γ A) (.list A.tshiftFast)) C.listMotiveFast)
              c (some (C.tsubstFast .listStep))).bind fun _ =>
            finish fuel S Φ Γ expected (C.tsubst1Fast xs)
        | _ => .error .notList
  | .cList a =>
      (recTm Φ Γ a none).bind fun Ta =>
      (whnfTy fuel S Φ Γ Ta).bind fun
        | .u l => finish fuel S Φ Γ expected (.u l)
        | _ => .error .notUniverse
  | .base => finish fuel S Φ Γ expected .s1
  | .loop _ => finish fuel S Φ Γ expected .s1
  | .s1Rec C b l x =>
      (recTy Φ (.snoc Γ .s1) C).bind fun _ =>
      (recTm Φ Γ b (some (C.tsubst1Fast .base))).bind fun _ =>
      (recTm Φ.dshift Γ.dshiftFast l (some (C.dshiftFast.tsubst1Fast (.loop (.var 0))))).bind fun _ =>
      (convTm fuel S Φ Γ (l.dsubst1Fast .zero) b (C.tsubst1Fast .base)).bind fun ok0 =>
        if !ok0 then .error .leftBoundaryMismatch
        else
          (convTm fuel S Φ Γ (l.dsubst1Fast .one) b (C.tsubst1Fast .base)).bind fun ok1 =>
            if !ok1 then .error .rightBoundaryMismatch
            else
              (recTm Φ Γ x (some .s1)).bind fun _ =>
              finish fuel S Φ Γ expected (C.tsubst1Fast x)
  | .cS1 l => finish fuel S Φ Γ expected (.u l)
  | .north =>
      withExpected expected fun E =>
        (whnfTy fuel S Φ Γ E).bind fun
          | .susp _ => .ok E
          | _ => .error .notSusp
  | .south =>
      withExpected expected fun E =>
        (whnfTy fuel S Φ Γ E).bind fun
          | .susp _ => .ok E
          | _ => .error .notSusp
  | .merid a _ =>
      withExpected expected fun E =>
        (whnfTy fuel S Φ Γ E).bind fun
          | .susp A => (recTm Φ Γ a (some A)).map fun _ => E
          | _ => .error .notSusp
  | .suspRec C nTerm sTerm m x =>
      (recTm Φ Γ x none).bind fun Tx =>
      (whnfTy fuel S Φ Γ Tx).bind fun
        | .susp A =>
            (recTy Φ (.snoc Γ (.susp A)) C).bind fun _ =>
            (recTm Φ Γ nTerm (some (C.tsubst1Fast .north))).bind fun _ =>
            (recTm Φ Γ sTerm (some (C.tsubst1Fast .south))).bind fun _ =>
            (recTm Φ.dshift (.snoc Γ.dshiftFast A.dshiftFast) m
              (some (C.dshiftFast.tsubstFast .suspMerid))).bind fun _ =>
            (convTm fuel S Φ (.snoc Γ A) (m.dsubst1Fast .zero) nTerm.tshiftFast (C.tsubst1Fast .north).tshiftFast).bind fun ok0 =>
              if !ok0 then .error .leftBoundaryMismatch
              else
                (convTm fuel S Φ (.snoc Γ A) (m.dsubst1Fast .one) sTerm.tshiftFast (C.tsubst1Fast .south).tshiftFast).bind fun ok1 =>
                  if !ok1 then .error .rightBoundaryMismatch
                  else
                    finish fuel S Φ Γ expected (C.tsubst1Fast x)
        | _ => .error .notSusp
  | .coeSusp A r r' b =>
      (recTy Φ.dshift Γ.dshiftFast A).bind fun _ =>
      (recTm Φ Γ b (some (.susp (A.dsubst1Fast r)))).bind fun _ =>
      finish fuel S Φ Γ expected (.susp (A.dsubst1Fast r'))
  | .cSusp a =>
      (recTm Φ Γ a none).bind fun Ta =>
      (whnfTy fuel S Φ Γ Ta).bind fun
        | .u l => finish fuel S Φ Γ expected (.u l)
        | _ => .error .notUniverse
  | .inTrunc a =>
      withExpected expected fun E =>
        (whnfTy fuel S Φ Γ E).bind fun
          | .trunc A => (recTm Φ Γ a (some A)).map fun _ => E
          | _ => .error .notTrunc
  | .squash x y _ =>
      withExpected expected fun E =>
        (whnfTy fuel S Φ Γ E).bind fun
          | .trunc A =>
              (recTm Φ Γ x (some (.trunc A))).bind fun _ =>
              (recTm Φ Γ y (some (.trunc A))).map fun _ => E
          | _ => .error .notTrunc
  | .truncRec C f sq x =>
      (recTm Φ Γ x none).bind fun Tx =>
      (whnfTy fuel S Φ Γ Tx).bind fun
        | .trunc A =>
            (recTy Φ (.snoc Γ (.trunc A)) C).bind fun _ =>
            (recTm Φ (.snoc Γ A) f (some (C.tsubstFast .inTruncSub))).bind fun _ =>
            (recTm Φ Γ sq (some (truncSqTy A C))).bind fun _ =>
            finish fuel S Φ Γ expected (C.tsubst1Fast x)
        | _ => .error .notTrunc
  | .coeTrunc A r r' b =>
      (recTy Φ.dshift Γ.dshiftFast A).bind fun _ =>
      (recTm Φ Γ b (some (.trunc (A.dsubst1Fast r)))).bind fun _ =>
      finish fuel S Φ Γ expected (.trunc (A.dsubst1Fast r'))
  | .cTrunc a =>
      (recTm Φ Γ a none).bind fun Ta =>
      (whnfTy fuel S Φ Γ Ta).bind fun
        | .u l => finish fuel S Φ Γ expected (.u l)
        | _ => .error .notUniverse
  | .idIn φ p =>
      withExpected expected fun E =>
        (whnfTy fuel S Φ Γ E).bind fun
          | .id A a0 a1 =>
              (recTm Φ Γ p (some (.pathP A.dshiftFast a0 a1))).bind fun _ =>
              (convTm fuel S (φ.dshift :: Φ.dshift) Γ.dshiftFast (.papp p.dshiftFast (.var 0)) a0.dshiftFast A.dshiftFast).bind fun ok =>
                if ok then .ok E else .error .badIdConstant
          | _ => .error .notId
  | .idRec A a0 C dTerm e =>
      (recTy Φ Γ A).bind fun _ =>
      (recTm Φ Γ a0 (some A)).bind fun _ =>
      (recTy Φ (.snoc (.snoc Γ A) (.id A.tshiftFast a0.tshiftFast (.var 0))) C).bind fun _ =>
      (recTm Φ Γ dTerm (some (C.tsubst2Fast a0 (.reflId a0)))).bind fun _ =>
      (recTm Φ Γ e none).bind fun Te =>
      (whnfTy fuel S Φ Γ Te).bind fun
        | .id A' a0' a1 =>
            (convTy fuel S Φ Γ A A').bind fun okA =>
              if !okA then .error .typeMismatch
              else
                (convTm fuel S Φ Γ a0 a0' A).bind fun ok0 =>
                  if !ok0 then .error .termMismatch
                  else finish fuel S Φ Γ expected (C.tsubst2Fast a1 e)
        | _ => .error .notId
  | .coeId A a0 a1 r r' b =>
      (recTy Φ.dshift Γ.dshiftFast A).bind fun _ =>
      (recTm Φ.dshift Γ.dshiftFast a0 (some A)).bind fun _ =>
      (recTm Φ.dshift Γ.dshiftFast a1 (some A)).bind fun _ =>
      (recTm Φ Γ b (some (.id (A.dsubst1Fast r) (a0.dsubst1Fast r) (a1.dsubst1Fast r)))).bind fun _ =>
      finish fuel S Φ Γ expected (.id (A.dsubst1Fast r') (a0.dsubst1Fast r') (a1.dsubst1Fast r'))
  | .cId a a0 a1 =>
      (recTm Φ Γ a none).bind fun Ta =>
      (whnfTy fuel S Φ Γ Ta).bind fun
        | .u l =>
            (recTm Φ Γ a0 (some (.el a))).bind fun _ =>
            (recTm Φ Γ a1 (some (.el a))).bind fun _ =>
            finish fuel S Φ Γ expected (.u l)
        | _ => .error .notUniverse
  | .quotIn a =>
      withExpected expected fun E =>
        (whnfTy fuel S Φ Γ E).bind fun
          | .quot A _ => (recTm Φ Γ a (some A)).map fun _ => E
          | _ => .error .notQuot
  | .quotEq a0 a1 rel _ =>
      withExpected expected fun E =>
        (whnfTy fuel S Φ Γ E).bind fun
          | .quot A R =>
              (recTm Φ Γ a0 (some A)).bind fun _ =>
              (recTm Φ Γ a1 (some A)).bind fun _ =>
              (recTm Φ Γ rel (some (R.tsubst2Fast a0 a1))).map fun _ => E
          | _ => .error .notQuot
  | .quotTrunc x y p q _ _ =>
      withExpected expected fun E =>
        (whnfTy fuel S Φ Γ E).bind fun
          | .quot A R =>
              (recTm Φ Γ x (some (.quot A R))).bind fun _ =>
              (recTm Φ Γ y (some (.quot A R))).bind fun _ =>
              (recTm Φ Γ p (some (.pathP (Ty.quot A R).dshiftFast x y))).bind fun _ =>
              (recTm Φ Γ q (some (.pathP (Ty.quot A R).dshiftFast x y))).map fun _ => E
          | _ => .error .notQuot
  | .quotRec C f eq tr x =>
      (recTm Φ Γ x none).bind fun Tx =>
      (whnfTy fuel S Φ Γ Tx).bind fun
        | .quot A R =>
            (recTy Φ (.snoc Γ (.quot A R)) C).bind fun _ =>
            (recTm Φ (.snoc Γ A) f (some (C.tsubstFast .quotInSub))).bind fun _ =>
            (recTm Φ Γ eq (some (quotEqTy A R C f))).bind fun _ =>
            (recTm Φ Γ tr (some (quotSetTy A R C))).bind fun _ =>
            finish fuel S Φ Γ expected (C.tsubst1Fast x)
        | _ => .error .notQuot
  | .coeQuot A R r r' b =>
      (recTy Φ.dshift Γ.dshiftFast A).bind fun _ =>
      (recTy Φ.dshift (.snoc (.snoc Γ.dshiftFast A) A.tshiftFast) R).bind fun _ =>
      (recTm Φ Γ b (some (.quot (A.dsubst1Fast r) (R.dsubst1Fast r)))).bind fun _ =>
      finish fuel S Φ Γ expected (.quot (A.dsubst1Fast r') (R.dsubst1Fast r'))
  | .cQuot a r =>
      (recTm Φ Γ a none).bind fun Ta =>
      (whnfTy fuel S Φ Γ Ta).bind fun
        | .u l1 =>
            (recTm Φ (.snoc (.snoc Γ (.el a)) (Ty.el a).tshiftFast) r none).bind fun Tr =>
            (whnfTy fuel S Φ (.snoc (.snoc Γ (.el a)) (Ty.el a).tshiftFast) Tr).bind fun
              | .u l2 => finish fuel S Φ Γ expected (.u (.lmax l1 l2))
              | _ => .error .notUniverse
        | _ => .error .notUniverse
  | .inlP a =>
      withExpected expected fun E =>
        (whnfTy fuel S Φ Γ E).bind fun
          | .pushout A _ _ _ _ => (recTm Φ Γ a (some A)).map fun _ => E
          | _ => .error .notPushout
  | .inrP b =>
      withExpected expected fun E =>
        (whnfTy fuel S Φ Γ E).bind fun
          | .pushout _ B _ _ _ => (recTm Φ Γ b (some B)).map fun _ => E
          | _ => .error .notPushout
  | .glueP f g c _ =>
      withExpected expected fun E =>
        (whnfTy fuel S Φ Γ E).bind fun
          | .pushout A B C fE gE =>
              (recTm Φ Γ f (some (.pi C A.tshiftFast))).bind fun _ =>
              (recTm Φ Γ g (some (.pi C B.tshiftFast))).bind fun _ =>
              (recTm Φ Γ c (some C)).bind fun _ =>
              (convTm fuel S Φ Γ f fE (.pi C A.tshiftFast)).bind fun okF =>
                if !okF then .error .termMismatch
                else
                  (convTm fuel S Φ Γ g gE (.pi C B.tshiftFast)).bind fun okG =>
                    if !okG then .error .termMismatch
                    else .ok E
          | _ => .error .notPushout
  | .pushoutRec M fl fr fg x =>
      (recTm Φ Γ x none).bind fun Tx =>
      (whnfTy fuel S Φ Γ Tx).bind fun
        | .pushout A B C f g =>
            (recTy Φ (.snoc Γ (.pushout A B C f g)) M).bind fun _ =>
            (recTm Φ (.snoc Γ A) fl (some (M.tsubstFast .inlPSub))).bind fun _ =>
            (recTm Φ (.snoc Γ B) fr (some (M.tsubstFast .inrPSub))).bind fun _ =>
            (recTm Φ.dshift (.snoc Γ.dshiftFast C.dshiftFast) fg
              (some (M.dshiftFast.tsubstFast (.gluePSub f g)))).bind fun _ =>
            (convTm fuel S Φ (.snoc Γ C) (fg.dsubst1Fast .zero)
              (fl.tsubstFast (.appVarSub f))
              ((M.tsubstFast .inlPSub).tsubstFast (.appVarSub f))).bind fun ok0 =>
              if !ok0 then .error .leftBoundaryMismatch
              else
                (convTm fuel S Φ (.snoc Γ C) (fg.dsubst1Fast .one)
                  (fr.tsubstFast (.appVarSub g))
                  ((M.tsubstFast .inrPSub).tsubstFast (.appVarSub g))).bind fun ok1 =>
                  if !ok1 then .error .rightBoundaryMismatch
                  else
                    finish fuel S Φ Γ expected (M.tsubst1Fast x)
        | _ => .error .notPushout
  | .coePushout A B C f g r r' b =>
      (recTy Φ.dshift Γ.dshiftFast A).bind fun _ =>
      (recTy Φ.dshift Γ.dshiftFast B).bind fun _ =>
      (recTy Φ.dshift Γ.dshiftFast C).bind fun _ =>
      (recTm Φ.dshift Γ.dshiftFast f (some (.pi C A.tshiftFast))).bind fun _ =>
      (recTm Φ.dshift Γ.dshiftFast g (some (.pi C B.tshiftFast))).bind fun _ =>
      (recTm Φ Γ b (some (.pushout (A.dsubst1Fast r) (B.dsubst1Fast r) (C.dsubst1Fast r)
        (f.dsubst1Fast r) (g.dsubst1Fast r)))).bind fun _ =>
      finish fuel S Φ Γ expected
        (.pushout (A.dsubst1Fast r') (B.dsubst1Fast r') (C.dsubst1Fast r')
          (f.dsubst1Fast r') (g.dsubst1Fast r'))
  | .coeHit _ _ _ _ => .error .typeMismatch
  | .cPushout a b c f g =>
      (recTm Φ Γ a none).bind fun Ta =>
      (whnfTy fuel S Φ Γ Ta).bind fun
        | .u l1 =>
            (recTm Φ Γ b none).bind fun Tb =>
            (whnfTy fuel S Φ Γ Tb).bind fun
              | .u l2 =>
                  (recTm Φ Γ c none).bind fun Tc =>
                  (whnfTy fuel S Φ Γ Tc).bind fun
                    | .u l3 =>
                        (recTm Φ Γ f (some (.pi (.el c) (Ty.el a).tshiftFast))).bind fun _ =>
                        (recTm Φ Γ g (some (.pi (.el c) (Ty.el b).tshiftFast))).bind fun _ =>
                        finish fuel S Φ Γ expected (.u (.lmax l1 (.lmax l2 l3)))
                    | _ => .error .notUniverse
              | _ => .error .notUniverse
        | _ => .error .notUniverse

mutual
  /-- Computable AST height of a type expression (used as structural recursion bound for `checkTyWf`). -/
  def tyDepth : {d n : Nat} → Ty d n → Nat
    | _, _, .leaf _ => 1
    | _, _, .unOp _ A => tyDepth A + 1
    | _, _, .sum A B | _, _, .binder _ A B | _, _, .quot A B => max (tyDepth A) (tyDepth B) + 1
    | _, _, .pathP A a0 a1 | _, _, .id A a0 a1 => max (tyDepth A) (max (tmDepth a0) (tmDepth a1)) + 1
    | _, _, .el a => tmDepth a + 1
    | _, _, .glue _ T e B => max (tyDepth T) (max (tmDepth e) (tyDepth B)) + 1
    | _, _, .pushout A B C f g =>
        max (tyDepth A) (max (tyDepth B) (max (tyDepth C) (max (tmDepth f) (tmDepth g)))) + 1

  /-- Computable AST height of a term expression (used as structural recursion bound for `bidir`). -/
  def tmDepth : {d n : Nat} → Tm d n → Nat
    | _, _, .var _ | _, _, .const _ _ | _, _, .leaf _ | _, _, .loop _ => 1
    | _, _, .unOp _ t | _, _, .plam t | _, _, .dim1 _ t _ | _, _, .idIn _ t => tmDepth t + 1
    | _, _, .binOp _ t u | _, _, .cBinder _ t u | _, _, .split _ t _ u
    | _, _, .squash t u _ | _, _, .cQuot t u => max (tmDepth t) (tmDepth u) + 1
    | _, _, .emptyRec C t | _, _, .lam C t | _, _, .ann t C | _, _, .coeHit C _ _ t =>
        max (tyDepth C) (tmDepth t) + 1
    | _, _, .boolRec C t u0 u1 | _, _, .natRec C t u0 u1
    | _, _, .sumRec C t u0 u1 | _, _, .listRec C t u0 u1 | _, _, .s1Rec C t u0 u1
    | _, _, .truncRec C t u0 u1 =>
        max (tyDepth C) (max (tmDepth t) (max (tmDepth u0) (tmDepth u1))) + 1
    | _, _, .com A _ _ _ t b | _, _, .fhcom A _ _ _ t b | _, _, .unglue _ t A b =>
        max (tyDepth A) (max (tmDepth t) (tmDepth b)) + 1
    | _, _, .cPathP a b c | _, _, .cGlue _ a b c | _, _, .cId a b c | _, _, .triDim1 _ a b c _ =>
        max (tmDepth a) (max (tmDepth b) (tmDepth c)) + 1
    | _, _, .quotTrunc x y p q _ _ =>
        max (tmDepth x) (max (tmDepth y) (max (tmDepth p) (tmDepth q))) + 1
    | _, _, .glueTm _ U e B t a =>
        max (tyDepth U) (max (tyDepth B) (max (tmDepth e) (max (tmDepth t) (tmDepth a)))) + 1
    | _, _, .suspRec C nTerm sTerm m x | _, _, .quotRec C nTerm sTerm m x
    | _, _, .pushoutRec C nTerm sTerm m x =>
        max (tyDepth C) (max (tmDepth nTerm) (max (tmDepth sTerm) (max (tmDepth m) (tmDepth x)))) + 1
    | _, _, .idRec A a0 C dTerm e =>
        max (tyDepth A) (max (tyDepth C) (max (tmDepth a0) (max (tmDepth dTerm) (tmDepth e)))) + 1
    | _, _, .cPushout a b c f g =>
        max (tmDepth a) (max (tmDepth b) (max (tmDepth c) (max (tmDepth f) (tmDepth g)))) + 1
end

private structure CheckPair where
  ty : ∀ {d n : Nat}, FaceCtx d → Ctx d n → Ty d n → CheckOutcome Unit
  tm : ∀ {d n : Nat}, FaceCtx d → Ctx d n → Tm d n → Option (Ty d n) → CheckOutcome (Ty d n)

private def checkAll (fuel : Nat) (S : Sig) : Nat → CheckPair
  | 0 => ⟨fun _ _ _ => .outOfFuel .whnf, fun _ _ _ _ => .outOfFuel .whnf⟩
  | k + 1 =>
      let prev := checkAll fuel S k
      ⟨checkTyWfStep prev.ty prev.tm fuel S, bidirStep prev.ty prev.tm fuel S⟩

/-- Verify `S ∣ Ψ ∣ Φ ∣ Γ ⊢ A type` with conversion budget `fuel`.
    Recurses via `Nat` structural fuel `tyDepth A` so both kernel `rfl`
    on concrete syntax and O(N) unfolding equations hold cleanly. -/
def checkTyWf (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (A : Ty d n) : CheckOutcome Unit :=
  (checkAll fuel S (tyDepth A)).ty Φ Γ A

/-- Single-pass structural bidirectional typing (`none` = infer, `some E` = check against `E`).
    When `expected = some E` and `bidir` returns `.ok T`, `T = E`. -/
def bidir (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (t : Tm d n) (expected : Option (Ty d n)) : CheckOutcome (Ty d n) :=
  (checkAll fuel S (tmDepth t)).tm Φ Γ t expected

private theorem bind_congr_eq {α β : Type} {o₁ o₂ : CheckOutcome α} {f₁ f₂ : α → CheckOutcome β}
    (ho : o₁ = o₂) (hf : ∀ x, f₁ x = f₂ x) : o₁.bind f₁ = o₂.bind f₂ := by
  rw [ho]; cases o₂ <;> simp only [CheckOutcome.bind, hf]

private theorem checkTyWfStep_congr
    {f₁ f₂ : ∀ {d n : Nat}, FaceCtx d → Ctx d n → Ty d n → CheckOutcome Unit}
    {g₁ g₂ : ∀ {d n : Nat}, FaceCtx d → Ctx d n → Tm d n → Option (Ty d n) → CheckOutcome (Ty d n)}
    {fuel : Nat} {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}
    (hf : ∀ {d' n'} Φ' Γ' (B : Ty d' n'), tyDepth B < tyDepth A → f₁ Φ' Γ' B = f₂ Φ' Γ' B)
    (hg : ∀ {d' n'} Φ' Γ' (t : Tm d' n') e, tmDepth t < tyDepth A → g₁ Φ' Γ' t e = g₂ Φ' Γ' t e) :
    checkTyWfStep f₁ g₁ fuel S Φ Γ A = checkTyWfStep f₂ g₂ fuel S Φ Γ A := by
  cases A with
  | leaf k => cases k <;> rfl
  | unOp op A => cases op <;> exact hf _ _ A (by dsimp only [tyDepth]; omega)
  | sum A B =>
      dsimp only [checkTyWfStep]
      exact bind_congr_eq (hf _ _ A (by dsimp only [tyDepth]; omega))
        fun _ => hf _ _ B (by dsimp only [tyDepth]; omega)
  | binder op A B =>
      cases op <;> (
        dsimp only [checkTyWfStep]
        exact bind_congr_eq (hf _ _ A (by dsimp only [tyDepth]; omega))
          fun _ => hf _ _ B (by dsimp only [tyDepth]; omega))
  | pathP A a0 a1 =>
      dsimp only [checkTyWfStep]
      refine bind_congr_eq (hf _ _ A (by dsimp only [tyDepth]; omega)) fun _ => ?_
      refine bind_congr_eq (hg _ _ a0 _ (by dsimp only [tyDepth]; omega)) fun _ => ?_
      rw [hg _ _ a1 _ (by dsimp only [tyDepth]; omega)]
  | el a =>
      dsimp only [checkTyWfStep]
      rw [hg _ _ a _ (by dsimp only [tyDepth]; omega)]
  | glue φ T e B =>
      dsimp only [checkTyWfStep]
      refine bind_congr_eq (hf _ _ T (by dsimp only [tyDepth]; omega)) fun _ => ?_
      refine bind_congr_eq (hf _ _ B (by dsimp only [tyDepth]; omega)) fun _ => ?_
      rw [hg _ _ e _ (by dsimp only [tyDepth]; omega)]
  | id A a0 a1 =>
      dsimp only [checkTyWfStep]
      refine bind_congr_eq (hf _ _ A (by dsimp only [tyDepth]; omega)) fun _ => ?_
      refine bind_congr_eq (hg _ _ a0 _ (by dsimp only [tyDepth]; omega)) fun _ => ?_
      rw [hg _ _ a1 _ (by dsimp only [tyDepth]; omega)]
  | quot A R =>
      dsimp only [checkTyWfStep]
      exact bind_congr_eq (hf _ _ A (by dsimp only [tyDepth]; omega))
        fun _ => hf _ _ R (by dsimp only [tyDepth]; omega)
  | pushout A B C f g =>
      dsimp only [checkTyWfStep]
      refine bind_congr_eq (hf _ _ A (by dsimp only [tyDepth]; omega)) fun _ => ?_
      refine bind_congr_eq (hf _ _ B (by dsimp only [tyDepth]; omega)) fun _ => ?_
      refine bind_congr_eq (hf _ _ C (by dsimp only [tyDepth]; omega)) fun _ => ?_
      refine bind_congr_eq (hg _ _ f _ (by dsimp only [tyDepth]; omega)) fun _ => ?_
      rw [hg _ _ g _ (by dsimp only [tyDepth]; omega)]

private theorem bidirStep_congr
    {f₁ f₂ : ∀ {d n : Nat}, FaceCtx d → Ctx d n → Ty d n → CheckOutcome Unit}
    {g₁ g₂ : ∀ {d n : Nat}, FaceCtx d → Ctx d n → Tm d n → Option (Ty d n) → CheckOutcome (Ty d n)}
    {fuel : Nat} {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n}
    {expected : Option (Ty d n)}
    (hf : ∀ {d' n'} Φ' Γ' (B : Ty d' n'), tyDepth B < tmDepth t → f₁ Φ' Γ' B = f₂ Φ' Γ' B)
    (hg : ∀ {d' n'} Φ' Γ' (u : Tm d' n') e, tmDepth u < tmDepth t → g₁ Φ' Γ' u e = g₂ Φ' Γ' u e) :
    bidirStep f₁ g₁ fuel S Φ Γ t expected = bidirStep f₂ g₂ fuel S Φ Γ t expected := by
  match t with
  | .leaf k => cases k <;> rfl
  | .var _ | .const _ _ | .loop _ => rfl
  | .emptyRec C t =>
      dsimp only [bidirStep]
      refine bind_congr_eq (hf _ _ C (by dsimp only [tmDepth]; omega)) fun _ => ?_
      rw [hg _ _ t _ (by dsimp only [tmDepth]; omega)]
  | .boolRec C t u0 u1 =>
      dsimp only [bidirStep]
      refine bind_congr_eq (hf _ _ C (by dsimp only [tmDepth]; omega)) fun _ => ?_
      refine bind_congr_eq (hg _ _ t _ (by dsimp only [tmDepth]; omega)) fun _ => ?_
      refine bind_congr_eq (hg _ _ u0 _ (by dsimp only [tmDepth]; omega)) fun _ => ?_
      rw [hg _ _ u1 _ (by dsimp only [tmDepth]; omega)]
  | .succ t =>
      dsimp only [bidirStep]
      rw [hg _ _ t _ (by dsimp only [tmDepth]; omega)]
  | .natRec C z s t =>
      dsimp only [bidirStep]
      refine bind_congr_eq (hf _ _ C (by dsimp only [tmDepth]; omega)) fun _ => ?_
      refine bind_congr_eq (hg _ _ z _ (by dsimp only [tmDepth]; omega)) fun _ => ?_
      refine bind_congr_eq (hg _ _ s _ (by dsimp only [tmDepth]; omega)) fun _ => ?_
      rw [hg _ _ t _ (by dsimp only [tmDepth]; omega)]
  | .inl t =>
      dsimp only [bidirStep]; cases expected with | none => rfl | some E =>
        dsimp only [withExpected]; refine bind_congr_eq rfl fun E' => ?_
        split
        · rw [hg _ _ t _ (by dsimp only [tmDepth]; omega)]
        · rfl
  | .inr u =>
      dsimp only [bidirStep]; cases expected with | none => rfl | some E =>
        dsimp only [withExpected]; refine bind_congr_eq rfl fun E' => ?_
        split
        · rw [hg _ _ u _ (by dsimp only [tmDepth]; omega)]
        · rfl
  | .sumRec C u v t =>
      dsimp only [bidirStep]
      refine bind_congr_eq (hg _ _ t _ (by dsimp only [tmDepth]; omega)) fun Tt => ?_
      refine bind_congr_eq rfl fun Tt' => ?_
      split
      · refine bind_congr_eq (hf _ _ C (by dsimp only [tmDepth]; omega)) fun _ => ?_
        refine bind_congr_eq (hg _ _ u _ (by dsimp only [tmDepth]; omega)) fun _ => ?_
        rw [hg _ _ v _ (by dsimp only [tmDepth]; omega)]
      · rfl
  | .lam A t =>
      dsimp only [bidirStep]; cases expected with
      | none =>
          dsimp only [withLamExpected]
          refine bind_congr_eq (hf _ _ A (by dsimp only [tmDepth]; omega)) fun _ => ?_
          rw [hg _ _ t _ (by dsimp only [tmDepth]; omega)]
      | some E =>
          dsimp only [withLamExpected]; refine bind_congr_eq rfl fun E' => ?_
          split
          · refine bind_congr_eq (hf _ _ A (by dsimp only [tmDepth]; omega)) fun _ => ?_
            refine bind_congr_eq rfl fun eq => ?_
            cases eq with
            | false => rfl
            | true => rw [hg _ _ t _ (by dsimp only [tmDepth]; omega)]
          · rfl
  | .app f u =>
      dsimp only [bidirStep]
      refine bind_congr_eq (hg _ _ f _ (by dsimp only [tmDepth]; omega)) fun Tf => ?_
      refine bind_congr_eq rfl fun Tf' => ?_
      split
      · rw [hg _ _ u _ (by dsimp only [tmDepth]; omega)]
      · rfl
  | .pair t u =>
      dsimp only [bidirStep]; cases expected with | none => rfl | some E =>
        dsimp only [withExpected]; refine bind_congr_eq rfl fun E' => ?_
        split
        · refine bind_congr_eq (hg _ _ t _ (by dsimp only [tmDepth]; omega)) fun _ => ?_
          rw [hg _ _ u _ (by dsimp only [tmDepth]; omega)]
        · rfl
  | .fst p =>
      dsimp only [bidirStep]
      rw [hg _ _ p _ (by dsimp only [tmDepth]; omega)]
  | .snd p =>
      dsimp only [bidirStep]
      rw [hg _ _ p _ (by dsimp only [tmDepth]; omega)]
  | .plam t =>
      dsimp only [bidirStep]; cases expected with | none => rfl | some E =>
        dsimp only [withExpected]; refine bind_congr_eq rfl fun E' => ?_
        split
        · rw [hg _ _ t _ (by dsimp only [tmDepth]; omega)]
        · rfl
  | .papp p r =>
      dsimp only [bidirStep]
      rw [hg _ _ p _ (by dsimp only [tmDepth]; omega)]
  | .split φ t ψ u =>
      dsimp only [bidirStep]; cases expected with | none => rfl | some E =>
        dsimp only [withExpected]
        split
        · refine bind_congr_eq (hg _ _ t _ (by dsimp only [tmDepth]; omega)) fun _ => ?_
          rw [hg _ _ u _ (by dsimp only [tmDepth]; omega)]
        · rfl
  | .com A r r' φ t b =>
      dsimp only [bidirStep]
      refine bind_congr_eq (hf _ _ A (by dsimp only [tmDepth]; omega)) fun _ => ?_
      refine bind_congr_eq (hg _ _ t _ (by dsimp only [tmDepth]; omega)) fun _ => ?_
      rw [hg _ _ b _ (by dsimp only [tmDepth]; omega)]
  | .fhcom A r r' φ t b =>
      dsimp only [bidirStep]
      split
      · refine bind_congr_eq (hf _ _ A (by dsimp only [tmDepth]; omega)) fun _ => ?_
        refine bind_congr_eq (hg _ _ t _ (by dsimp only [tmDepth]; omega)) fun _ => ?_
        rw [hg _ _ b _ (by dsimp only [tmDepth]; omega)]
      · rfl
  | .ann t A =>
      dsimp only [bidirStep]
      refine bind_congr_eq (hf _ _ A (by dsimp only [tmDepth]; omega)) fun _ => ?_
      rw [hg _ _ t _ (by dsimp only [tmDepth]; omega)]
  | .cSum a b =>
      dsimp only [bidirStep]
      refine bind_congr_eq (hg _ _ a _ (by dsimp only [tmDepth]; omega)) fun Ta => ?_
      refine bind_congr_eq rfl fun Ta' => ?_
      split
      · rw [hg _ _ b _ (by dsimp only [tmDepth]; omega)]
      · rfl
  | .cPi a b =>
      dsimp only [bidirStep]
      refine bind_congr_eq (hg _ _ a _ (by dsimp only [tmDepth]; omega)) fun Ta => ?_
      refine bind_congr_eq rfl fun Ta' => ?_
      split
      · rw [hg _ _ b _ (by dsimp only [tmDepth]; omega)]
      · rfl
  | .cSigma a b =>
      dsimp only [bidirStep]
      refine bind_congr_eq (hg _ _ a _ (by dsimp only [tmDepth]; omega)) fun Ta => ?_
      refine bind_congr_eq rfl fun Ta' => ?_
      split
      · rw [hg _ _ b _ (by dsimp only [tmDepth]; omega)]
      · rfl
  | .cPathP a a0 a1 =>
      dsimp only [bidirStep]
      refine bind_congr_eq (hg _ _ a _ (by dsimp only [tmDepth]; omega)) fun Ta => ?_
      refine bind_congr_eq rfl fun Ta' => ?_
      split
      · refine bind_congr_eq (hg _ _ a0 _ (by dsimp only [tmDepth]; omega)) fun _ => ?_
        rw [hg _ _ a1 _ (by dsimp only [tmDepth]; omega)]
      · rfl
  | .cGlue φ t e b =>
      dsimp only [bidirStep]
      refine bind_congr_eq (hg _ _ b _ (by dsimp only [tmDepth]; omega)) fun Tb => ?_
      refine bind_congr_eq rfl fun Tb' => ?_
      split
      · refine bind_congr_eq (by rw [hg _ _ t _ (by dsimp only [tmDepth]; omega)]) fun _ => ?_
        rw [hg _ _ e _ (by dsimp only [tmDepth]; omega)]
      · rfl
  | .lift a =>
      dsimp only [bidirStep]
      rw [hg _ _ a _ (by dsimp only [tmDepth]; omega)]
  | .glueTm φ U e B t a =>
      dsimp only [bidirStep]
      refine bind_congr_eq (hf _ _ U (by dsimp only [tmDepth]; omega)) fun _ => ?_
      refine bind_congr_eq (hf _ _ B (by dsimp only [tmDepth]; omega)) fun _ => ?_
      refine bind_congr_eq (hg _ _ e _ (by dsimp only [tmDepth]; omega)) fun _ => ?_
      refine bind_congr_eq (hg _ _ t _ (by dsimp only [tmDepth]; omega)) fun _ => ?_
      rw [hg _ _ a _ (by dsimp only [tmDepth]; omega)]
  | .unglue φ e B g =>
      dsimp only [bidirStep]
      refine bind_congr_eq (hf _ _ B (by dsimp only [tmDepth]; omega)) fun _ => ?_
      refine bind_congr_eq (hg _ _ g _ (by dsimp only [tmDepth]; omega)) fun Tg => ?_
      refine bind_congr_eq rfl fun Tg' => ?_
      split
      · rw [hg _ _ e _ (by dsimp only [tmDepth]; omega)]
      · split
        · split
          · refine bind_congr_eq rfl fun okB => ?_
            cases okB with
            | false => rfl
            | true => rw [hg _ _ e _ (by dsimp only [tmDepth]; omega)]
          · rfl
        · rfl
  | .cons hd tl =>
      dsimp only [bidirStep]; cases expected with | none => rfl | some E =>
        dsimp only [withExpected]; refine bind_congr_eq rfl fun E' => ?_
        split
        · refine bind_congr_eq (hg _ _ hd _ (by dsimp only [tmDepth]; omega)) fun _ => ?_
          rw [hg _ _ tl _ (by dsimp only [tmDepth]; omega)]
        · rfl
  | .listRec C z c xs =>
      dsimp only [bidirStep]
      refine bind_congr_eq (hg _ _ xs _ (by dsimp only [tmDepth]; omega)) fun Txs => ?_
      refine bind_congr_eq rfl fun Txs' => ?_
      split
      · refine bind_congr_eq (hf _ _ C (by dsimp only [tmDepth]; omega)) fun _ => ?_
        refine bind_congr_eq (hg _ _ z _ (by dsimp only [tmDepth]; omega)) fun _ => ?_
        rw [hg _ _ c _ (by dsimp only [tmDepth]; omega)]
      · rfl
  | .cList a =>
      dsimp only [bidirStep]
      rw [hg _ _ a _ (by dsimp only [tmDepth]; omega)]
  | .s1Rec C b l x =>
      dsimp only [bidirStep]
      refine bind_congr_eq (hf _ _ C (by dsimp only [tmDepth]; omega)) fun _ => ?_
      refine bind_congr_eq (hg _ _ b _ (by dsimp only [tmDepth]; omega)) fun _ => ?_
      refine bind_congr_eq (hg _ _ l _ (by dsimp only [tmDepth]; omega)) fun _ => ?_
      refine bind_congr_eq rfl fun ok0 => ?_
      cases ok0 with
      | false => rfl
      | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          refine bind_congr_eq rfl fun ok1 => ?_
          cases ok1 with
          | false => rfl
          | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              rw [hg _ _ x _ (by dsimp only [tmDepth]; omega)]
  | .merid a _ =>
      dsimp only [bidirStep]; cases expected with | none => rfl | some E =>
        dsimp only [withExpected]; refine bind_congr_eq rfl fun E' => ?_
        split
        · rw [hg _ _ a _ (by dsimp only [tmDepth]; omega)]
        · rfl
  | .suspRec C nTerm sTerm m x =>
      dsimp only [bidirStep]
      refine bind_congr_eq (hg _ _ x _ (by dsimp only [tmDepth]; omega)) fun Tx => ?_
      refine bind_congr_eq rfl fun Tx' => ?_
      split
      · refine bind_congr_eq (hf _ _ C (by dsimp only [tmDepth]; omega)) fun _ => ?_
        refine bind_congr_eq (hg _ _ nTerm _ (by dsimp only [tmDepth]; omega)) fun _ => ?_
        refine bind_congr_eq (hg _ _ sTerm _ (by dsimp only [tmDepth]; omega)) fun _ => ?_
        rw [hg _ _ m _ (by dsimp only [tmDepth]; omega)]
      · rfl
  | .coeSusp A r r' b =>
      dsimp only [bidirStep]
      refine bind_congr_eq (hf _ _ A (by dsimp only [tmDepth, tyDepth]; omega)) fun _ => ?_
      rw [hg _ _ b _ (by dsimp only [tmDepth, tyDepth]; omega)]
  | .cSusp a =>
      dsimp only [bidirStep]
      rw [hg _ _ a _ (by dsimp only [tmDepth]; omega)]
  | .inTrunc a =>
      dsimp only [bidirStep]; cases expected with | none => rfl | some E =>
        dsimp only [withExpected]; refine bind_congr_eq rfl fun E' => ?_
        split
        · rw [hg _ _ a _ (by dsimp only [tmDepth]; omega)]
        · rfl
  | .squash x y _ =>
      dsimp only [bidirStep]; cases expected with | none => rfl | some E =>
        dsimp only [withExpected]; refine bind_congr_eq rfl fun E' => ?_
        split
        · refine bind_congr_eq (hg _ _ x _ (by dsimp only [tmDepth]; omega)) fun _ => ?_
          rw [hg _ _ y _ (by dsimp only [tmDepth]; omega)]
        · rfl
  | .truncRec C f sq x =>
      dsimp only [bidirStep]
      refine bind_congr_eq (hg _ _ x _ (by dsimp only [tmDepth]; omega)) fun Tx => ?_
      refine bind_congr_eq rfl fun Tx' => ?_
      split
      · refine bind_congr_eq (hf _ _ C (by dsimp only [tmDepth]; omega)) fun _ => ?_
        refine bind_congr_eq (hg _ _ f _ (by dsimp only [tmDepth]; omega)) fun _ => ?_
        rw [hg _ _ sq _ (by dsimp only [tmDepth]; omega)]
      · rfl
  | .coeTrunc A r r' b =>
      dsimp only [bidirStep]
      refine bind_congr_eq (hf _ _ A (by dsimp only [tmDepth, tyDepth]; omega)) fun _ => ?_
      rw [hg _ _ b _ (by dsimp only [tmDepth, tyDepth]; omega)]
  | .cTrunc a =>
      dsimp only [bidirStep]
      rw [hg _ _ a _ (by dsimp only [tmDepth]; omega)]
  | .idIn φ p =>
      dsimp only [bidirStep]; cases expected with | none => rfl | some E =>
        dsimp only [withExpected]; refine bind_congr_eq rfl fun E' => ?_
        split
        · rw [hg _ _ p _ (by dsimp only [tmDepth]; omega)]
        · rfl
  | .idRec A a0 C dTerm e =>
      dsimp only [bidirStep]
      refine bind_congr_eq (hf _ _ A (by dsimp only [tmDepth]; omega)) fun _ => ?_
      refine bind_congr_eq (hg _ _ a0 _ (by dsimp only [tmDepth]; omega)) fun _ => ?_
      refine bind_congr_eq (hf _ _ C (by dsimp only [tmDepth]; omega)) fun _ => ?_
      refine bind_congr_eq (hg _ _ dTerm _ (by dsimp only [tmDepth]; omega)) fun _ => ?_
      rw [hg _ _ e _ (by dsimp only [tmDepth]; omega)]
  | .coeId A a0 a1 r r' b =>
      dsimp only [bidirStep]
      refine bind_congr_eq (hf _ _ A (by dsimp only [tmDepth, tyDepth]; omega)) fun _ => ?_
      refine bind_congr_eq (hg _ _ a0 _ (by dsimp only [tmDepth, tyDepth]; omega)) fun _ => ?_
      refine bind_congr_eq (hg _ _ a1 _ (by dsimp only [tmDepth, tyDepth]; omega)) fun _ => ?_
      rw [hg _ _ b _ (by dsimp only [tmDepth, tyDepth]; omega)]
  | .cId a a0 a1 =>
      dsimp only [bidirStep]
      refine bind_congr_eq (hg _ _ a _ (by dsimp only [tmDepth]; omega)) fun Ta => ?_
      refine bind_congr_eq rfl fun Ta' => ?_
      split
      · refine bind_congr_eq (hg _ _ a0 _ (by dsimp only [tmDepth]; omega)) fun _ => ?_
        rw [hg _ _ a1 _ (by dsimp only [tmDepth]; omega)]
      · rfl
  | .quotIn a =>
      dsimp only [bidirStep]; cases expected with | none => rfl | some E =>
        dsimp only [withExpected]; refine bind_congr_eq rfl fun E' => ?_
        split
        · rw [hg _ _ a _ (by dsimp only [tmDepth]; omega)]
        · rfl
  | .quotEq a0 a1 rel _ =>
      dsimp only [bidirStep]; cases expected with | none => rfl | some E =>
        dsimp only [withExpected]; refine bind_congr_eq rfl fun E' => ?_
        split
        · refine bind_congr_eq (hg _ _ a0 _ (by dsimp only [tmDepth]; omega)) fun _ => ?_
          refine bind_congr_eq (hg _ _ a1 _ (by dsimp only [tmDepth]; omega)) fun _ => ?_
          rw [hg _ _ rel _ (by dsimp only [tmDepth]; omega)]
        · rfl
  | .quotTrunc x y p q _ _ =>
      dsimp only [bidirStep]; cases expected with | none => rfl | some E =>
        dsimp only [withExpected]; refine bind_congr_eq rfl fun E' => ?_
        split
        · refine bind_congr_eq (hg _ _ x _ (by dsimp only [tmDepth]; omega)) fun _ => ?_
          refine bind_congr_eq (hg _ _ y _ (by dsimp only [tmDepth]; omega)) fun _ => ?_
          refine bind_congr_eq (hg _ _ p _ (by dsimp only [tmDepth]; omega)) fun _ => ?_
          rw [hg _ _ q _ (by dsimp only [tmDepth]; omega)]
        · rfl
  | .quotRec C f eq tr x =>
      dsimp only [bidirStep]
      refine bind_congr_eq (hg _ _ x _ (by dsimp only [tmDepth]; omega)) fun Tx => ?_
      refine bind_congr_eq rfl fun Tx' => ?_
      split
      · refine bind_congr_eq (hf _ _ C (by dsimp only [tmDepth]; omega)) fun _ => ?_
        refine bind_congr_eq (hg _ _ f _ (by dsimp only [tmDepth]; omega)) fun _ => ?_
        refine bind_congr_eq (hg _ _ eq _ (by dsimp only [tmDepth]; omega)) fun _ => ?_
        rw [hg _ _ tr _ (by dsimp only [tmDepth]; omega)]
      · rfl
  | .coeQuot A R r r' b =>
      dsimp only [bidirStep]
      refine bind_congr_eq (hf _ _ A (by dsimp only [tmDepth, tyDepth]; omega)) fun _ => ?_
      refine bind_congr_eq (hf _ _ R (by dsimp only [tmDepth, tyDepth]; omega)) fun _ => ?_
      rw [hg _ _ b _ (by dsimp only [tmDepth, tyDepth]; omega)]
  | .cQuot a r =>
      dsimp only [bidirStep]
      refine bind_congr_eq (hg _ _ a _ (by dsimp only [tmDepth]; omega)) fun Ta => ?_
      refine bind_congr_eq rfl fun Ta' => ?_
      split
      · rw [hg _ _ r _ (by dsimp only [tmDepth]; omega)]
      · rfl
  | .inlP a =>
      dsimp only [bidirStep]; cases expected with | none => rfl | some E =>
        dsimp only [withExpected]; refine bind_congr_eq rfl fun E' => ?_
        split
        · rw [hg _ _ a _ (by dsimp only [tmDepth]; omega)]
        · rfl
  | .inrP b =>
      dsimp only [bidirStep]; cases expected with | none => rfl | some E =>
        dsimp only [withExpected]; refine bind_congr_eq rfl fun E' => ?_
        split
        · rw [hg _ _ b _ (by dsimp only [tmDepth]; omega)]
        · rfl
  | .glueP f g c _ =>
      dsimp only [bidirStep]; cases expected with | none => rfl | some E =>
        dsimp only [withExpected]; refine bind_congr_eq rfl fun E' => ?_
        split
        · refine bind_congr_eq (hg _ _ f _ (by dsimp only [tmDepth]; omega)) fun _ => ?_
          refine bind_congr_eq (hg _ _ g _ (by dsimp only [tmDepth]; omega)) fun _ => ?_
          rw [hg _ _ c _ (by dsimp only [tmDepth]; omega)]
        · rfl
  | .pushoutRec M fl fr fg x =>
      dsimp only [bidirStep]
      refine bind_congr_eq (hg _ _ x _ (by dsimp only [tmDepth]; omega)) fun Tx => ?_
      refine bind_congr_eq rfl fun Tx' => ?_
      split
      · refine bind_congr_eq (hf _ _ M (by dsimp only [tmDepth]; omega)) fun _ => ?_
        refine bind_congr_eq (hg _ _ fl _ (by dsimp only [tmDepth]; omega)) fun _ => ?_
        refine bind_congr_eq (hg _ _ fr _ (by dsimp only [tmDepth]; omega)) fun _ => ?_
        rw [hg _ _ fg _ (by dsimp only [tmDepth]; omega)]
      · rfl
  | .coePushout A B C f g r r' b =>
      dsimp only [bidirStep]
      refine bind_congr_eq (hf _ _ A (by dsimp only [tmDepth, tyDepth]; omega)) fun _ => ?_
      refine bind_congr_eq (hf _ _ B (by dsimp only [tmDepth, tyDepth]; omega)) fun _ => ?_
      refine bind_congr_eq (hf _ _ C (by dsimp only [tmDepth, tyDepth]; omega)) fun _ => ?_
      refine bind_congr_eq (hg _ _ f _ (by dsimp only [tmDepth, tyDepth]; omega)) fun _ => ?_
      refine bind_congr_eq (hg _ _ g _ (by dsimp only [tmDepth, tyDepth]; omega)) fun _ => ?_
      rw [hg _ _ b _ (by dsimp only [tmDepth, tyDepth]; omega)]
  | .coeHit (.leaf _) _ _ _ | .coeHit (.unOp .list _) _ _ _ | .coeHit (.sum _ _) _ _ _
  | .coeHit (.binder _ _ _) _ _ _ | .coeHit (.pathP _ _ _) _ _ _ | .coeHit (.el _) _ _ _
  | .coeHit (.glue _ _ _ _) _ _ _ => rfl
  | .cPushout a b c f g =>
      dsimp only [bidirStep]
      refine bind_congr_eq (hg _ _ a _ (by dsimp only [tmDepth]; omega)) fun Ta => ?_
      refine bind_congr_eq rfl fun Ta' => ?_
      split
      · refine bind_congr_eq (hg _ _ b _ (by dsimp only [tmDepth]; omega)) fun Tb => ?_
        refine bind_congr_eq rfl fun Tb' => ?_
        split
        · refine bind_congr_eq (hg _ _ c _ (by dsimp only [tmDepth]; omega)) fun Tc => ?_
          refine bind_congr_eq rfl fun Tc' => ?_
          split
          · refine bind_congr_eq (hg _ _ f _ (by dsimp only [tmDepth]; omega)) fun _ => ?_
            rw [hg _ _ g _ (by dsimp only [tmDepth]; omega)]
          · rfl
        · rfl
      · rfl

private theorem tyDepth_pos {d n : Nat} (A : Ty d n) : 0 < tyDepth A := by
  cases A <;> dsimp only [tyDepth] <;> omega

private theorem tmDepth_pos {d n : Nat} (t : Tm d n) : 0 < tmDepth t := by
  cases t <;> dsimp only [tmDepth] <;> omega

private theorem checkAll_ge (fuel : Nat) (S : Sig) :
    ∀ (k : Nat),
      (∀ {d n} (Φ : FaceCtx d) (Γ : Ctx d n) (A : Ty d n) (k' : Nat),
        tyDepth A ≤ k → tyDepth A ≤ k' →
        (checkAll fuel S k).ty Φ Γ A = (checkAll fuel S k').ty Φ Γ A) ∧
      (∀ {d n} (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n) (e : Option (Ty d n)) (k' : Nat),
        tmDepth t ≤ k → tmDepth t ≤ k' →
        (checkAll fuel S k).tm Φ Γ t e = (checkAll fuel S k').tm Φ Γ t e)
  | 0 => ⟨fun _ _ A _ h => absurd (tyDepth_pos A) (by omega),
          fun _ _ t _ _ h => absurd (tmDepth_pos t) (by omega)⟩
  | k + 1 =>
      let ⟨ihTy, ihTm⟩ := checkAll_ge fuel S k
      ⟨fun Φ Γ A k' h1 h2 => by
        cases k' with
        | zero => exact absurd (tyDepth_pos A) (by omega)
        | succ k'' =>
            dsimp only [checkAll]
            exact checkTyWfStep_congr
              (fun Φ' Γ' B hB => ihTy Φ' Γ' B k'' (by omega) (by omega))
              (fun Φ' Γ' t' e' ht' => ihTm Φ' Γ' t' e' k'' (by omega) (by omega)),
       fun Φ Γ t e k' h1 h2 => by
        cases k' with
        | zero => exact absurd (tmDepth_pos t) (by omega)
        | succ k'' =>
            dsimp only [checkAll]
            exact bidirStep_congr
              (fun Φ' Γ' B hB => ihTy Φ' Γ' B k'' (by omega) (by omega))
              (fun Φ' Γ' t' e' ht' => ihTm Φ' Γ' t' e' k'' (by omega) (by omega))⟩

theorem checkTyWf_unfold (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A : Ty d n) :
    checkTyWf fuel S Φ Γ A =
      checkTyWfStep (fun Φ' Γ' B => checkTyWf fuel S Φ' Γ' B)
        (fun Φ' Γ' t' e' => bidir fuel S Φ' Γ' t' e') fuel S Φ Γ A := by
  unfold checkTyWf
  have hpos := tyDepth_pos A
  cases h : tyDepth A with
  | zero => omega
  | succ k =>
      dsimp only [checkAll]
      exact checkTyWfStep_congr
        (fun Φ' Γ' B hB => (checkAll_ge fuel S k).1 Φ' Γ' B (tyDepth B) (by omega) (Nat.le_refl _))
        (fun Φ' Γ' t' e' ht' => (checkAll_ge fuel S k).2 Φ' Γ' t' e' (tmDepth t') (by omega) (Nat.le_refl _))

theorem bidir_unfold (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (t : Tm d n) (expected : Option (Ty d n)) :
    bidir fuel S Φ Γ t expected =
      bidirStep (fun Φ' Γ' B => checkTyWf fuel S Φ' Γ' B)
        (fun Φ' Γ' t' e' => bidir fuel S Φ' Γ' t' e') fuel S Φ Γ t expected := by
  unfold bidir
  have hpos := tmDepth_pos t
  cases h : tmDepth t with
  | zero => omega
  | succ k =>
      dsimp only [checkAll]
      exact bidirStep_congr
        (fun Φ' Γ' B hB => (checkAll_ge fuel S k).1 Φ' Γ' B (tyDepth B) (by omega) (Nat.le_refl _))
        (fun Φ' Γ' t' e' ht' => (checkAll_ge fuel S k).2 Φ' Γ' t' e' (tmDepth t') (by omega) (Nat.le_refl _))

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

/-- Verify a chronological list of declarations against an accumulator signature `acc`. -/
def checkSigAux (fuel : Nat) (acc : Sig) : List Decl → CheckOutcome Unit
  | [] => .ok ()
  | d :: ds =>
      (checkDecl fuel acc d).bind fun _ =>
      checkSigAux fuel (acc.snoc d) ds

/-- Verify an entire chronological global signature `S`. -/
def checkSig (fuel : Nat) (S : Sig) : CheckOutcome Unit :=
  checkSigAux fuel .nil S.decls.toList

theorem checkSigAux_append (fuel : Nat) (acc : Sig) (ds₁ ds₂ : List Decl) :
    checkSigAux fuel acc (ds₁ ++ ds₂) =
      (checkSigAux fuel acc ds₁).bind fun _ =>
      checkSigAux fuel (acc.appendList ds₁) ds₂ := by
  induction ds₁ generalizing acc with
  | nil => rfl
  | cons d ds ih =>
      simp only [List.cons_append, checkSigAux, Sig.appendList]
      cases h : checkDecl fuel acc d with
      | ok u => cases u; exact ih (acc.snoc d)
      | error e => rfl
      | outOfFuel st => rfl

theorem checkSig_nil (fuel : Nat) : checkSig fuel .nil = .ok () := rfl

theorem checkSig_snoc (fuel : Nat) (S : Sig) (d : Decl) :
    checkSig fuel (S.snoc d) =
      (checkSig fuel S).bind fun _ => checkDecl fuel S d := by
  unfold checkSig
  have hpush : (S.snoc d).decls.toList = S.decls.toList ++ [d] := Array.toList_push
  rw [hpush, checkSigAux_append, Sig.nil_appendList_toList]
  cases checkSigAux fuel .nil S.decls.toList with
  | ok u =>
      cases u
      simp only [CheckOutcome.bind, checkSigAux]
      cases checkDecl fuel S d with
      | ok u' => cases u'; rfl
      | error e => rfl
      | outOfFuel st => rfl
  | error e => rfl
  | outOfFuel st => rfl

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
        rw [checkTyWf_unfold] at h; dsimp only [checkTyWfStep] at h
        obtain ⟨_, h1, h2⟩ := CheckOutcome.bind_ok h
        exact .sum (checkTyWf_sound hSig fuel hΓ A h1) (checkTyWf_sound hSig fuel hΓ B h2)
    | .pi A B =>
        rw [checkTyWf_unfold] at h; dsimp only [checkTyWfStep] at h
        obtain ⟨_, h1, h2⟩ := CheckOutcome.bind_ok h
        have hA := checkTyWf_sound hSig fuel hΓ A h1
        exact .pi hA (checkTyWf_sound hSig fuel (.snoc hΓ hA) B h2)
    | .sigma A B =>
        rw [checkTyWf_unfold] at h; dsimp only [checkTyWfStep] at h
        obtain ⟨_, h1, h2⟩ := CheckOutcome.bind_ok h
        have hA := checkTyWf_sound hSig fuel hΓ A h1
        exact .sigma hA (checkTyWf_sound hSig fuel (.snoc hΓ hA) B h2)
    | .pathP A a0 a1 =>
        rw [checkTyWf_unfold] at h; dsimp only [checkTyWfStep] at h
        unfold_fast at h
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
        rw [checkTyWf_unfold] at h; dsimp only [checkTyWfStep] at h
        obtain ⟨Ta, h1, h2⟩ := CheckOutcome.bind_ok h
        obtain ⟨Ta', hwh, h3⟩ := CheckOutcome.bind_ok h2
        obtain ⟨ha, _⟩ := bidir_sound hSig fuel hΓ a none (fun _ hE => nomatch hE) h1
        obtain ⟨hTaEq, _⟩ := whnfTy_sound hSig fuel (ha.tyWf hSig) hwh
        split at h3
        · exact .el (.conv ha hTaEq)
        · cases h3
    | .glue φ T e B =>
        rw [checkTyWf_unfold] at h; dsimp only [checkTyWfStep] at h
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
        rw [checkTyWf_unfold] at h; dsimp only [checkTyWfStep] at h
        exact .list (checkTyWf_sound hSig fuel hΓ A h)
    | .s1 => exact .s1 hΓ
    | .susp A =>
        rw [checkTyWf_unfold] at h; dsimp only [checkTyWfStep] at h
        exact .susp (checkTyWf_sound hSig fuel hΓ A h)
    | .trunc A =>
        rw [checkTyWf_unfold] at h; dsimp only [checkTyWfStep] at h
        exact .trunc (checkTyWf_sound hSig fuel hΓ A h)
    | .id A a0 a1 =>
        rw [checkTyWf_unfold] at h; dsimp only [checkTyWfStep] at h
        obtain ⟨_, h1, h2⟩ := CheckOutcome.bind_ok h
        obtain ⟨_, h3, h4⟩ := CheckOutcome.bind_ok h2
        obtain ⟨_, h5, _⟩ := CheckOutcome.map_ok h4
        have hA := checkTyWf_sound hSig fuel hΓ A h1
        obtain ⟨ha0, heq0⟩ := bidir_sound hSig fuel hΓ a0 (some A)
          (fun _ hE => by cases hE; exact hA) h3
        obtain ⟨ha1, heq1⟩ := bidir_sound hSig fuel hΓ a1 (some A)
          (fun _ hE => by cases hE; exact hA) h5
        rw [heq0 _ rfl] at ha0
        rw [heq1 _ rfl] at ha1
        exact .id hA ha0 ha1
    | .quot A R =>
        rw [checkTyWf_unfold] at h; dsimp only [checkTyWfStep] at h
        unfold_fast at h
        obtain ⟨_, h1, h2⟩ := CheckOutcome.bind_ok h
        have hA := checkTyWf_sound hSig fuel hΓ A h1
        have hAs := hA.tshift hΓ hA
        exact .quot hA (checkTyWf_sound hSig fuel (.snoc (.snoc hΓ hA) hAs) R h2)
    | .pushout A B C f g =>
        rw [checkTyWf_unfold] at h; dsimp only [checkTyWfStep] at h
        unfold_fast at h
        obtain ⟨_, h1, h2⟩ := CheckOutcome.bind_ok h
        obtain ⟨_, h3, h4⟩ := CheckOutcome.bind_ok h2
        obtain ⟨_, h5, h6⟩ := CheckOutcome.bind_ok h4
        obtain ⟨_, h7, h8⟩ := CheckOutcome.bind_ok h6
        obtain ⟨_, h9, _⟩ := CheckOutcome.map_ok h8
        have hA := checkTyWf_sound hSig fuel hΓ A h1
        have hB := checkTyWf_sound hSig fuel hΓ B h3
        have hC := checkTyWf_sound hSig fuel hΓ C h5
        have hPiCA : TyWf S Φ Γ (.pi C A.tshift) := .pi hC (hC.tshift hΓ hA)
        have hPiCB : TyWf S Φ Γ (.pi C B.tshift) := .pi hC (hC.tshift hΓ hB)
        obtain ⟨hf, hfeq⟩ := bidir_sound hSig fuel hΓ f (some (.pi C A.tshift))
          (fun _ hE => by cases hE; exact hPiCA) h7
        obtain ⟨hg, hgeq⟩ := bidir_sound hSig fuel hΓ g (some (.pi C B.tshift))
          (fun _ hE => by cases hE; exact hPiCB) h9
        rw [hfeq _ rfl] at hf
        rw [hgeq _ rfl] at hg
        exact .pushout hA hB hC hf hg

  theorem bidir_sound {S : Sig} (hSig : SigWf S) (fuel : Nat) {d n : Nat}
      {Φ : FaceCtx d} {Γ : Ctx d n} (hΓ : CtxWf S Φ Γ) (t : Tm d n)
      (expected : Option (Ty d n)) (hExp : ∀ E, expected = some E → TyWf S Φ Γ E)
      {T : Ty d n} (h : bidir fuel S Φ Γ t expected = .ok T) :
      HasType S Φ Γ t T ∧ (∀ E, expected = some E → T = E) := by
    match t with
    | .var x =>
        rw [bidir_unfold] at h; dsimp only [bidirStep] at h
        unfold_fast at h
        exact finish_sound hSig fuel expected hExp (.var hΓ x) h
    | .const c ls =>
        rw [bidir_unfold] at h; dsimp only [bidirStep] at h
        cases hlu : S.lookup c with
        | none => rw [hlu] at h; cases h
        | some decl =>
            rw [hlu] at h
            dsimp only at h
            unfold_fast at h
            split at h
            · next hlen => exact finish_sound hSig fuel expected hExp (.const hΓ hlu hlen) h
            · cases h
    | .emptyRec C t =>
        rw [bidir_unfold] at h; dsimp only [bidirStep] at h
        unfold_fast at h
        obtain ⟨_, h1, h2⟩ := CheckOutcome.bind_ok h
        obtain ⟨_, h3, h4⟩ := CheckOutcome.bind_ok h2
        have hC := checkTyWf_sound hSig fuel (.snoc hΓ (.empty hΓ)) C h1
        obtain ⟨ht, hTeq⟩ := bidir_sound hSig fuel hΓ t (some .empty)
          (fun _ hE => by cases hE; exact .empty hΓ) h3
        rw [hTeq _ rfl] at ht
        exact finish_sound hSig fuel expected hExp (.emptyRec hC ht) h4
    | .tt =>
        rw [bidir_unfold] at h; dsimp only [bidirStep] at h
        exact finish_sound hSig fuel expected hExp (.tt hΓ) h
    | .true =>
        rw [bidir_unfold] at h; dsimp only [bidirStep] at h
        exact finish_sound hSig fuel expected hExp (.true hΓ) h
    | .false =>
        rw [bidir_unfold] at h; dsimp only [bidirStep] at h
        exact finish_sound hSig fuel expected hExp (.false hΓ) h
    | .boolRec C t u0 u1 =>
        rw [bidir_unfold] at h; dsimp only [bidirStep] at h
        unfold_fast at h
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
        rw [bidir_unfold] at h; dsimp only [bidirStep] at h
        exact finish_sound hSig fuel expected hExp (.zero hΓ) h
    | .natLit k =>
        rw [bidir_unfold] at h; dsimp only [bidirStep] at h
        exact finish_sound hSig fuel expected hExp (.natLit k hΓ) h
    | .succ t =>
        rw [bidir_unfold] at h; dsimp only [bidirStep] at h
        obtain ⟨_, h1, h2⟩ := CheckOutcome.bind_ok h
        obtain ⟨ht, hTeq⟩ := bidir_sound hSig fuel hΓ t (some .nat)
          (fun _ hE => by cases hE; exact .nat hΓ) h1
        rw [hTeq _ rfl] at ht
        exact finish_sound hSig fuel expected hExp (.succ ht) h2
    | .natRec C z s t =>
        rw [bidir_unfold] at h; dsimp only [bidirStep] at h
        unfold_fast at h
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
        | none => rw [bidir_unfold] at h; dsimp only [bidirStep, withExpected] at h; cases h
        | some E =>
            rw [bidir_unfold] at h; dsimp only [bidirStep, withExpected] at h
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
        | none => rw [bidir_unfold] at h; dsimp only [bidirStep, withExpected] at h; cases h
        | some E =>
            rw [bidir_unfold] at h; dsimp only [bidirStep, withExpected] at h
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
        rw [bidir_unfold] at h; dsimp only [bidirStep] at h
        unfold_fast at h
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
            rw [bidir_unfold] at h; dsimp only [bidirStep, withLamExpected] at h
            obtain ⟨_, h1, h2⟩ := CheckOutcome.bind_ok h
            obtain ⟨B, h3, h4⟩ := CheckOutcome.map_ok h2
            subst h4
            have hA := checkTyWf_sound hSig fuel hΓ A h1
            obtain ⟨ht, _⟩ := bidir_sound hSig fuel (.snoc hΓ hA) t none
              (fun _ hE => nomatch hE) h3
            exact ⟨.lam hA ht, fun _ hE => nomatch hE⟩
        | some E =>
            rw [bidir_unfold] at h; dsimp only [bidirStep, withLamExpected] at h
            obtain ⟨E', hwh, h⟩ := CheckOutcome.bind_ok h
            obtain ⟨hEEq, hE'⟩ := whnfTy_sound hSig fuel (hExp E rfl) hwh
            split at h
            · next A' B' =>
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
            · cases h
    | .app f u =>
        rw [bidir_unfold] at h; dsimp only [bidirStep] at h
        unfold_fast at h
        obtain ⟨Tf, h1, h2⟩ := CheckOutcome.bind_ok h
        obtain ⟨Tf', hwh, h2⟩ := CheckOutcome.bind_ok h2
        obtain ⟨hf0, _⟩ := bidir_sound hSig fuel hΓ f none (fun _ hE => nomatch hE) h1
        obtain ⟨hTfEq, hTf'⟩ := whnfTy_sound hSig fuel (hf0.tyWf hSig) hwh
        split at h2
        · next A B =>
            have hf : HasType S Φ Γ f (.pi A B) := .conv hf0 hTfEq
            cases hTf' with
            | pi hA _ =>
                obtain ⟨_, h3, h4⟩ := CheckOutcome.bind_ok h2
                obtain ⟨hu, hueq⟩ := bidir_sound hSig fuel hΓ u (some A)
                  (fun _ hE => by cases hE; exact hA) h3
                rw [hueq _ rfl] at hu
                exact finish_sound hSig fuel expected hExp (.app hf hu) h4
        · cases h2
    | .pair t u =>
        cases expected with
        | none => rw [bidir_unfold] at h; dsimp only [bidirStep, withExpected] at h; cases h
        | some E =>
            rw [bidir_unfold] at h; dsimp only [bidirStep, withExpected] at h
            unfold_fast at h
            obtain ⟨E', hwh, h⟩ := CheckOutcome.bind_ok h
            obtain ⟨hEEq, hE'⟩ := whnfTy_sound hSig fuel (hExp E rfl) hwh
            split at h
            · next A B =>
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
            · cases h
    | .fst p =>
        rw [bidir_unfold] at h; dsimp only [bidirStep] at h
        obtain ⟨Tp, h1, h2⟩ := CheckOutcome.bind_ok h
        obtain ⟨Tp', hwh, h2⟩ := CheckOutcome.bind_ok h2
        obtain ⟨hp0, _⟩ := bidir_sound hSig fuel hΓ p none (fun _ hE => nomatch hE) h1
        obtain ⟨hTpEq, _⟩ := whnfTy_sound hSig fuel (hp0.tyWf hSig) hwh
        split at h2
        · exact finish_sound hSig fuel expected hExp (.fst (.conv hp0 hTpEq)) h2
        · cases h2
    | .snd p =>
        rw [bidir_unfold] at h; dsimp only [bidirStep] at h
        unfold_fast at h
        obtain ⟨Tp, h1, h2⟩ := CheckOutcome.bind_ok h
        obtain ⟨Tp', hwh, h2⟩ := CheckOutcome.bind_ok h2
        obtain ⟨hp0, _⟩ := bidir_sound hSig fuel hΓ p none (fun _ hE => nomatch hE) h1
        obtain ⟨hTpEq, _⟩ := whnfTy_sound hSig fuel (hp0.tyWf hSig) hwh
        split at h2
        · exact finish_sound hSig fuel expected hExp (.snd (.conv hp0 hTpEq)) h2
        · cases h2
    | .plam t =>
        cases expected with
        | none => rw [bidir_unfold] at h; dsimp only [bidirStep, withExpected] at h; cases h
        | some E =>
            rw [bidir_unfold] at h; dsimp only [bidirStep, withExpected] at h
            unfold_fast at h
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
        rw [bidir_unfold] at h; dsimp only [bidirStep] at h
        unfold_fast at h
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
        | none => rw [bidir_unfold] at h; dsimp only [bidirStep, withExpected] at h; cases h
        | some E =>
            rw [bidir_unfold] at h; dsimp only [bidirStep, withExpected] at h
            cases hbot : entailsDec d Φ .cbot with
            | false => simp only [hbot, Bool.false_eq_true, ↓reduceIte] at h; cases h
            | true =>
                simp only [hbot, ↓reduceIte] at h; cases h
                exact ⟨.abort (entailsDec_sound Φ .cbot hbot) (hExp T rfl), fun _ hE => by cases hE; rfl⟩
    | .split φ t ψ u =>
        cases expected with
        | none => rw [bidir_unfold] at h; dsimp only [bidirStep, withExpected] at h; cases h
        | some E =>
            rw [bidir_unfold] at h; dsimp only [bidirStep, withExpected] at h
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
        rw [bidir_unfold] at h; dsimp only [bidirStep] at h
        unfold_fast at h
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
        rw [bidir_unfold] at h; dsimp only [bidirStep] at h
        unfold_fast at h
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
        rw [bidir_unfold] at h; dsimp only [bidirStep] at h
        obtain ⟨_, h1, h2⟩ := CheckOutcome.bind_ok h
        obtain ⟨_, h3, h4⟩ := CheckOutcome.bind_ok h2
        have hA := checkTyWf_sound hSig fuel hΓ A h1
        obtain ⟨ht, hteq⟩ := bidir_sound hSig fuel hΓ t (some A)
          (fun _ hE => by cases hE; exact hA) h3
        rw [hteq _ rfl] at ht
        exact finish_sound hSig fuel expected hExp (.ann hA ht) h4
    | .cEmpty l =>
        rw [bidir_unfold] at h; dsimp only [bidirStep] at h
        exact finish_sound hSig fuel expected hExp (.cEmpty l hΓ) h
    | .cUnit l =>
        rw [bidir_unfold] at h; dsimp only [bidirStep] at h
        exact finish_sound hSig fuel expected hExp (.cUnit l hΓ) h
    | .cBool l =>
        rw [bidir_unfold] at h; dsimp only [bidirStep] at h
        exact finish_sound hSig fuel expected hExp (.cBool l hΓ) h
    | .cNat l =>
        rw [bidir_unfold] at h; dsimp only [bidirStep] at h
        exact finish_sound hSig fuel expected hExp (.cNat l hΓ) h
    | .cU l j =>
        rw [bidir_unfold] at h; dsimp only [bidirStep] at h
        split at h
        · next hjl => exact finish_sound hSig fuel expected hExp (.cU ((Lvl.ltDec_iff _ _).mp hjl) hΓ) h
        · cases h
    | .cSum a b =>
        rw [bidir_unfold] at h; dsimp only [bidirStep] at h
        obtain ⟨Ta, h1, h2⟩ := CheckOutcome.bind_ok h
        obtain ⟨Ta', hwh, h2⟩ := CheckOutcome.bind_ok h2
        obtain ⟨ha0, _⟩ := bidir_sound hSig fuel hΓ a none (fun _ hE => nomatch hE) h1
        obtain ⟨hTaEq, _⟩ := whnfTy_sound hSig fuel (ha0.tyWf hSig) hwh
        split at h2
        · have ha := HasType.conv ha0 hTaEq
          obtain ⟨Tb, h3, h4⟩ := CheckOutcome.bind_ok h2
          obtain ⟨Tb', hwhb, h4⟩ := CheckOutcome.bind_ok h4
          obtain ⟨hb0, _⟩ := bidir_sound hSig fuel hΓ b none (fun _ hE => nomatch hE) h3
          obtain ⟨hTbEq, _⟩ := whnfTy_sound hSig fuel (hb0.tyWf hSig) hwhb
          split at h4
          · have hb := HasType.conv hb0 hTbEq
            exact finish_sound hSig fuel expected hExp (.cSum ha hb) h4
          · cases h4
        · cases h2
    | .cPi a b =>
        rw [bidir_unfold] at h; dsimp only [bidirStep] at h
        obtain ⟨Ta, h1, h2⟩ := CheckOutcome.bind_ok h
        obtain ⟨Ta', hwh, h2⟩ := CheckOutcome.bind_ok h2
        obtain ⟨ha0, _⟩ := bidir_sound hSig fuel hΓ a none (fun _ hE => nomatch hE) h1
        obtain ⟨hTaEq, _⟩ := whnfTy_sound hSig fuel (ha0.tyWf hSig) hwh
        split at h2
        · have ha := HasType.conv ha0 hTaEq
          have hCtx' : CtxWf S Φ (.snoc Γ (.el a)) := .snoc hΓ (.el ha)
          obtain ⟨Tb, h3, h4⟩ := CheckOutcome.bind_ok h2
          obtain ⟨Tb', hwhb, h4⟩ := CheckOutcome.bind_ok h4
          obtain ⟨hb0, _⟩ := bidir_sound hSig fuel hCtx' b none (fun _ hE => nomatch hE) h3
          obtain ⟨hTbEq, _⟩ := whnfTy_sound hSig fuel (hb0.tyWf hSig) hwhb
          split at h4
          · have hb := HasType.conv hb0 hTbEq
            exact finish_sound hSig fuel expected hExp (.cPi ha hb) h4
          · cases h4
        · cases h2
    | .cSigma a b =>
        rw [bidir_unfold] at h; dsimp only [bidirStep] at h
        obtain ⟨Ta, h1, h2⟩ := CheckOutcome.bind_ok h
        obtain ⟨Ta', hwh, h2⟩ := CheckOutcome.bind_ok h2
        obtain ⟨ha0, _⟩ := bidir_sound hSig fuel hΓ a none (fun _ hE => nomatch hE) h1
        obtain ⟨hTaEq, _⟩ := whnfTy_sound hSig fuel (ha0.tyWf hSig) hwh
        split at h2
        · have ha := HasType.conv ha0 hTaEq
          have hCtx' : CtxWf S Φ (.snoc Γ (.el a)) := .snoc hΓ (.el ha)
          obtain ⟨Tb, h3, h4⟩ := CheckOutcome.bind_ok h2
          obtain ⟨Tb', hwhb, h4⟩ := CheckOutcome.bind_ok h4
          obtain ⟨hb0, _⟩ := bidir_sound hSig fuel hCtx' b none (fun _ hE => nomatch hE) h3
          obtain ⟨hTbEq, _⟩ := whnfTy_sound hSig fuel (hb0.tyWf hSig) hwhb
          split at h4
          · have hb := HasType.conv hb0 hTbEq
            exact finish_sound hSig fuel expected hExp (.cSigma ha hb) h4
          · cases h4
        · cases h2
    | .cPathP a a0 a1 =>
        rw [bidir_unfold] at h; dsimp only [bidirStep] at h
        unfold_fast at h
        obtain ⟨Ta, h1, h2⟩ := CheckOutcome.bind_ok h
        obtain ⟨Ta', hwh, h2⟩ := CheckOutcome.bind_ok h2
        obtain ⟨ha0, _⟩ := bidir_sound hSig fuel hΓ.dshift a none (fun _ hE => nomatch hE) h1
        obtain ⟨hTaEq, _⟩ := whnfTy_sound hSig fuel (ha0.tyWf hSig) hwh
        split at h2
        · have ha := HasType.conv ha0 hTaEq
          obtain ⟨_, h3, h4⟩ := CheckOutcome.bind_ok h2
          obtain ⟨_, h5, h6⟩ := CheckOutcome.bind_ok h4
          obtain ⟨ha0', h0eq⟩ := bidir_sound hSig fuel hΓ a0 (some (.el (a.dsubst1 .zero)))
            (fun _ hE => by cases hE; exact .el (ha.dsubst1 .zero)) h3
          rw [h0eq _ rfl] at ha0'
          obtain ⟨ha1', h1eq⟩ := bidir_sound hSig fuel hΓ a1 (some (.el (a.dsubst1 .one)))
            (fun _ hE => by cases hE; exact .el (ha.dsubst1 .one)) h5
          rw [h1eq _ rfl] at ha1'
          exact finish_sound hSig fuel expected hExp (.cPathP ha ha0' ha1') h6
        · cases h2
    | .cGlue φ t e b =>
        rw [bidir_unfold] at h; dsimp only [bidirStep] at h
        obtain ⟨Tb, h1, h1'⟩ := CheckOutcome.bind_ok h
        obtain ⟨Tb', hwh, h2⟩ := CheckOutcome.bind_ok h1'
        have hb0 := (bidir_sound hSig fuel hΓ b none (fun _ hE => nomatch hE) h1).1
        have hTbEq := (whnfTy_sound hSig fuel (hb0.tyWf hSig) hwh).1
        split at h2
        · have hb := HasType.conv hb0 hTbEq
          obtain ⟨_, h3, h4⟩ := CheckOutcome.bind_ok h2
          obtain ⟨_, h5, h6⟩ := CheckOutcome.bind_ok h4
          obtain ⟨ht, hteq⟩ := bidir_sound hSig fuel (hΓ.faceCons φ) t (some (.u _))
            (fun _ hE => by cases hE; exact .u _ (hΓ.faceCons φ)) (mapMismatchToLevel_ok h3)
          rw [hteq _ rfl] at ht
          obtain ⟨he, heeq⟩ := bidir_sound hSig fuel (hΓ.faceCons φ) e (some (equivTy (.el t) (.el b)))
            (fun _ hE => by cases hE; exact equivTy_tyWf (.el ht) ((TyWf.el hb).faceCons φ)) h5
          rw [heeq _ rfl] at he
          exact finish_sound hSig fuel expected hExp (.cGlue ht hb he) h6
        · cases h2
    | .lift a =>
        rw [bidir_unfold] at h; dsimp only [bidirStep] at h
        obtain ⟨Ta, h1, h2⟩ := CheckOutcome.bind_ok h
        obtain ⟨Ta', hwh, h2⟩ := CheckOutcome.bind_ok h2
        obtain ⟨ha0, _⟩ := bidir_sound hSig fuel hΓ a none (fun _ hE => nomatch hE) h1
        obtain ⟨hTaEq, _⟩ := whnfTy_sound hSig fuel (ha0.tyWf hSig) hwh
        split at h2
        · exact finish_sound hSig fuel expected hExp (.lift (.conv ha0 hTaEq)) h2
        · cases h2
    | .glueTm φ U e B t a =>
        rw [bidir_unfold] at h; dsimp only [bidirStep] at h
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
        rw [bidir_unfold] at h; dsimp only [bidirStep] at h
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
        | none => rw [bidir_unfold] at h; dsimp only [bidirStep, withExpected] at h; cases h
        | some E =>
            rw [bidir_unfold] at h; dsimp only [bidirStep, withExpected] at h
            obtain ⟨E', hwh, h1⟩ := CheckOutcome.bind_ok h
            obtain ⟨hEEq, hE'⟩ := whnfTy_sound hSig fuel (hExp E rfl) hwh
            split at h1
            · cases h1
              cases hE' with
              | list hA =>
                  exact ⟨.conv (.nil hA) hEEq.sym, fun _ hE => by cases hE; rfl⟩
            · cases h1
    | .cons hd tl =>
        cases expected with
        | none => rw [bidir_unfold] at h; dsimp only [bidirStep, withExpected] at h; cases h
        | some E =>
            rw [bidir_unfold] at h; dsimp only [bidirStep, withExpected] at h
            obtain ⟨E', hwh, h1⟩ := CheckOutcome.bind_ok h
            obtain ⟨hEEq, hE'⟩ := whnfTy_sound hSig fuel (hExp E rfl) hwh
            split at h1
            · next A =>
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
            · cases h1
    | .listRec C z c xs =>
        rw [bidir_unfold] at h; dsimp only [bidirStep] at h
        unfold_fast at h
        obtain ⟨Txs, h1, h2⟩ := CheckOutcome.bind_ok h
        obtain ⟨Txs', hwh, h2⟩ := CheckOutcome.bind_ok h2
        obtain ⟨hxs0, _⟩ := bidir_sound hSig fuel hΓ xs none (fun _ hE => nomatch hE) h1
        obtain ⟨hTxsEq, hTxs'⟩ := whnfTy_sound hSig fuel (hxs0.tyWf hSig) hwh
        split at h2
        · next A =>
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
        · cases h2
    | .cList a =>
        rw [bidir_unfold] at h; dsimp only [bidirStep] at h
        obtain ⟨Ta, h1, h2⟩ := CheckOutcome.bind_ok h
        obtain ⟨Ta', hwh, h2⟩ := CheckOutcome.bind_ok h2
        obtain ⟨ha0, _⟩ := bidir_sound hSig fuel hΓ a none (fun _ hE => nomatch hE) h1
        obtain ⟨hTaEq, _⟩ := whnfTy_sound hSig fuel (ha0.tyWf hSig) hwh
        split at h2
        · exact finish_sound hSig fuel expected hExp (.cList (.conv ha0 hTaEq)) h2
        · cases h2
    | .base =>
        rw [bidir_unfold] at h; dsimp only [bidirStep] at h
        exact finish_sound hSig fuel expected hExp (.base hΓ) h
    | .loop r =>
        rw [bidir_unfold] at h; dsimp only [bidirStep] at h
        exact finish_sound hSig fuel expected hExp (.loop r hΓ) h
    | .s1Rec C b l x =>
        rw [bidir_unfold] at h; dsimp only [bidirStep] at h
        unfold_fast at h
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
        rw [bidir_unfold] at h; dsimp only [bidirStep] at h
        exact finish_sound hSig fuel expected hExp (.cS1 l hΓ) h
    | .north =>
        cases expected with
        | none => rw [bidir_unfold] at h; dsimp only [bidirStep, withExpected] at h; cases h
        | some E =>
            rw [bidir_unfold] at h; dsimp only [bidirStep, withExpected] at h
            obtain ⟨E', hwh, h1⟩ := CheckOutcome.bind_ok h
            obtain ⟨hEEq, hE'⟩ := whnfTy_sound hSig fuel (hExp E rfl) hwh
            split at h1
            · cases h1
              cases hE' with
              | susp hA =>
                  exact ⟨.conv (.north hA) hEEq.sym, fun _ hE => by cases hE; rfl⟩
            · cases h1
    | .south =>
        cases expected with
        | none => rw [bidir_unfold] at h; dsimp only [bidirStep, withExpected] at h; cases h
        | some E =>
            rw [bidir_unfold] at h; dsimp only [bidirStep, withExpected] at h
            obtain ⟨E', hwh, h1⟩ := CheckOutcome.bind_ok h
            obtain ⟨hEEq, hE'⟩ := whnfTy_sound hSig fuel (hExp E rfl) hwh
            split at h1
            · cases h1
              cases hE' with
              | susp hA =>
                  exact ⟨.conv (.south hA) hEEq.sym, fun _ hE => by cases hE; rfl⟩
            · cases h1
    | .merid a r =>
        cases expected with
        | none => rw [bidir_unfold] at h; dsimp only [bidirStep, withExpected] at h; cases h
        | some E =>
            rw [bidir_unfold] at h; dsimp only [bidirStep, withExpected] at h
            obtain ⟨E', hwh, h1⟩ := CheckOutcome.bind_ok h
            obtain ⟨hEEq, hE'⟩ := whnfTy_sound hSig fuel (hExp E rfl) hwh
            split at h1
            · next A =>
                obtain ⟨_, h2, h3⟩ := CheckOutcome.map_ok h1
                subst h3
                cases hE' with
                | susp hA =>
                    obtain ⟨ha, haeq⟩ := bidir_sound hSig fuel hΓ a (some A)
                      (fun _ hE => by cases hE; exact hA) h2
                    rw [haeq _ rfl] at ha
                    exact ⟨.conv (.merid r ha) hEEq.sym, fun _ hE => by cases hE; rfl⟩
            · cases h1
    | .suspRec C nTerm sTerm m x =>
        rw [bidir_unfold] at h; dsimp only [bidirStep] at h
        unfold_fast at h
        obtain ⟨Tx, h1, h2⟩ := CheckOutcome.bind_ok h
        obtain ⟨Tx', hwh, h2⟩ := CheckOutcome.bind_ok h2
        obtain ⟨hx0, _⟩ := bidir_sound hSig fuel hΓ x none (fun _ hE => nomatch hE) h1
        obtain ⟨hTxEq, hTx'⟩ := whnfTy_sound hSig fuel (hx0.tyWf hSig) hwh
        split at h2
        · next A =>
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
        · cases h2
    | .coeSusp A r r' b =>
        rw [bidir_unfold] at h; dsimp only [bidirStep] at h
        unfold_fast at h
        obtain ⟨_, h1, h2⟩ := CheckOutcome.bind_ok h
        obtain ⟨_, h3, h4⟩ := CheckOutcome.bind_ok h2
        have hA := checkTyWf_sound hSig fuel hΓ.dshift A h1
        obtain ⟨hb, hbeq⟩ := bidir_sound hSig fuel hΓ b (some (.susp (A.dsubst1 r)))
          (fun _ hE => by cases hE; exact .susp (hA.dsubst1 r)) h3
        rw [hbeq _ rfl] at hb
        exact finish_sound hSig fuel expected hExp (.coeSusp hA hb) h4
    | .cSusp a =>
        rw [bidir_unfold] at h; dsimp only [bidirStep] at h
        obtain ⟨Ta, h1, h2⟩ := CheckOutcome.bind_ok h
        obtain ⟨Ta', hwh, h2⟩ := CheckOutcome.bind_ok h2
        obtain ⟨ha0, _⟩ := bidir_sound hSig fuel hΓ a none (fun _ hE => nomatch hE) h1
        obtain ⟨hTaEq, _⟩ := whnfTy_sound hSig fuel (ha0.tyWf hSig) hwh
        split at h2
        · exact finish_sound hSig fuel expected hExp (.cSusp (.conv ha0 hTaEq)) h2
        · cases h2
    | .inTrunc a =>
        cases expected with
        | none => rw [bidir_unfold] at h; dsimp only [bidirStep, withExpected] at h; cases h
        | some E =>
            rw [bidir_unfold] at h; dsimp only [bidirStep, withExpected] at h
            obtain ⟨E', hwh, h1⟩ := CheckOutcome.bind_ok h
            obtain ⟨hEEq, hE'⟩ := whnfTy_sound hSig fuel (hExp E rfl) hwh
            split at h1
            · next A =>
                obtain ⟨_, h2, h3⟩ := CheckOutcome.map_ok h1
                subst h3
                cases hE' with
                | trunc hA =>
                    obtain ⟨ha, haeq⟩ := bidir_sound hSig fuel hΓ a (some A)
                      (fun _ hE => by cases hE; exact hA) h2
                    rw [haeq _ rfl] at ha
                    exact ⟨.conv (.inTrunc ha) hEEq.sym, fun _ hE => by cases hE; rfl⟩
            · cases h1
    | .squash x y r =>
        cases expected with
        | none => rw [bidir_unfold] at h; dsimp only [bidirStep, withExpected] at h; cases h
        | some E =>
            rw [bidir_unfold] at h; dsimp only [bidirStep, withExpected] at h
            obtain ⟨E', hwh, h1⟩ := CheckOutcome.bind_ok h
            obtain ⟨hEEq, hE'⟩ := whnfTy_sound hSig fuel (hExp E rfl) hwh
            split at h1
            · next A =>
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
            · cases h1
    | .truncRec C f sq x =>
        rw [bidir_unfold] at h; dsimp only [bidirStep] at h
        unfold_fast at h
        obtain ⟨Tx, h1, h2⟩ := CheckOutcome.bind_ok h
        obtain ⟨Tx', hwh, h2⟩ := CheckOutcome.bind_ok h2
        obtain ⟨hx0, _⟩ := bidir_sound hSig fuel hΓ x none (fun _ hE => nomatch hE) h1
        obtain ⟨hTxEq, hTx'⟩ := whnfTy_sound hSig fuel (hx0.tyWf hSig) hwh
        split at h2
        · next A =>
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
        · cases h2
    | .coeTrunc A r r' b =>
        rw [bidir_unfold] at h; dsimp only [bidirStep] at h
        unfold_fast at h
        obtain ⟨_, h1, h2⟩ := CheckOutcome.bind_ok h
        obtain ⟨_, h3, h4⟩ := CheckOutcome.bind_ok h2
        have hA := checkTyWf_sound hSig fuel hΓ.dshift A h1
        obtain ⟨hb, hbeq⟩ := bidir_sound hSig fuel hΓ b (some (.trunc (A.dsubst1 r)))
          (fun _ hE => by cases hE; exact .trunc (hA.dsubst1 r)) h3
        rw [hbeq _ rfl] at hb
        exact finish_sound hSig fuel expected hExp (.coeTrunc hA hb) h4
    | .cTrunc a =>
        rw [bidir_unfold] at h; dsimp only [bidirStep] at h
        obtain ⟨Ta, h1, h2⟩ := CheckOutcome.bind_ok h
        obtain ⟨Ta', hwh, h2⟩ := CheckOutcome.bind_ok h2
        obtain ⟨ha0, _⟩ := bidir_sound hSig fuel hΓ a none (fun _ hE => nomatch hE) h1
        obtain ⟨hTaEq, _⟩ := whnfTy_sound hSig fuel (ha0.tyWf hSig) hwh
        split at h2
        · exact finish_sound hSig fuel expected hExp (.cTrunc (.conv ha0 hTaEq)) h2
        · cases h2
    | .idIn φ p =>
        cases expected with
        | none => rw [bidir_unfold] at h; dsimp only [bidirStep, withExpected] at h; cases h
        | some E =>
            rw [bidir_unfold] at h; dsimp only [bidirStep, withExpected] at h
            unfold_fast at h
            obtain ⟨E', hwh, h1⟩ := CheckOutcome.bind_ok h
            obtain ⟨hEEq, hE'⟩ := whnfTy_sound hSig fuel (hExp E rfl) hwh
            cases E' with
            | id A a0 a1 =>
                obtain ⟨_, h2, h3⟩ := CheckOutcome.bind_ok h1
                obtain ⟨ok, h4, h5⟩ := CheckOutcome.bind_ok h3
                cases ok with
                | false => cases h5
                | true =>
                    cases h5
                    cases hE' with
                    | id hA ha0 ha1 =>
                        have hPathWf : TyWf S Φ Γ (.pathP A.dshift a0 a1) :=
                          .pathP hA.dshift (by rw [Ty.dsubst1_dshift]; exact ha0) (by rw [Ty.dsubst1_dshift]; exact ha1)
                        obtain ⟨hp, hpeq⟩ := bidir_sound hSig fuel hΓ p (some (.pathP A.dshift a0 a1))
                          (fun _ hE => by cases hE; exact hPathWf) h2
                        rw [hpeq _ rfl] at hp
                        have hp_app : HasType S (φ.dshift :: Φ.dshift) Γ.dshift (.papp p.dshift (.var 0)) A.dshift := by
                          have h' := HasType.papp (hp.dshift.faceCons φ.dshift) (.var 0)
                          have heq : (A.dshift.dsubst (DSub.lift DSub.shift)).dsubst1 (.var 0) = A.dshift := by
                            simp only [Ty.dsubst1, Ty.dshift, Ty.dsubst_comp]; congr 1
                          rw [heq] at h'; exact h'
                        have hc := convTm_sound hSig fuel hp_app (ha0.dshift.faceCons φ.dshift) h4
                        exact ⟨.conv (.idIn hA ha0 ha1 hp hc) hEEq.sym, fun _ hE => by cases hE; rfl⟩
            | _ => cases h1
    | .idRec A a0 C dTerm e =>
        rw [bidir_unfold] at h; dsimp only [bidirStep] at h
        unfold_fast at h
        obtain ⟨_, h1, h2⟩ := CheckOutcome.bind_ok h
        obtain ⟨_, h3, h4⟩ := CheckOutcome.bind_ok h2
        obtain ⟨_, h5, h6⟩ := CheckOutcome.bind_ok h4
        obtain ⟨_, h7, h8⟩ := CheckOutcome.bind_ok h6
        obtain ⟨Te, h9, h10⟩ := CheckOutcome.bind_ok h8
        obtain ⟨Te', hwh, h10⟩ := CheckOutcome.bind_ok h10
        have hA := checkTyWf_sound hSig fuel hΓ A h1
        obtain ⟨ha0, ha0eq⟩ := bidir_sound hSig fuel hΓ a0 (some A)
          (fun _ hE => by cases hE; exact hA) h3
        rw [ha0eq _ rfl] at ha0
        have hΓ1 : CtxWf S Φ (.snoc Γ A) := .snoc hΓ hA
        have hIdTy : TyWf S Φ (.snoc Γ A) (.id A.tshift a0.tshift (.var 0)) :=
          .id (hA.tshift hΓ hA) (ha0.tshift hΓ hA) (.var hΓ1 0)
        have hC := checkTyWf_sound hSig fuel (.snoc hΓ1 hIdTy) C h5
        have hCdWf : TyWf S Φ Γ (C.tsubst2 a0 (.reflId a0)) :=
          hC.tsubst2 hΓ ha0 (by rw [ty_id_motive_tsubst1]; exact HasType.reflId hA ha0)
        obtain ⟨hd, hdeq⟩ := bidir_sound hSig fuel hΓ dTerm (some (C.tsubst2 a0 (.reflId a0)))
          (fun _ hE => by cases hE; exact hCdWf) h7
        rw [hdeq _ rfl] at hd
        obtain ⟨he0, _⟩ := bidir_sound hSig fuel hΓ e none (fun _ hE => nomatch hE) h9
        obtain ⟨hTeEq, hTe'⟩ := whnfTy_sound hSig fuel (he0.tyWf hSig) hwh
        cases Te' with
        | id A' a0' a1 =>
            obtain ⟨okA, h11, h12⟩ := CheckOutcome.bind_ok h10
            cases okA with
            | false => cases h12
            | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h12
                obtain ⟨ok0, h13, h14⟩ := CheckOutcome.bind_ok h12
                cases ok0 with
                | false => cases h14
                | true =>
                    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h14
                    cases hTe' with
                    | id hA' ha0' ha1' =>
                        have hAA' := convTy_sound hSig fuel hA hA' h11
                        have h00' := convTm_sound hSig fuel ha0 (.conv ha0' hAA'.sym) h13
                        have ha1 : HasType S Φ Γ a1 A := .conv ha1' hAA'.sym
                        have hIdEq : TyEq S Φ Γ (.id A' a0' a1) (.id A a0 a1) :=
                          .id hAA'.sym (.conv h00'.sym hAA') (.refl ha1')
                        have he : HasType S Φ Γ e (.id A a0 a1) := .conv (.conv he0 hTeEq) hIdEq
                        exact finish_sound hSig fuel expected hExp (.idRec hA ha0 hC hd he) h14
        | _ => cases h10
    | .coeId A a0 a1 r r' b =>
        rw [bidir_unfold] at h; dsimp only [bidirStep] at h
        unfold_fast at h
        obtain ⟨_, h1, h2⟩ := CheckOutcome.bind_ok h
        obtain ⟨_, h3, h4⟩ := CheckOutcome.bind_ok h2
        obtain ⟨_, h5, h6⟩ := CheckOutcome.bind_ok h4
        obtain ⟨_, h7, h8⟩ := CheckOutcome.bind_ok h6
        have hA := checkTyWf_sound hSig fuel hΓ.dshift A h1
        obtain ⟨ha0, h0eq⟩ := bidir_sound hSig fuel hΓ.dshift a0 (some A)
          (fun _ hE => by cases hE; exact hA) h3
        rw [h0eq _ rfl] at ha0
        obtain ⟨ha1, h1eq⟩ := bidir_sound hSig fuel hΓ.dshift a1 (some A)
          (fun _ hE => by cases hE; exact hA) h5
        rw [h1eq _ rfl] at ha1
        obtain ⟨hb, hbeq⟩ := bidir_sound hSig fuel hΓ b (some (.id (A.dsubst1 r) (a0.dsubst1 r) (a1.dsubst1 r)))
          (fun _ hE => by cases hE; exact .id (hA.dsubst1 r) (ha0.dsubst1 r) (ha1.dsubst1 r)) h7
        rw [hbeq _ rfl] at hb
        exact finish_sound hSig fuel expected hExp (.coeId hA ha0 ha1 hb) h8
    | .cId a a0 a1 =>
        rw [bidir_unfold] at h; dsimp only [bidirStep] at h
        obtain ⟨Ta, h1, h2⟩ := CheckOutcome.bind_ok h
        obtain ⟨Ta', hwh, h2⟩ := CheckOutcome.bind_ok h2
        obtain ⟨ha0', _⟩ := bidir_sound hSig fuel hΓ a none (fun _ hE => nomatch hE) h1
        obtain ⟨hTaEq, _⟩ := whnfTy_sound hSig fuel (ha0'.tyWf hSig) hwh
        split at h2
        · have ha := HasType.conv ha0' hTaEq
          obtain ⟨_, h3, h4⟩ := CheckOutcome.bind_ok h2
          obtain ⟨_, h5, h6⟩ := CheckOutcome.bind_ok h4
          obtain ⟨ha0, h0eq⟩ := bidir_sound hSig fuel hΓ a0 (some (.el a))
            (fun _ hE => by cases hE; exact .el ha) h3
          rw [h0eq _ rfl] at ha0
          obtain ⟨ha1, h1eq⟩ := bidir_sound hSig fuel hΓ a1 (some (.el a))
            (fun _ hE => by cases hE; exact .el ha) h5
          rw [h1eq _ rfl] at ha1
          exact finish_sound hSig fuel expected hExp (.cId ha ha0 ha1) h6
        · cases h2
    | .quotIn a =>
        cases expected with
        | none => rw [bidir_unfold] at h; dsimp only [bidirStep, withExpected] at h; cases h
        | some E =>
            rw [bidir_unfold] at h; dsimp only [bidirStep, withExpected] at h
            obtain ⟨E', hwh, h1⟩ := CheckOutcome.bind_ok h
            obtain ⟨hEEq, hE'⟩ := whnfTy_sound hSig fuel (hExp E rfl) hwh
            cases E' with
            | quot A R =>
                obtain ⟨_, h2, h3⟩ := CheckOutcome.map_ok h1
                subst h3
                cases hE' with
                | quot hA hR =>
                    obtain ⟨ha, haeq⟩ := bidir_sound hSig fuel hΓ a (some A)
                      (fun _ hE => by cases hE; exact hA) h2
                    rw [haeq _ rfl] at ha
                    exact ⟨.conv (.quotIn hA hR ha) hEEq.sym, fun _ hE => by cases hE; rfl⟩
            | _ => cases h1
    | .quotEq a0 a1 rel r =>
        cases expected with
        | none => rw [bidir_unfold] at h; dsimp only [bidirStep, withExpected] at h; cases h
        | some E =>
            rw [bidir_unfold] at h; dsimp only [bidirStep, withExpected] at h
            unfold_fast at h
            obtain ⟨E', hwh, h1⟩ := CheckOutcome.bind_ok h
            obtain ⟨hEEq, hE'⟩ := whnfTy_sound hSig fuel (hExp E rfl) hwh
            cases E' with
            | quot A R =>
                obtain ⟨_, h2, h3⟩ := CheckOutcome.bind_ok h1
                obtain ⟨_, h4, h5⟩ := CheckOutcome.bind_ok h3
                obtain ⟨_, h6, h7⟩ := CheckOutcome.map_ok h5
                subst h7
                cases hE' with
                | quot hA hR =>
                    obtain ⟨ha0, h0eq⟩ := bidir_sound hSig fuel hΓ a0 (some A)
                      (fun _ hE => by cases hE; exact hA) h2
                    rw [h0eq _ rfl] at ha0
                    obtain ⟨ha1, h1eq⟩ := bidir_sound hSig fuel hΓ a1 (some A)
                      (fun _ hE => by cases hE; exact hA) h4
                    rw [h1eq _ rfl] at ha1
                    have hRwf : TyWf S Φ Γ (R.tsubst2 a0 a1) :=
                      hR.tsubst2 hΓ ha0 (by rw [Ty.tsubst1_tshift]; exact ha1)
                    obtain ⟨hrel, hreleq⟩ := bidir_sound hSig fuel hΓ rel (some (R.tsubst2 a0 a1))
                      (fun _ hE => by cases hE; exact hRwf) h6
                    rw [hreleq _ rfl] at hrel
                    exact ⟨.conv (.quotEq r hA hR ha0 ha1 hrel) hEEq.sym, fun _ hE => by cases hE; rfl⟩
            | _ => cases h1
    | .quotTrunc x y p q r s =>
        cases expected with
        | none => rw [bidir_unfold] at h; dsimp only [bidirStep, withExpected] at h; cases h
        | some E =>
            rw [bidir_unfold] at h; dsimp only [bidirStep, withExpected] at h
            unfold_fast at h
            obtain ⟨E', hwh, h1⟩ := CheckOutcome.bind_ok h
            obtain ⟨hEEq, hE'⟩ := whnfTy_sound hSig fuel (hExp E rfl) hwh
            cases E' with
            | quot A R =>
                obtain ⟨_, h2, h3⟩ := CheckOutcome.bind_ok h1
                obtain ⟨_, h4, h5⟩ := CheckOutcome.bind_ok h3
                obtain ⟨_, h6, h7⟩ := CheckOutcome.bind_ok h5
                obtain ⟨_, h8, h9⟩ := CheckOutcome.map_ok h7
                subst h9
                cases hE' with
                | quot hA hR =>
                    have hQ : TyWf S Φ Γ (.quot A R) := .quot hA hR
                    obtain ⟨hx, hxeq⟩ := bidir_sound hSig fuel hΓ x (some (.quot A R))
                      (fun _ hE => by cases hE; exact hQ) h2
                    rw [hxeq _ rfl] at hx
                    obtain ⟨hy, hyeq⟩ := bidir_sound hSig fuel hΓ y (some (.quot A R))
                      (fun _ hE => by cases hE; exact hQ) h4
                    rw [hyeq _ rfl] at hy
                    have hPathWf : TyWf S Φ Γ (.pathP (Ty.quot A R).dshift x y) :=
                      .pathP hQ.dshift (by rw [Ty.dsubst1_dshift]; exact hx) (by rw [Ty.dsubst1_dshift]; exact hy)
                    obtain ⟨hp, hpeq⟩ := bidir_sound hSig fuel hΓ p (some (.pathP (Ty.quot A R).dshift x y))
                      (fun _ hE => by cases hE; exact hPathWf) h6
                    rw [hpeq _ rfl] at hp
                    obtain ⟨hq, hqeq⟩ := bidir_sound hSig fuel hΓ q (some (.pathP (Ty.quot A R).dshift x y))
                      (fun _ hE => by cases hE; exact hPathWf) h8
                    rw [hqeq _ rfl] at hq
                    exact ⟨.conv (.quotTrunc r s hx hy hp hq) hEEq.sym, fun _ hE => by cases hE; rfl⟩
            | _ => cases h1
    | .quotRec C f eq tr x =>
        rw [bidir_unfold] at h; dsimp only [bidirStep] at h
        unfold_fast at h
        obtain ⟨Tx, h1, h2⟩ := CheckOutcome.bind_ok h
        obtain ⟨Tx', hwh, h2⟩ := CheckOutcome.bind_ok h2
        obtain ⟨hx0, _⟩ := bidir_sound hSig fuel hΓ x none (fun _ hE => nomatch hE) h1
        obtain ⟨hTxEq, hTx'⟩ := whnfTy_sound hSig fuel (hx0.tyWf hSig) hwh
        cases Tx' with
        | quot A R =>
            have hx : HasType S Φ Γ x (.quot A R) := .conv hx0 hTxEq
            cases hTx' with
            | quot hA hR =>
                obtain ⟨_, h3, h4⟩ := CheckOutcome.bind_ok h2
                obtain ⟨_, h5, h6⟩ := CheckOutcome.bind_ok h4
                obtain ⟨_, h7, h8⟩ := CheckOutcome.bind_ok h6
                obtain ⟨_, h9, h10⟩ := CheckOutcome.bind_ok h8
                have hC := checkTyWf_sound hSig fuel (.snoc hΓ (.quot hA hR)) C h3
                have hInCtx : CtxWf S Φ (.snoc Γ A) := .snoc hΓ hA
                have hInWf : TyWf S Φ (.snoc Γ A) (C.tsubst TSub.quotInSub) :=
                  hC.tsubst hInCtx (subValid_quotInSub hΓ hA hR)
                obtain ⟨hf, hfeq⟩ := bidir_sound hSig fuel hInCtx f
                  (some (C.tsubst TSub.quotInSub))
                  (fun _ hE => by cases hE; exact hInWf) h5
                rw [hfeq _ rfl] at hf
                have hEqWf : TyWf S Φ Γ (quotEqTy A R C f) :=
                  ((quotEqTy_tyEq hA hR hC (.refl hC) (.refl hf)).tyWfs hSig).1
                obtain ⟨heq, heqeq⟩ := bidir_sound hSig fuel hΓ eq (some (quotEqTy A R C f))
                  (fun _ hE => by cases hE; exact hEqWf) h7
                rw [heqeq _ rfl] at heq
                have hSetWf : TyWf S Φ Γ (quotSetTy A R C) :=
                  ((quotSetTy_tyEq hA hR hC (.refl hC)).tyWfs hSig).1
                obtain ⟨htr, htreq⟩ := bidir_sound hSig fuel hΓ tr (some (quotSetTy A R C))
                  (fun _ hE => by cases hE; exact hSetWf) h9
                rw [htreq _ rfl] at htr
                exact finish_sound hSig fuel expected hExp (.quotRec hA hR hC hf heq htr hx) h10
        | _ => cases h2
    | .coeQuot A R r r' b =>
        rw [bidir_unfold] at h; dsimp only [bidirStep] at h
        unfold_fast at h
        obtain ⟨_, h1, h2⟩ := CheckOutcome.bind_ok h
        obtain ⟨_, h3, h4⟩ := CheckOutcome.bind_ok h2
        obtain ⟨_, h5, h6⟩ := CheckOutcome.bind_ok h4
        have hA := checkTyWf_sound hSig fuel hΓ.dshift A h1
        have hAs := hA.tshift hΓ.dshift hA
        have hR := checkTyWf_sound hSig fuel (.snoc (.snoc hΓ.dshift hA) hAs) R h3
        have hQ : TyWf S Φ.dshift Γ.dshift (.quot A R) := .quot hA hR
        obtain ⟨hb, hbeq⟩ := bidir_sound hSig fuel hΓ b (some (.quot (A.dsubst1 r) (R.dsubst1 r)))
          (fun _ hE => by cases hE; exact hQ.dsubst1 r) h5
        rw [hbeq _ rfl] at hb
        exact finish_sound hSig fuel expected hExp (.coeQuot hA hR hb) h6
    | .cQuot a r =>
        rw [bidir_unfold] at h; dsimp only [bidirStep] at h
        unfold_fast at h
        obtain ⟨Ta, h1, h2⟩ := CheckOutcome.bind_ok h
        obtain ⟨Ta', hwh, h2⟩ := CheckOutcome.bind_ok h2
        obtain ⟨ha0, _⟩ := bidir_sound hSig fuel hΓ a none (fun _ hE => nomatch hE) h1
        obtain ⟨hTaEq, _⟩ := whnfTy_sound hSig fuel (ha0.tyWf hSig) hwh
        split at h2
        · have ha := HasType.conv ha0 hTaEq
          have hElA : TyWf S Φ Γ (.el a) := .el ha
          have hCtx1 : CtxWf S Φ (.snoc Γ (.el a)) := .snoc hΓ hElA
          have hCtx2 : CtxWf S Φ (.snoc (.snoc Γ (.el a)) (Ty.el a).tshift) :=
            .snoc hCtx1 (hElA.tshift hΓ hElA)
          obtain ⟨Tr, h3, h4⟩ := CheckOutcome.bind_ok h2
          obtain ⟨Tr', hwhr, h4⟩ := CheckOutcome.bind_ok h4
          obtain ⟨hr0, _⟩ := bidir_sound hSig fuel hCtx2 r none (fun _ hE => nomatch hE) h3
          obtain ⟨hTrEq, _⟩ := whnfTy_sound hSig fuel (hr0.tyWf hSig) hwhr
          split at h4
          · have hr := HasType.conv hr0 hTrEq
            exact finish_sound hSig fuel expected hExp (.cQuot ha hr) h4
          · cases h4
        · cases h2
    | .inlP a =>
        rw [bidir_unfold] at h; dsimp only [bidirStep] at h
        cases expected with
        | none => cases h
        | some E =>
            dsimp only [withExpected] at h
            obtain ⟨E', hwh, h1⟩ := CheckOutcome.bind_ok h
            obtain ⟨hEEq, hE'⟩ := whnfTy_sound hSig fuel (hExp E rfl) hwh
            cases E' with
            | pushout A B C f g =>
                cases hE' with
                | pushout hA hB hC hf hg =>
                    obtain ⟨_, h2, h3⟩ := CheckOutcome.map_ok h1
                    obtain ⟨ha, haeq⟩ := bidir_sound hSig fuel hΓ a (some A)
                      (fun _ hE => by cases hE; exact hA) h2
                    rw [haeq _ rfl] at ha
                    cases h3
                    exact ⟨.conv (.inlP hA hB hC hf hg ha) hEEq.sym, fun _ hE => by cases hE; rfl⟩
            | _ => cases h1
    | .inrP b =>
        rw [bidir_unfold] at h; dsimp only [bidirStep] at h
        cases expected with
        | none => cases h
        | some E =>
            dsimp only [withExpected] at h
            obtain ⟨E', hwh, h1⟩ := CheckOutcome.bind_ok h
            obtain ⟨hEEq, hE'⟩ := whnfTy_sound hSig fuel (hExp E rfl) hwh
            cases E' with
            | pushout A B C f g =>
                cases hE' with
                | pushout hA hB hC hf hg =>
                    obtain ⟨_, h2, h3⟩ := CheckOutcome.map_ok h1
                    obtain ⟨hb, hbeq⟩ := bidir_sound hSig fuel hΓ b (some B)
                      (fun _ hE => by cases hE; exact hB) h2
                    rw [hbeq _ rfl] at hb
                    cases h3
                    exact ⟨.conv (.inrP hA hB hC hf hg hb) hEEq.sym, fun _ hE => by cases hE; rfl⟩
            | _ => cases h1
    | .glueP f g c r =>
        rw [bidir_unfold] at h; dsimp only [bidirStep] at h
        unfold_fast at h
        cases expected with
        | none => cases h
        | some E =>
            dsimp only [withExpected] at h
            obtain ⟨E', hwh, h1⟩ := CheckOutcome.bind_ok h
            obtain ⟨hEEq, hE'⟩ := whnfTy_sound hSig fuel (hExp E rfl) hwh
            cases E' with
            | pushout A B C fE gE =>
                cases hE' with
                | pushout hA hB hC hfE hgE =>
                    obtain ⟨_, h2, h3⟩ := CheckOutcome.bind_ok h1
                    obtain ⟨_, h4, h5⟩ := CheckOutcome.bind_ok h3
                    obtain ⟨_, h6, h7⟩ := CheckOutcome.bind_ok h5
                    obtain ⟨okF, h8, h9⟩ := CheckOutcome.bind_ok h7
                    have hPiCA : TyWf S Φ Γ (.pi C A.tshift) := .pi hC (hC.tshift hΓ hA)
                    have hPiCB : TyWf S Φ Γ (.pi C B.tshift) := .pi hC (hC.tshift hΓ hB)
                    obtain ⟨hf, hfeq⟩ := bidir_sound hSig fuel hΓ f (some (.pi C A.tshift))
                      (fun _ hE => by cases hE; exact hPiCA) h2
                    rw [hfeq _ rfl] at hf
                    obtain ⟨hg, hgeq⟩ := bidir_sound hSig fuel hΓ g (some (.pi C B.tshift))
                      (fun _ hE => by cases hE; exact hPiCB) h4
                    rw [hgeq _ rfl] at hg
                    obtain ⟨hc, hceq⟩ := bidir_sound hSig fuel hΓ c (some C)
                      (fun _ hE => by cases hE; exact hC) h6
                    rw [hceq _ rfl] at hc
                    cases okF with
                    | false => cases h9
                    | true =>
                        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h9
                        obtain ⟨okG, h10, h11⟩ := CheckOutcome.bind_ok h9
                        cases okG with
                        | false => cases h11
                        | true =>
                            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h11
                            cases h11
                            have hFEq : TmEq S Φ Γ f fE (.pi C A.tshift) :=
                              convTm_sound hSig fuel hf hfE h8
                            have hGEq : TmEq S Φ Γ g gE (.pi C B.tshift) :=
                              convTm_sound hSig fuel hg hgE h10
                            have hPushEq : TyEq S Φ Γ (.pushout A B C f g) (.pushout A B C fE gE) :=
                              .pushout (.refl hA) (.refl hB) (.refl hC) hFEq hGEq
                            exact ⟨.conv (.conv (.glueP r hA hB hC hf hg hc) hPushEq) hEEq.sym,
                              fun _ hE => by cases hE; rfl⟩
            | _ => cases h1
    | .pushoutRec M fl fr fg x =>
        rw [bidir_unfold] at h; dsimp only [bidirStep] at h
        unfold_fast at h
        obtain ⟨Tx, h1, h2⟩ := CheckOutcome.bind_ok h
        obtain ⟨Tx', hwh, h2⟩ := CheckOutcome.bind_ok h2
        obtain ⟨hx0, _⟩ := bidir_sound hSig fuel hΓ x none (fun _ hE => nomatch hE) h1
        obtain ⟨hTxEq, hTx'⟩ := whnfTy_sound hSig fuel (hx0.tyWf hSig) hwh
        cases Tx' with
        | pushout A B C f g =>
            have hx : HasType S Φ Γ x (.pushout A B C f g) := .conv hx0 hTxEq
            cases hTx' with
            | pushout hA hB hC hf hg =>
                obtain ⟨_, h3, h4⟩ := CheckOutcome.bind_ok h2
                obtain ⟨_, h5, h6⟩ := CheckOutcome.bind_ok h4
                obtain ⟨_, h7, h8⟩ := CheckOutcome.bind_ok h6
                obtain ⟨_, h9, h10⟩ := CheckOutcome.bind_ok h8
                obtain ⟨ok0, h11, h12⟩ := CheckOutcome.bind_ok h10
                have hM := checkTyWf_sound hSig fuel (.snoc hΓ (.pushout hA hB hC hf hg)) M h3
                have hInlWf : TyWf S Φ (.snoc Γ A) (M.tsubst TSub.inlPSub) :=
                  hM.tsubst (.snoc hΓ hA) (SubValid.inlPSub hA hB hC hf hg)
                have hInrWf : TyWf S Φ (.snoc Γ B) (M.tsubst TSub.inrPSub) :=
                  hM.tsubst (.snoc hΓ hB) (SubValid.inrPSub hA hB hC hf hg)
                have hGlueWf : TyWf S Φ.dshift (.snoc Γ.dshift C.dshift)
                    (M.dshift.tsubst (TSub.gluePSub f g)) :=
                  hM.dshift.tsubst (.snoc hΓ.dshift hC.dshift) (SubValid.gluePSub hA hB hC hf hg)
                obtain ⟨hfl, hfleq⟩ := bidir_sound hSig fuel (.snoc hΓ hA) fl
                  (some (M.tsubst TSub.inlPSub)) (fun _ hE => by cases hE; exact hInlWf) h5
                rw [hfleq _ rfl] at hfl
                obtain ⟨hfr, hfreq⟩ := bidir_sound hSig fuel (.snoc hΓ hB) fr
                  (some (M.tsubst TSub.inrPSub)) (fun _ hE => by cases hE; exact hInrWf) h7
                rw [hfreq _ rfl] at hfr
                obtain ⟨hfg, hfgeq⟩ := bidir_sound hSig fuel (.snoc hΓ.dshift hC.dshift) fg
                  (some (M.dshift.tsubst (TSub.gluePSub f g)))
                  (fun _ hE => by cases hE; exact hGlueWf) h9
                rw [hfgeq _ rfl] at hfg
                cases ok0 with
                | false => cases h12
                | true =>
                    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h12
                    obtain ⟨ok1, h13, h14⟩ := CheckOutcome.bind_ok h12
                    cases ok1 with
                    | false => cases h14
                    | true =>
                        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h14
                        have hfg0Ty : HasType S Φ (.snoc Γ C) (fg.dsubst1 .zero)
                            ((M.tsubst TSub.inlPSub).tsubst (TSub.appVarSub f)) :=
                          .conv (hfg.dsubst1 .zero) (ty_gluePSub_zero_tyEq hA hB hC hf hg hM)
                        have hflAppTy : HasType S Φ (.snoc Γ C) (fl.tsubst (TSub.appVarSub f))
                            ((M.tsubst TSub.inlPSub).tsubst (TSub.appVarSub f)) :=
                          hfl.tsubst (.snoc hΓ hC) (SubValid.appVarSub hC hf)
                        have hfg0 : TmEq S Φ (.snoc Γ C) (fg.dsubst1 .zero)
                            (fl.tsubst (TSub.appVarSub f))
                            ((M.tsubst TSub.inlPSub).tsubst (TSub.appVarSub f)) :=
                          convTm_sound hSig fuel hfg0Ty hflAppTy h11
                        have hfg1Ty : HasType S Φ (.snoc Γ C) (fg.dsubst1 .one)
                            ((M.tsubst TSub.inrPSub).tsubst (TSub.appVarSub g)) :=
                          .conv (hfg.dsubst1 .one) (ty_gluePSub_one_tyEq hA hB hC hf hg hM)
                        have hfrAppTy : HasType S Φ (.snoc Γ C) (fr.tsubst (TSub.appVarSub g))
                            ((M.tsubst TSub.inrPSub).tsubst (TSub.appVarSub g)) :=
                          hfr.tsubst (.snoc hΓ hC) (SubValid.appVarSub hC hg)
                        have hfg1 : TmEq S Φ (.snoc Γ C) (fg.dsubst1 .one)
                            (fr.tsubst (TSub.appVarSub g))
                            ((M.tsubst TSub.inrPSub).tsubst (TSub.appVarSub g)) :=
                          convTm_sound hSig fuel hfg1Ty hfrAppTy h13
                        exact finish_sound hSig fuel expected hExp
                          (.pushoutRec hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1 hx) h14
        | _ => cases h2
    | .coePushout A B C f g r r' b =>
        rw [bidir_unfold] at h; dsimp only [bidirStep] at h
        unfold_fast at h
        obtain ⟨_, h1, h2⟩ := CheckOutcome.bind_ok h
        obtain ⟨_, h3, h4⟩ := CheckOutcome.bind_ok h2
        obtain ⟨_, h5, h6⟩ := CheckOutcome.bind_ok h4
        obtain ⟨_, h7, h8⟩ := CheckOutcome.bind_ok h6
        obtain ⟨_, h9, h10⟩ := CheckOutcome.bind_ok h8
        obtain ⟨_, h11, h12⟩ := CheckOutcome.bind_ok h10
        have hA := checkTyWf_sound hSig fuel hΓ.dshift A h1
        have hB := checkTyWf_sound hSig fuel hΓ.dshift B h3
        have hC := checkTyWf_sound hSig fuel hΓ.dshift C h5
        have hPiCA : TyWf S Φ.dshift Γ.dshift (.pi C A.tshift) := .pi hC (hC.tshift hΓ.dshift hA)
        have hPiCB : TyWf S Φ.dshift Γ.dshift (.pi C B.tshift) := .pi hC (hC.tshift hΓ.dshift hB)
        obtain ⟨hf, hfeq⟩ := bidir_sound hSig fuel hΓ.dshift f (some (.pi C A.tshift))
          (fun _ hE => by cases hE; exact hPiCA) h7
        rw [hfeq _ rfl] at hf
        obtain ⟨hg, hgeq⟩ := bidir_sound hSig fuel hΓ.dshift g (some (.pi C B.tshift))
          (fun _ hE => by cases hE; exact hPiCB) h9
        rw [hgeq _ rfl] at hg
        have hP : TyWf S Φ.dshift Γ.dshift (.pushout A B C f g) := .pushout hA hB hC hf hg
        obtain ⟨hb, hbeq⟩ := bidir_sound hSig fuel hΓ b
          (some (.pushout (A.dsubst1 r) (B.dsubst1 r) (C.dsubst1 r) (f.dsubst1 r) (g.dsubst1 r)))
          (fun _ hE => by cases hE; exact hP.dsubst1 r) h11
        rw [hbeq _ rfl] at hb
        exact finish_sound hSig fuel expected hExp (.coePushout hA hB hC hf hg hb) h12
    | .coeHit (.leaf _) _ _ _ | .coeHit (.unOp .list _) _ _ _ | .coeHit (.sum _ _) _ _ _
    | .coeHit (.binder _ _ _) _ _ _ | .coeHit (.pathP _ _ _) _ _ _ | .coeHit (.el _) _ _ _
    | .coeHit (.glue _ _ _ _) _ _ _ =>
        rw [bidir_unfold] at h; dsimp only [bidirStep] at h; cases h
    | .cPushout a b c f g =>
        rw [bidir_unfold] at h; dsimp only [bidirStep] at h
        unfold_fast at h
        obtain ⟨Ta, h1, h2⟩ := CheckOutcome.bind_ok h
        obtain ⟨Ta', hwhA, h2⟩ := CheckOutcome.bind_ok h2
        obtain ⟨ha0, _⟩ := bidir_sound hSig fuel hΓ a none (fun _ hE => nomatch hE) h1
        obtain ⟨hTaEq, _⟩ := whnfTy_sound hSig fuel (ha0.tyWf hSig) hwhA
        split at h2
        · have ha := HasType.conv ha0 hTaEq
          obtain ⟨Tb, h3, h4⟩ := CheckOutcome.bind_ok h2
          obtain ⟨Tb', hwhB, h4⟩ := CheckOutcome.bind_ok h4
          obtain ⟨hb0, _⟩ := bidir_sound hSig fuel hΓ b none (fun _ hE => nomatch hE) h3
          obtain ⟨hTbEq, _⟩ := whnfTy_sound hSig fuel (hb0.tyWf hSig) hwhB
          split at h4
          · have hb := HasType.conv hb0 hTbEq
            obtain ⟨Tc, h5, h6⟩ := CheckOutcome.bind_ok h4
            obtain ⟨Tc', hwhC, h6⟩ := CheckOutcome.bind_ok h6
            obtain ⟨hc0, _⟩ := bidir_sound hSig fuel hΓ c none (fun _ hE => nomatch hE) h5
            obtain ⟨hTcEq, _⟩ := whnfTy_sound hSig fuel (hc0.tyWf hSig) hwhC
            split at h6
            · have hc := HasType.conv hc0 hTcEq
              obtain ⟨_, h7, h8⟩ := CheckOutcome.bind_ok h6
              obtain ⟨_, h9, h10⟩ := CheckOutcome.bind_ok h8
              have hElA : TyWf S Φ Γ (.el a) := .el ha
              have hElB : TyWf S Φ Γ (.el b) := .el hb
              have hElC : TyWf S Φ Γ (.el c) := .el hc
              have hPiCA : TyWf S Φ Γ (.pi (.el c) (Ty.el a).tshift) := .pi hElC (hElC.tshift hΓ hElA)
              have hPiCB : TyWf S Φ Γ (.pi (.el c) (Ty.el b).tshift) := .pi hElC (hElC.tshift hΓ hElB)
              obtain ⟨hf, hfeq⟩ := bidir_sound hSig fuel hΓ f (some (.pi (.el c) (Ty.el a).tshift))
                (fun _ hE => by cases hE; exact hPiCA) h7
              rw [hfeq _ rfl] at hf
              obtain ⟨hg, hgeq⟩ := bidir_sound hSig fuel hΓ g (some (.pi (.el c) (Ty.el b).tshift))
                (fun _ hE => by cases hE; exact hPiCB) h9
              rw [hgeq _ rfl] at hg
              exact finish_sound hSig fuel expected hExp (.cPushout ha hb hc hf hg) h10
            · cases h6
          · cases h4
        · cases h2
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

theorem checkSigAux_sound (fuel : Nat) :
    ∀ {ds : List Decl} {acc : Sig},
      SigWf acc → checkSigAux fuel acc ds = .ok () → SigWf (acc.appendList ds)
  | [], _, hAcc, _ => hAcc
  | d :: ds, acc, hAcc, h => by
      simp only [checkSigAux] at h
      obtain ⟨_, h1, h2⟩ := CheckOutcome.bind_ok h
      exact checkSigAux_sound fuel (acc := acc.snoc d) (checkDecl_sound hAcc fuel d h1) h2

theorem checkSig_sound (fuel : Nat) {S : Sig} (h : checkSig fuel S = .ok ()) : SigWf S := by
  have hwf := checkSigAux_sound fuel .nil h
  rwa [Sig.nil_appendList_toList] at hwf

end Feijoa.Kernel
