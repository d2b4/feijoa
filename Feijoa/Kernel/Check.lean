import Feijoa.Kernel.Conv

/-!
# Fragment `F2` Verified Bidirectional Type Checker (`Feijoa.Kernel.Check`)

Provides total, fuel-bounded, structurally recursive bidirectional type checking
and global signature verification for Fragment `F2`:
- `checkTyWf` (`TyWf` checker under face context `Φ`)
- `bidir`, `inferType`, `checkType` (`HasType` synthesis and checking, including
  `abort`, `split`, `com`, and `fhcom`)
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

  /-- Single-pass structural bidirectional typing (`none` = infer, `some E` = check against `E`).
      When `expected = some E` and `bidir` returns `.ok T`, `T = E`. -/
  def bidir (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) :
      Tm d n → Option (Ty d n) → CheckOutcome (Ty d n)
    | .var x, expected =>
        finish fuel S Φ Γ expected (Γ.lookup x)
    | .const c, expected =>
        match S.lookup c with
        | some decl => finish fuel S Φ Γ expected decl.ty.closedShift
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
    | .inl t, some (.sum A B) =>
        (bidir fuel S Φ Γ t (some A)).map fun _ => .sum A B
    | .inl _, some _ => .error .notSum
    | .inl _, none => .error .cannotInfer
    | .inr u, some (.sum A B) =>
        (bidir fuel S Φ Γ u (some B)).map fun _ => .sum A B
    | .inr _, some _ => .error .notSum
    | .inr _, none => .error .cannotInfer
    | .sumRec C u v t, expected =>
        (bidir fuel S Φ Γ t none).bind fun Tt =>
          match Tt with
          | .sum A B =>
              (checkTyWf fuel S Φ (.snoc Γ (.sum A B)) C).bind fun _ =>
              (bidir fuel S Φ (.snoc Γ A) u (some (C.tsubst TSub.inlSub))).bind fun _ =>
              (bidir fuel S Φ (.snoc Γ B) v (some (C.tsubst TSub.inrSub))).bind fun _ =>
              finish fuel S Φ Γ expected (C.tsubst1 t)
          | _ => .error .notSum
    | .lam A t, none =>
        (checkTyWf fuel S Φ Γ A).bind fun _ =>
        (bidir fuel S Φ (.snoc Γ A) t none).map fun B => .pi A B
    | .lam A t, some (.pi A' B') =>
        (checkTyWf fuel S Φ Γ A).bind fun _ =>
        (convTy fuel S Φ Γ A A').bind fun eq =>
          if eq then
            (bidir fuel S Φ (.snoc Γ A) t (some B')).map fun _ => .pi A' B'
          else
            .error .typeMismatch
    | .lam _ _, some _ => .error .notPi
    | .app f u, expected =>
        (bidir fuel S Φ Γ f none).bind fun Tf =>
          match Tf with
          | .pi A B =>
              (bidir fuel S Φ Γ u (some A)).bind fun _ =>
              finish fuel S Φ Γ expected (B.tsubst1 u)
          | _ => .error .notPi
    | .pair t u, some (.sigma A B) =>
        (bidir fuel S Φ Γ t (some A)).bind fun _ =>
        (bidir fuel S Φ Γ u (some (B.tsubst1 t))).map fun _ => .sigma A B
    | .pair _ _, some _ => .error .notSigma
    | .pair _ _, none => .error .cannotInfer
    | .fst p, expected =>
        (bidir fuel S Φ Γ p none).bind fun Tp =>
          match Tp with
          | .sigma A _ => finish fuel S Φ Γ expected A
          | _ => .error .notSigma
    | .snd p, expected =>
        (bidir fuel S Φ Γ p none).bind fun Tp =>
          match Tp with
          | .sigma _ B => finish fuel S Φ Γ expected (B.tsubst1 (.fst p))
          | _ => .error .notSigma
    | .plam t, some (.pathP A a0 a1) =>
        (bidir fuel S Φ.dshift Γ.dshift t (some A)).bind fun _ =>
        (convTm fuel S Φ Γ (t.dsubst1 .zero) a0 (A.dsubst1 .zero)).bind fun ok0 =>
          if ok0 then
            (convTm fuel S Φ Γ (t.dsubst1 .one) a1 (A.dsubst1 .one)).bind fun ok1 =>
              if ok1 then
                .ok (.pathP A a0 a1)
              else
                .error .rightBoundaryMismatch
          else
            .error .leftBoundaryMismatch
    | .plam _, some _ => .error .notPathP
    | .plam _, none => .error .cannotInfer
    | .papp p r, expected =>
        (bidir fuel S Φ Γ p none).bind fun Tp =>
          match Tp with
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
        if A.isDiscreteHead then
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

  theorem bidir_sound {S : Sig} (hSig : SigWf S) (fuel : Nat) {d n : Nat}
      {Φ : FaceCtx d} {Γ : Ctx d n} (hΓ : CtxWf S Φ Γ) (t : Tm d n)
      (expected : Option (Ty d n)) (hExp : ∀ E, expected = some E → TyWf S Φ Γ E)
      {T : Ty d n} (h : bidir fuel S Φ Γ t expected = .ok T) :
      HasType S Φ Γ t T ∧ (∀ E, expected = some E → T = E) := by
    match t with
    | .var x =>
        simp only [bidir] at h
        exact finish_sound hSig fuel expected hExp (.var hΓ x) h
    | .const c =>
        simp only [bidir] at h
        cases hlu : S.lookup c with
        | none => rw [hlu] at h; cases h
        | some decl =>
            rw [hlu] at h
            exact finish_sound hSig fuel expected hExp (.const hΓ hlu) h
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
            cases E with
            | sum A B =>
                simp only [bidir] at h
                obtain ⟨_, h1, h2⟩ := CheckOutcome.map_ok h
                subst h2
                cases hExp (.sum A B) rfl with
                | sum hA hB =>
                    obtain ⟨ht, hteq⟩ := bidir_sound hSig fuel hΓ t (some A)
                      (fun _ hE => by cases hE; exact hA) h1
                    rw [hteq _ rfl] at ht
                    exact ⟨.inl hA hB ht, fun _ hE => by cases hE; rfl⟩
            | empty | unit | bool | nat | pi _ _ | sigma _ _ | pathP _ _ _ =>
                simp only [bidir] at h; cases h
    | .inr u =>
        cases expected with
        | none => simp only [bidir] at h; cases h
        | some E =>
            cases E with
            | sum A B =>
                simp only [bidir] at h
                obtain ⟨_, h1, h2⟩ := CheckOutcome.map_ok h
                subst h2
                cases hExp (.sum A B) rfl with
                | sum hA hB =>
                    obtain ⟨hu, hueq⟩ := bidir_sound hSig fuel hΓ u (some B)
                      (fun _ hE => by cases hE; exact hB) h1
                    rw [hueq _ rfl] at hu
                    exact ⟨.inr hA hB hu, fun _ hE => by cases hE; rfl⟩
            | empty | unit | bool | nat | pi _ _ | sigma _ _ | pathP _ _ _ =>
                simp only [bidir] at h; cases h
    | .sumRec C u v t =>
        simp only [bidir] at h
        obtain ⟨Tt, h1, h2⟩ := CheckOutcome.bind_ok h
        obtain ⟨ht, _⟩ := bidir_sound hSig fuel hΓ t none (fun _ hE => nomatch hE) h1
        cases Tt with
        | sum A B =>
            cases ht.tyWf hSig with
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
        | empty | unit | bool | nat | pi _ _ | sigma _ _ | pathP _ _ _ => cases h2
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
            cases E with
            | pi A' B' =>
                simp only [bidir] at h
                obtain ⟨_, h1, h2⟩ := CheckOutcome.bind_ok h
                obtain ⟨eq, h3, h4⟩ := CheckOutcome.bind_ok h2
                cases eq
                · cases h4
                · obtain ⟨_, h5, h6⟩ := CheckOutcome.map_ok h4
                  subst h6
                  have hA := checkTyWf_sound hSig fuel hΓ A h1
                  cases hExp (.pi A' B') rfl with
                  | pi hA' hB' =>
                      have hAeq := convTy_sound hSig fuel hA hA' h3
                      have hB'_A : TyWf S Φ (.snoc Γ A) B' := hB'.ctxConv1 hA hAeq
                      obtain ⟨ht, hteq⟩ := bidir_sound hSig fuel (.snoc hΓ hA) t (some B')
                        (fun _ hE => by cases hE; exact hB'_A) h5
                      rw [hteq _ rfl] at ht
                      have hPiEq : TyEq S Φ Γ (.pi A B') (.pi A' B') :=
                        .pi hA hAeq (.refl hB'_A)
                      exact ⟨.conv (.lam hA ht) hPiEq, fun _ hE => by cases hE; rfl⟩
            | empty | unit | bool | nat | sum _ _ | sigma _ _ | pathP _ _ _ =>
                simp only [bidir] at h; cases h
    | .app f u =>
        simp only [bidir] at h
        obtain ⟨Tf, h1, h2⟩ := CheckOutcome.bind_ok h
        obtain ⟨hf, _⟩ := bidir_sound hSig fuel hΓ f none (fun _ hE => nomatch hE) h1
        cases Tf with
        | pi A B =>
            cases hf.tyWf hSig with
            | pi hA _ =>
                obtain ⟨_, h3, h4⟩ := CheckOutcome.bind_ok h2
                obtain ⟨hu, hueq⟩ := bidir_sound hSig fuel hΓ u (some A)
                  (fun _ hE => by cases hE; exact hA) h3
                rw [hueq _ rfl] at hu
                exact finish_sound hSig fuel expected hExp (.app hf hu) h4
        | empty | unit | bool | nat | sum _ _ | sigma _ _ | pathP _ _ _ => cases h2
    | .pair t u =>
        cases expected with
        | none => simp only [bidir] at h; cases h
        | some E =>
            cases E with
            | sigma A B =>
                simp only [bidir] at h
                obtain ⟨_, h1, h2⟩ := CheckOutcome.bind_ok h
                obtain ⟨_, h3, h4⟩ := CheckOutcome.map_ok h2
                subst h4
                cases hExp (.sigma A B) rfl with
                | sigma hA hB =>
                    obtain ⟨ht, hteq⟩ := bidir_sound hSig fuel hΓ t (some A)
                      (fun _ hE => by cases hE; exact hA) h1
                    rw [hteq _ rfl] at ht
                    have hBtWf : TyWf S Φ Γ (B.tsubst1 t) := hB.tsubst1 hΓ ht
                    obtain ⟨hu, hueq⟩ := bidir_sound hSig fuel hΓ u (some (B.tsubst1 t))
                      (fun _ hE => by cases hE; exact hBtWf) h3
                    rw [hueq _ rfl] at hu
                    exact ⟨.pair hA hB ht hu, fun _ hE => by cases hE; rfl⟩
            | empty | unit | bool | nat | sum _ _ | pi _ _ | pathP _ _ _ =>
                simp only [bidir] at h; cases h
    | .fst p =>
        simp only [bidir] at h
        obtain ⟨Tp, h1, h2⟩ := CheckOutcome.bind_ok h
        obtain ⟨hp, _⟩ := bidir_sound hSig fuel hΓ p none (fun _ hE => nomatch hE) h1
        cases Tp with
        | sigma A B =>
            exact finish_sound hSig fuel expected hExp (.fst hp) h2
        | empty | unit | bool | nat | sum _ _ | pi _ _ | pathP _ _ _ => cases h2
    | .snd p =>
        simp only [bidir] at h
        obtain ⟨Tp, h1, h2⟩ := CheckOutcome.bind_ok h
        obtain ⟨hp, _⟩ := bidir_sound hSig fuel hΓ p none (fun _ hE => nomatch hE) h1
        cases Tp with
        | sigma A B =>
            exact finish_sound hSig fuel expected hExp (.snd hp) h2
        | empty | unit | bool | nat | sum _ _ | pi _ _ | pathP _ _ _ => cases h2
    | .plam t =>
        cases expected with
        | none => simp only [bidir] at h; cases h
        | some E =>
            cases E with
            | pathP A a0 a1 =>
                simp only [bidir] at h
                obtain ⟨_, h1, h2⟩ := CheckOutcome.bind_ok h
                obtain ⟨ok0, h3, h4⟩ := CheckOutcome.bind_ok h2
                cases ok0
                · cases h4
                · obtain ⟨ok1, h5, h6⟩ := CheckOutcome.bind_ok h4
                  cases ok1
                  · cases h6
                  · cases h6
                    cases hExp (.pathP A a0 a1) rfl with
                    | pathP hA ha0 ha1 =>
                        obtain ⟨ht, hteq⟩ := bidir_sound hSig fuel hΓ.dshift t (some A)
                          (fun _ hE => by cases hE; exact hA) h1
                        rw [hteq _ rfl] at ht
                        have h0 := convTm_sound hSig fuel (ht.dsubst1 .zero) ha0 h3
                        have h1' := convTm_sound hSig fuel (ht.dsubst1 .one) ha1 h5
                        exact ⟨.plam hA ht h0 h1', fun _ hE => by cases hE; rfl⟩
            | empty | unit | bool | nat | sum _ _ | pi _ _ | sigma _ _ =>
                simp only [bidir] at h; cases h
    | .papp p r =>
        simp only [bidir] at h
        obtain ⟨Tp, h1, h2⟩ := CheckOutcome.bind_ok h
        obtain ⟨hp, _⟩ := bidir_sound hSig fuel hΓ p none (fun _ hE => nomatch hE) h1
        cases Tp with
        | pathP A a0 a1 =>
            exact finish_sound hSig fuel expected hExp (.papp hp r) h2
        | empty | unit | bool | nat | sum _ _ | pi _ _ | sigma _ _ => cases h2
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
        cases hd : A.isDiscreteHead with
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
  obtain ⟨_, h1, h2⟩ := CheckOutcome.bind_ok h
  have hTy := checkTyWf_sound hSig fuel .nil d.ty h1
  cases d with
  | mk ty kind =>
      cases kind with
      | defDecl body =>
          exact .defDecl hSig hTy (checkType_sound hSig fuel .nil hTy h2)
      | opaqueDecl body =>
          exact .opaqueDecl hSig hTy (checkType_sound hSig fuel .nil hTy h2)
      | axiomDecl =>
          exact .axiomDecl hSig hTy

theorem checkSig_sound (fuel : Nat) : ∀ {S : Sig}, checkSig fuel S = .ok () → SigWf S
  | .nil, _ => .nil
  | .snoc S d, h => by
      simp only [checkSig] at h
      obtain ⟨_, h1, h2⟩ := CheckOutcome.bind_ok h
      exact checkDecl_sound (checkSig_sound fuel h1) fuel d h2

end Feijoa.Kernel
