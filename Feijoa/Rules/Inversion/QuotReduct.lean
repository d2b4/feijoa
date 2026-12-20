module

public import Feijoa.Rules.Inversion.KanReduct

@[expose] public section

namespace Feijoa.Rules

open Feijoa.Syntax

/-! ### `F6a` Helper Typing & Presupposition: Set Quotients (`Quot A R`) -/

theorem TyWf.dsubst1_snoc2 {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {R : Ty (d + 1) (n + 2)}
    (hR : TyWf S Φ.dshift (.snoc (.snoc Γ.dshift A) A.tshift) R) (r : Dim d) :
    TyWf S Φ (.snoc (.snoc Γ (A.dsubst1 r)) (A.dsubst1 r).tshift) (R.dsubst1 r) := by
  have h := hR.dsubst (DSub.single r)
  rw [faceCtx_dsubst1_dshift] at h
  simp only [Ctx.dsubst, Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id,
    Ty.tshift, Ty.dsubst_tren_comm] at h
  exact h

theorem TyEq.dsubst1_snoc2 {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {R1 R2 : Ty (d + 1) (n + 2)}
    (hR : TyEq S Φ.dshift (.snoc (.snoc Γ.dshift A) A.tshift) R1 R2) (r : Dim d) :
    TyEq S Φ (.snoc (.snoc Γ (A.dsubst1 r)) (A.dsubst1 r).tshift) (R1.dsubst1 r) (R2.dsubst1 r) := by
  have h := hR.dsubst (DSub.single r)
  rw [faceCtx_dsubst1_dshift] at h
  simp only [Ctx.dsubst, Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id,
    Ty.tshift, Ty.dsubst_tren_comm] at h
  exact h

theorem TyWf.dsubst1_cong_snoc2 {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {R : Ty (d + 1) (n + 2)} {r1 r2 : Dim d}
    (hR : TyWf S Φ.dshift (.snoc (.snoc Γ.dshift A) A.tshift) R)
    (hr : CofEntails Φ (.ceq r1 r2)) :
    TyEq S Φ (.snoc (.snoc Γ (A.dsubst1 r1)) (A.dsubst1 r1).tshift) (R.dsubst1 r1) (R.dsubst1 r2) := by
  have hΦ : FaceEntails Φ (Φ.dshift.dsubst (DSub.single r1)) := by
    rw [faceCtx_dsubst1_dshift]; exact FaceEntails.refl Φ
  have h := hR.dsubst_cong hΦ (DSubEq.single hr)
  simp only [Ctx.dsubst, Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id,
    Ty.tshift, Ty.dsubst_tren_comm] at h
  exact h

theorem ctxEq_snoc2_same {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A1 A2 : Ty d n}
    (hΓ : CtxWf S Φ Γ) (hA2 : TyWf S Φ Γ A2) (hA21 : TyEq S Φ Γ A2 A1) :
    CtxEq S Φ (.snoc (.snoc Γ A2) A2.tshift) (.snoc (.snoc Γ A1) A1.tshift) :=
  .snoc (.snoc (CtxEq.refl hΓ) hA21) (hA21.tshift hΓ hA2)

theorem SubValid.quotInSub {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {R : Ty d (n + 2)}
    (hA : TyWf S Φ Γ A) (hR : TyWf S Φ (.snoc (.snoc Γ A) A.tshift) R) :
    SubValid S Φ (.snoc Γ A) (.snoc Γ (.quot A R)) TSub.quotInSub := by
  have hΓ := hA.ctxWf
  have hΓA : CtxWf S Φ (.snoc Γ A) := .snoc hΓ hA
  intro idx
  refine Fin.cases ?_ (fun j => ?_) idx
  · change HasType S Φ (.snoc Γ A) (.quotIn (.var 0)) ((Ty.quot A R).tshift.tsubst TSub.quotInSub)
    have hty : (Ty.quot A R).tshift.tsubst TSub.quotInSub = (Ty.quot A R).tshift := by
      rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift (.quot A R)
    rw [hty]
    have hAs : TyWf S Φ (.snoc Γ A) A.tshift := hA.tshift hΓ hA
    have hRs : TyWf S Φ (.snoc (.snoc (.snoc Γ A) A.tshift) A.tshift.tshift) (R.tren (TRen.lift2 TRen.shift)) :=
      hR.tren (.snoc (.snoc hΓA hAs) (hAs.tshift hΓA hAs))
        ((RenValid.shift Γ A).lift2_same A)
    exact .quotIn hAs hRs (.var hΓA 0)
  · change HasType S Φ (.snoc Γ A) (.var j.succ) ((Γ.lookup j).tshift.tsubst TSub.quotInSub)
    have hty : (Γ.lookup j).tshift.tsubst TSub.quotInSub = (Γ.lookup j).tshift := by
      rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift (Γ.lookup j)
    rw [hty]; exact .var hΓA j.succ

private theorem ty_dshift_lift_dshift_q {d n : Nat} (A : Ty d n) :
    A.dshift.dsubst (DSub.lift DSub.shift) = A.dshift.dshift := by
  simp only [Ty.dshift, Ty.dsubst_comp]; congr 1

private theorem ty_dshift_tshift_q {d n : Nat} (A : Ty d n) :
    A.tshift.dshift = A.dshift.tshift :=
  (ty_dshift_tshift A).symm

private theorem ty_dshift_tren_lift {d n m : Nat} (A : Ty d n) (ρ : TRen m n) :
    (A.dshift.tren ρ).dsubst DSub.shift.lift = (A.dshift.tren ρ).dshift := by
  rw [Ty.dsubst_tren_comm, ty_dshift_lift_dshift_q]
  simp only [Ty.dshift, Ty.dsubst_tren_comm]

private theorem ty_tren_dshift_lift {d n m : Nat} (A : Ty d n) (ρ : TRen m n) :
    (A.dshift.tren ρ).dsubst DSub.shift.lift = (A.tren ρ).dshift.dshift := by
  rw [Ty.dsubst_tren_comm, ty_dshift_lift_dshift_q]
  simp only [Ty.dshift, Ty.dsubst_tren_comm]

private theorem ty_tren_dshift_lift2 {d n m : Nat} (A : Ty d n) (ρ : TRen m n) :
    ((A.dshift.tren ρ).dsubst DSub.shift.lift).dsubst DSub.shift.lift = (A.tren ρ).dshift.dshift.dshift := by
  rw [ty_tren_dshift_lift]
  simp only [Ty.dshift, Ty.dsubst_comp]; congr 1

private theorem tm_dshift_tshift_q {d n : Nat} (t : Tm d n) :
    t.tshift.dshift = t.dshift.tshift := by
  simp only [Tm.tshift, Tm.dshift, Tm.dsubst_tren_comm]

theorem quotEqTy_tyEq {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {R : Ty d (n + 2)} {C C' : Ty d (n + 1)} {f f' : Tm d (n + 1)}
    (hA : TyWf S Φ Γ A)
    (hR : TyWf S Φ (.snoc (.snoc Γ A) A.tshift) R)
    (hC1 : TyWf S Φ (.snoc Γ (.quot A R)) C)
    (hCeq : TyEq S Φ (.snoc Γ (.quot A R)) C C')
    (hfeq : TmEq S Φ (.snoc Γ A) f f' (C.tsubst TSub.quotInSub)) :
    TyEq S Φ Γ (quotEqTy A R C f) (quotEqTy A R C' f') := by
  have hΓ := hA.ctxWf
  have hA1 : TyWf S Φ (.snoc Γ A) A.tshift := hA.tshift hΓ hA
  let Γ2 : Ctx d (n + 2) := .snoc (.snoc Γ A) A.tshift
  let Γ3 : Ctx d (n + 3) := .snoc Γ2 R
  have hΓ2 : CtxWf S Φ Γ2 := .snoc (.snoc hΓ hA) hA1
  have hΓ3 : CtxWf S Φ Γ3 := .snoc hΓ2 hR
  let ρ3 : TRen (n + 3) n := fun j => j.succ.succ.succ
  have hρ3_valid : RenValid Γ3 Γ ρ3 := fun j => by
    simp only [Γ3, Γ2, ρ3, Ctx.lookup_succ, Ty.tshift, Ty.tren_comp]; rfl
  have hA3 : TyWf S Φ Γ3 (A.tren ρ3) := hA.tren hΓ3 hρ3_valid
  have hR3 : TyWf S Φ (.snoc (.snoc Γ3 (A.tren ρ3)) (A.tren ρ3).tshift) (R.tren (TRen.lift2 ρ3)) := by
    have hAs3 := hA3.tshift hΓ3 hA3
    have hRen : RenValid (.snoc (.snoc Γ3 (A.tren ρ3)) (A.tren ρ3).tshift) Γ2 (TRen.lift2 ρ3) :=
      hρ3_valid.lift2_same A
    exact hR.tren (.snoc (.snoc hΓ3 hA3) hAs3) hRen
  have hfin2 : (2 : Fin (n + 3)) = Fin.succ (Fin.succ 0) := rfl
  have hfin1 : (1 : Fin (n + 3)) = Fin.succ 0 := rfl
  have hv2 : HasType S Φ Γ3 (.var 2) (A.tren ρ3) := by
    have hlk : Γ3.lookup 2 = A.tren ρ3 := by
      rw [hfin2]; simp only [Γ3, Γ2, Ctx.lookup_succ, Ctx.lookup_zero, Ty.tshift, Ty.tren_comp]; rfl
    rw [← hlk]; exact HasType.var hΓ3 2
  have hv1 : HasType S Φ Γ3 (.var 1) (A.tren ρ3) := by
    have hlk : Γ3.lookup 1 = A.tren ρ3 := by
      rw [hfin1]; simp only [Γ3, Γ2, Ctx.lookup_succ, Ctx.lookup_zero, Ty.tshift, Ty.tren_comp]; rfl
    rw [← hlk]; exact HasType.var hΓ3 1
  have hv0 : HasType S Φ Γ3 (.var 0) ((R.tren (TRen.lift2 ρ3)).tsubst2 (.var 2) (.var 1)) := by
    have h := HasType.var hΓ3 0
    have hty : (R.tren (TRen.lift2 ρ3)).tsubst2 (.var 2) (.var 1) = R.tshift := by
      rw [Ty.tsubst2, Ty.tsubst_tren, Ty.tshift]
      have heq : (fun z : Fin (n + 2) => TSub.pair2 (d := d) (.var 2) (.var 1) (TRen.lift2 ρ3 z)) =
          TSub.ofRen TRen.shift := by
        funext z
        refine Fin.cases rfl (fun z1 => Fin.cases rfl (fun j => rfl) z1) z
      rw [heq, Ty.tsubst_ofRen]
    rw [hty]; exact h
  have hSubEq : SubValid S Φ.dshift Γ3.dshift (.snoc Γ.dshift (.quot A.dshift R.dshift)) TSub.quotEqSub := by
    intro idx
    refine Fin.cases ?_ (fun j => ?_) idx
    · change HasType S Φ.dshift Γ3.dshift (.quotEq (.var 2) (.var 1) (.var 0) (.var 0))
        ((Ty.quot A.dshift R.dshift).tshift.tsubst TSub.quotEqSub)
      have hty : (Ty.quot A.dshift R.dshift).tshift.tsubst TSub.quotEqSub =
          .quot (A.tren ρ3).dshift (R.tren (TRen.lift2 ρ3)).dshift := by
        rw [Ty.tshift, Ty.tsubst_tren]
        have h : (fun z : Fin n => TSub.quotEqSub (d := d) (n := n) (TRen.shift z)) = TSub.ofRen ρ3 := rfl
        rw [h, Ty.tsubst_ofRen, Ty.tren]
        simp only [Ty.dshift, Ty.dsubst_tren_comm]
      rw [hty]
      have hR3d : TyWf S Φ.dshift (.snoc (.snoc Γ3.dshift (A.tren ρ3).dshift) (A.tren ρ3).dshift.tshift)
          (R.tren (TRen.lift2 ρ3)).dshift := by
        have h := hR3.dshift
        change TyWf S Φ.dshift (.snoc (.snoc Γ3.dshift (A.tren ρ3).dshift) (A.tren ρ3).tshift.dshift)
          (R.tren (TRen.lift2 ρ3)).dshift at h
        rw [ty_dshift_tshift_q] at h; exact h
      have hv0d := hv0.dshift
      rw [Ty.dshift, Ty.tsubst2_dsubst] at hv0d
      exact .quotEq (.var 0) hA3.dshift hR3d hv2.dshift hv1.dshift hv0d
    · change HasType S Φ.dshift Γ3.dshift (.var j.succ.succ.succ)
        ((Γ.dshift.lookup j).tshift.tsubst TSub.quotEqSub)
      have hty : (Γ.dshift.lookup j).tshift.tsubst TSub.quotEqSub = (Γ.dshift.lookup j).tren ρ3 := by
        rw [Ty.tshift, Ty.tsubst_tren]
        have h : (fun z : Fin n => TSub.quotEqSub (d := d) (n := n) (TRen.shift z)) = TSub.ofRen ρ3 := rfl
        rw [h, Ty.tsubst_ofRen]
      rw [hty]
      have hv := HasType.var hΓ3.dshift j.succ.succ.succ
      have hlk : Γ3.dshift.lookup j.succ.succ.succ = (Γ.dshift.lookup j).tren ρ3 := by
        simp only [Γ3, Γ2, ρ3, Ctx.dshift, Ctx.lookup_dsubst, Ctx.lookup_succ, Ty.tshift, Ty.dsubst_tren_comm, Ty.tren_comp]
        rfl
      rw [← hlk]; exact hv
  have hBodyEq : TyEq S Φ.dshift Γ3.dshift (C.dshift.tsubst TSub.quotEqSub) (C'.dshift.tsubst TSub.quotEqSub) :=
    hCeq.dshift.tsubst hΓ3.dshift hSubEq
  have hSub0 : SubValid S Φ Γ3 (.snoc Γ (.quot A R)) (TSub.dsubst (DSub.single .zero) TSub.quotEqSub) := by
    intro idx
    have h := (hSubEq idx).dsubst (DSub.single .zero)
    rw [faceCtx_dsubst1_dshift, Ty.tsubst_dsubst_comm] at h
    have hL : ((Γ.dshift.snoc (.quot A.dshift R.dshift)).lookup idx).dsubst (DSub.single .zero) =
        (Γ.snoc (.quot A R)).lookup idx := by
      have h1 := Ctx.lookup_dsubst (DSub.single .zero) (Γ.dshift.snoc (.quot A.dshift R.dshift)) idx
      rw [← h1, Ctx.dsubst, Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id]
      simp only [Ty.dsubst, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id]
    rw [hL] at h
    simpa only [TSub.dsubst, Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id] using h
  have hSub1 : SubValid S Φ Γ3 (.snoc Γ (.quot A R)) (TSub.dsubst (DSub.single .one) TSub.quotEqSub) := by
    intro idx
    have h := (hSubEq idx).dsubst (DSub.single .one)
    rw [faceCtx_dsubst1_dshift, Ty.tsubst_dsubst_comm] at h
    have hL : ((Γ.dshift.snoc (.quot A.dshift R.dshift)).lookup idx).dsubst (DSub.single .one) =
        (Γ.snoc (.quot A R)).lookup idx := by
      have h1 := Ctx.lookup_dsubst (DSub.single .one) (Γ.dshift.snoc (.quot A.dshift R.dshift)) idx
      rw [← h1, Ctx.dsubst, Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id]
      simp only [Ty.dsubst, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id]
    rw [hL] at h
    simpa only [TSub.dsubst, Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id] using h
  have hRenL : RenValid Γ3 (.snoc Γ A) TRen.quotEqL := fun idx =>
    Fin.cases (by
      change A.tshift.tren TRen.quotEqL = Γ3.lookup 2
      rw [hfin2]; simp only [Γ3, Γ2, Ctx.lookup_succ, Ctx.lookup_zero, Ty.tshift, Ty.tren_comp]; rfl)
      (fun j => by
        change (Γ.lookup j).tshift.tren TRen.quotEqL = Γ3.lookup j.succ.succ.succ
        simp only [Γ3, Γ2, Ctx.lookup_succ, Ty.tshift, Ty.tren_comp]; rfl) idx
  have hRenR : RenValid Γ3 (.snoc Γ A) TRen.quotEqR := fun idx =>
    Fin.cases (by
      change A.tshift.tren TRen.quotEqR = Γ3.lookup 1
      rw [hfin1]; simp only [Γ3, Γ2, Ctx.lookup_succ, Ctx.lookup_zero, Ty.tshift, Ty.tren_comp]; rfl)
      (fun j => by
        change (Γ.lookup j).tshift.tren TRen.quotEqR = Γ3.lookup j.succ.succ.succ
        simp only [Γ3, Γ2, Ctx.lookup_succ, Ty.tshift, Ty.tren_comp]; rfl) idx
  have hEq0 : SubEq S Φ Γ3 (.snoc Γ (.quot A R))
      (TSub.dsubst (DSub.single .zero) TSub.quotEqSub)
      (TSub.comp (TSub.ofRen TRen.quotEqL) TSub.quotInSub) := by
    intro idx
    refine Fin.cases ?_ (fun j => ?_) idx
    · change TmEq S Φ Γ3 (.quotEq (.var 2) (.var 1) (.var 0) .zero) (.quotIn (.var 2))
        ((Ty.quot A R).tshift.tsubst _)
      have hty : (Ty.quot A R).tshift.tsubst (TSub.dsubst (DSub.single .zero) TSub.quotEqSub) =
          .quot (A.tren ρ3) (R.tren (TRen.lift2 ρ3)) := by
        rw [Ty.tshift, Ty.tsubst_tren]
        have h : (fun z : Fin n => TSub.dsubst (DSub.single .zero) (TSub.quotEqSub (d := d) (n := n)) (TRen.shift z)) =
            TSub.ofRen ρ3 := rfl
        rw [h, Ty.tsubst_ofRen, Ty.tren]
      rw [hty]; exact .quotEq_zero hA3 hR3 hv2 hv1 hv0
    · change TmEq S Φ Γ3 (.var j.succ.succ.succ) (.var j.succ.succ.succ) ((Γ.lookup j).tshift.tsubst _)
      have hty : (Γ.lookup j).tshift.tsubst (TSub.dsubst (DSub.single .zero) TSub.quotEqSub) =
          (Γ.lookup j).tren ρ3 := by
        rw [Ty.tshift, Ty.tsubst_tren]
        have h : (fun z : Fin n => TSub.dsubst (DSub.single .zero) (TSub.quotEqSub (d := d) (n := n)) (TRen.shift z)) =
            TSub.ofRen ρ3 := rfl
        rw [h, Ty.tsubst_ofRen]
      rw [hty]
      have hlk : Γ3.lookup j.succ.succ.succ = (Γ.lookup j).tren ρ3 := by
        simp only [Γ3, Γ2, Ctx.lookup_succ, Ty.tshift, Ty.tren_comp]; rfl
      rw [← hlk]; exact .refl (HasType.var hΓ3 j.succ.succ.succ)
  have hEq1 : SubEq S Φ Γ3 (.snoc Γ (.quot A R))
      (TSub.dsubst (DSub.single .one) TSub.quotEqSub)
      (TSub.comp (TSub.ofRen TRen.quotEqR) TSub.quotInSub) := by
    intro idx
    refine Fin.cases ?_ (fun j => ?_) idx
    · change TmEq S Φ Γ3 (.quotEq (.var 2) (.var 1) (.var 0) .one) (.quotIn (.var 1))
        ((Ty.quot A R).tshift.tsubst _)
      have hty : (Ty.quot A R).tshift.tsubst (TSub.dsubst (DSub.single .one) TSub.quotEqSub) =
          .quot (A.tren ρ3) (R.tren (TRen.lift2 ρ3)) := by
        rw [Ty.tshift, Ty.tsubst_tren]
        have h : (fun z : Fin n => TSub.dsubst (DSub.single .one) (TSub.quotEqSub (d := d) (n := n)) (TRen.shift z)) =
            TSub.ofRen ρ3 := rfl
        rw [h, Ty.tsubst_ofRen, Ty.tren]
      rw [hty]; exact .quotEq_one hA3 hR3 hv2 hv1 hv0
    · change TmEq S Φ Γ3 (.var j.succ.succ.succ) (.var j.succ.succ.succ) ((Γ.lookup j).tshift.tsubst _)
      have hty : (Γ.lookup j).tshift.tsubst (TSub.dsubst (DSub.single .one) TSub.quotEqSub) =
          (Γ.lookup j).tren ρ3 := by
        rw [Ty.tshift, Ty.tsubst_tren]
        have h : (fun z : Fin n => TSub.dsubst (DSub.single .one) (TSub.quotEqSub (d := d) (n := n)) (TRen.shift z)) =
            TSub.ofRen ρ3 := rfl
        rw [h, Ty.tsubst_ofRen]
      rw [hty]
      have hlk : Γ3.lookup j.succ.succ.succ = (Γ.lookup j).tren ρ3 := by
        simp only [Γ3, Γ2, Ctx.lookup_succ, Ty.tshift, Ty.tren_comp]; rfl
      rw [← hlk]; exact .refl (HasType.var hΓ3 j.succ.succ.succ)
  have hty0 : TyEq S Φ Γ3 ((C.dshift.tsubst TSub.quotEqSub).dsubst1 .zero)
      ((C.tsubst TSub.quotInSub).tren TRen.quotEqL) := by
    rw [Ty.dsubst1, Ty.tsubst_dsubst_comm, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id]
    have h := hC1.tsubst_cong hΓ3 hSub0 hEq0
    rw [← Ty.tsubst_comp, Ty.tsubst_ofRen] at h; exact h
  have hty1 : TyEq S Φ Γ3 ((C.dshift.tsubst TSub.quotEqSub).dsubst1 .one)
      ((C.tsubst TSub.quotInSub).tren TRen.quotEqR) := by
    rw [Ty.dsubst1, Ty.tsubst_dsubst_comm, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id]
    have h := hC1.tsubst_cong hΓ3 hSub1 hEq1
    rw [← Ty.tsubst_comp, Ty.tsubst_ofRen] at h; exact h
  have hfL : TmEq S Φ Γ3 (f.tren TRen.quotEqL) (f'.tren TRen.quotEqL)
      ((C.dshift.tsubst TSub.quotEqSub).dsubst1 .zero) :=
    .conv (hfeq.tren hΓ3 hRenL) hty0.sym
  have hfR : TmEq S Φ Γ3 (f.tren TRen.quotEqR) (f'.tren TRen.quotEqR)
      ((C.dshift.tsubst TSub.quotEqSub).dsubst1 .one) :=
    .conv (hfeq.tren hΓ3 hRenR) hty1.sym
  exact .pi hA (.refl hA)
    (.pi hA1 (.refl hA1)
      (.pi hR (.refl hR)
        (.pathP hBodyEq hfL hfR)))

set_option maxHeartbeats 600000 in
theorem quotSetTy_tyEq {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {R : Ty d (n + 2)} {C C' : Ty d (n + 1)}
    (hA : TyWf S Φ Γ A)
    (hR : TyWf S Φ (.snoc (.snoc Γ A) A.tshift) R)
    (hC1 : TyWf S Φ (.snoc Γ (.quot A R)) C)
    (hCeq : TyEq S Φ (.snoc Γ (.quot A R)) C C') :
    TyEq S Φ Γ (quotSetTy A R C) (quotSetTy A R C') := by
  have hΓ := hA.ctxWf
  let Q : Ty d n := .quot A R
  have hQ : TyWf S Φ Γ Q := .quot hA hR
  -- Build telescope Γ1..Γ8 for quotSetTy
  let Γ1 : Ctx d (n + 1) := .snoc Γ Q
  have hΓ1 : CtxWf S Φ Γ1 := .snoc hΓ hQ
  have hQ1 : TyWf S Φ Γ1 Q.tshift := hQ.tshift hΓ hQ
  let Γ2 : Ctx d (n + 2) := .snoc Γ1 Q.tshift
  have hΓ2 : CtxWf S Φ Γ2 := .snoc hΓ1 hQ1
  have hRen2 : RenValid Γ2 Γ TRen.shift2 := fun j => by
    change (Γ.lookup j).tren TRen.shift2 = Γ2.lookup j.succ.succ
    simp only [Γ2, Γ1, Ctx.lookup_succ, Ty.tshift, Ty.tren_comp]; rfl
  have hQ2d : TyWf S Φ.dshift Γ2.dshift (Q.dshift.tren TRen.shift2) :=
    hQ.dshift.tren hΓ2.dshift (by
      intro j
      change (Γ.dshift.lookup j).tren TRen.shift2 = Γ2.dshift.lookup j.succ.succ
      simp only [Γ2, Γ1, Ctx.dshift, Ctx.lookup_dsubst, Ctx.lookup_succ, Ty.tshift, Ty.dsubst_tren_comm, Ty.tren_comp]; rfl)
  have hQ2_0 : (Q.dshift.tren TRen.shift2).dsubst1 .zero = Q.tren TRen.shift2 := by
    rw [Ty.dsubst1, Ty.dshift, ← Ty.dsubst_tren_comm, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id]
  have hQ2_1 : (Q.dshift.tren TRen.shift2).dsubst1 .one = Q.tren TRen.shift2 := by
    rw [Ty.dsubst1, Ty.dshift, ← Ty.dsubst_tren_comm, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id]
  have hx2 : HasType S Φ Γ2 (.var 1) ((Q.dshift.tren TRen.shift2).dsubst1 .zero) := by
    rw [hQ2_0]
    have hlk : Γ2.lookup 1 = Q.tren TRen.shift2 := by
      have hf1 : (1 : Fin (n + 2)) = Fin.succ 0 := rfl
      rw [hf1]; simp only [Γ2, Γ1, Ctx.lookup_succ, Ctx.lookup_zero, Ty.tshift, Ty.tren_comp]; rfl
    rw [← hlk]; exact HasType.var hΓ2 1
  have hy2 : HasType S Φ Γ2 (.var 0) ((Q.dshift.tren TRen.shift2).dsubst1 .one) := by
    rw [hQ2_1]
    have hlk : Γ2.lookup 0 = Q.tren TRen.shift2 := by
      simp only [Γ2, Γ1, Ctx.lookup_zero, Ty.tshift, Ty.tren_comp]; rfl
    rw [← hlk]; exact HasType.var hΓ2 0
  let P2 : Ty d (n + 2) := .pathP (Q.dshift.tren TRen.shift2) (.var 1) (.var 0)
  have hP2 : TyWf S Φ Γ2 P2 := .pathP hQ2d hx2 hy2
  let Γ3 : Ctx d (n + 3) := .snoc Γ2 P2
  have hΓ3 : CtxWf S Φ Γ3 := .snoc hΓ2 hP2
  have hQ3d : TyWf S Φ.dshift Γ3.dshift (Q.dshift.tren TRen.shift3) :=
    hQ.dshift.tren hΓ3.dshift (by
      intro j
      change (Γ.dshift.lookup j).tren TRen.shift3 = Γ3.dshift.lookup j.succ.succ.succ
      simp only [Γ3, Γ2, Γ1, Ctx.dshift, Ctx.lookup_dsubst, Ctx.lookup_succ, Ty.tshift, Ty.dsubst_tren_comm, Ty.tren_comp]; rfl)
  have hQ3_0 : (Q.dshift.tren TRen.shift3).dsubst1 .zero = Q.tren TRen.shift3 := by
    rw [Ty.dsubst1, Ty.dshift, ← Ty.dsubst_tren_comm, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id]
  have hQ3_1 : (Q.dshift.tren TRen.shift3).dsubst1 .one = Q.tren TRen.shift3 := by
    rw [Ty.dsubst1, Ty.dshift, ← Ty.dsubst_tren_comm, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id]
  have hx3 : HasType S Φ Γ3 (.var 2) ((Q.dshift.tren TRen.shift3).dsubst1 .zero) := by
    rw [hQ3_0]
    have hlk : Γ3.lookup 2 = Q.tren TRen.shift3 := by
      have hf2 : (2 : Fin (n + 3)) = Fin.succ (Fin.succ 0) := rfl
      rw [hf2]; simp only [Γ3, Γ2, Γ1, Ctx.lookup_succ, Ctx.lookup_zero, Ty.tshift, Ty.tren_comp]; rfl
    rw [← hlk]; exact HasType.var hΓ3 2
  have hy3 : HasType S Φ Γ3 (.var 1) ((Q.dshift.tren TRen.shift3).dsubst1 .one) := by
    rw [hQ3_1]
    have hlk : Γ3.lookup 1 = Q.tren TRen.shift3 := by
      have hf1 : (1 : Fin (n + 3)) = Fin.succ 0 := rfl
      rw [hf1]; simp only [Γ3, Γ2, Γ1, Ctx.lookup_succ, Ctx.lookup_zero, Ty.tshift, Ty.tren_comp]; rfl
    rw [← hlk]; exact HasType.var hΓ3 1
  let P3 : Ty d (n + 3) := .pathP (Q.dshift.tren TRen.shift3) (.var 2) (.var 1)
  have hP3 : TyWf S Φ Γ3 P3 := .pathP hQ3d hx3 hy3
  let Γ4 : Ctx d (n + 4) := .snoc Γ3 P3
  have hΓ4 : CtxWf S Φ Γ4 := .snoc hΓ3 hP3
  have hRenX : RenValid Γ4 Γ1 TRen.quotSetX := fun idx =>
    Fin.cases (by
      change Q.tshift.tren TRen.quotSetX = Γ4.lookup 3
      have hf3 : (3 : Fin (n + 4)) = Fin.succ (Fin.succ (Fin.succ 0)) := rfl
      rw [hf3]; simp only [Γ4, Γ3, Γ2, Γ1, Ctx.lookup_succ, Ctx.lookup_zero, Ty.tshift, Ty.tren_comp]; rfl)
      (fun j => by
        change (Γ.lookup j).tshift.tren TRen.quotSetX = Γ4.lookup j.succ.succ.succ.succ
        simp only [Γ4, Γ3, Γ2, Γ1, Ctx.lookup_succ, Ty.tshift, Ty.tren_comp]; rfl) idx
  have hCx1 : TyWf S Φ Γ4 (C.tren TRen.quotSetX) := hC1.tren hΓ4 hRenX
  have hCxEq : TyEq S Φ Γ4 (C.tren TRen.quotSetX) (C'.tren TRen.quotSetX) := hCeq.tren hΓ4 hRenX
  let Γ5 : Ctx d (n + 5) := .snoc Γ4 (C.tren TRen.quotSetX)
  have hΓ5 : CtxWf S Φ Γ5 := .snoc hΓ4 hCx1
  have hRenY : RenValid Γ5 Γ1 TRen.quotSetY := fun idx =>
    Fin.cases (by
      change Q.tshift.tren TRen.quotSetY = Γ5.lookup 3
      have hf3 : (3 : Fin (n + 5)) = Fin.succ (Fin.succ (Fin.succ 0)) := rfl
      rw [hf3]; simp only [Γ5, Γ4, Γ3, Γ2, Γ1, Ctx.lookup_succ, Ctx.lookup_zero, Ty.tshift, Ty.tren_comp]; rfl)
      (fun j => by
        change (Γ.lookup j).tshift.tren TRen.quotSetY = Γ5.lookup j.succ.succ.succ.succ.succ
        simp only [Γ5, Γ4, Γ3, Γ2, Γ1, Ctx.lookup_succ, Ty.tshift, Ty.tren_comp]; rfl) idx
  have hCy1 : TyWf S Φ Γ5 (C.tren TRen.quotSetY) := hC1.tren hΓ5 hRenY
  have hCyEq : TyEq S Φ Γ5 (C.tren TRen.quotSetY) (C'.tren TRen.quotSetY) := hCeq.tren hΓ5 hRenY
  let Γ6 : Ctx d (n + 6) := .snoc Γ5 (C.tren TRen.quotSetY)
  have hΓ6 : CtxWf S Φ Γ6 := .snoc hΓ5 hCy1
  let ρ6 : TRen (n + 6) n := fun j => j.succ.succ.succ.succ.succ.succ
  have hp6 : HasType S Φ Γ6 (.var 3) (.pathP (Q.dshift.tren ρ6) (.var 5) (.var 4)) := by
    have hlk : Γ6.lookup 3 = .pathP (Q.dshift.tren ρ6) (.var 5) (.var 4) := by
      have hf3 : (3 : Fin (n + 6)) = Fin.succ (Fin.succ (Fin.succ 0)) := rfl
      rw [hf3]; simp only [Γ6, Γ5, Γ4, Γ3, Γ2, Γ1, P2, Ctx.lookup_succ, Ctx.lookup_zero,
        Ty.tshift, Ty.tren, Ty.tren_comp, Tm.tren]; rfl
    rw [← hlk]; exact HasType.var hΓ6 3
  have hSubP : SubValid S Φ.dshift Γ6.dshift Γ1.dshift TSub.quotSetP := by
    intro idx
    refine Fin.cases ?_ (fun j => ?_) idx
    · change HasType S Φ.dshift Γ6.dshift (.papp (.var 3) (.var 0)) (Q.dshift.tshift.tsubst TSub.quotSetP)
      have hty : Q.dshift.tshift.tsubst TSub.quotSetP = (Q.dshift.tren ρ6).dshift.dsubst1 (.var 0) := by
        rw [Ty.dsubst1_dshift, Ty.tshift, Ty.tsubst_tren]
        have h : (fun z : Fin n => TSub.quotSetP (d := d) (n := n) (TRen.shift z)) = TSub.ofRen ρ6 := rfl
        rw [h, Ty.tsubst_ofRen]
      rw [hty]
      have hp6d : HasType S Φ.dshift Γ6.dshift (.var 3) (.pathP (Q.dshift.tren ρ6).dshift (.var 5) (.var 4)) := by
        have h := hp6.dshift
        change HasType S Φ.dshift Γ6.dshift (.var 3) (.pathP ((Q.dshift.tren ρ6).dsubst DSub.shift.lift) (.var 5) (.var 4)) at h
        rw [ty_dshift_tren_lift] at h; exact h
      exact .papp hp6d (.var 0)
    · change HasType S Φ.dshift Γ6.dshift (.var (ρ6 j)) ((Γ.dshift.lookup j).tshift.tsubst TSub.quotSetP)
      have hty : (Γ.dshift.lookup j).tshift.tsubst TSub.quotSetP = (Γ.dshift.lookup j).tren ρ6 := by
        rw [Ty.tshift, Ty.tsubst_tren]
        have h : (fun z : Fin n => TSub.quotSetP (d := d) (n := n) (TRen.shift z)) = TSub.ofRen ρ6 := rfl
        rw [h, Ty.tsubst_ofRen]
      rw [hty]
      have hv := HasType.var hΓ6.dshift (ρ6 j)
      have hlk : Γ6.dshift.lookup (ρ6 j) = (Γ.dshift.lookup j).tren ρ6 := by
        simp only [Γ6, Γ5, Γ4, Γ3, Γ2, Γ1, ρ6, Ctx.dshift, Ctx.lookup_dsubst, Ctx.lookup_succ,
          Ty.tshift, Ty.dsubst_tren_comm, Ty.tren_comp]; rfl
      rw [← hlk]; exact hv
  have hCp1 : TyWf S Φ.dshift Γ6.dshift (C.dshift.tsubst TSub.quotSetP) := hC1.dshift.tsubst hΓ6.dshift hSubP
  have hCpEq : TyEq S Φ.dshift Γ6.dshift (C.dshift.tsubst TSub.quotSetP) (C'.dshift.tsubst TSub.quotSetP) :=
    hCeq.dshift.tsubst hΓ6.dshift hSubP
  -- Endpoints for hp : PathP (C↑[quotSetP]) u v
  have hSubP_eval : ∀ (e : Dim d),
      SubValid S Φ Γ6 Γ1 (TSub.dsubst (DSub.single e) TSub.quotSetP) := fun e idx => by
    have h := (hSubP idx).dsubst (DSub.single e)
    rw [faceCtx_dsubst1_dshift, Ty.tsubst_dsubst_comm] at h
    have hL : (Γ1.dshift.lookup idx).dsubst (DSub.single e) = Γ1.lookup idx := by
      have h1 := Ctx.lookup_dsubst (DSub.single e) Γ1.dshift idx
      rw [← h1, Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id]
    rw [hL] at h
    simpa only [TSub.dsubst, Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id] using h
  have hSubP0_eq : SubEq S Φ Γ6 Γ1 (TSub.dsubst (DSub.single .zero) TSub.quotSetP)
      (TSub.ofRen (TRen.comp TRen.shift (TRen.comp TRen.shift TRen.quotSetX))) := by
    intro idx
    refine Fin.cases ?_ (fun j => ?_) idx
    · change TmEq S Φ Γ6 (.papp (.var 3) .zero) (.var 5) (Q.tshift.tsubst _)
      have hty : Q.tshift.tsubst (TSub.dsubst (DSub.single .zero) TSub.quotSetP) = Q.tren ρ6 := by
        rw [Ty.tshift, Ty.tsubst_tren]
        have h : (fun z : Fin n => TSub.dsubst (DSub.single .zero) (TSub.quotSetP (d := d) (n := n)) (TRen.shift z)) =
            TSub.ofRen ρ6 := rfl
        rw [h, Ty.tsubst_ofRen]
      rw [hty]
      have h := TmEq.papp_zero hp6
      have hq : (Q.dshift.tren ρ6).dsubst1 .zero = Q.tren ρ6 := by
        rw [Ty.dsubst1, Ty.dshift, ← Ty.dsubst_tren_comm, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id]
      rw [hq] at h; exact h
    · change TmEq S Φ Γ6 (.var (ρ6 j)) (.var (ρ6 j)) ((Γ.lookup j).tshift.tsubst _)
      have hty : (Γ.lookup j).tshift.tsubst (TSub.dsubst (DSub.single .zero) TSub.quotSetP) = (Γ.lookup j).tren ρ6 := by
        rw [Ty.tshift, Ty.tsubst_tren]
        have h : (fun z : Fin n => TSub.dsubst (DSub.single .zero) (TSub.quotSetP (d := d) (n := n)) (TRen.shift z)) =
            TSub.ofRen ρ6 := rfl
        rw [h, Ty.tsubst_ofRen]
      rw [hty]
      have hlk : Γ6.lookup (ρ6 j) = (Γ.lookup j).tren ρ6 := by
        simp only [Γ6, Γ5, Γ4, Γ3, Γ2, Γ1, ρ6, Ctx.lookup_succ, Ty.tshift, Ty.tren_comp]; rfl
      rw [← hlk]; exact .refl (HasType.var hΓ6 (ρ6 j))
  have hSubP1_eq : SubEq S Φ Γ6 Γ1 (TSub.dsubst (DSub.single .one) TSub.quotSetP)
      (TSub.ofRen (TRen.comp TRen.shift TRen.quotSetY)) := by
    intro idx
    refine Fin.cases ?_ (fun j => ?_) idx
    · change TmEq S Φ Γ6 (.papp (.var 3) .one) (.var 4) (Q.tshift.tsubst _)
      have hty : Q.tshift.tsubst (TSub.dsubst (DSub.single .one) TSub.quotSetP) = Q.tren ρ6 := by
        rw [Ty.tshift, Ty.tsubst_tren]
        have h : (fun z : Fin n => TSub.dsubst (DSub.single .one) (TSub.quotSetP (d := d) (n := n)) (TRen.shift z)) =
            TSub.ofRen ρ6 := rfl
        rw [h, Ty.tsubst_ofRen]
      rw [hty]
      have h := TmEq.papp_one hp6
      have hq : (Q.dshift.tren ρ6).dsubst1 .one = Q.tren ρ6 := by
        rw [Ty.dsubst1, Ty.dshift, ← Ty.dsubst_tren_comm, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id]
      rw [hq] at h; exact h
    · change TmEq S Φ Γ6 (.var (ρ6 j)) (.var (ρ6 j)) ((Γ.lookup j).tshift.tsubst _)
      have hty : (Γ.lookup j).tshift.tsubst (TSub.dsubst (DSub.single .one) TSub.quotSetP) = (Γ.lookup j).tren ρ6 := by
        rw [Ty.tshift, Ty.tsubst_tren]
        have h : (fun z : Fin n => TSub.dsubst (DSub.single .one) (TSub.quotSetP (d := d) (n := n)) (TRen.shift z)) =
            TSub.ofRen ρ6 := rfl
        rw [h, Ty.tsubst_ofRen]
      rw [hty]
      have hlk : Γ6.lookup (ρ6 j) = (Γ.lookup j).tren ρ6 := by
        simp only [Γ6, Γ5, Γ4, Γ3, Γ2, Γ1, ρ6, Ctx.lookup_succ, Ty.tshift, Ty.tren_comp]; rfl
      rw [← hlk]; exact .refl (HasType.var hΓ6 (ρ6 j))
  have hu6 : HasType S Φ Γ6 (.var 1) ((C.dshift.tsubst TSub.quotSetP).dsubst1 .zero) := by
    have hv' : HasType S Φ Γ6 (.var 1) (C.tsubst (TSub.ofRen (TRen.comp TRen.shift (TRen.comp TRen.shift TRen.quotSetX)))) := by
      rw [Ty.tsubst_ofRen]
      have hlk : Γ6.lookup 1 = C.tren (TRen.comp TRen.shift (TRen.comp TRen.shift TRen.quotSetX)) := by
        have hf1 : (1 : Fin (n + 6)) = Fin.succ 0 := rfl
        rw [hf1]; simp only [Γ6, Γ5, Ctx.lookup_succ, Ctx.lookup_zero, Ty.tshift, Ty.tren_comp]
      rw [← hlk]; exact HasType.var hΓ6 1
    have hty : TyEq S Φ Γ6 ((C.dshift.tsubst TSub.quotSetP).dsubst1 .zero)
        (C.tsubst (TSub.ofRen (TRen.comp TRen.shift (TRen.comp TRen.shift TRen.quotSetX)))) := by
      rw [Ty.dsubst1, Ty.tsubst_dsubst_comm, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id]
      exact hC1.tsubst_cong hΓ6 (hSubP_eval .zero) hSubP0_eq
    exact .conv hv' hty.sym
  have hv6 : HasType S Φ Γ6 (.var 0) ((C.dshift.tsubst TSub.quotSetP).dsubst1 .one) := by
    have hv' : HasType S Φ Γ6 (.var 0) (C.tsubst (TSub.ofRen (TRen.comp TRen.shift TRen.quotSetY))) := by
      rw [Ty.tsubst_ofRen]
      have hlk : Γ6.lookup 0 = C.tren (TRen.comp TRen.shift TRen.quotSetY) := by
        simp only [Γ6, Ctx.lookup_zero, Ty.tshift, Ty.tren_comp]
      rw [← hlk]; exact HasType.var hΓ6 0
    have hty : TyEq S Φ Γ6 ((C.dshift.tsubst TSub.quotSetP).dsubst1 .one)
        (C.tsubst (TSub.ofRen (TRen.comp TRen.shift TRen.quotSetY))) := by
      rw [Ty.dsubst1, Ty.tsubst_dsubst_comm, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id]
      exact hC1.tsubst_cong hΓ6 (hSubP_eval .one) hSubP1_eq
    exact .conv hv' hty.sym
  let HpTy : Ty d (n + 6) := .pathP (C.dshift.tsubst TSub.quotSetP) (.var 1) (.var 0)
  have hHpTy : TyWf S Φ Γ6 HpTy := .pathP hCp1 hu6 hv6
  have hHpEq : TyEq S Φ Γ6 HpTy (.pathP (C'.dshift.tsubst TSub.quotSetP) (.var 1) (.var 0)) :=
    .pathP hCpEq (.refl hu6) (.refl hv6)
  -- Γ7 = Γ6, hp : HpTy
  let Γ7 : Ctx d (n + 7) := .snoc Γ6 HpTy
  have hΓ7 : CtxWf S Φ Γ7 := .snoc hΓ6 hHpTy
  let ρ7 : TRen (n + 7) n := fun j => j.succ.succ.succ.succ.succ.succ.succ
  have hq7 : HasType S Φ Γ7 (.var 3) (.pathP (Q.dshift.tren ρ7) (.var 6) (.var 5)) := by
    have hlk : Γ7.lookup 3 = .pathP (Q.dshift.tren ρ7) (.var 6) (.var 5) := by
      have hf3 : (3 : Fin (n + 7)) = Fin.succ (Fin.succ (Fin.succ 0)) := rfl
      rw [hf3]; simp only [Γ7, Γ6, Γ5, Γ4, Γ3, Γ2, Γ1, P3, Ctx.lookup_succ, Ctx.lookup_zero,
        Ty.tshift, Ty.tren, Ty.tren_comp, Tm.tren]; rfl
    rw [← hlk]; exact HasType.var hΓ7 3
  have hSubQ : SubValid S Φ.dshift Γ7.dshift Γ1.dshift TSub.quotSetQ := by
    intro idx
    refine Fin.cases ?_ (fun j => ?_) idx
    · change HasType S Φ.dshift Γ7.dshift (.papp (.var 3) (.var 0)) (Q.dshift.tshift.tsubst TSub.quotSetQ)
      have hty : Q.dshift.tshift.tsubst TSub.quotSetQ = (Q.dshift.tren ρ7).dshift.dsubst1 (.var 0) := by
        rw [Ty.dsubst1_dshift, Ty.tshift, Ty.tsubst_tren]
        have h : (fun z : Fin n => TSub.quotSetQ (d := d) (n := n) (TRen.shift z)) = TSub.ofRen ρ7 := rfl
        rw [h, Ty.tsubst_ofRen]
      rw [hty]
      have hq7d : HasType S Φ.dshift Γ7.dshift (.var 3) (.pathP (Q.dshift.tren ρ7).dshift (.var 6) (.var 5)) := by
        have h := hq7.dshift
        change HasType S Φ.dshift Γ7.dshift (.var 3) (.pathP ((Q.dshift.tren ρ7).dsubst DSub.shift.lift) (.var 6) (.var 5)) at h
        rw [ty_dshift_tren_lift] at h; exact h
      exact .papp hq7d (.var 0)
    · change HasType S Φ.dshift Γ7.dshift (.var (ρ7 j)) ((Γ.dshift.lookup j).tshift.tsubst TSub.quotSetQ)
      have hty : (Γ.dshift.lookup j).tshift.tsubst TSub.quotSetQ = (Γ.dshift.lookup j).tren ρ7 := by
        rw [Ty.tshift, Ty.tsubst_tren]
        have h : (fun z : Fin n => TSub.quotSetQ (d := d) (n := n) (TRen.shift z)) = TSub.ofRen ρ7 := rfl
        rw [h, Ty.tsubst_ofRen]
      rw [hty]
      have hv := HasType.var hΓ7.dshift (ρ7 j)
      have hlk : Γ7.dshift.lookup (ρ7 j) = (Γ.dshift.lookup j).tren ρ7 := by
        simp only [Γ7, Γ6, Γ5, Γ4, Γ3, Γ2, Γ1, ρ7, Ctx.dshift, Ctx.lookup_dsubst, Ctx.lookup_succ,
          Ty.tshift, Ty.dsubst_tren_comm, Ty.tren_comp]; rfl
      rw [← hlk]; exact hv
  have hCq1 : TyWf S Φ.dshift Γ7.dshift (C.dshift.tsubst TSub.quotSetQ) := hC1.dshift.tsubst hΓ7.dshift hSubQ
  have hCqEq : TyEq S Φ.dshift Γ7.dshift (C.dshift.tsubst TSub.quotSetQ) (C'.dshift.tsubst TSub.quotSetQ) :=
    hCeq.dshift.tsubst hΓ7.dshift hSubQ
  have hSubQ_eval : ∀ (e : Dim d),
      SubValid S Φ Γ7 Γ1 (TSub.dsubst (DSub.single e) TSub.quotSetQ) := fun e idx => by
    have h := (hSubQ idx).dsubst (DSub.single e)
    rw [faceCtx_dsubst1_dshift, Ty.tsubst_dsubst_comm] at h
    have hL : (Γ1.dshift.lookup idx).dsubst (DSub.single e) = Γ1.lookup idx := by
      have h1 := Ctx.lookup_dsubst (DSub.single e) Γ1.dshift idx
      rw [← h1, Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id]
    rw [hL] at h
    simpa only [TSub.dsubst, Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id] using h
  have hSubQ0_eq : SubEq S Φ Γ7 Γ1 (TSub.dsubst (DSub.single .zero) TSub.quotSetQ)
      (TSub.ofRen (TRen.comp TRen.shift (TRen.comp TRen.shift (TRen.comp TRen.shift TRen.quotSetX)))) := by
    intro idx
    refine Fin.cases ?_ (fun j => ?_) idx
    · change TmEq S Φ Γ7 (.papp (.var 3) .zero) (.var 6) (Q.tshift.tsubst _)
      have hty : Q.tshift.tsubst (TSub.dsubst (DSub.single .zero) TSub.quotSetQ) = Q.tren ρ7 := by
        rw [Ty.tshift, Ty.tsubst_tren]
        have h : (fun z : Fin n => TSub.dsubst (DSub.single .zero) (TSub.quotSetQ (d := d) (n := n)) (TRen.shift z)) =
            TSub.ofRen ρ7 := rfl
        rw [h, Ty.tsubst_ofRen]
      rw [hty]
      have h := TmEq.papp_zero hq7
      have hq : (Q.dshift.tren ρ7).dsubst1 .zero = Q.tren ρ7 := by
        rw [Ty.dsubst1, Ty.dshift, ← Ty.dsubst_tren_comm, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id]
      rw [hq] at h; exact h
    · change TmEq S Φ Γ7 (.var (ρ7 j)) (.var (ρ7 j)) ((Γ.lookup j).tshift.tsubst _)
      have hty : (Γ.lookup j).tshift.tsubst (TSub.dsubst (DSub.single .zero) TSub.quotSetQ) = (Γ.lookup j).tren ρ7 := by
        rw [Ty.tshift, Ty.tsubst_tren]
        have h : (fun z : Fin n => TSub.dsubst (DSub.single .zero) (TSub.quotSetQ (d := d) (n := n)) (TRen.shift z)) =
            TSub.ofRen ρ7 := rfl
        rw [h, Ty.tsubst_ofRen]
      rw [hty]
      have hlk : Γ7.lookup (ρ7 j) = (Γ.lookup j).tren ρ7 := by
        simp only [Γ7, Γ6, Γ5, Γ4, Γ3, Γ2, Γ1, ρ7, Ctx.lookup_succ, Ty.tshift, Ty.tren_comp]; rfl
      rw [← hlk]; exact .refl (HasType.var hΓ7 (ρ7 j))
  have hSubQ1_eq : SubEq S Φ Γ7 Γ1 (TSub.dsubst (DSub.single .one) TSub.quotSetQ)
      (TSub.ofRen (TRen.comp TRen.shift (TRen.comp TRen.shift TRen.quotSetY))) := by
    intro idx
    refine Fin.cases ?_ (fun j => ?_) idx
    · change TmEq S Φ Γ7 (.papp (.var 3) .one) (.var 5) (Q.tshift.tsubst _)
      have hty : Q.tshift.tsubst (TSub.dsubst (DSub.single .one) TSub.quotSetQ) = Q.tren ρ7 := by
        rw [Ty.tshift, Ty.tsubst_tren]
        have h : (fun z : Fin n => TSub.dsubst (DSub.single .one) (TSub.quotSetQ (d := d) (n := n)) (TRen.shift z)) =
            TSub.ofRen ρ7 := rfl
        rw [h, Ty.tsubst_ofRen]
      rw [hty]
      have h := TmEq.papp_one hq7
      have hq : (Q.dshift.tren ρ7).dsubst1 .one = Q.tren ρ7 := by
        rw [Ty.dsubst1, Ty.dshift, ← Ty.dsubst_tren_comm, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id]
      rw [hq] at h; exact h
    · change TmEq S Φ Γ7 (.var (ρ7 j)) (.var (ρ7 j)) ((Γ.lookup j).tshift.tsubst _)
      have hty : (Γ.lookup j).tshift.tsubst (TSub.dsubst (DSub.single .one) TSub.quotSetQ) = (Γ.lookup j).tren ρ7 := by
        rw [Ty.tshift, Ty.tsubst_tren]
        have h : (fun z : Fin n => TSub.dsubst (DSub.single .one) (TSub.quotSetQ (d := d) (n := n)) (TRen.shift z)) =
            TSub.ofRen ρ7 := rfl
        rw [h, Ty.tsubst_ofRen]
      rw [hty]
      have hlk : Γ7.lookup (ρ7 j) = (Γ.lookup j).tren ρ7 := by
        simp only [Γ7, Γ6, Γ5, Γ4, Γ3, Γ2, Γ1, ρ7, Ctx.lookup_succ, Ty.tshift, Ty.tren_comp]; rfl
      rw [← hlk]; exact .refl (HasType.var hΓ7 (ρ7 j))
  have hu7 : HasType S Φ Γ7 (.var 2) ((C.dshift.tsubst TSub.quotSetQ).dsubst1 .zero) := by
    have hv' : HasType S Φ Γ7 (.var 2) (C.tsubst (TSub.ofRen (TRen.comp TRen.shift (TRen.comp TRen.shift (TRen.comp TRen.shift TRen.quotSetX))))) := by
      rw [Ty.tsubst_ofRen]
      have hlk : Γ7.lookup 2 = C.tren (TRen.comp TRen.shift (TRen.comp TRen.shift (TRen.comp TRen.shift TRen.quotSetX))) := by
        have hf2 : (2 : Fin (n + 7)) = Fin.succ (Fin.succ 0) := rfl
        rw [hf2]; simp only [Γ7, Γ6, Γ5, Ctx.lookup_succ, Ctx.lookup_zero, Ty.tshift, Ty.tren_comp]
      rw [← hlk]; exact HasType.var hΓ7 2
    have hty : TyEq S Φ Γ7 ((C.dshift.tsubst TSub.quotSetQ).dsubst1 .zero)
        (C.tsubst (TSub.ofRen (TRen.comp TRen.shift (TRen.comp TRen.shift (TRen.comp TRen.shift TRen.quotSetX))))) := by
      rw [Ty.dsubst1, Ty.tsubst_dsubst_comm, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id]
      exact hC1.tsubst_cong hΓ7 (hSubQ_eval .zero) hSubQ0_eq
    exact .conv hv' hty.sym
  have hv7 : HasType S Φ Γ7 (.var 1) ((C.dshift.tsubst TSub.quotSetQ).dsubst1 .one) := by
    have hv' : HasType S Φ Γ7 (.var 1) (C.tsubst (TSub.ofRen (TRen.comp TRen.shift (TRen.comp TRen.shift TRen.quotSetY)))) := by
      rw [Ty.tsubst_ofRen]
      have hlk : Γ7.lookup 1 = C.tren (TRen.comp TRen.shift (TRen.comp TRen.shift TRen.quotSetY)) := by
        have hf1 : (1 : Fin (n + 7)) = Fin.succ 0 := rfl
        rw [hf1]; simp only [Γ7, Γ6, Ctx.lookup_succ, Ctx.lookup_zero, Ty.tshift, Ty.tren_comp]
      rw [← hlk]; exact HasType.var hΓ7 1
    have hty : TyEq S Φ Γ7 ((C.dshift.tsubst TSub.quotSetQ).dsubst1 .one)
        (C.tsubst (TSub.ofRen (TRen.comp TRen.shift (TRen.comp TRen.shift TRen.quotSetY)))) := by
      rw [Ty.dsubst1, Ty.tsubst_dsubst_comm, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id]
      exact hC1.tsubst_cong hΓ7 (hSubQ_eval .one) hSubQ1_eq
    exact .conv hv' hty.sym
  let HqTy : Ty d (n + 7) := .pathP (C.dshift.tsubst TSub.quotSetQ) (.var 2) (.var 1)
  have hHqTy : TyWf S Φ Γ7 HqTy := .pathP hCq1 hu7 hv7
  have hHqEq : TyEq S Φ Γ7 HqTy (.pathP (C'.dshift.tsubst TSub.quotSetQ) (.var 2) (.var 1)) :=
    .pathP hCqEq (.refl hu7) (.refl hv7)
  -- Γ8 = Γ7, hq : HqTy
  let Γ8 : Ctx d (n + 8) := .snoc Γ7 HqTy
  have hΓ8 : CtxWf S Φ Γ8 := .snoc hΓ7 hHqTy
  let ρ8 : TRen (n + 8) n := fun j => j.succ.succ.succ.succ.succ.succ.succ.succ
  have hx8 : HasType S Φ Γ8 (.var 7) (Q.tren ρ8) := by
    have hlk : Γ8.lookup 7 = Q.tren ρ8 := by
      have hf7 : (7 : Fin (n + 8)) = Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0)))))) := rfl
      rw [hf7]; simp only [Γ8, Γ7, Γ6, Γ5, Γ4, Γ3, Γ2, Γ1, Ctx.lookup_succ, Ctx.lookup_zero, Ty.tshift, Ty.tren_comp]; rfl
    rw [← hlk]; exact HasType.var hΓ8 7
  have hy8 : HasType S Φ Γ8 (.var 6) (Q.tren ρ8) := by
    have hlk : Γ8.lookup 6 = Q.tren ρ8 := by
      have hf6 : (6 : Fin (n + 8)) = Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0))))) := rfl
      rw [hf6]; simp only [Γ8, Γ7, Γ6, Γ5, Γ4, Γ3, Γ2, Γ1, Ctx.lookup_succ, Ctx.lookup_zero, Ty.tshift, Ty.tren_comp]; rfl
    rw [← hlk]; exact HasType.var hΓ8 6
  have hp8 : HasType S Φ Γ8 (.var 5) (.pathP (Q.dshift.tren ρ8) (.var 7) (.var 6)) := by
    have hlk : Γ8.lookup 5 = .pathP (Q.dshift.tren ρ8) (.var 7) (.var 6) := by
      have hf5 : (5 : Fin (n + 8)) = Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0)))) := rfl
      rw [hf5]; simp only [Γ8, Γ7, Γ6, Γ5, Γ4, Γ3, Γ2, Γ1, P2, Ctx.lookup_succ, Ctx.lookup_zero,
        Ty.tshift, Ty.tren, Ty.tren_comp, Tm.tren]; rfl
    rw [← hlk]; exact HasType.var hΓ8 5
  have hq8 : HasType S Φ Γ8 (.var 4) (.pathP (Q.dshift.tren ρ8) (.var 7) (.var 6)) := by
    have hlk : Γ8.lookup 4 = .pathP (Q.dshift.tren ρ8) (.var 7) (.var 6) := by
      have hf4 : (4 : Fin (n + 8)) = Fin.succ (Fin.succ (Fin.succ (Fin.succ 0))) := rfl
      rw [hf4]; simp only [Γ8, Γ7, Γ6, Γ5, Γ4, Γ3, Γ2, Γ1, P3, Ctx.lookup_succ, Ctx.lookup_zero,
        Ty.tshift, Ty.tren, Ty.tren_comp, Tm.tren]; rfl
    rw [← hlk]; exact HasType.var hΓ8 4
  have hSubTr : SubValid S Φ.dshift.dshift Γ8.dshift.dshift Γ1.dshift.dshift TSub.quotTruncSub := by
    intro idx
    refine Fin.cases ?_ (fun j => ?_) idx
    · change HasType S Φ.dshift.dshift Γ8.dshift.dshift (.quotTrunc (.var 7) (.var 6) (.var 5) (.var 4) (.var 1) (.var 0))
        (Q.dshift.dshift.tshift.tsubst TSub.quotTruncSub)
      have hty : Q.dshift.dshift.tshift.tsubst TSub.quotTruncSub = (Q.tren ρ8).dshift.dshift := by
        rw [Ty.tshift, Ty.tsubst_tren]
        have h : (fun z : Fin n => TSub.quotTruncSub (d := d) (n := n) (TRen.shift z)) = TSub.ofRen ρ8 := rfl
        rw [h, Ty.tsubst_ofRen]
        simp only [Ty.dshift, Ty.dsubst_tren_comm]
      rw [hty]
      have hx8d : HasType S Φ.dshift.dshift Γ8.dshift.dshift (.var 7) (Q.tren ρ8).dshift.dshift := hx8.dshift.dshift
      have hy8d : HasType S Φ.dshift.dshift Γ8.dshift.dshift (.var 6) (Q.tren ρ8).dshift.dshift := hy8.dshift.dshift
      have hp8d : HasType S Φ.dshift.dshift Γ8.dshift.dshift (.var 5) (.pathP (Q.tren ρ8).dshift.dshift.dshift (.var 7) (.var 6)) := by
        have h := hp8.dshift.dshift
        change HasType S Φ.dshift.dshift Γ8.dshift.dshift (.var 5)
          (.pathP (((Q.dshift.tren ρ8).dsubst DSub.shift.lift).dsubst DSub.shift.lift) (.var 7) (.var 6)) at h
        rw [ty_tren_dshift_lift2] at h; exact h
      have hq8d : HasType S Φ.dshift.dshift Γ8.dshift.dshift (.var 4) (.pathP (Q.tren ρ8).dshift.dshift.dshift (.var 7) (.var 6)) := by
        have h := hq8.dshift.dshift
        change HasType S Φ.dshift.dshift Γ8.dshift.dshift (.var 4)
          (.pathP (((Q.dshift.tren ρ8).dsubst DSub.shift.lift).dsubst DSub.shift.lift) (.var 7) (.var 6)) at h
        rw [ty_tren_dshift_lift2] at h; exact h
      simpa only [Q, Ty.dshift, Ty.tren, Ty.dsubst] using HasType.quotTrunc (.var 1) (.var 0) hx8d hy8d hp8d hq8d
    · change HasType S Φ.dshift.dshift Γ8.dshift.dshift (.var (ρ8 j)) ((Γ.dshift.dshift.lookup j).tshift.tsubst TSub.quotTruncSub)
      have hty : (Γ.dshift.dshift.lookup j).tshift.tsubst TSub.quotTruncSub = (Γ.dshift.dshift.lookup j).tren ρ8 := by
        rw [Ty.tshift, Ty.tsubst_tren]
        have h : (fun z : Fin n => TSub.quotTruncSub (d := d) (n := n) (TRen.shift z)) = TSub.ofRen ρ8 := rfl
        rw [h, Ty.tsubst_ofRen]
      rw [hty]
      have hv := HasType.var hΓ8.dshift.dshift (ρ8 j)
      have hlk : Γ8.dshift.dshift.lookup (ρ8 j) = (Γ.dshift.dshift.lookup j).tren ρ8 := by
        simp only [Γ8, Γ7, Γ6, Γ5, Γ4, Γ3, Γ2, Γ1, ρ8, Ctx.dshift, Ctx.lookup_dsubst, Ctx.lookup_succ,
          Ty.tshift, Ty.dsubst_tren_comm, Ty.tren_comp]; rfl
      rw [← hlk]; exact hv
  have hInnerEq : TyEq S Φ.dshift.dshift Γ8.dshift.dshift
      (C.dshift.dshift.tsubst TSub.quotTruncSub) (C'.dshift.dshift.tsubst TSub.quotTruncSub) :=
    hCeq.dshift.dshift.tsubst hΓ8.dshift.dshift hSubTr
  -- Inner PathP endpoints: u = var 3 at j=0, v = var 2 at j=1 (in dim d+1, ctx Γ8.dshift)
  have hSubTr_s : ∀ (e : Dim (d + 1)),
      SubValid S Φ.dshift Γ8.dshift Γ1.dshift (TSub.dsubst (DSub.single e) TSub.quotTruncSub) := fun e idx => by
    have h := (hSubTr idx).dsubst (DSub.single e)
    rw [faceCtx_dsubst1_dshift, Ty.tsubst_dsubst_comm] at h
    have hL : (Γ1.dshift.dshift.lookup idx).dsubst (DSub.single e) = Γ1.dshift.lookup idx := by
      have h1 := Ctx.lookup_dsubst (DSub.single e) Γ1.dshift.dshift idx
      rw [← h1, Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id]
    rw [hL] at h
    have hΓ8' : Γ8.dshift.dshift.dsubst (DSub.single e) = Γ8.dshift := by
      have hcomp : DSub.comp (DSub.single e) (DSub.comp DSub.shift DSub.shift) = DSub.shift := by
        funext i; rfl
      simp only [Ctx.dshift, Ctx.dsubst_comp, hcomp]
    rw [hΓ8'] at h; exact h
  have hSubTr_s0 : SubEq S Φ.dshift Γ8.dshift Γ1.dshift (TSub.dsubst (DSub.single .zero) TSub.quotTruncSub)
      (TSub.ofRen (TRen.comp TRen.shift (TRen.comp TRen.shift (TRen.comp TRen.shift (TRen.comp TRen.shift TRen.quotSetX))))) := by
    intro idx
    refine Fin.cases ?_ (fun j => ?_) idx
    · change TmEq S Φ.dshift Γ8.dshift (.quotTrunc (.var 7) (.var 6) (.var 5) (.var 4) (.var 0) .zero) (.var 7)
        (Q.dshift.tshift.tsubst _)
      have hty : Q.dshift.tshift.tsubst (TSub.dsubst (DSub.single .zero) TSub.quotTruncSub) = (Q.tren ρ8).dshift := by
        rw [Ty.tshift, Ty.tsubst_tren]
        have h : (fun z : Fin n => TSub.dsubst (DSub.single .zero) (TSub.quotTruncSub (d := d) (n := n)) (TRen.shift z)) =
            TSub.ofRen ρ8 := rfl
        rw [h, Ty.tsubst_ofRen]
        simp only [Ty.dshift, Ty.dsubst_tren_comm]
      rw [hty]
      have hp8d : HasType S Φ.dshift Γ8.dshift (.var 5) (.pathP (Q.tren ρ8).dshift.dshift (.var 7) (.var 6)) := by
        have h := hp8.dshift
        change HasType S Φ.dshift Γ8.dshift (.var 5) (.pathP ((Q.dshift.tren ρ8).dsubst DSub.shift.lift) (.var 7) (.var 6)) at h
        rw [ty_tren_dshift_lift] at h; exact h
      have hq8d : HasType S Φ.dshift Γ8.dshift (.var 4) (.pathP (Q.tren ρ8).dshift.dshift (.var 7) (.var 6)) := by
        have h := hq8.dshift
        change HasType S Φ.dshift Γ8.dshift (.var 4) (.pathP ((Q.dshift.tren ρ8).dsubst DSub.shift.lift) (.var 7) (.var 6)) at h
        rw [ty_tren_dshift_lift] at h; exact h
      simpa only [Q, Ty.dshift, Ty.tren, Ty.dsubst, Tm.dshift, Tm.dsubst] using TmEq.quotTrunc_s0 (.var 0) hx8.dshift hy8.dshift hp8d hq8d
    · change TmEq S Φ.dshift Γ8.dshift (.var (ρ8 j)) (.var (ρ8 j)) ((Γ.dshift.lookup j).tshift.tsubst _)
      have hty : (Γ.dshift.lookup j).tshift.tsubst (TSub.dsubst (DSub.single .zero) TSub.quotTruncSub) = (Γ.dshift.lookup j).tren ρ8 := by
        rw [Ty.tshift, Ty.tsubst_tren]
        have h : (fun z : Fin n => TSub.dsubst (DSub.single .zero) (TSub.quotTruncSub (d := d) (n := n)) (TRen.shift z)) =
            TSub.ofRen ρ8 := rfl
        rw [h, Ty.tsubst_ofRen]
      rw [hty]
      have hv := HasType.var hΓ8.dshift (ρ8 j)
      have hlk : Γ8.dshift.lookup (ρ8 j) = (Γ.dshift.lookup j).tren ρ8 := by
        simp only [Γ8, Γ7, Γ6, Γ5, Γ4, Γ3, Γ2, Γ1, ρ8, Ctx.dshift, Ctx.lookup_dsubst, Ctx.lookup_succ,
          Ty.tshift, Ty.dsubst_tren_comm, Ty.tren_comp]; rfl
      rw [← hlk]; exact .refl hv
  have hSubTr_s1 : SubEq S Φ.dshift Γ8.dshift Γ1.dshift (TSub.dsubst (DSub.single .one) TSub.quotTruncSub)
      (TSub.ofRen (TRen.comp TRen.shift (TRen.comp TRen.shift (TRen.comp TRen.shift TRen.quotSetY)))) := by
    intro idx
    refine Fin.cases ?_ (fun j => ?_) idx
    · change TmEq S Φ.dshift Γ8.dshift (.quotTrunc (.var 7) (.var 6) (.var 5) (.var 4) (.var 0) .one) (.var 6)
        (Q.dshift.tshift.tsubst _)
      have hty : Q.dshift.tshift.tsubst (TSub.dsubst (DSub.single .one) TSub.quotTruncSub) = (Q.tren ρ8).dshift := by
        rw [Ty.tshift, Ty.tsubst_tren]
        have h : (fun z : Fin n => TSub.dsubst (DSub.single .one) (TSub.quotTruncSub (d := d) (n := n)) (TRen.shift z)) =
            TSub.ofRen ρ8 := rfl
        rw [h, Ty.tsubst_ofRen]
        simp only [Ty.dshift, Ty.dsubst_tren_comm]
      rw [hty]
      have hp8d : HasType S Φ.dshift Γ8.dshift (.var 5) (.pathP (Q.tren ρ8).dshift.dshift (.var 7) (.var 6)) := by
        have h := hp8.dshift
        change HasType S Φ.dshift Γ8.dshift (.var 5) (.pathP ((Q.dshift.tren ρ8).dsubst DSub.shift.lift) (.var 7) (.var 6)) at h
        rw [ty_tren_dshift_lift] at h; exact h
      have hq8d : HasType S Φ.dshift Γ8.dshift (.var 4) (.pathP (Q.tren ρ8).dshift.dshift (.var 7) (.var 6)) := by
        have h := hq8.dshift
        change HasType S Φ.dshift Γ8.dshift (.var 4) (.pathP ((Q.dshift.tren ρ8).dsubst DSub.shift.lift) (.var 7) (.var 6)) at h
        rw [ty_tren_dshift_lift] at h; exact h
      simpa only [Q, Ty.dshift, Ty.tren, Ty.dsubst, Tm.dshift, Tm.dsubst] using TmEq.quotTrunc_s1 (.var 0) hx8.dshift hy8.dshift hp8d hq8d
    · change TmEq S Φ.dshift Γ8.dshift (.var (ρ8 j)) (.var (ρ8 j)) ((Γ.dshift.lookup j).tshift.tsubst _)
      have hty : (Γ.dshift.lookup j).tshift.tsubst (TSub.dsubst (DSub.single .one) TSub.quotTruncSub) = (Γ.dshift.lookup j).tren ρ8 := by
        rw [Ty.tshift, Ty.tsubst_tren]
        have h : (fun z : Fin n => TSub.dsubst (DSub.single .one) (TSub.quotTruncSub (d := d) (n := n)) (TRen.shift z)) =
            TSub.ofRen ρ8 := rfl
        rw [h, Ty.tsubst_ofRen]
      rw [hty]
      have hv := HasType.var hΓ8.dshift (ρ8 j)
      have hlk : Γ8.dshift.lookup (ρ8 j) = (Γ.dshift.lookup j).tren ρ8 := by
        simp only [Γ8, Γ7, Γ6, Γ5, Γ4, Γ3, Γ2, Γ1, ρ8, Ctx.dshift, Ctx.lookup_dsubst, Ctx.lookup_succ,
          Ty.tshift, Ty.dsubst_tren_comm, Ty.tren_comp]; rfl
      rw [← hlk]; exact .refl hv
  have hu8d : HasType S Φ.dshift Γ8.dshift (.var 3) ((C.dshift.dshift.tsubst TSub.quotTruncSub).dsubst1 .zero) := by
    have hv' : HasType S Φ.dshift Γ8.dshift (.var 3)
        (C.dshift.tsubst (TSub.ofRen (TRen.comp TRen.shift (TRen.comp TRen.shift (TRen.comp TRen.shift (TRen.comp TRen.shift TRen.quotSetX)))))) := by
      rw [Ty.tsubst_ofRen]
      have hlk : Γ8.dshift.lookup 3 =
          C.dshift.tren (TRen.comp TRen.shift (TRen.comp TRen.shift (TRen.comp TRen.shift (TRen.comp TRen.shift TRen.quotSetX)))) := by
        have hf3 : (3 : Fin (n + 8)) = Fin.succ (Fin.succ (Fin.succ 0)) := rfl
        rw [hf3]; simp only [Γ8, Γ7, Γ6, Γ5, Ctx.dshift, Ctx.lookup_dsubst, Ctx.lookup_succ, Ctx.lookup_zero,
          Ty.tshift, Ty.dshift, Ty.dsubst_tren_comm, Ty.tren_comp]
      rw [← hlk]; exact HasType.var hΓ8.dshift 3
    have hty : TyEq S Φ.dshift Γ8.dshift ((C.dshift.dshift.tsubst TSub.quotTruncSub).dsubst1 .zero)
        (C.dshift.tsubst (TSub.ofRen (TRen.comp TRen.shift (TRen.comp TRen.shift (TRen.comp TRen.shift (TRen.comp TRen.shift TRen.quotSetX)))))) := by
      rw [Ty.dsubst1, Ty.tsubst_dsubst_comm, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id]
      exact hC1.dshift.tsubst_cong hΓ8.dshift (hSubTr_s .zero) hSubTr_s0
    exact .conv hv' hty.sym
  have hv8d : HasType S Φ.dshift Γ8.dshift (.var 2) ((C.dshift.dshift.tsubst TSub.quotTruncSub).dsubst1 .one) := by
    have hv' : HasType S Φ.dshift Γ8.dshift (.var 2)
        (C.dshift.tsubst (TSub.ofRen (TRen.comp TRen.shift (TRen.comp TRen.shift (TRen.comp TRen.shift TRen.quotSetY))))) := by
      rw [Ty.tsubst_ofRen]
      have hlk : Γ8.dshift.lookup 2 =
          C.dshift.tren (TRen.comp TRen.shift (TRen.comp TRen.shift (TRen.comp TRen.shift TRen.quotSetY))) := by
        have hf2 : (2 : Fin (n + 8)) = Fin.succ (Fin.succ 0) := rfl
        rw [hf2]; simp only [Γ8, Γ7, Γ6, Ctx.dshift, Ctx.lookup_dsubst, Ctx.lookup_succ, Ctx.lookup_zero,
          Ty.tshift, Ty.dshift, Ty.dsubst_tren_comm, Ty.tren_comp]
      rw [← hlk]; exact HasType.var hΓ8.dshift 2
    have hty : TyEq S Φ.dshift Γ8.dshift ((C.dshift.dshift.tsubst TSub.quotTruncSub).dsubst1 .one)
        (C.dshift.tsubst (TSub.ofRen (TRen.comp TRen.shift (TRen.comp TRen.shift (TRen.comp TRen.shift TRen.quotSetY))))) := by
      rw [Ty.dsubst1, Ty.tsubst_dsubst_comm, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id]
      exact hC1.dshift.tsubst_cong hΓ8.dshift (hSubTr_s .one) hSubTr_s1
    exact .conv hv' hty.sym
  have hInnerPathEq : TyEq S Φ.dshift Γ8.dshift
      (.pathP (C.dshift.dshift.tsubst TSub.quotTruncSub) (.var 3) (.var 2))
      (.pathP (C'.dshift.dshift.tsubst TSub.quotTruncSub) (.var 3) (.var 2)) :=
    .pathP hInnerEq (.refl hu8d) (.refl hv8d)
  -- Outer PathP endpoints: hp = var 1 at i=0, hq = var 0 at i=1 (in dim d, ctx Γ8)
  have hSubTr_r : ∀ (e : Dim d),
      SubValid S Φ.dshift Γ8.dshift Γ1.dshift (TSub.dsubst (DSub.lift (DSub.single e)) TSub.quotTruncSub) := fun e idx => by
    have h := (hSubTr idx).dsubst (DSub.lift (DSub.single e))
    rw [FaceCtx.dshift_dsubst, faceCtx_dsubst1_dshift, Ty.tsubst_dsubst_comm] at h
    have hL : (Γ1.dshift.dshift.lookup idx).dsubst (DSub.lift (DSub.single e)) = Γ1.dshift.lookup idx := by
      have h1 := Ctx.lookup_dsubst (DSub.lift (DSub.single e)) Γ1.dshift.dshift idx
      rw [← h1]
      simp only [Ctx.dshift, Ctx.dsubst_comp]
      have hcomp : DSub.comp (DSub.lift (DSub.single e)) (DSub.comp DSub.shift DSub.shift) = DSub.shift := by
        funext i; rfl
      rw [hcomp]
    rw [hL] at h
    have hΓ8' : Γ8.dshift.dshift.dsubst (DSub.lift (DSub.single e)) = Γ8.dshift := by
      simp only [Ctx.dshift, Ctx.dsubst_comp]
      have hcomp : DSub.comp (DSub.lift (DSub.single e)) (DSub.comp DSub.shift DSub.shift) = DSub.shift := by
        funext i; rfl
      rw [hcomp]
    rw [hΓ8'] at h; exact h
  have hSubTr_r0 : SubEq S Φ.dshift Γ8.dshift Γ1.dshift
      (TSub.dsubst (DSub.lift (DSub.single .zero)) TSub.quotTruncSub)
      (TSub.comp (TSub.ofRen (TRen.comp TRen.shift TRen.shift)) TSub.quotSetP) := by
    intro idx
    refine Fin.cases ?_ (fun j => ?_) idx
    · change TmEq S Φ.dshift Γ8.dshift (.quotTrunc (.var 7) (.var 6) (.var 5) (.var 4) .zero (.var 0))
        (.papp (.var 5) (.var 0)) (Q.dshift.tshift.tsubst _)
      have hty : Q.dshift.tshift.tsubst (TSub.dsubst (DSub.lift (DSub.single .zero)) TSub.quotTruncSub) = (Q.tren ρ8).dshift := by
        rw [Ty.tshift, Ty.tsubst_tren]
        have h : (fun z : Fin n => TSub.dsubst (DSub.lift (DSub.single .zero)) (TSub.quotTruncSub (d := d) (n := n)) (TRen.shift z)) =
            TSub.ofRen ρ8 := rfl
        rw [h, Ty.tsubst_ofRen]
        simp only [Ty.dshift, Ty.dsubst_tren_comm]
      rw [hty]
      have hp8d : HasType S Φ.dshift Γ8.dshift (.var 5) (.pathP (Q.tren ρ8).dshift.dshift (.var 7) (.var 6)) := by
        have h := hp8.dshift
        change HasType S Φ.dshift Γ8.dshift (.var 5) (.pathP ((Q.dshift.tren ρ8).dsubst DSub.shift.lift) (.var 7) (.var 6)) at h
        rw [ty_tren_dshift_lift] at h; exact h
      have hq8d : HasType S Φ.dshift Γ8.dshift (.var 4) (.pathP (Q.tren ρ8).dshift.dshift (.var 7) (.var 6)) := by
        have h := hq8.dshift
        change HasType S Φ.dshift Γ8.dshift (.var 4) (.pathP ((Q.dshift.tren ρ8).dsubst DSub.shift.lift) (.var 7) (.var 6)) at h
        rw [ty_tren_dshift_lift] at h; exact h
      simpa only [Q, Ty.dshift, Ty.tren, Ty.dsubst, Tm.dshift, Tm.dsubst] using TmEq.quotTrunc_r0 (.var 0) hx8.dshift hy8.dshift hp8d hq8d
    · change TmEq S Φ.dshift Γ8.dshift (.var (ρ8 j)) (.var (ρ8 j)) ((Γ.dshift.lookup j).tshift.tsubst _)
      have hty : (Γ.dshift.lookup j).tshift.tsubst (TSub.dsubst (DSub.lift (DSub.single .zero)) TSub.quotTruncSub) =
          (Γ.dshift.lookup j).tren ρ8 := by
        rw [Ty.tshift, Ty.tsubst_tren]
        have h : (fun z : Fin n => TSub.dsubst (DSub.lift (DSub.single .zero)) (TSub.quotTruncSub (d := d) (n := n)) (TRen.shift z)) =
            TSub.ofRen ρ8 := rfl
        rw [h, Ty.tsubst_ofRen]
      rw [hty]
      have hv := HasType.var hΓ8.dshift (ρ8 j)
      have hlk : Γ8.dshift.lookup (ρ8 j) = (Γ.dshift.lookup j).tren ρ8 := by
        simp only [Γ8, Γ7, Γ6, Γ5, Γ4, Γ3, Γ2, Γ1, ρ8, Ctx.dshift, Ctx.lookup_dsubst, Ctx.lookup_succ,
          Ty.tshift, Ty.dsubst_tren_comm, Ty.tren_comp]; rfl
      rw [← hlk]; exact .refl hv
  have hSubTr_r1 : SubEq S Φ.dshift Γ8.dshift Γ1.dshift
      (TSub.dsubst (DSub.lift (DSub.single .one)) TSub.quotTruncSub)
      (TSub.comp (TSub.ofRen TRen.shift) TSub.quotSetQ) := by
    intro idx
    refine Fin.cases ?_ (fun j => ?_) idx
    · change TmEq S Φ.dshift Γ8.dshift (.quotTrunc (.var 7) (.var 6) (.var 5) (.var 4) .one (.var 0))
        (.papp (.var 4) (.var 0)) (Q.dshift.tshift.tsubst _)
      have hty : Q.dshift.tshift.tsubst (TSub.dsubst (DSub.lift (DSub.single .one)) TSub.quotTruncSub) = (Q.tren ρ8).dshift := by
        rw [Ty.tshift, Ty.tsubst_tren]
        have h : (fun z : Fin n => TSub.dsubst (DSub.lift (DSub.single .one)) (TSub.quotTruncSub (d := d) (n := n)) (TRen.shift z)) =
            TSub.ofRen ρ8 := rfl
        rw [h, Ty.tsubst_ofRen]
        simp only [Ty.dshift, Ty.dsubst_tren_comm]
      rw [hty]
      have hp8d : HasType S Φ.dshift Γ8.dshift (.var 5) (.pathP (Q.tren ρ8).dshift.dshift (.var 7) (.var 6)) := by
        have h := hp8.dshift
        change HasType S Φ.dshift Γ8.dshift (.var 5) (.pathP ((Q.dshift.tren ρ8).dsubst DSub.shift.lift) (.var 7) (.var 6)) at h
        rw [ty_tren_dshift_lift] at h; exact h
      have hq8d : HasType S Φ.dshift Γ8.dshift (.var 4) (.pathP (Q.tren ρ8).dshift.dshift (.var 7) (.var 6)) := by
        have h := hq8.dshift
        change HasType S Φ.dshift Γ8.dshift (.var 4) (.pathP ((Q.dshift.tren ρ8).dsubst DSub.shift.lift) (.var 7) (.var 6)) at h
        rw [ty_tren_dshift_lift] at h; exact h
      simpa only [Q, Ty.dshift, Ty.tren, Ty.dsubst, Tm.dshift, Tm.dsubst] using TmEq.quotTrunc_r1 (.var 0) hx8.dshift hy8.dshift hp8d hq8d
    · change TmEq S Φ.dshift Γ8.dshift (.var (ρ8 j)) (.var (ρ8 j)) ((Γ.dshift.lookup j).tshift.tsubst _)
      have hty : (Γ.dshift.lookup j).tshift.tsubst (TSub.dsubst (DSub.lift (DSub.single .one)) TSub.quotTruncSub) =
          (Γ.dshift.lookup j).tren ρ8 := by
        rw [Ty.tshift, Ty.tsubst_tren]
        have h : (fun z : Fin n => TSub.dsubst (DSub.lift (DSub.single .one)) (TSub.quotTruncSub (d := d) (n := n)) (TRen.shift z)) =
            TSub.ofRen ρ8 := rfl
        rw [h, Ty.tsubst_ofRen]
      rw [hty]
      have hv := HasType.var hΓ8.dshift (ρ8 j)
      have hlk : Γ8.dshift.lookup (ρ8 j) = (Γ.dshift.lookup j).tren ρ8 := by
        simp only [Γ8, Γ7, Γ6, Γ5, Γ4, Γ3, Γ2, Γ1, ρ8, Ctx.dshift, Ctx.lookup_dsubst, Ctx.lookup_succ,
          Ty.tshift, Ty.dsubst_tren_comm, Ty.tren_comp]; rfl
      rw [← hlk]; exact .refl hv
  have hhp8 : HasType S Φ Γ8 (.var 1)
      ((Ty.pathP (C.dshift.dshift.tsubst TSub.quotTruncSub) (.var 3) (.var 2)).dsubst1 .zero) := by
    have hv' : HasType S Φ Γ8 (.var 1)
        (.pathP ((C.dshift.tsubst TSub.quotSetP).tren (TRen.comp TRen.shift TRen.shift)) (.var 3) (.var 2)) := by
      have hlk : Γ8.lookup 1 = .pathP ((C.dshift.tsubst TSub.quotSetP).tren (TRen.comp TRen.shift TRen.shift)) (.var 3) (.var 2) := by
        have hf1 : (1 : Fin (n + 8)) = Fin.succ 0 := rfl
        rw [hf1]; simp only [Γ8, Γ7, HpTy, Ctx.lookup_succ, Ctx.lookup_zero, Ty.tshift, Ty.tren, Ty.tren_comp, Tm.tren]; rfl
      rw [← hlk]; exact HasType.var hΓ8 1
    have hLine : TyEq S Φ.dshift Γ8.dshift
        ((C.dshift.dshift.tsubst TSub.quotTruncSub).dsubst (DSub.lift (DSub.single .zero)))
        ((C.dshift.tsubst TSub.quotSetP).tren (TRen.comp TRen.shift TRen.shift)) := by
      rw [Ty.tsubst_dsubst_comm]
      have hC_sh : C.dshift.dshift.dsubst (DSub.lift (DSub.single .zero)) = C.dshift := by
        simp only [Ty.dshift, Ty.dsubst_comp]; congr 1
      rw [hC_sh]
      have h := hC1.dshift.tsubst_cong hΓ8.dshift (hSubTr_r .zero) hSubTr_r0
      rw [← Ty.tsubst_comp, Ty.tsubst_ofRen] at h; exact h
    have hty0 : TyEq S Φ Γ8
        ((Ty.pathP (C.dshift.dshift.tsubst TSub.quotTruncSub) (.var 3) (.var 2)).dsubst1 .zero)
        (.pathP ((C.dshift.tsubst TSub.quotSetP).tren (TRen.comp TRen.shift TRen.shift)) (.var 3) (.var 2)) := by
      change TyEq S Φ Γ8
        (.pathP ((C.dshift.dshift.tsubst TSub.quotTruncSub).dsubst (DSub.lift (DSub.single .zero))) (.var 3) (.var 2)) _
      have hu8_0 : HasType S Φ Γ8 (.var 3) (((C.dshift.dshift.tsubst TSub.quotTruncSub).dsubst (DSub.lift (DSub.single .zero))).dsubst1 .zero) := by
        have h := hu8d.dsubst1 .zero
        simp only [Ty.dsubst1, Ty.dsubst_comp] at h ⊢
        have hc : DSub.comp (DSub.single (d := d) .zero) (DSub.single (d := d + 1) .zero) =
            DSub.comp (DSub.single (d := d) .zero) (DSub.lift (DSub.single (d := d) .zero)) := by
          funext i; refine Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i
        rw [hc] at h; exact h
      have hv8_1 : HasType S Φ Γ8 (.var 2) (((C.dshift.dshift.tsubst TSub.quotTruncSub).dsubst (DSub.lift (DSub.single .zero))).dsubst1 .one) := by
        have h := hv8d.dsubst1 .zero
        simp only [Ty.dsubst1, Ty.dsubst_comp] at h ⊢
        have hc : DSub.comp (DSub.single (d := d) .zero) (DSub.single (d := d + 1) .one) =
            DSub.comp (DSub.single (d := d) .one) (DSub.lift (DSub.single (d := d) .zero)) := by
          funext i; refine Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i
        rw [hc] at h; exact h
      exact .pathP hLine (.refl hu8_0) (.refl hv8_1)
    exact .conv hv' hty0.sym
  have hhq8 : HasType S Φ Γ8 (.var 0)
      ((Ty.pathP (C.dshift.dshift.tsubst TSub.quotTruncSub) (.var 3) (.var 2)).dsubst1 .one) := by
    have hv' : HasType S Φ Γ8 (.var 0)
        (.pathP ((C.dshift.tsubst TSub.quotSetQ).tren TRen.shift) (.var 3) (.var 2)) := by
      have hlk : Γ8.lookup 0 = .pathP ((C.dshift.tsubst TSub.quotSetQ).tren TRen.shift) (.var 3) (.var 2) := by
        simp only [Γ8, HqTy, Ctx.lookup_zero, Ty.tshift, Ty.tren, Tm.tren]; rfl
      rw [← hlk]; exact HasType.var hΓ8 0
    have hLine : TyEq S Φ.dshift Γ8.dshift
        ((C.dshift.dshift.tsubst TSub.quotTruncSub).dsubst (DSub.lift (DSub.single .one)))
        ((C.dshift.tsubst TSub.quotSetQ).tren TRen.shift) := by
      rw [Ty.tsubst_dsubst_comm]
      have hC_sh : C.dshift.dshift.dsubst (DSub.lift (DSub.single .one)) = C.dshift := by
        simp only [Ty.dshift, Ty.dsubst_comp]; congr 1
      rw [hC_sh]
      have h := hC1.dshift.tsubst_cong hΓ8.dshift (hSubTr_r .one) hSubTr_r1
      rw [← Ty.tsubst_comp, Ty.tsubst_ofRen] at h; exact h
    have hty1 : TyEq S Φ Γ8
        ((Ty.pathP (C.dshift.dshift.tsubst TSub.quotTruncSub) (.var 3) (.var 2)).dsubst1 .one)
        (.pathP ((C.dshift.tsubst TSub.quotSetQ).tren TRen.shift) (.var 3) (.var 2)) := by
      change TyEq S Φ Γ8
        (.pathP ((C.dshift.dshift.tsubst TSub.quotTruncSub).dsubst (DSub.lift (DSub.single .one))) (.var 3) (.var 2)) _
      have hu8_0 : HasType S Φ Γ8 (.var 3) (((C.dshift.dshift.tsubst TSub.quotTruncSub).dsubst (DSub.lift (DSub.single .one))).dsubst1 .zero) := by
        have h := hu8d.dsubst1 .one
        simp only [Ty.dsubst1, Ty.dsubst_comp] at h ⊢
        have hc : DSub.comp (DSub.single (d := d) .one) (DSub.single (d := d + 1) .zero) =
            DSub.comp (DSub.single (d := d) .zero) (DSub.lift (DSub.single (d := d) .one)) := by
          funext i; refine Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i
        rw [hc] at h; exact h
      have hv8_1 : HasType S Φ Γ8 (.var 2) (((C.dshift.dshift.tsubst TSub.quotTruncSub).dsubst (DSub.lift (DSub.single .one))).dsubst1 .one) := by
        have h := hv8d.dsubst1 .one
        simp only [Ty.dsubst1, Ty.dsubst_comp] at h ⊢
        have hc : DSub.comp (DSub.single (d := d) .one) (DSub.single (d := d + 1) .one) =
            DSub.comp (DSub.single (d := d) .one) (DSub.lift (DSub.single (d := d) .one)) := by
          funext i; refine Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i
        rw [hc] at h; exact h
      exact .pathP hLine (.refl hu8_0) (.refl hv8_1)
    exact .conv hv' hty1.sym
  exact .pi hQ (.refl hQ)
    (.pi hQ1 (.refl hQ1)
      (.pi hP2 (.refl hP2)
        (.pi hP3 (.refl hP3)
          (.pi hCx1 hCxEq
            (.pi hCy1 hCyEq
              (.pi hHpTy hHpEq
                (.pi hHqTy hHqEq
                  (.pathP hInnerPathEq (.refl hhp8) (.refl hhq8)))))))))

theorem quotRecEqReduct_hasType {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {R : Ty d (n + 2)} {C : Ty d (n + 1)} {f : Tm d (n + 1)}
    {eq a0 a1 rel : Tm d n} (r : Dim d)
    (heq : HasType S Φ Γ eq (quotEqTy A R C f))
    (ha0 : HasType S Φ Γ a0 A)
    (ha1 : HasType S Φ Γ a1 A)
    (hrel : HasType S Φ Γ rel (R.tsubst2 a0 a1)) :
    HasType S Φ Γ (quotRecEqReduct eq a0 a1 rel r) (C.tsubst1 (.quotEq a0 a1 rel r)) := by
  let P2 : Ty d (n + 3) := .pathP (C.dshift.tsubst TSub.quotEqSub) (f.tren TRen.quotEqL) (f.tren TRen.quotEqR)
  let P1 : Ty d (n + 2) := .pi R P2
  have h1 : HasType S Φ Γ (.app eq a0) (.pi A (P1.tsubst (TSub.lift (TSub.single a0)))) := by
    have h0 : HasType S Φ Γ (.app eq a0) ((Ty.pi A.tshift P1).tsubst1 a0) := .app heq ha0
    have hA_eq : A.tshift.tsubst1 a0 = A := ty_tshift_tsubst1 A a0
    simpa only [Ty.tsubst1, Ty.tsubst, hA_eq] using h0
  have hP2 : TSub.comp (TSub.single a1) (TSub.lift (TSub.single a0)) = TSub.pair2 a0 a1 := by
    funext z; refine Fin.cases rfl (fun w => ?_) z
    refine Fin.cases ?_ (fun _ => rfl) w
    change a0.tshift.tsubst (TSub.single a1) = a0
    rw [Tm.tshift, Tm.tsubst_tren]; exact Tm.tsubst_id a0
  have h2 : HasType S Φ Γ (.app (.app eq a0) a1)
      (.pi (R.tsubst2 a0 a1) (P2.tsubst (TSub.lift (TSub.pair2 a0 a1)))) := by
    have h0 := HasType.app h1 ha1
    rw [Ty.tsubst1, Ty.tsubst_comp, hP2] at h0
    simpa only [P1, Ty.tsubst, Ty.tsubst2] using h0
  have h3 := HasType.app h2 hrel
  rw [Ty.tsubst1, Ty.tsubst_comp] at h3
  simp only [P2, Ty.tsubst, Ty.tsubst_comp] at h3
  have h4 := HasType.papp h3 r
  have hBody : ((C.dshift.tsubst (TSub.comp (TSub.dshift (TSub.comp (TSub.single rel) (TSub.lift (TSub.pair2 a0 a1))))
      TSub.quotEqSub)).dsubst1 r) = C.tsubst1 (.quotEq a0 a1 rel r) := by
    rw [Ty.dsubst1, Ty.tsubst_dsubst_comm, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id, Ty.tsubst1]
    congr 1; funext z
    refine Fin.cases ?_ (fun k => ?_) z
    · change Tm.dsubst (DSub.single r)
        (Tm.tsubst (TSub.dshift (TSub.comp (TSub.single rel) (TSub.lift (TSub.pair2 a0 a1))))
          (.quotEq (.var 2) (.var 1) (.var 0) (.var 0))) = .quotEq a0 a1 rel r
      simp only [Tm.tsubst, TSub.dshift, TSub.dsubst, TSub.comp, Tm.dsubst, Dim.subst]
      have h2v : ((TSub.pair2 a0 a1).lift 2).tsubst (TSub.single rel) = a0 := by
        change a0.tshift.tsubst (TSub.single rel) = a0
        rw [Tm.tshift, Tm.tsubst_tren]; exact Tm.tsubst_id a0
      have h1v : ((TSub.pair2 a0 a1).lift 1).tsubst (TSub.single rel) = a1 := by
        change a1.tshift.tsubst (TSub.single rel) = a1
        rw [Tm.tshift, Tm.tsubst_tren]; exact Tm.tsubst_id a1
      have h0v : ((TSub.pair2 a0 a1).lift 0).tsubst (TSub.single rel) = rel := rfl
      rw [h2v, h1v, h0v]
      simp only [Tm.dsubst_comp, DSub.single_shift, Tm.dsubst_id]; rfl
    · rfl
  rw [hBody] at h4
  exact h4

private theorem tsub_comp_single_lift {d m n : Nat} (u : Tm d m) (γ : TSub d m n) :
    TSub.comp (TSub.single u) (TSub.lift γ) = Fin.cases u γ := by
  funext z
  refine Fin.cases rfl (fun k => ?_) z
  change (γ k).tshift.tsubst (TSub.single u) = γ k
  rw [Tm.tshift, Tm.tsubst_tren]; exact Tm.tsubst_id (γ k)

private theorem tm_dsubst1_dshift_q {d n : Nat} (t : Tm d n) (r : Dim d) :
    t.dshift.dsubst1 r = t :=
  Tm.dsubst1_dshift t r

set_option maxHeartbeats 600000 in
theorem quotRecTruncReduct_hasType {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {R : Ty d (n + 2)} {C : Ty d (n + 1)} {f : Tm d (n + 1)}
    {eq tr x y p q : Tm d n} (r s : Dim d)
    (hA : TyWf S Φ Γ A)
    (hR : TyWf S Φ (.snoc (.snoc Γ A) A.tshift) R)
    (hC : TyWf S Φ (.snoc Γ (.quot A R)) C)
    (hf : HasType S Φ (.snoc Γ A) f (C.tsubst TSub.quotInSub))
    (heq : HasType S Φ Γ eq (quotEqTy A R C f))
    (htr : HasType S Φ Γ tr (quotSetTy A R C))
    (hx : HasType S Φ Γ x (.quot A R))
    (hy : HasType S Φ Γ y (.quot A R))
    (hp : HasType S Φ Γ p (.pathP (Ty.quot A R).dshift x y))
    (hq : HasType S Φ Γ q (.pathP (Ty.quot A R).dshift x y)) :
    HasType S Φ Γ (quotRecTruncReduct C f eq tr x y p q r s) (C.tsubst1 (.quotTrunc x y p q r s)) := by
  have hΓ := hA.ctxWf
  let Q : Ty d n := .quot A R
  let rx := Tm.quotRec C f eq tr x
  let ry := Tm.quotRec C f eq tr y
  let rpBody := Tm.quotRec C.dshift f.dshift eq.dshift tr.dshift (.papp p.dshift (.var 0))
  let rqBody := Tm.quotRec C.dshift f.dshift eq.dshift tr.dshift (.papp q.dshift (.var 0))
  let rp := Tm.plam rpBody
  let rq := Tm.plam rqBody
  have hrx : HasType S Φ Γ rx (C.tsubst1 x) := .quotRec hA hR hC hf heq htr hx
  have hry : HasType S Φ Γ ry (C.tsubst1 y) := .quotRec hA hR hC hf heq htr hy
  -- Helper: quotRec lifted under one dimension binder
  have hR_ds : TyWf S Φ.dshift (.snoc (.snoc Γ.dshift A.dshift) A.dshift.tshift) R.dshift := by
    have h := hR.dshift
    simp only [Ctx.dsubst, Ty.dshift, Ty.tshift, Ty.dsubst_tren_comm] at h; exact h
  have hf_ds : HasType S Φ.dshift (.snoc Γ.dshift A.dshift) f.dshift (C.dshift.tsubst TSub.quotInSub) := by
    have h := hf.dshift; rw [Ty.dshift, Ty.quotInSub_dsubst] at h; exact h
  have heq_ds : HasType S Φ.dshift Γ.dshift eq.dshift (quotEqTy A.dshift R.dshift C.dshift f.dshift) := by
    have h := heq.dshift; rw [Ty.dshift, quotEqTy_dsubst] at h; exact h
  have htr_ds : HasType S Φ.dshift Γ.dshift tr.dshift (quotSetTy A.dshift R.dshift C.dshift) := by
    have h := htr.dshift; rw [Ty.dshift, quotSetTy_dsubst] at h; exact h
  have hmkPath : ∀ (w : Tm d n) (hw : HasType S Φ Γ w (.pathP Q.dshift x y)),
      HasType S Φ Γ (.plam (.quotRec C.dshift f.dshift eq.dshift tr.dshift (.papp w.dshift (.var 0))))
        (.pathP (C.dshift.tsubst1 (.papp w.dshift (.var 0))) rx ry) := fun w hw => by
    have hw_ds : HasType S Φ.dshift Γ.dshift w.dshift (.pathP Q.dshift.dshift x.dshift y.dshift) := by
      have h := hw.dshift
      simpa only [Ty.dshift, Ty.dsubst, ty_dshift_lift_dshift_q] using h
    have hw_app : HasType S Φ.dshift Γ.dshift (.papp w.dshift (.var 0)) Q.dshift := by
      have h := HasType.papp hw_ds (.var 0); rw [Ty.dsubst1_dshift] at h; exact h
    have hLine : TyWf S Φ.dshift Γ.dshift (C.dshift.tsubst1 (.papp w.dshift (.var 0))) :=
      hC.dshift.tsubst1 hΓ.dshift hw_app
    have hBody : HasType S Φ.dshift Γ.dshift
        (.quotRec C.dshift f.dshift eq.dshift tr.dshift (.papp w.dshift (.var 0)))
        (C.dshift.tsubst1 (.papp w.dshift (.var 0))) :=
      .quotRec hA.dshift hR_ds hC.dshift hf_ds heq_ds htr_ds hw_app
    have h0 : TmEq S Φ Γ
        ((Tm.quotRec C.dshift f.dshift eq.dshift tr.dshift (.papp w.dshift (.var 0))).dsubst1 .zero) rx
        ((C.dshift.tsubst1 (.papp w.dshift (.var 0))).dsubst1 .zero) := by
      rw [ty_tsubst1_dsubst1, Ty.dsubst1_dshift]
      change TmEq S Φ Γ (.quotRec (C.dshift.dsubst1 .zero) (f.dshift.dsubst1 .zero)
        (eq.dshift.dsubst1 .zero) (tr.dshift.dsubst1 .zero) (.papp (w.dshift.dsubst1 .zero) .zero))
        rx (C.tsubst1 (.papp (w.dshift.dsubst1 .zero) .zero))
      rw [Ty.dsubst1_dshift, Tm.dsubst1_dshift, Tm.dsubst1_dshift, Tm.dsubst1_dshift, Tm.dsubst1_dshift]
      have hp0 : TmEq S Φ Γ (.papp w .zero) x Q := by
        have h := TmEq.papp_zero hw; rw [Ty.dsubst1_dshift] at h; exact h
      exact .quotRec_cong hA hR hC (.refl hC) (.refl hf) (.refl heq) (.refl htr) hp0
    have h1 : TmEq S Φ Γ
        ((Tm.quotRec C.dshift f.dshift eq.dshift tr.dshift (.papp w.dshift (.var 0))).dsubst1 .one) ry
        ((C.dshift.tsubst1 (.papp w.dshift (.var 0))).dsubst1 .one) := by
      rw [ty_tsubst1_dsubst1, Ty.dsubst1_dshift]
      change TmEq S Φ Γ (.quotRec (C.dshift.dsubst1 .one) (f.dshift.dsubst1 .one)
        (eq.dshift.dsubst1 .one) (tr.dshift.dsubst1 .one) (.papp (w.dshift.dsubst1 .one) .one))
        ry (C.tsubst1 (.papp (w.dshift.dsubst1 .one) .one))
      rw [Ty.dsubst1_dshift, Tm.dsubst1_dshift, Tm.dsubst1_dshift, Tm.dsubst1_dshift, Tm.dsubst1_dshift]
      have hp1 : TmEq S Φ Γ (.papp w .one) y Q := by
        have h := TmEq.papp_one hw; rw [Ty.dsubst1_dshift] at h; exact h
      exact .quotRec_cong hA hR hC (.refl hC) (.refl hf) (.refl heq) (.refl htr) hp1
    exact .plam hLine hBody h0 h1
  have hrp : HasType S Φ Γ rp (.pathP (C.dshift.tsubst1 (.papp p.dshift (.var 0))) rx ry) := hmkPath p hp
  have hrq : HasType S Φ Γ rq (.pathP (C.dshift.tsubst1 (.papp q.dshift (.var 0))) rx ry) := hmkPath q hq
  -- Telescope substitutions γ1..γ8 for applying tr to x, y, p, q, rx, ry, rp, rq
  let γ1 : TSub d n (n + 1) := TSub.single x
  let γ2 : TSub d n (n + 2) := Fin.cases y γ1
  let γ3 : TSub d n (n + 3) := Fin.cases p γ2
  let γ4 : TSub d n (n + 4) := Fin.cases q γ3
  let γ5 : TSub d n (n + 5) := Fin.cases rx γ4
  let γ6 : TSub d n (n + 6) := Fin.cases ry γ5
  let γ7 : TSub d n (n + 7) := Fin.cases rp γ6
  let γ8 : TSub d n (n + 8) := Fin.cases rq γ7
  let B8 : Ty d (n + 8) := .pathP (.pathP (C.dshift.dshift.tsubst TSub.quotTruncSub) (.var 3) (.var 2)) (.var 1) (.var 0)
  let B7 : Ty d (n + 7) := .pi (.pathP (C.dshift.tsubst TSub.quotSetQ) (.var 2) (.var 1)) B8
  let B6 : Ty d (n + 6) := .pi (.pathP (C.dshift.tsubst TSub.quotSetP) (.var 1) (.var 0)) B7
  let B5 : Ty d (n + 5) := .pi (C.tren TRen.quotSetY) B6
  let B4 : Ty d (n + 4) := .pi (C.tren TRen.quotSetX) B5
  let B3 : Ty d (n + 3) := .pi (.pathP (Q.dshift.tren TRen.shift3) (.var 2) (.var 1)) B4
  let B2 : Ty d (n + 2) := .pi (.pathP (Q.dshift.tren TRen.shift2) (.var 1) (.var 0)) B3
  let B1 : Ty d (n + 1) := .pi Q.tshift B2
  have h1 : HasType S Φ Γ (.app tr x) (B1.tsubst γ1) := HasType.app htr hx
  have h2 : HasType S Φ Γ (.app (.app tr x) y) (B2.tsubst γ2) := by
    have hQ1 : Q.tshift.tsubst γ1 = Q := ty_tshift_tsubst1 Q x
    have h1' : HasType S Φ Γ (.app tr x) (.pi Q (B2.tsubst (TSub.lift γ1))) := by
      simpa only [B1, Ty.tsubst, hQ1] using h1
    have h := HasType.app h1' hy
    rw [Ty.tsubst1, Ty.tsubst_comp, tsub_comp_single_lift] at h; exact h
  have h3 : HasType S Φ Γ (.app (.app (.app tr x) y) p) (B3.tsubst γ3) := by
    have hQ2 : (Q.dshift.tren TRen.shift2).tsubst (TSub.dshift γ2) = Q.dshift := by
      rw [Ty.tsubst_tren]
      have heq' : (fun z : Fin n => TSub.dshift γ2 (TRen.shift2 z)) = TSub.id := rfl
      rw [heq', Ty.tsubst_id]
    have hg2_1 : γ2 1 = x := rfl
    have hg2_0 : γ2 0 = y := rfl
    have h2' : HasType S Φ Γ (.app (.app tr x) y) (.pi (.pathP Q.dshift x y) (B3.tsubst (TSub.lift γ2))) := by
      simpa only [B2, Ty.tsubst, hQ2, Tm.tsubst, hg2_1, hg2_0] using h2
    have h := HasType.app h2' hp
    rw [Ty.tsubst1, Ty.tsubst_comp, tsub_comp_single_lift] at h; exact h
  have h4 : HasType S Φ Γ (.app (.app (.app (.app tr x) y) p) q) (B4.tsubst γ4) := by
    have hQ3 : (Q.dshift.tren TRen.shift3).tsubst (TSub.dshift γ3) = Q.dshift := by
      rw [Ty.tsubst_tren]
      have heq' : (fun z : Fin n => TSub.dshift γ3 (TRen.shift3 z)) = TSub.id := rfl
      rw [heq', Ty.tsubst_id]
    have hg3_2 : γ3 2 = x := rfl
    have hg3_1 : γ3 1 = y := rfl
    have h3' : HasType S Φ Γ (.app (.app (.app tr x) y) p) (.pi (.pathP Q.dshift x y) (B4.tsubst (TSub.lift γ3))) := by
      simpa only [B3, Ty.tsubst, hQ3, Tm.tsubst, hg3_2, hg3_1] using h3
    have h := HasType.app h3' hq
    rw [Ty.tsubst1, Ty.tsubst_comp, tsub_comp_single_lift] at h; exact h
  have h5 : HasType S Φ Γ (.app (.app (.app (.app (.app tr x) y) p) q) rx) (B5.tsubst γ5) := by
    have hCx : (C.tren TRen.quotSetX).tsubst γ4 = C.tsubst1 x := by
      rw [Ty.tsubst_tren, Ty.tsubst1]; congr 1
      funext z; refine Fin.cases rfl (fun _ => rfl) z
    have h4' : HasType S Φ Γ (.app (.app (.app (.app tr x) y) p) q) (.pi (C.tsubst1 x) (B5.tsubst (TSub.lift γ4))) := by
      simpa only [B4, Ty.tsubst, hCx] using h4
    have h := HasType.app h4' hrx
    rw [Ty.tsubst1, Ty.tsubst_comp, tsub_comp_single_lift] at h; exact h
  have h6 : HasType S Φ Γ (.app (.app (.app (.app (.app (.app tr x) y) p) q) rx) ry) (B6.tsubst γ6) := by
    have hCy : (C.tren TRen.quotSetY).tsubst γ5 = C.tsubst1 y := by
      rw [Ty.tsubst_tren, Ty.tsubst1]; congr 1
      funext z; refine Fin.cases rfl (fun _ => rfl) z
    have h5' : HasType S Φ Γ (.app (.app (.app (.app (.app tr x) y) p) q) rx)
        (.pi (C.tsubst1 y) (B6.tsubst (TSub.lift γ5))) := by
      simpa only [B5, Ty.tsubst, hCy] using h5
    have h := HasType.app h5' hry
    rw [Ty.tsubst1, Ty.tsubst_comp, tsub_comp_single_lift] at h; exact h
  have h7 : HasType S Φ Γ (.app (.app (.app (.app (.app (.app (.app tr x) y) p) q) rx) ry) rp) (B7.tsubst γ7) := by
    have hCp : (C.dshift.tsubst TSub.quotSetP).tsubst (TSub.dshift γ6) = C.dshift.tsubst1 (.papp p.dshift (.var 0)) := by
      rw [Ty.tsubst_comp, Ty.tsubst1]; congr 1
      funext z; refine Fin.cases rfl (fun _ => rfl) z
    have hg6_1 : γ6 1 = rx := rfl
    have hg6_0 : γ6 0 = ry := rfl
    have h6' : HasType S Φ Γ (.app (.app (.app (.app (.app (.app tr x) y) p) q) rx) ry)
        (.pi (.pathP (C.dshift.tsubst1 (.papp p.dshift (.var 0))) rx ry) (B7.tsubst (TSub.lift γ6))) := by
      simpa only [B6, Ty.tsubst, hCp, Tm.tsubst, hg6_1, hg6_0] using h6
    have h := HasType.app h6' hrp
    rw [Ty.tsubst1, Ty.tsubst_comp, tsub_comp_single_lift] at h; exact h
  have h8 : HasType S Φ Γ (.app (.app (.app (.app (.app (.app (.app (.app tr x) y) p) q) rx) ry) rp) rq) (B8.tsubst γ8) := by
    have hCq : (C.dshift.tsubst TSub.quotSetQ).tsubst (TSub.dshift γ7) = C.dshift.tsubst1 (.papp q.dshift (.var 0)) := by
      rw [Ty.tsubst_comp, Ty.tsubst1]; congr 1
      funext z; refine Fin.cases rfl (fun _ => rfl) z
    have hg7_2 : γ7 2 = rx := rfl
    have hg7_1 : γ7 1 = ry := rfl
    have h7' : HasType S Φ Γ (.app (.app (.app (.app (.app (.app (.app tr x) y) p) q) rx) ry) rp)
        (.pi (.pathP (C.dshift.tsubst1 (.papp q.dshift (.var 0))) rx ry) (B8.tsubst (TSub.lift γ7))) := by
      simpa only [B7, Ty.tsubst, hCq, Tm.tsubst, hg7_2, hg7_1] using h7
    have h := HasType.app h7' hrq
    rw [Ty.tsubst1, Ty.tsubst_comp, tsub_comp_single_lift] at h; exact h
  have h9 := HasType.papp h8 r
  have h10 := HasType.papp h9 s
  have hTy10 : (((C.dshift.dshift.tsubst TSub.quotTruncSub).tsubst (TSub.dshift (TSub.dshift γ8))).dsubst (DSub.lift (DSub.single r))).dsubst1 s =
      C.tsubst1 (.quotTrunc x y p q r s) := by
    rw [Ty.tsubst_comp, Ty.dsubst1, Ty.dsubst_comp, Ty.tsubst_dsubst_comm]
    have hCsh : C.dshift.dshift.dsubst (DSub.comp (DSub.single s) (DSub.lift (DSub.single r))) = C := by
      simp only [Ty.dshift, Ty.dsubst_comp]
      have hc : DSub.comp (DSub.comp (DSub.single s) (DSub.lift (DSub.single r))) (DSub.comp DSub.shift DSub.shift) = DSub.id := by
        funext i; rfl
      rw [hc, Ty.dsubst_id]
    rw [hCsh, Ty.tsubst1]
    congr 1; funext z
    refine Fin.cases ?_ (fun k => rfl) z
    change Tm.dsubst (DSub.comp (DSub.single s) (DSub.lift (DSub.single r)))
      (.quotTrunc x.dshift.dshift y.dshift.dshift p.dshift.dshift q.dshift.dshift (.var 1) (.var 0)) =
      .quotTrunc x y p q r s
    have htm : ∀ (w : Tm d n), w.dshift.dshift.dsubst (DSub.comp (DSub.single s) (DSub.lift (DSub.single r))) = w := fun w => by
      simp only [Tm.dshift, Tm.dsubst_comp]
      have hc : DSub.comp (DSub.comp (DSub.single s) (DSub.lift (DSub.single r))) (DSub.comp DSub.shift DSub.shift) = DSub.id := by
        funext i; rfl
      rw [hc, Tm.dsubst_id]
    have hd1 : Dim.subst (DSub.comp (DSub.single s) (DSub.lift (DSub.single r))) (.var 1) = r := by
      change Dim.subst (DSub.single s) r.dshift = r
      exact Dim.dsubst1_dshift s r
    have hd0 : Dim.subst (DSub.comp (DSub.single s) (DSub.lift (DSub.single r))) (.var 0) = s := rfl
    simp only [Tm.dsubst, htm, hd1, hd0]
  have h10' : HasType S Φ Γ (quotRecTruncReduct C f eq tr x y p q r s)
      ((((C.dshift.dshift.tsubst TSub.quotTruncSub).tsubst (TSub.dshift (TSub.dshift γ8))).dsubst (DSub.lift (DSub.single r))).dsubst1 s) := by
    simpa only [quotRecTruncReduct, B8, Ty.tsubst, Ty.dsubst1, Ty.dsubst, Tm.tsubst, Tm.dsubst,
      rx, ry, rp, rq, rpBody, rqBody] using h10
  rw [hTy10] at h10'
  exact h10'

theorem quotRecFhcomReduct_hasType {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {R : Ty d (n + 2)} {C : Ty d (n + 1)} {f : Tm d (n + 1)} {eq tr : Tm d n}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {a : Tm d n}
    (hA : TyWf S Φ Γ A)
    (hR : TyWf S Φ (.snoc (.snoc Γ A) A.tshift) R)
    (hC : TyWf S Φ (.snoc Γ (.quot A R)) C)
    (hf : HasType S Φ (.snoc Γ A) f (C.tsubst TSub.quotInSub))
    (heq : HasType S Φ Γ eq (quotEqTy A R C f))
    (htr : HasType S Φ Γ tr (quotSetTy A R C))
    (ht : HasType S (φ.dshift :: Φ.dshift) Γ.dshift t (.quot A.dshift R.dshift))
    (ha : HasType S Φ Γ a (.quot A R))
    (hcap : TmEq S (φ :: Φ) Γ (t.dsubst1 r) a (.quot A R)) :
    HasType S Φ Γ (quotRecFhcomReduct A R C f eq tr r r' φ t a)
      (C.tsubst1 (.fhcom (.quot A R) r r' φ t a)) := by
  have hΓ := hA.ctxWf
  let fill := fhcomFill (.quot A R) r φ t a
  let C_line := C.dshift.tsubst1 fill
  let tube := Tm.quotRec C.dshift f.dshift eq.dshift tr.dshift t
  let cap := Tm.quotRec C f eq tr a
  have ht_wk1 : HasType S (φ.dshift.dshift :: Φ.dshift.dshift) Γ.dshift.dshift
      (t.dsubst DSub.wk1) (.quot A.dshift.dshift R.dshift.dshift) := by
    have h := ht.dsubst DSub.wk1
    rw [faceCtx_wk1_dshift_cons, ctx_wk1_dshift, Ty.dsubst, ty_wk1_dshift, ty_wk1_dshift] at h; exact h
  have ha_ds : HasType S Φ.dshift Γ.dshift a.dshift (.quot A.dshift R.dshift) := ha.dshift
  have hcap_wk1 : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift
      ((t.dsubst DSub.wk1).dsubst1 r.dshift) a.dshift (.quot A.dshift R.dshift) := by
    rw [tm_single_dshift_wk1]; exact hcap.dshift
  have hR_ds : TyWf S Φ.dshift (.snoc (.snoc Γ.dshift A.dshift) A.dshift.tshift) R.dshift := by
    have h := hR.dshift
    simp only [Ctx.dsubst, Ty.dshift, Ty.tshift, Ty.dsubst_tren_comm] at h; exact h
  have hfill : HasType S Φ.dshift Γ.dshift fill (.quot A.dshift R.dshift) :=
    .fhcom rfl (.quot hA.dshift hR_ds) ht_wk1 ha_ds hcap_wk1
  have hC_ds : TyWf S Φ.dshift (.snoc Γ.dshift (.quot A.dshift R.dshift)) C.dshift := hC.dshift
  have hC_line : TyWf S Φ.dshift Γ.dshift C_line := hC_ds.tsubst1 hΓ.dshift hfill
  have hC_line_dsubst1 : ∀ s : Dim d, C_line.dsubst1 s = C.tsubst1 (.fhcom (.quot A R) r s φ t a) := by
    intro s; simp only [C_line, fill, ty_tsubst1_dsubst1, Ty.dsubst1_dshift, fhcomFill_dsubst1]
  have hfill_face : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift fill t (.quot A.dshift R.dshift) := by
    have hcut : FaceEntails (φ.dshift.dshift :: FaceCtx.dshift (φ.dshift :: Φ.dshift)) (φ.dshift.dshift :: Φ.dshift.dshift) :=
      (FaceEntails.tail Φ.dshift φ.dshift).lift.cons
    have h := TmEq.fhcom_face (A := .quot A.dshift R.dshift) (r' := .var 0) rfl (.head Φ.dshift φ.dshift)
      (.quot (hA.dshift.faceCons _) (hR_ds.faceCons _)) (ht_wk1.faceCut hcut) (ha_ds.faceCons _) (hcap_wk1.faceCons _)
    rw [tm_single_var0_wk1] at h; exact h
  have hfill_refl : TmEq S Φ Γ (.fhcom (.quot A R) r r φ t a) a (.quot A R) :=
    .fhcom_refl rfl (.refl r) (.quot hA hR) ht ha hcap
  have hf_ds : HasType S Φ.dshift (.snoc Γ.dshift A.dshift) f.dshift (C.dshift.tsubst TSub.quotInSub) := by
    have h := hf.dshift; rw [Ty.dshift, Ty.quotInSub_dsubst] at h; exact h
  have heq_ds : HasType S Φ.dshift Γ.dshift eq.dshift (quotEqTy A.dshift R.dshift C.dshift f.dshift) := by
    have h := heq.dshift; rw [Ty.dshift, quotEqTy_dsubst] at h; exact h
  have htr_ds : HasType S Φ.dshift Γ.dshift tr.dshift (quotSetTy A.dshift R.dshift C.dshift) := by
    have h := htr.dshift; rw [Ty.dshift, quotSetTy_dsubst] at h; exact h
  have htube0 : HasType S (φ.dshift :: Φ.dshift) Γ.dshift tube (C.dshift.tsubst1 t) :=
    .quotRec (hA.dshift.faceCons _) (hR_ds.faceCons _) (hC_ds.faceCons _)
      (hf_ds.faceCons _) (heq_ds.faceCons _) (htr_ds.faceCons _) ht
  have htube : HasType S (φ.dshift :: Φ.dshift) Γ.dshift tube C_line :=
    .conv htube0 (TyEq.tsubst1_cong (hΓ.dshift.faceCons _) (hC_ds.faceCons _) ht hfill_face.sym)
  have hcap_quot : HasType S Φ Γ cap (C_line.dsubst1 r) := by
    rw [hC_line_dsubst1 r]
    exact .conv (.quotRec hA hR hC hf heq htr ha) (TyEq.tsubst1_cong hΓ hC ha hfill_refl.sym)
  have htube_r : tube.dsubst1 r = .quotRec C f eq tr (t.dsubst1 r) := by
    simp only [tube, Tm.dsubst1, Tm.dsubst, Ty.dshift, Tm.dshift, Ty.dsubst_comp,
      Tm.dsubst_comp, DSub.single_shift, Ty.dsubst_id, Tm.dsubst_id]
  have hcompat : TmEq S (φ :: Φ) Γ (tube.dsubst1 r) cap (C_line.dsubst1 r) := by
    rw [htube_r, hC_line_dsubst1 r]
    have h1 : TmEq S (φ :: Φ) Γ (.quotRec C f eq tr (t.dsubst1 r))
        (.quotRec C f eq tr a) (C.tsubst1 (t.dsubst1 r)) :=
      .quotRec_cong (hA.faceCons _) (hR.faceCons _) (hC.faceCons _) (.refl (hC.faceCons _))
        (.refl (hf.faceCons _)) (.refl (heq.faceCons _)) (.refl (htr.faceCons _)) hcap
    have htr_r : HasType S (φ :: Φ) Γ (t.dsubst1 r) (.quot A R) := by
      have h := ht.dsubst (DSub.single r)
      change HasType S ((φ.dshift.dsubst1 r) :: (Φ.dshift.dsubst (DSub.single r))) _ _ _ at h
      rw [Cof.dsubst1_dshift, faceCtx_dsubst1_dshift] at h
      simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id, Ty.dsubst,
        Ty.dsubst1_dshift] at h
      exact h
    have hty1 : TyEq S (φ :: Φ) Γ (C.tsubst1 (t.dsubst1 r)) (C.tsubst1 a) :=
      TyEq.tsubst1_cong (hΓ.faceCons _) (hC.faceCons _) htr_r hcap
    have hty2 : TyEq S (φ :: Φ) Γ (C.tsubst1 a) (C.tsubst1 (.fhcom (.quot A R) r r φ t a)) :=
      TyEq.tsubst1_cong (hΓ.faceCons _) (hC.faceCons _) (ha.faceCons _) (hfill_refl.sym.faceCons _)
    exact .conv h1 (.trans hty1 hty2)
  have hres := HasType.com (r' := r') hC_line htube hcap_quot hcompat
  rw [hC_line_dsubst1 r'] at hres
  exact hres

theorem quotRec_cong_presup {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {R : Ty d (n + 2)} {C C' : Ty d (n + 1)} {f f' : Tm d (n + 1)}
    {eq eq' tr tr' x x' : Tm d n}
    (hA : TyWf S Φ Γ A) (hR : TyWf S Φ (.snoc (.snoc Γ A) A.tshift) R)
    (hC1 : TyWf S Φ (.snoc Γ (.quot A R)) C) (hC2 : TyWf S Φ (.snoc Γ (.quot A R)) C')
    (hCeq : TyEq S Φ (.snoc Γ (.quot A R)) C C')
    (hf1 : HasType S Φ (.snoc Γ A) f (C.tsubst TSub.quotInSub))
    (hf2 : HasType S Φ (.snoc Γ A) f' (C.tsubst TSub.quotInSub))
    (hfeq : TmEq S Φ (.snoc Γ A) f f' (C.tsubst TSub.quotInSub))
    (heq1 : HasType S Φ Γ eq (quotEqTy A R C f))
    (heq2 : HasType S Φ Γ eq' (quotEqTy A R C f))
    (htr1 : HasType S Φ Γ tr (quotSetTy A R C))
    (htr2 : HasType S Φ Γ tr' (quotSetTy A R C))
    (hx1 : HasType S Φ Γ x (.quot A R)) (hx2 : HasType S Φ Γ x' (.quot A R))
    (hxeq : TmEq S Φ Γ x x' (.quot A R)) :
    HasType S Φ Γ (.quotRec C f eq tr x) (C.tsubst1 x) ∧
    HasType S Φ Γ (.quotRec C' f' eq' tr' x') (C.tsubst1 x) ∧
    TyWf S Φ Γ (C.tsubst1 x) := by
  have hΓ := hA.ctxWf
  have hCf : TyEq S Φ (.snoc Γ A) (C.tsubst TSub.quotInSub) (C'.tsubst TSub.quotInSub) :=
    hCeq.tsubst (.snoc hΓ hA) (SubValid.quotInSub hA hR)
  have hEqTy : TyEq S Φ Γ (quotEqTy A R C f) (quotEqTy A R C' f') :=
    quotEqTy_tyEq hA hR hC1 hCeq hfeq
  have hSetTy : TyEq S Φ Γ (quotSetTy A R C) (quotSetTy A R C') :=
    quotSetTy_tyEq hA hR hC1 hCeq
  have hTy : TyEq S Φ Γ (C'.tsubst1 x') (C.tsubst1 x) :=
    .trans (hCeq.sym.tsubst hΓ (SubValid.single hΓ hx2)) (TyEq.tsubst1_cong hΓ hC1 hx2 hxeq.sym)
  exact ⟨.quotRec hA hR hC1 hf1 heq1 htr1 hx1,
    .conv (.quotRec hA hR hC2 (.conv hf2 hCf) (.conv heq2 hEqTy) (.conv htr2 hSetTy) hx2) hTy,
    hC1.tsubst1 hΓ hx1⟩

theorem quotEq_cong_presup {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {R : Ty d (n + 2)} {a0 a0' a1 a1' rel rel' : Tm d n} {r r' : Dim d}
    (hA : TyWf S Φ Γ A) (hR : TyWf S Φ (.snoc (.snoc Γ A) A.tshift) R)
    (h01 : HasType S Φ Γ a0 A) (h02 : HasType S Φ Γ a0' A) (h0eq : TmEq S Φ Γ a0 a0' A)
    (h11 : HasType S Φ Γ a1 A) (h12 : HasType S Φ Γ a1' A) (h1eq : TmEq S Φ Γ a1 a1' A)
    (hrel1 : HasType S Φ Γ rel (R.tsubst2 a0 a1))
    (hrel2 : HasType S Φ Γ rel' (R.tsubst2 a0 a1)) :
    HasType S Φ Γ (.quotEq a0 a1 rel r) (.quot A R) ∧
    HasType S Φ Γ (.quotEq a0' a1' rel' r') (.quot A R) ∧
    TyWf S Φ Γ (.quot A R) := by
  have hΓ := hA.ctxWf
  have hReq : TyEq S Φ Γ (R.tsubst2 a0 a1) (R.tsubst2 a0' a1') :=
    TyEq.tsubst2_cong hΓ hR h01 (by rw [ty_tshift_tsubst1]; exact h11) h0eq (by rw [ty_tshift_tsubst1]; exact h1eq)
  exact ⟨.quotEq r hA hR h01 h11 hrel1, .quotEq r' hA hR h02 h12 (.conv hrel2 hReq), .quot hA hR⟩

theorem quotTrunc_cong_presup {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {R : Ty d (n + 2)} {x x' y y' p p' q q' : Tm d n} {r r' s s' : Dim d}
    (hQ : TyWf S Φ Γ (.quot A R))
    (hx1 : HasType S Φ Γ x (.quot A R)) (hx2 : HasType S Φ Γ x' (.quot A R)) (hxeq : TmEq S Φ Γ x x' (.quot A R))
    (hy1 : HasType S Φ Γ y (.quot A R)) (hy2 : HasType S Φ Γ y' (.quot A R)) (hyeq : TmEq S Φ Γ y y' (.quot A R))
    (hp1 : HasType S Φ Γ p (.pathP (Ty.quot A R).dshift x y))
    (hp2 : HasType S Φ Γ p' (.pathP (Ty.quot A R).dshift x y))
    (hq1 : HasType S Φ Γ q (.pathP (Ty.quot A R).dshift x y))
    (hq2 : HasType S Φ Γ q' (.pathP (Ty.quot A R).dshift x y)) :
    HasType S Φ Γ (.quotTrunc x y p q r s) (.quot A R) ∧
    HasType S Φ Γ (.quotTrunc x' y' p' q' r' s') (.quot A R) ∧
    TyWf S Φ Γ (.quot A R) := by
  have hPeq : TyEq S Φ Γ (.pathP (Ty.quot A R).dshift x y) (.pathP (Ty.quot A R).dshift x' y') :=
    .pathP (.refl hQ.dshift) (by rw [Ty.dsubst1_dshift]; exact hxeq) (by rw [Ty.dsubst1_dshift]; exact hyeq)
  exact ⟨.quotTrunc r s hx1 hy1 hp1 hq1, .quotTrunc r' s' hx2 hy2 (.conv hp2 hPeq) (.conv hq2 hPeq), hQ⟩

private theorem hasType_coe {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {r r' : Dim d} {a : Tm d n}
    (hA : TyWf S Φ.dshift Γ.dshift A) (ha : HasType S Φ Γ a (A.dsubst1 r)) :
    HasType S Φ Γ (Tm.coe A r r' a) (A.dsubst1 r') :=
  .com hA (.abort (.head _ _) (hA.faceCons _)) ha
    (.absurd (.head _ _) (.abort (.head _ _) ((hA.dsubst1 r).faceCons _)) (ha.faceCons _))

private theorem tmEq_coe_refl {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {r : Dim d} {a : Tm d n}
    (hA : TyWf S Φ.dshift Γ.dshift A) (ha : HasType S Φ Γ a (A.dsubst1 r)) :
    TmEq S Φ Γ (Tm.coe A r r a) a (A.dsubst1 r) :=
  .com_refl (.refl r) hA (.abort (.head _ _) (hA.faceCons _)) ha
    (.absurd (.head _ _) (.abort (.head _ _) ((hA.dsubst1 r).faceCons _)) (ha.faceCons _))

theorem coeQuotEqReduct_hasType {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {R : Ty (d + 1) (n + 2)} {r r' s : Dim d} {a0 a1 rel : Tm d n}
    (hA : TyWf S Φ.dshift Γ.dshift A)
    (hR : TyWf S Φ.dshift (.snoc (.snoc Γ.dshift A) A.tshift) R)
    (ha0 : HasType S Φ Γ a0 (A.dsubst1 r))
    (ha1 : HasType S Φ Γ a1 (A.dsubst1 r))
    (hrel : HasType S Φ Γ rel ((R.dsubst1 r).tsubst2 a0 a1)) :
    HasType S Φ Γ (coeQuotEqReduct A R r r' a0 a1 rel s) (.quot (A.dsubst1 r') (R.dsubst1 r')) := by
  have hΓ := ha0.ctxWf
  have hA_wk1 : TyWf S Φ.dshift.dshift Γ.dshift.dshift (A.dsubst DSub.wk1) := by
    have h := hA.dsubst DSub.wk1; rw [faceCtx_wk1_dshift, ctx_wk1_dshift] at h; exact h
  have ha0Line : HasType S Φ.dshift Γ.dshift (Tm.coe (A.dsubst DSub.wk1) r.dshift (.var 0) a0.dshift) A := by
    have h := hasType_coe (r := r.dshift) (r' := .var 0) hA_wk1
      (by rw [ty_single_dshift_wk1]; exact ha0.dshift)
    rw [ty_single_var0_wk1] at h; exact h
  have ha1Line : HasType S Φ.dshift Γ.dshift (Tm.coe (A.dsubst DSub.wk1) r.dshift (.var 0) a1.dshift) A := by
    have h := hasType_coe (r := r.dshift) (r' := .var 0) hA_wk1
      (by rw [ty_single_dshift_wk1]; exact ha1.dshift)
    rw [ty_single_var0_wk1] at h; exact h
  have hRLine : TyWf S Φ.dshift Γ.dshift (coeQuotEqRLine A R r a0 a1) :=
    hR.tsubst2 hΓ.dshift ha0Line (by rw [ty_tshift_tsubst1]; exact ha1Line)
  have hRLine_dsubst1 : ∀ e : Dim d,
      (coeQuotEqRLine A R r a0 a1).dsubst1 e =
      (R.dsubst1 e).tsubst2 (Tm.coe A r e a0) (Tm.coe A r e a1) := fun e => by
    simp only [coeQuotEqRLine, Ty.dsubst1, Ty.tsubst2_dsubst, Tm.coe, Tm.dsubst, Cof.dsubst,
      Ty.dsubst_comp, DSub.lift_single_wk1, Ty.dsubst_id, Dim.dsubst1_dshift, Tm.dsubst1_dshift,
      Dim.subst_var]
    rfl
  have hrel_at_r : HasType S Φ Γ rel ((coeQuotEqRLine A R r a0 a1).dsubst1 r) := by
    rw [hRLine_dsubst1 r]
    have hTyEq : TyEq S Φ Γ ((R.dsubst1 r).tsubst2 a0 a1)
        ((R.dsubst1 r).tsubst2 (Tm.coe A r r a0) (Tm.coe A r r a1)) :=
      TyEq.tsubst2_cong hΓ (hR.dsubst1_snoc2 r) ha0 (by rw [ty_tshift_tsubst1]; exact ha1)
        (tmEq_coe_refl hA ha0).sym (by rw [ty_tshift_tsubst1]; exact (tmEq_coe_refl hA ha1).sym)
    exact .conv hrel hTyEq
  have hcoeRel : HasType S Φ Γ (Tm.coe (coeQuotEqRLine A R r a0 a1) r r' rel)
      ((R.dsubst1 r').tsubst2 (Tm.coe A r r' a0) (Tm.coe A r r' a1)) := by
    have h := hasType_coe (r := r) (r' := r') hRLine hrel_at_r
    rw [hRLine_dsubst1 r'] at h; exact h
  exact .quotEq s (hA.dsubst1 r') (hR.dsubst1_snoc2 r')
    (hasType_coe hA ha0) (hasType_coe hA ha1) hcoeRel

theorem coeQuotTruncReduct_hasType {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {R : Ty (d + 1) (n + 2)} {t0 t1 r s : Dim d} {x y p q : Tm d n}
    (hA : TyWf S Φ.dshift Γ.dshift A)
    (hR : TyWf S Φ.dshift (.snoc (.snoc Γ.dshift A) A.tshift) R)
    (hx : HasType S Φ Γ x (.quot (A.dsubst1 t0) (R.dsubst1 t0)))
    (hy : HasType S Φ Γ y (.quot (A.dsubst1 t0) (R.dsubst1 t0)))
    (hp : HasType S Φ Γ p (.pathP (Ty.quot (A.dsubst1 t0) (R.dsubst1 t0)).dshift x y))
    (hq : HasType S Φ Γ q (.pathP (Ty.quot (A.dsubst1 t0) (R.dsubst1 t0)).dshift x y)) :
    HasType S Φ Γ (coeQuotTruncReduct A R t0 t1 x y p q r s) (.quot (A.dsubst1 t1) (R.dsubst1 t1)) := by
  have hA_wk1 : TyWf S Φ.dshift.dshift Γ.dshift.dshift (A.dsubst DSub.wk1) := by
    have h := hA.dsubst DSub.wk1; rw [faceCtx_wk1_dshift, ctx_wk1_dshift] at h; exact h
  have hR_wk1 : TyWf S Φ.dshift.dshift (.snoc (.snoc Γ.dshift.dshift (A.dsubst DSub.wk1)) (A.dsubst DSub.wk1).tshift)
      (R.dsubst DSub.wk1) := by
    have h := hR.dsubst DSub.wk1
    rw [faceCtx_wk1_dshift] at h
    simp only [Ctx.dsubst, ctx_wk1_dshift, Ty.tshift, Ty.dsubst_tren_comm] at h; exact h
  have hmk : ∀ (w : Tm d n) (hw : HasType S Φ Γ w (.pathP (Ty.quot (A.dsubst1 t0) (R.dsubst1 t0)).dshift x y)),
      HasType S Φ Γ
        (.plam (.coeQuot (A.dsubst DSub.wk1) (R.dsubst DSub.wk1) t0.dshift t1.dshift (.papp w.dshift (.var 0))))
        (.pathP (Ty.quot (A.dsubst1 t1) (R.dsubst1 t1)).dshift (.coeQuot A R t0 t1 x) (.coeQuot A R t0 t1 y)) := fun w hw => by
    have hw_ds : HasType S Φ.dshift Γ.dshift w.dshift
        (.pathP (Ty.quot (A.dsubst1 t0) (R.dsubst1 t0)).dshift.dshift x.dshift y.dshift) := by
      have h := hw.dshift
      simpa only [Ty.dshift, Ty.dsubst, ty_dshift_lift_dshift_q] using h
    have hw_app : HasType S Φ.dshift Γ.dshift (.papp w.dshift (.var 0))
        (.quot ((A.dsubst DSub.wk1).dsubst1 t0.dshift) ((R.dsubst DSub.wk1).dsubst1 t0.dshift)) := by
      rw [ty_single_dshift_wk1, ty_single_dshift_wk1]
      have h := HasType.papp hw_ds (.var 0); rw [Ty.dsubst1_dshift] at h; exact h
    have hBody : HasType S Φ.dshift Γ.dshift
        (.coeQuot (A.dsubst DSub.wk1) (R.dsubst DSub.wk1) t0.dshift t1.dshift (.papp w.dshift (.var 0)))
        (Ty.quot (A.dsubst1 t1) (R.dsubst1 t1)).dshift := by
      have h := HasType.coeQuot (r' := t1.dshift) hA_wk1 hR_wk1 hw_app
      rw [ty_single_dshift_wk1, ty_single_dshift_wk1] at h; exact h
    have hsub : ∀ e : Dim d,
        (Tm.coeQuot (A.dsubst DSub.wk1) (R.dsubst DSub.wk1) t0.dshift t1.dshift (.papp w.dshift (.var 0))).dsubst1 e =
        .coeQuot A R t0 t1 (.papp w e) := fun e => by
      simp only [Tm.dsubst1, Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, DSub.lift_single_wk1, Ty.dsubst_id,
        Dim.dsubst1_dshift, Tm.dsubst1_dshift, Dim.subst_var]
      rfl
    have h0 : TmEq S Φ Γ
        ((Tm.coeQuot (A.dsubst DSub.wk1) (R.dsubst DSub.wk1) t0.dshift t1.dshift (.papp w.dshift (.var 0))).dsubst1 .zero)
        (.coeQuot A R t0 t1 x) ((Ty.quot (A.dsubst1 t1) (R.dsubst1 t1)).dshift.dsubst1 .zero) := by
      rw [hsub .zero, Ty.dsubst1_dshift]
      have hp0 : TmEq S Φ Γ (.papp w .zero) x (.quot (A.dsubst1 t0) (R.dsubst1 t0)) := by
        have h := TmEq.papp_zero hw; rw [Ty.dsubst1_dshift] at h; exact h
      exact .coeQuot_cong hA (.refl hA) (.refl hR) (.refl t0) (.refl t1) hp0
    have h1 : TmEq S Φ Γ
        ((Tm.coeQuot (A.dsubst DSub.wk1) (R.dsubst DSub.wk1) t0.dshift t1.dshift (.papp w.dshift (.var 0))).dsubst1 .one)
        (.coeQuot A R t0 t1 y) ((Ty.quot (A.dsubst1 t1) (R.dsubst1 t1)).dshift.dsubst1 .one) := by
      rw [hsub .one, Ty.dsubst1_dshift]
      have hp1 : TmEq S Φ Γ (.papp w .one) y (.quot (A.dsubst1 t0) (R.dsubst1 t0)) := by
        have h := TmEq.papp_one hw; rw [Ty.dsubst1_dshift] at h; exact h
      exact .coeQuot_cong hA (.refl hA) (.refl hR) (.refl t0) (.refl t1) hp1
    exact .plam (TyWf.quot (hA.dsubst1 t1) (hR.dsubst1_snoc2 t1)).dshift hBody h0 h1
  exact .quotTrunc r s (.coeQuot hA hR hx) (.coeQuot hA hR hy) (hmk p hp) (hmk q hq)

theorem coeQuotFhcomReduct_hasType {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {R : Ty (d + 1) (n + 2)} {r r' s s' : Dim d} {ψ : Cof d}
    {v : Tm (d + 1) n} {c : Tm d n}
    (hA : TyWf S Φ.dshift Γ.dshift A)
    (hR : TyWf S Φ.dshift (.snoc (.snoc Γ.dshift A) A.tshift) R)
    (hv : HasType S (ψ.dshift :: Φ.dshift) Γ.dshift v (.quot (A.dsubst1 r).dshift (R.dsubst1 r).dshift))
    (hc : HasType S Φ Γ c (.quot (A.dsubst1 r) (R.dsubst1 r)))
    (hcap : TmEq S (ψ :: Φ) Γ (v.dsubst1 s) c (.quot (A.dsubst1 r) (R.dsubst1 r))) :
    HasType S Φ Γ (coeQuotFhcomReduct A R r r' s s' ψ v c) (.quot (A.dsubst1 r') (R.dsubst1 r')) := by
  have hA_wk1 : TyWf S Φ.dshift.dshift Γ.dshift.dshift (A.dsubst DSub.wk1) := by
    have h := hA.dsubst DSub.wk1; rw [faceCtx_wk1_dshift, ctx_wk1_dshift] at h; exact h
  have hR_wk1 : TyWf S Φ.dshift.dshift (.snoc (.snoc Γ.dshift.dshift (A.dsubst DSub.wk1)) (A.dsubst DSub.wk1).tshift)
      (R.dsubst DSub.wk1) := by
    have h := hR.dsubst DSub.wk1
    rw [faceCtx_wk1_dshift] at h
    simp only [Ctx.dsubst, ctx_wk1_dshift, Ty.tshift, Ty.dsubst_tren_comm] at h; exact h
  have hcut : FaceEntails (FaceCtx.dshift (ψ.dshift :: Φ.dshift)) Φ.dshift.dshift :=
    (FaceEntails.tail Φ.dshift ψ.dshift).lift
  have htube : HasType S (ψ.dshift :: Φ.dshift) Γ.dshift
      (.coeQuot (A.dsubst DSub.wk1) (R.dsubst DSub.wk1) r.dshift r'.dshift v)
      (.quot (A.dsubst1 r').dshift (R.dsubst1 r').dshift) := by
    have h := HasType.coeQuot (r := r.dshift) (r' := r'.dshift)
      (hA_wk1.faceCut hcut) (hR_wk1.faceCut hcut)
      (by rw [ty_single_dshift_wk1, ty_single_dshift_wk1]; exact hv)
    rw [ty_single_dshift_wk1, ty_single_dshift_wk1] at h; exact h
  have hcap_coe : TmEq S (ψ :: Φ) Γ
      ((Tm.coeQuot (A.dsubst DSub.wk1) (R.dsubst DSub.wk1) r.dshift r'.dshift v).dsubst1 s)
      (.coeQuot A R r r' c) (.quot (A.dsubst1 r') (R.dsubst1 r')) := by
    have heq : (Tm.coeQuot (A.dsubst DSub.wk1) (R.dsubst DSub.wk1) r.dshift r'.dshift v).dsubst1 s =
        .coeQuot A R r r' (v.dsubst1 s) := by
      simp only [Tm.dsubst1, Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, DSub.lift_single_wk1, Ty.dsubst_id,
        Dim.dsubst1_dshift]
    rw [heq]
    have hcut' := (FaceEntails.tail Φ ψ).lift
    exact .coeQuot_cong (hA.faceCut hcut') (.refl (hA.faceCut hcut')) (.refl (hR.faceCut hcut'))
      (.refl r) (.refl r') hcap
  exact .fhcom rfl (.quot (hA.dsubst1 r') (hR.dsubst1_snoc2 r')) htube (.coeQuot hA hR hc) hcap_coe

theorem comQuotReduct_hasType {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {R : Ty (d + 1) (n + 2)} {r r' : Dim d} {φ : Cof d}
    {u : Tm (d + 1) n} {b : Tm d n}
    (hA : TyWf S Φ.dshift Γ.dshift A)
    (hR : TyWf S Φ.dshift (.snoc (.snoc Γ.dshift A) A.tshift) R)
    (hu : HasType S (φ.dshift :: Φ.dshift) Γ.dshift u (.quot A R))
    (hb : HasType S Φ Γ b (.quot (A.dsubst1 r) (R.dsubst1 r)))
    (hcap : TmEq S (φ :: Φ) Γ (u.dsubst1 r) b (.quot (A.dsubst1 r) (R.dsubst1 r))) :
    HasType S Φ Γ (comQuotReduct A R r r' φ u b) (.quot (A.dsubst1 r') (R.dsubst1 r')) := by
  have hA_wk1 : TyWf S Φ.dshift.dshift Γ.dshift.dshift (A.dsubst DSub.wk1) := by
    have h := hA.dsubst DSub.wk1; rw [faceCtx_wk1_dshift, ctx_wk1_dshift] at h; exact h
  have hR_wk1 : TyWf S Φ.dshift.dshift (.snoc (.snoc Γ.dshift.dshift (A.dsubst DSub.wk1)) (A.dsubst DSub.wk1).tshift)
      (R.dsubst DSub.wk1) := by
    have h := hR.dsubst DSub.wk1
    rw [faceCtx_wk1_dshift] at h
    simp only [Ctx.dsubst, ctx_wk1_dshift, Ty.tshift, Ty.dsubst_tren_comm] at h; exact h
  have hcut : FaceEntails (FaceCtx.dshift (φ.dshift :: Φ.dshift)) Φ.dshift.dshift :=
    (FaceEntails.tail Φ.dshift φ.dshift).lift
  have htube : HasType S (φ.dshift :: Φ.dshift) Γ.dshift
      (.coeQuot (A.dsubst DSub.wk1) (R.dsubst DSub.wk1) (.var 0) r'.dshift u)
      (.quot (A.dsubst1 r').dshift (R.dsubst1 r').dshift) := by
    have h := HasType.coeQuot (r := .var 0) (r' := r'.dshift)
      (hA_wk1.faceCut hcut) (hR_wk1.faceCut hcut)
      (by rw [ty_single_var0_wk1, ty_single_var0_wk1]; exact hu)
    rw [ty_single_dshift_wk1, ty_single_dshift_wk1] at h; exact h
  have hcap_coe : TmEq S (φ :: Φ) Γ
      ((Tm.coeQuot (A.dsubst DSub.wk1) (R.dsubst DSub.wk1) (.var 0) r'.dshift u).dsubst1 r)
      (.coeQuot A R r r' b) (.quot (A.dsubst1 r') (R.dsubst1 r')) := by
    have heq : (Tm.coeQuot (A.dsubst DSub.wk1) (R.dsubst DSub.wk1) (.var 0) r'.dshift u).dsubst1 r =
        .coeQuot A R r r' (u.dsubst1 r) := by
      simp only [Tm.dsubst1, Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, DSub.lift_single_wk1, Ty.dsubst_id,
        Dim.dsubst1_dshift, Dim.subst_var]
      rfl
    rw [heq]
    have hcut' := (FaceEntails.tail Φ φ).lift
    exact .coeQuot_cong (hA.faceCut hcut') (.refl (hA.faceCut hcut')) (.refl (hR.faceCut hcut'))
      (.refl r) (.refl r') hcap
  exact .fhcom rfl (.quot (hA.dsubst1 r') (hR.dsubst1_snoc2 r')) htube (.coeQuot hA hR hb) hcap_coe

theorem coeQuot_cong_presup {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A1 A2 : Ty (d + 1) n} {R1 R2 : Ty (d + 1) (n + 2)}
    {r1 r2 r1' r2' : Dim d} {b1 b2 : Tm d n}
    (hA1 : TyWf S Φ.dshift Γ.dshift A1) (hA2 : TyWf S Φ.dshift Γ.dshift A2)
    (hAeq : TyEq S Φ.dshift Γ.dshift A1 A2)
    (hR1 : TyWf S Φ.dshift (.snoc (.snoc Γ.dshift A1) A1.tshift) R1)
    (hR2 : TyWf S Φ.dshift (.snoc (.snoc Γ.dshift A1) A1.tshift) R2)
    (hReq : TyEq S Φ.dshift (.snoc (.snoc Γ.dshift A1) A1.tshift) R1 R2)
    (hr : CofEntails Φ (.ceq r1 r2)) (hr' : CofEntails Φ (.ceq r1' r2'))
    (hb1 : HasType S Φ Γ b1 (.quot (A1.dsubst1 r1) (R1.dsubst1 r1)))
    (hb2 : HasType S Φ Γ b2 (.quot (A1.dsubst1 r1) (R1.dsubst1 r1))) :
    HasType S Φ Γ (.coeQuot A1 R1 r1 r1' b1) (.quot (A1.dsubst1 r1') (R1.dsubst1 r1')) ∧
    HasType S Φ Γ (.coeQuot A2 R2 r2 r2' b2) (.quot (A1.dsubst1 r1') (R1.dsubst1 r1')) ∧
    TyWf S Φ Γ (.quot (A1.dsubst1 r1') (R1.dsubst1 r1')) := by
  have hΓ := hb1.ctxWf
  have hR2' : TyWf S Φ.dshift (.snoc (.snoc Γ.dshift A2) A2.tshift) R2 :=
    hR2.ctxConv (.snoc (.snoc hΓ.dshift hA2) (hA2.tshift hΓ.dshift hA2))
      (ctxEq_snoc2_same hΓ.dshift hA2 hAeq.sym)
  have hQ12r : TyEq S Φ Γ (.quot (A1.dsubst1 r1) (R1.dsubst1 r1)) (.quot (A2.dsubst1 r2) (R2.dsubst1 r2)) :=
    .trans
      (.quot (hA1.dsubst1 r1) (hA1.dsubst1_cong hr) (hR1.dsubst1_cong_snoc2 hr))
      (.quot (hA1.dsubst1 r2) (hAeq.dsubst1 r2) (hReq.dsubst1_snoc2 r2))
  have hQ12r' : TyEq S Φ Γ (.quot (A1.dsubst1 r1') (R1.dsubst1 r1')) (.quot (A2.dsubst1 r2') (R2.dsubst1 r2')) :=
    .trans
      (.quot (hA1.dsubst1 r1') (hA1.dsubst1_cong hr') (hR1.dsubst1_cong_snoc2 hr'))
      (.quot (hA1.dsubst1 r2') (hAeq.dsubst1 r2') (hReq.dsubst1_snoc2 r2'))
  exact ⟨.coeQuot hA1 hR1 hb1,
    .conv (.coeQuot hA2 hR2' (.conv hb2 hQ12r)) hQ12r'.sym,
    .quot (hA1.dsubst1 r1') (hR1.dsubst1_snoc2 r1')⟩

end Feijoa.Rules
