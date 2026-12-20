module

public import Feijoa.Rules.Inversion.KanReduct

@[expose] public section

namespace Feijoa.Rules

open Feijoa.Syntax

theorem natRec_cong_presup {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {C C' : Ty d (n + 1)} {z z' : Tm d n} {s s' : Tm d (n + 2)} {t t' : Tm d n}
    (hC1 : TyWf S Φ (.snoc Γ .nat) C) (hC2 : TyWf S Φ (.snoc Γ .nat) C')
    (hCeq : TyEq S Φ (.snoc Γ .nat) C C')
    (hz1 : HasType S Φ Γ z (C.tsubst1 .zero)) (hz2 : HasType S Φ Γ z' (C.tsubst1 .zero))
    (hs1 : HasType S Φ (.snoc (.snoc Γ .nat) C) s (C.tsubst TSub.natStep))
    (hs2 : HasType S Φ (.snoc (.snoc Γ .nat) C) s' (C.tsubst TSub.natStep))
    (ht1 : HasType S Φ Γ t .nat) (ht2 : HasType S Φ Γ t' .nat)
    (hteq : TmEq S Φ Γ t t' .nat) :
    HasType S Φ Γ (.natRec C z s t) (C.tsubst1 t) ∧
    HasType S Φ Γ (.natRec C' z' s' t') (C.tsubst1 t) ∧
    TyWf S Φ Γ (C.tsubst1 t) := by
  have hΓ := ht1.ctxWf
  have hz2' : HasType S Φ Γ z' (C'.tsubst1 .zero) :=
    .conv hz2 (hCeq.tsubst hΓ (SubValid.single hΓ (.zero hΓ)))
  have hsub : SubValid S Φ (.snoc (.snoc Γ .nat) C') (.snoc Γ .nat) TSub.natStep := by
    intro x
    refine Fin.cases ?_ (fun j => ?_) x
    · change HasType S Φ _ (.succ (.var 1)) .nat
      exact .succ (.var (.snoc (.snoc hΓ (.nat hΓ)) hC2) 1)
    · change HasType S Φ _ (.var j.succ.succ) ((Γ.lookup j).tshift.tsubst TSub.natStep)
      have hrep : (Γ.lookup j).tshift.tsubst TSub.natStep = (Γ.lookup j).tshift.tshift := by
        rw [Ty.tshift, Ty.tshift, Ty.tsubst_tren, Ty.tren_comp]
        exact Ty.tsubst_ofRen (TRen.comp TRen.shift TRen.shift) _
      rw [hrep]
      exact .var (.snoc (.snoc hΓ (.nat hΓ)) hC2) j.succ.succ
  have hs2' : HasType S Φ (.snoc (.snoc Γ .nat) C') s' (C'.tsubst TSub.natStep) :=
    .conv (hs2.ctxConv1 hC2 hCeq.sym) (hCeq.tsubst (.snoc (.snoc hΓ (.nat hΓ)) hC2) hsub)
  have hTy : TyEq S Φ Γ (C'.tsubst1 t') (C.tsubst1 t) :=
    .trans (hCeq.sym.tsubst hΓ (SubValid.single hΓ ht2)) (TyEq.tsubst1_cong hΓ hC1 ht2 hteq.sym)
  exact ⟨.natRec hC1 hz1 hs1 ht1, .conv (.natRec hC2 hz2' hs2' ht2) hTy, hC1.tsubst1 hΓ ht1⟩

theorem sumRec_cong_presup {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B : Ty d n} {C C' : Ty d (n + 1)} {u u' v v' : Tm d (n + 1)} {t t' : Tm d n}
    (hA : TyWf S Φ Γ A) (hB : TyWf S Φ Γ B)
    (hC1 : TyWf S Φ (.snoc Γ (.sum A B)) C) (hC2 : TyWf S Φ (.snoc Γ (.sum A B)) C')
    (hCeq : TyEq S Φ (.snoc Γ (.sum A B)) C C')
    (hu1 : HasType S Φ (.snoc Γ A) u (C.tsubst TSub.inlSub))
    (hu2 : HasType S Φ (.snoc Γ A) u' (C.tsubst TSub.inlSub))
    (hv1 : HasType S Φ (.snoc Γ B) v (C.tsubst TSub.inrSub))
    (hv2 : HasType S Φ (.snoc Γ B) v' (C.tsubst TSub.inrSub))
    (ht1 : HasType S Φ Γ t (.sum A B)) (ht2 : HasType S Φ Γ t' (.sum A B))
    (hteq : TmEq S Φ Γ t t' (.sum A B)) :
    HasType S Φ Γ (.sumRec C u v t) (C.tsubst1 t) ∧
    HasType S Φ Γ (.sumRec C' u' v' t') (C.tsubst1 t) ∧
    TyWf S Φ Γ (C.tsubst1 t) := by
  have hΓ := hA.ctxWf
  have hsubL : SubValid S Φ (.snoc Γ A) (.snoc Γ (.sum A B)) TSub.inlSub := by
    intro x
    refine Fin.cases ?_ (fun j => ?_) x
    · change HasType S Φ _ (.inl (.var 0)) ((Ty.sum A B).tshift.tsubst TSub.inlSub)
      have hrep : (Ty.sum A B).tshift.tsubst TSub.inlSub = .sum A.tshift B.tshift := by
        rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift (.sum A B)
      rw [hrep]
      exact .inl (TyWf.tshift hΓ hA hA) (TyWf.tshift hΓ hA hB) (.var (.snoc hΓ hA) 0)
    · change HasType S Φ _ (.var j.succ) ((Γ.lookup j).tshift.tsubst TSub.inlSub)
      have hrep : (Γ.lookup j).tshift.tsubst TSub.inlSub = (Γ.lookup j).tshift := by
        rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift _
      rw [hrep]
      exact .var (.snoc hΓ hA) j.succ
  have hsubR : SubValid S Φ (.snoc Γ B) (.snoc Γ (.sum A B)) TSub.inrSub := by
    intro x
    refine Fin.cases ?_ (fun j => ?_) x
    · change HasType S Φ _ (.inr (.var 0)) ((Ty.sum A B).tshift.tsubst TSub.inrSub)
      have hrep : (Ty.sum A B).tshift.tsubst TSub.inrSub = .sum A.tshift B.tshift := by
        rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift (.sum A B)
      rw [hrep]
      exact .inr (TyWf.tshift hΓ hB hA) (TyWf.tshift hΓ hB hB) (.var (.snoc hΓ hB) 0)
    · change HasType S Φ _ (.var j.succ) ((Γ.lookup j).tshift.tsubst TSub.inrSub)
      have hrep : (Γ.lookup j).tshift.tsubst TSub.inrSub = (Γ.lookup j).tshift := by
        rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift _
      rw [hrep]
      exact .var (.snoc hΓ hB) j.succ
  have hu2' : HasType S Φ (.snoc Γ A) u' (C'.tsubst TSub.inlSub) :=
    .conv hu2 (hCeq.tsubst (.snoc hΓ hA) hsubL)
  have hv2' : HasType S Φ (.snoc Γ B) v' (C'.tsubst TSub.inrSub) :=
    .conv hv2 (hCeq.tsubst (.snoc hΓ hB) hsubR)
  have hTy : TyEq S Φ Γ (C'.tsubst1 t') (C.tsubst1 t) :=
    .trans (hCeq.sym.tsubst hΓ (SubValid.single hΓ ht2)) (TyEq.tsubst1_cong hΓ hC1 ht2 hteq.sym)
  exact ⟨.sumRec hA hB hC1 hu1 hv1 ht1, .conv (.sumRec hA hB hC2 hu2' hv2' ht2) hTy, hC1.tsubst1 hΓ ht1⟩

theorem listRec_cong_presup {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {C C' : Ty d (n + 1)} {z z' : Tm d n} {c c' : Tm d (n + 3)} {xs xs' : Tm d n}
    (hA : TyWf S Φ Γ A)
    (hC1 : TyWf S Φ (.snoc Γ (.list A)) C) (hC2 : TyWf S Φ (.snoc Γ (.list A)) C')
    (hCeq : TyEq S Φ (.snoc Γ (.list A)) C C')
    (hz1 : HasType S Φ Γ z (C.tsubst1 .nil)) (hz2 : HasType S Φ Γ z' (C.tsubst1 .nil))
    (hc1 : HasType S Φ (.snoc (.snoc (.snoc Γ A) (.list A.tshift)) (C.tren TRen.listMotive)) c (C.tsubst TSub.listStep))
    (hc2 : HasType S Φ (.snoc (.snoc (.snoc Γ A) (.list A.tshift)) (C.tren TRen.listMotive)) c' (C.tsubst TSub.listStep))
    (hxs1 : HasType S Φ Γ xs (.list A)) (hxs2 : HasType S Φ Γ xs' (.list A))
    (hxseq : TmEq S Φ Γ xs xs' (.list A)) :
    HasType S Φ Γ (.listRec C z c xs) (C.tsubst1 xs) ∧
    HasType S Φ Γ (.listRec C' z' c' xs') (C.tsubst1 xs) ∧
    TyWf S Φ Γ (C.tsubst1 xs) := by
  have hΓ := hA.ctxWf
  have hAs := hA.tshift hΓ hA
  have hΓ2 : CtxWf S Φ (.snoc (.snoc Γ A) (.list A.tshift)) := .snoc (.snoc hΓ hA) (.list hAs)
  have hC2m : TyWf S Φ (.snoc (.snoc Γ A) (.list A.tshift)) (C'.tren TRen.listMotive) :=
    hC2.tren hΓ2 (RenValid.listMotive Γ A)
  have hCeqm : TyEq S Φ (.snoc (.snoc Γ A) (.list A.tshift)) (C.tren TRen.listMotive) (C'.tren TRen.listMotive) :=
    hCeq.tren hΓ2 (RenValid.listMotive Γ A)
  have hz2' : HasType S Φ Γ z' (C'.tsubst1 .nil) :=
    .conv hz2 (hCeq.tsubst hΓ (SubValid.single hΓ (.nil hA)))
  have hsub : SubValid S Φ (.snoc (.snoc (.snoc Γ A) (.list A.tshift)) (C'.tren TRen.listMotive))
      (.snoc Γ (.list A)) TSub.listStep := by
    intro x
    refine Fin.cases ?_ (fun j => ?_) x
    · change HasType S Φ _ (.cons (.var 2) (.var 1)) ((Ty.list A).tshift.tsubst TSub.listStep)
      have hrep : (Ty.list A).tshift.tsubst TSub.listStep = .list A.tshift.tshift.tshift := by
        simp only [Ty.tshift, Ty.tsubst_tren, Ty.tren_comp]
        exact Ty.tsubst_ofRen (TRen.comp (TRen.comp TRen.shift TRen.shift) TRen.shift) (.list A)
      rw [hrep]
      have h2 : HasType S Φ _ (.var 2) A.tshift.tshift.tshift := .var (.snoc hΓ2 hC2m) 2
      have h1 : HasType S Φ _ (.var 1) (.list A.tshift.tshift.tshift) := .var (.snoc hΓ2 hC2m) 1
      exact .cons h2 h1
    · change HasType S Φ _ (.var j.succ.succ.succ) ((Γ.lookup j).tshift.tsubst TSub.listStep)
      have hrep : (Γ.lookup j).tshift.tsubst TSub.listStep = (Γ.lookup j).tshift.tshift.tshift := by
        simp only [Ty.tshift, Ty.tsubst_tren, Ty.tren_comp]
        exact Ty.tsubst_ofRen (TRen.comp (TRen.comp TRen.shift TRen.shift) TRen.shift) _
      rw [hrep]
      exact .var (.snoc hΓ2 hC2m) j.succ.succ.succ
  have hc2' : HasType S Φ (.snoc (.snoc (.snoc Γ A) (.list A.tshift)) (C'.tren TRen.listMotive)) c' (C'.tsubst TSub.listStep) :=
    .conv (hc2.ctxConv1 hC2m hCeqm.sym) (hCeq.tsubst (.snoc hΓ2 hC2m) hsub)
  have hTy : TyEq S Φ Γ (C'.tsubst1 xs') (C.tsubst1 xs) :=
    .trans (hCeq.sym.tsubst hΓ (SubValid.single hΓ hxs2)) (TyEq.tsubst1_cong hΓ hC1 hxs2 hxseq.sym)
  exact ⟨.listRec hA hC1 hz1 hc1 hxs1, .conv (.listRec hA hC2 hz2' hc2' hxs2) hTy, hC1.tsubst1 hΓ hxs1⟩

theorem s1RecFhcomReduct_hasType {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {C : Ty d (n + 1)} {b : Tm d n} {l : Tm (d + 1) n}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {a : Tm d n}
    (hC : TyWf S Φ (.snoc Γ .s1) C)
    (hb : HasType S Φ Γ b (C.tsubst1 .base))
    (hl : HasType S Φ.dshift Γ.dshift l (C.dshift.tsubst1 (.loop (.var 0))))
    (hl0 : TmEq S Φ Γ (l.dsubst1 .zero) b (C.tsubst1 .base))
    (hl1 : TmEq S Φ Γ (l.dsubst1 .one) b (C.tsubst1 .base))
    (ht : HasType S (φ.dshift :: Φ.dshift) Γ.dshift t .s1)
    (ha : HasType S Φ Γ a .s1)
    (hcap : TmEq S (φ :: Φ) Γ (t.dsubst1 r) a .s1) :
    HasType S Φ Γ (s1RecFhcomReduct C b l r r' φ t a) (C.tsubst1 (.fhcom .s1 r r' φ t a)) := by
  have hΓ := ha.ctxWf
  let fill : Tm (d + 1) n := fhcomFill .s1 r φ t a
  let C_line : Ty (d + 1) n := C.dshift.tsubst1 fill
  let tube : Tm (d + 1) n := .s1Rec C.dshift b.dshift (l.dsubst DSub.wk1) t
  let cap : Tm d n := .s1Rec C b l a
  have ht_wk1 : HasType S (φ.dshift.dshift :: Φ.dshift.dshift) Γ.dshift.dshift (t.dsubst DSub.wk1) .s1 := by
    have h := ht.dsubst DSub.wk1
    rw [faceCtx_wk1_dshift_cons, ctx_wk1_dshift] at h; exact h
  have ha_ds : HasType S Φ.dshift Γ.dshift a.dshift .s1 := ha.dshift
  have hcap_wk1 : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift ((t.dsubst DSub.wk1).dsubst1 r.dshift) a.dshift .s1 := by
    rw [tm_single_dshift_wk1]; exact hcap.dshift
  have hfill : HasType S Φ.dshift Γ.dshift fill .s1 :=
    .fhcom rfl (.s1 hΓ.dshift) ht_wk1 ha_ds hcap_wk1
  have hC_ds : TyWf S Φ.dshift (.snoc Γ.dshift .s1) C.dshift := hC.dshift
  have hC_line : TyWf S Φ.dshift Γ.dshift C_line := hC_ds.tsubst1 hΓ.dshift hfill
  have hfill_dsubst1 : ∀ s : Dim d, fill.dsubst1 s = .fhcom .s1 r s φ t a := fun s => by
    simp only [fill, fhcomFill, Tm.dsubst1, Tm.dsubst, Ty.dsubst, Dim.subst_var,
      Dim.dsubst1_dshift, Cof.dsubst1_dshift, Tm.dsubst_comp, DSub.lift_single_wk1,
      DSub.single_shift, Tm.dsubst_id]
    rfl
  have hC_line_dsubst1 : ∀ s : Dim d, C_line.dsubst1 s = C.tsubst1 (.fhcom .s1 r s φ t a) := fun s => by
    simp only [C_line, ty_tsubst1_dsubst1, Ty.dsubst1_dshift, hfill_dsubst1]
  have hfill_face : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift fill t .s1 := by
    have hcut : FaceEntails (φ.dshift.dshift :: FaceCtx.dshift (φ.dshift :: Φ.dshift)) (φ.dshift.dshift :: Φ.dshift.dshift) :=
      (FaceEntails.tail Φ.dshift φ.dshift).lift.cons
    have h := TmEq.fhcom_face (r' := .var 0) rfl (.head Φ.dshift φ.dshift) (.s1 (hΓ.dshift.faceCons _))
      (ht_wk1.faceCut hcut) (ha_ds.faceCons _) (hcap_wk1.faceCons _)
    rw [tm_single_var0_wk1] at h; exact h
  have hfill_refl : TmEq S Φ Γ (.fhcom .s1 r r φ t a) a .s1 :=
    .fhcom_refl rfl (.refl r) (.s1 hΓ) ht ha hcap
  have hb_ds : HasType S Φ.dshift Γ.dshift b.dshift (C.dshift.tsubst1 .base) := by
    have h := hb.dshift; rw [Ty.dshift, Ty.tsubst1_dsubst] at h; exact h
  have hl_wk1 : HasType S Φ.dshift.dshift Γ.dshift.dshift (l.dsubst DSub.wk1)
      (C.dshift.dshift.tsubst1 (.loop (.var 0))) := by
    have h := hl.dsubst DSub.wk1
    rw [faceCtx_wk1_dshift, ctx_wk1_dshift, Ty.tsubst1_dsubst, ty_wk1_dshift] at h; exact h
  have hl0_ds : TmEq S Φ.dshift Γ.dshift ((l.dsubst DSub.wk1).dsubst1 .zero) b.dshift (C.dshift.tsubst1 .base) := by
    have h := hl0.dshift; rw [Ty.dshift, Ty.tsubst1_dsubst] at h
    have heq : (l.dsubst DSub.wk1).dsubst1 .zero = (l.dsubst1 .zero).dshift := tm_single_dshift_wk1 l .zero
    rw [heq]; exact h
  have hl1_ds : TmEq S Φ.dshift Γ.dshift ((l.dsubst DSub.wk1).dsubst1 .one) b.dshift (C.dshift.tsubst1 .base) := by
    have h := hl1.dshift; rw [Ty.dshift, Ty.tsubst1_dsubst] at h
    have heq : (l.dsubst DSub.wk1).dsubst1 .one = (l.dsubst1 .one).dshift := tm_single_dshift_wk1 l .one
    rw [heq]; exact h
  have htube0 : HasType S (φ.dshift :: Φ.dshift) Γ.dshift tube (C.dshift.tsubst1 t) :=
    .s1Rec (hC_ds.faceCons _) (hb_ds.faceCons _) (hl_wk1.faceCut (FaceEntails.tail Φ.dshift φ.dshift).lift)
      (hl0_ds.faceCons _) (hl1_ds.faceCons _) ht
  have htube : HasType S (φ.dshift :: Φ.dshift) Γ.dshift tube C_line :=
    .conv htube0 (TyEq.tsubst1_cong (hΓ.dshift.faceCons _) (hC_ds.faceCons _) ht hfill_face.sym)
  have hcap_s1 : HasType S Φ Γ cap (C_line.dsubst1 r) := by
    rw [hC_line_dsubst1 r]
    exact .conv (.s1Rec hC hb hl hl0 hl1 ha) (TyEq.tsubst1_cong hΓ hC ha hfill_refl.sym)
  have htube_r : tube.dsubst1 r = .s1Rec C b l (t.dsubst1 r) := by
    simp only [tube, Tm.dsubst1, Tm.dsubst, Ty.dshift, Tm.dshift, Ty.dsubst_comp,
      Tm.dsubst_comp, DSub.single_shift, DSub.lift_single_wk1, Ty.dsubst_id, Tm.dsubst_id]
  have hcompat : TmEq S (φ :: Φ) Γ (tube.dsubst1 r) cap (C_line.dsubst1 r) := by
    rw [htube_r, hC_line_dsubst1 r]
    have h1 : TmEq S (φ :: Φ) Γ (.s1Rec C b l (t.dsubst1 r)) (.s1Rec C b l a) (C.tsubst1 (t.dsubst1 r)) :=
      .s1Rec_cong (hC.faceCons _) (.refl (hC.faceCons _)) (.refl (hb.faceCons _))
        (.refl (hl.faceCut (FaceEntails.tail Φ φ).lift)) (hl0.faceCons _) (hl1.faceCons _) hcap
    have htr : HasType S (φ :: Φ) Γ (t.dsubst1 r) .s1 := by
      have h := ht.dsubst (DSub.single r)
      change HasType S ((φ.dshift.dsubst1 r) :: (Φ.dshift.dsubst (DSub.single r))) _ _ _ at h
      rw [Cof.dsubst1_dshift, faceCtx_dsubst1_dshift] at h
      simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id] at h
      exact h
    have hty1 : TyEq S (φ :: Φ) Γ (C.tsubst1 (t.dsubst1 r)) (C.tsubst1 a) :=
      TyEq.tsubst1_cong (hΓ.faceCons _) (hC.faceCons _) htr hcap
    have hty2 : TyEq S (φ :: Φ) Γ (C.tsubst1 a) (C.tsubst1 (.fhcom .s1 r r φ t a)) :=
      TyEq.tsubst1_cong (hΓ.faceCons _) (hC.faceCons _) (ha.faceCons _) (hfill_refl.sym.faceCons _)
    exact .conv h1 (.trans hty1 hty2)
  have hres := HasType.com (r' := r') hC_line htube hcap_s1 hcompat
  rw [hC_line_dsubst1 r'] at hres
  exact hres

theorem s1Rec_cong_presup {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {C C' : Ty d (n + 1)} {b b' : Tm d n} {l l' : Tm (d + 1) n} {x x' : Tm d n}
    (hC1 : TyWf S Φ (.snoc Γ .s1) C) (hC2 : TyWf S Φ (.snoc Γ .s1) C')
    (hCeq : TyEq S Φ (.snoc Γ .s1) C C')
    (hb1 : HasType S Φ Γ b (C.tsubst1 .base)) (hb2 : HasType S Φ Γ b' (C.tsubst1 .base))
    (hbeq : TmEq S Φ Γ b b' (C.tsubst1 .base))
    (hl1_ty : HasType S Φ.dshift Γ.dshift l (C.dshift.tsubst1 (.loop (.var 0))))
    (hl2_ty : HasType S Φ.dshift Γ.dshift l' (C.dshift.tsubst1 (.loop (.var 0))))
    (hleq : TmEq S Φ.dshift Γ.dshift l l' (C.dshift.tsubst1 (.loop (.var 0))))
    (hl0 : TmEq S Φ Γ (l.dsubst1 .zero) b (C.tsubst1 .base))
    (hl1 : TmEq S Φ Γ (l.dsubst1 .one) b (C.tsubst1 .base))
    (hx1 : HasType S Φ Γ x .s1) (hx2 : HasType S Φ Γ x' .s1)
    (hxeq : TmEq S Φ Γ x x' .s1) :
    HasType S Φ Γ (.s1Rec C b l x) (C.tsubst1 x) ∧
    HasType S Φ Γ (.s1Rec C' b' l' x') (C.tsubst1 x) ∧
    TyWf S Φ Γ (C.tsubst1 x) := by
  have hΓ := hb1.ctxWf
  have hCbase : TyEq S Φ Γ (C.tsubst1 .base) (C'.tsubst1 .base) :=
    hCeq.tsubst hΓ (SubValid.single hΓ (.base hΓ))
  have hCloop : TyEq S Φ.dshift Γ.dshift (C.dshift.tsubst1 (.loop (.var 0)))
      (C'.dshift.tsubst1 (.loop (.var 0))) :=
    hCeq.dshift.tsubst hΓ.dshift (SubValid.single hΓ.dshift (.loop (.var 0) hΓ.dshift))
  have hb2' : HasType S Φ Γ b' (C'.tsubst1 .base) := .conv hb2 hCbase
  have hl2' : HasType S Φ.dshift Γ.dshift l' (C'.dshift.tsubst1 (.loop (.var 0))) := .conv hl2_ty hCloop
  have hl_at_0 : TmEq S Φ Γ (l.dsubst1 .zero) (l'.dsubst1 .zero) (C.tsubst1 .base) := by
    have h := hleq.dsubst1 .zero; rw [ty_tsubst1_dsubst1, Ty.dsubst1_dshift] at h
    exact .conv h (TyEq.tsubst1_cong hΓ hC1 (.loop .zero hΓ) (.loop_zero hΓ))
  have hl_at_1 : TmEq S Φ Γ (l.dsubst1 .one) (l'.dsubst1 .one) (C.tsubst1 .base) := by
    have h := hleq.dsubst1 .one; rw [ty_tsubst1_dsubst1, Ty.dsubst1_dshift] at h
    exact .conv h (TyEq.tsubst1_cong hΓ hC1 (.loop .one hΓ) (.loop_one hΓ))
  have hl0' : TmEq S Φ Γ (l'.dsubst1 .zero) b' (C'.tsubst1 .base) :=
    .conv (.trans (.trans hl_at_0.sym hl0) hbeq) hCbase
  have hl1' : TmEq S Φ Γ (l'.dsubst1 .one) b' (C'.tsubst1 .base) :=
    .conv (.trans (.trans hl_at_1.sym hl1) hbeq) hCbase
  have hTy : TyEq S Φ Γ (C'.tsubst1 x') (C.tsubst1 x) :=
    .trans (hCeq.sym.tsubst hΓ (SubValid.single hΓ hx2)) (TyEq.tsubst1_cong hΓ hC1 hx2 hxeq.sym)
  exact ⟨.s1Rec hC1 hb1 hl1_ty hl0 hl1 hx1, .conv (.s1Rec hC2 hb2' hl2' hl0' hl1' hx2) hTy, hC1.tsubst1 hΓ hx1⟩

private theorem ty_wk1_dsubst1_var0 {d n : Nat} (A : Ty (d + 1) n) :
    (A.dsubst DSub.wk1).dsubst1 (.var 0) = A := by
  rw [Ty.dsubst1, Ty.dsubst_comp]
  have h : DSub.comp (DSub.single (d := d + 1) (.var 0)) DSub.wk1 = DSub.id := by
    funext i; refine Fin.cases rfl (fun _ => rfl) i
  rw [h, Ty.dsubst_id]

private theorem ty_wk1_dsubst1_dshift {d n : Nat} (A : Ty (d + 1) n) (r : Dim d) :
    (A.dsubst DSub.wk1).dsubst1 r.dshift = (A.dsubst1 r).dshift := by
  rw [Ty.dsubst1, Ty.dshift, Ty.dsubst_comp, Ty.dsubst_comp]
  congr 1; funext i; refine Fin.cases rfl (fun _ => rfl) i

theorem suspRecFhcomReduct_hasType {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {C : Ty d (n + 1)} {nTerm sTerm : Tm d n} {m : Tm (d + 1) (n + 1)}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {a : Tm d n}
    (hA : TyWf S Φ Γ A)
    (hC : TyWf S Φ (.snoc Γ (.susp A)) C)
    (hn : HasType S Φ Γ nTerm (C.tsubst1 .north))
    (hs : HasType S Φ Γ sTerm (C.tsubst1 .south))
    (hm : HasType S Φ.dshift (.snoc Γ.dshift A.dshift) m (C.dshift.tsubst TSub.suspMerid))
    (hm0 : TmEq S Φ (.snoc Γ A) (m.dsubst1 .zero) nTerm.tshift (C.tsubst1 .north).tshift)
    (hm1 : TmEq S Φ (.snoc Γ A) (m.dsubst1 .one) sTerm.tshift (C.tsubst1 .south).tshift)
    (ht : HasType S (φ.dshift :: Φ.dshift) Γ.dshift t (.susp A.dshift))
    (ha : HasType S Φ Γ a (.susp A))
    (hcap : TmEq S (φ :: Φ) Γ (t.dsubst1 r) a (.susp A)) :
    HasType S Φ Γ (suspRecFhcomReduct A C nTerm sTerm m r r' φ t a)
      (C.tsubst1 (.fhcom (.susp A) r r' φ t a)) := by
  have hΓ := hA.ctxWf
  let fill := fhcomFill (.susp A) r φ t a
  let C_line := C.dshift.tsubst1 fill
  let tube := Tm.suspRec C.dshift nTerm.dshift sTerm.dshift (m.dsubst DSub.wk1) t
  let cap := Tm.suspRec C nTerm sTerm m a
  have ht_wk1 : HasType S (φ.dshift.dshift :: Φ.dshift.dshift) Γ.dshift.dshift
      (t.dsubst DSub.wk1) (.susp A.dshift.dshift) := by
    have h := ht.dsubst DSub.wk1
    rw [faceCtx_wk1_dshift_cons, ctx_wk1_dshift, Ty.dsubst, ty_wk1_dshift] at h; exact h
  have ha_ds : HasType S Φ.dshift Γ.dshift a.dshift (.susp A.dshift) := ha.dshift
  have hcap_wk1 : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift
      ((t.dsubst DSub.wk1).dsubst1 r.dshift) a.dshift (.susp A.dshift) := by
    rw [tm_single_dshift_wk1]; exact hcap.dshift
  have hfill : HasType S Φ.dshift Γ.dshift fill (.susp A.dshift) :=
    .fhcom rfl (.susp hA.dshift) ht_wk1 ha_ds hcap_wk1
  have hC_ds : TyWf S Φ.dshift (.snoc Γ.dshift (.susp A.dshift)) C.dshift := hC.dshift
  have hC_line : TyWf S Φ.dshift Γ.dshift C_line := hC_ds.tsubst1 hΓ.dshift hfill
  have hC_line_dsubst1 : ∀ s : Dim d, C_line.dsubst1 s = C.tsubst1 (.fhcom (.susp A) r s φ t a) := by
    intro s; simp only [C_line, fill, ty_tsubst1_dsubst1, Ty.dsubst1_dshift, fhcomFill_dsubst1]
  have hfill_face : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift fill t (.susp A.dshift) := by
    have hcut : FaceEntails (φ.dshift.dshift :: FaceCtx.dshift (φ.dshift :: Φ.dshift)) (φ.dshift.dshift :: Φ.dshift.dshift) :=
      (FaceEntails.tail Φ.dshift φ.dshift).lift.cons
    have h := TmEq.fhcom_face (A := .susp A.dshift) (r' := .var 0) rfl (.head Φ.dshift φ.dshift)
      (.susp (hA.dshift.faceCons _)) (ht_wk1.faceCut hcut) (ha_ds.faceCons _) (hcap_wk1.faceCons _)
    rw [tm_single_var0_wk1] at h; exact h
  have hfill_refl : TmEq S Φ Γ (.fhcom (.susp A) r r φ t a) a (.susp A) :=
    .fhcom_refl rfl (.refl r) (.susp hA) ht ha hcap
  have hn_ds : HasType S Φ.dshift Γ.dshift nTerm.dshift (C.dshift.tsubst1 .north) := by
    have h := hn.dshift; rw [Ty.dshift, Ty.tsubst1_dsubst] at h; exact h
  have hs_ds : HasType S Φ.dshift Γ.dshift sTerm.dshift (C.dshift.tsubst1 .south) := by
    have h := hs.dshift; rw [Ty.dshift, Ty.tsubst1_dsubst] at h; exact h
  have hm_wk1 : HasType S Φ.dshift.dshift (.snoc Γ.dshift.dshift A.dshift.dshift)
      (m.dsubst DSub.wk1) (C.dshift.dshift.tsubst TSub.suspMerid) := by
    have h := hm.dsubst DSub.wk1
    change HasType S (Φ.dshift.dsubst DSub.wk1) ((Ctx.snoc Γ.dshift A.dshift).dsubst DSub.wk1)
      (m.dsubst DSub.wk1) ((C.dshift.tsubst TSub.suspMerid).dsubst DSub.wk1) at h
    have hsm : TSub.dsubst DSub.wk1 (TSub.suspMerid (d := d) (n := n)) = TSub.suspMerid :=
      TSub.suspMerid_dsubst_lift DSub.shift
    rw [faceCtx_wk1_dshift, Ctx.dsubst, ctx_wk1_dshift, ty_wk1_dshift, Ty.tsubst_dsubst_comm,
      hsm, ty_wk1_dshift] at h
    exact h
  have hm0_ds : TmEq S Φ.dshift (.snoc Γ.dshift A.dshift) ((m.dsubst DSub.wk1).dsubst1 .zero)
      nTerm.dshift.tshift (C.dshift.tsubst1 .north).tshift := by
    have h := hm0.dshift
    change TmEq S Φ.dshift ((Ctx.snoc Γ A).dshift) (Tm.dsubst DSub.shift (m.dsubst1 .zero))
      (nTerm.tshift.dsubst DSub.shift) ((C.tsubst1 .north).tshift.dsubst DSub.shift) at h
    rw [Ctx.dshift, Ctx.dsubst, Tm.tshift, Tm.dsubst_tren_comm, Ty.tshift,
      Ty.dsubst_tren_comm, Ty.tsubst1_dsubst] at h
    have heq : (m.dsubst DSub.wk1).dsubst1 .zero = (m.dsubst1 .zero).dshift := tm_single_dshift_wk1 m .zero
    rw [heq]; exact h
  have hm1_ds : TmEq S Φ.dshift (.snoc Γ.dshift A.dshift) ((m.dsubst DSub.wk1).dsubst1 .one)
      sTerm.dshift.tshift (C.dshift.tsubst1 .south).tshift := by
    have h := hm1.dshift
    change TmEq S Φ.dshift ((Ctx.snoc Γ A).dshift) (Tm.dsubst DSub.shift (m.dsubst1 .one))
      (sTerm.tshift.dsubst DSub.shift) ((C.tsubst1 .south).tshift.dsubst DSub.shift) at h
    rw [Ctx.dshift, Ctx.dsubst, Tm.tshift, Tm.dsubst_tren_comm, Ty.tshift,
      Ty.dsubst_tren_comm, Ty.tsubst1_dsubst] at h
    have heq : (m.dsubst DSub.wk1).dsubst1 .one = (m.dsubst1 .one).dshift := tm_single_dshift_wk1 m .one
    rw [heq]; exact h
  have htube0 : HasType S (φ.dshift :: Φ.dshift) Γ.dshift tube (C.dshift.tsubst1 t) :=
    .suspRec (hA.dshift.faceCons _) (hC_ds.faceCons _) (hn_ds.faceCons _) (hs_ds.faceCons _)
      (hm_wk1.faceCut (FaceEntails.tail Φ.dshift φ.dshift).lift)
      (hm0_ds.faceCons _) (hm1_ds.faceCons _) ht
  have htube : HasType S (φ.dshift :: Φ.dshift) Γ.dshift tube C_line :=
    .conv htube0 (TyEq.tsubst1_cong (hΓ.dshift.faceCons _) (hC_ds.faceCons _) ht hfill_face.sym)
  have hcap_susp : HasType S Φ Γ cap (C_line.dsubst1 r) := by
    rw [hC_line_dsubst1 r]
    exact .conv (.suspRec hA hC hn hs hm hm0 hm1 ha) (TyEq.tsubst1_cong hΓ hC ha hfill_refl.sym)
  have htube_r : tube.dsubst1 r = .suspRec C nTerm sTerm m (t.dsubst1 r) := by
    simp only [tube, Tm.dsubst1, Tm.dsubst, Ty.dshift, Tm.dshift, Ty.dsubst_comp,
      Tm.dsubst_comp, DSub.single_shift, DSub.lift_single_wk1, Ty.dsubst_id, Tm.dsubst_id]
  have hcompat : TmEq S (φ :: Φ) Γ (tube.dsubst1 r) cap (C_line.dsubst1 r) := by
    rw [htube_r, hC_line_dsubst1 r]
    have h1 : TmEq S (φ :: Φ) Γ (.suspRec C nTerm sTerm m (t.dsubst1 r))
        (.suspRec C nTerm sTerm m a) (C.tsubst1 (t.dsubst1 r)) :=
      .suspRec_cong (hA.faceCons _) (hC.faceCons _) (.refl (hC.faceCons _)) (.refl (hn.faceCons _))
        (.refl (hs.faceCons _)) (.refl (hm.faceCut (FaceEntails.tail Φ φ).lift))
        (hm0.faceCons _) (hm1.faceCons _) hcap
    have htr : HasType S (φ :: Φ) Γ (t.dsubst1 r) (.susp A) := by
      have h := ht.dsubst (DSub.single r)
      change HasType S ((φ.dshift.dsubst1 r) :: (Φ.dshift.dsubst (DSub.single r))) _ _ _ at h
      rw [Cof.dsubst1_dshift, faceCtx_dsubst1_dshift] at h
      simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id, Ty.dsubst,
        Ty.dsubst1_dshift] at h
      exact h
    have hty1 : TyEq S (φ :: Φ) Γ (C.tsubst1 (t.dsubst1 r)) (C.tsubst1 a) :=
      TyEq.tsubst1_cong (hΓ.faceCons _) (hC.faceCons _) htr hcap
    have hty2 : TyEq S (φ :: Φ) Γ (C.tsubst1 a) (C.tsubst1 (.fhcom (.susp A) r r φ t a)) :=
      TyEq.tsubst1_cong (hΓ.faceCons _) (hC.faceCons _) (ha.faceCons _) (hfill_refl.sym.faceCons _)
    exact .conv h1 (.trans hty1 hty2)
  have hres := HasType.com (r' := r') hC_line htube hcap_susp hcompat
  rw [hC_line_dsubst1 r'] at hres
  exact hres

theorem suspRec_cong_presup {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {C C' : Ty d (n + 1)} {nTerm nTerm' sTerm sTerm' : Tm d n}
    {m m' : Tm (d + 1) (n + 1)} {x x' : Tm d n}
    (hA : TyWf S Φ Γ A)
    (hC1 : TyWf S Φ (.snoc Γ (.susp A)) C) (hC2 : TyWf S Φ (.snoc Γ (.susp A)) C')
    (hCeq : TyEq S Φ (.snoc Γ (.susp A)) C C')
    (hn1 : HasType S Φ Γ nTerm (C.tsubst1 .north)) (hn2 : HasType S Φ Γ nTerm' (C.tsubst1 .north))
    (hneq : TmEq S Φ Γ nTerm nTerm' (C.tsubst1 .north))
    (hs1 : HasType S Φ Γ sTerm (C.tsubst1 .south)) (hs2 : HasType S Φ Γ sTerm' (C.tsubst1 .south))
    (hseq : TmEq S Φ Γ sTerm sTerm' (C.tsubst1 .south))
    (hm1_ty : HasType S Φ.dshift (.snoc Γ.dshift A.dshift) m (C.dshift.tsubst TSub.suspMerid))
    (hm2_ty : HasType S Φ.dshift (.snoc Γ.dshift A.dshift) m' (C.dshift.tsubst TSub.suspMerid))
    (hmeq : TmEq S Φ.dshift (.snoc Γ.dshift A.dshift) m m' (C.dshift.tsubst TSub.suspMerid))
    (hm0 : TmEq S Φ (.snoc Γ A) (m.dsubst1 .zero) nTerm.tshift (C.tsubst1 .north).tshift)
    (hm1 : TmEq S Φ (.snoc Γ A) (m.dsubst1 .one) sTerm.tshift (C.tsubst1 .south).tshift)
    (hx1 : HasType S Φ Γ x (.susp A)) (hx2 : HasType S Φ Γ x' (.susp A))
    (hxeq : TmEq S Φ Γ x x' (.susp A)) :
    HasType S Φ Γ (.suspRec C nTerm sTerm m x) (C.tsubst1 x) ∧
    HasType S Φ Γ (.suspRec C' nTerm' sTerm' m' x') (C.tsubst1 x) ∧
    TyWf S Φ Γ (C.tsubst1 x) := by
  have hΓ := hA.ctxWf
  have hΓA : CtxWf S Φ (.snoc Γ A) := .snoc hΓ hA
  have hCn : TyEq S Φ Γ (C.tsubst1 .north) (C'.tsubst1 .north) :=
    hCeq.tsubst hΓ (SubValid.single hΓ (.north hA))
  have hCs : TyEq S Φ Γ (C.tsubst1 .south) (C'.tsubst1 .south) :=
    hCeq.tsubst hΓ (SubValid.single hΓ (.south hA))
  have hSubMerid : SubValid S Φ.dshift (.snoc Γ.dshift A.dshift)
      (.snoc Γ.dshift (.susp A.dshift)) TSub.suspMerid := by
    intro idx
    refine Fin.cases ?_ (fun j => ?_) idx
    · change HasType S Φ.dshift (.snoc Γ.dshift A.dshift) (.merid (.var 0) (.var 0))
        ((Ty.susp A.dshift).tshift.tsubst TSub.suspMerid)
      have hty : (Ty.susp A.dshift).tshift.tsubst TSub.suspMerid = .susp A.dshift.tshift := by
        rw [Ty.tshift, Ty.tsubst_tren]
        have h : (fun z : Fin n => TSub.suspMerid (d := d) (n := n) (TRen.shift z)) = TSub.ofRen TRen.shift := rfl
        rw [h, Ty.tsubst_ofRen]; rfl
      rw [hty]
      exact .merid (.var 0) (.var (.snoc hΓ.dshift hA.dshift) 0)
    · change HasType S Φ.dshift (.snoc Γ.dshift A.dshift) (.var j.succ)
        ((Γ.dshift.lookup j).tshift.tsubst TSub.suspMerid)
      have hty : (Γ.dshift.lookup j).tshift.tsubst TSub.suspMerid = (Γ.dshift.lookup j).tshift := by
        rw [Ty.tshift, Ty.tsubst_tren]
        have h : (fun z : Fin n => TSub.suspMerid (d := d) (n := n) (TRen.shift z)) = TSub.ofRen TRen.shift := rfl
        rw [h, Ty.tsubst_ofRen]
      rw [hty]
      exact .var (.snoc hΓ.dshift hA.dshift) j.succ
  have hCm : TyEq S Φ.dshift (.snoc Γ.dshift A.dshift)
      (C.dshift.tsubst TSub.suspMerid) (C'.dshift.tsubst TSub.suspMerid) :=
    hCeq.dshift.tsubst (.snoc hΓ.dshift hA.dshift) hSubMerid
  have hn2' : HasType S Φ Γ nTerm' (C'.tsubst1 .north) := .conv hn2 hCn
  have hs2' : HasType S Φ Γ sTerm' (C'.tsubst1 .south) := .conv hs2 hCs
  have hm2' : HasType S Φ.dshift (.snoc Γ.dshift A.dshift) m' (C'.dshift.tsubst TSub.suspMerid) := .conv hm2_ty hCm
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
  have hSubVal0 : SubValid S Φ (.snoc Γ A) (.snoc Γ (.susp A)) (TSub.replace0 (.merid (.var 0) .zero)) := by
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
  have hSubVal1 : SubValid S Φ (.snoc Γ A) (.snoc Γ (.susp A)) (TSub.replace0 (.merid (.var 0) .one)) := by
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
  have hm_at_0 : TmEq S Φ (.snoc Γ A) (m.dsubst1 .zero) (m'.dsubst1 .zero) (C.tsubst1 .north).tshift := by
    have h := hmeq.dsubst (DSub.single .zero)
    rw [faceCtx_dsubst1_dshift, Ctx.dsubst] at h
    simp only [Ctx.dshift, Ctx.dsubst_comp, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ctx.dsubst_id, Ty.dsubst_id] at h
    change TmEq S Φ (.snoc Γ A) (m.dsubst1 .zero) (m'.dsubst1 .zero) ((C.dshift.tsubst TSub.suspMerid).dsubst1 .zero) at h
    rw [Ty.suspMerid_dsubst1_eq] at h
    have hty : TyEq S Φ (.snoc Γ A) (C.tsubst (TSub.replace0 (.merid (.var 0) .zero))) (C.tsubst1 .north).tshift := by
      rw [Ty.tshift_tsubst1_closed_tm]; exact hC1.tsubst_cong hΓA hSubVal0 hSubEq0
    exact .conv h hty
  have hm_at_1 : TmEq S Φ (.snoc Γ A) (m.dsubst1 .one) (m'.dsubst1 .one) (C.tsubst1 .south).tshift := by
    have h := hmeq.dsubst (DSub.single .one)
    rw [faceCtx_dsubst1_dshift, Ctx.dsubst] at h
    simp only [Ctx.dshift, Ctx.dsubst_comp, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ctx.dsubst_id, Ty.dsubst_id] at h
    change TmEq S Φ (.snoc Γ A) (m.dsubst1 .one) (m'.dsubst1 .one) ((C.dshift.tsubst TSub.suspMerid).dsubst1 .one) at h
    rw [Ty.suspMerid_dsubst1_eq] at h
    have hty : TyEq S Φ (.snoc Γ A) (C.tsubst (TSub.replace0 (.merid (.var 0) .one))) (C.tsubst1 .south).tshift := by
      rw [Ty.tshift_tsubst1_closed_tm]; exact hC1.tsubst_cong hΓA hSubVal1 hSubEq1
    exact .conv h hty
  have hm0' : TmEq S Φ (.snoc Γ A) (m'.dsubst1 .zero) nTerm'.tshift (C'.tsubst1 .north).tshift :=
    .conv (.trans (.trans hm_at_0.sym hm0) (hneq.tshift hΓ hA)) (hCn.tshift hΓ hA)
  have hm1' : TmEq S Φ (.snoc Γ A) (m'.dsubst1 .one) sTerm'.tshift (C'.tsubst1 .south).tshift :=
    .conv (.trans (.trans hm_at_1.sym hm1) (hseq.tshift hΓ hA)) (hCs.tshift hΓ hA)
  have hTy : TyEq S Φ Γ (C'.tsubst1 x') (C.tsubst1 x) :=
    .trans (hCeq.sym.tsubst hΓ (SubValid.single hΓ hx2)) (TyEq.tsubst1_cong hΓ hC1 hx2 hxeq.sym)
  exact ⟨.suspRec hA hC1 hn1 hs1 hm1_ty hm0 hm1 hx1,
    .conv (.suspRec hA hC2 hn2' hs2' hm2' hm0' hm1' hx2) hTy, hC1.tsubst1 hΓ hx1⟩

theorem comSuspReduct_hasType {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d} {u : Tm (d + 1) n} {b : Tm d n}
    (hA : TyWf S Φ.dshift Γ.dshift A)
    (hu : HasType S (φ.dshift :: Φ.dshift) Γ.dshift u (.susp A))
    (hb : HasType S Φ Γ b (.susp (A.dsubst1 r)))
    (hcap : TmEq S (φ :: Φ) Γ (u.dsubst1 r) b (.susp (A.dsubst1 r))) :
    HasType S Φ Γ (comSuspReduct A r r' φ u b) (.susp (A.dsubst1 r')) := by
  have hA_wk1 : TyWf S Φ.dshift.dshift Γ.dshift.dshift (A.dsubst DSub.wk1) := by
    have h := hA.dsubst DSub.wk1
    rw [faceCtx_wk1_dshift, ctx_wk1_dshift] at h; exact h
  have htube : HasType S (φ.dshift :: Φ.dshift) Γ.dshift
      (.coeSusp (A.dsubst DSub.wk1) (.var 0) r'.dshift u) (.susp (A.dsubst1 r').dshift) := by
    have h := HasType.coeSusp (r := .var 0) (r' := r'.dshift)
      (hA_wk1.faceCut (FaceEntails.tail Φ.dshift φ.dshift).lift)
      (by rw [ty_wk1_dsubst1_var0]; exact hu)
    rw [ty_wk1_dsubst1_dshift] at h; exact h
  have hcap_coe : TmEq S (φ :: Φ) Γ
      ((Tm.coeSusp (A.dsubst DSub.wk1) (.var 0) r'.dshift u).dsubst1 r)
      (.coeSusp A r r' b) (.susp (A.dsubst1 r')) := by
    have heq : (Tm.coeSusp (A.dsubst DSub.wk1) (.var 0) r'.dshift u).dsubst1 r =
        .coeSusp A r r' (u.dsubst1 r) := by
      simp only [Tm.dsubst1, Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, DSub.lift_single_wk1, Ty.dsubst_id,
        Dim.dsubst1_dshift, Dim.subst_var]
      rfl
    rw [heq]
    exact .coeSusp_cong (.refl (hA.faceCut (FaceEntails.tail Φ φ).lift)) (.refl r) (.refl r') hcap
  exact .fhcom rfl (.susp (hA.dsubst1 r')) htube (.coeSusp hA hb) hcap_coe

theorem coeSuspFhcomReduct_hasType {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {r r' s s' : Dim d} {ψ : Cof d} {v : Tm (d + 1) n} {c : Tm d n}
    (hA : TyWf S Φ.dshift Γ.dshift A)
    (hv : HasType S (ψ.dshift :: Φ.dshift) Γ.dshift v (.susp (A.dsubst1 r).dshift))
    (hc : HasType S Φ Γ c (.susp (A.dsubst1 r)))
    (hcap : TmEq S (ψ :: Φ) Γ (v.dsubst1 s) c (.susp (A.dsubst1 r))) :
    HasType S Φ Γ (coeSuspFhcomReduct A r r' s s' ψ v c) (.susp (A.dsubst1 r')) := by
  have hA_wk1 : TyWf S Φ.dshift.dshift Γ.dshift.dshift (A.dsubst DSub.wk1) := by
    have h := hA.dsubst DSub.wk1
    rw [faceCtx_wk1_dshift, ctx_wk1_dshift] at h; exact h
  have htube : HasType S (ψ.dshift :: Φ.dshift) Γ.dshift
      (.coeSusp (A.dsubst DSub.wk1) r.dshift r'.dshift v) (.susp (A.dsubst1 r').dshift) := by
    have h := HasType.coeSusp (r := r.dshift) (r' := r'.dshift)
      (hA_wk1.faceCut (FaceEntails.tail Φ.dshift ψ.dshift).lift)
      (by rw [ty_wk1_dsubst1_dshift]; exact hv)
    rw [ty_wk1_dsubst1_dshift] at h; exact h
  have hcap_coe : TmEq S (ψ :: Φ) Γ
      ((Tm.coeSusp (A.dsubst DSub.wk1) r.dshift r'.dshift v).dsubst1 s)
      (.coeSusp A r r' c) (.susp (A.dsubst1 r')) := by
    have heq : (Tm.coeSusp (A.dsubst DSub.wk1) r.dshift r'.dshift v).dsubst1 s =
        .coeSusp A r r' (v.dsubst1 s) := by
      simp only [Tm.dsubst1, Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, DSub.lift_single_wk1, Ty.dsubst_id,
        Dim.dsubst1_dshift]
    rw [heq]
    exact .coeSusp_cong (.refl (hA.faceCut (FaceEntails.tail Φ ψ).lift)) (.refl r) (.refl r') hcap
  exact .fhcom rfl (.susp (hA.dsubst1 r')) htube (.coeSusp hA hc) hcap_coe

theorem coeSusp_cong_presup {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A₁ A₂ : Ty (d + 1) n} {r₁ r₂ r₁' r₂' : Dim d} {b₁ b₂ : Tm d n}
    (hA : TyEq S Φ.dshift Γ.dshift A₁ A₂)
    (hA1 : TyWf S Φ.dshift Γ.dshift A₁) (hA2 : TyWf S Φ.dshift Γ.dshift A₂)
    (hr : CofEntails Φ (.ceq r₁ r₂)) (hr' : CofEntails Φ (.ceq r₁' r₂'))
    (hb1 : HasType S Φ Γ b₁ (.susp (A₁.dsubst1 r₁)))
    (hb2 : HasType S Φ Γ b₂ (.susp (A₁.dsubst1 r₁))) :
    HasType S Φ Γ (.coeSusp A₁ r₁ r₁' b₁) (.susp (A₁.dsubst1 r₁')) ∧
    HasType S Φ Γ (.coeSusp A₂ r₂ r₂' b₂) (.susp (A₁.dsubst1 r₁')) ∧
    TyWf S Φ Γ (.susp (A₁.dsubst1 r₁')) := by
  have hA12r : TyEq S Φ Γ (A₁.dsubst1 r₁) (A₂.dsubst1 r₂) :=
    .trans (hA1.dsubst1_cong hr) (hA.dsubst1 r₂)
  have hA12r' : TyEq S Φ Γ (A₁.dsubst1 r₁') (A₂.dsubst1 r₂') :=
    .trans (hA1.dsubst1_cong hr') (hA.dsubst1 r₂')
  exact ⟨.coeSusp hA1 hb1, .conv (.coeSusp hA2 (.conv hb2 (.susp hA12r))) (.susp hA12r'.sym),
    .susp (hA1.dsubst1 r₁')⟩

theorem truncSqTy_tyEq {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A A' : Ty d n} {C C' : Ty d (n + 1)}
    (hA : TyWf S Φ Γ A) (hAeq : TyEq S Φ Γ A A')
    (hC1 : TyWf S Φ (.snoc Γ (.trunc A)) C)
    (hCeq : TyEq S Φ (.snoc Γ (.trunc A)) C C') :
    TyEq S Φ Γ (truncSqTy A C) (truncSqTy A' C') := by
  have hΓ := hA.ctxWf
  have hΓ1 : CtxWf S Φ (.snoc Γ (.trunc A)) := .snoc hΓ (.trunc hA)
  have hA1 : TyWf S Φ (.snoc Γ (.trunc A)) A.tshift := TyWf.tshift hΓ (.trunc hA) hA
  have hΓ2 : CtxWf S Φ (.snoc (.snoc Γ (.trunc A)) (.trunc A.tshift)) := .snoc hΓ1 (.trunc hA1)
  have hC1_2 : TyWf S Φ (.snoc (.snoc Γ (.trunc A)) (.trunc A.tshift)) C.tshift :=
    TyWf.tshift hΓ1 (.trunc hA1) hC1
  have hCeq_2 : TyEq S Φ (.snoc (.snoc Γ (.trunc A)) (.trunc A.tshift)) C.tshift C'.tshift :=
    TyEq.tshift hΓ1 (.trunc hA1) hCeq
  have hΓ3 : CtxWf S Φ (.snoc (.snoc (.snoc Γ (.trunc A)) (.trunc A.tshift)) C.tshift) :=
    .snoc hΓ2 hC1_2
  have hRenY : RenValid (.snoc (.snoc Γ (.trunc A)) (.trunc A.tshift)) (.snoc Γ (.trunc A))
      (TRen.lift TRen.shift) := by
    intro idx
    refine Fin.cases ?_ (fun j => ?_) idx
    · simp only [TRen.lift, Fin.cases_zero, Ctx.lookup_zero, Ty.tshift, Ty.tren, Ty.tren_comp]; rfl
    · simp only [TRen.lift, TRen.shift, Fin.cases_succ, Ctx.lookup_succ, Ty.tshift, Ty.tren_comp]; rfl
  have hCy2 : TyWf S Φ (.snoc (.snoc Γ (.trunc A)) (.trunc A.tshift)) (C.tren (TRen.lift TRen.shift)) :=
    hC1.tren hΓ2 hRenY
  have hCy2_eq : TyEq S Φ (.snoc (.snoc Γ (.trunc A)) (.trunc A.tshift))
      (C.tren (TRen.lift TRen.shift)) (C'.tren (TRen.lift TRen.shift)) :=
    hCeq.tren hΓ2 hRenY
  have hCy3 : TyWf S Φ (.snoc (.snoc (.snoc Γ (.trunc A)) (.trunc A.tshift)) C.tshift)
      (C.tren (TRen.lift TRen.shift)).tshift := TyWf.tshift hΓ2 hC1_2 hCy2
  have hCy3_eq : TyEq S Φ (.snoc (.snoc (.snoc Γ (.trunc A)) (.trunc A.tshift)) C.tshift)
      (C.tren (TRen.lift TRen.shift)).tshift (C'.tren (TRen.lift TRen.shift)).tshift :=
    TyEq.tshift hΓ2 hC1_2 hCy2_eq
  let Γ4 : Ctx d (n + 4) :=
    .snoc (.snoc (.snoc (.snoc Γ (.trunc A)) (.trunc A.tshift)) C.tshift)
      (C.tren (TRen.lift TRen.shift)).tshift
  have hΓ4 : CtxWf S Φ Γ4 := .snoc hΓ3 hCy3
  let ρ4 : TRen (n + 4) n := TRen.comp TRen.shift (TRen.comp TRen.shift (TRen.comp TRen.shift TRen.shift))
  have hfin3 : (3 : Fin (n + 4)) = (0 : Fin (n + 1)).succ.succ.succ :=
    Fin.ext (by show 3 % (n + 4) = 3; exact Nat.mod_eq_of_lt (by omega))
  have hfin2 : (2 : Fin (n + 4)) = (0 : Fin (n + 2)).succ.succ :=
    Fin.ext (by show 2 % (n + 4) = 2; exact Nat.mod_eq_of_lt (by omega))
  have hfin1 : (1 : Fin (n + 4)) = (0 : Fin (n + 3)).succ :=
    Fin.ext (by show 1 % (n + 4) = 1; exact Nat.mod_eq_of_lt (by omega))
  have hSubSq : SubValid S Φ.dshift Γ4.dshift (.snoc Γ.dshift (.trunc A.dshift)) TSub.truncSquash := by
    intro idx
    refine Fin.cases ?_ (fun j => ?_) idx
    · change HasType S _ _ (.squash (.var 3) (.var 2) (.var 0))
        ((Ty.trunc A.dshift).tshift.tsubst TSub.truncSquash)
      have hty : (Ty.trunc A.dshift).tshift.tsubst TSub.truncSquash = (Ty.trunc A.dshift).tren ρ4 := by
        rw [Ty.tshift, Ty.tsubst_tren]
        have h : (fun z : Fin n => TSub.truncSquash (d := d) (n := n) (TRen.shift z)) = TSub.ofRen ρ4 := rfl
        rw [h, Ty.tsubst_ofRen]
      have hx3 : HasType S Φ.dshift Γ4.dshift (.var 3) ((Ty.trunc A.dshift).tren ρ4) := by
        have hv := HasType.var hΓ4.dshift 3
        rw [hfin3] at hv ⊢
        simpa only [Γ4, ρ4, Ctx.dshift, Ctx.dsubst, Ctx.lookup_succ, Ctx.lookup_zero,
          Ty.tshift, Ty.dsubst, Ty.dsubst_tren_comm, Ty.tren_comp] using hv
      have hy2 : HasType S Φ.dshift Γ4.dshift (.var 2) ((Ty.trunc A.dshift).tren ρ4) := by
        have hv := HasType.var hΓ4.dshift 2
        rw [hfin2] at hv ⊢
        simpa only [Γ4, ρ4, Ctx.dshift, Ctx.dsubst, Ctx.lookup_succ, Ctx.lookup_zero,
          Ty.tshift, Ty.dsubst, Ty.dsubst_tren_comm, Ty.tren, Ty.tren_comp] using hv
      rw [hty]
      simpa only [Ty.tren] using HasType.squash (.var 0) hx3 hy2
    · change HasType S _ _ (.var j.succ.succ.succ.succ) ((Γ.dshift.lookup j).tshift.tsubst TSub.truncSquash)
      have hty : (Γ.dshift.lookup j).tshift.tsubst TSub.truncSquash = (Γ.dshift.lookup j).tren ρ4 := by
        rw [Ty.tshift, Ty.tsubst_tren]
        have h : (fun z : Fin n => TSub.truncSquash (d := d) (n := n) (TRen.shift z)) = TSub.ofRen ρ4 := rfl
        rw [h, Ty.tsubst_ofRen]
      have hv := HasType.var hΓ4.dshift j.succ.succ.succ.succ
      rw [hty]
      simpa only [Γ4, ρ4, Ctx.dshift, Ctx.dsubst, Ctx.lookup_succ,
        Ty.tshift, Ty.dsubst_tren_comm, Ty.tren_comp] using hv
  have hBodyEq : TyEq S Φ.dshift Γ4.dshift
      (C.dshift.tsubst TSub.truncSquash) (C'.dshift.tsubst TSub.truncSquash) :=
    hCeq.dshift.tsubst hΓ4.dshift hSubSq
  have hSub0 : SubValid S Φ Γ4 (.snoc Γ (.trunc A)) (TSub.dsubst (DSub.single .zero) TSub.truncSquash) := by
    intro idx
    have h := (hSubSq idx).dsubst (DSub.single .zero)
    rw [faceCtx_dsubst1_dshift, Ty.tsubst_dsubst_comm] at h
    have hL : ((Γ.dshift.snoc A.dshift.trunc).lookup idx).dsubst (DSub.single .zero) = (Γ.snoc A.trunc).lookup idx := by
      have h1 := Ctx.lookup_dsubst (DSub.single .zero) (Γ.dshift.snoc A.dshift.trunc) idx
      rw [← h1, Ctx.dsubst, Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id]
      simp only [Ty.dsubst, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id]
    rw [hL] at h
    simpa only [TSub.dsubst, Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id] using h
  have hSub1 : SubValid S Φ Γ4 (.snoc Γ (.trunc A)) (TSub.dsubst (DSub.single .one) TSub.truncSquash) := by
    intro idx
    have h := (hSubSq idx).dsubst (DSub.single .one)
    rw [faceCtx_dsubst1_dshift, Ty.tsubst_dsubst_comm] at h
    have hL : ((Γ.dshift.snoc A.dshift.trunc).lookup idx).dsubst (DSub.single .one) = (Γ.snoc A.trunc).lookup idx := by
      have h1 := Ctx.lookup_dsubst (DSub.single .one) (Γ.dshift.snoc A.dshift.trunc) idx
      rw [← h1, Ctx.dsubst, Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id]
      simp only [Ty.dsubst, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id]
    rw [hL] at h
    simpa only [TSub.dsubst, Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id] using h
  have hEq0 : SubEq S Φ Γ4 (.snoc Γ (.trunc A))
      (TSub.dsubst (DSub.single .zero) TSub.truncSquash)
      (TSub.ofRen (TRen.comp TRen.shift (TRen.comp TRen.shift TRen.shift))) := by
    intro idx
    refine Fin.cases ?_ (fun j => ?_) idx
    · change TmEq S _ _ (.squash (.var 3) (.var 2) .zero) (.var 3) ((Ty.trunc A).tshift.tsubst _)
      have hty : (Ty.trunc A).tshift.tsubst (TSub.dsubst (DSub.single .zero) TSub.truncSquash) = (Ty.trunc A).tren ρ4 := by
        rw [Ty.tshift, Ty.tsubst_tren]
        have h : (fun z : Fin n => TSub.dsubst (DSub.single .zero) (TSub.truncSquash (d := d) (n := n)) (TRen.shift z)) =
            TSub.ofRen ρ4 := rfl
        rw [h, Ty.tsubst_ofRen]
      have hx3 : HasType S Φ Γ4 (.var 3) ((Ty.trunc A).tren ρ4) := by
        have hv := HasType.var hΓ4 3
        rw [hfin3] at hv ⊢
        simpa only [Γ4, ρ4, Ctx.lookup_succ, Ctx.lookup_zero, Ty.tshift, Ty.tren, Ty.tren_comp] using hv
      have hy2 : HasType S Φ Γ4 (.var 2) ((Ty.trunc A).tren ρ4) := by
        have hv := HasType.var hΓ4 2
        rw [hfin2] at hv ⊢
        simpa only [Γ4, ρ4, Ctx.lookup_succ, Ctx.lookup_zero, Ty.tshift, Ty.tren, Ty.tren_comp] using hv
      rw [hty]; simpa only [Ty.tren] using TmEq.squash_zero hx3 hy2
    · change TmEq S _ _ (.var j.succ.succ.succ.succ) (.var j.succ.succ.succ.succ) ((Γ.lookup j).tshift.tsubst _)
      have hty : (Γ.lookup j).tshift.tsubst (TSub.dsubst (DSub.single .zero) TSub.truncSquash) = (Γ.lookup j).tren ρ4 := by
        rw [Ty.tshift, Ty.tsubst_tren]
        have h : (fun z : Fin n => TSub.dsubst (DSub.single .zero) (TSub.truncSquash (d := d) (n := n)) (TRen.shift z)) =
            TSub.ofRen ρ4 := rfl
        rw [h, Ty.tsubst_ofRen]
      have hv := HasType.var hΓ4 j.succ.succ.succ.succ
      rw [hty]
      exact .refl (by simpa only [Γ4, ρ4, Ctx.lookup_succ, Ty.tshift, Ty.tren_comp] using hv)
  have hEq1 : SubEq S Φ Γ4 (.snoc Γ (.trunc A))
      (TSub.dsubst (DSub.single .one) TSub.truncSquash)
      (TSub.ofRen (TRen.comp TRen.shift (TRen.comp TRen.shift (TRen.lift TRen.shift)))) := by
    intro idx
    refine Fin.cases ?_ (fun j => ?_) idx
    · change TmEq S _ _ (.squash (.var 3) (.var 2) .one) (.var 2) ((Ty.trunc A).tshift.tsubst _)
      have hty : (Ty.trunc A).tshift.tsubst (TSub.dsubst (DSub.single .one) TSub.truncSquash) = (Ty.trunc A).tren ρ4 := by
        rw [Ty.tshift, Ty.tsubst_tren]
        have h : (fun z : Fin n => TSub.dsubst (DSub.single .one) (TSub.truncSquash (d := d) (n := n)) (TRen.shift z)) =
            TSub.ofRen ρ4 := rfl
        rw [h, Ty.tsubst_ofRen]
      have hx3 : HasType S Φ Γ4 (.var 3) ((Ty.trunc A).tren ρ4) := by
        have hv := HasType.var hΓ4 3
        rw [hfin3] at hv ⊢
        simpa only [Γ4, ρ4, Ctx.lookup_succ, Ctx.lookup_zero, Ty.tshift, Ty.tren, Ty.tren_comp] using hv
      have hy2 : HasType S Φ Γ4 (.var 2) ((Ty.trunc A).tren ρ4) := by
        have hv := HasType.var hΓ4 2
        rw [hfin2] at hv ⊢
        simpa only [Γ4, ρ4, Ctx.lookup_succ, Ctx.lookup_zero, Ty.tshift, Ty.tren, Ty.tren_comp] using hv
      rw [hty]; simpa only [Ty.tren] using TmEq.squash_one hx3 hy2
    · change TmEq S _ _ (.var j.succ.succ.succ.succ) (.var j.succ.succ.succ.succ) ((Γ.lookup j).tshift.tsubst _)
      have hty : (Γ.lookup j).tshift.tsubst (TSub.dsubst (DSub.single .one) TSub.truncSquash) = (Γ.lookup j).tren ρ4 := by
        rw [Ty.tshift, Ty.tsubst_tren]
        have h : (fun z : Fin n => TSub.dsubst (DSub.single .one) (TSub.truncSquash (d := d) (n := n)) (TRen.shift z)) =
            TSub.ofRen ρ4 := rfl
        rw [h, Ty.tsubst_ofRen]
      have hv := HasType.var hΓ4 j.succ.succ.succ.succ
      rw [hty]
      exact .refl (by simpa only [Γ4, ρ4, Ctx.lookup_succ, Ty.tshift, Ty.tren_comp] using hv)
  have hu0 : HasType S Φ Γ4 (.var 1) ((C.dshift.tsubst TSub.truncSquash).dsubst1 .zero) := by
    have hv : HasType S Φ Γ4 (.var 1) (C.tsubst (TSub.ofRen (TRen.comp TRen.shift (TRen.comp TRen.shift TRen.shift)))) := by
      rw [Ty.tsubst_ofRen]
      have h := HasType.var hΓ4 1
      rw [hfin1] at h ⊢
      simpa only [Γ4, Ctx.lookup_succ, Ctx.lookup_zero, Ty.tshift, Ty.tren_comp] using h
    have hty : TyEq S Φ Γ4 ((C.dshift.tsubst TSub.truncSquash).dsubst1 .zero)
        (C.tsubst (TSub.ofRen (TRen.comp TRen.shift (TRen.comp TRen.shift TRen.shift)))) := by
      rw [Ty.dsubst1, Ty.tsubst_dsubst_comm, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id]
      exact hC1.tsubst_cong hΓ4 hSub0 hEq0
    exact .conv hv hty.sym
  have hv1 : HasType S Φ Γ4 (.var 0) ((C.dshift.tsubst TSub.truncSquash).dsubst1 .one) := by
    have hv : HasType S Φ Γ4 (.var 0) (C.tsubst (TSub.ofRen (TRen.comp TRen.shift (TRen.comp TRen.shift (TRen.lift TRen.shift))))) := by
      rw [Ty.tsubst_ofRen]
      have h := HasType.var hΓ4 0
      simpa only [Γ4, Ctx.lookup_zero, Ty.tshift, Ty.tren_comp] using h
    have hty : TyEq S Φ Γ4 ((C.dshift.tsubst TSub.truncSquash).dsubst1 .one)
        (C.tsubst (TSub.ofRen (TRen.comp TRen.shift (TRen.comp TRen.shift (TRen.lift TRen.shift))))) := by
      rw [Ty.dsubst1, Ty.tsubst_dsubst_comm, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id]
      exact hC1.tsubst_cong hΓ4 hSub1 hEq1
    exact .conv hv hty.sym
  exact .pi (.trunc hA) (.trunc hAeq)
    (.pi (.trunc hA1) (.trunc (TyEq.tshift hΓ (.trunc hA) hAeq))
      (.pi hC1_2 hCeq_2
        (.pi hCy3 hCy3_eq
          (.pathP hBodyEq (.refl hu0) (.refl hv1)))))

theorem truncRecSquashReduct_hasType {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {C : Ty d (n + 1)} {sq x y u v : Tm d n} (r : Dim d)
    (hsq : HasType S Φ Γ sq (truncSqTy A C))
    (hx : HasType S Φ Γ x (.trunc A)) (hy : HasType S Φ Γ y (.trunc A))
    (hu : HasType S Φ Γ u (C.tsubst1 x)) (hv : HasType S Φ Γ v (C.tsubst1 y)) :
    HasType S Φ Γ (.papp (.app (.app (.app (.app sq x) y) u) v) r) (C.tsubst1 (.squash x y r)) := by
  let P3 : Ty d (n + 4) := .pathP (C.dshift.tsubst TSub.truncSquash) (.var 1) (.var 0)
  let P2 : Ty d (n + 3) := .pi (C.tren (TRen.lift TRen.shift)).tshift P3
  let P1 : Ty d (n + 2) := .pi C.tshift P2
  have h1 : HasType S Φ Γ (.app sq x) (.pi (.trunc A) (P1.tsubst (TSub.lift (TSub.single x)))) := by
    have h0 : HasType S Φ Γ (.app sq x) ((Ty.pi (.trunc A.tshift) P1).tsubst1 x) := HasType.app hsq hx
    have hA_eq : A.tshift.tsubst1 x = A := by
      rw [Ty.tsubst1, Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_id A
    simpa only [Ty.tsubst1, Ty.tsubst, hA_eq] using h0
  have hP2 : TSub.comp (TSub.single y) (TSub.lift (TSub.single x)) = TSub.pair2 x y := by
    funext z; refine Fin.cases rfl (fun w => ?_) z
    refine Fin.cases ?_ (fun _ => rfl) w
    change (x.tshift).tsubst (TSub.single y) = x
    rw [Tm.tshift, Tm.tsubst_tren]; exact Tm.tsubst_id x
  have h2 : HasType S Φ Γ (.app (.app sq x) y) (.pi (C.tsubst1 x) (P2.tsubst (TSub.lift (TSub.pair2 x y)))) := by
    have h0 := HasType.app h1 hy
    rw [Ty.tsubst1, Ty.tsubst_comp, hP2] at h0
    have hCx : C.tshift.tsubst (TSub.pair2 x y) = C.tsubst1 x := by
      rw [Ty.tshift, Ty.tsubst_tren, Ty.tsubst1]; rfl
    simpa only [P1, Ty.tsubst, hCx] using h0
  have hP3 : TSub.comp (TSub.single u) (TSub.lift (TSub.pair2 x y)) = TSub.pair3 x y u := by
    funext z; refine Fin.cases rfl (fun w => ?_) z
    refine Fin.cases ?_ (fun w2 => ?_) w
    · change (y.tshift).tsubst (TSub.single u) = y
      rw [Tm.tshift, Tm.tsubst_tren]; exact Tm.tsubst_id y
    · refine Fin.cases ?_ (fun _ => rfl) w2
      change (x.tshift).tsubst (TSub.single u) = x
      rw [Tm.tshift, Tm.tsubst_tren]; exact Tm.tsubst_id x
  have h3 : HasType S Φ Γ (.app (.app (.app sq x) y) u)
      (.pi (C.tsubst1 y) (P3.tsubst (TSub.lift (TSub.pair3 x y u)))) := by
    have h0 := HasType.app h2 hu
    rw [Ty.tsubst1, Ty.tsubst_comp, hP3] at h0
    have hCy : ((C.tren (TRen.lift TRen.shift)).tshift).tsubst (TSub.pair3 x y u) = C.tsubst1 y := by
      rw [Ty.tshift, Ty.tsubst_tren, Ty.tsubst_tren, Ty.tsubst1]
      congr 1; funext z; refine Fin.cases rfl (fun _ => rfl) z
    simpa only [P2, Ty.tsubst, hCy] using h0
  have h4 := HasType.app h3 hv
  rw [Ty.tsubst1, Ty.tsubst_comp] at h4
  simp only [P3, Ty.tsubst, Ty.tsubst_comp] at h4
  have h5 := HasType.papp h4 r
  have hBody5 : ((C.dshift.tsubst (TSub.comp (TSub.dshift (TSub.comp (TSub.single v) (TSub.lift (TSub.pair3 x y u))))
      TSub.truncSquash)).dsubst1 r) = C.tsubst1 (.squash x y r) := by
    rw [Ty.dsubst1, Ty.tsubst_dsubst_comm, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id, Ty.tsubst1]
    congr 1; funext z
    refine Fin.cases ?_ (fun k => ?_) z
    · change Tm.dsubst (DSub.single r)
        (Tm.tsubst (TSub.dshift (TSub.comp (TSub.single v) (TSub.lift (TSub.pair3 x y u))))
          (.squash (.var 3) (.var 2) (.var 0))) = .squash x y r
      simp only [Tm.tsubst, TSub.dshift, TSub.dsubst, TSub.comp, Tm.dsubst, Dim.subst]
      have h3v : ((TSub.pair3 x y u).lift 3).tsubst (TSub.single v) = x := by
        change x.tshift.tsubst (TSub.single v) = x
        rw [Tm.tshift, Tm.tsubst_tren]; exact Tm.tsubst_id x
      have h2v : ((TSub.pair3 x y u).lift 2).tsubst (TSub.single v) = y := by
        change y.tshift.tsubst (TSub.single v) = y
        rw [Tm.tshift, Tm.tsubst_tren]; exact Tm.tsubst_id y
      have h3d : (Tm.tsubst (TSub.single v) ((TSub.pair3 x y u).lift 3)).dshift.dsubst (DSub.single r) = x := by
        rw [h3v, Tm.dshift, Tm.dsubst_comp, DSub.single_shift, Tm.dsubst_id]
      have h2d : (Tm.tsubst (TSub.single v) ((TSub.pair3 x y u).lift 2)).dshift.dsubst (DSub.single r) = y := by
        rw [h2v, Tm.dshift, Tm.dsubst_comp, DSub.single_shift, Tm.dsubst_id]
      rw [h3d, h2d]; rfl
    · rfl
  rw [hBody5] at h5
  exact h5

theorem truncRecFhcomReduct_hasType {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {C : Ty d (n + 1)} {f : Tm d (n + 1)} {sq : Tm d n}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {a : Tm d n}
    (hA : TyWf S Φ Γ A)
    (hC : TyWf S Φ (.snoc Γ (.trunc A)) C)
    (hf : HasType S Φ (.snoc Γ A) f (C.tsubst TSub.inTruncSub))
    (hsq : HasType S Φ Γ sq (truncSqTy A C))
    (ht : HasType S (φ.dshift :: Φ.dshift) Γ.dshift t (.trunc A.dshift))
    (ha : HasType S Φ Γ a (.trunc A))
    (hcap : TmEq S (φ :: Φ) Γ (t.dsubst1 r) a (.trunc A)) :
    HasType S Φ Γ (truncRecFhcomReduct A C f sq r r' φ t a)
      (C.tsubst1 (.fhcom (.trunc A) r r' φ t a)) := by
  have hΓ := hA.ctxWf
  let fill := fhcomFill (.trunc A) r φ t a
  let C_line := C.dshift.tsubst1 fill
  let tube := Tm.truncRec C.dshift f.dshift sq.dshift t
  let cap := Tm.truncRec C f sq a
  have ht_wk1 : HasType S (φ.dshift.dshift :: Φ.dshift.dshift) Γ.dshift.dshift
      (t.dsubst DSub.wk1) (.trunc A.dshift.dshift) := by
    have h := ht.dsubst DSub.wk1
    rw [faceCtx_wk1_dshift_cons, ctx_wk1_dshift, Ty.dsubst, ty_wk1_dshift] at h; exact h
  have ha_ds : HasType S Φ.dshift Γ.dshift a.dshift (.trunc A.dshift) := ha.dshift
  have hcap_wk1 : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift
      ((t.dsubst DSub.wk1).dsubst1 r.dshift) a.dshift (.trunc A.dshift) := by
    rw [tm_single_dshift_wk1]; exact hcap.dshift
  have hfill : HasType S Φ.dshift Γ.dshift fill (.trunc A.dshift) :=
    .fhcom rfl (.trunc hA.dshift) ht_wk1 ha_ds hcap_wk1
  have hC_ds : TyWf S Φ.dshift (.snoc Γ.dshift (.trunc A.dshift)) C.dshift := hC.dshift
  have hC_line : TyWf S Φ.dshift Γ.dshift C_line := hC_ds.tsubst1 hΓ.dshift hfill
  have hC_line_dsubst1 : ∀ s : Dim d, C_line.dsubst1 s = C.tsubst1 (.fhcom (.trunc A) r s φ t a) := by
    intro s; simp only [C_line, fill, ty_tsubst1_dsubst1, Ty.dsubst1_dshift, fhcomFill_dsubst1]
  have hfill_face : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift fill t (.trunc A.dshift) := by
    have hcut : FaceEntails (φ.dshift.dshift :: FaceCtx.dshift (φ.dshift :: Φ.dshift)) (φ.dshift.dshift :: Φ.dshift.dshift) :=
      (FaceEntails.tail Φ.dshift φ.dshift).lift.cons
    have h := TmEq.fhcom_face (A := .trunc A.dshift) (r' := .var 0) rfl (.head Φ.dshift φ.dshift)
      (.trunc (hA.dshift.faceCons _)) (ht_wk1.faceCut hcut) (ha_ds.faceCons _) (hcap_wk1.faceCons _)
    rw [tm_single_var0_wk1] at h; exact h
  have hfill_refl : TmEq S Φ Γ (.fhcom (.trunc A) r r φ t a) a (.trunc A) :=
    .fhcom_refl rfl (.refl r) (.trunc hA) ht ha hcap
  have hf_ds : HasType S Φ.dshift (.snoc Γ.dshift A.dshift) f.dshift (C.dshift.tsubst TSub.inTruncSub) := by
    have h := hf.dshift; rw [Ty.dshift, Ty.inTruncSub_dsubst] at h; exact h
  have hsq_ds : HasType S Φ.dshift Γ.dshift sq.dshift (truncSqTy A.dshift C.dshift) := by
    have h := hsq.dshift; rw [Ty.dshift, truncSqTy_dsubst] at h; exact h
  have htube0 : HasType S (φ.dshift :: Φ.dshift) Γ.dshift tube (C.dshift.tsubst1 t) :=
    .truncRec (hA.dshift.faceCons _) (hC_ds.faceCons _) (hf_ds.faceCons _) (hsq_ds.faceCons _) ht
  have htube : HasType S (φ.dshift :: Φ.dshift) Γ.dshift tube C_line :=
    .conv htube0 (TyEq.tsubst1_cong (hΓ.dshift.faceCons _) (hC_ds.faceCons _) ht hfill_face.sym)
  have hcap_trunc : HasType S Φ Γ cap (C_line.dsubst1 r) := by
    rw [hC_line_dsubst1 r]
    exact .conv (.truncRec hA hC hf hsq ha) (TyEq.tsubst1_cong hΓ hC ha hfill_refl.sym)
  have htube_r : tube.dsubst1 r = .truncRec C f sq (t.dsubst1 r) := by
    simp only [tube, Tm.dsubst1, Tm.dsubst, Ty.dshift, Tm.dshift, Ty.dsubst_comp,
      Tm.dsubst_comp, DSub.single_shift, Ty.dsubst_id, Tm.dsubst_id]
  have hcompat : TmEq S (φ :: Φ) Γ (tube.dsubst1 r) cap (C_line.dsubst1 r) := by
    rw [htube_r, hC_line_dsubst1 r]
    have h1 : TmEq S (φ :: Φ) Γ (.truncRec C f sq (t.dsubst1 r))
        (.truncRec C f sq a) (C.tsubst1 (t.dsubst1 r)) :=
      .truncRec_cong (hA.faceCons _) (hC.faceCons _) (.refl (hC.faceCons _))
        (.refl (hf.faceCons _)) (.refl (hsq.faceCons _)) hcap
    have htr : HasType S (φ :: Φ) Γ (t.dsubst1 r) (.trunc A) := by
      have h := ht.dsubst (DSub.single r)
      change HasType S ((φ.dshift.dsubst1 r) :: (Φ.dshift.dsubst (DSub.single r))) _ _ _ at h
      rw [Cof.dsubst1_dshift, faceCtx_dsubst1_dshift] at h
      simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id, Ty.dsubst,
        Ty.dsubst1_dshift] at h
      exact h
    have hty1 : TyEq S (φ :: Φ) Γ (C.tsubst1 (t.dsubst1 r)) (C.tsubst1 a) :=
      TyEq.tsubst1_cong (hΓ.faceCons _) (hC.faceCons _) htr hcap
    have hty2 : TyEq S (φ :: Φ) Γ (C.tsubst1 a) (C.tsubst1 (.fhcom (.trunc A) r r φ t a)) :=
      TyEq.tsubst1_cong (hΓ.faceCons _) (hC.faceCons _) (ha.faceCons _) (hfill_refl.sym.faceCons _)
    exact .conv h1 (.trans hty1 hty2)
  have hres := HasType.com (r' := r') hC_line htube hcap_trunc hcompat
  rw [hC_line_dsubst1 r'] at hres
  exact hres

theorem truncRec_cong_presup {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {C C' : Ty d (n + 1)} {f f' : Tm d (n + 1)} {sq sq' x x' : Tm d n}
    (hA : TyWf S Φ Γ A)
    (hC1 : TyWf S Φ (.snoc Γ (.trunc A)) C) (hC2 : TyWf S Φ (.snoc Γ (.trunc A)) C')
    (hCeq : TyEq S Φ (.snoc Γ (.trunc A)) C C')
    (hf1 : HasType S Φ (.snoc Γ A) f (C.tsubst TSub.inTruncSub))
    (hf2 : HasType S Φ (.snoc Γ A) f' (C.tsubst TSub.inTruncSub))
    (hsq1 : HasType S Φ Γ sq (truncSqTy A C))
    (hsq2 : HasType S Φ Γ sq' (truncSqTy A C))
    (hx1 : HasType S Φ Γ x (.trunc A)) (hx2 : HasType S Φ Γ x' (.trunc A))
    (hxeq : TmEq S Φ Γ x x' (.trunc A)) :
    HasType S Φ Γ (.truncRec C f sq x) (C.tsubst1 x) ∧
    HasType S Φ Γ (.truncRec C' f' sq' x') (C.tsubst1 x) ∧
    TyWf S Φ Γ (C.tsubst1 x) := by
  have hΓ := hA.ctxWf
  have hΓA : CtxWf S Φ (.snoc Γ A) := .snoc hΓ hA
  have hSubIn : SubValid S Φ (.snoc Γ A) (.snoc Γ (.trunc A)) TSub.inTruncSub := by
    intro idx
    refine Fin.cases ?_ (fun j => ?_) idx
    · change HasType S Φ (.snoc Γ A) (.inTrunc (.var 0)) ((Ty.trunc A).tshift.tsubst TSub.inTruncSub)
      have hty : (Ty.trunc A).tshift.tsubst TSub.inTruncSub = .trunc A.tshift := by
        rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift (.trunc A)
      rw [hty]; exact .inTrunc (.var hΓA 0)
    · change HasType S Φ (.snoc Γ A) (.var j.succ) ((Γ.lookup j).tshift.tsubst TSub.inTruncSub)
      have hty : (Γ.lookup j).tshift.tsubst TSub.inTruncSub = (Γ.lookup j).tshift := by
        rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift (Γ.lookup j)
      rw [hty]; exact .var hΓA j.succ
  have hCf : TyEq S Φ (.snoc Γ A) (C.tsubst TSub.inTruncSub) (C'.tsubst TSub.inTruncSub) :=
    hCeq.tsubst hΓA hSubIn
  have hSqEq : TyEq S Φ Γ (truncSqTy A C) (truncSqTy A C') := truncSqTy_tyEq hA (.refl hA) hC1 hCeq
  have hTy : TyEq S Φ Γ (C'.tsubst1 x') (C.tsubst1 x) :=
    .trans (hCeq.sym.tsubst hΓ (SubValid.single hΓ hx2)) (TyEq.tsubst1_cong hΓ hC1 hx2 hxeq.sym)
  exact ⟨.truncRec hA hC1 hf1 hsq1 hx1,
    .conv (.truncRec hA hC2 (.conv hf2 hCf) (.conv hsq2 hSqEq) hx2) hTy,
    hC1.tsubst1 hΓ hx1⟩

theorem comTruncReduct_hasType {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d} {u : Tm (d + 1) n} {b : Tm d n}
    (hA : TyWf S Φ.dshift Γ.dshift A)
    (hu : HasType S (φ.dshift :: Φ.dshift) Γ.dshift u (.trunc A))
    (hb : HasType S Φ Γ b (.trunc (A.dsubst1 r)))
    (hcap : TmEq S (φ :: Φ) Γ (u.dsubst1 r) b (.trunc (A.dsubst1 r))) :
    HasType S Φ Γ (comTruncReduct A r r' φ u b) (.trunc (A.dsubst1 r')) := by
  have hA_wk1 : TyWf S Φ.dshift.dshift Γ.dshift.dshift (A.dsubst DSub.wk1) := by
    have h := hA.dsubst DSub.wk1
    rw [faceCtx_wk1_dshift, ctx_wk1_dshift] at h; exact h
  have htube : HasType S (φ.dshift :: Φ.dshift) Γ.dshift
      (.coeTrunc (A.dsubst DSub.wk1) (.var 0) r'.dshift u) (.trunc (A.dsubst1 r').dshift) := by
    have h := HasType.coeTrunc (r := .var 0) (r' := r'.dshift)
      (hA_wk1.faceCut (FaceEntails.tail Φ.dshift φ.dshift).lift)
      (by rw [ty_wk1_dsubst1_var0]; exact hu)
    rw [ty_wk1_dsubst1_dshift] at h; exact h
  have hcap_coe : TmEq S (φ :: Φ) Γ
      ((Tm.coeTrunc (A.dsubst DSub.wk1) (.var 0) r'.dshift u).dsubst1 r)
      (.coeTrunc A r r' b) (.trunc (A.dsubst1 r')) := by
    have heq : (Tm.coeTrunc (A.dsubst DSub.wk1) (.var 0) r'.dshift u).dsubst1 r =
        .coeTrunc A r r' (u.dsubst1 r) := by
      simp only [Tm.dsubst1, Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, DSub.lift_single_wk1, Ty.dsubst_id,
        Dim.dsubst1_dshift, Dim.subst_var]
      rfl
    rw [heq]
    exact .coeTrunc_cong (.refl (hA.faceCut (FaceEntails.tail Φ φ).lift)) (.refl r) (.refl r') hcap
  exact .fhcom rfl (.trunc (hA.dsubst1 r')) htube (.coeTrunc hA hb) hcap_coe

theorem coeTruncFhcomReduct_hasType {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {r r' s s' : Dim d} {ψ : Cof d} {v : Tm (d + 1) n} {c : Tm d n}
    (hA : TyWf S Φ.dshift Γ.dshift A)
    (hv : HasType S (ψ.dshift :: Φ.dshift) Γ.dshift v (.trunc (A.dsubst1 r).dshift))
    (hc : HasType S Φ Γ c (.trunc (A.dsubst1 r)))
    (hcap : TmEq S (ψ :: Φ) Γ (v.dsubst1 s) c (.trunc (A.dsubst1 r))) :
    HasType S Φ Γ (coeTruncFhcomReduct A r r' s s' ψ v c) (.trunc (A.dsubst1 r')) := by
  have hA_wk1 : TyWf S Φ.dshift.dshift Γ.dshift.dshift (A.dsubst DSub.wk1) := by
    have h := hA.dsubst DSub.wk1
    rw [faceCtx_wk1_dshift, ctx_wk1_dshift] at h; exact h
  have htube : HasType S (ψ.dshift :: Φ.dshift) Γ.dshift
      (.coeTrunc (A.dsubst DSub.wk1) r.dshift r'.dshift v) (.trunc (A.dsubst1 r').dshift) := by
    have h := HasType.coeTrunc (r := r.dshift) (r' := r'.dshift)
      (hA_wk1.faceCut (FaceEntails.tail Φ.dshift ψ.dshift).lift)
      (by rw [ty_wk1_dsubst1_dshift]; exact hv)
    rw [ty_wk1_dsubst1_dshift] at h; exact h
  have hcap_coe : TmEq S (ψ :: Φ) Γ
      ((Tm.coeTrunc (A.dsubst DSub.wk1) r.dshift r'.dshift v).dsubst1 s)
      (.coeTrunc A r r' c) (.trunc (A.dsubst1 r')) := by
    have heq : (Tm.coeTrunc (A.dsubst DSub.wk1) r.dshift r'.dshift v).dsubst1 s =
        .coeTrunc A r r' (v.dsubst1 s) := by
      simp only [Tm.dsubst1, Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, DSub.lift_single_wk1, Ty.dsubst_id,
        Dim.dsubst1_dshift]
    rw [heq]
    exact .coeTrunc_cong (.refl (hA.faceCut (FaceEntails.tail Φ ψ).lift)) (.refl r) (.refl r') hcap
  exact .fhcom rfl (.trunc (hA.dsubst1 r')) htube (.coeTrunc hA hc) hcap_coe

theorem coeTrunc_cong_presup {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A₁ A₂ : Ty (d + 1) n} {r₁ r₂ r₁' r₂' : Dim d} {b₁ b₂ : Tm d n}
    (hA : TyEq S Φ.dshift Γ.dshift A₁ A₂)
    (hA1 : TyWf S Φ.dshift Γ.dshift A₁) (hA2 : TyWf S Φ.dshift Γ.dshift A₂)
    (hr : CofEntails Φ (.ceq r₁ r₂)) (hr' : CofEntails Φ (.ceq r₁' r₂'))
    (hb1 : HasType S Φ Γ b₁ (.trunc (A₁.dsubst1 r₁)))
    (hb2 : HasType S Φ Γ b₂ (.trunc (A₁.dsubst1 r₁))) :
    HasType S Φ Γ (.coeTrunc A₁ r₁ r₁' b₁) (.trunc (A₁.dsubst1 r₁')) ∧
    HasType S Φ Γ (.coeTrunc A₂ r₂ r₂' b₂) (.trunc (A₁.dsubst1 r₁')) ∧
    TyWf S Φ Γ (.trunc (A₁.dsubst1 r₁')) := by
  have hA12r : TyEq S Φ Γ (A₁.dsubst1 r₁) (A₂.dsubst1 r₂) :=
    .trans (hA1.dsubst1_cong hr) (hA.dsubst1 r₂)
  have hA12r' : TyEq S Φ Γ (A₁.dsubst1 r₁') (A₂.dsubst1 r₂') :=
    .trans (hA1.dsubst1_cong hr') (hA.dsubst1 r₂')
  exact ⟨.coeTrunc hA1 hb1, .conv (.coeTrunc hA2 (.conv hb2 (.trunc hA12r))) (.trunc hA12r'.sym),
    .trunc (hA1.dsubst1 r₁')⟩

theorem split_cong_presup {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {φ₁ φ₂ ψ₁ ψ₂ : Cof d} {t₁ t₂ u₁ u₂ : Tm d n} {A : Ty d n}
    (hcov : CofEntails Φ (.cor φ₁ ψ₁)) (hA : TyWf S Φ Γ A)
    (hφ : CofEq Φ φ₁ φ₂) (hψ : CofEq Φ ψ₁ ψ₂)
    (ht : TmEq S (φ₁ :: Φ) Γ t₁ t₂ A) (ht1 : HasType S (φ₁ :: Φ) Γ t₁ A) (ht2 : HasType S (φ₁ :: Φ) Γ t₂ A)
    (hu : TmEq S (ψ₁ :: Φ) Γ u₁ u₂ A) (hu1 : HasType S (ψ₁ :: Φ) Γ u₁ A) (hu2 : HasType S (ψ₁ :: Φ) Γ u₂ A)
    (hov : TmEq S (φ₁ :: ψ₁ :: Φ) Γ t₁ u₁ A) :
    HasType S Φ Γ (.split φ₁ t₁ ψ₁ u₁) A ∧ HasType S Φ Γ (.split φ₂ t₂ ψ₂ u₂) A ∧ TyWf S Φ Γ A := by
  have hcov2 := cofEntails_or_of_cofEq hcov hφ hψ
  have ht2' : HasType S (φ₂ :: Φ) Γ t₂ A := ht2.faceCut (faceEntails_cons_of_cofEq hφ)
  have hu2' : HasType S (ψ₂ :: Φ) Γ u₂ A := hu2.faceCut (faceEntails_cons_of_cofEq hψ)
  have hov2' : TmEq S (φ₁ :: ψ₁ :: Φ) Γ t₂ u₂ A := by
    have ht' := ht.faceWeaken (Ψ := φ₁ :: ψ₁ :: Φ) (fun _ hm => by
      cases hm with | head => exact .head _ | tail _ h' => exact .tail _ (.tail _ h'))
    have hu' := hu.faceCons φ₁
    exact .trans ht'.sym (.trans hov hu')
  have hov2 : TmEq S (φ₂ :: ψ₂ :: Φ) Γ t₂ u₂ A := hov2'.faceCut (faceEntails_cons2_of_cofEq hφ hψ)
  exact ⟨.split hcov hA ht1 hu1 hov, .split hcov2 hA ht2' hu2' hov2, hA⟩

theorem com_cong_presup {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A₁ A₂ : Ty (d + 1) n} {r₁ r₂ r₁' r₂' : Dim d} {φ₁ φ₂ : Cof d}
    {t₁ t₂ : Tm (d + 1) n} {b₁ b₂ : Tm d n}
    (hA : TyEq S Φ.dshift Γ.dshift A₁ A₂)
    (hA1 : TyWf S Φ.dshift Γ.dshift A₁) (hA2 : TyWf S Φ.dshift Γ.dshift A₂)
    (hr : CofEntails Φ (.ceq r₁ r₂)) (hr' : CofEntails Φ (.ceq r₁' r₂')) (hφ : CofEq Φ φ₁ φ₂)
    (ht : TmEq S (φ₁.dshift :: Φ.dshift) Γ.dshift t₁ t₂ A₁)
    (ht1 : HasType S (φ₁.dshift :: Φ.dshift) Γ.dshift t₁ A₁)
    (ht2 : HasType S (φ₁.dshift :: Φ.dshift) Γ.dshift t₂ A₁)
    (hb : TmEq S Φ Γ b₁ b₂ (A₁.dsubst1 r₁))
    (hb1 : HasType S Φ Γ b₁ (A₁.dsubst1 r₁)) (hb2 : HasType S Φ Γ b₂ (A₁.dsubst1 r₁))
    (hcap : TmEq S (φ₁ :: Φ) Γ (t₁.dsubst1 r₁) b₁ (A₁.dsubst1 r₁)) :
    HasType S Φ Γ (.com A₁ r₁ r₁' φ₁ t₁ b₁) (A₁.dsubst1 r₁') ∧
    HasType S Φ Γ (.com A₂ r₂ r₂' φ₂ t₂ b₂) (A₁.dsubst1 r₁') ∧
    TyWf S Φ Γ (A₁.dsubst1 r₁') := by
  have ht2' : HasType S (φ₂.dshift :: Φ.dshift) Γ.dshift t₂ A₂ :=
    (HasType.conv ht2 (hA.faceCons _)).faceCut (faceEntails_cons_of_cofEq hφ.dshift)
  have hA12r : TyEq S Φ Γ (A₁.dsubst1 r₁) (A₂.dsubst1 r₂) :=
    .trans (hA1.dsubst1_cong hr) (hA.dsubst1 r₂)
  have hA12r' : TyEq S Φ Γ (A₁.dsubst1 r₁') (A₂.dsubst1 r₂') :=
    .trans (hA1.dsubst1_cong hr') (hA.dsubst1 r₂')
  have hb2' : HasType S Φ Γ b₂ (A₂.dsubst1 r₂) := .conv hb2 hA12r
  have hcap2' : TmEq S (φ₁ :: Φ) Γ (t₂.dsubst1 r₂) b₂ (A₁.dsubst1 r₁) := by
    have htr : TmEq S (φ₁ :: Φ) Γ (t₂.dsubst1 r₁) (t₂.dsubst1 r₂) (A₁.dsubst1 r₁) :=
      ht2.dsubst1_face_cong (hr.weaken fun _ hm => .tail _ hm)
    exact .trans htr.sym (.trans (ht.dsubst1_face r₁).sym (.trans hcap (hb.faceCons _)))
  have hcap2 : TmEq S (φ₂ :: Φ) Γ (t₂.dsubst1 r₂) b₂ (A₂.dsubst1 r₂) :=
    (TmEq.conv hcap2' (hA12r.faceCons _)).faceCut (faceEntails_cons_of_cofEq hφ)
  exact ⟨.com hA1 ht1 hb1 hcap, .conv (.com hA2 ht2' hb2' hcap2) hA12r'.sym, hA1.dsubst1 r₁'⟩

theorem fhcom_cong_presup {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A₁ A₂ : Ty d n} {r₁ r₂ r₁' r₂' : Dim d} {φ₁ φ₂ : Cof d}
    {t₁ t₂ : Tm (d + 1) n} {b₁ b₂ : Tm d n}
    (hd1 : A₁.hasFhcom = true) (hd2 : A₂.hasFhcom = true)
    (hA : TyEq S Φ Γ A₁ A₂) (hA1 : TyWf S Φ Γ A₁) (hA2 : TyWf S Φ Γ A₂)
    (hr : CofEntails Φ (.ceq r₁ r₂)) (hφ : CofEq Φ φ₁ φ₂)
    (ht : TmEq S (φ₁.dshift :: Φ.dshift) Γ.dshift t₁ t₂ A₁.dshift)
    (ht1 : HasType S (φ₁.dshift :: Φ.dshift) Γ.dshift t₁ A₁.dshift)
    (ht2 : HasType S (φ₁.dshift :: Φ.dshift) Γ.dshift t₂ A₁.dshift)
    (hb : TmEq S Φ Γ b₁ b₂ A₁) (hb1 : HasType S Φ Γ b₁ A₁) (hb2 : HasType S Φ Γ b₂ A₁)
    (hcap : TmEq S (φ₁ :: Φ) Γ (t₁.dsubst1 r₁) b₁ A₁) :
    HasType S Φ Γ (.fhcom A₁ r₁ r₁' φ₁ t₁ b₁) A₁ ∧
    HasType S Φ Γ (.fhcom A₂ r₂ r₂' φ₂ t₂ b₂) A₁ ∧
    TyWf S Φ Γ A₁ := by
  have ht2' : HasType S (φ₂.dshift :: Φ.dshift) Γ.dshift t₂ A₂.dshift :=
    (HasType.conv ht2 (hA.dshift.faceCons _)).faceCut (faceEntails_cons_of_cofEq hφ.dshift)
  have hb2' : HasType S Φ Γ b₂ A₂ := .conv hb2 hA
  have hcap2' : TmEq S (φ₁ :: Φ) Γ (t₂.dsubst1 r₂) b₂ A₁ := by
    have htr := ht2.dsubst1_face_cong (hr.weaken fun _ hm => .tail _ hm)
    rw [Ty.dsubst1_dshift] at htr
    have ht12 := ht.dsubst1_face r₁
    rw [Ty.dsubst1_dshift] at ht12
    exact .trans htr.sym (.trans ht12.sym (.trans hcap (hb.faceCons _)))
  have hcap2 : TmEq S (φ₂ :: Φ) Γ (t₂.dsubst1 r₂) b₂ A₂ :=
    (TmEq.conv hcap2' (hA.faceCons _)).faceCut (faceEntails_cons_of_cofEq hφ)
  exact ⟨.fhcom hd1 hA1 ht1 hb1 hcap, .conv (.fhcom hd2 hA2 ht2' hb2' hcap2) hA.sym, hA1⟩

theorem glue_cong_presup {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {φ₁ φ₂ : Cof d} {T₁ T₂ B₁ B₂ : Ty d n} {e₁ e₂ : Tm d n}
    (hφ : CofEq Φ φ₁ φ₂) (hT : TyEq S (φ₁ :: Φ) Γ T₁ T₂) (hB : TyEq S Φ Γ B₁ B₂)
    (hT1 : TyWf S (φ₁ :: Φ) Γ T₁) (hT2 : TyWf S (φ₁ :: Φ) Γ T₂)
    (hB1 : TyWf S Φ Γ B₁) (hB2 : TyWf S Φ Γ B₂)
    (he1 : HasType S (φ₁ :: Φ) Γ e₁ (equivTy T₁ B₁))
    (he2 : HasType S (φ₁ :: Φ) Γ e₂ (equivTy T₁ B₁)) :
    TyWf S Φ Γ (.glue φ₁ T₁ e₁ B₁) ∧ TyWf S Φ Γ (.glue φ₂ T₂ e₂ B₂) := by
  have hcut := faceEntails_cons_of_cofEq hφ
  have hT2' := hT2.faceCut hcut
  have he2' : HasType S (φ₂ :: Φ) Γ e₂ (equivTy T₂ B₂) :=
    (HasType.conv he2 (equivTy_cong hT1 (hB1.faceCons _) hT (hB.faceCons _))).faceCut hcut
  exact ⟨.glue hT1 hB1 he1, .glue hT2' hB2 he2'⟩

theorem glueTm_cong_presup {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {φ₁ φ₂ : Cof d} {T₁ T₂ B₁ B₂ : Ty d n} {e₁ e₂ t₁ t₂ a₁ a₂ : Tm d n}
    (hφ : CofEq Φ φ₁ φ₂) (hT : TyEq S (φ₁ :: Φ) Γ T₁ T₂) (hB : TyEq S Φ Γ B₁ B₂)
    (he : TmEq S (φ₁ :: Φ) Γ e₁ e₂ (equivTy T₁ B₁))
    (ht : TmEq S (φ₁ :: Φ) Γ t₁ t₂ T₁) (ha : TmEq S Φ Γ a₁ a₂ B₁)
    (hbd : TmEq S (φ₁ :: Φ) Γ (.app (.fst e₁) t₁) a₁ B₁)
    (hT1 : TyWf S (φ₁ :: Φ) Γ T₁) (hT2 : TyWf S (φ₁ :: Φ) Γ T₂)
    (hB1 : TyWf S Φ Γ B₁) (hB2 : TyWf S Φ Γ B₂)
    (he1 : HasType S (φ₁ :: Φ) Γ e₁ (equivTy T₁ B₁)) (he2 : HasType S (φ₁ :: Φ) Γ e₂ (equivTy T₁ B₁))
    (ht1 : HasType S (φ₁ :: Φ) Γ t₁ T₁) (ht2 : HasType S (φ₁ :: Φ) Γ t₂ T₁)
    (ha1 : HasType S Φ Γ a₁ B₁) (ha2 : HasType S Φ Γ a₂ B₁) :
    HasType S Φ Γ (.glueTm φ₁ T₁ e₁ B₁ t₁ a₁) (.glue φ₁ T₁ e₁ B₁) ∧
    HasType S Φ Γ (.glueTm φ₂ T₂ e₂ B₂ t₂ a₂) (.glue φ₁ T₁ e₁ B₁) ∧
    TyWf S Φ Γ (.glue φ₁ T₁ e₁ B₁) := by
  have hcut := faceEntails_cons_of_cofEq hφ
  have hT2' := hT2.faceCut hcut
  have he2' : HasType S (φ₂ :: Φ) Γ e₂ (equivTy T₂ B₂) :=
    (HasType.conv he2 (equivTy_cong hT1 (hB1.faceCons _) hT (hB.faceCons _))).faceCut hcut
  have ht2' : HasType S (φ₂ :: Φ) Γ t₂ T₂ := (HasType.conv ht2 hT).faceCut hcut
  have ha2' : HasType S Φ Γ a₂ B₂ := .conv ha2 hB
  have hbd2 : TmEq S (φ₂ :: Φ) Γ (.app (.fst e₂) t₂) a₂ B₂ := by
    have h1 : TmEq S (φ₁ :: Φ) Γ (.app (.fst e₁) t₁) (.app (.fst e₂) t₂) B₁ := by
      have h := TmEq.app_cong (.fst_cong he) ht
      rw [ty_tshift_tsubst1] at h; exact h
    exact (TmEq.conv (h1.sym.trans (hbd.trans (ha.faceCons _))) (hB.faceCons _)).faceCut hcut
  have hGlueEq : TyEq S Φ Γ (.glue φ₁ T₁ e₁ B₁) (.glue φ₂ T₂ e₂ B₂) :=
    .glue_cong hφ hT hB he
  exact ⟨.glueTm hT1 hB1 he1 ht1 ha1 hbd,
    .conv (.glueTm hT2' hB2 he2' ht2' ha2' hbd2) hGlueEq.sym,
    .glue hT1 hB1 he1⟩

/-! ### `F5c` Helper Typing & Presupposition: Swan's Identity Type `Id` -/

private theorem tm_wk1_dsubst1_var0 {d n : Nat} (t : Tm (d + 1) n) :
    (t.dsubst DSub.wk1).dsubst1 (.var 0) = t := by
  rw [Tm.dsubst1, Tm.dsubst_comp]
  have h : DSub.comp (DSub.single (d := d + 1) (.var 0)) DSub.wk1 = DSub.id := by
    funext i; refine Fin.cases rfl (fun _ => rfl) i
  rw [h, Tm.dsubst_id]

private theorem tm_wk1_dsubst1_dshift {d n : Nat} (t : Tm (d + 1) n) (r : Dim d) :
    (t.dsubst DSub.wk1).dsubst1 r.dshift = (t.dsubst1 r).dshift := by
  rw [Tm.dsubst1, Tm.dshift, Tm.dsubst_comp, Tm.dsubst_comp]
  congr 1; funext i; refine Fin.cases rfl (fun _ => rfl) i

private theorem tm_dshift_lift_dsubst1_var0 {d n : Nat} (t : Tm (d + 1) n) :
    (t.dsubst (DSub.lift DSub.shift)).dsubst1 (.var 0) = t := by
  rw [Tm.dsubst1, Tm.dsubst_comp]
  have h : DSub.comp (DSub.single (d := d + 1) (.var 0)) (DSub.lift DSub.shift) = DSub.id := by
    funext i; refine Fin.cases rfl (fun _ => rfl) i
  rw [h, Tm.dsubst_id]

theorem ty_id_motive_tsubst1 {d n : Nat} (A : Ty d n) (a0 u : Tm d n) :
    (Ty.id A.tshift a0.tshift (.var 0)).tsubst1 u = .id A a0 u := by
  change Ty.id (A.tshift.tsubst1 u) (a0.tshift.tsubst1 u) u = .id A a0 u
  rw [Ty.tsubst1_tshift, Tm.tsubst1_tshift]

private theorem ty_dshift_lift_dshift {d n : Nat} (A : Ty d n) :
    A.dshift.dsubst (DSub.lift DSub.shift) = A.dshift.dshift := by
  simp only [Ty.dshift, Ty.dsubst_comp]; congr 1

private theorem tm_dshift_lift_dshift {d n : Nat} (t : Tm d n) :
    t.dshift.dsubst (DSub.lift DSub.shift) = t.dshift.dshift := by
  simp only [Tm.dshift, Tm.dsubst_comp]; congr 1

private theorem ctx_dshift_lift_dshift {d n : Nat} (Γ : Ctx d n) :
    Γ.dshift.dsubst (DSub.lift DSub.shift) = Γ.dshift.dshift := by
  simp only [Ctx.dshift, Ctx.dsubst_comp]; congr 1

private theorem faceCtx_dsubst_cons {d d' : Nat} (σ : DSub d' d) (φ : Cof d) (Φ : FaceCtx d) :
    FaceCtx.dsubst σ (φ :: Φ) = φ.dsubst σ :: FaceCtx.dsubst σ Φ := rfl

private theorem tm_wk1_dshift {d n : Nat} (t : Tm d n) :
    t.dshift.dsubst DSub.wk1 = t.dshift.dshift := by
  simp only [Tm.dshift, Tm.dsubst_comp]; congr 1

private theorem tm_dshift_tshift {d n : Nat} (t : Tm d n) :
    t.tshift.dshift = t.dshift.tshift := by
  simp only [Tm.tshift, Tm.dshift, Tm.dsubst_tren_comm]

private theorem tm_dshift_lift_dsubst1 {d n : Nat} (t : Tm (d + 1) n) (r : Dim d) :
    (t.dsubst1 r).dshift = (t.dsubst (DSub.lift DSub.shift)).dsubst1 r.dshift := by
  simp only [Tm.dshift, Tm.dsubst1, Tm.dsubst_comp]
  congr 1; funext i; refine Fin.cases rfl (fun _ => rfl) i

private theorem dim_subst_single_dshift {d : Nat} (r s : Dim d) :
    r.dshift.subst (DSub.single s) = r := by
  simpa only [Dim.dsubst1] using Dim.dsubst1_dshift s r

private theorem ctx_dshift2_lift_single {d n : Nat} (Γ : Ctx d n) (s : Dim d) :
    Γ.dshift.dshift.dsubst (DSub.lift (DSub.single s)) = Γ.dshift := by
  simp only [Ctx.dshift, Ctx.dsubst_comp]; congr 1

private theorem ty_dshift2_lift_single {d n : Nat} (A : Ty d n) (s : Dim d) :
    A.dshift.dshift.dsubst (DSub.lift (DSub.single s)) = A.dshift := by
  simp only [Ty.dshift, Ty.dsubst_comp]; congr 1

private theorem tm_dshift2_lift_single {d n : Nat} (t : Tm d n) (s : Dim d) :
    t.dshift.dshift.dsubst (DSub.lift (DSub.single s)) = t.dshift := by
  simp only [Tm.dshift, Tm.dsubst_comp]; congr 1

private theorem tm_dshift_lift_dsubst1_zero {d n : Nat} (t : Tm (d + 1) n) :
    (t.dsubst1 .zero).dshift = (t.dsubst (DSub.lift DSub.shift)).dsubst1 .zero :=
  tm_dshift_lift_dsubst1 t .zero

private theorem tm_dshift_lift_dsubst1_one {d n : Nat} (t : Tm (d + 1) n) :
    (t.dsubst1 .one).dshift = (t.dsubst (DSub.lift DSub.shift)).dsubst1 .one :=
  tm_dshift_lift_dsubst1 t .one

private theorem faceCtx_dsubst_lift_dshift2 {d : Nat} (Φ : FaceCtx d) :
    FaceCtx.dsubst (DSub.lift (DSub.comp DSub.shift DSub.shift)) Φ.dshift = Φ.dshift.dshift.dshift := by
  induction Φ with
  | nil => rfl
  | cons χ Φ' ih =>
      change (χ.dshift.dsubst (DSub.lift (DSub.comp DSub.shift DSub.shift))) ::
        FaceCtx.dsubst (DSub.lift (DSub.comp DSub.shift DSub.shift)) (FaceCtx.dshift Φ') =
        χ.dshift.dshift.dshift :: FaceCtx.dshift (FaceCtx.dshift (FaceCtx.dshift Φ'))
      rw [ih]; congr 1; simp only [Cof.dshift, Cof.dsubst_comp]; congr 1

private theorem faceCtx_dsubst_lift_dshift1 {d : Nat} (Φ : FaceCtx d) :
    FaceCtx.dsubst (DSub.lift DSub.shift) Φ.dshift = Φ.dshift.dshift := by
  induction Φ with
  | nil => rfl
  | cons χ Φ' ih =>
      change (χ.dshift.dsubst (DSub.lift DSub.shift)) ::
        FaceCtx.dsubst (DSub.lift DSub.shift) (FaceCtx.dshift Φ') =
        χ.dshift.dshift :: FaceCtx.dshift (FaceCtx.dshift Φ')
      rw [ih]; congr 1; simp only [Cof.dshift, Cof.dsubst_comp]; congr 1

theorem HasType.reflId {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {a : Tm d n} (hA : TyWf S Φ Γ A) (ha : HasType S Φ Γ a A) :
    HasType S Φ Γ (.reflId a) (.id A a a) := by
  have h0 : TmEq S Φ Γ (a.dshift.dsubst1 .zero) a (A.dshift.dsubst1 .zero) := by
    rw [Tm.dsubst1_dshift, Ty.dsubst1_dshift]; exact .refl ha
  have h1 : TmEq S Φ Γ (a.dshift.dsubst1 .one) a (A.dshift.dsubst1 .one) := by
    rw [Tm.dsubst1_dshift, Ty.dsubst1_dshift]; exact .refl ha
  have hplam : HasType S Φ Γ (.plam a.dshift) (.pathP A.dshift a a) :=
    .plam hA.dshift ha.dshift h0 h1
  have hconst : TmEq S (Cof.ctop.dshift :: Φ.dshift) Γ.dshift
      (.papp (Tm.plam a.dshift).dshift (.var 0)) a.dshift A.dshift := by
    change TmEq S _ _ (.papp (.plam (a.dshift.dsubst (DSub.lift DSub.shift))) (.var 0)) a.dshift A.dshift
    have ha_ds : HasType S (FaceCtx.dshift (Cof.ctop.dshift :: Φ.dshift)) Γ.dshift.dshift
        (a.dshift.dsubst (DSub.lift DSub.shift)) A.dshift.dshift := by
      rw [tm_dshift_lift_dshift]; exact ha.dshift.dshift.faceCons (Cof.ctop.dshift.dshift)
    have h0' : TmEq S (Cof.ctop.dshift :: Φ.dshift) Γ.dshift
        ((a.dshift.dsubst (DSub.lift DSub.shift)).dsubst1 .zero) a.dshift (A.dshift.dshift.dsubst1 .zero) := by
      rw [tm_dshift_lift_dshift, Tm.dsubst1_dshift, Ty.dsubst1_dshift]
      exact .refl (ha.dshift.faceCons _)
    have h1' : TmEq S (Cof.ctop.dshift :: Φ.dshift) Γ.dshift
        ((a.dshift.dsubst (DSub.lift DSub.shift)).dsubst1 .one) a.dshift (A.dshift.dshift.dsubst1 .one) := by
      rw [tm_dshift_lift_dshift, Tm.dsubst1_dshift, Ty.dsubst1_dshift]
      exact .refl (ha.dshift.faceCons _)
    have hbeta := TmEq.papp_plam (.var 0) (hA.dshift.dshift.faceCons _) ha_ds h0' h1'
    rw [tm_dshift_lift_dsubst1_var0, Ty.dsubst1_dshift] at hbeta
    exact hbeta
  exact .idIn hA ha ha hplam hconst

theorem TmEq.reflId_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {a a' : Tm d n} (hA : TyWf S Φ Γ A) (ha : HasType S Φ Γ a A)
    (heq : TmEq S Φ Γ a a' A) :
    TmEq S Φ Γ (.reflId a) (.reflId a') (.id A a a) := by
  have h0 : TmEq S Φ Γ (a.dshift.dsubst1 .zero) a (A.dshift.dsubst1 .zero) := by
    rw [Tm.dsubst1_dshift, Ty.dsubst1_dshift]; exact .refl ha
  have h1 : TmEq S Φ Γ (a.dshift.dsubst1 .one) a (A.dshift.dsubst1 .one) := by
    rw [Tm.dsubst1_dshift, Ty.dsubst1_dshift]; exact .refl ha
  have hplam : TmEq S Φ Γ (.plam a.dshift) (.plam a'.dshift) (.pathP A.dshift a a) :=
    .plam_cong hA.dshift heq.dshift h0 h1
  have hconst : TmEq S (Cof.ctop.dshift :: Φ.dshift) Γ.dshift
      (.papp (Tm.plam a.dshift).dshift (.var 0)) a.dshift A.dshift := by
    change TmEq S _ _ (.papp (.plam (a.dshift.dsubst (DSub.lift DSub.shift))) (.var 0)) a.dshift A.dshift
    have ha_ds : HasType S (FaceCtx.dshift (Cof.ctop.dshift :: Φ.dshift)) Γ.dshift.dshift
        (a.dshift.dsubst (DSub.lift DSub.shift)) A.dshift.dshift := by
      rw [tm_dshift_lift_dshift]; exact ha.dshift.dshift.faceCons _
    have h0' : TmEq S (Cof.ctop.dshift :: Φ.dshift) Γ.dshift
        ((a.dshift.dsubst (DSub.lift DSub.shift)).dsubst1 .zero) a.dshift (A.dshift.dshift.dsubst1 .zero) := by
      rw [tm_dshift_lift_dshift, Tm.dsubst1_dshift, Ty.dsubst1_dshift]
      exact .refl (ha.dshift.faceCons _)
    have h1' : TmEq S (Cof.ctop.dshift :: Φ.dshift) Γ.dshift
        ((a.dshift.dsubst (DSub.lift DSub.shift)).dsubst1 .one) a.dshift (A.dshift.dshift.dsubst1 .one) := by
      rw [tm_dshift_lift_dshift, Tm.dsubst1_dshift, Ty.dsubst1_dshift]
      exact .refl (ha.dshift.faceCons _)
    have hbeta := TmEq.papp_plam (.var 0) (hA.dshift.dshift.faceCons _) ha_ds h0' h1'
    rw [tm_dshift_lift_dsubst1_var0, Ty.dsubst1_dshift] at hbeta
    exact hbeta
  exact .idIn_cong hA ha ha (CofEq.refl _ _) hplam hconst

theorem idIn_cong_presup {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {a0 a1 p1 p2 : Tm d n} {φ1 φ2 : Cof d}
    (hA : TyWf S Φ Γ A) (h0 : HasType S Φ Γ a0 A) (h1 : HasType S Φ Γ a1 A)
    (hφ : CofEq Φ φ1 φ2)
    (hp : TmEq S Φ Γ p1 p2 (.pathP A.dshift a0 a1))
    (hp1 : HasType S Φ Γ p1 (.pathP A.dshift a0 a1))
    (hp2 : HasType S Φ Γ p2 (.pathP A.dshift a0 a1))
    (hc : TmEq S (φ1.dshift :: Φ.dshift) Γ.dshift (.papp p1.dshift (.var 0)) a0.dshift A.dshift) :
    HasType S Φ Γ (.idIn φ1 p1) (.id A a0 a1) ∧
    HasType S Φ Γ (.idIn φ2 p2) (.id A a0 a1) ∧
    TyWf S Φ Γ (.id A a0 a1) := by
  have hp_app : TmEq S (φ1.dshift :: Φ.dshift) Γ.dshift
      (.papp p1.dshift (.var 0)) (.papp p2.dshift (.var 0)) A.dshift := by
    have h := TmEq.papp_cong (hp.dshift.faceCons φ1.dshift) (.refl (.var 0))
    rw [ty_dshift_lift_dshift, Ty.dsubst1_dshift] at h; exact h
  have hc2 : TmEq S (φ2.dshift :: Φ.dshift) Γ.dshift (.papp p2.dshift (.var 0)) a0.dshift A.dshift :=
    (hp_app.sym.trans hc).faceCut (faceEntails_cons_of_cofEq hφ.dshift)
  exact ⟨.idIn hA h0 h1 hp1 hc, .idIn hA h0 h1 hp2 hc2, .id hA h0 h1⟩

theorem comIdReduct_hasType {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {a0 a1 : Tm (d + 1) n} {r r' : Dim d} {φ : Cof d}
    {u : Tm (d + 1) n} {b : Tm d n}
    (hA : TyWf S Φ.dshift Γ.dshift A)
    (h0 : HasType S Φ.dshift Γ.dshift a0 A)
    (h1 : HasType S Φ.dshift Γ.dshift a1 A)
    (hu : HasType S (φ.dshift :: Φ.dshift) Γ.dshift u (.id A a0 a1))
    (hb : HasType S Φ Γ b (.id (A.dsubst1 r) (a0.dsubst1 r) (a1.dsubst1 r)))
    (hcap : TmEq S (φ :: Φ) Γ (u.dsubst1 r) b (.id (A.dsubst1 r) (a0.dsubst1 r) (a1.dsubst1 r))) :
    HasType S Φ Γ (comIdReduct A a0 a1 r r' φ u b)
      (.id (A.dsubst1 r') (a0.dsubst1 r') (a1.dsubst1 r')) := by
  have hA_wk1 : TyWf S Φ.dshift.dshift Γ.dshift.dshift (A.dsubst DSub.wk1) := by
    have h := hA.dsubst DSub.wk1; rw [faceCtx_wk1_dshift, ctx_wk1_dshift] at h; exact h
  have h0_wk1 : HasType S Φ.dshift.dshift Γ.dshift.dshift (a0.dsubst DSub.wk1) (A.dsubst DSub.wk1) := by
    have h := h0.dsubst DSub.wk1; rw [faceCtx_wk1_dshift, ctx_wk1_dshift] at h; exact h
  have h1_wk1 : HasType S Φ.dshift.dshift Γ.dshift.dshift (a1.dsubst DSub.wk1) (A.dsubst DSub.wk1) := by
    have h := h1.dsubst DSub.wk1; rw [faceCtx_wk1_dshift, ctx_wk1_dshift] at h; exact h
  have hcut : FaceEntails (FaceCtx.dshift (φ.dshift :: Φ.dshift)) Φ.dshift.dshift :=
    (FaceEntails.tail Φ.dshift φ.dshift).lift
  have htube : HasType S (φ.dshift :: Φ.dshift) Γ.dshift
      (.coeId (A.dsubst DSub.wk1) (a0.dsubst DSub.wk1) (a1.dsubst DSub.wk1) (.var 0) r'.dshift u)
      (Ty.id (A.dsubst1 r') (a0.dsubst1 r') (a1.dsubst1 r')).dshift := by
    have h := HasType.coeId (r := .var 0) (r' := r'.dshift)
      (hA_wk1.faceCut hcut) (h0_wk1.faceCut hcut) (h1_wk1.faceCut hcut)
      (by rw [ty_wk1_dsubst1_var0, tm_wk1_dsubst1_var0, tm_wk1_dsubst1_var0]; exact hu)
    rw [ty_wk1_dsubst1_dshift, tm_wk1_dsubst1_dshift, tm_wk1_dsubst1_dshift] at h; exact h
  have hcap_coe : TmEq S (φ :: Φ) Γ
      ((Tm.coeId (A.dsubst DSub.wk1) (a0.dsubst DSub.wk1) (a1.dsubst DSub.wk1) (.var 0) r'.dshift u).dsubst1 r)
      (.coeId A a0 a1 r r' b) (.id (A.dsubst1 r') (a0.dsubst1 r') (a1.dsubst1 r')) := by
    have heq : (Tm.coeId (A.dsubst DSub.wk1) (a0.dsubst DSub.wk1) (a1.dsubst DSub.wk1) (.var 0) r'.dshift u).dsubst1 r =
        .coeId A a0 a1 r r' (u.dsubst1 r) := by
      simp only [Tm.dsubst1, Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, Tm.dsubst_comp, DSub.lift_single_wk1,
        Ty.dsubst_id, Tm.dsubst_id, Dim.dsubst1_dshift, Dim.subst_var]
      rfl
    rw [heq]
    have hcut' := (FaceEntails.tail Φ φ).lift
    exact .coeId_cong (.refl (hA.faceCut hcut')) (.refl (h0.faceCut hcut')) (.refl (h1.faceCut hcut'))
      (.refl r) (.refl r') hcap
  exact .fhcom rfl (.id (hA.dsubst1 r') (h0.dsubst1 r') (h1.dsubst1 r')) htube (.coeId hA h0 h1 hb) hcap_coe

theorem coeIdFhcomReduct_hasType {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {a0 a1 : Tm (d + 1) n} {r r' s s' : Dim d} {ψ : Cof d}
    {v : Tm (d + 1) n} {c : Tm d n}
    (hA : TyWf S Φ.dshift Γ.dshift A)
    (h0 : HasType S Φ.dshift Γ.dshift a0 A)
    (h1 : HasType S Φ.dshift Γ.dshift a1 A)
    (hv : HasType S (ψ.dshift :: Φ.dshift) Γ.dshift v
      (.id (A.dsubst1 r).dshift (a0.dsubst1 r).dshift (a1.dsubst1 r).dshift))
    (hc : HasType S Φ Γ c (.id (A.dsubst1 r) (a0.dsubst1 r) (a1.dsubst1 r)))
    (hcap : TmEq S (ψ :: Φ) Γ (v.dsubst1 s) c (.id (A.dsubst1 r) (a0.dsubst1 r) (a1.dsubst1 r))) :
    HasType S Φ Γ (coeIdFhcomReduct A a0 a1 r r' s s' ψ v c)
      (.id (A.dsubst1 r') (a0.dsubst1 r') (a1.dsubst1 r')) := by
  have hA_wk1 : TyWf S Φ.dshift.dshift Γ.dshift.dshift (A.dsubst DSub.wk1) := by
    have h := hA.dsubst DSub.wk1; rw [faceCtx_wk1_dshift, ctx_wk1_dshift] at h; exact h
  have h0_wk1 : HasType S Φ.dshift.dshift Γ.dshift.dshift (a0.dsubst DSub.wk1) (A.dsubst DSub.wk1) := by
    have h := h0.dsubst DSub.wk1; rw [faceCtx_wk1_dshift, ctx_wk1_dshift] at h; exact h
  have h1_wk1 : HasType S Φ.dshift.dshift Γ.dshift.dshift (a1.dsubst DSub.wk1) (A.dsubst DSub.wk1) := by
    have h := h1.dsubst DSub.wk1; rw [faceCtx_wk1_dshift, ctx_wk1_dshift] at h; exact h
  have hcut : FaceEntails (FaceCtx.dshift (ψ.dshift :: Φ.dshift)) Φ.dshift.dshift :=
    (FaceEntails.tail Φ.dshift ψ.dshift).lift
  have htube : HasType S (ψ.dshift :: Φ.dshift) Γ.dshift
      (.coeId (A.dsubst DSub.wk1) (a0.dsubst DSub.wk1) (a1.dsubst DSub.wk1) r.dshift r'.dshift v)
      (Ty.id (A.dsubst1 r') (a0.dsubst1 r') (a1.dsubst1 r')).dshift := by
    have h := HasType.coeId (r := r.dshift) (r' := r'.dshift)
      (hA_wk1.faceCut hcut) (h0_wk1.faceCut hcut) (h1_wk1.faceCut hcut)
      (by rw [ty_wk1_dsubst1_dshift, tm_wk1_dsubst1_dshift, tm_wk1_dsubst1_dshift]; exact hv)
    rw [ty_wk1_dsubst1_dshift, tm_wk1_dsubst1_dshift, tm_wk1_dsubst1_dshift] at h; exact h
  have hcap_coe : TmEq S (ψ :: Φ) Γ
      ((Tm.coeId (A.dsubst DSub.wk1) (a0.dsubst DSub.wk1) (a1.dsubst DSub.wk1) r.dshift r'.dshift v).dsubst1 s)
      (.coeId A a0 a1 r r' c) (.id (A.dsubst1 r') (a0.dsubst1 r') (a1.dsubst1 r')) := by
    have heq : (Tm.coeId (A.dsubst DSub.wk1) (a0.dsubst DSub.wk1) (a1.dsubst DSub.wk1) r.dshift r'.dshift v).dsubst1 s =
        .coeId A a0 a1 r r' (v.dsubst1 s) := by
      simp only [Tm.dsubst1, Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, Tm.dsubst_comp, DSub.lift_single_wk1,
        Ty.dsubst_id, Tm.dsubst_id, Dim.dsubst1_dshift]
    rw [heq]
    have hcut' := (FaceEntails.tail Φ ψ).lift
    exact .coeId_cong (.refl (hA.faceCut hcut')) (.refl (h0.faceCut hcut')) (.refl (h1.faceCut hcut'))
      (.refl r) (.refl r') hcap
  exact .fhcom rfl (.id (hA.dsubst1 r') (h0.dsubst1 r') (h1.dsubst1 r')) htube (.coeId hA h0 h1 hc) hcap_coe

theorem coeId_cong_presup {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A₁ A₂ : Ty (d + 1) n} {a0₁ a0₂ a1₁ a1₂ : Tm (d + 1) n}
    {r₁ r₂ r₁' r₂' : Dim d} {b₁ b₂ : Tm d n}
    (hA : TyEq S Φ.dshift Γ.dshift A₁ A₂)
    (hA1 : TyWf S Φ.dshift Γ.dshift A₁) (hA2 : TyWf S Φ.dshift Γ.dshift A₂)
    (h0eq : TmEq S Φ.dshift Γ.dshift a0₁ a0₂ A₁)
    (h01 : HasType S Φ.dshift Γ.dshift a0₁ A₁) (h02 : HasType S Φ.dshift Γ.dshift a0₂ A₁)
    (h1eq : TmEq S Φ.dshift Γ.dshift a1₁ a1₂ A₁)
    (h11 : HasType S Φ.dshift Γ.dshift a1₁ A₁) (h12 : HasType S Φ.dshift Γ.dshift a1₂ A₁)
    (hr : CofEntails Φ (.ceq r₁ r₂)) (hr' : CofEntails Φ (.ceq r₁' r₂'))
    (hb1 : HasType S Φ Γ b₁ (.id (A₁.dsubst1 r₁) (a0₁.dsubst1 r₁) (a1₁.dsubst1 r₁)))
    (hb2 : HasType S Φ Γ b₂ (.id (A₁.dsubst1 r₁) (a0₁.dsubst1 r₁) (a1₁.dsubst1 r₁))) :
    HasType S Φ Γ (.coeId A₁ a0₁ a1₁ r₁ r₁' b₁) (.id (A₁.dsubst1 r₁') (a0₁.dsubst1 r₁') (a1₁.dsubst1 r₁')) ∧
    HasType S Φ Γ (.coeId A₂ a0₂ a1₂ r₂ r₂' b₂) (.id (A₁.dsubst1 r₁') (a0₁.dsubst1 r₁') (a1₁.dsubst1 r₁')) ∧
    TyWf S Φ Γ (.id (A₁.dsubst1 r₁') (a0₁.dsubst1 r₁') (a1₁.dsubst1 r₁')) := by
  have hA12r : TyEq S Φ Γ (A₁.dsubst1 r₁) (A₂.dsubst1 r₂) :=
    .trans (hA1.dsubst1_cong hr) (hA.dsubst1 r₂)
  have hA12r' : TyEq S Φ Γ (A₁.dsubst1 r₁') (A₂.dsubst1 r₂') :=
    .trans (hA1.dsubst1_cong hr') (hA.dsubst1 r₂')
  have h0_12r : TmEq S Φ Γ (a0₁.dsubst1 r₁) (a0₂.dsubst1 r₂) (A₁.dsubst1 r₁) :=
    .trans (h01.dsubst1_cong hr) (.conv (h0eq.dsubst1 r₂) (hA1.dsubst1_cong hr).sym)
  have h1_12r : TmEq S Φ Γ (a1₁.dsubst1 r₁) (a1₂.dsubst1 r₂) (A₁.dsubst1 r₁) :=
    .trans (h11.dsubst1_cong hr) (.conv (h1eq.dsubst1 r₂) (hA1.dsubst1_cong hr).sym)
  have h0_12r' : TmEq S Φ Γ (a0₁.dsubst1 r₁') (a0₂.dsubst1 r₂') (A₁.dsubst1 r₁') :=
    .trans (h01.dsubst1_cong hr') (.conv (h0eq.dsubst1 r₂') (hA1.dsubst1_cong hr').sym)
  have h1_12r' : TmEq S Φ Γ (a1₁.dsubst1 r₁') (a1₂.dsubst1 r₂') (A₁.dsubst1 r₁') :=
    .trans (h11.dsubst1_cong hr') (.conv (h1eq.dsubst1 r₂') (hA1.dsubst1_cong hr').sym)
  have hIdr : TyEq S Φ Γ (.id (A₁.dsubst1 r₁) (a0₁.dsubst1 r₁) (a1₁.dsubst1 r₁))
      (.id (A₂.dsubst1 r₂) (a0₂.dsubst1 r₂) (a1₂.dsubst1 r₂)) :=
    .id hA12r h0_12r h1_12r
  have hIdr' : TyEq S Φ Γ (.id (A₁.dsubst1 r₁') (a0₁.dsubst1 r₁') (a1₁.dsubst1 r₁'))
      (.id (A₂.dsubst1 r₂') (a0₂.dsubst1 r₂') (a1₂.dsubst1 r₂')) :=
    .id hA12r' h0_12r' h1_12r'
  exact ⟨.coeId hA1 h01 h11 hb1,
    .conv (.coeId hA2 (.conv h02 hA) (.conv h12 hA) (.conv hb2 hIdr)) hIdr'.sym,
    .id (hA1.dsubst1 r₁') (h01.dsubst1 r₁') (h11.dsubst1 r₁')⟩

theorem coeIdIdInReduct_hasType {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {a0 a1 : Tm (d + 1) n} {r r' : Dim d} {φ : Cof d} {p : Tm d n}
    (hA : TyWf S Φ.dshift Γ.dshift A)
    (h0 : HasType S Φ.dshift Γ.dshift a0 A)
    (h1 : HasType S Φ.dshift Γ.dshift a1 A)
    (hp : HasType S Φ Γ p (.pathP (A.dsubst1 r).dshift (a0.dsubst1 r) (a1.dsubst1 r)))
    (hc : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift (.papp p.dshift (.var 0)) (a0.dsubst1 r).dshift (A.dsubst1 r).dshift) :
    HasType S Φ Γ (coeIdIdInReduct A a0 a1 r r' φ p)
      (.id (A.dsubst1 r') (a0.dsubst1 r') (a1.dsubst1 r')) := by
  let ψj : Cof (d + 1) := .cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one)
  let tube : Tm (d + 2) n :=
    .split (.ceq (.var 1) .zero) (a0.dsubst DSub.wk1) (.ceq (.var 1) .one) (a1.dsubst DSub.wk1)
  let cap : Tm (d + 1) n := .papp p.dshift (.var 0)
  let w : Tm (d + 1) n := .com (A.dsubst DSub.wk1) r.dshift r'.dshift ψj tube cap
  have hA_wk1 : TyWf S Φ.dshift.dshift Γ.dshift.dshift (A.dsubst DSub.wk1) := by
    have h := hA.dsubst DSub.wk1; rw [faceCtx_wk1_dshift, ctx_wk1_dshift] at h; exact h
  have h0_wk1 : HasType S Φ.dshift.dshift Γ.dshift.dshift (a0.dsubst DSub.wk1) (A.dsubst DSub.wk1) := by
    have h := h0.dsubst DSub.wk1; rw [faceCtx_wk1_dshift, ctx_wk1_dshift] at h; exact h
  have h1_wk1 : HasType S Φ.dshift.dshift Γ.dshift.dshift (a1.dsubst DSub.wk1) (A.dsubst DSub.wk1) := by
    have h := h1.dsubst DSub.wk1; rw [faceCtx_wk1_dshift, ctx_wk1_dshift] at h; exact h
  have hcut_ψ : FaceEntails (ψj.dshift :: Φ.dshift.dshift) Φ.dshift.dshift :=
    FaceEntails.tail Φ.dshift.dshift ψj.dshift
  have hcov_tube : CofEntails (ψj.dshift :: Φ.dshift.dshift) (.cor (.ceq (.var 1) .zero) (.ceq (.var 1) .one)) :=
    .head _ _
  have hov_tube : TmEq S (.ceq (.var 1) .zero :: .ceq (.var 1) .one :: ψj.dshift :: Φ.dshift.dshift) Γ.dshift.dshift
      (a0.dsubst DSub.wk1) (a1.dsubst DSub.wk1) (A.dsubst DSub.wk1) := by
    have h01 : CofEntails (.ceq (.var 1) .zero :: .ceq (.var 1) .one :: ψj.dshift :: Φ.dshift.dshift) .cbot :=
      CofEntails.trans (.symm (.head _ _)) (.hyp (.tail _ (.head _)))
    exact .absurd h01 ((h0_wk1.faceCut hcut_ψ).faceCons _ |>.faceCons _)
      ((h1_wk1.faceCut hcut_ψ).faceCons _ |>.faceCons _)
  have htube : HasType S (ψj.dshift :: Φ.dshift.dshift) Γ.dshift.dshift tube (A.dsubst DSub.wk1) :=
    .split hcov_tube (hA_wk1.faceCut hcut_ψ)
      ((h0_wk1.faceCut hcut_ψ).faceCons _) ((h1_wk1.faceCut hcut_ψ).faceCons _) hov_tube
  have hp_ds : HasType S Φ.dshift Γ.dshift p.dshift
      (.pathP (A.dsubst1 r).dshift.dshift (a0.dsubst1 r).dshift (a1.dsubst1 r).dshift) := by
    have h := hp.dshift
    change HasType S Φ.dshift Γ.dshift p.dshift
      (.pathP ((A.dsubst1 r).dshift.dsubst (DSub.lift DSub.shift)) (a0.dsubst1 r).dshift (a1.dsubst1 r).dshift) at h
    rw [ty_dshift_lift_dshift] at h; exact h
  have hcap_ty : HasType S Φ.dshift Γ.dshift cap ((A.dsubst DSub.wk1).dsubst1 r.dshift) := by
    rw [ty_wk1_dsubst1_dshift]
    have h := HasType.papp hp_ds (.var 0); rw [Ty.dsubst1_dshift] at h; exact h
  have hcap_eq : TmEq S (ψj :: Φ.dshift) Γ.dshift (tube.dsubst1 r.dshift) cap ((A.dsubst DSub.wk1).dsubst1 r.dshift) := by
    rw [ty_wk1_dsubst1_dshift]
    have ht_sub : tube.dsubst1 r.dshift =
        .split (.ceq (.var 0) .zero) (a0.dsubst1 r).dshift (.ceq (.var 0) .one) (a1.dsubst1 r).dshift := by
      change Tm.split (.ceq (.var 0) .zero) ((a0.dsubst DSub.wk1).dsubst1 r.dshift)
        (.ceq (.var 0) .one) ((a1.dsubst DSub.wk1).dsubst1 r.dshift) = _
      rw [tm_wk1_dsubst1_dshift, tm_wk1_dsubst1_dshift]
    rw [ht_sub]
    have hA_r := (hA.dsubst1 r).dshift.faceCons ψj
    have h0_r := (h0.dsubst1 r).dshift.faceCons ψj
    have h1_r := (h1.dsubst1 r).dshift.faceCons ψj
    have hov_r : TmEq S (.ceq (.var 0) .zero :: .ceq (.var 0) .one :: ψj :: Φ.dshift) Γ.dshift
        (a0.dsubst1 r).dshift (a1.dsubst1 r).dshift (A.dsubst1 r).dshift := by
      have hbot : CofEntails (.ceq (.var 0) .zero :: .ceq (.var 0) .one :: ψj :: Φ.dshift) .cbot :=
        CofEntails.trans (.symm (.head _ _)) (.hyp (.tail _ (.head _)))
      exact .absurd hbot (h0_r.faceCons _ |>.faceCons _) (h1_r.faceCons _ |>.faceCons _)
    have hspl : HasType S (ψj :: Φ.dshift) Γ.dshift
        (.split (.ceq (.var 0) .zero) (a0.dsubst1 r).dshift (.ceq (.var 0) .one) (a1.dsubst1 r).dshift)
        (A.dsubst1 r).dshift :=
      .split (.head _ _) hA_r (h0_r.faceCons _) (h1_r.faceCons _) hov_r
    have hcap_ψ : HasType S (ψj :: Φ.dshift) Γ.dshift cap (A.dsubst1 r).dshift := by
      have h := hcap_ty.faceCons ψj; rw [ty_wk1_dsubst1_dshift] at h; exact h
    refine .split (.head _ _) hspl hcap_ψ ?_ ?_
    · have hl := TmEq.split_l (.head _ _) (hA_r.faceCons _) ((h0_r.faceCons _).faceCons _)
        ((h1_r.faceCons _).faceCons _) (hov_r.faceWeaken fun _ hm => by
          cases hm with | head => exact .head _ | tail _ h2 =>
          cases h2 with | head => exact .tail _ (.head _) | tail _ h3 => exact .tail _ (.tail _ (.tail _ h3)))
      have hp0 : TmEq S (.ceq (.var 0) .zero :: ψj :: Φ.dshift) Γ.dshift
          (.papp p.dshift (.var 0)) (.papp p.dshift .zero) (A.dsubst1 r).dshift := by
        have h : TmEq S (.ceq (.var 0) .zero :: ψj :: Φ.dshift) Γ.dshift
            (.papp p.dshift (.var 0)) (.papp p.dshift .zero) ((A.dsubst1 r).dshift.dshift.dsubst1 (.var 0)) :=
          TmEq.papp_cong (.refl ((hp_ds.faceCons ψj).faceCons _)) (.head _ _)
        rw [Ty.dsubst1_dshift] at h; exact h
      have hpe : TmEq S (.ceq (.var 0) .zero :: ψj :: Φ.dshift) Γ.dshift
          (.papp p.dshift .zero) (a0.dsubst1 r).dshift (A.dsubst1 r).dshift := by
        have h := TmEq.papp_zero ((hp_ds.faceCons ψj).faceCons (.ceq (.var 0) .zero))
        rw [Ty.dsubst1_dshift] at h; exact h
      exact hl.trans (hp0.trans hpe).sym
    · have hr' := TmEq.split_r (.head _ _) (hA_r.faceCons _) ((h0_r.faceCons _).faceCons _)
        ((h1_r.faceCons _).faceCons _) (hov_r.faceWeaken fun _ hm => by
          cases hm with | head => exact .head _ | tail _ h2 =>
          cases h2 with | head => exact .tail _ (.head _) | tail _ h3 => exact .tail _ (.tail _ (.tail _ h3)))
      have hp1 : TmEq S (.ceq (.var 0) .one :: ψj :: Φ.dshift) Γ.dshift
          (.papp p.dshift (.var 0)) (.papp p.dshift .one) (A.dsubst1 r).dshift := by
        have h : TmEq S (.ceq (.var 0) .one :: ψj :: Φ.dshift) Γ.dshift
            (.papp p.dshift (.var 0)) (.papp p.dshift .one) ((A.dsubst1 r).dshift.dshift.dsubst1 (.var 0)) :=
          TmEq.papp_cong (.refl ((hp_ds.faceCons ψj).faceCons _)) (.head _ _)
        rw [Ty.dsubst1_dshift] at h; exact h
      have hpe : TmEq S (.ceq (.var 0) .one :: ψj :: Φ.dshift) Γ.dshift
          (.papp p.dshift .one) (a1.dsubst1 r).dshift (A.dsubst1 r).dshift := by
        have h := TmEq.papp_one ((hp_ds.faceCons ψj).faceCons (.ceq (.var 0) .one))
        rw [Ty.dsubst1_dshift] at h; exact h
      exact hr'.trans (hp1.trans hpe).sym
  have hw : HasType S Φ.dshift Γ.dshift w (A.dsubst1 r').dshift := by
    have h := HasType.com (r' := r'.dshift) hA_wk1 htube hcap_ty hcap_eq
    rw [ty_wk1_dsubst1_dshift] at h; exact h
  have hw_dsubst1 : ∀ s : Dim d,
      w.dsubst1 s = .com A r r' (.cor (.ceq s .zero) (.ceq s .one))
        (.split (.ceq s.dshift .zero) a0 (.ceq s.dshift .one) a1) (.papp p s) := fun s => by
    have h1v : Dim.subst (DSub.lift (DSub.single s)) (.var 1) = s.dshift := by
      change DSub.lift (DSub.single s) (Fin.succ 0) = s.dshift
      simp only [DSub.lift, Fin.cases_succ, DSub.single, Fin.cases_zero]
    simp only [w, ψj, tube, cap, Tm.dsubst1, Tm.dsubst, Ty.dsubst_comp, Tm.dsubst_comp,
      DSub.lift_single_wk1, Ty.dsubst_id, Tm.dsubst_id, Cof.dsubst,
      dim_subst_single_dshift, h1v, Tm.dshift, DSub.single_shift]
    rfl
  have hsub_tube : ∀ s : Dim d,
      HasType S (Cof.dshift (.cor (.ceq s .zero) (.ceq s .one)) :: Φ.dshift) Γ.dshift
        (.split (.ceq s.dshift .zero) a0 (.ceq s.dshift .one) a1) A := fun s => by
    have h := htube.dsubst (DSub.lift (DSub.single s))
    rw [faceCtx_dsubst_cons, Cof.dsubst_dshift, FaceCtx.dshift_dsubst, faceCtx_dsubst1_dshift,
      ctx_dshift2_lift_single] at h
    have hA_s : (A.dsubst DSub.wk1).dsubst (DSub.lift (DSub.single s)) = A := by
      rw [Ty.dsubst_comp, DSub.lift_single_wk1, Ty.dsubst_id]
    rw [hA_s] at h
    have h1v : DSub.lift (DSub.single s) (1 : Fin (d + 2)) = s.dshift := by
      change DSub.lift (DSub.single s) (Fin.succ 0) = s.dshift
      simp only [DSub.lift, Fin.cases_succ, DSub.single, Fin.cases_zero]
    have ht_eq : tube.dsubst (DSub.lift (DSub.single s)) =
        .split (.ceq s.dshift .zero) a0 (.ceq s.dshift .one) a1 := by
      simp only [tube, Tm.dsubst, Cof.dsubst, Dim.subst, h1v, Tm.dsubst_comp, DSub.lift_single_wk1, Tm.dsubst_id]
    have hψ_eq : ψj.dsubst (DSub.single s) = .cor (.ceq s .zero) (.ceq s .one) := by
      simp only [ψj, Cof.dsubst, Dim.subst, DSub.single, Fin.cases_zero]
    rw [ht_eq, hψ_eq] at h; exact h
  have hsub_cap : ∀ s : Dim d,
      HasType S Φ Γ (.papp p s) (A.dsubst1 r) := fun s => by
    have h := HasType.papp hp s; rw [Ty.dsubst1_dshift] at h; exact h
  have hsub_compat : ∀ s : Dim d,
      TmEq S (.cor (.ceq s .zero) (.ceq s .one) :: Φ) Γ
        ((Tm.split (.ceq s.dshift .zero) a0 (.ceq s.dshift .one) a1).dsubst1 r) (.papp p s) (A.dsubst1 r) := fun s => by
    have h := hcap_eq.dsubst (DSub.single s)
    rw [faceCtx_dsubst_cons, faceCtx_dsubst1_dshift] at h
    simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id,
      ty_wk1_dsubst1_dshift, Ty.dsubst1_dshift] at h
    have ht_eq : (tube.dsubst1 r.dshift).dsubst (DSub.single s) =
        (Tm.split (.ceq s.dshift .zero) a0 (.ceq s.dshift .one) a1).dsubst1 r := by
      have h1v : DSub.lift (DSub.single s) (1 : Fin (d + 2)) = s.dshift := by
        change DSub.lift (DSub.single s) (Fin.succ 0) = s.dshift
        simp only [DSub.lift, Fin.cases_succ, DSub.single, Fin.cases_zero]
      rw [Tm.dsubst1_dsubst, dim_subst_single_dshift]
      simp only [tube, Tm.dsubst, Cof.dsubst, Dim.subst, h1v, Tm.dsubst_comp, DSub.lift_single_wk1, Tm.dsubst_id]
    have hc_eq : cap.dsubst (DSub.single s) = .papp p s := by
      simp only [cap, Tm.dsubst, Tm.dshift, Tm.dsubst_comp, DSub.single_shift, Tm.dsubst_id,
        Dim.subst, DSub.single, Fin.cases_zero]
    rw [ht_eq, hc_eq] at h
    simpa only [ψj, Cof.dsubst, Dim.subst, DSub.single, Fin.cases_zero] using h
  have hw0 : TmEq S Φ Γ (w.dsubst1 .zero) (a0.dsubst1 r') ((A.dsubst1 r').dshift.dsubst1 .zero) := by
    rw [Ty.dsubst1_dshift, hw_dsubst1 .zero]
    have hcom := TmEq.com_face (r' := r') (.or_l (.refl .zero)) hA (hsub_tube .zero) (hsub_cap .zero) (hsub_compat .zero)
    have hspl : TmEq S Φ Γ
        ((Tm.split (.ceq (Dim.zero (d := d)).dshift .zero) a0 (.ceq (Dim.zero (d := d)).dshift .one) a1).dsubst1 r')
        (a0.dsubst1 r') (A.dsubst1 r') := by
      have hov0 : TmEq S (.ceq .zero .zero :: .ceq .zero .one :: Φ) Γ (a0.dsubst1 r') (a1.dsubst1 r') (A.dsubst1 r') :=
        .absurd (.hyp (.tail _ (.head _))) ((h0.dsubst1 r').faceCons _ |>.faceCons _)
          ((h1.dsubst1 r').faceCons _ |>.faceCons _)
      exact .split_l (.refl .zero) (hA.dsubst1 r') ((h0.dsubst1 r').faceCons _) ((h1.dsubst1 r').faceCons _) hov0
    exact hcom.trans hspl
  have hw1 : TmEq S Φ Γ (w.dsubst1 .one) (a1.dsubst1 r') ((A.dsubst1 r').dshift.dsubst1 .one) := by
    rw [Ty.dsubst1_dshift, hw_dsubst1 .one]
    have hcom := TmEq.com_face (r' := r') (.or_r (.refl .one)) hA (hsub_tube .one) (hsub_cap .one) (hsub_compat .one)
    have hspl : TmEq S Φ Γ
        ((Tm.split (.ceq (Dim.one (d := d)).dshift .zero) a0 (.ceq (Dim.one (d := d)).dshift .one) a1).dsubst1 r')
        (a1.dsubst1 r') (A.dsubst1 r') := by
      have hov1 : TmEq S (.ceq .one .zero :: .ceq .one .one :: Φ) Γ (a0.dsubst1 r') (a1.dsubst1 r') (A.dsubst1 r') :=
        .absurd (.symm (.head _ _)) ((h0.dsubst1 r').faceCons _ |>.faceCons _)
          ((h1.dsubst1 r').faceCons _ |>.faceCons _)
      exact .split_r (.refl .one) (hA.dsubst1 r') ((h0.dsubst1 r').faceCons _) ((h1.dsubst1 r').faceCons _) hov1
    exact hcom.trans hspl
  have hplam : HasType S Φ Γ (.plam w) (.pathP (A.dsubst1 r').dshift (a0.dsubst1 r') (a1.dsubst1 r')) :=
    .plam (hA.dsubst1 r').dshift hw hw0 hw1
  have hconst : TmEq S ((Cof.cand (.ceq r r') φ).dshift :: Φ.dshift) Γ.dshift
      (.papp (Tm.plam w).dshift (.var 0)) (a0.dsubst1 r').dshift (A.dsubst1 r').dshift := by
    let Ψ := (Cof.cand (.ceq r r') φ).dshift :: Φ.dshift
    have hrr' : CofEntails Ψ (.ceq r.dshift r'.dshift) :=
      .and_elim (.head _ _) (.hyp (.tail _ (.head _)))
    have hφ_ds : CofEntails Ψ φ.dshift :=
      .and_elim (.head _ _) (.head _ _)
    have hcut_φ : FaceEntails Ψ (φ.dshift :: Φ.dshift) := fun χ hm => by
      cases hm with
      | head => exact hφ_ds
      | tail _ ht => exact .hyp (.tail _ ht)
    have hcut_Φ : FaceEntails Ψ Φ.dshift := FaceEntails.tail Φ.dshift _
    have hbeta : TmEq S Ψ Γ.dshift (.papp (Tm.plam w).dshift (.var 0)) w (A.dsubst1 r').dshift := by
      have h := TmEq.papp_plam (.var 0) (hA.dsubst1 r').dshift.dshift
        (by
          have hw' := hw.dsubst (DSub.lift DSub.shift)
          rw [FaceCtx.dshift_dsubst, ctx_dshift_lift_dshift, ty_dshift_lift_dshift] at hw'; exact hw')
        (by
          have h0' := hw0.dshift
          rw [tm_dshift_lift_dsubst1_zero, Ty.dsubst1_dshift] at h0'
          simpa only [Ty.dsubst1_dshift] using h0')
        (by
          have h1' := hw1.dshift
          rw [tm_dshift_lift_dsubst1_one, Ty.dsubst1_dshift] at h1'
          simpa only [Ty.dsubst1_dshift] using h1')
      rw [tm_dshift_lift_dsubst1_var0, Ty.dsubst1_dshift] at h
      exact h.faceCut hcut_Φ
    have hcom_r : TmEq S Ψ Γ.dshift w cap (A.dsubst1 r').dshift := by
      have h := TmEq.com_refl hrr' (hA_wk1.faceCut hcut_Φ.lift) (htube.faceCut hcut_Φ.lift.cons)
        (hcap_ty.faceCut hcut_Φ) (hcap_eq.faceCut hcut_Φ.cons)
      rw [ty_wk1_dsubst1_dshift] at h; exact h
    have hA_rr' : TyEq S Ψ Γ.dshift (A.dsubst1 r).dshift (A.dsubst1 r').dshift := by
      have h := (hA_wk1.faceCut hcut_Φ.lift).dsubst1_cong hrr'
      rw [ty_wk1_dsubst1_dshift, ty_wk1_dsubst1_dshift] at h; exact h
    have hc_Ψ : TmEq S Ψ Γ.dshift cap (a0.dsubst1 r).dshift (A.dsubst1 r').dshift :=
      .conv (hc.faceCut hcut_φ) hA_rr'
    have h0_rr' : TmEq S Ψ Γ.dshift (a0.dsubst1 r).dshift (a0.dsubst1 r').dshift (A.dsubst1 r').dshift := by
      have h := (h0_wk1.faceCut hcut_Φ.lift).dsubst1_cong hrr'
      rw [tm_wk1_dsubst1_dshift, tm_wk1_dsubst1_dshift, ty_wk1_dsubst1_dshift] at h
      exact .conv h hA_rr'
    exact hbeta.trans (hcom_r.trans (hc_Ψ.trans h0_rr'))
  exact .idIn (hA.dsubst1 r') (h0.dsubst1 r') (h1.dsubst1 r') hplam hconst

theorem idRecFhcomReduct_hasType {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {a0 a1 : Tm d n} {C : Ty d (n + 2)} {dTerm : Tm d n}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {a : Tm d n}
    (hA : TyWf S Φ Γ A)
    (h0 : HasType S Φ Γ a0 A)
    (h1 : HasType S Φ Γ a1 A)
    (hC : TyWf S Φ (.snoc (.snoc Γ A) (.id A.tshift a0.tshift (.var 0))) C)
    (hd : HasType S Φ Γ dTerm (C.tsubst2 a0 (.reflId a0)))
    (ht : HasType S (φ.dshift :: Φ.dshift) Γ.dshift t (.id A.dshift a0.dshift a1.dshift))
    (ha : HasType S Φ Γ a (.id A a0 a1))
    (hcap : TmEq S (φ :: Φ) Γ (t.dsubst1 r) a (.id A a0 a1)) :
    HasType S Φ Γ (idRecFhcomReduct A a0 a1 C dTerm r r' φ t a)
      (C.tsubst2 a1 (.fhcom (.id A a0 a1) r r' φ t a)) := by
  have hΓ := hA.ctxWf
  let fill := fhcomFill (.id A a0 a1) r φ t a
  let C_line := C.dshift.tsubst2 a1.dshift fill
  let tube := Tm.idRec A.dshift a0.dshift C.dshift dTerm.dshift t
  let cap := Tm.idRec A a0 C dTerm a
  have ht_wk1 : HasType S (φ.dshift.dshift :: Φ.dshift.dshift) Γ.dshift.dshift
      (t.dsubst DSub.wk1) (.id A.dshift.dshift a0.dshift.dshift a1.dshift.dshift) := by
    have h := ht.dsubst DSub.wk1
    rw [faceCtx_wk1_dshift_cons, ctx_wk1_dshift, Ty.dsubst, ty_wk1_dshift,
      tm_wk1_dshift, tm_wk1_dshift] at h; exact h
  have ha_ds : HasType S Φ.dshift Γ.dshift a.dshift (.id A.dshift a0.dshift a1.dshift) := ha.dshift
  have hcap_wk1 : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift
      ((t.dsubst DSub.wk1).dsubst1 r.dshift) a.dshift (.id A.dshift a0.dshift a1.dshift) := by
    rw [tm_single_dshift_wk1]; exact hcap.dshift
  have hfill : HasType S Φ.dshift Γ.dshift fill (.id A.dshift a0.dshift a1.dshift) :=
    .fhcom rfl (.id hA.dshift h0.dshift h1.dshift) ht_wk1 ha_ds hcap_wk1
  have hC_ds : TyWf S Φ.dshift (.snoc (.snoc Γ.dshift A.dshift) (.id A.dshift.tshift a0.dshift.tshift (.var 0))) C.dshift := by
    have h := hC.dshift
    change TyWf S Φ.dshift (.snoc (.snoc Γ.dshift A.dshift) (.id A.tshift.dshift a0.tshift.dshift (.var 0))) C.dshift at h
    rw [← ty_dshift_tshift, tm_dshift_tshift] at h; exact h
  have hC_line : TyWf S Φ.dshift Γ.dshift C_line :=
    hC_ds.tsubst2 hΓ.dshift h1.dshift (by rw [ty_id_motive_tsubst1]; exact hfill)
  have hC_line_dsubst1 : ∀ s : Dim d, C_line.dsubst1 s = C.tsubst2 a1 (.fhcom (.id A a0 a1) r s φ t a) := by
    intro s
    simp only [C_line, fill, Ty.dsubst1, Ty.tsubst2_dsubst, Ty.dshift, Tm.dshift,
      Ty.dsubst_comp, Tm.dsubst_comp, DSub.single_shift, Ty.dsubst_id, Tm.dsubst_id]
    rw [← Tm.dsubst1, fhcomFill_dsubst1]
  have hfill_face : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift fill t (.id A.dshift a0.dshift a1.dshift) := by
    have hcut : FaceEntails (φ.dshift.dshift :: FaceCtx.dshift (φ.dshift :: Φ.dshift)) (φ.dshift.dshift :: Φ.dshift.dshift) :=
      (FaceEntails.tail Φ.dshift φ.dshift).lift.cons
    have h := TmEq.fhcom_face (A := .id A.dshift a0.dshift a1.dshift) (r' := .var 0) rfl
      (.head Φ.dshift φ.dshift) (.id (hA.dshift.faceCons _) (h0.dshift.faceCons _) (h1.dshift.faceCons _))
      (ht_wk1.faceCut hcut) (ha_ds.faceCons _) (hcap_wk1.faceCons _)
    rw [tm_single_var0_wk1] at h; exact h
  have hfill_refl : TmEq S Φ Γ (.fhcom (.id A a0 a1) r r φ t a) a (.id A a0 a1) :=
    .fhcom_refl rfl (.refl r) (.id hA h0 h1) ht ha hcap
  have hd_ds : HasType S Φ.dshift Γ.dshift dTerm.dshift (C.dshift.tsubst2 a0.dshift (.reflId a0.dshift)) := by
    have h := hd.dshift
    rw [Ty.dshift, Ty.tsubst2_dsubst, Tm.reflId_dsubst] at h; exact h
  have htube0 : HasType S (φ.dshift :: Φ.dshift) Γ.dshift tube (C.dshift.tsubst2 a1.dshift t) :=
    .idRec (hA.dshift.faceCons _) (h0.dshift.faceCons _) (hC_ds.faceCons _) (hd_ds.faceCons _) ht
  have htube : HasType S (φ.dshift :: Φ.dshift) Γ.dshift tube C_line :=
    .conv htube0 (TyEq.tsubst2_cong (hΓ.dshift.faceCons _) (hC_ds.faceCons _) (h1.dshift.faceCons _)
      (by rw [ty_id_motive_tsubst1]; exact ht) (.refl (h1.dshift.faceCons _))
      (by rw [ty_id_motive_tsubst1]; exact hfill_face.sym))
  have hcap_id : HasType S Φ Γ cap (C_line.dsubst1 r) := by
    rw [hC_line_dsubst1 r]
    exact .conv (.idRec hA h0 hC hd ha)
      (TyEq.tsubst2_cong hΓ hC h1 (by rw [ty_id_motive_tsubst1]; exact ha)
        (.refl h1) (by rw [ty_id_motive_tsubst1]; exact hfill_refl.sym))
  have htube_r : tube.dsubst1 r = .idRec A a0 C dTerm (t.dsubst1 r) := by
    simp only [tube, Tm.dsubst1, Tm.dsubst, Ty.dshift, Tm.dshift, Ty.dsubst_comp,
      Tm.dsubst_comp, DSub.single_shift, Ty.dsubst_id, Tm.dsubst_id]
  have hcompat : TmEq S (φ :: Φ) Γ (tube.dsubst1 r) cap (C_line.dsubst1 r) := by
    rw [htube_r, hC_line_dsubst1 r]
    have h1eq : TmEq S (φ :: Φ) Γ (.idRec A a0 C dTerm (t.dsubst1 r))
        (.idRec A a0 C dTerm a) (C.tsubst2 a1 (t.dsubst1 r)) :=
      .idRec_cong (hA.faceCons _) (.refl (hA.faceCons _)) (h0.faceCons _) (.refl (h0.faceCons _))
        (hC.faceCons _) (.refl (hC.faceCons _)) (.refl (hd.faceCons _)) hcap
    have htr : HasType S (φ :: Φ) Γ (t.dsubst1 r) (.id A a0 a1) := by
      have h := ht.dsubst (DSub.single r)
      change HasType S ((φ.dshift.dsubst1 r) :: (Φ.dshift.dsubst (DSub.single r))) _ _ _ at h
      rw [Cof.dsubst1_dshift, faceCtx_dsubst1_dshift] at h
      simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id, Ty.dsubst,
        Ty.dsubst1_dshift, Tm.dsubst1_dshift] at h
      exact h
    have hty1 : TyEq S (φ :: Φ) Γ (C.tsubst2 a1 (t.dsubst1 r)) (C.tsubst2 a1 a) :=
      TyEq.tsubst2_cong (hΓ.faceCons _) (hC.faceCons _) (h1.faceCons _)
        (by rw [ty_id_motive_tsubst1]; exact htr) (.refl (h1.faceCons _))
        (by rw [ty_id_motive_tsubst1]; exact hcap)
    have hty2 : TyEq S (φ :: Φ) Γ (C.tsubst2 a1 a) (C.tsubst2 a1 (.fhcom (.id A a0 a1) r r φ t a)) :=
      TyEq.tsubst2_cong (hΓ.faceCons _) (hC.faceCons _) (h1.faceCons _)
        (by rw [ty_id_motive_tsubst1]; exact ha.faceCons _) (.refl (h1.faceCons _))
        (by rw [ty_id_motive_tsubst1]; exact hfill_refl.sym.faceCons _)
    exact .conv h1eq (.trans hty1 hty2)
  have hres := HasType.com (r' := r') hC_line htube hcap_id hcompat
  rw [hC_line_dsubst1 r'] at hres
  exact hres

theorem idRec_cong_presup {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A A' : Ty d n} {a0 a0' a1 : Tm d n} {C C' : Ty d (n + 2)} {dTerm dTerm' e e' : Tm d n}
    (hA1 : TyWf S Φ Γ A) (hA2 : TyWf S Φ Γ A') (hAeq : TyEq S Φ Γ A A')
    (h01 : HasType S Φ Γ a0 A) (h02 : HasType S Φ Γ a0' A) (h0eq : TmEq S Φ Γ a0 a0' A)
    (h1 : HasType S Φ Γ a1 A)
    (hC1 : TyWf S Φ (.snoc (.snoc Γ A) (.id A.tshift a0.tshift (.var 0))) C)
    (hC2 : TyWf S Φ (.snoc (.snoc Γ A) (.id A.tshift a0.tshift (.var 0))) C')
    (hCeq : TyEq S Φ (.snoc (.snoc Γ A) (.id A.tshift a0.tshift (.var 0))) C C')
    (hd1 : HasType S Φ Γ dTerm (C.tsubst2 a0 (.reflId a0)))
    (hd2 : HasType S Φ Γ dTerm' (C.tsubst2 a0 (.reflId a0)))
    (he1 : HasType S Φ Γ e (.id A a0 a1)) (he2 : HasType S Φ Γ e' (.id A a0 a1))
    (heq : TmEq S Φ Γ e e' (.id A a0 a1)) :
    HasType S Φ Γ (.idRec A a0 C dTerm e) (C.tsubst2 a1 e) ∧
    HasType S Φ Γ (.idRec A' a0' C' dTerm' e') (C.tsubst2 a1 e) ∧
    TyWf S Φ Γ (C.tsubst2 a1 e) := by
  have hΓ := hA1.ctxWf
  have h02' : HasType S Φ Γ a0' A' := .conv h02 hAeq
  have h1' : HasType S Φ Γ a1 A' := .conv h1 hAeq
  have hΓ2_1 : CtxWf S Φ (.snoc Γ A') := .snoc hΓ hA2
  have hId2 : TyWf S Φ (.snoc Γ A') (.id A'.tshift a0'.tshift (.var 0)) :=
    .id (hA2.tshift hΓ hA2) (h02'.tshift hΓ hA2) (.var hΓ2_1 0)
  have hΓ2 : CtxWf S Φ (.snoc (.snoc Γ A') (.id A'.tshift a0'.tshift (.var 0))) := .snoc hΓ2_1 hId2
  have hCtxEq : CtxEq S Φ
      (.snoc (.snoc Γ A') (.id A'.tshift a0'.tshift (.var 0)))
      (.snoc (.snoc Γ A) (.id A.tshift a0.tshift (.var 0))) := by
    have hA_sh : TyEq S Φ (.snoc Γ A') A'.tshift A.tshift := hAeq.sym.tshift hΓ hA2
    have h0_sh : TmEq S Φ (.snoc Γ A') a0'.tshift a0.tshift A'.tshift :=
      (TmEq.conv h0eq.sym hAeq).tshift hΓ hA2
    have hv_sh : TmEq S Φ (.snoc Γ A') (.var 0) (.var 0) A'.tshift := .refl (.var hΓ2_1 0)
    exact .snoc (.snoc (CtxEq.refl hΓ) hAeq.sym) (.id hA_sh h0_sh hv_sh)
  have hC2' : TyWf S Φ (.snoc (.snoc Γ A') (.id A'.tshift a0'.tshift (.var 0))) C' :=
    hC2.ctxConv hΓ2 hCtxEq
  have hRefl_eq : TmEq S Φ Γ (.reflId a0) (.reflId a0') (.id A a0 a0) :=
    TmEq.reflId_cong hA1 h01 h0eq
  have hCd1 : TyEq S Φ Γ (C.tsubst2 a0 (.reflId a0)) (C.tsubst2 a0' (.reflId a0')) :=
    TyEq.tsubst2_cong hΓ hC1 h01 (by rw [ty_id_motive_tsubst1]; exact HasType.reflId hA1 h01)
      h0eq (by rw [ty_id_motive_tsubst1]; exact hRefl_eq)
  have hRefl2_in_A : HasType S Φ Γ (.reflId a0') (.id A a0 a0') :=
    .conv (HasType.reflId hA1 h02) (.id (.refl hA1) h0eq.sym (.refl h02))
  have hCd2 : TyEq S Φ Γ (C.tsubst2 a0' (.reflId a0')) (C'.tsubst2 a0' (.reflId a0')) :=
    hCeq.tsubst hΓ (SubValid.pair2 hΓ h02 (by rw [ty_id_motive_tsubst1]; exact hRefl2_in_A))
  have hd2' : HasType S Φ Γ dTerm' (C'.tsubst2 a0' (.reflId a0')) :=
    .conv hd2 (.trans hCd1 hCd2)
  have he2' : HasType S Φ Γ e' (.id A' a0' a1) :=
    .conv he2 (.id hAeq h0eq (.refl h1))
  have hTy : TyEq S Φ Γ (C'.tsubst2 a1 e') (C.tsubst2 a1 e) :=
    .trans (hCeq.sym.tsubst hΓ (SubValid.pair2 hΓ h1 (by rw [ty_id_motive_tsubst1]; exact he2)))
      (TyEq.tsubst2_cong hΓ hC1 h1 (by rw [ty_id_motive_tsubst1]; exact he2)
        (.refl h1) (by rw [ty_id_motive_tsubst1]; exact heq.sym))
  exact ⟨.idRec hA1 h01 hC1 hd1 he1,
    .conv (.idRec hA2 h02' hC2' hd2' he2') hTy,
    hC1.tsubst2 hΓ h1 (by rw [ty_id_motive_tsubst1]; exact he1)⟩

theorem idRecIdInReduct_hasType {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {a0 a1 : Tm d n} {C : Ty d (n + 2)} {dTerm p : Tm d n} {φ : Cof d}
    (hA : TyWf S Φ Γ A)
    (h0 : HasType S Φ Γ a0 A)
    (_h1 : HasType S Φ Γ a1 A)
    (hC : TyWf S Φ (.snoc (.snoc Γ A) (.id A.tshift a0.tshift (.var 0))) C)
    (hd : HasType S Φ Γ dTerm (C.tsubst2 a0 (.reflId a0)))
    (hp : HasType S Φ Γ p (.pathP A.dshift a0 a1))
    (hc : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift (.papp p.dshift (.var 0)) a0.dshift A.dshift) :
    HasType S Φ Γ (idRecIdInReduct A a0 C dTerm φ p) (C.tsubst2 a1 (.idIn φ p)) := by
  have hΓ := hA.ctxWf
  let φ_i : Cof (d + 1) := .cor φ.dshift (.ceq (.var 0) .zero)
  let φ_ij_l : Cof (d + 2) := φ_i.dshift
  let φ_ij_r : Cof (d + 2) := .ceq (.var 1) .one
  let t_h : Tm (d + 3) n :=
    .split φ_ij_l.dshift a0.dshift.dshift.dshift φ_ij_r.dshift
      (.papp p.dshift.dshift.dshift (.var 0))
  let h : Tm (d + 2) n :=
    .com A.dshift.dshift.dshift .zero (.var 0) (.cor φ_ij_l φ_ij_r) t_h a0.dshift.dshift
  let y : Tm (d + 1) n := h.dsubst1 .one
  let q : Tm (d + 1) n := .idIn φ_i (.plam h)
  -- Helper: p lifted three times applied to var 0
  have hp_ds3 : HasType S Φ.dshift.dshift.dshift Γ.dshift.dshift.dshift p.dshift.dshift.dshift
      (.pathP A.dshift.dshift.dshift.dshift a0.dshift.dshift.dshift a1.dshift.dshift.dshift) := by
    have h1' := hp.dshift.dshift.dshift
    change HasType S Φ.dshift.dshift.dshift Γ.dshift.dshift.dshift p.dshift.dshift.dshift
      (.pathP (((A.dshift.dsubst (DSub.lift DSub.shift)).dsubst (DSub.lift DSub.shift)).dsubst (DSub.lift DSub.shift))
        a0.dshift.dshift.dshift a1.dshift.dshift.dshift) at h1'
    rw [ty_dshift_lift_dshift, ty_dshift_lift_dshift, ty_dshift_lift_dshift] at h1'; exact h1'
  have hp_app3 : HasType S Φ.dshift.dshift.dshift Γ.dshift.dshift.dshift
      (.papp p.dshift.dshift.dshift (.var 0)) A.dshift.dshift.dshift := by
    have h' := HasType.papp hp_ds3 (.var 0); rw [Ty.dsubst1_dshift] at h'; exact h'
  -- 1. Tube typing for h
  have ht_h : HasType S ((Cof.cor φ_ij_l φ_ij_r).dshift :: Φ.dshift.dshift.dshift) Γ.dshift.dshift.dshift
      t_h A.dshift.dshift.dshift := by
    let Ψ3 := (Cof.cor φ_ij_l φ_ij_r).dshift :: Φ.dshift.dshift.dshift
    have hA3 : TyWf S Ψ3 Γ.dshift.dshift.dshift A.dshift.dshift.dshift := hA.dshift.dshift.dshift.faceCons _
    have h0_3 : HasType S Ψ3 Γ.dshift.dshift.dshift a0.dshift.dshift.dshift A.dshift.dshift.dshift :=
      h0.dshift.dshift.dshift.faceCons _
    have hp_3 : HasType S Ψ3 Γ.dshift.dshift.dshift (.papp p.dshift.dshift.dshift (.var 0)) A.dshift.dshift.dshift :=
      hp_app3.faceCons _
    have hov : TmEq S (φ_ij_l.dshift :: φ_ij_r.dshift :: Ψ3) Γ.dshift.dshift.dshift
        a0.dshift.dshift.dshift (.papp p.dshift.dshift.dshift (.var 0)) A.dshift.dshift.dshift := by
      -- φ_ij_l.dshift = φ↑↑↑ ∨ (var 2 = 0), φ_ij_r.dshift = (var 2 = 1)
      refine .split (.head _ _) (h0_3.faceCons _ |>.faceCons _) (hp_3.faceCons _ |>.faceCons _) ?_ ?_
      · -- φ↑↑↑ holds: pull hc via DSub mapping 0 ↦ 0, k+1 ↦ k+3
        let σ3 : DSub (d + 3) (d + 1) := DSub.lift (DSub.comp DSub.shift DSub.shift)
        have hhc := hc.dsubst σ3
        have hctx : Γ.dshift.dsubst σ3 = Γ.dshift.dshift.dshift := by
          simp only [σ3, Ctx.dshift, Ctx.dsubst_comp]; congr 1
        have hty : A.dshift.dsubst σ3 = A.dshift.dshift.dshift := by
          simp only [σ3, Ty.dshift, Ty.dsubst_comp]; congr 1
        have h0eq : a0.dshift.dsubst σ3 = a0.dshift.dshift.dshift := by
          simp only [σ3, Tm.dshift, Tm.dsubst_comp]; congr 1
        have hpeq : (Tm.papp p.dshift (.var 0)).dsubst σ3 = .papp p.dshift.dshift.dshift (.var 0) := by
          simp only [σ3, Tm.dsubst, Tm.dshift, Tm.dsubst_comp, Dim.subst, DSub.lift, Fin.cases_zero]
          congr 1
        have hφeq : φ.dshift.dsubst σ3 = φ.dshift.dshift.dshift := by
          simp only [σ3, Cof.dshift, Cof.dsubst_comp]; congr 1
        have hΦeq : FaceCtx.dsubst σ3 Φ.dshift = Φ.dshift.dshift.dshift := faceCtx_dsubst_lift_dshift2 Φ
        rw [faceCtx_dsubst_cons, hφeq, hΦeq, hctx, hty, h0eq, hpeq] at hhc
        have hcut : FaceEntails (φ.dshift.dshift.dshift :: φ_ij_l.dshift :: φ_ij_r.dshift :: Ψ3)
            (φ.dshift.dshift.dshift :: Φ.dshift.dshift.dshift) := fun χ hm => by
          cases hm with
          | head => exact .head _ _
          | tail _ ht => exact .hyp (.tail _ (.tail _ (.tail _ (.tail _ ht))))
        exact (hhc.faceCut hcut).sym
      · -- var 2 = 0 ∧ var 2 = 1 → ⊥
        have hbot : CofEntails (.ceq (.var 2) .zero :: φ_ij_l.dshift :: φ_ij_r.dshift :: Ψ3) .cbot :=
          CofEntails.trans (.symm (.head _ _)) (.hyp (.tail _ (.tail _ (.head _))))
        exact .absurd hbot ((h0_3.faceCons _ |>.faceCons _).faceCons _)
          ((hp_3.faceCons _ |>.faceCons _).faceCons _)
    exact .split (.head _ _) hA3 (h0_3.faceCons _) (hp_3.faceCons _) hov
  -- 2. Cap agreement for h
  have hcap_h : TmEq S (.cor φ_ij_l φ_ij_r :: Φ.dshift.dshift) Γ.dshift.dshift
      (t_h.dsubst1 .zero) a0.dshift.dshift (A.dshift.dshift.dshift.dsubst1 .zero) := by
    rw [Ty.dsubst1_dshift]
    let Ψ2 := Cof.cor φ_ij_l φ_ij_r :: Φ.dshift.dshift
    have ht_0 : t_h.dsubst1 .zero =
        .split φ_ij_l a0.dshift.dshift φ_ij_r (.papp p.dshift.dshift .zero) := by
      simp only [t_h, Tm.dsubst1, Tm.dsubst, Cof.dsubst1_dshift, Tm.dsubst1_dshift,
        Dim.subst, DSub.single, Fin.cases_zero]
    rw [ht_0]
    have hA2 := hA.dshift.dshift.faceCons (.cor φ_ij_l φ_ij_r)
    have h0_2 := h0.dshift.dshift.faceCons (.cor φ_ij_l φ_ij_r)
    have hp_ds2 : HasType S Φ.dshift.dshift Γ.dshift.dshift p.dshift.dshift
        (.pathP A.dshift.dshift.dshift a0.dshift.dshift a1.dshift.dshift) := by
      have h' := hp.dshift.dshift
      change HasType S Φ.dshift.dshift Γ.dshift.dshift p.dshift.dshift
        (.pathP ((A.dshift.dsubst (DSub.lift DSub.shift)).dsubst (DSub.lift DSub.shift))
          a0.dshift.dshift a1.dshift.dshift) at h'
      rw [ty_dshift_lift_dshift, ty_dshift_lift_dshift] at h'; exact h'
    have hp0_eq : TmEq S Ψ2 Γ.dshift.dshift (.papp p.dshift.dshift .zero) a0.dshift.dshift A.dshift.dshift := by
      have h' := TmEq.papp_zero (hp_ds2.faceCons (.cor φ_ij_l φ_ij_r))
      rw [Ty.dsubst1_dshift] at h'; exact h'
    have hp0_ty : HasType S Ψ2 Γ.dshift.dshift (.papp p.dshift.dshift .zero) A.dshift.dshift := by
      have h' := HasType.papp (hp_ds2.faceCons (.cor φ_ij_l φ_ij_r)) .zero
      rw [Ty.dsubst1_dshift] at h'; exact h'
    have hov2 : TmEq S (φ_ij_l :: φ_ij_r :: Ψ2) Γ.dshift.dshift
        a0.dshift.dshift (.papp p.dshift.dshift .zero) A.dshift.dshift :=
      (hp0_eq.faceCons _ |>.faceCons _).sym
    have hspl : HasType S Ψ2 Γ.dshift.dshift
        (.split φ_ij_l a0.dshift.dshift φ_ij_r (.papp p.dshift.dshift .zero)) A.dshift.dshift :=
      .split (.head _ _) hA2 (h0_2.faceCons _) (hp0_ty.faceCons _) hov2
    refine .split (.head _ _) hspl h0_2 ?_ ?_
    · exact .split_l (.head _ _) (hA2.faceCons _) ((h0_2.faceCons _).faceCons _)
        ((hp0_ty.faceCons _).faceCons _) (hov2.faceWeaken fun _ hm => by
          cases hm with | head => exact .head _ | tail _ h2 =>
          cases h2 with | head => exact .tail _ (.head _) | tail _ h3 => exact .tail _ (.tail _ (.tail _ h3)))
    · have hr' := TmEq.split_r (.head _ _) (hA2.faceCons _) ((h0_2.faceCons _).faceCons _)
        ((hp0_ty.faceCons _).faceCons _) (hov2.faceWeaken fun _ hm => by
          cases hm with | head => exact .head _ | tail _ h2 =>
          cases h2 with | head => exact .tail _ (.head _) | tail _ h3 => exact .tail _ (.tail _ (.tail _ h3)))
      exact hr'.trans (hp0_eq.faceCons _)
  -- 3. Typing of h, y, and q
  have hh : HasType S Φ.dshift.dshift Γ.dshift.dshift h A.dshift.dshift := by
    have h' := HasType.com (r' := .var 0) hA.dshift.dshift.dshift ht_h
      (by rw [Ty.dsubst1_dshift]; exact h0.dshift.dshift) hcap_h
    rw [Ty.dsubst1_dshift] at h'; exact h'
  have hh0 : TmEq S Φ.dshift Γ.dshift (h.dsubst1 .zero) a0.dshift (A.dshift.dshift.dsubst1 .zero) := by
    rw [Ty.dsubst1_dshift]
    have h' := hh.dsubst1 .zero
    -- h.dsubst1 .zero has r = .zero and r' = .zero!
    have hsub : h.dsubst1 .zero =
        .com A.dshift.dshift .zero .zero (.cor φ_i (.ceq (.var 0) .one))
          (t_h.dsubst (DSub.lift (DSub.single .zero))) a0.dshift := by
      have hA_sub : A.dshift.dshift.dshift.dsubst (DSub.lift (DSub.single .zero)) = A.dshift.dshift :=
        ty_dshift2_lift_single A.dshift .zero
      simp only [h, φ_ij_l, φ_ij_r, Tm.dsubst1, Tm.dsubst, hA_sub,
        Cof.dsubst, Cof.dsubst1_dshift, Dim.subst, DSub.single, Fin.cases_zero,
        Tm.dsubst1_dshift]
      rfl
    rw [hsub]
    have ht_0 : HasType S ((Cof.cor φ_i (.ceq (.var 0) .one)).dshift :: Φ.dshift.dshift) Γ.dshift.dshift
        (t_h.dsubst (DSub.lift (DSub.single .zero))) A.dshift.dshift := by
      have h1' := ht_h.dsubst (DSub.lift (DSub.single .zero))
      rw [faceCtx_dsubst_cons, Cof.dsubst_dshift, FaceCtx.dshift_dsubst, faceCtx_dsubst1_dshift,
        ctx_dshift2_lift_single Γ.dshift .zero, ty_dshift2_lift_single A.dshift .zero] at h1'
      have hcof : (Cof.cor φ_ij_l φ_ij_r).dsubst (DSub.single .zero) = .cor φ_i (.ceq (.var 0) .one) := by
        have h1v : DSub.single .zero (1 : Fin (d + 2)) = .var 0 := rfl
        simp only [φ_ij_l, φ_ij_r, Cof.dsubst, Cof.dsubst1_dshift, Dim.subst, h1v]
      rw [hcof] at h1'; exact h1'
    have hcap_0 : TmEq S (.cor φ_i (.ceq (.var 0) .one) :: Φ.dshift) Γ.dshift
        ((t_h.dsubst (DSub.lift (DSub.single .zero))).dsubst1 .zero) a0.dshift (A.dshift.dshift.dsubst1 .zero) := by
      have h1' := hcap_h.dsubst (DSub.single .zero)
      rw [faceCtx_dsubst_cons, faceCtx_dsubst1_dshift, Ty.dsubst1_dshift, Tm.dsubst1_dsubst] at h1'
      have hctx : Γ.dshift.dshift.dsubst (DSub.single .zero) = Γ.dshift := by
        simp only [Ctx.dshift, Ctx.dsubst_comp]; congr 1
      have hty : A.dshift.dshift.dsubst (DSub.single .zero) = A.dshift := by
        simp only [Ty.dshift, Ty.dsubst_comp]; congr 1
      have h0s : a0.dshift.dshift.dsubst (DSub.single .zero) = a0.dshift := by
        simp only [Tm.dshift, Tm.dsubst_comp]; congr 1
      have hcof : (Cof.cor φ_ij_l φ_ij_r).dsubst (DSub.single .zero) = .cor φ_i (.ceq (.var 0) .one) := by
        have h1v : DSub.single .zero (1 : Fin (d + 2)) = .var 0 := rfl
        simp only [φ_ij_l, φ_ij_r, Cof.dsubst, Cof.dsubst1_dshift, Dim.subst, h1v]
      rw [hctx, hty, h0s, hcof] at h1'
      rw [Ty.dsubst1_dshift]; exact h1'
    have hrefl := TmEq.com_refl (.refl .zero) hA.dshift.dshift ht_0 (by rw [Ty.dsubst1_dshift]; exact h0.dshift) hcap_0
    rw [Ty.dsubst1_dshift] at hrefl; exact hrefl
  have hy : HasType S Φ.dshift Γ.dshift y A.dshift := by
    have h' := hh.dsubst1 .one; rw [Ty.dsubst1_dshift] at h'; exact h'
  have hh1 : TmEq S Φ.dshift Γ.dshift (h.dsubst1 .one) y (A.dshift.dshift.dsubst1 .one) := by
    rw [Ty.dsubst1_dshift]; exact .refl hy
  have hplam_h : HasType S Φ.dshift Γ.dshift (.plam h) (.pathP A.dshift.dshift a0.dshift y) :=
    .plam hA.dshift.dshift hh hh0 hh1
  -- Key face lemma: under φ_ij_l, h ≡ a0↑↑
  have hh_face_l : TmEq S (φ_ij_l :: Φ.dshift.dshift) Γ.dshift.dshift h a0.dshift.dshift A.dshift.dshift := by
    have hcut1 := (FaceEntails.tail Φ.dshift.dshift φ_ij_l).lift
    have hcom := TmEq.com_face (r' := .var 0) (.or_l (.head _ _)) (hA.dshift.dshift.dshift.faceCut hcut1)
      (ht_h.faceCut hcut1.cons) (by rw [Ty.dsubst1_dshift]; exact h0.dshift.dshift.faceCons _)
      (hcap_h.faceCut (FaceEntails.tail Φ.dshift.dshift φ_ij_l).cons)
    rw [Ty.dsubst1_dshift] at hcom
    have ht_sub : t_h.dsubst1 (.var 0) =
        .split φ_ij_l a0.dshift.dshift φ_ij_r (.papp p.dshift.dshift (.var 0)) := by
      simp only [t_h, Tm.dsubst1, Tm.dsubst, Cof.dsubst1_dshift, Tm.dsubst1_dshift,
        Dim.subst, DSub.single, Fin.cases_zero]
    rw [ht_sub] at hcom
    -- Simply apply split_l directly from the split premises at (φ_ij_l :: Φ↑↑)!
    have hp_ds2 : HasType S Φ.dshift.dshift Γ.dshift.dshift p.dshift.dshift
        (.pathP A.dshift.dshift.dshift a0.dshift.dshift a1.dshift.dshift) := by
      have h' := hp.dshift.dshift
      change HasType S Φ.dshift.dshift Γ.dshift.dshift p.dshift.dshift
        (.pathP ((A.dshift.dsubst (DSub.lift DSub.shift)).dsubst (DSub.lift DSub.shift))
          a0.dshift.dshift a1.dshift.dshift) at h'
      rw [ty_dshift_lift_dshift, ty_dshift_lift_dshift] at h'; exact h'
    have hp_j : HasType S (φ_ij_l :: Φ.dshift.dshift) Γ.dshift.dshift (.papp p.dshift.dshift (.var 0)) A.dshift.dshift := by
      have h' := HasType.papp (hp_ds2.faceCons φ_ij_l) (.var 0); rw [Ty.dsubst1_dshift] at h'; exact h'
    have hov_j : TmEq S (φ_ij_l :: φ_ij_r :: φ_ij_l :: Φ.dshift.dshift) Γ.dshift.dshift
        a0.dshift.dshift (.papp p.dshift.dshift (.var 0)) A.dshift.dshift := by
      refine .split (.head _ _) (h0.dshift.dshift.faceCons _ |>.faceCons _ |>.faceCons _)
        (hp_j.faceCons _ |>.faceCons _) ?_ ?_
      · let σ2 : DSub (d + 2) (d + 1) := DSub.lift DSub.shift
        have hhc := hc.dsubst σ2
        have hctx : Γ.dshift.dsubst σ2 = Γ.dshift.dshift := ctx_dshift_lift_dshift Γ
        have hty : A.dshift.dsubst σ2 = A.dshift.dshift := ty_dshift_lift_dshift A
        have h0eq : a0.dshift.dsubst σ2 = a0.dshift.dshift := tm_dshift_lift_dshift a0
        have hpeq : (Tm.papp p.dshift (.var 0)).dsubst σ2 = .papp p.dshift.dshift (.var 0) := by
          simp only [σ2, Tm.dsubst, tm_dshift_lift_dshift, Dim.subst, DSub.lift, Fin.cases_zero]
        have hφeq : φ.dshift.dsubst σ2 = φ.dshift.dshift := by
          simp only [σ2, Cof.dshift, Cof.dsubst_comp]; congr 1
        have hΦeq : FaceCtx.dsubst σ2 Φ.dshift = Φ.dshift.dshift := faceCtx_dsubst_lift_dshift1 Φ
        rw [faceCtx_dsubst_cons, hφeq, hΦeq, hctx, hty, h0eq, hpeq] at hhc
        have hcut : FaceEntails (φ.dshift.dshift :: φ_ij_l :: φ_ij_r :: φ_ij_l :: Φ.dshift.dshift)
            (φ.dshift.dshift :: Φ.dshift.dshift) := fun χ hm => by
          cases hm with
          | head => exact .head _ _
          | tail _ ht => exact .hyp (.tail _ (.tail _ (.tail _ (.tail _ ht))))
        exact (hhc.faceCut hcut).sym
      · have hbot : CofEntails (.ceq (.var 1) .zero :: φ_ij_l :: φ_ij_r :: φ_ij_l :: Φ.dshift.dshift) .cbot :=
          CofEntails.trans (.symm (.head _ _)) (.hyp (.tail _ (.tail _ (.head _))))
        exact .absurd hbot (h0.dshift.dshift.faceCons _ |>.faceCons _ |>.faceCons _ |>.faceCons _)
          (hp_j.faceCons _ |>.faceCons _ |>.faceCons _)
    have hspl_l := TmEq.split_l (.head _ _) (hA.dshift.dshift.faceCons _)
      (h0.dshift.dshift.faceCons _ |>.faceCons _) (hp_j.faceCons _) hov_j
    exact hcom.trans hspl_l
  -- Constancy of q = idIn φ_i (plam h)
  have hq_const : TmEq S (φ_i.dshift :: Φ.dshift.dshift) Γ.dshift.dshift
      (.papp (Tm.plam h).dshift (.var 0)) a0.dshift.dshift A.dshift.dshift := by
    have hbeta : TmEq S Φ.dshift.dshift Γ.dshift.dshift (.papp (Tm.plam h).dshift (.var 0)) h A.dshift.dshift := by
      have hh_ds := hh.dsubst (DSub.lift DSub.shift)
      rw [FaceCtx.dshift_dsubst, ctx_dshift_lift_dshift, ty_dshift_lift_dshift] at hh_ds
      have hh0_ds := hh0.dshift
      rw [tm_dshift_lift_dsubst1_zero, Ty.dsubst1_dshift] at hh0_ds
      have hh1_ds := hh1.dshift
      rw [tm_dshift_lift_dsubst1_one, Ty.dsubst1_dshift] at hh1_ds
      have h' := TmEq.papp_plam (.var 0) hA.dshift.dshift.dshift hh_ds
        (by simpa only [Ty.dsubst1_dshift] using hh0_ds)
        (by simpa only [Ty.dsubst1_dshift] using hh1_ds)
      rw [tm_dshift_lift_dsubst1_var0, Ty.dsubst1_dshift] at h'; exact h'
    exact (hbeta.faceCons _).trans hh_face_l
  have hq : HasType S Φ.dshift Γ.dshift q (.id A.dshift a0.dshift y) :=
    .idIn hA.dshift h0.dshift hy hplam_h hq_const
  have hC_ds : TyWf S Φ.dshift (.snoc (.snoc Γ.dshift A.dshift) (.id A.dshift.tshift a0.dshift.tshift (.var 0))) C.dshift := by
    have h' := hC.dshift
    change TyWf S Φ.dshift (.snoc (.snoc Γ.dshift A.dshift) (.id A.tshift.dshift a0.tshift.dshift (.var 0))) C.dshift at h'
    rw [← ty_dshift_tshift, tm_dshift_tshift] at h'; exact h'
  have hC_line : TyWf S Φ.dshift Γ.dshift (C.dshift.tsubst2 y q) :=
    hC_ds.tsubst2 hΓ.dshift hy (by rw [ty_id_motive_tsubst1]; exact hq)
  -- 4. Under φ.dshift: y ≡ a0↑ and q ≡ (reflId a0)↑, so dTerm↑ : C_line
  have htube_C : HasType S (φ.dshift :: Φ.dshift) Γ.dshift dTerm.dshift (C.dshift.tsubst2 y q) := by
    have hcut_l : FaceEntails (φ.dshift.dshift :: Φ.dshift.dshift) (φ_ij_l :: Φ.dshift.dshift) := fun χ hm => by
      cases hm with
      | head => exact .or_l (.head _ _)
      | tail _ ht => exact .hyp (.tail _ ht)
    have hh_φ : TmEq S (φ.dshift.dshift :: Φ.dshift.dshift) Γ.dshift.dshift h a0.dshift.dshift A.dshift.dshift :=
      hh_face_l.faceCut hcut_l
    have hy_φ : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift y a0.dshift A.dshift := by
      have h' := hh_φ.dsubst1_face .one
      rw [Ty.dsubst1_dshift, Tm.dsubst1_dshift] at h'; exact h'
    have hφi_top : CofEq (φ.dshift :: Φ.dshift) φ_i .ctop :=
      ⟨.refl .zero, .or_l (.hyp (.tail _ (.head _)))⟩
    have hplam_φ : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift (.plam h) (.plam a0.dshift.dshift)
        (.pathP A.dshift.dshift a0.dshift y) :=
      .plam_cong (hA.dshift.dshift.faceCons _) hh_φ (hh0.faceCons _) (hh1.faceCons _)
    have hq_φ : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift q (.reflId a0.dshift) (.id A.dshift a0.dshift y) :=
      .idIn_cong (hA.dshift.faceCons _) (h0.dshift.faceCons _) (hy.faceCons _) hφi_top hplam_φ
        (hq_const.faceCut (FaceEntails.tail Φ.dshift φ.dshift).lift.cons)
    have hd_ds : HasType S (φ.dshift :: Φ.dshift) Γ.dshift dTerm.dshift
        (C.dshift.tsubst2 a0.dshift (.reflId a0.dshift)) := by
      have h' := hd.dshift.faceCons φ.dshift
      rw [Ty.dshift, Ty.tsubst2_dsubst, Tm.reflId_dsubst] at h'; exact h'
    have hTy_φ : TyEq S (φ.dshift :: Φ.dshift) Γ.dshift
        (C.dshift.tsubst2 y q) (C.dshift.tsubst2 a0.dshift (.reflId a0.dshift)) :=
      TyEq.tsubst2_cong (hΓ.dshift.faceCons _) (hC_ds.faceCons _) (hy.faceCons _)
        (by rw [ty_id_motive_tsubst1]; exact hq.faceCons _) hy_φ
        (by rw [ty_id_motive_tsubst1]; exact hq_φ)
    exact .conv hd_ds hTy_φ.sym
  -- 5. At i = 0: y[0] ≡ a0 and q[0] ≡ reflId a0, so dTerm : C_line[0]
  have hC_line_sub : ∀ s : Dim d, (C.dshift.tsubst2 y q).dsubst1 s = C.tsubst2 (y.dsubst1 s) (q.dsubst1 s) := by
    intro s
    simp only [Ty.dsubst1, Ty.tsubst2_dsubst, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id]
  have hcap_C : HasType S Φ Γ dTerm ((C.dshift.tsubst2 y q).dsubst1 .zero) := by
    rw [hC_line_sub .zero]
    have hh_i0 : TmEq S Φ.dshift Γ.dshift (h.dsubst (DSub.lift (DSub.single .zero))) a0.dshift A.dshift := by
      have h' := hh_face_l.dsubst (DSub.lift (DSub.single .zero))
      rw [faceCtx_dsubst_cons, FaceCtx.dshift_dsubst, faceCtx_dsubst1_dshift,
        ctx_dshift2_lift_single Γ .zero, ty_dshift2_lift_single A .zero, tm_dshift2_lift_single a0 .zero] at h'
      have hφl : φ_ij_l.dsubst (DSub.lift (DSub.single .zero)) = .cor φ.dshift (.ceq .zero .zero) := by
        simp only [φ_ij_l, φ_i, Cof.dsubst_dshift, Cof.dsubst, Cof.dsubst1_dshift, Dim.subst]
        rfl
      rw [hφl] at h'
      have hcut : FaceEntails Φ.dshift (.cor φ.dshift (.ceq .zero .zero) :: Φ.dshift) := fun χ hm => by
        cases hm with
        | head => exact .or_r (.refl .zero)
        | tail _ ht => exact .hyp ht
      exact h'.faceCut hcut
    have hy0 : TmEq S Φ Γ (y.dsubst1 .zero) a0 A := by
      have h' := hh_i0.dsubst1 .one
      rw [Ty.dsubst1_dshift, Tm.dsubst1_dshift] at h'
      have hy_eq : (h.dsubst (DSub.lift (DSub.single .zero))).dsubst1 .one = y.dsubst1 .zero := by
        simp only [y, Tm.dsubst1, Tm.dsubst_comp]
        congr 1; funext k; refine Fin.cases rfl (fun k' => Fin.cases rfl (fun _ => rfl) k') k
      rw [hy_eq] at h'; exact h'
    have hq0_ty : HasType S Φ Γ (q.dsubst1 .zero) (.id A a0 (y.dsubst1 .zero)) := by
      have h' := hq.dsubst1 .zero
      simpa only [Ty.dsubst, Ty.dsubst1_dshift, Tm.dsubst1_dshift] using h'
    have hy0_ty : HasType S Φ Γ (y.dsubst1 .zero) A := by
      have h' := hy.dsubst1 .zero; rw [Ty.dsubst1_dshift] at h'; exact h'
    have hq0 : TmEq S Φ Γ (q.dsubst1 .zero) (.reflId a0) (.id A a0 (y.dsubst1 .zero)) := by
      have hq_sub : q.dsubst1 .zero =
          .idIn (.cor φ (.ceq .zero .zero)) (.plam (h.dsubst (DSub.lift (DSub.single .zero)))) := by
        simp only [q, φ_i, Tm.dsubst1, Tm.dsubst, Cof.dsubst, Cof.dsubst1_dshift, Dim.subst, DSub.single, Fin.cases_zero]
      rw [hq_sub]
      have hφ0_top : CofEq Φ (.cor φ (.ceq .zero .zero)) .ctop := ⟨.refl .zero, .or_r (.refl .zero)⟩
      have hh0_0 : TmEq S Φ Γ ((h.dsubst (DSub.lift (DSub.single .zero))).dsubst1 .zero) a0 (A.dshift.dsubst1 .zero) := by
        have h' := hh0.dsubst1 .zero
        rw [Ty.dsubst1_dshift] at h' ⊢
        simpa only [Tm.dsubst1_dsubst, Tm.dsubst1_dshift, Dim.subst, Ty.dsubst1_dshift] using h'
      have hh1_0 : TmEq S Φ Γ ((h.dsubst (DSub.lift (DSub.single .zero))).dsubst1 .one) (y.dsubst1 .zero) (A.dshift.dsubst1 .one) := by
        have h' := hh1.dsubst1 .zero
        rw [Ty.dsubst1_dshift] at h' ⊢
        simpa only [Tm.dsubst1_dsubst, Dim.subst, Ty.dsubst1_dshift] using h'
      have hplam0 : TmEq S Φ Γ (.plam (h.dsubst (DSub.lift (DSub.single .zero)))) (.plam a0.dshift)
          (.pathP A.dshift a0 (y.dsubst1 .zero)) :=
        .plam_cong hA.dshift hh_i0 hh0_0 hh1_0
      have hconst0 : TmEq S ((Cof.cor φ (.ceq .zero .zero)).dshift :: Φ.dshift) Γ.dshift
          (.papp (Tm.plam (h.dsubst (DSub.lift (DSub.single .zero)))).dshift (.var 0)) a0.dshift A.dshift := by
        have h' := hq_const.dsubst (DSub.lift (DSub.single .zero))
        rw [faceCtx_dsubst_cons, Cof.dsubst_dshift, FaceCtx.dshift_dsubst, faceCtx_dsubst1_dshift,
          ctx_dshift2_lift_single Γ .zero, ty_dshift2_lift_single A .zero, tm_dshift2_lift_single a0 .zero] at h'
        have hφ0s : φ_i.dsubst (DSub.single .zero) = .cor φ (.ceq .zero .zero) := by
          simp only [φ_i, Cof.dsubst, Cof.dsubst1_dshift, Dim.subst, DSub.single, Fin.cases_zero]
        rw [hφ0s] at h'
        have hplam_eq : (Tm.papp (Tm.plam h).dshift (.var 0)).dsubst (DSub.lift (DSub.single .zero)) =
            .papp (Tm.plam (h.dsubst (DSub.lift (DSub.single .zero)))).dshift (.var 0) := by
          simp only [Tm.dsubst, Tm.dshift, Tm.dsubst_comp, Dim.subst, DSub.lift, Fin.cases_zero]
          congr 1; congr 1; congr 1
          funext k; refine Fin.cases rfl (fun k' => Fin.cases rfl (fun _ => rfl) k') k
        rw [hplam_eq] at h'; exact h'
      exact .idIn_cong hA h0 hy0_ty hφ0_top hplam0 hconst0
    have hTy0 : TyEq S Φ Γ (C.tsubst2 (y.dsubst1 .zero) (q.dsubst1 .zero)) (C.tsubst2 a0 (.reflId a0)) :=
      TyEq.tsubst2_cong hΓ hC hy0_ty (by rw [ty_id_motive_tsubst1]; exact hq0_ty) hy0
        (by rw [ty_id_motive_tsubst1]; exact hq0)
    exact .conv hd hTy0.sym
  have hcompat_C : TmEq S (φ :: Φ) Γ (dTerm.dshift.dsubst1 .zero) dTerm ((C.dshift.tsubst2 y q).dsubst1 .zero) := by
    rw [Tm.dsubst1_dshift]; exact .refl (hcap_C.faceCons φ)
  have hcom_res : HasType S Φ Γ (idRecIdInReduct A a0 C dTerm φ p) ((C.dshift.tsubst2 y q).dsubst1 .one) :=
    .com hC_line htube_C hcap_C hcompat_C
  -- 6. At i = 1: y[1] ≡ a1 and q[1] ≡ idIn φ p, converting target type to C.tsubst2 a1 (idIn φ p)
  rw [hC_line_sub .one] at hcom_res
  have hh_i1 : TmEq S Φ.dshift Γ.dshift (h.dsubst (DSub.lift (DSub.single .one))) (.papp p.dshift (.var 0)) A.dshift := by
    -- Under φ_ij_r, h ≡ p↑↑ @ var 0; then substitute i := 1 where φ_ij_r becomes (1 = 1)!
    have hh_face_r : TmEq S (φ_ij_r :: Φ.dshift.dshift) Γ.dshift.dshift h (.papp p.dshift.dshift (.var 0)) A.dshift.dshift := by
      have hcut1 := (FaceEntails.tail Φ.dshift.dshift φ_ij_r).lift
      have hcom := TmEq.com_face (r' := .var 0) (.or_r (.head _ _)) (hA.dshift.dshift.dshift.faceCut hcut1)
        (ht_h.faceCut hcut1.cons) (by rw [Ty.dsubst1_dshift]; exact h0.dshift.dshift.faceCons _)
        (hcap_h.faceCut (FaceEntails.tail Φ.dshift.dshift φ_ij_r).cons)
      rw [Ty.dsubst1_dshift] at hcom
      have ht_sub : t_h.dsubst1 (.var 0) =
          .split φ_ij_l a0.dshift.dshift φ_ij_r (.papp p.dshift.dshift (.var 0)) := by
        simp only [t_h, Tm.dsubst1, Tm.dsubst, Cof.dsubst1_dshift, Tm.dsubst1_dshift,
          Dim.subst, DSub.single, Fin.cases_zero]
      rw [ht_sub] at hcom
      have hp_ds2 : HasType S Φ.dshift.dshift Γ.dshift.dshift p.dshift.dshift
          (.pathP A.dshift.dshift.dshift a0.dshift.dshift a1.dshift.dshift) := by
        have h' := hp.dshift.dshift
        change HasType S Φ.dshift.dshift Γ.dshift.dshift p.dshift.dshift
          (.pathP ((A.dshift.dsubst (DSub.lift DSub.shift)).dsubst (DSub.lift DSub.shift))
            a0.dshift.dshift a1.dshift.dshift) at h'
        rw [ty_dshift_lift_dshift, ty_dshift_lift_dshift] at h'; exact h'
      have hp_j : HasType S (φ_ij_r :: Φ.dshift.dshift) Γ.dshift.dshift (.papp p.dshift.dshift (.var 0)) A.dshift.dshift := by
        have h' := HasType.papp (hp_ds2.faceCons φ_ij_r) (.var 0); rw [Ty.dsubst1_dshift] at h'; exact h'
      have hov_j : TmEq S (φ_ij_l :: φ_ij_r :: φ_ij_r :: Φ.dshift.dshift) Γ.dshift.dshift
          a0.dshift.dshift (.papp p.dshift.dshift (.var 0)) A.dshift.dshift := by
        refine .split (.head _ _) (h0.dshift.dshift.faceCons _ |>.faceCons _ |>.faceCons _)
          (hp_j.faceCons _ |>.faceCons _) ?_ ?_
        · let σ2 : DSub (d + 2) (d + 1) := DSub.lift DSub.shift
          have hhc := hc.dsubst σ2
          have hctx : Γ.dshift.dsubst σ2 = Γ.dshift.dshift := ctx_dshift_lift_dshift Γ
          have hty : A.dshift.dsubst σ2 = A.dshift.dshift := ty_dshift_lift_dshift A
          have h0eq : a0.dshift.dsubst σ2 = a0.dshift.dshift := tm_dshift_lift_dshift a0
          have hpeq : (Tm.papp p.dshift (.var 0)).dsubst σ2 = .papp p.dshift.dshift (.var 0) := by
            simp only [σ2, Tm.dsubst, tm_dshift_lift_dshift, Dim.subst, DSub.lift, Fin.cases_zero]
          have hφeq : φ.dshift.dsubst σ2 = φ.dshift.dshift := by
            simp only [σ2, Cof.dshift, Cof.dsubst_comp]; congr 1
          have hΦeq : FaceCtx.dsubst σ2 Φ.dshift = Φ.dshift.dshift := faceCtx_dsubst_lift_dshift1 Φ
          rw [faceCtx_dsubst_cons, hφeq, hΦeq, hctx, hty, h0eq, hpeq] at hhc
          have hcut : FaceEntails (φ.dshift.dshift :: φ_ij_l :: φ_ij_r :: φ_ij_r :: Φ.dshift.dshift)
              (φ.dshift.dshift :: Φ.dshift.dshift) := fun χ hm => by
            cases hm with
            | head => exact .head _ _
            | tail _ ht => exact .hyp (.tail _ (.tail _ (.tail _ (.tail _ ht))))
          exact (hhc.faceCut hcut).sym
        · have hbot : CofEntails (.ceq (.var 1) .zero :: φ_ij_l :: φ_ij_r :: φ_ij_r :: Φ.dshift.dshift) .cbot :=
            CofEntails.trans (.symm (.head _ _)) (.hyp (.tail _ (.tail _ (.head _))))
          exact .absurd hbot (h0.dshift.dshift.faceCons _ |>.faceCons _ |>.faceCons _ |>.faceCons _)
            (hp_j.faceCons _ |>.faceCons _ |>.faceCons _)
      have hspl_r := TmEq.split_r (.head _ _) (hA.dshift.dshift.faceCons _)
        (h0.dshift.dshift.faceCons _ |>.faceCons _) (hp_j.faceCons _) hov_j
      exact hcom.trans hspl_r
    have h' := hh_face_r.dsubst (DSub.lift (DSub.single .one))
    rw [faceCtx_dsubst_cons, FaceCtx.dshift_dsubst, faceCtx_dsubst1_dshift,
      ctx_dshift2_lift_single Γ .one, ty_dshift2_lift_single A .one] at h'
    have hpeq : (Tm.papp p.dshift.dshift (.var 0)).dsubst (DSub.lift (DSub.single .one)) = .papp p.dshift (.var 0) := by
      simp only [Tm.dsubst, tm_dshift2_lift_single p .one, Dim.subst, DSub.lift, Fin.cases_zero]
    have hφr : φ_ij_r.dsubst (DSub.lift (DSub.single .one)) = .ceq .one .one := rfl
    rw [hpeq, hφr] at h'
    have hcut : FaceEntails Φ.dshift (.ceq .one .one :: Φ.dshift) := fun χ hm => by
      cases hm with
      | head => exact .refl .one
      | tail _ ht => exact .hyp ht
    exact h'.faceCut hcut
  have hy1 : TmEq S Φ Γ (y.dsubst1 .one) a1 A := by
    have h' := hh_i1.dsubst1 .one
    rw [Ty.dsubst1_dshift] at h'
    have hy_eq : (h.dsubst (DSub.lift (DSub.single .one))).dsubst1 .one = y.dsubst1 .one := by
      simp only [y, Tm.dsubst1, Tm.dsubst_comp]
      congr 1; funext k; refine Fin.cases rfl (fun k' => Fin.cases rfl (fun _ => rfl) k') k
    have hp1_eq : (Tm.papp p.dshift (.var 0)).dsubst1 .one = .papp p .one := by
      simp only [Tm.dsubst1, Tm.dsubst, Tm.dsubst1_dshift, Dim.subst, DSub.single, Fin.cases_zero]
    rw [hy_eq, hp1_eq] at h'
    have hpo := TmEq.papp_one hp; rw [Ty.dsubst1_dshift] at hpo
    exact h'.trans hpo
  have hy1_ty : HasType S Φ Γ (y.dsubst1 .one) A := by
    have h' := hy.dsubst1 .one; rw [Ty.dsubst1_dshift] at h'; exact h'
  have hq1_ty : HasType S Φ Γ (q.dsubst1 .one) (.id A a0 (y.dsubst1 .one)) := by
    have h' := hq.dsubst1 .one
    simpa only [Ty.dsubst, Ty.dsubst1_dshift, Tm.dsubst1_dshift] using h'
  have hq1 : TmEq S Φ Γ (q.dsubst1 .one) (.idIn φ p) (.id A a0 (y.dsubst1 .one)) := by
    have hq_sub : q.dsubst1 .one =
        .idIn (.cor φ (.ceq .one .zero)) (.plam (h.dsubst (DSub.lift (DSub.single .one)))) := by
      simp only [q, φ_i, Tm.dsubst1, Tm.dsubst, Cof.dsubst, Cof.dsubst1_dshift, Dim.subst, DSub.single, Fin.cases_zero]
    rw [hq_sub]
    have hφ1_eq : CofEq Φ (.cor φ (.ceq .one .zero)) φ :=
      ⟨.or_elim (.head _ _) (.absurd (.symm (.head _ _))) (.head _ _), .or_l (.head _ _)⟩
    have hplam1_ty : HasType S Φ Γ (.plam (h.dsubst (DSub.lift (DSub.single .one))))
        (.pathP A.dshift a0 (y.dsubst1 .one)) := by
      have h' := hplam_h.dsubst1 .one
      simpa only [Tm.dsubst, Ty.dsubst, ty_dshift2_lift_single A .one, Tm.dsubst1_dshift] using h'
    have hp_y1 : HasType S Φ Γ p (.pathP A.dshift a0 (y.dsubst1 .one)) :=
      .conv hp (.pathP (.refl hA.dshift) (by rw [Ty.dsubst1_dshift]; exact .refl h0)
        (by rw [Ty.dsubst1_dshift]; exact hy1.sym))
    have hplam1_eq : TmEq S Φ Γ (.plam (h.dsubst (DSub.lift (DSub.single .one)))) p
        (.pathP A.dshift a0 (y.dsubst1 .one)) := by
      refine .pathP_eta hplam1_ty hp_y1 ?_
      have hbeta : TmEq S Φ.dshift Γ.dshift
          (.papp (Tm.plam (h.dsubst (DSub.lift (DSub.single .one)))).dshift (.var 0))
          (h.dsubst (DSub.lift (DSub.single .one))) A.dshift := by
        have hb0 : HasType S Φ.dshift Γ.dshift (h.dsubst (DSub.lift (DSub.single .one))) A.dshift := by
          have hs := hh.dsubst (DSub.lift (DSub.single .one))
          rw [FaceCtx.dshift_dsubst, faceCtx_dsubst1_dshift,
            ctx_dshift2_lift_single Γ .one, ty_dshift2_lift_single A .one] at hs
          exact hs
        have hb0_ds := hb0.dsubst (DSub.lift DSub.shift)
        rw [FaceCtx.dshift_dsubst, ctx_dshift_lift_dshift, ty_dshift_lift_dshift] at hb0_ds
        have hh0_1 : TmEq S Φ Γ ((h.dsubst (DSub.lift (DSub.single .one))).dsubst1 .zero) a0 (A.dshift.dsubst1 .zero) := by
          have h1' := hh0.dsubst1 .one
          rw [Ty.dsubst1_dshift] at h1' ⊢
          simpa only [Tm.dsubst1_dsubst, Tm.dsubst1_dshift, Dim.subst, Ty.dsubst1_dshift] using h1'
        have hh1_1 : TmEq S Φ Γ ((h.dsubst (DSub.lift (DSub.single .one))).dsubst1 .one) (y.dsubst1 .one) (A.dshift.dsubst1 .one) := by
          have h1' := hh1.dsubst1 .one
          rw [Ty.dsubst1_dshift] at h1' ⊢
          simpa only [Tm.dsubst1_dsubst, Dim.subst, Ty.dsubst1_dshift] using h1'
        have h' := TmEq.papp_plam (.var 0) hA.dshift.dshift hb0_ds
          (by have hs := hh0_1.dshift; rw [tm_dshift_lift_dsubst1_zero, Ty.dsubst1_dshift] at hs; simpa only [Ty.dsubst1_dshift] using hs)
          (by have hs := hh1_1.dshift; rw [tm_dshift_lift_dsubst1_one, Ty.dsubst1_dshift] at hs; simpa only [Ty.dsubst1_dshift] using hs)
        rw [tm_dshift_lift_dsubst1_var0, Ty.dsubst1_dshift] at h'; exact h'
      exact hbeta.trans hh_i1
    have hconst1 : TmEq S ((Cof.cor φ (.ceq .one .zero)).dshift :: Φ.dshift) Γ.dshift
        (.papp (Tm.plam (h.dsubst (DSub.lift (DSub.single .one)))).dshift (.var 0)) a0.dshift A.dshift := by
      have h' := hq_const.dsubst (DSub.lift (DSub.single .one))
      rw [faceCtx_dsubst_cons, Cof.dsubst_dshift, FaceCtx.dshift_dsubst, faceCtx_dsubst1_dshift,
        ctx_dshift2_lift_single Γ .one, ty_dshift2_lift_single A .one, tm_dshift2_lift_single a0 .one] at h'
      have hφ1s : φ_i.dsubst (DSub.single .one) = .cor φ (.ceq .one .zero) := by
        simp only [φ_i, Cof.dsubst, Cof.dsubst1_dshift, Dim.subst, DSub.single, Fin.cases_zero]
      rw [hφ1s] at h'
      have hplam_eq : (Tm.papp (Tm.plam h).dshift (.var 0)).dsubst (DSub.lift (DSub.single .one)) =
          .papp (Tm.plam (h.dsubst (DSub.lift (DSub.single .one)))).dshift (.var 0) := by
        simp only [Tm.dsubst, Tm.dshift, Tm.dsubst_comp, Dim.subst, DSub.lift, Fin.cases_zero]
        congr 1; congr 1; congr 1
        funext k; refine Fin.cases rfl (fun k' => Fin.cases rfl (fun _ => rfl) k') k
      rw [hplam_eq] at h'; exact h'
    exact .idIn_cong hA h0 hy1_ty hφ1_eq hplam1_eq hconst1
  have hTy1 : TyEq S Φ Γ (C.tsubst2 (y.dsubst1 .one) (q.dsubst1 .one)) (C.tsubst2 a1 (.idIn φ p)) :=
    TyEq.tsubst2_cong hΓ hC hy1_ty (by rw [ty_id_motive_tsubst1]; exact hq1_ty) hy1
      (by rw [ty_id_motive_tsubst1]; exact hq1)
  exact .conv hcom_res hTy1

end Feijoa.Rules
