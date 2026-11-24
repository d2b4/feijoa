import Feijoa.Rules.Inversion.KanReduct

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
      simp only [Tm.dsubst1, Tm.dsubst, Ty.dsubst_comp, DSub.lift_single_wk1, Ty.dsubst_id,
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
      simp only [Tm.dsubst1, Tm.dsubst, Ty.dsubst_comp, DSub.lift_single_wk1, Ty.dsubst_id,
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
      simp only [Tm.dsubst1, Tm.dsubst, Ty.dsubst_comp, DSub.lift_single_wk1, Ty.dsubst_id,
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
      simp only [Tm.dsubst1, Tm.dsubst, Ty.dsubst_comp, DSub.lift_single_wk1, Ty.dsubst_id,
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

end Feijoa.Rules
