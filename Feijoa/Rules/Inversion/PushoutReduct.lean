module

public import Feijoa.Rules.Inversion.QuotReduct

@[expose] public section

namespace Feijoa.Rules

open Feijoa.Syntax

/-! ## `F6b` Homotopy Pushout (`Pushout A B C f g`) Reduct & Congruence Presupposition -/

theorem SubValid.inlPSub {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B C : Ty d n} {f g : Tm d n}
    (hA : TyWf S Φ Γ A) (hB : TyWf S Φ Γ B) (hC : TyWf S Φ Γ C)
    (hf : HasType S Φ Γ f (.pi C A.tshift))
    (hg : HasType S Φ Γ g (.pi C B.tshift)) :
    SubValid S Φ (.snoc Γ A) (.snoc Γ (.pushout A B C f g)) TSub.inlPSub := by
  have hΓ := hA.ctxWf
  have hΓA : CtxWf S Φ (.snoc Γ A) := .snoc hΓ hA
  intro x
  refine Fin.cases ?_ (fun j => ?_) x
  · change HasType S Φ (.snoc Γ A) (.inlP (.var 0)) ((Ty.pushout A B C f g).tshift.tsubst TSub.inlPSub)
    have hty : (Ty.pushout A B C f g).tshift.tsubst TSub.inlPSub = (Ty.pushout A B C f g).tshift := by
      rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift _
    rw [hty]
    have hAt := hA.tshift hΓ hA
    have hBt := hA.tshift hΓ hB
    have hCt := hA.tshift hΓ hC
    have hft : HasType S Φ (.snoc Γ A) f.tshift (.pi C.tshift A.tshift.tshift) := by
      have h := hf.tshift hΓ hA
      simpa only [Ty.tshift, Ty.tren, Ty.tren_comp, TRen.shift_lift] using h
    have hgt : HasType S Φ (.snoc Γ A) g.tshift (.pi C.tshift B.tshift.tshift) := by
      have h := hg.tshift hΓ hA
      simpa only [Ty.tshift, Ty.tren, Ty.tren_comp, TRen.shift_lift] using h
    exact .inlP hAt hBt hCt hft hgt (.var hΓA 0)
  · change HasType S Φ (.snoc Γ A) (.var j.succ) ((Γ.lookup j).tshift.tsubst TSub.inlPSub)
    have hty : (Γ.lookup j).tshift.tsubst TSub.inlPSub = (Γ.lookup j).tshift := by
      rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift _
    rw [hty]
    exact .var hΓA j.succ

theorem SubValid.inrPSub {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B C : Ty d n} {f g : Tm d n}
    (hA : TyWf S Φ Γ A) (hB : TyWf S Φ Γ B) (hC : TyWf S Φ Γ C)
    (hf : HasType S Φ Γ f (.pi C A.tshift))
    (hg : HasType S Φ Γ g (.pi C B.tshift)) :
    SubValid S Φ (.snoc Γ B) (.snoc Γ (.pushout A B C f g)) TSub.inrPSub := by
  have hΓ := hA.ctxWf
  have hΓB : CtxWf S Φ (.snoc Γ B) := .snoc hΓ hB
  intro x
  refine Fin.cases ?_ (fun j => ?_) x
  · change HasType S Φ (.snoc Γ B) (.inrP (.var 0)) ((Ty.pushout A B C f g).tshift.tsubst TSub.inrPSub)
    have hty : (Ty.pushout A B C f g).tshift.tsubst TSub.inrPSub = (Ty.pushout A B C f g).tshift := by
      rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift _
    rw [hty]
    have hAt := hB.tshift hΓ hA
    have hBt := hB.tshift hΓ hB
    have hCt := hB.tshift hΓ hC
    have hft : HasType S Φ (.snoc Γ B) f.tshift (.pi C.tshift A.tshift.tshift) := by
      have h := hf.tshift hΓ hB
      simpa only [Ty.tshift, Ty.tren, Ty.tren_comp, TRen.shift_lift] using h
    have hgt : HasType S Φ (.snoc Γ B) g.tshift (.pi C.tshift B.tshift.tshift) := by
      have h := hg.tshift hΓ hB
      simpa only [Ty.tshift, Ty.tren, Ty.tren_comp, TRen.shift_lift] using h
    exact .inrP hAt hBt hCt hft hgt (.var hΓB 0)
  · change HasType S Φ (.snoc Γ B) (.var j.succ) ((Γ.lookup j).tshift.tsubst TSub.inrPSub)
    have hty : (Γ.lookup j).tshift.tsubst TSub.inrPSub = (Γ.lookup j).tshift := by
      rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift _
    rw [hty]
    exact .var hΓB j.succ

theorem SubValid.appVarSub {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A C : Ty d n} {f : Tm d n}
    (hC : TyWf S Φ Γ C)
    (hf : HasType S Φ Γ f (.pi C A.tshift)) :
    SubValid S Φ (.snoc Γ C) (.snoc Γ A) (TSub.appVarSub f) := by
  have hΓ := hC.ctxWf
  have hΓC : CtxWf S Φ (.snoc Γ C) := .snoc hΓ hC
  intro x
  refine Fin.cases ?_ (fun j => ?_) x
  · change HasType S Φ (.snoc Γ C) (.app f.tshift (.var 0)) (A.tshift.tsubst (TSub.appVarSub f))
    have hty : A.tshift.tsubst (TSub.appVarSub f) = A.tshift := by
      rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift _
    rw [hty]
    have hft : HasType S Φ (.snoc Γ C) f.tshift (.pi C.tshift A.tshift.tshift) := by
      have h := hf.tshift hΓ hC
      simpa only [Ty.tshift, Ty.tren, Ty.tren_comp, TRen.shift_lift] using h
    have happ := HasType.app hft (.var hΓC 0)
    rw [ty_tshift_tsubst1] at happ
    exact happ
  · change HasType S Φ (.snoc Γ C) (.var j.succ) ((Γ.lookup j).tshift.tsubst (TSub.appVarSub f))
    have hty : (Γ.lookup j).tshift.tsubst (TSub.appVarSub f) = (Γ.lookup j).tshift := by
      rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift _
    rw [hty]
    exact .var hΓC j.succ

theorem SubValid.gluePSub {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B C : Ty d n} {f g : Tm d n}
    (hA : TyWf S Φ Γ A) (hB : TyWf S Φ Γ B) (hC : TyWf S Φ Γ C)
    (hf : HasType S Φ Γ f (.pi C A.tshift))
    (hg : HasType S Φ Γ g (.pi C B.tshift)) :
    SubValid S Φ.dshift (.snoc Γ.dshift C.dshift)
      (.snoc Γ.dshift (.pushout A.dshift B.dshift C.dshift f.dshift g.dshift))
      (TSub.gluePSub f g) := by
  have hΓ := hA.ctxWf
  have hΓd := hΓ.dshift
  have hAd := hA.dshift
  have hBd := hB.dshift
  have hCd := hC.dshift
  have hΓC : CtxWf S Φ.dshift (.snoc Γ.dshift C.dshift) := .snoc hΓd hCd
  have hfd : HasType S Φ.dshift Γ.dshift f.dshift (.pi C.dshift A.dshift.tshift) := by
    have h := hf.dshift
    simpa only [Ty.dshift, Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] using h
  have hgd : HasType S Φ.dshift Γ.dshift g.dshift (.pi C.dshift B.dshift.tshift) := by
    have h := hg.dshift
    simpa only [Ty.dshift, Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] using h
  intro x
  refine Fin.cases ?_ (fun j => ?_) x
  · change HasType S Φ.dshift (.snoc Γ.dshift C.dshift)
      (.glueP f.dshift.tshift g.dshift.tshift (.var 0) (.var 0))
      ((Ty.pushout A.dshift B.dshift C.dshift f.dshift g.dshift).tshift.tsubst (TSub.gluePSub f g))
    have hty : (Ty.pushout A.dshift B.dshift C.dshift f.dshift g.dshift).tshift.tsubst (TSub.gluePSub f g) =
        (Ty.pushout A.dshift B.dshift C.dshift f.dshift g.dshift).tshift := by
      rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift _
    rw [hty]
    have hAt := hCd.tshift hΓd hAd
    have hBt := hCd.tshift hΓd hBd
    have hCt := hCd.tshift hΓd hCd
    have hft : HasType S Φ.dshift (.snoc Γ.dshift C.dshift) f.dshift.tshift
        (.pi C.dshift.tshift A.dshift.tshift.tshift) := by
      have h := hfd.tshift hΓd hCd
      simpa only [Ty.tshift, Ty.tren, Ty.tren_comp, TRen.shift_lift] using h
    have hgt : HasType S Φ.dshift (.snoc Γ.dshift C.dshift) g.dshift.tshift
        (.pi C.dshift.tshift B.dshift.tshift.tshift) := by
      have h := hgd.tshift hΓd hCd
      simpa only [Ty.tshift, Ty.tren, Ty.tren_comp, TRen.shift_lift] using h
    exact .glueP (.var 0) hAt hBt hCt hft hgt (.var hΓC 0)
  · change HasType S Φ.dshift (.snoc Γ.dshift C.dshift) (.var j.succ)
      ((Γ.dshift.lookup j).tshift.tsubst (TSub.gluePSub f g))
    have hty : (Γ.dshift.lookup j).tshift.tsubst (TSub.gluePSub f g) = (Γ.dshift.lookup j).tshift := by
      rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift _
    rw [hty]
    exact .var hΓC j.succ

theorem ty_tsubst_inlPSub_tsubst1 {d n : Nat} (M : Ty d (n + 1)) (a : Tm d n) :
    (M.tsubst TSub.inlPSub).tsubst1 a = M.tsubst1 (.inlP a) := by
  rw [Ty.tsubst1, Ty.tsubst1, Ty.tsubst_comp]
  congr 1; funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem ty_tsubst_inrPSub_tsubst1 {d n : Nat} (M : Ty d (n + 1)) (b : Tm d n) :
    (M.tsubst TSub.inrPSub).tsubst1 b = M.tsubst1 (.inrP b) := by
  rw [Ty.tsubst1, Ty.tsubst1, Ty.tsubst_comp]
  congr 1; funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem ty_tsubst_gluePSub_dsubst1_tsubst1 {d n : Nat} (M : Ty d (n + 1)) (f g c : Tm d n) (r : Dim d) :
    ((M.dshift.tsubst (TSub.gluePSub f g)).dsubst1 r).tsubst1 c = M.tsubst1 (.glueP f g c r) := by
  rw [Ty.dsubst1, Ty.tsubst_dsubst_comm, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id,
    Ty.tsubst1, Ty.tsubst1, Ty.tsubst_comp]
  congr 1; funext x; refine Fin.cases ?_ (fun _ => rfl) x
  simp only [TSub.comp, TSub.single, TSub.dsubst, TSub.gluePSub, Fin.cases_zero,
    Tm.dsubst, Tm.tsubst, Tm.dshift, Tm.tshift, Tm.dsubst_tren_comm, Tm.dsubst_comp,
    DSub.single_shift, Tm.dsubst_id, Dim.subst_var, Tm.tsubst_tren]
  change (Tm.tsubst (fun z => TSub.single c (TRen.shift z)) f).glueP
    (Tm.tsubst (fun z => TSub.single c (TRen.shift z)) g) c r = _
  have hs : (fun z => TSub.single c (TRen.shift z)) = TSub.id := by funext z; rfl
  rw [hs, Tm.tsubst_id, Tm.tsubst_id]

theorem ty_gluePSub_zero_tyEq {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B C : Ty d n} {f g : Tm d n} {M : Ty d (n + 1)}
    (hA : TyWf S Φ Γ A) (hB : TyWf S Φ Γ B) (hC : TyWf S Φ Γ C)
    (hf : HasType S Φ Γ f (.pi C A.tshift))
    (hg : HasType S Φ Γ g (.pi C B.tshift))
    (hM : TyWf S Φ (.snoc Γ (.pushout A B C f g)) M) :
    TyEq S Φ (.snoc Γ C)
      ((M.dshift.tsubst (TSub.gluePSub f g)).dsubst1 .zero)
      ((M.tsubst TSub.inlPSub).tsubst (TSub.appVarSub f)) := by
  have hΓ := hA.ctxWf
  have hΓC : CtxWf S Φ (.snoc Γ C) := .snoc hΓ hC
  have hAt := hC.tshift hΓ hA
  have hBt := hC.tshift hΓ hB
  have hCt := hC.tshift hΓ hC
  have hft : HasType S Φ (.snoc Γ C) f.tshift (.pi C.tshift A.tshift.tshift) := by
    have h := hf.tshift hΓ hC
    simpa only [Ty.tshift, Ty.tren, Ty.tren_comp, TRen.shift_lift] using h
  have hgt : HasType S Φ (.snoc Γ C) g.tshift (.pi C.tshift B.tshift.tshift) := by
    have h := hg.tshift hΓ hC
    simpa only [Ty.tshift, Ty.tren, Ty.tren_comp, TRen.shift_lift] using h
  rw [Ty.dsubst1, Ty.tsubst_dsubst_comm, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id,
    Ty.tsubst_comp]
  have hV : SubValid S Φ (.snoc Γ C) (.snoc Γ (.pushout A B C f g))
      (TSub.dsubst (DSub.single .zero) (TSub.gluePSub f g)) := by
    intro x
    refine Fin.cases ?_ (fun j => ?_) x
    · change HasType S Φ (.snoc Γ C)
        ((Tm.glueP f.dshift.tshift g.dshift.tshift (.var 0) (.var 0)).dsubst (DSub.single .zero))
        ((Ty.pushout A B C f g).tshift.tsubst (TSub.dsubst (DSub.single .zero) (TSub.gluePSub f g)))
      have hty : (Ty.pushout A B C f g).tshift.tsubst (TSub.dsubst (DSub.single .zero) (TSub.gluePSub f g)) =
          (Ty.pushout A B C f g).tshift := by
        rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift _
      rw [hty]
      simp only [Tm.dsubst, Tm.dshift, Tm.tshift, Tm.dsubst_tren_comm, Tm.dsubst_comp,
        DSub.single_shift, Tm.dsubst_id, Dim.subst_var]
      exact .glueP .zero hAt hBt hCt hft hgt (.var hΓC 0)
    · change HasType S Φ (.snoc Γ C) (.var j.succ)
        ((Γ.lookup j).tshift.tsubst (TSub.dsubst (DSub.single .zero) (TSub.gluePSub f g)))
      have hty : (Γ.lookup j).tshift.tsubst (TSub.dsubst (DSub.single .zero) (TSub.gluePSub f g)) =
          (Γ.lookup j).tshift := by
        rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift _
      rw [hty]
      exact .var hΓC j.succ
  have hEq : SubEq S Φ (.snoc Γ C) (.snoc Γ (.pushout A B C f g))
      (TSub.dsubst (DSub.single .zero) (TSub.gluePSub f g))
      (TSub.comp (TSub.appVarSub f) TSub.inlPSub) := by
    intro x
    refine Fin.cases ?_ (fun j => ?_) x
    · change TmEq S Φ (.snoc Γ C)
        ((Tm.glueP f.dshift.tshift g.dshift.tshift (.var 0) (.var 0)).dsubst (DSub.single .zero))
        ((Tm.inlP (.var 0)).tsubst (TSub.appVarSub f))
        ((Ty.pushout A B C f g).tshift.tsubst (TSub.dsubst (DSub.single .zero) (TSub.gluePSub f g)))
      have hty : (Ty.pushout A B C f g).tshift.tsubst (TSub.dsubst (DSub.single .zero) (TSub.gluePSub f g)) =
          (Ty.pushout A B C f g).tshift := by
        rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift _
      rw [hty]
      simp only [Tm.dsubst, Tm.tsubst, Tm.dshift, Tm.tshift, Tm.dsubst_tren_comm, Tm.dsubst_comp,
        DSub.single_shift, Tm.dsubst_id, Dim.subst_var, TSub.appVarSub, Fin.cases_zero]
      exact .glueP_zero hAt hBt hCt hft hgt (.var hΓC 0)
    · change TmEq S Φ (.snoc Γ C) (.var j.succ) (.var j.succ)
        ((Γ.lookup j).tshift.tsubst (TSub.dsubst (DSub.single .zero) (TSub.gluePSub f g)))
      have hty : (Γ.lookup j).tshift.tsubst (TSub.dsubst (DSub.single .zero) (TSub.gluePSub f g)) =
          (Γ.lookup j).tshift := by
        rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift _
      rw [hty]
      exact .refl (.var hΓC j.succ)
  exact hM.tsubst_cong hΓC hV hEq

theorem ty_gluePSub_one_tyEq {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B C : Ty d n} {f g : Tm d n} {M : Ty d (n + 1)}
    (hA : TyWf S Φ Γ A) (hB : TyWf S Φ Γ B) (hC : TyWf S Φ Γ C)
    (hf : HasType S Φ Γ f (.pi C A.tshift))
    (hg : HasType S Φ Γ g (.pi C B.tshift))
    (hM : TyWf S Φ (.snoc Γ (.pushout A B C f g)) M) :
    TyEq S Φ (.snoc Γ C)
      ((M.dshift.tsubst (TSub.gluePSub f g)).dsubst1 .one)
      ((M.tsubst TSub.inrPSub).tsubst (TSub.appVarSub g)) := by
  have hΓ := hA.ctxWf
  have hΓC : CtxWf S Φ (.snoc Γ C) := .snoc hΓ hC
  have hAt := hC.tshift hΓ hA
  have hBt := hC.tshift hΓ hB
  have hCt := hC.tshift hΓ hC
  have hft : HasType S Φ (.snoc Γ C) f.tshift (.pi C.tshift A.tshift.tshift) := by
    have h := hf.tshift hΓ hC
    simpa only [Ty.tshift, Ty.tren, Ty.tren_comp, TRen.shift_lift] using h
  have hgt : HasType S Φ (.snoc Γ C) g.tshift (.pi C.tshift B.tshift.tshift) := by
    have h := hg.tshift hΓ hC
    simpa only [Ty.tshift, Ty.tren, Ty.tren_comp, TRen.shift_lift] using h
  rw [Ty.dsubst1, Ty.tsubst_dsubst_comm, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id,
    Ty.tsubst_comp]
  have hV : SubValid S Φ (.snoc Γ C) (.snoc Γ (.pushout A B C f g))
      (TSub.dsubst (DSub.single .one) (TSub.gluePSub f g)) := by
    intro x
    refine Fin.cases ?_ (fun j => ?_) x
    · change HasType S Φ (.snoc Γ C)
        ((Tm.glueP f.dshift.tshift g.dshift.tshift (.var 0) (.var 0)).dsubst (DSub.single .one))
        ((Ty.pushout A B C f g).tshift.tsubst (TSub.dsubst (DSub.single .one) (TSub.gluePSub f g)))
      have hty : (Ty.pushout A B C f g).tshift.tsubst (TSub.dsubst (DSub.single .one) (TSub.gluePSub f g)) =
          (Ty.pushout A B C f g).tshift := by
        rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift _
      rw [hty]
      simp only [Tm.dsubst, Tm.dshift, Tm.tshift, Tm.dsubst_tren_comm, Tm.dsubst_comp,
        DSub.single_shift, Tm.dsubst_id, Dim.subst_var]
      exact .glueP .one hAt hBt hCt hft hgt (.var hΓC 0)
    · change HasType S Φ (.snoc Γ C) (.var j.succ)
        ((Γ.lookup j).tshift.tsubst (TSub.dsubst (DSub.single .one) (TSub.gluePSub f g)))
      have hty : (Γ.lookup j).tshift.tsubst (TSub.dsubst (DSub.single .one) (TSub.gluePSub f g)) =
          (Γ.lookup j).tshift := by
        rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift _
      rw [hty]
      exact .var hΓC j.succ
  have hEq : SubEq S Φ (.snoc Γ C) (.snoc Γ (.pushout A B C f g))
      (TSub.dsubst (DSub.single .one) (TSub.gluePSub f g))
      (TSub.comp (TSub.appVarSub g) TSub.inrPSub) := by
    intro x
    refine Fin.cases ?_ (fun j => ?_) x
    · change TmEq S Φ (.snoc Γ C)
        ((Tm.glueP f.dshift.tshift g.dshift.tshift (.var 0) (.var 0)).dsubst (DSub.single .one))
        ((Tm.inrP (.var 0)).tsubst (TSub.appVarSub g))
        ((Ty.pushout A B C f g).tshift.tsubst (TSub.dsubst (DSub.single .one) (TSub.gluePSub f g)))
      have hty : (Ty.pushout A B C f g).tshift.tsubst (TSub.dsubst (DSub.single .one) (TSub.gluePSub f g)) =
          (Ty.pushout A B C f g).tshift := by
        rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift _
      rw [hty]
      simp only [Tm.dsubst, Tm.tsubst, Tm.dshift, Tm.tshift, Tm.dsubst_tren_comm, Tm.dsubst_comp,
        DSub.single_shift, Tm.dsubst_id, Dim.subst_var, TSub.appVarSub, Fin.cases_zero]
      exact .glueP_one hAt hBt hCt hft hgt (.var hΓC 0)
    · change TmEq S Φ (.snoc Γ C) (.var j.succ) (.var j.succ)
        ((Γ.lookup j).tshift.tsubst (TSub.dsubst (DSub.single .one) (TSub.gluePSub f g)))
      have hty : (Γ.lookup j).tshift.tsubst (TSub.dsubst (DSub.single .one) (TSub.gluePSub f g)) =
          (Γ.lookup j).tshift := by
        rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift _
      rw [hty]
      exact .refl (.var hΓC j.succ)
  exact hM.tsubst_cong hΓC hV hEq

theorem pushoutRecFhcomReduct_hasType {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B C : Ty d n} {f g : Tm d n} {M : Ty d (n + 1)} {fl fr : Tm d (n + 1)}
    {fg : Tm (d + 1) (n + 1)} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {a : Tm d n}
    (hA : TyWf S Φ Γ A) (hB : TyWf S Φ Γ B) (hC : TyWf S Φ Γ C)
    (hf : HasType S Φ Γ f (.pi C A.tshift))
    (hg : HasType S Φ Γ g (.pi C B.tshift))
    (hM : TyWf S Φ (.snoc Γ (.pushout A B C f g)) M)
    (hfl : HasType S Φ (.snoc Γ A) fl (M.tsubst TSub.inlPSub))
    (hfr : HasType S Φ (.snoc Γ B) fr (M.tsubst TSub.inrPSub))
    (hfg : HasType S Φ.dshift (.snoc Γ.dshift C.dshift) fg (M.dshift.tsubst (TSub.gluePSub f g)))
    (hfg0 : TmEq S Φ (.snoc Γ C) (fg.dsubst1 .zero) (fl.tsubst (TSub.appVarSub f))
      ((M.tsubst TSub.inlPSub).tsubst (TSub.appVarSub f)))
    (hfg1 : TmEq S Φ (.snoc Γ C) (fg.dsubst1 .one) (fr.tsubst (TSub.appVarSub g))
      ((M.tsubst TSub.inrPSub).tsubst (TSub.appVarSub g)))
    (ht : HasType S (φ.dshift :: Φ.dshift) Γ.dshift t (.pushout A.dshift B.dshift C.dshift f.dshift g.dshift))
    (ha : HasType S Φ Γ a (.pushout A B C f g))
    (hcap : TmEq S (φ :: Φ) Γ (t.dsubst1 r) a (.pushout A B C f g)) :
    HasType S Φ Γ (pushoutRecFhcomReduct A B C f g M fl fr fg r r' φ t a)
      (M.tsubst1 (.fhcom (.pushout A B C f g) r r' φ t a)) := by
  have hΓ := hA.ctxWf
  let P := Ty.pushout A B C f g
  let Pd := Ty.pushout A.dshift B.dshift C.dshift f.dshift g.dshift
  let fill := fhcomFill P r φ t a
  let M_line := M.dshift.tsubst1 fill
  let tube := Tm.pushoutRec M.dshift fl.dshift fr.dshift (fg.dsubst DSub.wk1) t
  let cap := Tm.pushoutRec M fl fr fg a
  have hfd : HasType S Φ.dshift Γ.dshift f.dshift (.pi C.dshift A.dshift.tshift) := by
    have h := hf.dshift; simpa only [Ty.dshift, Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] using h
  have hgd : HasType S Φ.dshift Γ.dshift g.dshift (.pi C.dshift B.dshift.tshift) := by
    have h := hg.dshift; simpa only [Ty.dshift, Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] using h
  have tm_wk1_dshift : ∀ {u : Tm d n}, u.dshift.dsubst DSub.wk1 = u.dshift.dshift := fun {u} => by
    simp only [Tm.dshift, Tm.dsubst_comp]; congr 1
  have ht_wk1 : HasType S (φ.dshift.dshift :: Φ.dshift.dshift) Γ.dshift.dshift
      (t.dsubst DSub.wk1) (.pushout A.dshift.dshift B.dshift.dshift C.dshift.dshift f.dshift.dshift g.dshift.dshift) := by
    have h := ht.dsubst DSub.wk1
    rw [faceCtx_wk1_dshift_cons, ctx_wk1_dshift, Ty.dsubst,
      ty_wk1_dshift, ty_wk1_dshift, ty_wk1_dshift, tm_wk1_dshift, tm_wk1_dshift] at h
    exact h
  have ha_ds : HasType S Φ.dshift Γ.dshift a.dshift Pd := ha.dshift
  have hcap_wk1 : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift
      ((t.dsubst DSub.wk1).dsubst1 r.dshift) a.dshift Pd := by
    rw [tm_single_dshift_wk1]; exact hcap.dshift
  have hfill : HasType S Φ.dshift Γ.dshift fill Pd :=
    .fhcom rfl (.pushout hA.dshift hB.dshift hC.dshift hfd hgd) ht_wk1 ha_ds hcap_wk1
  have hM_ds : TyWf S Φ.dshift (.snoc Γ.dshift Pd) M.dshift := hM.dshift
  have hM_line : TyWf S Φ.dshift Γ.dshift M_line := hM_ds.tsubst1 hΓ.dshift hfill
  have hM_line_dsubst1 : ∀ s : Dim d, M_line.dsubst1 s = M.tsubst1 (.fhcom P r s φ t a) := by
    intro s; simp only [M_line, fill, P, ty_tsubst1_dsubst1, Ty.dsubst1_dshift, fhcomFill_dsubst1]
  have hfill_face : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift fill t Pd := by
    have hcut : FaceEntails (φ.dshift.dshift :: FaceCtx.dshift (φ.dshift :: Φ.dshift)) (φ.dshift.dshift :: Φ.dshift.dshift) :=
      (FaceEntails.tail Φ.dshift φ.dshift).lift.cons
    have h := TmEq.fhcom_face (A := Pd) (r' := .var 0) rfl (.head Φ.dshift φ.dshift)
      (.pushout (hA.dshift.faceCons _) (hB.dshift.faceCons _) (hC.dshift.faceCons _)
        (hfd.faceCons _) (hgd.faceCons _))
      (ht_wk1.faceCut hcut) (ha_ds.faceCons _) (hcap_wk1.faceCons _)
    rw [tm_single_var0_wk1] at h; exact h
  have hfill_refl : TmEq S Φ Γ (.fhcom P r r φ t a) a P :=
    .fhcom_refl rfl (.refl r) (.pushout hA hB hC hf hg) ht ha hcap
  have hfl_ds : HasType S Φ.dshift (.snoc Γ.dshift A.dshift) fl.dshift (M.dshift.tsubst TSub.inlPSub) := by
    have h := hfl.dshift; rw [Ty.dshift, Ty.tsubst_dsubst_comm, TSub.inlPSub_dsubst] at h; exact h
  have hfr_ds : HasType S Φ.dshift (.snoc Γ.dshift B.dshift) fr.dshift (M.dshift.tsubst TSub.inrPSub) := by
    have h := hfr.dshift; rw [Ty.dshift, Ty.tsubst_dsubst_comm, TSub.inrPSub_dsubst] at h; exact h
  have hfg_wk1 : HasType S Φ.dshift.dshift (.snoc Γ.dshift.dshift C.dshift.dshift)
      (fg.dsubst DSub.wk1) (M.dshift.dshift.tsubst (TSub.gluePSub f.dshift g.dshift)) := by
    have h := hfg.dsubst DSub.wk1
    have hsub : TSub.dsubst DSub.wk1 (TSub.gluePSub f g) = TSub.gluePSub f.dshift g.dshift :=
      TSub.gluePSub_dsubst_lift DSub.shift f g
    rw [faceCtx_wk1_dshift, Ctx.dsubst, ctx_wk1_dshift, ty_wk1_dshift,
      Ty.tsubst_dsubst_comm, hsub, ty_wk1_dshift] at h
    exact h
  have hfg0_ds : TmEq S Φ.dshift (.snoc Γ.dshift C.dshift)
      ((fg.dsubst DSub.wk1).dsubst1 .zero) (fl.dshift.tsubst (TSub.appVarSub f.dshift))
      ((M.dshift.tsubst TSub.inlPSub).tsubst (TSub.appVarSub f.dshift)) := by
    have h := hfg0.dshift
    rw [Tm.dshift, Tm.dsubst1_dsubst, Tm.dshift, Tm.tsubst_dsubst_comm, TSub.appVarSub_dsubst,
      Ty.dshift, Ty.tsubst_dsubst_comm, TSub.appVarSub_dsubst,
      Ty.tsubst_dsubst_comm, TSub.inlPSub_dsubst] at h
    exact h
  have hfg1_ds : TmEq S Φ.dshift (.snoc Γ.dshift C.dshift)
      ((fg.dsubst DSub.wk1).dsubst1 .one) (fr.dshift.tsubst (TSub.appVarSub g.dshift))
      ((M.dshift.tsubst TSub.inrPSub).tsubst (TSub.appVarSub g.dshift)) := by
    have h := hfg1.dshift
    rw [Tm.dshift, Tm.dsubst1_dsubst, Tm.dshift, Tm.tsubst_dsubst_comm, TSub.appVarSub_dsubst,
      Ty.dshift, Ty.tsubst_dsubst_comm, TSub.appVarSub_dsubst,
      Ty.tsubst_dsubst_comm, TSub.inrPSub_dsubst] at h
    exact h
  have htube0 : HasType S (φ.dshift :: Φ.dshift) Γ.dshift tube (M.dshift.tsubst1 t) :=
    .pushoutRec (hA.dshift.faceCons _) (hB.dshift.faceCons _) (hC.dshift.faceCons _)
      (hfd.faceCons _) (hgd.faceCons _) (hM_ds.faceCons _)
      (hfl_ds.faceCons _) (hfr_ds.faceCons _)
      (hfg_wk1.faceCut (FaceEntails.tail Φ.dshift φ.dshift).lift)
      (hfg0_ds.faceCons _) (hfg1_ds.faceCons _) ht
  have htube : HasType S (φ.dshift :: Φ.dshift) Γ.dshift tube M_line :=
    .conv htube0 (TyEq.tsubst1_cong (hΓ.dshift.faceCons _) (hM_ds.faceCons _) ht hfill_face.sym)
  have hcap_p : HasType S Φ Γ cap (M_line.dsubst1 r) := by
    rw [hM_line_dsubst1 r]
    exact .conv (.pushoutRec hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1 ha)
      (TyEq.tsubst1_cong hΓ hM ha hfill_refl.sym)
  have htube_r : tube.dsubst1 r = .pushoutRec M fl fr fg (t.dsubst1 r) := by
    simp only [tube, Tm.dsubst1, Tm.dsubst, Ty.dshift, Tm.dshift, Ty.dsubst_comp,
      Tm.dsubst_comp, DSub.single_shift, DSub.lift_single_wk1, Ty.dsubst_id, Tm.dsubst_id]
  have hcompat : TmEq S (φ :: Φ) Γ (tube.dsubst1 r) cap (M_line.dsubst1 r) := by
    rw [htube_r, hM_line_dsubst1 r]
    have hcut := (FaceEntails.tail Φ φ).lift
    have h1 : TmEq S (φ :: Φ) Γ (.pushoutRec M fl fr fg (t.dsubst1 r))
        (.pushoutRec M fl fr fg a) (M.tsubst1 (t.dsubst1 r)) :=
      .pushoutRec_cong (hA.faceCons _) (hB.faceCons _) (hC.faceCons _)
        (hf.faceCons _) (hg.faceCons _) (hM.faceCons _) (.refl (hM.faceCons _))
        (.refl (hfl.faceCons _)) (.refl (hfr.faceCons _)) (.refl (hfg.faceCut hcut))
        (hfg0.faceCons _) (hfg1.faceCons _) hcap
    have htr_r : HasType S (φ :: Φ) Γ (t.dsubst1 r) P := by
      have h := ht.dsubst (DSub.single r)
      change HasType S ((φ.dshift.dsubst1 r) :: (Φ.dshift.dsubst (DSub.single r))) _ _ _ at h
      rw [Cof.dsubst1_dshift, faceCtx_dsubst1_dshift] at h
      simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id, Ty.dsubst,
        Ty.dsubst1_dshift, Tm.dsubst1_dshift] at h
      exact h
    have hty1 : TyEq S (φ :: Φ) Γ (M.tsubst1 (t.dsubst1 r)) (M.tsubst1 a) :=
      TyEq.tsubst1_cong (hΓ.faceCons _) (hM.faceCons _) htr_r hcap
    have hty2 : TyEq S (φ :: Φ) Γ (M.tsubst1 a) (M.tsubst1 (.fhcom P r r φ t a)) :=
      TyEq.tsubst1_cong (hΓ.faceCons _) (hM.faceCons _) (ha.faceCons _) (hfill_refl.sym.faceCons _)
    exact .conv h1 (.trans hty1 hty2)
  have hres := HasType.com (r' := r') hM_line htube hcap_p hcompat
  rw [hM_line_dsubst1 r'] at hres
  exact hres

theorem pushoutRec_cong_presup {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B C : Ty d n} {f g : Tm d n}
    {M M' : Ty d (n + 1)} {fl fl' fr fr' : Tm d (n + 1)}
    {fg fg' : Tm (d + 1) (n + 1)} {x x' : Tm d n}
    (hA : TyWf S Φ Γ A) (hB : TyWf S Φ Γ B) (hC : TyWf S Φ Γ C)
    (hf : HasType S Φ Γ f (.pi C A.tshift))
    (hg : HasType S Φ Γ g (.pi C B.tshift))
    (hM1 : TyWf S Φ (.snoc Γ (.pushout A B C f g)) M)
    (hM2 : TyWf S Φ (.snoc Γ (.pushout A B C f g)) M')
    (hMeq : TyEq S Φ (.snoc Γ (.pushout A B C f g)) M M')
    (hfl1 : HasType S Φ (.snoc Γ A) fl (M.tsubst TSub.inlPSub))
    (hfl2 : HasType S Φ (.snoc Γ A) fl' (M.tsubst TSub.inlPSub))
    (hfleq : TmEq S Φ (.snoc Γ A) fl fl' (M.tsubst TSub.inlPSub))
    (hfr1 : HasType S Φ (.snoc Γ B) fr (M.tsubst TSub.inrPSub))
    (hfr2 : HasType S Φ (.snoc Γ B) fr' (M.tsubst TSub.inrPSub))
    (hfreq : TmEq S Φ (.snoc Γ B) fr fr' (M.tsubst TSub.inrPSub))
    (hfg1 : HasType S Φ.dshift (.snoc Γ.dshift C.dshift) fg (M.dshift.tsubst (TSub.gluePSub f g)))
    (hfg2 : HasType S Φ.dshift (.snoc Γ.dshift C.dshift) fg' (M.dshift.tsubst (TSub.gluePSub f g)))
    (hfgeq : TmEq S Φ.dshift (.snoc Γ.dshift C.dshift) fg fg' (M.dshift.tsubst (TSub.gluePSub f g)))
    (hfg0 : TmEq S Φ (.snoc Γ C) (fg.dsubst1 .zero) (fl.tsubst (TSub.appVarSub f))
      ((M.tsubst TSub.inlPSub).tsubst (TSub.appVarSub f)))
    (hfg1_bd : TmEq S Φ (.snoc Γ C) (fg.dsubst1 .one) (fr.tsubst (TSub.appVarSub g))
      ((M.tsubst TSub.inrPSub).tsubst (TSub.appVarSub g)))
    (hx1 : HasType S Φ Γ x (.pushout A B C f g))
    (hx2 : HasType S Φ Γ x' (.pushout A B C f g))
    (hxeq : TmEq S Φ Γ x x' (.pushout A B C f g)) :
    HasType S Φ Γ (.pushoutRec M fl fr fg x) (M.tsubst1 x) ∧
    HasType S Φ Γ (.pushoutRec M' fl' fr' fg' x') (M.tsubst1 x) ∧
    TyWf S Φ Γ (M.tsubst1 x) := by
  have hΓ := hA.ctxWf
  have hMfl : TyEq S Φ (.snoc Γ A) (M.tsubst TSub.inlPSub) (M'.tsubst TSub.inlPSub) :=
    hMeq.tsubst (.snoc hΓ hA) (SubValid.inlPSub hA hB hC hf hg)
  have hMfr : TyEq S Φ (.snoc Γ B) (M.tsubst TSub.inrPSub) (M'.tsubst TSub.inrPSub) :=
    hMeq.tsubst (.snoc hΓ hB) (SubValid.inrPSub hA hB hC hf hg)
  have hMfg : TyEq S Φ.dshift (.snoc Γ.dshift C.dshift)
      (M.dshift.tsubst (TSub.gluePSub f g)) (M'.dshift.tsubst (TSub.gluePSub f g)) :=
    hMeq.dshift.tsubst (.snoc hΓ.dshift hC.dshift) (SubValid.gluePSub hA hB hC hf hg)
  have hM0 : TyEq S Φ (.snoc Γ C)
      ((M.tsubst TSub.inlPSub).tsubst (TSub.appVarSub f))
      ((M'.tsubst TSub.inlPSub).tsubst (TSub.appVarSub f)) :=
    hMfl.tsubst (.snoc hΓ hC) (SubValid.appVarSub hC hf)
  have hM1_bd : TyEq S Φ (.snoc Γ C)
      ((M.tsubst TSub.inrPSub).tsubst (TSub.appVarSub g))
      ((M'.tsubst TSub.inrPSub).tsubst (TSub.appVarSub g)) :=
    hMfr.tsubst (.snoc hΓ hC) (SubValid.appVarSub hC hg)
  have hfg0_eq_fg' : TmEq S Φ (.snoc Γ C) (fg'.dsubst1 .zero) (fg.dsubst1 .zero)
      ((M.tsubst TSub.inlPSub).tsubst (TSub.appVarSub f)) := by
    have h := hfgeq.sym.dsubst (DSub.single .zero)
    rw [faceCtx_dsubst1_dshift, Ctx.dsubst, Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift,
      Ctx.dsubst_id, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id] at h
    exact .conv h (ty_gluePSub_zero_tyEq hA hB hC hf hg hM1)
  have hfl_app : TmEq S Φ (.snoc Γ C) (fl.tsubst (TSub.appVarSub f)) (fl'.tsubst (TSub.appVarSub f))
      ((M.tsubst TSub.inlPSub).tsubst (TSub.appVarSub f)) :=
    hfleq.tsubst (.snoc hΓ hC) (SubValid.appVarSub hC hf)
  have hfg0' : TmEq S Φ (.snoc Γ C) (fg'.dsubst1 .zero) (fl'.tsubst (TSub.appVarSub f))
      ((M'.tsubst TSub.inlPSub).tsubst (TSub.appVarSub f)) :=
    .conv (.trans (.trans hfg0_eq_fg' hfg0) hfl_app) hM0
  have hfg1_eq_fg' : TmEq S Φ (.snoc Γ C) (fg'.dsubst1 .one) (fg.dsubst1 .one)
      ((M.tsubst TSub.inrPSub).tsubst (TSub.appVarSub g)) := by
    have h := hfgeq.sym.dsubst (DSub.single .one)
    rw [faceCtx_dsubst1_dshift, Ctx.dsubst, Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift,
      Ctx.dsubst_id, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id] at h
    exact .conv h (ty_gluePSub_one_tyEq hA hB hC hf hg hM1)
  have hfr_app : TmEq S Φ (.snoc Γ C) (fr.tsubst (TSub.appVarSub g)) (fr'.tsubst (TSub.appVarSub g))
      ((M.tsubst TSub.inrPSub).tsubst (TSub.appVarSub g)) :=
    hfreq.tsubst (.snoc hΓ hC) (SubValid.appVarSub hC hg)
  have hfg1' : TmEq S Φ (.snoc Γ C) (fg'.dsubst1 .one) (fr'.tsubst (TSub.appVarSub g))
      ((M'.tsubst TSub.inrPSub).tsubst (TSub.appVarSub g)) :=
    .conv (.trans (.trans hfg1_eq_fg' hfg1_bd) hfr_app) hM1_bd
  have hTy : TyEq S Φ Γ (M'.tsubst1 x') (M.tsubst1 x) :=
    .trans (hMeq.sym.tsubst hΓ (SubValid.single hΓ hx2)) (TyEq.tsubst1_cong hΓ hM1 hx2 hxeq.sym)
  exact ⟨.pushoutRec hA hB hC hf hg hM1 hfl1 hfr1 hfg1 hfg0 hfg1_bd hx1,
    .conv (.pushoutRec hA hB hC hf hg hM2 (.conv hfl2 hMfl) (.conv hfr2 hMfr)
      (.conv hfg2 hMfg) hfg0' hfg1' hx2) hTy,
    hM1.tsubst1 hΓ hx1⟩

theorem glueP_cong_presup {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B C : Ty d n} {f f' g g' c c' : Tm d n} {r r' : Dim d}
    (hA : TyWf S Φ Γ A) (hB : TyWf S Φ Γ B) (hC : TyWf S Φ Γ C)
    (hf1 : HasType S Φ Γ f (.pi C A.tshift)) (hf2 : HasType S Φ Γ f' (.pi C A.tshift))
    (hfeq : TmEq S Φ Γ f f' (.pi C A.tshift))
    (hg1 : HasType S Φ Γ g (.pi C B.tshift)) (hg2 : HasType S Φ Γ g' (.pi C B.tshift))
    (hgeq : TmEq S Φ Γ g g' (.pi C B.tshift))
    (hc1 : HasType S Φ Γ c C) (hc2 : HasType S Φ Γ c' C) :
    HasType S Φ Γ (.glueP f g c r) (.pushout A B C f g) ∧
    HasType S Φ Γ (.glueP f' g' c' r') (.pushout A B C f g) ∧
    TyWf S Φ Γ (.pushout A B C f g) := by
  have hPeq : TyEq S Φ Γ (.pushout A B C f' g') (.pushout A B C f g) :=
    .pushout (.refl hA) (.refl hB) (.refl hC) hfeq.sym hgeq.sym
  exact ⟨.glueP r hA hB hC hf1 hg1 hc1,
    .conv (.glueP r' hA hB hC hf2 hg2 hc2) hPeq,
    .pushout hA hB hC hf1 hg1⟩

private theorem hasType_coe_p {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {r r' : Dim d} {a : Tm d n}
    (hA : TyWf S Φ.dshift Γ.dshift A) (ha : HasType S Φ Γ a (A.dsubst1 r)) :
    HasType S Φ Γ (Tm.coe A r r' a) (A.dsubst1 r') :=
  .com hA (.abort (.head _ _) (hA.faceCons _)) ha
    (.absurd (.head _ _) (.abort (.head _ _) ((hA.dsubst1 r).faceCons _)) (ha.faceCons _))

private theorem tmEq_coe_refl_p {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {r : Dim d} {a : Tm d n}
    (hA : TyWf S Φ.dshift Γ.dshift A) (ha : HasType S Φ Γ a (A.dsubst1 r)) :
    TmEq S Φ Γ (Tm.coe A r r a) a (A.dsubst1 r) :=
  .com_refl (.refl r) hA (.abort (.head _ _) (hA.faceCons _)) ha
    (.absurd (.head _ _) (.abort (.head _ _) ((hA.dsubst1 r).faceCons _)) (ha.faceCons _))

private theorem ty_wk1_hasType_pi {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A C : Ty (d + 1) n} {f : Tm (d + 1) n}
    (hf : HasType S Φ.dshift Γ.dshift f (.pi C A.tshift)) :
    HasType S Φ.dshift.dshift Γ.dshift.dshift (f.dsubst DSub.wk1)
      (.pi (C.dsubst DSub.wk1) (A.dsubst DSub.wk1).tshift) := by
  have h := hf.dsubst DSub.wk1
  rw [faceCtx_wk1_dshift, ctx_wk1_dshift] at h
  simpa only [Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] using h

theorem hasType_pi_dsubst1 {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A C : Ty (d + 1) n} {f : Tm (d + 1) n} (r : Dim d)
    (hf : HasType S Φ.dshift Γ.dshift f (.pi C A.tshift)) :
    HasType S Φ Γ (f.dsubst1 r) (.pi (C.dsubst1 r) (A.dsubst1 r).tshift) := by
  have h := hf.dsubst1 r
  simpa only [Ty.dsubst1, Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] using h

theorem tmEq_pi_dsubst1 {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A C : Ty (d + 1) n} {f f' : Tm (d + 1) n} (r : Dim d)
    (hf : TmEq S Φ.dshift Γ.dshift f f' (.pi C A.tshift)) :
    TmEq S Φ Γ (f.dsubst1 r) (f'.dsubst1 r) (.pi (C.dsubst1 r) (A.dsubst1 r).tshift) := by
  have h := hf.dsubst1 r
  simpa only [Ty.dsubst1, Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] using h

theorem hasType_pi_dsubst1_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A C : Ty (d + 1) n} {f : Tm (d + 1) n} {r1 r2 : Dim d}
    (hf : HasType S Φ.dshift Γ.dshift f (.pi C A.tshift)) (hr : CofEntails Φ (.ceq r1 r2)) :
    TmEq S Φ Γ (f.dsubst1 r1) (f.dsubst1 r2) (.pi (C.dsubst1 r1) (A.dsubst1 r1).tshift) := by
  have h := hf.dsubst1_cong hr
  simpa only [Ty.dsubst1, Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] using h

theorem coePushoutGlueReduct_hasType {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B C : Ty (d + 1) n} {f g : Tm (d + 1) n} {r r' s : Dim d} {c : Tm d n}
    (hA : TyWf S Φ.dshift Γ.dshift A)
    (hB : TyWf S Φ.dshift Γ.dshift B)
    (hC : TyWf S Φ.dshift Γ.dshift C)
    (hf : HasType S Φ.dshift Γ.dshift f (.pi C A.tshift))
    (hg : HasType S Φ.dshift Γ.dshift g (.pi C B.tshift))
    (hc : HasType S Φ Γ c (C.dsubst1 r)) :
    HasType S Φ Γ (coePushoutGlueReduct A B C f g r r' c s)
      (.pushout (A.dsubst1 r') (B.dsubst1 r') (C.dsubst1 r') (f.dsubst1 r') (g.dsubst1 r')) := by
  let A' := A.dsubst1 r'
  let B' := B.dsubst1 r'
  let C' := C.dsubst1 r'
  let f' := f.dsubst1 r'
  let g' := g.dsubst1 r'
  let P' := Ty.pushout A' B' C' f' g'
  let φ := Cof.cor (.ceq s .zero) (.ceq s .one)
  have hA' : TyWf S Φ Γ A' := hA.dsubst1 r'
  have hB' : TyWf S Φ Γ B' := hB.dsubst1 r'
  have hC' : TyWf S Φ Γ C' := hC.dsubst1 r'
  have hf' : HasType S Φ Γ f' (.pi C' A'.tshift) := hasType_pi_dsubst1 r' hf
  have hg' : HasType S Φ Γ g' (.pi C' B'.tshift) := hasType_pi_dsubst1 r' hg
  have hP' : TyWf S Φ Γ P' := .pushout hA' hB' hC' hf' hg'
  have hA_wk1 : TyWf S Φ.dshift.dshift Γ.dshift.dshift (A.dsubst DSub.wk1) := by
    have h := hA.dsubst DSub.wk1; rw [faceCtx_wk1_dshift, ctx_wk1_dshift] at h; exact h
  have hB_wk1 : TyWf S Φ.dshift.dshift Γ.dshift.dshift (B.dsubst DSub.wk1) := by
    have h := hB.dsubst DSub.wk1; rw [faceCtx_wk1_dshift, ctx_wk1_dshift] at h; exact h
  have hC_wk1 : TyWf S Φ.dshift.dshift Γ.dshift.dshift (C.dsubst DSub.wk1) := by
    have h := hC.dsubst DSub.wk1; rw [faceCtx_wk1_dshift, ctx_wk1_dshift] at h; exact h
  have hf_d : HasType S Φ.dshift Γ.dshift f'.dshift (.pi C'.dshift A'.dshift.tshift) := by
    have h := hf'.dshift; simpa only [Ty.dshift, Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] using h
  have hg_d : HasType S Φ.dshift Γ.dshift g'.dshift (.pi C'.dshift B'.dshift.tshift) := by
    have h := hg'.dshift; simpa only [Ty.dshift, Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] using h
  let cFill := Tm.coe (C.dsubst DSub.wk1) r.dshift (.var 0) c.dshift
  have hcFill : HasType S Φ.dshift Γ.dshift cFill C := by
    have h := hasType_coe_p (r := r.dshift) (r' := .var 0) hC_wk1 (by rw [ty_single_dshift_wk1]; exact hc.dshift)
    rw [ty_single_var0_wk1] at h; exact h
  have hfcFill : HasType S Φ.dshift Γ.dshift (.app f cFill) A := by
    have h := HasType.app hf hcFill; rw [ty_tshift_tsubst1] at h; exact h
  have hgcFill : HasType S Φ.dshift Γ.dshift (.app g cFill) B := by
    have h := HasType.app hg hcFill; rw [ty_tshift_tsubst1] at h; exact h
  have hcoeA : HasType S Φ.dshift Γ.dshift (Tm.coe (A.dsubst DSub.wk1) (.var 0) r'.dshift (.app f cFill)) A'.dshift := by
    have h := hasType_coe_p (r := .var 0) (r' := r'.dshift) hA_wk1 (by rw [ty_single_var0_wk1]; exact hfcFill)
    rw [ty_single_dshift_wk1] at h; exact h
  have hcoeB : HasType S Φ.dshift Γ.dshift (Tm.coe (B.dsubst DSub.wk1) (.var 0) r'.dshift (.app g cFill)) B'.dshift := by
    have h := hasType_coe_p (r := .var 0) (r' := r'.dshift) hB_wk1 (by rw [ty_single_var0_wk1]; exact hgcFill)
    rw [ty_single_dshift_wk1] at h; exact h
  have htubeL : HasType S Φ.dshift Γ.dshift
      (.inlP (Tm.coe (A.dsubst DSub.wk1) (.var 0) r'.dshift (.app f cFill))) P'.dshift :=
    .inlP hA'.dshift hB'.dshift hC'.dshift hf_d hg_d hcoeA
  have htubeR : HasType S Φ.dshift Γ.dshift
      (.inrP (Tm.coe (B.dsubst DSub.wk1) (.var 0) r'.dshift (.app g cFill))) P'.dshift :=
    .inrP hA'.dshift hB'.dshift hC'.dshift hf_d hg_d hcoeB
  have hbot_d : CofEntails ((.ceq s.dshift .zero) :: (.ceq s.dshift .one) :: (φ.dshift :: Φ.dshift)) .cbot :=
    CofEntails.trans (.symm (.head _ _)) (.hyp (.tail _ (.head _)))
  have htube : HasType S (φ.dshift :: Φ.dshift) Γ.dshift
      (.split (.ceq s.dshift .zero) (.inlP (Tm.coe (A.dsubst DSub.wk1) (.var 0) r'.dshift (.app f cFill)))
              (.ceq s.dshift .one)  (.inrP (Tm.coe (B.dsubst DSub.wk1) (.var 0) r'.dshift (.app g cFill))))
      P'.dshift :=
    .split (.head Φ.dshift φ.dshift) (hP'.dshift.faceCons _)
      (htubeL.faceCons _ |>.faceCons _) (htubeR.faceCons _ |>.faceCons _)
      (.absurd hbot_d (htubeL.faceCons _ |>.faceCons _ |>.faceCons _) (htubeR.faceCons _ |>.faceCons _ |>.faceCons _))
  have hc_coe : HasType S Φ Γ (Tm.coe C r r' c) C' := hasType_coe_p hC hc
  have hcap : HasType S Φ Γ (.glueP f' g' (Tm.coe C r r' c) s) P' :=
    .glueP s hA' hB' hC' hf' hg' hc_coe
  have htube_dsubst1 :
      (Tm.split (.ceq s.dshift .zero) (.inlP (Tm.coe (A.dsubst DSub.wk1) (.var 0) r'.dshift (.app f cFill)))
                (.ceq s.dshift .one)  (.inrP (Tm.coe (B.dsubst DSub.wk1) (.var 0) r'.dshift (.app g cFill)))).dsubst1 r' =
      Tm.split (.ceq s .zero) (.inlP (Tm.coe A r' r' (.app f' (Tm.coe C r r' c))))
               (.ceq s .one)  (.inrP (Tm.coe B r' r' (.app g' (Tm.coe C r r' c)))) := by
    simp only [cFill, f', g', Tm.dsubst1, Tm.coe, Tm.dsubst, Cof.dsubst,
      Ty.dsubst_comp, DSub.lift_single_wk1, Ty.dsubst_id, Tm.dsubst_comp, DSub.single_shift,
      Tm.dsubst_id, Dim.dsubst1_dshift, Dim.subst_var, Dim.subst_zero, Dim.subst_one]
    rfl
  have hfc_coe : HasType S Φ Γ (.app f' (Tm.coe C r r' c)) A' := by
    have h := HasType.app hf' hc_coe; rw [ty_tshift_tsubst1] at h; exact h
  have hgc_coe : HasType S Φ Γ (.app g' (Tm.coe C r r' c)) B' := by
    have h := HasType.app hg' hc_coe; rw [ty_tshift_tsubst1] at h; exact h
  have hL_ty : HasType S Φ Γ (.inlP (Tm.coe A r' r' (.app f' (Tm.coe C r r' c)))) P' :=
    .inlP hA' hB' hC' hf' hg' (hasType_coe_p hA hfc_coe)
  have hR_ty : HasType S Φ Γ (.inrP (Tm.coe B r' r' (.app g' (Tm.coe C r r' c)))) P' :=
    .inrP hA' hB' hC' hf' hg' (hasType_coe_p hB hgc_coe)
  have hbot_0 : CofEntails ((.ceq s .zero) :: (.ceq s .one) :: (φ :: Φ)) .cbot :=
    CofEntails.trans (.symm (.head _ _)) (.hyp (.tail _ (.head _)))
  have hsplit_ty : HasType S (φ :: Φ) Γ
      (.split (.ceq s .zero) (.inlP (Tm.coe A r' r' (.app f' (Tm.coe C r r' c))))
              (.ceq s .one)  (.inrP (Tm.coe B r' r' (.app g' (Tm.coe C r r' c))))) P' :=
    .split (.head Φ φ) (hP'.faceCons _) (hL_ty.faceCons _ |>.faceCons _) (hR_ty.faceCons _ |>.faceCons _)
      (.absurd hbot_0 (hL_ty.faceCons _ |>.faceCons _ |>.faceCons _) (hR_ty.faceCons _ |>.faceCons _ |>.faceCons _))
  have hcompat : TmEq S (φ :: Φ) Γ
      ((Tm.split (.ceq s.dshift .zero) (.inlP (Tm.coe (A.dsubst DSub.wk1) (.var 0) r'.dshift (.app f cFill)))
                 (.ceq s.dshift .one)  (.inrP (Tm.coe (B.dsubst DSub.wk1) (.var 0) r'.dshift (.app g cFill)))).dsubst1 r')
      (.glueP f' g' (Tm.coe C r r' c) s) P' := by
    rw [htube_dsubst1]
    refine .split (.head Φ φ) hsplit_ty (hcap.faceCons _) ?_ ?_
    · have h1 : TmEq S ((.ceq s .zero) :: (φ :: Φ)) Γ
          (.split (.ceq s .zero) (.inlP (Tm.coe A r' r' (.app f' (Tm.coe C r r' c))))
                  (.ceq s .one)  (.inrP (Tm.coe B r' r' (.app g' (Tm.coe C r r' c)))))
          (.inlP (Tm.coe A r' r' (.app f' (Tm.coe C r r' c)))) P' :=
        .split_l (.head _ _) (hP'.faceCons _ |>.faceCons _)
          (hL_ty.faceCons _ |>.faceCons _ |>.faceCons _)
          (hR_ty.faceCons _ |>.faceCons _ |>.faceCons _)
          (.absurd (CofEntails.trans (.symm (.head _ _)) (.hyp (.tail _ (.head _))))
            (hL_ty.faceCons _ |>.faceCons _ |>.faceCons _ |>.faceCons _)
            (hR_ty.faceCons _ |>.faceCons _ |>.faceCons _ |>.faceCons _))
      have h2 : TmEq S ((.ceq s .zero) :: (φ :: Φ)) Γ
          (.inlP (Tm.coe A r' r' (.app f' (Tm.coe C r r' c))))
          (.inlP (.app f' (Tm.coe C r r' c))) P' :=
        .inlP_cong (hA'.faceCons _ |>.faceCons _) (hB'.faceCons _ |>.faceCons _) (hC'.faceCons _ |>.faceCons _)
          (hf'.faceCons _ |>.faceCons _) (hg'.faceCons _ |>.faceCons _)
          ((tmEq_coe_refl_p hA hfc_coe).faceCons _ |>.faceCons _)
      have h3 : TmEq S ((.ceq s .zero) :: (φ :: Φ)) Γ
          (.glueP f' g' (Tm.coe C r r' c) .zero) (.inlP (.app f' (Tm.coe C r r' c))) P' :=
        .glueP_zero (hA'.faceCons _ |>.faceCons _) (hB'.faceCons _ |>.faceCons _) (hC'.faceCons _ |>.faceCons _)
          (hf'.faceCons _ |>.faceCons _) (hg'.faceCons _ |>.faceCons _)
          (hc_coe.faceCons _ |>.faceCons _)
      have h4 : TmEq S ((.ceq s .zero) :: (φ :: Φ)) Γ
          (.glueP f' g' (Tm.coe C r r' c) s) (.glueP f' g' (Tm.coe C r r' c) .zero) P' :=
        .glueP_cong (hA'.faceCons _ |>.faceCons _) (hB'.faceCons _ |>.faceCons _) (hC'.faceCons _ |>.faceCons _)
          (.refl (hf'.faceCons _ |>.faceCons _)) (.refl (hg'.faceCons _ |>.faceCons _))
          (.refl (hc_coe.faceCons _ |>.faceCons _)) (.head _ _)
      exact .trans (.trans h1 h2) (.trans h3.sym h4.sym)
    · have h1 : TmEq S ((.ceq s .one) :: (φ :: Φ)) Γ
          (.split (.ceq s .zero) (.inlP (Tm.coe A r' r' (.app f' (Tm.coe C r r' c))))
                  (.ceq s .one)  (.inrP (Tm.coe B r' r' (.app g' (Tm.coe C r r' c)))))
          (.inrP (Tm.coe B r' r' (.app g' (Tm.coe C r r' c)))) P' :=
        .split_r (.head _ _) (hP'.faceCons _ |>.faceCons _)
          (hL_ty.faceCons _ |>.faceCons _ |>.faceCons _)
          (hR_ty.faceCons _ |>.faceCons _ |>.faceCons _)
          (.absurd (CofEntails.trans (.symm (.head _ _)) (.hyp (.tail _ (.head _))))
            (hL_ty.faceCons _ |>.faceCons _ |>.faceCons _ |>.faceCons _)
            (hR_ty.faceCons _ |>.faceCons _ |>.faceCons _ |>.faceCons _))
      have h2 : TmEq S ((.ceq s .one) :: (φ :: Φ)) Γ
          (.inrP (Tm.coe B r' r' (.app g' (Tm.coe C r r' c))))
          (.inrP (.app g' (Tm.coe C r r' c))) P' :=
        .inrP_cong (hA'.faceCons _ |>.faceCons _) (hB'.faceCons _ |>.faceCons _) (hC'.faceCons _ |>.faceCons _)
          (hf'.faceCons _ |>.faceCons _) (hg'.faceCons _ |>.faceCons _)
          ((tmEq_coe_refl_p hB hgc_coe).faceCons _ |>.faceCons _)
      have h3 : TmEq S ((.ceq s .one) :: (φ :: Φ)) Γ
          (.glueP f' g' (Tm.coe C r r' c) .one) (.inrP (.app g' (Tm.coe C r r' c))) P' :=
        .glueP_one (hA'.faceCons _ |>.faceCons _) (hB'.faceCons _ |>.faceCons _) (hC'.faceCons _ |>.faceCons _)
          (hf'.faceCons _ |>.faceCons _) (hg'.faceCons _ |>.faceCons _)
          (hc_coe.faceCons _ |>.faceCons _)
      have h4 : TmEq S ((.ceq s .one) :: (φ :: Φ)) Γ
          (.glueP f' g' (Tm.coe C r r' c) s) (.glueP f' g' (Tm.coe C r r' c) .one) P' :=
        .glueP_cong (hA'.faceCons _ |>.faceCons _) (hB'.faceCons _ |>.faceCons _) (hC'.faceCons _ |>.faceCons _)
          (.refl (hf'.faceCons _ |>.faceCons _)) (.refl (hg'.faceCons _ |>.faceCons _))
          (.refl (hc_coe.faceCons _ |>.faceCons _)) (.head _ _)
      exact .trans (.trans h1 h2) (.trans h3.sym h4.sym)
  exact .fhcom rfl hP' htube hcap hcompat

theorem coePushoutFhcomReduct_hasType {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B C : Ty (d + 1) n} {f g : Tm (d + 1) n} {r r' s s' : Dim d} {ψ : Cof d}
    {v : Tm (d + 1) n} {c : Tm d n}
    (hA : TyWf S Φ.dshift Γ.dshift A)
    (hB : TyWf S Φ.dshift Γ.dshift B)
    (hC : TyWf S Φ.dshift Γ.dshift C)
    (hf : HasType S Φ.dshift Γ.dshift f (.pi C A.tshift))
    (hg : HasType S Φ.dshift Γ.dshift g (.pi C B.tshift))
    (hv : HasType S (ψ.dshift :: Φ.dshift) Γ.dshift v
      (.pushout (A.dsubst1 r).dshift (B.dsubst1 r).dshift (C.dsubst1 r).dshift
        (f.dsubst1 r).dshift (g.dsubst1 r).dshift))
    (hc : HasType S Φ Γ c (.pushout (A.dsubst1 r) (B.dsubst1 r) (C.dsubst1 r) (f.dsubst1 r) (g.dsubst1 r)))
    (hcap : TmEq S (ψ :: Φ) Γ (v.dsubst1 s) c
      (.pushout (A.dsubst1 r) (B.dsubst1 r) (C.dsubst1 r) (f.dsubst1 r) (g.dsubst1 r))) :
    HasType S Φ Γ (coePushoutFhcomReduct A B C f g r r' s s' ψ v c)
      (.pushout (A.dsubst1 r') (B.dsubst1 r') (C.dsubst1 r') (f.dsubst1 r') (g.dsubst1 r')) := by
  have hA_wk1 : TyWf S Φ.dshift.dshift Γ.dshift.dshift (A.dsubst DSub.wk1) := by
    have h := hA.dsubst DSub.wk1; rw [faceCtx_wk1_dshift, ctx_wk1_dshift] at h; exact h
  have hB_wk1 : TyWf S Φ.dshift.dshift Γ.dshift.dshift (B.dsubst DSub.wk1) := by
    have h := hB.dsubst DSub.wk1; rw [faceCtx_wk1_dshift, ctx_wk1_dshift] at h; exact h
  have hC_wk1 : TyWf S Φ.dshift.dshift Γ.dshift.dshift (C.dsubst DSub.wk1) := by
    have h := hC.dsubst DSub.wk1; rw [faceCtx_wk1_dshift, ctx_wk1_dshift] at h; exact h
  have hf_wk1 := ty_wk1_hasType_pi hf
  have hg_wk1 := ty_wk1_hasType_pi hg
  have hcut : FaceEntails (FaceCtx.dshift (ψ.dshift :: Φ.dshift)) Φ.dshift.dshift :=
    (FaceEntails.tail Φ.dshift ψ.dshift).lift
  have htube : HasType S (ψ.dshift :: Φ.dshift) Γ.dshift
      (.coePushout (A.dsubst DSub.wk1) (B.dsubst DSub.wk1) (C.dsubst DSub.wk1)
        (f.dsubst DSub.wk1) (g.dsubst DSub.wk1) r.dshift r'.dshift v)
      (.pushout (A.dsubst1 r').dshift (B.dsubst1 r').dshift (C.dsubst1 r').dshift
        (f.dsubst1 r').dshift (g.dsubst1 r').dshift) := by
    have h := HasType.coePushout (r := r.dshift) (r' := r'.dshift)
      (hA_wk1.faceCut hcut) (hB_wk1.faceCut hcut) (hC_wk1.faceCut hcut)
      (hf_wk1.faceCut hcut) (hg_wk1.faceCut hcut)
      (by rw [ty_single_dshift_wk1, ty_single_dshift_wk1, ty_single_dshift_wk1,
        tm_single_dshift_wk1, tm_single_dshift_wk1]; exact hv)
    rw [ty_single_dshift_wk1, ty_single_dshift_wk1, ty_single_dshift_wk1,
      tm_single_dshift_wk1, tm_single_dshift_wk1] at h
    exact h
  have hcap_coe : TmEq S (ψ :: Φ) Γ
      ((Tm.coePushout (A.dsubst DSub.wk1) (B.dsubst DSub.wk1) (C.dsubst DSub.wk1)
        (f.dsubst DSub.wk1) (g.dsubst DSub.wk1) r.dshift r'.dshift v).dsubst1 s)
      (.coePushout A B C f g r r' c)
      (.pushout (A.dsubst1 r') (B.dsubst1 r') (C.dsubst1 r') (f.dsubst1 r') (g.dsubst1 r')) := by
    have heq : (Tm.coePushout (A.dsubst DSub.wk1) (B.dsubst DSub.wk1) (C.dsubst DSub.wk1)
        (f.dsubst DSub.wk1) (g.dsubst DSub.wk1) r.dshift r'.dshift v).dsubst1 s =
        .coePushout A B C f g r r' (v.dsubst1 s) := by
      simp only [Tm.dsubst1, Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, Tm.dsubst_comp,
        DSub.lift_single_wk1, Ty.dsubst_id, Tm.dsubst_id, Dim.dsubst1_dshift]
    rw [heq]
    have hcut' := (FaceEntails.tail Φ ψ).lift
    exact .coePushout_cong (.refl (hA.faceCut hcut')) (.refl (hB.faceCut hcut')) (.refl (hC.faceCut hcut'))
      (.refl (hf.faceCut hcut')) (.refl (hg.faceCut hcut')) (.refl r) (.refl r') hcap
  exact .fhcom rfl (.pushout (hA.dsubst1 r') (hB.dsubst1 r') (hC.dsubst1 r')
    (hasType_pi_dsubst1 r' hf) (hasType_pi_dsubst1 r' hg)) htube (.coePushout hA hB hC hf hg hc) hcap_coe

theorem comPushoutReduct_hasType {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B C : Ty (d + 1) n} {f g : Tm (d + 1) n} {r r' : Dim d} {φ : Cof d}
    {u : Tm (d + 1) n} {b : Tm d n}
    (hA : TyWf S Φ.dshift Γ.dshift A)
    (hB : TyWf S Φ.dshift Γ.dshift B)
    (hC : TyWf S Φ.dshift Γ.dshift C)
    (hf : HasType S Φ.dshift Γ.dshift f (.pi C A.tshift))
    (hg : HasType S Φ.dshift Γ.dshift g (.pi C B.tshift))
    (hu : HasType S (φ.dshift :: Φ.dshift) Γ.dshift u (.pushout A B C f g))
    (hb : HasType S Φ Γ b (.pushout (A.dsubst1 r) (B.dsubst1 r) (C.dsubst1 r) (f.dsubst1 r) (g.dsubst1 r)))
    (hcap : TmEq S (φ :: Φ) Γ (u.dsubst1 r) b
      (.pushout (A.dsubst1 r) (B.dsubst1 r) (C.dsubst1 r) (f.dsubst1 r) (g.dsubst1 r))) :
    HasType S Φ Γ (comPushoutReduct A B C f g r r' φ u b)
      (.pushout (A.dsubst1 r') (B.dsubst1 r') (C.dsubst1 r') (f.dsubst1 r') (g.dsubst1 r')) := by
  have hA_wk1 : TyWf S Φ.dshift.dshift Γ.dshift.dshift (A.dsubst DSub.wk1) := by
    have h := hA.dsubst DSub.wk1; rw [faceCtx_wk1_dshift, ctx_wk1_dshift] at h; exact h
  have hB_wk1 : TyWf S Φ.dshift.dshift Γ.dshift.dshift (B.dsubst DSub.wk1) := by
    have h := hB.dsubst DSub.wk1; rw [faceCtx_wk1_dshift, ctx_wk1_dshift] at h; exact h
  have hC_wk1 : TyWf S Φ.dshift.dshift Γ.dshift.dshift (C.dsubst DSub.wk1) := by
    have h := hC.dsubst DSub.wk1; rw [faceCtx_wk1_dshift, ctx_wk1_dshift] at h; exact h
  have hf_wk1 := ty_wk1_hasType_pi hf
  have hg_wk1 := ty_wk1_hasType_pi hg
  have hcut : FaceEntails (FaceCtx.dshift (φ.dshift :: Φ.dshift)) Φ.dshift.dshift :=
    (FaceEntails.tail Φ.dshift φ.dshift).lift
  have htube : HasType S (φ.dshift :: Φ.dshift) Γ.dshift
      (.coePushout (A.dsubst DSub.wk1) (B.dsubst DSub.wk1) (C.dsubst DSub.wk1)
        (f.dsubst DSub.wk1) (g.dsubst DSub.wk1) (.var 0) r'.dshift u)
      (.pushout (A.dsubst1 r').dshift (B.dsubst1 r').dshift (C.dsubst1 r').dshift
        (f.dsubst1 r').dshift (g.dsubst1 r').dshift) := by
    have h := HasType.coePushout (r := .var 0) (r' := r'.dshift)
      (hA_wk1.faceCut hcut) (hB_wk1.faceCut hcut) (hC_wk1.faceCut hcut)
      (hf_wk1.faceCut hcut) (hg_wk1.faceCut hcut)
      (by rw [ty_single_var0_wk1, ty_single_var0_wk1, ty_single_var0_wk1,
        tm_single_var0_wk1, tm_single_var0_wk1]; exact hu)
    rw [ty_single_dshift_wk1, ty_single_dshift_wk1, ty_single_dshift_wk1,
      tm_single_dshift_wk1, tm_single_dshift_wk1] at h
    exact h
  have hcap_coe : TmEq S (φ :: Φ) Γ
      ((Tm.coePushout (A.dsubst DSub.wk1) (B.dsubst DSub.wk1) (C.dsubst DSub.wk1)
        (f.dsubst DSub.wk1) (g.dsubst DSub.wk1) (.var 0) r'.dshift u).dsubst1 r)
      (.coePushout A B C f g r r' b)
      (.pushout (A.dsubst1 r') (B.dsubst1 r') (C.dsubst1 r') (f.dsubst1 r') (g.dsubst1 r')) := by
    have heq : (Tm.coePushout (A.dsubst DSub.wk1) (B.dsubst DSub.wk1) (C.dsubst DSub.wk1)
        (f.dsubst DSub.wk1) (g.dsubst DSub.wk1) (.var 0) r'.dshift u).dsubst1 r =
        .coePushout A B C f g r r' (u.dsubst1 r) := by
      simp only [Tm.dsubst1, Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, Tm.dsubst_comp,
        DSub.lift_single_wk1, Ty.dsubst_id, Tm.dsubst_id, Dim.dsubst1_dshift, Dim.subst_var]
      rfl
    rw [heq]
    have hcut' := (FaceEntails.tail Φ φ).lift
    exact .coePushout_cong (.refl (hA.faceCut hcut')) (.refl (hB.faceCut hcut')) (.refl (hC.faceCut hcut'))
      (.refl (hf.faceCut hcut')) (.refl (hg.faceCut hcut')) (.refl r) (.refl r') hcap
  exact .fhcom rfl (.pushout (hA.dsubst1 r') (hB.dsubst1 r') (hC.dsubst1 r')
    (hasType_pi_dsubst1 r' hf) (hasType_pi_dsubst1 r' hg)) htube (.coePushout hA hB hC hf hg hb) hcap_coe

theorem coePushout_cong_presup {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A1 A2 B1 B2 C1 C2 : Ty (d + 1) n} {f1 f2 g1 g2 : Tm (d + 1) n}
    {r1 r2 r1' r2' : Dim d} {b1 b2 : Tm d n}
    (hA1 : TyWf S Φ.dshift Γ.dshift A1) (hA2 : TyWf S Φ.dshift Γ.dshift A2)
    (hAeq : TyEq S Φ.dshift Γ.dshift A1 A2)
    (hB1 : TyWf S Φ.dshift Γ.dshift B1) (hB2 : TyWf S Φ.dshift Γ.dshift B2)
    (hBeq : TyEq S Φ.dshift Γ.dshift B1 B2)
    (hC1 : TyWf S Φ.dshift Γ.dshift C1) (hC2 : TyWf S Φ.dshift Γ.dshift C2)
    (hCeq : TyEq S Φ.dshift Γ.dshift C1 C2)
    (hf1 : HasType S Φ.dshift Γ.dshift f1 (.pi C1 A1.tshift))
    (hf2 : HasType S Φ.dshift Γ.dshift f2 (.pi C1 A1.tshift))
    (hfeq : TmEq S Φ.dshift Γ.dshift f1 f2 (.pi C1 A1.tshift))
    (hg1 : HasType S Φ.dshift Γ.dshift g1 (.pi C1 B1.tshift))
    (hg2 : HasType S Φ.dshift Γ.dshift g2 (.pi C1 B1.tshift))
    (hgeq : TmEq S Φ.dshift Γ.dshift g1 g2 (.pi C1 B1.tshift))
    (hr : CofEntails Φ (.ceq r1 r2)) (hr' : CofEntails Φ (.ceq r1' r2'))
    (hb1 : HasType S Φ Γ b1 (.pushout (A1.dsubst1 r1) (B1.dsubst1 r1) (C1.dsubst1 r1) (f1.dsubst1 r1) (g1.dsubst1 r1)))
    (hb2 : HasType S Φ Γ b2 (.pushout (A1.dsubst1 r1) (B1.dsubst1 r1) (C1.dsubst1 r1) (f1.dsubst1 r1) (g1.dsubst1 r1))) :
    HasType S Φ Γ (.coePushout A1 B1 C1 f1 g1 r1 r1' b1)
      (.pushout (A1.dsubst1 r1') (B1.dsubst1 r1') (C1.dsubst1 r1') (f1.dsubst1 r1') (g1.dsubst1 r1')) ∧
    HasType S Φ Γ (.coePushout A2 B2 C2 f2 g2 r2 r2' b2)
      (.pushout (A1.dsubst1 r1') (B1.dsubst1 r1') (C1.dsubst1 r1') (f1.dsubst1 r1') (g1.dsubst1 r1')) ∧
    TyWf S Φ Γ (.pushout (A1.dsubst1 r1') (B1.dsubst1 r1') (C1.dsubst1 r1') (f1.dsubst1 r1') (g1.dsubst1 r1')) := by
  have hΓd := hA1.ctxWf
  have hpiA : TyEq S Φ.dshift Γ.dshift (.pi C1 A1.tshift) (.pi C2 A2.tshift) :=
    .pi hC1 hCeq (hAeq.tshift hΓd hC1)
  have hpiB : TyEq S Φ.dshift Γ.dshift (.pi C1 B1.tshift) (.pi C2 B2.tshift) :=
    .pi hC1 hCeq (hBeq.tshift hΓd hC1)
  have hf2' : HasType S Φ.dshift Γ.dshift f2 (.pi C2 A2.tshift) := .conv hf2 hpiA
  have hg2' : HasType S Φ.dshift Γ.dshift g2 (.pi C2 B2.tshift) := .conv hg2 hpiB
  have hP12r : TyEq S Φ Γ
      (.pushout (A1.dsubst1 r1) (B1.dsubst1 r1) (C1.dsubst1 r1) (f1.dsubst1 r1) (g1.dsubst1 r1))
      (.pushout (A2.dsubst1 r2) (B2.dsubst1 r2) (C2.dsubst1 r2) (f2.dsubst1 r2) (g2.dsubst1 r2)) :=
    .trans
      (.pushout (hA1.dsubst1_cong hr) (hB1.dsubst1_cong hr) (hC1.dsubst1_cong hr)
        (hasType_pi_dsubst1_cong hf1 hr) (hasType_pi_dsubst1_cong hg1 hr))
      (.pushout (hAeq.dsubst1 r2) (hBeq.dsubst1 r2) (hCeq.dsubst1 r2)
        (tmEq_pi_dsubst1 r2 hfeq) (tmEq_pi_dsubst1 r2 hgeq))
  have hP12r' : TyEq S Φ Γ
      (.pushout (A1.dsubst1 r1') (B1.dsubst1 r1') (C1.dsubst1 r1') (f1.dsubst1 r1') (g1.dsubst1 r1'))
      (.pushout (A2.dsubst1 r2') (B2.dsubst1 r2') (C2.dsubst1 r2') (f2.dsubst1 r2') (g2.dsubst1 r2')) :=
    .trans
      (.pushout (hA1.dsubst1_cong hr') (hB1.dsubst1_cong hr') (hC1.dsubst1_cong hr')
        (hasType_pi_dsubst1_cong hf1 hr') (hasType_pi_dsubst1_cong hg1 hr'))
      (.pushout (hAeq.dsubst1 r2') (hBeq.dsubst1 r2') (hCeq.dsubst1 r2')
        (tmEq_pi_dsubst1 r2' hfeq) (tmEq_pi_dsubst1 r2' hgeq))
  exact ⟨.coePushout hA1 hB1 hC1 hf1 hg1 hb1,
    .conv (.coePushout hA2 hB2 hC2 hf2' hg2' (.conv hb2 hP12r)) hP12r'.sym,
    .pushout (hA1.dsubst1 r1') (hB1.dsubst1 r1') (hC1.dsubst1 r1')
      (hasType_pi_dsubst1 r1' hf1) (hasType_pi_dsubst1 r1' hg1)⟩

end Feijoa.Rules
