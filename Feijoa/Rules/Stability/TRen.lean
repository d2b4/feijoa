module

public import Feijoa.Rules.Stability.DSubst

@[expose] public section

namespace Feijoa.Rules

open Feijoa.Syntax

/-! ## 5. Term Renaming Stability (`tren` & `tshift`) -/

/-- A term renaming `ρ : Δ → Γ` preserves every variable's type. -/
def RenValid {d m n : Nat} (Δ : Ctx d m) (Γ : Ctx d n) (ρ : TRen m n) : Prop :=
  ∀ x : Fin n, (Γ.lookup x).tren ρ = Δ.lookup (ρ x)

theorem RenValid.lift {d m n : Nat} {Δ : Ctx d m} {Γ : Ctx d n} {ρ : TRen m n}
    (hρ : RenValid Δ Γ ρ) (A : Ty d n) :
    RenValid (.snoc Δ (A.tren ρ)) (.snoc Γ A) (TRen.lift ρ) := by
  intro x
  refine Fin.cases ?_ (fun j => ?_) x
  · simp only [Ctx.lookup_zero, TRen.lift, Fin.cases_zero, ← Ty.tshift_tren]
  · simp only [Ctx.lookup_succ, TRen.lift, Fin.cases_succ, ← Ty.tshift_tren, hρ j]

theorem RenValid.dshift {d m n : Nat} {Δ : Ctx d m} {Γ : Ctx d n} {ρ : TRen m n}
    (hρ : RenValid Δ Γ ρ) : RenValid Δ.dshift Γ.dshift ρ := by
  intro x
  simp only [Ctx.dshift, Ctx.lookup_dsubst, ← Ty.dsubst_tren_comm, hρ x]

theorem RenValid.shift {d n : Nat} (Γ : Ctx d n) (A : Ty d n) :
    RenValid (.snoc Γ A) Γ TRen.shift :=
  fun _ => rfl

theorem RenValid.comp {d p m n : Nat} {Θ : Ctx d p} {Δ : Ctx d m} {Γ : Ctx d n}
    {ρ2 : TRen p m} {ρ1 : TRen m n} (h2 : RenValid Θ Δ ρ2) (h1 : RenValid Δ Γ ρ1) :
    RenValid Θ Γ (TRen.comp ρ2 ρ1) := fun x => by
  rw [← Ty.tren_comp, h1 x, h2 (ρ1 x)]; rfl

theorem RenValid.listMotive {d n : Nat} (Γ : Ctx d n) (A : Ty d n) :
    RenValid (.snoc (.snoc Γ A) (.list A.tshift)) (.snoc Γ (.list A)) TRen.listMotive := by
  intro x
  refine Fin.cases ?_ (fun j => ?_) x
  · simp only [Ctx.lookup_zero, Ty.tshift, Ty.tren_comp, TRen.listMotive, Fin.cases_zero, Ty.tren]; rfl
  · simp only [Ctx.lookup_succ, Ty.tshift, Ty.tren_comp, TRen.listMotive, Fin.cases_succ]; rfl

private theorem tren_tsubst_appVarSub_inlP {d m n : Nat} (ρ : TRen m n) (f : Tm d n)
    (M : Ty d (n + 1)) :
    (Ty.tsubst (TSub.appVarSub f) (Ty.tsubst TSub.inlPSub M)).tren (TRen.lift ρ) =
    Ty.tsubst (TSub.appVarSub (f.tren ρ)) (Ty.tsubst TSub.inlPSub (M.tren (TRen.lift ρ))) := by
  rw [Ty.tren_tsubst, TSub.appVarSub_ren, ← Ty.tsubst_tren]
  congr 1
  rw [Ty.tren_tsubst, TSub.inlPSub_ren, ← Ty.tsubst_tren]

private theorem tren_tsubst_appVarSub_inrP {d m n : Nat} (ρ : TRen m n) (g : Tm d n)
    (M : Ty d (n + 1)) :
    (Ty.tsubst (TSub.appVarSub g) (Ty.tsubst TSub.inrPSub M)).tren (TRen.lift ρ) =
    Ty.tsubst (TSub.appVarSub (g.tren ρ)) (Ty.tsubst TSub.inrPSub (M.tren (TRen.lift ρ))) := by
  rw [Ty.tren_tsubst, TSub.appVarSub_ren, ← Ty.tsubst_tren]
  congr 1
  rw [Ty.tren_tsubst, TSub.inrPSub_ren, ← Ty.tsubst_tren]

private theorem tren_mk_com {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (ρ : TRen m n) {A : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hA : TyWf S Φ.dshift Δ.dshift (A.tren ρ))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) (A.tren ρ))
    (hb : HasType S Φ Δ (b.tren ρ) ((A.dsubst1 r).tren ρ))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tren ρ) (b.tren ρ) ((A.dsubst1 r).tren ρ)) :
    HasType S Φ Δ ((Tm.com A r r' φ t b).tren ρ) ((A.dsubst1 r').tren ρ) := by
  rw [Ty.dsubst1_tren]; rw [Ty.dsubst1_tren] at hb; rw [Tm.dsubst1_tren, Ty.dsubst1_tren] at hcap
  exact .com hA ht hb hcap

private theorem tren_mk_fhcom {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (ρ : TRen m n) {A : Ty d n} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hd : A.hasFhcom = true) (hA : TyWf S Φ Δ (A.tren ρ))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) (A.dshift.tren ρ))
    (hb : HasType S Φ Δ (b.tren ρ) (A.tren ρ))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tren ρ) (b.tren ρ) (A.tren ρ)) :
    HasType S Φ Δ ((Tm.fhcom A r r' φ t b).tren ρ) (A.tren ρ) := by
  have hd' : (A.tren ρ).hasFhcom = true := by rw [Ty.hasFhcom_tren]; exact hd
  rw [← Ty.dsubst_tren_comm] at ht; rw [Tm.dsubst1_tren] at hcap
  exact .fhcom hd' hA ht hb hcap

private theorem tren_mk_com_refl {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (ρ : TRen m n) {A : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hrr' : CofEntails Φ (.ceq r r')) (hA : TyWf S Φ.dshift Δ.dshift (A.tren ρ))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) (A.tren ρ))
    (hb : HasType S Φ Δ (b.tren ρ) ((A.dsubst1 r).tren ρ))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tren ρ) (b.tren ρ) ((A.dsubst1 r).tren ρ)) :
    TmEq S Φ Δ ((Tm.com A r r' φ t b).tren ρ) (b.tren ρ) ((A.dsubst1 r').tren ρ) := by
  rw [Ty.dsubst1_tren]; rw [Ty.dsubst1_tren] at hb; rw [Tm.dsubst1_tren, Ty.dsubst1_tren] at hcap
  exact .com_refl hrr' hA ht hb hcap

private theorem tren_mk_com_face {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (ρ : TRen m n) {A : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hφ : CofEntails Φ φ) (hA : TyWf S Φ.dshift Δ.dshift (A.tren ρ))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) (A.tren ρ))
    (hb : HasType S Φ Δ (b.tren ρ) ((A.dsubst1 r).tren ρ))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tren ρ) (b.tren ρ) ((A.dsubst1 r).tren ρ)) :
    TmEq S Φ Δ ((Tm.com A r r' φ t b).tren ρ) ((t.dsubst1 r').tren ρ) ((A.dsubst1 r').tren ρ) := by
  rw [Tm.dsubst1_tren, Ty.dsubst1_tren]; rw [Ty.dsubst1_tren] at hb; rw [Tm.dsubst1_tren, Ty.dsubst1_tren] at hcap
  exact .com_face hφ hA ht hb hcap

private theorem tren_mk_com_fhcom {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (ρ : TRen m n) {A : Ty d n} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hd : A.isDiscreteHead = true) (hA : TyWf S Φ Δ (A.tren ρ))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) (A.dshift.tren ρ))
    (hb : HasType S Φ Δ (b.tren ρ) (A.tren ρ))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tren ρ) (b.tren ρ) (A.tren ρ)) :
    TmEq S Φ Δ ((Tm.com A.dshift r r' φ t b).tren ρ) ((Tm.fhcom A r r' φ t b).tren ρ) (A.tren ρ) := by
  simp only [Tm.tren, ← Ty.dsubst_tren_comm]
  have hd' : (A.tren ρ).isDiscreteHead = true := by rw [Ty.isDiscreteHead_tren]; exact hd
  rw [← Ty.dsubst_tren_comm] at ht; rw [Tm.dsubst1_tren] at hcap
  exact .com_fhcom hd' hA ht hb hcap

private theorem tren_mk_fhcom_refl {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (ρ : TRen m n) {A : Ty d n} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hd : A.hasFhcom = true) (hrr' : CofEntails Φ (.ceq r r')) (hA : TyWf S Φ Δ (A.tren ρ))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) (A.dshift.tren ρ))
    (hb : HasType S Φ Δ (b.tren ρ) (A.tren ρ))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tren ρ) (b.tren ρ) (A.tren ρ)) :
    TmEq S Φ Δ ((Tm.fhcom A r r' φ t b).tren ρ) (b.tren ρ) (A.tren ρ) := by
  have hd' : (A.tren ρ).hasFhcom = true := by rw [Ty.hasFhcom_tren]; exact hd
  rw [← Ty.dsubst_tren_comm] at ht; rw [Tm.dsubst1_tren] at hcap
  exact .fhcom_refl hd' hrr' hA ht hb hcap

private theorem tren_mk_fhcom_face {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (ρ : TRen m n) {A : Ty d n} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hd : A.hasFhcom = true) (hφ : CofEntails Φ φ) (hA : TyWf S Φ Δ (A.tren ρ))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) (A.dshift.tren ρ))
    (hb : HasType S Φ Δ (b.tren ρ) (A.tren ρ))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tren ρ) (b.tren ρ) (A.tren ρ)) :
    TmEq S Φ Δ ((Tm.fhcom A r r' φ t b).tren ρ) ((t.dsubst1 r').tren ρ) (A.tren ρ) := by
  rw [Tm.dsubst1_tren]
  have hd' : (A.tren ρ).hasFhcom = true := by rw [Ty.hasFhcom_tren]; exact hd
  rw [← Ty.dsubst_tren_comm] at ht; rw [Tm.dsubst1_tren] at hcap
  exact .fhcom_face hd' hφ hA ht hb hcap

private theorem tren_mk_com_cong {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (ρ : TRen m n) {A A' : Ty (d + 1) n} {r1 r2 r1' r2' : Dim d} {φ1 φ2 : Cof d}
    {t1 t2 : Tm (d + 1) n} {b1 b2 : Tm d n}
    (hA : TyEq S Φ.dshift Δ.dshift (A.tren ρ) (A'.tren ρ))
    (hr : CofEntails Φ (.ceq r1 r2)) (hr' : CofEntails Φ (.ceq r1' r2')) (hφ : CofEq Φ φ1 φ2)
    (ht : TmEq S (φ1.dshift :: Φ.dshift) Δ.dshift (t1.tren ρ) (t2.tren ρ) (A.tren ρ))
    (hb : TmEq S Φ Δ (b1.tren ρ) (b2.tren ρ) ((A.dsubst1 r1).tren ρ))
    (hcap : TmEq S (φ1 :: Φ) Δ ((t1.dsubst1 r1).tren ρ) (b1.tren ρ) ((A.dsubst1 r1).tren ρ)) :
    TmEq S Φ Δ ((Tm.com A r1 r1' φ1 t1 b1).tren ρ) ((Tm.com A' r2 r2' φ2 t2 b2).tren ρ)
      ((A.dsubst1 r1').tren ρ) := by
  rw [Ty.dsubst1_tren]; rw [Ty.dsubst1_tren] at hb; rw [Tm.dsubst1_tren, Ty.dsubst1_tren] at hcap
  exact .com_cong hA hr hr' hφ ht hb hcap

private theorem tren_mk_fhcom_cong {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (ρ : TRen m n) {A A' : Ty d n} {r1 r2 r1' r2' : Dim d} {φ1 φ2 : Cof d}
    {t1 t2 : Tm (d + 1) n} {b1 b2 : Tm d n}
    (hd1 : A.hasFhcom = true) (hd2 : A'.hasFhcom = true)
    (hA : TyEq S Φ Δ (A.tren ρ) (A'.tren ρ))
    (hr : CofEntails Φ (.ceq r1 r2)) (hr' : CofEntails Φ (.ceq r1' r2')) (hφ : CofEq Φ φ1 φ2)
    (ht : TmEq S (φ1.dshift :: Φ.dshift) Δ.dshift (t1.tren ρ) (t2.tren ρ) (A.dshift.tren ρ))
    (hb : TmEq S Φ Δ (b1.tren ρ) (b2.tren ρ) (A.tren ρ))
    (hcap : TmEq S (φ1 :: Φ) Δ ((t1.dsubst1 r1).tren ρ) (b1.tren ρ) (A.tren ρ)) :
    TmEq S Φ Δ ((Tm.fhcom A r1 r1' φ1 t1 b1).tren ρ) ((Tm.fhcom A' r2 r2' φ2 t2 b2).tren ρ) (A.tren ρ) := by
  have hd1' : (A.tren ρ).hasFhcom = true := by rw [Ty.hasFhcom_tren]; exact hd1
  have hd2' : (A'.tren ρ).hasFhcom = true := by rw [Ty.hasFhcom_tren]; exact hd2
  rw [← Ty.dsubst_tren_comm] at ht; rw [Tm.dsubst1_tren] at hcap
  exact .fhcom_cong hd1' hd2' hA hr hr' hφ ht hb hcap

private theorem tren_mk_com_pi {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (ρ : TRen m n) {A : Ty (d + 1) n} {B : Ty (d + 1) (n + 1)}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hA : TyWf S Φ.dshift Δ.dshift (A.tren ρ))
    (hB : TyWf S Φ.dshift (.snoc Δ.dshift (A.tren ρ)) (B.tren (TRen.lift ρ)))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) ((Ty.pi A B).tren ρ))
    (hb : HasType S Φ Δ (b.tren ρ) ((Ty.pi (A.dsubst1 r) (B.dsubst1 r)).tren ρ))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tren ρ) (b.tren ρ) ((Ty.pi (A.dsubst1 r) (B.dsubst1 r)).tren ρ)) :
    TmEq S Φ Δ ((Tm.com (.pi A B) r r' φ t b).tren ρ) ((comPiReduct A B r r' φ t b).tren ρ)
      ((Ty.pi (A.dsubst1 r') (B.dsubst1 r')).tren ρ) := by
  rw [comPiReduct_tren]
  simp only [Tm.tren, Ty.tren, Ty.dsubst1_tren]
  simp only [Ty.tren, Ty.dsubst1_tren] at hb
  simp only [Tm.dsubst1_tren, Ty.tren, Ty.dsubst1_tren] at hcap
  exact .com_pi hA hB ht hb hcap

private theorem tren_mk_com_sigma {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (ρ : TRen m n) {A : Ty (d + 1) n} {B : Ty (d + 1) (n + 1)}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hA : TyWf S Φ.dshift Δ.dshift (A.tren ρ))
    (hB : TyWf S Φ.dshift (.snoc Δ.dshift (A.tren ρ)) (B.tren (TRen.lift ρ)))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) ((Ty.sigma A B).tren ρ))
    (hb : HasType S Φ Δ (b.tren ρ) ((Ty.sigma (A.dsubst1 r) (B.dsubst1 r)).tren ρ))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tren ρ) (b.tren ρ) ((Ty.sigma (A.dsubst1 r) (B.dsubst1 r)).tren ρ)) :
    TmEq S Φ Δ ((Tm.com (.sigma A B) r r' φ t b).tren ρ) ((comSigmaReduct A B r r' φ t b).tren ρ)
      ((Ty.sigma (A.dsubst1 r') (B.dsubst1 r')).tren ρ) := by
  rw [comSigmaReduct_tren]
  simp only [Tm.tren, Ty.tren, Ty.dsubst1_tren]
  simp only [Ty.tren, Ty.dsubst1_tren] at hb
  simp only [Tm.dsubst1_tren, Ty.tren, Ty.dsubst1_tren] at hcap
  exact .com_sigma hA hB ht hb hcap

private theorem tren_mk_com_pathP {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (ρ : TRen m n) {A : Ty (d + 2) n} {a0 a1 : Tm (d + 1) n}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hA : TyWf S Φ.dshift.dshift Δ.dshift.dshift (A.tren ρ))
    (ha0 : HasType S Φ.dshift Δ.dshift (a0.tren ρ) ((A.dsubst1 .zero).tren ρ))
    (ha1 : HasType S Φ.dshift Δ.dshift (a1.tren ρ) ((A.dsubst1 .one).tren ρ))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) ((Ty.pathP A a0 a1).tren ρ))
    (hb : HasType S Φ Δ (b.tren ρ) (((Ty.pathP A a0 a1).dsubst1 r).tren ρ))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tren ρ) (b.tren ρ) (((Ty.pathP A a0 a1).dsubst1 r).tren ρ)) :
    TmEq S Φ Δ ((Tm.com (.pathP A a0 a1) r r' φ t b).tren ρ) ((comPathPReduct A a0 a1 r r' φ t b).tren ρ)
      (((Ty.pathP A a0 a1).dsubst1 r').tren ρ) := by
  rw [comPathPReduct_tren, Ty.dsubst1_tren]
  rw [Ty.dsubst1_tren] at ha0 ha1 hb
  rw [Tm.dsubst1_tren, Ty.dsubst1_tren] at hcap
  exact .com_pathP hA ha0 ha1 ht hb hcap

private theorem tren_mk_com_sum_inl {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (ρ : TRen m n) {A B : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d}
    {t t0 : Tm (d + 1) n} {b b0 : Tm d n}
    (hA : TyWf S Φ.dshift Δ.dshift (A.tren ρ))
    (hB : TyWf S Φ.dshift Δ.dshift (B.tren ρ))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) ((Ty.sum A B).tren ρ))
    (ht0 : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t0.tren ρ) (A.tren ρ))
    (hteq : TmEq S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) ((Tm.inl t0).tren ρ) ((Ty.sum A B).tren ρ))
    (hb : HasType S Φ Δ (b.tren ρ) ((Ty.sum (A.dsubst1 r) (B.dsubst1 r)).tren ρ))
    (hb0 : HasType S Φ Δ (b0.tren ρ) ((A.dsubst1 r).tren ρ))
    (hbeq : TmEq S Φ Δ (b.tren ρ) ((Tm.inl b0).tren ρ) ((Ty.sum (A.dsubst1 r) (B.dsubst1 r)).tren ρ))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tren ρ) (b.tren ρ) ((Ty.sum (A.dsubst1 r) (B.dsubst1 r)).tren ρ))
    (hcap0 : TmEq S (φ :: Φ) Δ ((t0.dsubst1 r).tren ρ) (b0.tren ρ) ((A.dsubst1 r).tren ρ)) :
    TmEq S Φ Δ ((Tm.com (.sum A B) r r' φ t b).tren ρ) ((Tm.inl (.com A r r' φ t0 b0)).tren ρ)
      ((Ty.sum (A.dsubst1 r') (B.dsubst1 r')).tren ρ) := by
  simp only [Tm.tren, Ty.tren, Ty.dsubst1_tren]
  simp only [Ty.tren, Ty.dsubst1_tren] at hb hbeq
  rw [Ty.dsubst1_tren] at hb0
  simp only [Tm.dsubst1_tren, Ty.tren, Ty.dsubst1_tren] at hcap
  rw [Tm.dsubst1_tren, Ty.dsubst1_tren] at hcap0
  exact .com_sum_inl hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0

private theorem tren_mk_com_sum_inr {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (ρ : TRen m n) {A B : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d}
    {t t0 : Tm (d + 1) n} {b b0 : Tm d n}
    (hA : TyWf S Φ.dshift Δ.dshift (A.tren ρ))
    (hB : TyWf S Φ.dshift Δ.dshift (B.tren ρ))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) ((Ty.sum A B).tren ρ))
    (ht0 : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t0.tren ρ) (B.tren ρ))
    (hteq : TmEq S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) ((Tm.inr t0).tren ρ) ((Ty.sum A B).tren ρ))
    (hb : HasType S Φ Δ (b.tren ρ) ((Ty.sum (A.dsubst1 r) (B.dsubst1 r)).tren ρ))
    (hb0 : HasType S Φ Δ (b0.tren ρ) ((B.dsubst1 r).tren ρ))
    (hbeq : TmEq S Φ Δ (b.tren ρ) ((Tm.inr b0).tren ρ) ((Ty.sum (A.dsubst1 r) (B.dsubst1 r)).tren ρ))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tren ρ) (b.tren ρ) ((Ty.sum (A.dsubst1 r) (B.dsubst1 r)).tren ρ))
    (hcap0 : TmEq S (φ :: Φ) Δ ((t0.dsubst1 r).tren ρ) (b0.tren ρ) ((B.dsubst1 r).tren ρ)) :
    TmEq S Φ Δ ((Tm.com (.sum A B) r r' φ t b).tren ρ) ((Tm.inr (.com B r r' φ t0 b0)).tren ρ)
      ((Ty.sum (A.dsubst1 r') (B.dsubst1 r')).tren ρ) := by
  simp only [Tm.tren, Ty.tren, Ty.dsubst1_tren]
  simp only [Ty.tren, Ty.dsubst1_tren] at hb hbeq
  rw [Ty.dsubst1_tren] at hb0
  simp only [Tm.dsubst1_tren, Ty.tren, Ty.dsubst1_tren] at hcap
  rw [Tm.dsubst1_tren, Ty.dsubst1_tren] at hcap0
  exact .com_sum_inr hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0

private theorem tren_mk_fhcom_inl {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (ρ : TRen m n) {A B : Ty d n} {r r' : Dim d} {φ : Cof d}
    {t t0 : Tm (d + 1) n} {b b0 : Tm d n}
    (hA : TyWf S Φ Δ (A.tren ρ)) (hB : TyWf S Φ Δ (B.tren ρ))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) ((Ty.sum A B).dshift.tren ρ))
    (ht0 : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t0.tren ρ) (A.dshift.tren ρ))
    (hteq : TmEq S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) ((Tm.inl t0).tren ρ) ((Ty.sum A B).dshift.tren ρ))
    (hb : HasType S Φ Δ (b.tren ρ) ((Ty.sum A B).tren ρ))
    (hb0 : HasType S Φ Δ (b0.tren ρ) (A.tren ρ))
    (hbeq : TmEq S Φ Δ (b.tren ρ) ((Tm.inl b0).tren ρ) ((Ty.sum A B).tren ρ))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tren ρ) (b.tren ρ) ((Ty.sum A B).tren ρ))
    (hcap0 : TmEq S (φ :: Φ) Δ ((t0.dsubst1 r).tren ρ) (b0.tren ρ) (A.tren ρ)) :
    TmEq S Φ Δ ((Tm.fhcom (.sum A B) r r' φ t b).tren ρ) ((Tm.inl (.com A.dshift r r' φ t0 b0)).tren ρ)
      ((Ty.sum A B).tren ρ) := by
  simp only [Tm.tren, Ty.tren, ← Ty.dsubst_tren_comm]
  rw [← Ty.dsubst_tren_comm] at ht ht0 hteq
  rw [Tm.dsubst1_tren] at hcap hcap0
  exact .fhcom_inl hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0

private theorem tren_mk_fhcom_inr {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (ρ : TRen m n) {A B : Ty d n} {r r' : Dim d} {φ : Cof d}
    {t t0 : Tm (d + 1) n} {b b0 : Tm d n}
    (hA : TyWf S Φ Δ (A.tren ρ)) (hB : TyWf S Φ Δ (B.tren ρ))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) ((Ty.sum A B).dshift.tren ρ))
    (ht0 : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t0.tren ρ) (B.dshift.tren ρ))
    (hteq : TmEq S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) ((Tm.inr t0).tren ρ) ((Ty.sum A B).dshift.tren ρ))
    (hb : HasType S Φ Δ (b.tren ρ) ((Ty.sum A B).tren ρ))
    (hb0 : HasType S Φ Δ (b0.tren ρ) (B.tren ρ))
    (hbeq : TmEq S Φ Δ (b.tren ρ) ((Tm.inr b0).tren ρ) ((Ty.sum A B).tren ρ))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tren ρ) (b.tren ρ) ((Ty.sum A B).tren ρ))
    (hcap0 : TmEq S (φ :: Φ) Δ ((t0.dsubst1 r).tren ρ) (b0.tren ρ) (B.tren ρ)) :
    TmEq S Φ Δ ((Tm.fhcom (.sum A B) r r' φ t b).tren ρ) ((Tm.inr (.com B.dshift r r' φ t0 b0)).tren ρ)
      ((Ty.sum A B).tren ρ) := by
  simp only [Tm.tren, Ty.tren, ← Ty.dsubst_tren_comm]
  rw [← Ty.dsubst_tren_comm] at ht ht0 hteq
  rw [Tm.dsubst1_tren] at hcap hcap0
  exact .fhcom_inr hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0

private theorem tren_mk_com_glue {S : Sig} {d m n : Nat} (ρ : TRen m n)
    {Φ : FaceCtx d} {Δ : Ctx d m}
    {α : Cof (d + 1)} {T B : Ty (d + 1) n} {e : Tm (d + 1) n}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hT : TyWf S (α :: Φ.dshift) Δ.dshift (T.tren ρ))
    (hB : TyWf S Φ.dshift Δ.dshift (B.tren ρ))
    (he : HasType S (α :: Φ.dshift) Δ.dshift (e.tren ρ) ((equivTy T B).tren ρ))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) ((Ty.glue α T e B).tren ρ))
    (hb : HasType S Φ Δ (b.tren ρ) (((Ty.glue α T e B).dsubst1 r).tren ρ))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tren ρ) (b.tren ρ) (((Ty.glue α T e B).dsubst1 r).tren ρ)) :
    TmEq S Φ Δ
      ((Tm.com (.glue α T e B) r r' φ t b).tren ρ)
      ((comGlueReduct α T e B r r' φ t b).tren ρ)
      (((Ty.glue α T e B).dsubst1 r').tren ρ) := by
  rw [Ty.dsubst1_tren, comGlueReduct_tren]
  rw [equivTy_tren] at he
  rw [Ty.dsubst1_tren] at hb
  rw [Tm.dsubst1_tren, Ty.dsubst1_tren] at hcap
  exact .com_glue hT hB he ht hb hcap

private theorem tren_mk_com_u {S : Sig} {d m n : Nat} (ρ : TRen m n)
    {Φ : FaceCtx d} {Δ : Ctx d m} {l : Lvl}
    {r r' : Dim d} {α : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hΔ : CtxWf S Φ Δ)
    (ht : HasType S (α.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) (.u l))
    (hb : HasType S Φ Δ (b.tren ρ) (.u l))
    (hcap : TmEq S (α :: Φ) Δ ((t.dsubst1 r).tren ρ) (b.tren ρ) (.u l)) :
    TmEq S Φ Δ
      ((Tm.com (.u l) r r' α t b).tren ρ)
      ((comUReduct r r' α t b).tren ρ)
      (.u l) := by
  rw [comUReduct_tren]
  rw [Tm.dsubst1_tren] at hcap
  exact .com_u hΔ ht hb hcap

private theorem tren_mk_com_list_nil {S : Sig} {d m n : Nat} (ρ : TRen m n)
    {Φ : FaceCtx d} {Δ : Ctx d m} {A : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d}
    {t : Tm (d + 1) n} {b : Tm d n}
    (hA : TyWf S Φ.dshift Δ.dshift (A.tren ρ))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) (.list (A.tren ρ)))
    (hteq : TmEq S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) .nil (.list (A.tren ρ)))
    (hb : HasType S Φ Δ (b.tren ρ) (.list ((A.dsubst1 r).tren ρ)))
    (hbeq : TmEq S Φ Δ (b.tren ρ) .nil (.list ((A.dsubst1 r).tren ρ))) :
    TmEq S Φ Δ ((Tm.com (.list A) r r' φ t b).tren ρ) .nil (.list ((A.dsubst1 r').tren ρ)) := by
  rw [Ty.dsubst1_tren]; rw [Ty.dsubst1_tren] at hb hbeq
  exact .com_list_nil hA ht hteq hb hbeq

private theorem tren_mk_com_list_cons {S : Sig} {d m n : Nat} (ρ : TRen m n)
    {Φ : FaceCtx d} {Δ : Ctx d m} {A : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d}
    {t th tt : Tm (d + 1) n} {b bh bt : Tm d n}
    (hA : TyWf S Φ.dshift Δ.dshift (A.tren ρ))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) (.list (A.tren ρ)))
    (hth : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (th.tren ρ) (A.tren ρ))
    (htt : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (tt.tren ρ) (.list (A.tren ρ)))
    (hteq : TmEq S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) (.cons (th.tren ρ) (tt.tren ρ)) (.list (A.tren ρ)))
    (hb : HasType S Φ Δ (b.tren ρ) (.list ((A.dsubst1 r).tren ρ)))
    (hbh : HasType S Φ Δ (bh.tren ρ) ((A.dsubst1 r).tren ρ))
    (hbt : HasType S Φ Δ (bt.tren ρ) (.list ((A.dsubst1 r).tren ρ)))
    (hbeq : TmEq S Φ Δ (b.tren ρ) (.cons (bh.tren ρ) (bt.tren ρ)) (.list ((A.dsubst1 r).tren ρ)))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tren ρ) (b.tren ρ) (.list ((A.dsubst1 r).tren ρ)))
    (hcaph : TmEq S (φ :: Φ) Δ ((th.dsubst1 r).tren ρ) (bh.tren ρ) ((A.dsubst1 r).tren ρ))
    (hcapt : TmEq S (φ :: Φ) Δ ((tt.dsubst1 r).tren ρ) (bt.tren ρ) (.list ((A.dsubst1 r).tren ρ))) :
    TmEq S Φ Δ ((Tm.com (.list A) r r' φ t b).tren ρ)
      ((Tm.cons (.com A r r' φ th bh) (.com (.list A) r r' φ tt bt)).tren ρ)
      (.list ((A.dsubst1 r').tren ρ)) := by
  rw [Ty.dsubst1_tren]; rw [Ty.dsubst1_tren] at hb hbh hbt hbeq
  rw [Tm.dsubst1_tren, Ty.dsubst1_tren] at hcap hcaph hcapt
  exact .com_list_cons hA ht hth htt hteq hb hbh hbt hbeq hcap hcaph hcapt

private theorem tren_mk_fhcom_nil {S : Sig} {d m n : Nat} (ρ : TRen m n)
    {Φ : FaceCtx d} {Δ : Ctx d m} {A : Ty d n} {r r' : Dim d} {φ : Cof d}
    {t : Tm (d + 1) n} {b : Tm d n}
    (hA : TyWf S Φ Δ (A.tren ρ))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) ((Ty.list A).dshift.tren ρ))
    (hteq : TmEq S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) .nil ((Ty.list A).dshift.tren ρ))
    (hb : HasType S Φ Δ (b.tren ρ) (.list (A.tren ρ)))
    (hbeq : TmEq S Φ Δ (b.tren ρ) .nil (.list (A.tren ρ))) :
    TmEq S Φ Δ ((Tm.fhcom (.list A) r r' φ t b).tren ρ) .nil (.list (A.tren ρ)) := by
  rw [← Ty.dsubst_tren_comm] at ht hteq
  exact .fhcom_nil hA ht hteq hb hbeq

private theorem tren_mk_fhcom_cons {S : Sig} {d m n : Nat} (ρ : TRen m n)
    {Φ : FaceCtx d} {Δ : Ctx d m} {A : Ty d n} {r r' : Dim d} {φ : Cof d}
    {t th tt : Tm (d + 1) n} {b bh bt : Tm d n}
    (hA : TyWf S Φ Δ (A.tren ρ))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) ((Ty.list A).dshift.tren ρ))
    (hth : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (th.tren ρ) (A.dshift.tren ρ))
    (htt : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (tt.tren ρ) ((Ty.list A).dshift.tren ρ))
    (hteq : TmEq S (φ.dshift :: Φ.dshift) Δ.dshift (t.tren ρ) (.cons (th.tren ρ) (tt.tren ρ)) ((Ty.list A).dshift.tren ρ))
    (hb : HasType S Φ Δ (b.tren ρ) (.list (A.tren ρ)))
    (hbh : HasType S Φ Δ (bh.tren ρ) (A.tren ρ))
    (hbt : HasType S Φ Δ (bt.tren ρ) (.list (A.tren ρ)))
    (hbeq : TmEq S Φ Δ (b.tren ρ) (.cons (bh.tren ρ) (bt.tren ρ)) (.list (A.tren ρ)))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tren ρ) (b.tren ρ) (.list (A.tren ρ)))
    (hcaph : TmEq S (φ :: Φ) Δ ((th.dsubst1 r).tren ρ) (bh.tren ρ) (A.tren ρ))
    (hcapt : TmEq S (φ :: Φ) Δ ((tt.dsubst1 r).tren ρ) (bt.tren ρ) (.list (A.tren ρ))) :
    TmEq S Φ Δ ((Tm.fhcom (.list A) r r' φ t b).tren ρ)
      ((Tm.cons (.com A.dshift r r' φ th bh) (.fhcom (.list A) r r' φ tt bt)).tren ρ)
      (.list (A.tren ρ)) := by
  simp only [Tm.tren, ← Ty.dsubst_tren_comm]
  rw [← Ty.dsubst_tren_comm] at ht hth htt hteq
  rw [Tm.dsubst1_tren] at hcap hcaph hcapt
  exact .fhcom_cons hA ht hth htt hteq hb hbh hbt hbeq hcap hcaph hcapt

theorem RenValid.lift2_same {d m n : Nat} {Δ : Ctx d m} {Γ : Ctx d n} {ρ : TRen m n}
    (hρ : RenValid Δ Γ ρ) (A : Ty d n) :
    RenValid (.snoc (.snoc Δ (A.tren ρ)) (A.tren ρ).tshift) (.snoc (.snoc Γ A) A.tshift) (TRen.lift2 ρ) := by
  have h := (hρ.lift A).lift A.tshift
  simpa only [TRen.lift2, Ty.tshift_tren] using h

set_option maxHeartbeats 3600000 in
mutual
  theorem TyWf.tren {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}, TyWf S Φ Γ A → ∀ {m : Nat} {Δ : Ctx d m} {ρ : TRen m n}, CtxWf S Φ Δ → RenValid Δ Γ ρ → TyWf S Φ Δ (A.tren ρ)
    | _, _, _, _, _, .empty _, _, _, ρ => fun hΔ hρ => .empty hΔ
    | _, _, _, _, _, .unit _, _, _, ρ => fun hΔ hρ => .unit hΔ
    | _, _, _, _, _, .bool _, _, _, ρ => fun hΔ hρ => .bool hΔ
    | _, _, _, _, _, .nat _, _, _, ρ => fun hΔ hρ => .nat hΔ
    | _, _, _, _, _, .sum hA hB, _, _, ρ => fun hΔ hρ => .sum (hA.tren hΔ hρ) (hB.tren hΔ hρ)
    | _, _, _, _, _, .pi hA hB, _, _, ρ => fun hΔ hρ =>
        let hA' := hA.tren hΔ hρ
        .pi hA' (hB.tren (.snoc hΔ hA') (hρ.lift _))
    | _, _, _, _, _, .sigma hA hB, _, _, ρ => fun hΔ hρ =>
        let hA' := hA.tren hΔ hρ
        .sigma hA' (hB.tren (.snoc hΔ hA') (hρ.lift _))
    | _, _, _, _, _, .pathP hA h0 h1, _, _, ρ => fun hΔ hρ => by
        have hA' := hA.tren hΔ.dshift hρ.dshift
        have h0' := h0.tren hΔ hρ; rw [Ty.dsubst1_tren] at h0'
        have h1' := h1.tren hΔ hρ; rw [Ty.dsubst1_tren] at h1'
        exact .pathP hA' h0' h1'
    | _, _, _, _, _, .u l _, _, _, _ => fun hΔ _ => .u l hΔ
    | _, _, _, _, _, .el ha, _, _, _ => fun hΔ hρ => .el (ha.tren hΔ hρ)
    | _, _, _, _, _, .glue hT hB he, _, _, _ => fun hΔ hρ => by
        have he' := he.tren (hΔ.faceCons _) hρ; rw [equivTy_tren] at he'
        exact .glue (hT.tren (hΔ.faceCons _) hρ) (hB.tren hΔ hρ) he'
    | _, _, _, _, _, .list hA, _, _, _ => fun hΔ hρ => .list (hA.tren hΔ hρ)
    | _, _, _, _, _, .s1 _, _, _, _ => fun hΔ _ => .s1 hΔ
    | _, _, _, _, _, .susp hA, _, _, _ => fun hΔ hρ => .susp (hA.tren hΔ hρ)
    | _, _, _, _, _, .trunc hA, _, _, _ => fun hΔ hρ => .trunc (hA.tren hΔ hρ)
    | _, _, _, _, _, .id hA h0 h1, _, _, _ => fun hΔ hρ => .id (hA.tren hΔ hρ) (h0.tren hΔ hρ) (h1.tren hΔ hρ)
    | _, _, _, _, _, .quot (A := A0) hA hR, _, Δ, ρ => fun hΔ hρ => by
        have hA' := hA.tren hΔ hρ
        have hΔ1 := CtxWf.snoc hΔ hA'
        have hA's := hA.tren hΔ1 ((RenValid.shift Δ _).comp hρ); rw [← Ty.tren_comp] at hA's
        exact .quot hA' (hR.tren (.snoc hΔ1 hA's) (hρ.lift2_same A0))
    | _, _, _, _, _, .pushout hA hB hC hf hg, _, _, _ => fun hΔ hρ => by
        have hf' := hf.tren hΔ hρ; simp only [Ty.tren, ← Ty.tshift_tren] at hf'
        have hg' := hg.tren hΔ hρ; simp only [Ty.tren, ← Ty.tshift_tren] at hg'
        exact .pushout (hA.tren hΔ hρ) (hB.tren hΔ hρ) (hC.tren hΔ hρ) hf' hg'

  theorem HasType.tren {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n}, HasType S Φ Γ t A → ∀ {m : Nat} {Δ : Ctx d m} {ρ : TRen m n}, CtxWf S Φ Δ → RenValid Δ Γ ρ → HasType S Φ Δ (t.tren ρ) (A.tren ρ)
    | _, _, _, _, _, _, .var _ x, _, _, ρ => fun hΔ hρ => by rw [hρ x]; exact .var hΔ _
    | _, _, _, _, _, _, .const _ hc hlen, _, _, ρ => fun hΔ _ => by rw [Ty.closedShift_tren]; exact .const hΔ hc hlen
    | _, _, _, _, _, _, .emptyRec hC ht, _, _, ρ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren]
        exact .emptyRec (hC.tren (.snoc hΔ (.empty hΔ)) (hρ.lift .empty)) (ht.tren hΔ hρ)
    | _, _, _, _, _, _, .tt _, _, _, ρ => fun hΔ hρ => .tt hΔ
    | _, _, _, _, _, _, .true _, _, _, ρ => fun hΔ hρ => .true hΔ
    | _, _, _, _, _, _, .false _, _, _, ρ => fun hΔ hρ => .false hΔ
    | _, _, _, _, _, _, .boolRec hC ht h0 h1, _, _, ρ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren]
        have h0' := h0.tren hΔ hρ; rw [Ty.tsubst1_tren] at h0'
        have h1' := h1.tren hΔ hρ; rw [Ty.tsubst1_tren] at h1'
        exact .boolRec (hC.tren (.snoc hΔ (.bool hΔ)) (hρ.lift .bool)) (ht.tren hΔ hρ) h0' h1'
    | _, _, _, _, _, _, .zero _, _, _, ρ => fun hΔ hρ => .zero hΔ
    | _, _, _, _, _, _, .natLit k _, _, _, _ => fun hΔ _ => .natLit k hΔ
    | _, _, _, _, _, _, .succ ht, _, _, ρ => fun hΔ hρ => .succ (ht.tren hΔ hρ)
    | _, _, _, _, _, _, .natRec hC hz hs ht, _, _, ρ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren]
        have hC' := hC.tren (.snoc hΔ (.nat hΔ)) (hρ.lift .nat)
        have hz' := hz.tren hΔ hρ; rw [Ty.tsubst1_tren] at hz'
        have hs' := hs.tren (.snoc (.snoc hΔ (.nat hΔ)) hC') ((hρ.lift .nat).lift _)
        change HasType S _ _ (Tm.tren (TRen.lift2 ρ) _) (Ty.tren (TRen.lift2 ρ) _) at hs'
        rw [Ty.natStep_tren] at hs'
        exact .natRec hC' hz' hs' (ht.tren hΔ hρ)
    | _, _, _, _, _, _, .inl hA hB ht, _, _, ρ => fun hΔ hρ => .inl (hA.tren hΔ hρ) (hB.tren hΔ hρ) (ht.tren hΔ hρ)
    | _, _, _, _, _, _, .inr hA hB hu, _, _, ρ => fun hΔ hρ => .inr (hA.tren hΔ hρ) (hB.tren hΔ hρ) (hu.tren hΔ hρ)
    | _, _, _, _, _, _, .sumRec (A := A0) (B := B0) hA hB hC hu hv ht, _, _, ρ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren]
        have hA' := hA.tren hΔ hρ
        have hB' := hB.tren hΔ hρ
        have hC' := hC.tren (.snoc hΔ (.sum hA' hB')) (hρ.lift (.sum A0 B0))
        have hu' := hu.tren (.snoc hΔ hA') (hρ.lift A0); rw [Ty.inlSub_tren] at hu'
        have hv' := hv.tren (.snoc hΔ hB') (hρ.lift B0); rw [Ty.inrSub_tren] at hv'
        exact .sumRec hA' hB' hC' hu' hv' (ht.tren hΔ hρ)
    | _, _, _, _, _, _, .lam hA ht, _, _, ρ => fun hΔ hρ =>
        let hA' := hA.tren hΔ hρ
        .lam hA' (ht.tren (.snoc hΔ hA') (hρ.lift _))
    | _, _, _, _, _, _, .app hf hu, _, _, ρ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren]
        exact .app (hf.tren hΔ hρ) (hu.tren hΔ hρ)
    | _, _, _, _, _, _, .pair hA hB ht hu, _, _, ρ => fun hΔ hρ => by
        have hA' := hA.tren hΔ hρ
        have hu' := hu.tren hΔ hρ; rw [Ty.tsubst1_tren] at hu'
        exact .pair hA' (hB.tren (.snoc hΔ hA') (hρ.lift _)) (ht.tren hΔ hρ) hu'
    | _, _, _, _, _, _, .fst hp, _, _, ρ => fun hΔ hρ => .fst (hp.tren hΔ hρ)
    | _, _, _, _, _, _, .snd hp, _, _, ρ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren]
        exact .snd (hp.tren hΔ hρ)
    | _, _, _, _, _, _, .plam hA ht h0 h1, _, _, ρ => fun hΔ hρ => by
        have hA' := hA.tren hΔ.dshift hρ.dshift
        have ht' := ht.tren hΔ.dshift hρ.dshift
        have h0' := h0.tren hΔ hρ; rw [Tm.dsubst1_tren, Ty.dsubst1_tren] at h0'
        have h1' := h1.tren hΔ hρ; rw [Tm.dsubst1_tren, Ty.dsubst1_tren] at h1'
        exact .plam hA' ht' h0' h1'
    | _, _, _, _, _, _, .papp hp r, _, _, ρ => fun hΔ hρ => by
        rw [Ty.dsubst1_tren]
        exact .papp (hp.tren hΔ hρ) r
    | _, _, _, _, _, _, .abort hbot hA, _, _, ρ => fun hΔ hρ => .abort hbot (hA.tren hΔ hρ)
    | _, _, _, _, _, _, .split hcov hA ht hu hov, _, _, ρ => fun hΔ hρ =>
        .split hcov (hA.tren hΔ hρ) (ht.tren (hΔ.faceCons _) hρ)
          (hu.tren (hΔ.faceCons _) hρ) (hov.tren ((hΔ.faceCons _).faceCons _) hρ)
    | _, _, _, _, _, _, .com hA ht hb hcap, _, _, ρ => fun hΔ hρ =>
        tren_mk_com ρ (hA.tren hΔ.dshift hρ.dshift) (ht.tren (hΔ.dshift.faceCons _) hρ.dshift)
          (hb.tren hΔ hρ) (hcap.tren (hΔ.faceCons _) hρ)
    | _, _, _, _, _, _, .fhcom hd hA ht hb hcap, _, _, ρ => fun hΔ hρ =>
        tren_mk_fhcom ρ hd (hA.tren hΔ hρ) (ht.tren (hΔ.dshift.faceCons _) hρ.dshift)
          (hb.tren hΔ hρ) (hcap.tren (hΔ.faceCons _) hρ)
    | _, _, _, _, _, _, .ann hA ht, _, _, ρ => fun hΔ hρ => .ann (hA.tren hΔ hρ) (ht.tren hΔ hρ)
    | _, _, _, _, _, _, .cEmpty l _, _, _, _ => fun hΔ _ => .cEmpty l hΔ
    | _, _, _, _, _, _, .cUnit l _, _, _, _ => fun hΔ _ => .cUnit l hΔ
    | _, _, _, _, _, _, .cBool l _, _, _, _ => fun hΔ _ => .cBool l hΔ
    | _, _, _, _, _, _, .cNat l _, _, _, _ => fun hΔ _ => .cNat l hΔ
    | _, _, _, _, _, _, .cU hjl _, _, _, _ => fun hΔ _ => .cU hjl hΔ
    | _, _, _, _, _, _, .cSum ha hb, _, _, _ => fun hΔ hρ => .cSum (ha.tren hΔ hρ) (hb.tren hΔ hρ)
    | _, _, _, _, _, _, .cPi ha hb, _, _, _ => fun hΔ hρ =>
        let ha' := ha.tren hΔ hρ
        .cPi ha' (hb.tren (.snoc hΔ (.el ha')) (hρ.lift _))
    | _, _, _, _, _, _, .cSigma ha hb, _, _, _ => fun hΔ hρ =>
        let ha' := ha.tren hΔ hρ
        .cSigma ha' (hb.tren (.snoc hΔ (.el ha')) (hρ.lift _))
    | _, _, _, _, _, _, .cPathP ha h0 h1, _, _, _ => fun hΔ hρ => by
        have ha' := ha.tren hΔ.dshift hρ.dshift
        have h0' := h0.tren hΔ hρ; change HasType S _ _ _ (.el (Tm.tren _ _)) at h0'; rw [Tm.dsubst1_tren] at h0'
        have h1' := h1.tren hΔ hρ; change HasType S _ _ _ (.el (Tm.tren _ _)) at h1'; rw [Tm.dsubst1_tren] at h1'
        exact .cPathP ha' h0' h1'
    | _, _, _, _, _, _, .cGlue ht hb he, _, _, _ => fun hΔ hρ => by
        have he' := he.tren (hΔ.faceCons _) hρ; rw [equivTy_tren] at he'
        exact .cGlue (ht.tren (hΔ.faceCons _) hρ) (hb.tren hΔ hρ) he'
    | _, _, _, _, _, _, .lift ha, _, _, _ => fun hΔ hρ => .lift (ha.tren hΔ hρ)
    | _, _, _, _, _, _, .glueTm hT hB he ht ha hbd, _, _, _ => fun hΔ hρ => by
        have he' := he.tren (hΔ.faceCons _) hρ; rw [equivTy_tren] at he'
        exact .glueTm (hT.tren (hΔ.faceCons _) hρ) (hB.tren hΔ hρ) he'
          (ht.tren (hΔ.faceCons _) hρ) (ha.tren hΔ hρ) (hbd.tren (hΔ.faceCons _) hρ)
    | _, _, _, _, _, _, .unglue hT hB he hg, _, _, _ => fun hΔ hρ => by
        have he' := he.tren (hΔ.faceCons _) hρ; rw [equivTy_tren] at he'
        exact .unglue (hT.tren (hΔ.faceCons _) hρ) (hB.tren hΔ hρ) he' (hg.tren hΔ hρ)
    | _, _, _, _, _, _, .nil hA, _, _, _ => fun hΔ hρ => .nil (hA.tren hΔ hρ)
    | _, _, _, _, _, _, .cons hh ht, _, _, _ => fun hΔ hρ => .cons (hh.tren hΔ hρ) (ht.tren hΔ hρ)
    | _, _, Φ, Γ, _, _, .listRec (A := A0) (C := C0) hA hC hz hc hxs, _, Δ, ρ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren]
        have hA' := hA.tren hΔ hρ
        have hA's : TyWf S Φ (.snoc Δ (A0.tren ρ)) (A0.tren ρ).tshift := by
          rw [Ty.tshift, Ty.tren_comp]; exact hA.tren (.snoc hΔ hA') ((RenValid.shift Δ (A0.tren ρ)).comp hρ)
        have hΔ2 : CtxWf S Φ (.snoc (.snoc Δ (A0.tren ρ)) (.list (A0.tren ρ).tshift)) :=
          .snoc (.snoc hΔ hA') (.list hA's)
        have hC' := hC.tren (.snoc hΔ (.list hA')) (hρ.lift (.list A0))
        have hCm : TyWf S Φ (.snoc (.snoc Δ (A0.tren ρ)) (.list (A0.tren ρ).tshift)) ((C0.tren (TRen.lift ρ)).tren TRen.listMotive) := by
          rw [Ty.tren_comp]; exact hC.tren hΔ2 ((RenValid.listMotive Δ (A0.tren ρ)).comp (hρ.lift (.list A0)))
        have hz' := hz.tren hΔ hρ; rw [Ty.tsubst1_tren] at hz'
        have hρ2 : RenValid (.snoc (.snoc Δ (A0.tren ρ)) (.list (A0.tren ρ).tshift))
            (.snoc (.snoc Γ A0) (.list A0.tshift)) (TRen.lift2 ρ) := by
          have h := (hρ.lift A0).lift (.list A0.tshift)
          simpa only [TRen.lift2, Ty.tren, Ty.tshift_tren] using h
        have hρ3 : RenValid (.snoc (.snoc (.snoc Δ (A0.tren ρ)) (.list (A0.tren ρ).tshift)) ((C0.tren (TRen.lift ρ)).tren TRen.listMotive))
            (.snoc (.snoc (.snoc Γ A0) (.list A0.tshift)) (C0.tren TRen.listMotive)) (TRen.lift3 ρ) := by
          have h := hρ2.lift (C0.tren TRen.listMotive)
          simpa only [TRen.lift3, Ty.listMotive_tren] using h
        have hc' := hc.tren (.snoc hΔ2 hCm) hρ3
        rw [Ty.listStep_tren] at hc'
        exact .listRec hA' hC' hz' hc' (hxs.tren hΔ hρ)
    | _, _, _, _, _, _, .cList ha, _, _, _ => fun hΔ hρ => .cList (ha.tren hΔ hρ)
    | _, _, _, _, _, _, .base _, _, _, _ => fun hΔ _ => .base hΔ
    | _, _, _, _, _, _, .loop r _, _, _, _ => fun hΔ _ => .loop r hΔ
    | _, _, _, _, _, _, .s1Rec hC hb hl hl0 hl1 hx, _, _, ρ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren]
        have hC' := hC.tren (.snoc hΔ (.s1 hΔ)) (hρ.lift .s1)
        have hb' := hb.tren hΔ hρ; rw [Ty.tsubst1_tren] at hb'
        have hl' := hl.tren hΔ.dshift hρ.dshift
        rw [Ty.tsubst1_tren, ← Ty.dsubst_tren_comm] at hl'
        have hl0' := hl0.tren hΔ hρ; rw [Tm.dsubst1_tren, Ty.tsubst1_tren] at hl0'
        have hl1' := hl1.tren hΔ hρ; rw [Tm.dsubst1_tren, Ty.tsubst1_tren] at hl1'
        exact .s1Rec hC' hb' hl' hl0' hl1' (hx.tren hΔ hρ)
    | _, _, _, _, _, _, .cS1 l _, _, _, _ => fun hΔ _ => .cS1 l hΔ
    | _, _, _, _, _, _, .north hA, _, _, _ => fun hΔ hρ => .north (hA.tren hΔ hρ)
    | _, _, _, _, _, _, .south hA, _, _, _ => fun hΔ hρ => .south (hA.tren hΔ hρ)
    | _, _, _, _, _, _, .merid r ha, _, _, _ => fun hΔ hρ => .merid r (ha.tren hΔ hρ)
    | _, _, _, _, _, _, .suspRec (A := A0) hA hC hn hs hm hm0 hm1 hx, _, _, ρ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren]
        have hA' := hA.tren hΔ hρ
        have hC' := hC.tren (.snoc hΔ (.susp hA')) (hρ.lift (.susp A0))
        have hn' := hn.tren hΔ hρ; rw [Ty.tsubst1_tren] at hn'
        have hs' := hs.tren hΔ hρ; rw [Ty.tsubst1_tren] at hs'
        have hm' := hm.tren (.snoc hΔ.dshift hA'.dshift) (by
          simpa only [Ty.dsubst_tren_comm] using hρ.dshift.lift A0.dshift)
        rw [Ty.suspMerid_tren] at hm'
        have hm0' := hm0.tren (.snoc hΔ hA') (hρ.lift A0)
        rw [Tm.dsubst1_tren, ← Tm.tshift_tren, ← Ty.tshift_tren, Ty.tsubst1_tren] at hm0'
        have hm1' := hm1.tren (.snoc hΔ hA') (hρ.lift A0)
        rw [Tm.dsubst1_tren, ← Tm.tshift_tren, ← Ty.tshift_tren, Ty.tsubst1_tren] at hm1'
        exact .suspRec hA' hC' hn' hs' hm' hm0' hm1' (hx.tren hΔ hρ)
    | _, _, _, _, _, _, .coeSusp hA hb, _, _, ρ => fun hΔ hρ => by
        simp only [Ty.tren, Ty.dsubst1_tren]
        have hb' := hb.tren hΔ hρ; simp only [Ty.tren, Ty.dsubst1_tren] at hb'
        exact .coeSusp (hA.tren hΔ.dshift hρ.dshift) hb'
    | _, _, _, _, _, _, .cSusp ha, _, _, _ => fun hΔ hρ => .cSusp (ha.tren hΔ hρ)
    | _, _, _, _, _, _, .inTrunc ha, _, _, _ => fun hΔ hρ => .inTrunc (ha.tren hΔ hρ)
    | _, _, _, _, _, _, .squash r hx hy, _, _, _ => fun hΔ hρ => .squash r (hx.tren hΔ hρ) (hy.tren hΔ hρ)
    | _, _, _, _, _, _, .truncRec (A := A0) hA hC hf hsq hx, _, _, ρ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren]
        have hA' := hA.tren hΔ hρ
        have hC' := hC.tren (.snoc hΔ (.trunc hA')) (hρ.lift (.trunc A0))
        have hf' := hf.tren (.snoc hΔ hA') (hρ.lift A0); rw [Ty.inTruncSub_tren] at hf'
        have hsq' := hsq.tren hΔ hρ; rw [truncSqTy_tren] at hsq'
        exact .truncRec hA' hC' hf' hsq' (hx.tren hΔ hρ)
    | _, _, _, _, _, _, .coeTrunc hA hb, _, _, ρ => fun hΔ hρ => by
        simp only [Ty.tren, Ty.dsubst1_tren]
        have hb' := hb.tren hΔ hρ; simp only [Ty.tren, Ty.dsubst1_tren] at hb'
        exact .coeTrunc (hA.tren hΔ.dshift hρ.dshift) hb'
    | _, _, _, _, _, _, .cTrunc ha, _, _, _ => fun hΔ hρ => .cTrunc (ha.tren hΔ hρ)
    | _, _, _, _, _, _, .idIn hA h0 h1 hp hc, _, _, ρ => fun hΔ hρ => by
        have hp' := hp.tren hΔ hρ; simp only [Ty.tren, ← Ty.dsubst_tren_comm] at hp'
        have hc' := hc.tren (hΔ.dshift.faceCons _) hρ.dshift
        simp only [Tm.tren, ← Tm.dsubst_tren_comm, ← Ty.dsubst_tren_comm] at hc'
        exact .idIn (hA.tren hΔ hρ) (h0.tren hΔ hρ) (h1.tren hΔ hρ) hp' hc'
    | _, _, Φ, Γ, _, _, .idRec (A := A0) (a0 := a0) hA h0 hC hd he, _, Δ, ρ => fun hΔ hρ => by
        rw [Ty.tsubst2_tren]
        have hA' := hA.tren hΔ hρ
        have h0' := h0.tren hΔ hρ
        have hΔ1 : CtxWf S Φ (.snoc Δ (A0.tren ρ)) := .snoc hΔ hA'
        have hA's : TyWf S Φ (.snoc Δ (A0.tren ρ)) (A0.tren ρ).tshift := by
          rw [Ty.tshift, Ty.tren_comp]; exact hA.tren hΔ1 ((RenValid.shift Δ _).comp hρ)
        have h0's : HasType S Φ (.snoc Δ (A0.tren ρ)) (a0.tren ρ).tshift (A0.tren ρ).tshift := by
          rw [Ty.tshift, Tm.tshift, Ty.tren_comp, Tm.tren_comp]
          exact h0.tren hΔ1 ((RenValid.shift Δ _).comp hρ)
        have hIdTy : TyWf S Φ (.snoc Δ (A0.tren ρ)) (.id (A0.tren ρ).tshift (a0.tren ρ).tshift (.var 0)) :=
          .id hA's h0's (.var hΔ1 0)
        have hρ2 : RenValid (.snoc (.snoc Δ (A0.tren ρ)) (.id (A0.tren ρ).tshift (a0.tren ρ).tshift (.var 0)))
            (.snoc (.snoc Γ A0) (.id A0.tshift a0.tshift (.var 0))) (TRen.lift2 ρ) := by
          have h := (hρ.lift A0).lift (.id A0.tshift a0.tshift (.var 0))
          simpa only [TRen.lift2, Ty.tren, Ty.tshift_tren, Tm.tshift_tren, Tm.tren, TRen.lift, Fin.cases_zero] using h
        have hC' := hC.tren (.snoc hΔ1 hIdTy) hρ2
        have hd' := hd.tren hΔ hρ; rw [Ty.tsubst2_tren, Tm.reflId_tren] at hd'
        exact .idRec hA' h0' hC' hd' (he.tren hΔ hρ)
    | _, _, _, _, _, _, .coeId hA h0 h1 hb, _, _, ρ => fun hΔ hρ => by
        simp only [Ty.tren, Ty.dsubst1_tren, Tm.dsubst1_tren]
        have hb' := hb.tren hΔ hρ; simp only [Ty.tren, Ty.dsubst1_tren, Tm.dsubst1_tren] at hb'
        exact .coeId (hA.tren hΔ.dshift hρ.dshift) (h0.tren hΔ.dshift hρ.dshift) (h1.tren hΔ.dshift hρ.dshift) hb'
    | _, _, _, _, _, _, .cId ha h0 h1, _, _, _ => fun hΔ hρ => .cId (ha.tren hΔ hρ) (h0.tren hΔ hρ) (h1.tren hΔ hρ)
    | _, _, _, _, _, _, .quotIn (A := A0) hA hR ha, _, Δ, ρ => fun hΔ hρ => by
        have hA' := hA.tren hΔ hρ
        have hΔ1 := CtxWf.snoc hΔ hA'
        have hA's := hA.tren hΔ1 ((RenValid.shift Δ _).comp hρ); rw [← Ty.tren_comp] at hA's
        exact .quotIn hA' (hR.tren (.snoc hΔ1 hA's) (hρ.lift2_same A0)) (ha.tren hΔ hρ)
    | _, _, _, _, _, _, .quotEq (A := A0) r hA hR h0 h1 hrel, _, Δ, ρ => fun hΔ hρ => by
        have hA' := hA.tren hΔ hρ
        have hΔ1 := CtxWf.snoc hΔ hA'
        have hA's := hA.tren hΔ1 ((RenValid.shift Δ _).comp hρ); rw [← Ty.tren_comp] at hA's
        have hrel' := hrel.tren hΔ hρ; rw [Ty.tsubst2_tren] at hrel'
        exact .quotEq r hA' (hR.tren (.snoc hΔ1 hA's) (hρ.lift2_same A0)) (h0.tren hΔ hρ) (h1.tren hΔ hρ) hrel'
    | _, _, _, _, _, _, .quotTrunc r s hx hy hp hq, _, _, ρ => fun hΔ hρ => by
        have hp' := hp.tren hΔ hρ; simp only [Ty.tren, ← Ty.dsubst_tren_comm] at hp'
        have hq' := hq.tren hΔ hρ; simp only [Ty.tren, ← Ty.dsubst_tren_comm] at hq'
        exact .quotTrunc r s (hx.tren hΔ hρ) (hy.tren hΔ hρ) hp' hq'
    | _, _, _, _, _, _, .quotRec (A := A0) (R := R0) hA hR hC hf heq htr hx, _, Δ, ρ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren]
        have hA' := hA.tren hΔ hρ
        have hΔ1 := CtxWf.snoc hΔ hA'
        have hA's := hA.tren hΔ1 ((RenValid.shift Δ _).comp hρ); rw [← Ty.tren_comp] at hA's
        have hR' := hR.tren (.snoc hΔ1 hA's) (hρ.lift2_same A0)
        have hC' := hC.tren (.snoc hΔ (.quot hA' hR')) (hρ.lift (.quot A0 R0))
        have hf' := hf.tren hΔ1 (hρ.lift A0); rw [Ty.quotInSub_tren] at hf'
        have heq' := heq.tren hΔ hρ; rw [quotEqTy_tren] at heq'
        have htr' := htr.tren hΔ hρ; rw [quotSetTy_tren] at htr'
        exact .quotRec hA' hR' hC' hf' heq' htr' (hx.tren hΔ hρ)
    | _, _, _, _, _, _, .coeQuot (A := A0) hA hR hb, _, Δ, ρ => fun hΔ hρ => by
        simp only [Ty.tren, Ty.dsubst1_tren]
        have hA' := hA.tren hΔ.dshift hρ.dshift
        have hΔ1 := CtxWf.snoc hΔ.dshift hA'
        have hA's := hA.tren hΔ1 ((RenValid.shift Δ.dshift _).comp hρ.dshift); rw [← Ty.tren_comp] at hA's
        have hR' := hR.tren (.snoc hΔ1 hA's) (hρ.dshift.lift2_same A0)
        have hb' := hb.tren hΔ hρ; simp only [Ty.tren, Ty.dsubst1_tren] at hb'
        exact .coeQuot hA' hR' hb'
    | _, _, _, _, _, _, .cQuot (a := a0) ha hr, _, Δ, ρ => fun hΔ hρ => by
        have ha' := ha.tren hΔ hρ
        have hΔ1 := CtxWf.snoc hΔ (.el ha')
        have ha's := TyWf.el (ha.tren hΔ1 ((RenValid.shift Δ _).comp hρ)); rw [← Tm.tren_comp] at ha's
        exact .cQuot ha' (hr.tren (.snoc hΔ1 ha's) (hρ.lift2_same (.el a0)))
    | _, _, _, _, _, _, .inlP hA hB hC hf hg ha, _, _, _ => fun hΔ hρ => by
        have hf' := hf.tren hΔ hρ; simp only [Ty.tren, ← Ty.tshift_tren] at hf'
        have hg' := hg.tren hΔ hρ; simp only [Ty.tren, ← Ty.tshift_tren] at hg'
        exact .inlP (hA.tren hΔ hρ) (hB.tren hΔ hρ) (hC.tren hΔ hρ) hf' hg' (ha.tren hΔ hρ)
    | _, _, _, _, _, _, .inrP hA hB hC hf hg hb, _, _, _ => fun hΔ hρ => by
        have hf' := hf.tren hΔ hρ; simp only [Ty.tren, ← Ty.tshift_tren] at hf'
        have hg' := hg.tren hΔ hρ; simp only [Ty.tren, ← Ty.tshift_tren] at hg'
        exact .inrP (hA.tren hΔ hρ) (hB.tren hΔ hρ) (hC.tren hΔ hρ) hf' hg' (hb.tren hΔ hρ)
    | _, _, _, _, _, _, .glueP r hA hB hC hf hg hc, _, _, _ => fun hΔ hρ => by
        have hf' := hf.tren hΔ hρ; simp only [Ty.tren, ← Ty.tshift_tren] at hf'
        have hg' := hg.tren hΔ hρ; simp only [Ty.tren, ← Ty.tshift_tren] at hg'
        exact .glueP r (hA.tren hΔ hρ) (hB.tren hΔ hρ) (hC.tren hΔ hρ) hf' hg' (hc.tren hΔ hρ)
    | _, _, _, _, _, _, .pushoutRec (A := A0) (B := B0) (C := C0) (f := f0) (g := g0)
        hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1 hx, _, _, ρ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren]
        have hA' := hA.tren hΔ hρ
        have hB' := hB.tren hΔ hρ
        have hC' := hC.tren hΔ hρ
        have hf' := hf.tren hΔ hρ; simp only [Ty.tren, ← Ty.tshift_tren] at hf'
        have hg' := hg.tren hΔ hρ; simp only [Ty.tren, ← Ty.tshift_tren] at hg'
        have hM' := hM.tren (.snoc hΔ (.pushout hA' hB' hC' hf' hg')) (hρ.lift (.pushout A0 B0 C0 f0 g0))
        have hfl' := hfl.tren (.snoc hΔ hA') (hρ.lift A0)
        rw [Ty.tren_tsubst, TSub.inlPSub_ren, ← Ty.tsubst_tren] at hfl'
        have hfr' := hfr.tren (.snoc hΔ hB') (hρ.lift B0)
        rw [Ty.tren_tsubst, TSub.inrPSub_ren, ← Ty.tsubst_tren] at hfr'
        have hfg' := hfg.tren (.snoc hΔ.dshift hC'.dshift) (by
          simpa only [Ty.dsubst_tren_comm] using hρ.dshift.lift C0.dshift)
        rw [Ty.tren_tsubst, TSub.gluePSub_ren, ← Ty.tsubst_tren, ← Ty.dsubst_tren_comm] at hfg'
        have hfg0' := hfg0.tren (.snoc hΔ hC') (hρ.lift C0)
        rw [Tm.dsubst1_tren, Tm.tren_tsubst, TSub.appVarSub_ren, ← Tm.tsubst_tren,
          tren_tsubst_appVarSub_inlP] at hfg0'
        have hfg1' := hfg1.tren (.snoc hΔ hC') (hρ.lift C0)
        rw [Tm.dsubst1_tren, Tm.tren_tsubst, TSub.appVarSub_ren, ← Tm.tsubst_tren,
          tren_tsubst_appVarSub_inrP] at hfg1'
        exact .pushoutRec hA' hB' hC' hf' hg' hM' hfl' hfr' hfg' hfg0' hfg1' (hx.tren hΔ hρ)
    | _, _, _, _, _, _, .coePushout hA hB hC hf hg hb, _, _, _ => fun hΔ hρ => by
        simp only [Ty.tren, Ty.dsubst1_tren, Tm.dsubst1_tren]
        have hf' := hf.tren hΔ.dshift hρ.dshift; simp only [Ty.tren, ← Ty.tshift_tren] at hf'
        have hg' := hg.tren hΔ.dshift hρ.dshift; simp only [Ty.tren, ← Ty.tshift_tren] at hg'
        have hb' := hb.tren hΔ hρ; simp only [Ty.tren, Ty.dsubst1_tren, Tm.dsubst1_tren] at hb'
        exact .coePushout (hA.tren hΔ.dshift hρ.dshift) (hB.tren hΔ.dshift hρ.dshift)
          (hC.tren hΔ.dshift hρ.dshift) hf' hg' hb'
    | _, _, _, _, _, _, .cPushout ha hb hc hf hg, _, _, _ => fun hΔ hρ => by
        have hf' := hf.tren hΔ hρ; rw [Ty.tren, ← Ty.tshift_tren] at hf'
        have hg' := hg.tren hΔ hρ; rw [Ty.tren, ← Ty.tshift_tren] at hg'
        exact .cPushout (ha.tren hΔ hρ) (hb.tren hΔ hρ) (hc.tren hΔ hρ) hf' hg'
    | _, _, _, _, _, _, .conv ht hAB, _, _, ρ => fun hΔ hρ => .conv (ht.tren hΔ hρ) (hAB.tren hΔ hρ)

  theorem TyEq.tren {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n}, TyEq S Φ Γ A B → ∀ {m : Nat} {Δ : Ctx d m} {ρ : TRen m n}, CtxWf S Φ Δ → RenValid Δ Γ ρ → TyEq S Φ Δ (A.tren ρ) (B.tren ρ)
    | _, _, _, _, _, _, .refl hA, _, _, ρ => fun hΔ hρ => .refl (hA.tren hΔ hρ)
    | _, _, _, _, _, _, .sym h', _, _, ρ => fun hΔ hρ => .sym (h'.tren hΔ hρ)
    | _, _, _, _, _, _, .trans h1 h2, _, _, ρ => fun hΔ hρ => .trans (h1.tren hΔ hρ) (h2.tren hΔ hρ)
    | _, _, _, _, _, _, .absurd hbot hA hB, _, _, ρ => fun hΔ hρ => .absurd hbot (hA.tren hΔ hρ) (hB.tren hΔ hρ)
    | _, _, _, _, _, _, .split hcov hA hB h1 h2, _, _, ρ => fun hΔ hρ =>
        .split hcov (hA.tren hΔ hρ) (hB.tren hΔ hρ)
          (h1.tren (hΔ.faceCons _) hρ) (h2.tren (hΔ.faceCons _) hρ)
    | _, _, _, _, _, _, .sum hA hB, _, _, ρ => fun hΔ hρ => .sum (hA.tren hΔ hρ) (hB.tren hΔ hρ)
    | _, _, _, _, _, _, .pi hAwf hA hB, _, _, ρ => fun hΔ hρ =>
        let hAwf' := hAwf.tren hΔ hρ
        .pi hAwf' (hA.tren hΔ hρ) (hB.tren (.snoc hΔ hAwf') (hρ.lift _))
    | _, _, _, _, _, _, .sigma hAwf hA hB, _, _, ρ => fun hΔ hρ =>
        let hAwf' := hAwf.tren hΔ hρ
        .sigma hAwf' (hA.tren hΔ hρ) (hB.tren (.snoc hΔ hAwf') (hρ.lift _))
    | _, _, _, _, _, _, .pathP hA h0 h1, _, _, ρ => fun hΔ hρ => by
        have hA' := hA.tren hΔ.dshift hρ.dshift
        have h0' := h0.tren hΔ hρ; rw [Ty.dsubst1_tren] at h0'
        have h1' := h1.tren hΔ hρ; rw [Ty.dsubst1_tren] at h1'
        exact .pathP hA' h0' h1'
    | _, _, _, _, _, _, .u_cong _ hEq, _, _, _ => fun hΔ _ => .u_cong hΔ hEq
    | _, _, _, _, _, _, .el_cong ha, _, _, _ => fun hΔ hρ => .el_cong (ha.tren hΔ hρ)
    | _, _, _, _, _, _, .el_cEmpty l _, _, _, _ => fun hΔ _ => .el_cEmpty l hΔ
    | _, _, _, _, _, _, .el_cUnit l _, _, _, _ => fun hΔ _ => .el_cUnit l hΔ
    | _, _, _, _, _, _, .el_cBool l _, _, _, _ => fun hΔ _ => .el_cBool l hΔ
    | _, _, _, _, _, _, .el_cNat l _, _, _, _ => fun hΔ _ => .el_cNat l hΔ
    | _, _, _, _, _, _, .el_cU hjl _, _, _, _ => fun hΔ _ => .el_cU hjl hΔ
    | _, _, _, _, _, _, .el_cSum ha hb, _, _, _ => fun hΔ hρ => .el_cSum (ha.tren hΔ hρ) (hb.tren hΔ hρ)
    | _, _, _, _, _, _, .el_cPi ha hb, _, _, _ => fun hΔ hρ =>
        let ha' := ha.tren hΔ hρ
        .el_cPi ha' (hb.tren (.snoc hΔ (.el ha')) (hρ.lift _))
    | _, _, _, _, _, _, .el_cSigma ha hb, _, _, _ => fun hΔ hρ =>
        let ha' := ha.tren hΔ hρ
        .el_cSigma ha' (hb.tren (.snoc hΔ (.el ha')) (hρ.lift _))
    | _, _, _, _, _, _, .el_cPathP ha h0 h1, _, _, _ => fun hΔ hρ => by
        have ha' := ha.tren hΔ.dshift hρ.dshift
        have h0' := h0.tren hΔ hρ; change HasType S _ _ _ (.el (Tm.tren _ _)) at h0'; rw [Tm.dsubst1_tren] at h0'
        have h1' := h1.tren hΔ hρ; change HasType S _ _ _ (.el (Tm.tren _ _)) at h1'; rw [Tm.dsubst1_tren] at h1'
        exact .el_cPathP ha' h0' h1'
    | _, _, _, _, _, _, .el_cGlue ht hb he, _, _, _ => fun hΔ hρ => by
        have he' := he.tren (hΔ.faceCons _) hρ; rw [equivTy_tren] at he'
        exact .el_cGlue (ht.tren (hΔ.faceCons _) hρ) (hb.tren hΔ hρ) he'
    | _, _, _, _, _, _, .el_lift ha, _, _, _ => fun hΔ hρ => .el_lift (ha.tren hΔ hρ)
    | _, _, _, _, _, _, .glue_face hφ hT hB he, _, _, _ => fun hΔ hρ => by
        have he' := he.tren (hΔ.faceCons _) hρ; rw [equivTy_tren] at he'
        exact .glue_face hφ (hT.tren (hΔ.faceCons _) hρ) (hB.tren hΔ hρ) he'
    | _, _, _, _, _, _, .glue_cong hφ hT hB he, _, _, _ => fun hΔ hρ => by
        have he' := he.tren (hΔ.faceCons _) hρ; rw [equivTy_tren] at he'
        exact .glue_cong hφ (hT.tren (hΔ.faceCons _) hρ) (hB.tren hΔ hρ) he'
    | _, _, _, _, _, _, .sum_inj_l h, _, _, _ => fun hΔ hρ => .sum_inj_l (h.tren hΔ hρ)
    | _, _, _, _, _, _, .sum_inj_r h, _, _, _ => fun hΔ hρ => .sum_inj_r (h.tren hΔ hρ)
    | _, _, _, _, _, _, .pi_inj_dom h, _, _, _ => fun hΔ hρ => .pi_inj_dom (h.tren hΔ hρ)
    | _, _, _, _, _, _, .pi_inj_cod h ha, _, _, _ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren, Ty.tsubst1_tren]; exact .pi_inj_cod (h.tren hΔ hρ) (ha.tren hΔ hρ)
    | _, _, _, _, _, _, .sigma_inj_dom h, _, _, _ => fun hΔ hρ => .sigma_inj_dom (h.tren hΔ hρ)
    | _, _, _, _, _, _, .sigma_inj_cod h ha, _, _, _ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren, Ty.tsubst1_tren]; exact .sigma_inj_cod (h.tren hΔ hρ) (ha.tren hΔ hρ)
    | _, _, _, _, _, _, .pathP_inj_ty r h, _, _, _ => fun hΔ hρ => by
        rw [Ty.dsubst1_tren, Ty.dsubst1_tren]; exact .pathP_inj_ty r (h.tren hΔ hρ)
    | _, _, _, _, _, _, .u_pred_inj h, _, _, _ => fun hΔ hρ => .u_pred_inj (h.tren hΔ hρ)
    | _, _, _, _, _, _, .u_succ_cong h, _, _, _ => fun hΔ hρ => .u_succ_cong (h.tren hΔ hρ)
    | _, _, _, _, _, _, .u_lmax_cong h1 h2, _, _, _ => fun hΔ hρ => .u_lmax_cong (h1.tren hΔ hρ) (h2.tren hΔ hρ)
    | _, _, _, _, _, _, .list h, _, _, _ => fun hΔ hρ => .list (h.tren hΔ hρ)
    | _, _, _, _, _, _, .el_cList ha, _, _, _ => fun hΔ hρ => .el_cList (ha.tren hΔ hρ)
    | _, _, _, _, _, _, .list_inj h, _, _, _ => fun hΔ hρ => .list_inj (h.tren hΔ hρ)
    | _, _, _, _, _, _, .el_cS1 l _, _, _, _ => fun hΔ _ => .el_cS1 l hΔ
    | _, _, _, _, _, _, .susp h, _, _, _ => fun hΔ hρ => .susp (h.tren hΔ hρ)
    | _, _, _, _, _, _, .el_cSusp ha, _, _, _ => fun hΔ hρ => .el_cSusp (ha.tren hΔ hρ)
    | _, _, _, _, _, _, .susp_inj h, _, _, _ => fun hΔ hρ => .susp_inj (h.tren hΔ hρ)
    | _, _, _, _, _, _, .trunc h, _, _, _ => fun hΔ hρ => .trunc (h.tren hΔ hρ)
    | _, _, _, _, _, _, .el_cTrunc ha, _, _, _ => fun hΔ hρ => .el_cTrunc (ha.tren hΔ hρ)
    | _, _, _, _, _, _, .trunc_inj h, _, _, _ => fun hΔ hρ => .trunc_inj (h.tren hΔ hρ)
    | _, _, _, _, _, _, .id hA h0 h1, _, _, _ => fun hΔ hρ => .id (hA.tren hΔ hρ) (h0.tren hΔ hρ) (h1.tren hΔ hρ)
    | _, _, _, _, _, _, .el_cId ha h0 h1, _, _, _ => fun hΔ hρ => .el_cId (ha.tren hΔ hρ) (h0.tren hΔ hρ) (h1.tren hΔ hρ)
    | _, _, _, _, _, _, .id_inj_ty h, _, _, _ => fun hΔ hρ => .id_inj_ty (h.tren hΔ hρ)
    | _, _, _, _, _, _, .quot (A := A0) hAwf hA hR, _, Δ, ρ => fun hΔ hρ => by
        have hAwf' := hAwf.tren hΔ hρ
        have hΔ1 := CtxWf.snoc hΔ hAwf'
        have hA's := hAwf.tren hΔ1 ((RenValid.shift Δ _).comp hρ); rw [← Ty.tren_comp] at hA's
        exact .quot hAwf' (hA.tren hΔ hρ) (hR.tren (.snoc hΔ1 hA's) (hρ.lift2_same A0))
    | _, _, _, _, _, _, .el_cQuot (a := a0) ha hr, _, Δ, ρ => fun hΔ hρ => by
        have ha' := ha.tren hΔ hρ
        have hΔ1 := CtxWf.snoc hΔ (.el ha')
        have ha's := TyWf.el (ha.tren hΔ1 ((RenValid.shift Δ _).comp hρ)); rw [← Tm.tren_comp] at ha's
        exact .el_cQuot ha' (hr.tren (.snoc hΔ1 ha's) (hρ.lift2_same (.el a0)))
    | _, _, _, _, _, _, .quot_inj_A h, _, _, _ => fun hΔ hρ => .quot_inj_A (h.tren hΔ hρ)
    | _, _, _, _, _, _, .quot_inj_R h h0 h1, _, _, _ => fun hΔ hρ => by
        rw [Ty.tsubst2_tren, Ty.tsubst2_tren]
        exact .quot_inj_R (h.tren hΔ hρ) (h0.tren hΔ hρ) (h1.tren hΔ hρ)
    | _, _, _, _, _, _, .pushout hA hB hC hf hg, _, _, _ => fun hΔ hρ => by
        have hf' := hf.tren hΔ hρ; simp only [Ty.tren, ← Ty.tshift_tren] at hf'
        have hg' := hg.tren hΔ hρ; simp only [Ty.tren, ← Ty.tshift_tren] at hg'
        exact .pushout (hA.tren hΔ hρ) (hB.tren hΔ hρ) (hC.tren hΔ hρ) hf' hg'
    | _, _, _, _, _, _, .el_cPushout ha hb hc hf hg, _, _, _ => fun hΔ hρ => by
        have hf' := hf.tren hΔ hρ; rw [Ty.tren, ← Ty.tshift_tren] at hf'
        have hg' := hg.tren hΔ hρ; rw [Ty.tren, ← Ty.tshift_tren] at hg'
        exact .el_cPushout (ha.tren hΔ hρ) (hb.tren hΔ hρ) (hc.tren hΔ hρ) hf' hg'
    | _, _, _, _, _, _, .pushout_inj_A h, _, _, _ => fun hΔ hρ => .pushout_inj_A (h.tren hΔ hρ)
    | _, _, _, _, _, _, .pushout_inj_B h, _, _, _ => fun hΔ hρ => .pushout_inj_B (h.tren hΔ hρ)
    | _, _, _, _, _, _, .pushout_inj_C h, _, _, _ => fun hΔ hρ => .pushout_inj_C (h.tren hΔ hρ)

  theorem TmEq.tren {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t u : Tm d n} {A : Ty d n}, TmEq S Φ Γ t u A → ∀ {m : Nat} {Δ : Ctx d m} {ρ : TRen m n}, CtxWf S Φ Δ → RenValid Δ Γ ρ → TmEq S Φ Δ (t.tren ρ) (u.tren ρ) (A.tren ρ)
    | _, _, _, _, _, _, _, .refl ht, _, _, ρ => fun hΔ hρ => .refl (ht.tren hΔ hρ)
    | _, _, _, _, _, _, _, .sym h', _, _, ρ => fun hΔ hρ => .sym (h'.tren hΔ hρ)
    | _, _, _, _, _, _, _, .trans h1 h2, _, _, ρ => fun hΔ hρ => .trans (h1.tren hΔ hρ) (h2.tren hΔ hρ)
    | _, _, _, _, _, _, _, .conv h' hAB, _, _, ρ => fun hΔ hρ => .conv (h'.tren hΔ hρ) (hAB.tren hΔ hρ)
    | _, _, _, _, _, _, _, .absurd hbot ht hu, _, _, ρ => fun hΔ hρ => .absurd hbot (ht.tren hΔ hρ) (hu.tren hΔ hρ)
    | _, _, _, _, _, _, _, .split hcov ht hu h1 h2, _, _, ρ => fun hΔ hρ =>
        .split hcov (ht.tren hΔ hρ) (hu.tren hΔ hρ)
          (h1.tren (hΔ.faceCons _) hρ) (h2.tren (hΔ.faceCons _) hρ)
    | _, _, _, _, _, _, _, .const_delta _ hc hlen, _, _, ρ => fun hΔ _ => by
        rw [Tm.closedShift_tren, Ty.closedShift_tren]
        exact .const_delta hΔ hc hlen
    | _, _, _, _, _, _, _, .const_cong _ hc hlen hEq, _, _, ρ => fun hΔ _ => by
        rw [Ty.closedShift_tren]
        exact .const_cong hΔ hc hlen hEq
    | _, _, _, _, _, _, _, .ann_beta hA ht, _, _, ρ => fun hΔ hρ => .ann_beta (hA.tren hΔ hρ) (ht.tren hΔ hρ)
    | _, _, _, _, _, _, _, .unit_eta ht hu, _, _, ρ => fun hΔ hρ => .unit_eta (ht.tren hΔ hρ) (hu.tren hΔ hρ)
    | _, _, _, _, _, _, _, .boolRec_true hC h0 h1, _, _, ρ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren]
        have h0' := h0.tren hΔ hρ; rw [Ty.tsubst1_tren] at h0'
        have h1' := h1.tren hΔ hρ; rw [Ty.tsubst1_tren] at h1'
        exact .boolRec_true (hC.tren (.snoc hΔ (.bool hΔ)) (hρ.lift .bool)) h0' h1'
    | _, _, _, _, _, _, _, .boolRec_false hC h0 h1, _, _, ρ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren]
        have h0' := h0.tren hΔ hρ; rw [Ty.tsubst1_tren] at h0'
        have h1' := h1.tren hΔ hρ; rw [Ty.tsubst1_tren] at h1'
        exact .boolRec_false (hC.tren (.snoc hΔ (.bool hΔ)) (hρ.lift .bool)) h0' h1'
    | _, _, _, _, _, _, _, .natLit_zero _, _, _, _ => fun hΔ _ => .natLit_zero hΔ
    | _, _, _, _, _, _, _, .natLit_succ k _, _, _, _ => fun hΔ _ => .natLit_succ k hΔ
    | _, _, _, _, _, _, _, .natRec_zero hC hz hs, _, _, ρ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren]
        have hC' := hC.tren (.snoc hΔ (.nat hΔ)) (hρ.lift .nat)
        have hz' := hz.tren hΔ hρ; rw [Ty.tsubst1_tren] at hz'
        have hs' := hs.tren (.snoc (.snoc hΔ (.nat hΔ)) hC') ((hρ.lift .nat).lift _)
        change HasType S _ _ (Tm.tren (TRen.lift2 ρ) _) (Ty.tren (TRen.lift2 ρ) _) at hs'
        rw [Ty.natStep_tren] at hs'
        exact .natRec_zero hC' hz' hs'
    | _, _, _, _, _, _, _, .natRec_succ hC hz hs ht, _, _, ρ => fun hΔ hρ => by
        rw [Tm.tsubst2_tren, Ty.tsubst1_tren]
        have hC' := hC.tren (.snoc hΔ (.nat hΔ)) (hρ.lift .nat)
        have hz' := hz.tren hΔ hρ; rw [Ty.tsubst1_tren] at hz'
        have hs' := hs.tren (.snoc (.snoc hΔ (.nat hΔ)) hC') ((hρ.lift .nat).lift _)
        change HasType S _ _ (Tm.tren (TRen.lift2 ρ) _) (Ty.tren (TRen.lift2 ρ) _) at hs'
        rw [Ty.natStep_tren] at hs'
        exact .natRec_succ hC' hz' hs' (ht.tren hΔ hρ)
    | _, _, _, _, _, _, _, .sumRec_inl (A := A0) (B := B0) hA hB hC hu hv ha, _, _, ρ => fun hΔ hρ => by
        rw [Tm.tsubst1_tren, Ty.tsubst1_tren]
        have hA' := hA.tren hΔ hρ
        have hB' := hB.tren hΔ hρ
        have hC' := hC.tren (.snoc hΔ (.sum hA' hB')) (hρ.lift (.sum A0 B0))
        have hu' := hu.tren (.snoc hΔ hA') (hρ.lift A0); rw [Ty.inlSub_tren] at hu'
        have hv' := hv.tren (.snoc hΔ hB') (hρ.lift B0); rw [Ty.inrSub_tren] at hv'
        exact .sumRec_inl hA' hB' hC' hu' hv' (ha.tren hΔ hρ)
    | _, _, _, _, _, _, _, .sumRec_inr (A := A0) (B := B0) hA hB hC hu hv hb, _, _, ρ => fun hΔ hρ => by
        rw [Tm.tsubst1_tren, Ty.tsubst1_tren]
        have hA' := hA.tren hΔ hρ
        have hB' := hB.tren hΔ hρ
        have hC' := hC.tren (.snoc hΔ (.sum hA' hB')) (hρ.lift (.sum A0 B0))
        have hu' := hu.tren (.snoc hΔ hA') (hρ.lift A0); rw [Ty.inlSub_tren] at hu'
        have hv' := hv.tren (.snoc hΔ hB') (hρ.lift B0); rw [Ty.inrSub_tren] at hv'
        exact .sumRec_inr hA' hB' hC' hu' hv' (hb.tren hΔ hρ)
    | _, _, _, _, _, _, _, .pi_beta hA ht hu, _, _, ρ => fun hΔ hρ => by
        rw [Tm.tsubst1_tren, Ty.tsubst1_tren]
        have hA' := hA.tren hΔ hρ
        exact .pi_beta hA' (ht.tren (.snoc hΔ hA') (hρ.lift _)) (hu.tren hΔ hρ)
    | _, _, _, _, _, _, _, .pi_eta hA hf hg heta, _, _, ρ => fun hΔ hρ => by
        have hA' := hA.tren hΔ hρ
        have h' := heta.tren (.snoc hΔ hA') (hρ.lift _)
        simp only [Tm.tren, ← Tm.tshift_tren] at h'
        exact .pi_eta hA' (hf.tren hΔ hρ) (hg.tren hΔ hρ) h'
    | _, _, _, _, _, _, _, .sigma_fst_beta hA hB ht hu, _, _, ρ => fun hΔ hρ => by
        have hA' := hA.tren hΔ hρ
        have hu' := hu.tren hΔ hρ; rw [Ty.tsubst1_tren] at hu'
        exact .sigma_fst_beta hA' (hB.tren (.snoc hΔ hA') (hρ.lift _)) (ht.tren hΔ hρ) hu'
    | _, _, _, _, _, _, _, .sigma_snd_beta hA hB ht hu, _, _, ρ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren]
        have hA' := hA.tren hΔ hρ
        have hu' := hu.tren hΔ hρ; rw [Ty.tsubst1_tren] at hu'
        exact .sigma_snd_beta hA' (hB.tren (.snoc hΔ hA') (hρ.lift _)) (ht.tren hΔ hρ) hu'
    | _, _, _, _, _, _, _, .sigma_eta hp hq hfst hsnd, _, _, ρ => fun hΔ hρ => by
        have hsnd' := hsnd.tren hΔ hρ; rw [Ty.tsubst1_tren] at hsnd'
        exact .sigma_eta (hp.tren hΔ hρ) (hq.tren hΔ hρ) (hfst.tren hΔ hρ) hsnd'
    | _, _, _, _, _, _, _, .papp_plam r hA ht h0 h1, _, _, ρ => fun hΔ hρ => by
        rw [Tm.dsubst1_tren, Ty.dsubst1_tren]
        have hA' := hA.tren hΔ.dshift hρ.dshift
        have ht' := ht.tren hΔ.dshift hρ.dshift
        have h0' := h0.tren hΔ hρ; rw [Tm.dsubst1_tren, Ty.dsubst1_tren] at h0'
        have h1' := h1.tren hΔ hρ; rw [Tm.dsubst1_tren, Ty.dsubst1_tren] at h1'
        exact .papp_plam r hA' ht' h0' h1'
    | _, _, _, _, _, _, _, .papp_zero hp, _, _, ρ => fun hΔ hρ => by
        rw [Ty.dsubst1_tren]
        exact .papp_zero (hp.tren hΔ hρ)
    | _, _, _, _, _, _, _, .papp_one hp, _, _, ρ => fun hΔ hρ => by
        rw [Ty.dsubst1_tren]
        exact .papp_one (hp.tren hΔ hρ)
    | _, _, _, _, _, _, _, .pathP_eta hp hq heta, _, _, ρ => fun hΔ hρ => by
        have h' := heta.tren hΔ.dshift hρ.dshift
        simp only [Tm.tren, Tm.dshift, ← Tm.dsubst_tren_comm] at h'
        exact .pathP_eta (hp.tren hΔ hρ) (hq.tren hΔ hρ) h'
    | _, _, _, _, _, _, _, .split_l hφ hA ht hu hov, _, _, ρ => fun hΔ hρ =>
        .split_l hφ (hA.tren hΔ hρ) (ht.tren (hΔ.faceCons _) hρ)
          (hu.tren (hΔ.faceCons _) hρ) (hov.tren ((hΔ.faceCons _).faceCons _) hρ)
    | _, _, _, _, _, _, _, .split_r hψ hA ht hu hov, _, _, ρ => fun hΔ hρ =>
        .split_r hψ (hA.tren hΔ hρ) (ht.tren (hΔ.faceCons _) hρ)
          (hu.tren (hΔ.faceCons _) hρ) (hov.tren ((hΔ.faceCons _).faceCons _) hρ)
    | _, _, _, _, _, _, _, .com_refl hrr' hA ht hb hcap, _, _, ρ => fun hΔ hρ =>
        tren_mk_com_refl ρ hrr' (hA.tren hΔ.dshift hρ.dshift) (ht.tren (hΔ.dshift.faceCons _) hρ.dshift)
          (hb.tren hΔ hρ) (hcap.tren (hΔ.faceCons _) hρ)
    | _, _, _, _, _, _, _, .com_face hφ hA ht hb hcap, _, _, ρ => fun hΔ hρ =>
        tren_mk_com_face ρ hφ (hA.tren hΔ.dshift hρ.dshift) (ht.tren (hΔ.dshift.faceCons _) hρ.dshift)
          (hb.tren hΔ hρ) (hcap.tren (hΔ.faceCons _) hρ)
    | _, _, _, _, _, _, _, .com_fhcom hd hA ht hb hcap, _, _, ρ => fun hΔ hρ =>
        tren_mk_com_fhcom ρ hd (hA.tren hΔ hρ) (ht.tren (hΔ.dshift.faceCons _) hρ.dshift)
          (hb.tren hΔ hρ) (hcap.tren (hΔ.faceCons _) hρ)
    | _, _, _, _, _, _, _, .com_pi hA hB ht hb hcap, _, _, ρ => fun hΔ hρ =>
        let hA' := hA.tren hΔ.dshift hρ.dshift
        tren_mk_com_pi ρ hA' (hB.tren (.snoc hΔ.dshift hA') (hρ.dshift.lift _))
          (ht.tren (hΔ.dshift.faceCons _) hρ.dshift) (hb.tren hΔ hρ) (hcap.tren (hΔ.faceCons _) hρ)
    | _, _, _, _, _, _, _, .com_sigma hA hB ht hb hcap, _, _, ρ => fun hΔ hρ =>
        let hA' := hA.tren hΔ.dshift hρ.dshift
        tren_mk_com_sigma ρ hA' (hB.tren (.snoc hΔ.dshift hA') (hρ.dshift.lift _))
          (ht.tren (hΔ.dshift.faceCons _) hρ.dshift) (hb.tren hΔ hρ) (hcap.tren (hΔ.faceCons _) hρ)
    | _, _, _, _, _, _, _, .com_pathP hA ha0 ha1 ht hb hcap, _, _, ρ => fun hΔ hρ =>
        tren_mk_com_pathP ρ (hA.tren hΔ.dshift.dshift hρ.dshift.dshift)
          (ha0.tren hΔ.dshift hρ.dshift) (ha1.tren hΔ.dshift hρ.dshift)
          (ht.tren (hΔ.dshift.faceCons _) hρ.dshift) (hb.tren hΔ hρ) (hcap.tren (hΔ.faceCons _) hρ)
    | _, _, _, _, _, _, _, .com_sum_inl hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0, _, _, ρ => fun hΔ hρ =>
        tren_mk_com_sum_inl ρ (hA.tren hΔ.dshift hρ.dshift) (hB.tren hΔ.dshift hρ.dshift)
          (ht.tren (hΔ.dshift.faceCons _) hρ.dshift) (ht0.tren (hΔ.dshift.faceCons _) hρ.dshift)
          (hteq.tren (hΔ.dshift.faceCons _) hρ.dshift) (hb.tren hΔ hρ) (hb0.tren hΔ hρ)
          (hbeq.tren hΔ hρ) (hcap.tren (hΔ.faceCons _) hρ) (hcap0.tren (hΔ.faceCons _) hρ)
    | _, _, _, _, _, _, _, .com_sum_inr hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0, _, _, ρ => fun hΔ hρ =>
        tren_mk_com_sum_inr ρ (hA.tren hΔ.dshift hρ.dshift) (hB.tren hΔ.dshift hρ.dshift)
          (ht.tren (hΔ.dshift.faceCons _) hρ.dshift) (ht0.tren (hΔ.dshift.faceCons _) hρ.dshift)
          (hteq.tren (hΔ.dshift.faceCons _) hρ.dshift) (hb.tren hΔ hρ) (hb0.tren hΔ hρ)
          (hbeq.tren hΔ hρ) (hcap.tren (hΔ.faceCons _) hρ) (hcap0.tren (hΔ.faceCons _) hρ)
    | _, _, _, _, _, _, _, .fhcom_refl hd hrr' hA ht hb hcap, _, _, ρ => fun hΔ hρ =>
        tren_mk_fhcom_refl ρ hd hrr' (hA.tren hΔ hρ) (ht.tren (hΔ.dshift.faceCons _) hρ.dshift)
          (hb.tren hΔ hρ) (hcap.tren (hΔ.faceCons _) hρ)
    | _, _, _, _, _, _, _, .fhcom_face hd hφ hA ht hb hcap, _, _, ρ => fun hΔ hρ =>
        tren_mk_fhcom_face ρ hd hφ (hA.tren hΔ hρ) (ht.tren (hΔ.dshift.faceCons _) hρ.dshift)
          (hb.tren hΔ hρ) (hcap.tren (hΔ.faceCons _) hρ)
    | _, _, _, _, _, _, _, .fhcom_true ht hb hteq hbeq, _, _, ρ => fun hΔ hρ =>
        .fhcom_true (ht.tren (hΔ.dshift.faceCons _) hρ.dshift) (hb.tren hΔ hρ)
          (hteq.tren (hΔ.dshift.faceCons _) hρ.dshift) (hbeq.tren hΔ hρ)
    | _, _, _, _, _, _, _, .fhcom_false ht hb hteq hbeq, _, _, ρ => fun hΔ hρ =>
        .fhcom_false (ht.tren (hΔ.dshift.faceCons _) hρ.dshift) (hb.tren hΔ hρ)
          (hteq.tren (hΔ.dshift.faceCons _) hρ.dshift) (hbeq.tren hΔ hρ)
    | _, _, _, _, _, _, _, .fhcom_zero ht hb hteq hbeq, _, _, ρ => fun hΔ hρ =>
        .fhcom_zero (ht.tren (hΔ.dshift.faceCons _) hρ.dshift) (hb.tren hΔ hρ)
          (hteq.tren (hΔ.dshift.faceCons _) hρ.dshift) (hbeq.tren hΔ hρ)
    | _, _, _, _, _, _, _, .fhcom_succ ht ht0 hteq hb hb0 hbeq hcap hcap0, _, _, ρ => fun hΔ hρ => by
        have hcap' := hcap.tren (hΔ.faceCons _) hρ; rw [Tm.dsubst1_tren] at hcap'
        have hcap0' := hcap0.tren (hΔ.faceCons _) hρ; rw [Tm.dsubst1_tren] at hcap0'
        exact .fhcom_succ (ht.tren (hΔ.dshift.faceCons _) hρ.dshift)
          (ht0.tren (hΔ.dshift.faceCons _) hρ.dshift) (hteq.tren (hΔ.dshift.faceCons _) hρ.dshift)
          (hb.tren hΔ hρ) (hb0.tren hΔ hρ) (hbeq.tren hΔ hρ) hcap' hcap0'
    | _, _, _, _, _, _, _, .fhcom_inl hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0, _, _, ρ => fun hΔ hρ =>
        tren_mk_fhcom_inl ρ (hA.tren hΔ hρ) (hB.tren hΔ hρ)
          (ht.tren (hΔ.dshift.faceCons _) hρ.dshift) (ht0.tren (hΔ.dshift.faceCons _) hρ.dshift)
          (hteq.tren (hΔ.dshift.faceCons _) hρ.dshift) (hb.tren hΔ hρ) (hb0.tren hΔ hρ)
          (hbeq.tren hΔ hρ) (hcap.tren (hΔ.faceCons _) hρ) (hcap0.tren (hΔ.faceCons _) hρ)
    | _, _, _, _, _, _, _, .fhcom_inr hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0, _, _, ρ => fun hΔ hρ =>
        tren_mk_fhcom_inr ρ (hA.tren hΔ hρ) (hB.tren hΔ hρ)
          (ht.tren (hΔ.dshift.faceCons _) hρ.dshift) (ht0.tren (hΔ.dshift.faceCons _) hρ.dshift)
          (hteq.tren (hΔ.dshift.faceCons _) hρ.dshift) (hb.tren hΔ hρ) (hb0.tren hΔ hρ)
          (hbeq.tren hΔ hρ) (hcap.tren (hΔ.faceCons _) hρ) (hcap0.tren (hΔ.faceCons _) hρ)
    | _, _, _, _, _, _, _, .emptyRec_cong hC ht, _, _, ρ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren]
        exact .emptyRec_cong (hC.tren (.snoc hΔ (.empty hΔ)) (hρ.lift .empty)) (ht.tren hΔ hρ)
    | _, _, _, _, _, _, _, .boolRec_cong hC ht h0 h1, _, _, ρ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren]
        have h0' := h0.tren hΔ hρ; rw [Ty.tsubst1_tren] at h0'
        have h1' := h1.tren hΔ hρ; rw [Ty.tsubst1_tren] at h1'
        exact .boolRec_cong (hC.tren (.snoc hΔ (.bool hΔ)) (hρ.lift .bool)) (ht.tren hΔ hρ) h0' h1'
    | _, _, _, _, _, _, _, .succ_cong ht, _, _, ρ => fun hΔ hρ => .succ_cong (ht.tren hΔ hρ)
    | _, _, _, _, _, _, _, .natRec_cong hCwf hC hz hs ht, _, _, ρ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren]
        have hCwf' := hCwf.tren (.snoc hΔ (.nat hΔ)) (hρ.lift .nat)
        have hC' := hC.tren (.snoc hΔ (.nat hΔ)) (hρ.lift .nat)
        have hz' := hz.tren hΔ hρ; rw [Ty.tsubst1_tren] at hz'
        have hs' := hs.tren (.snoc (.snoc hΔ (.nat hΔ)) hCwf') ((hρ.lift .nat).lift _)
        change TmEq S _ _ (Tm.tren (TRen.lift2 ρ) _) (Tm.tren (TRen.lift2 ρ) _) (Ty.tren (TRen.lift2 ρ) _) at hs'
        rw [Ty.natStep_tren] at hs'
        exact .natRec_cong hCwf' hC' hz' hs' (ht.tren hΔ hρ)
    | _, _, _, _, _, _, _, .inl_cong hA hB ht, _, _, ρ => fun hΔ hρ => .inl_cong (hA.tren hΔ hρ) (hB.tren hΔ hρ) (ht.tren hΔ hρ)
    | _, _, _, _, _, _, _, .inr_cong hA hB hu, _, _, ρ => fun hΔ hρ => .inr_cong (hA.tren hΔ hρ) (hB.tren hΔ hρ) (hu.tren hΔ hρ)
    | _, _, _, _, _, _, _, .sumRec_cong (A := A0) (B := B0) hA hB hC hu hv ht, _, _, ρ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren]
        have hA' := hA.tren hΔ hρ
        have hB' := hB.tren hΔ hρ
        have hC' := hC.tren (.snoc hΔ (.sum hA' hB')) (hρ.lift (.sum A0 B0))
        have hu' := hu.tren (.snoc hΔ hA') (hρ.lift A0); rw [Ty.inlSub_tren] at hu'
        have hv' := hv.tren (.snoc hΔ hB') (hρ.lift B0); rw [Ty.inrSub_tren] at hv'
        exact .sumRec_cong hA' hB' hC' hu' hv' (ht.tren hΔ hρ)
    | _, _, _, _, _, _, _, .lam_cong hAwf hA ht, _, _, ρ => fun hΔ hρ =>
        let hAwf' := hAwf.tren hΔ hρ
        .lam_cong hAwf' (hA.tren hΔ hρ) (ht.tren (.snoc hΔ hAwf') (hρ.lift _))
    | _, _, _, _, _, _, _, .app_cong hf hu, _, _, ρ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren]
        exact .app_cong (hf.tren hΔ hρ) (hu.tren hΔ hρ)
    | _, _, _, _, _, _, _, .pair_cong hA hB ht hu, _, _, ρ => fun hΔ hρ => by
        have hA' := hA.tren hΔ hρ
        have hu' := hu.tren hΔ hρ; rw [Ty.tsubst1_tren] at hu'
        exact .pair_cong hA' (hB.tren (.snoc hΔ hA') (hρ.lift _)) (ht.tren hΔ hρ) hu'
    | _, _, _, _, _, _, _, .fst_cong hp, _, _, ρ => fun hΔ hρ => .fst_cong (hp.tren hΔ hρ)
    | _, _, _, _, _, _, _, .snd_cong hp, _, _, ρ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren]
        exact .snd_cong (hp.tren hΔ hρ)
    | _, _, _, _, _, _, _, .plam_cong hA ht h0 h1, _, _, ρ => fun hΔ hρ => by
        have hA' := hA.tren hΔ.dshift hρ.dshift
        have ht' := ht.tren hΔ.dshift hρ.dshift
        have h0' := h0.tren hΔ hρ; rw [Tm.dsubst1_tren, Ty.dsubst1_tren] at h0'
        have h1' := h1.tren hΔ hρ; rw [Tm.dsubst1_tren, Ty.dsubst1_tren] at h1'
        exact .plam_cong hA' ht' h0' h1'
    | _, _, _, _, _, _, _, .papp_cong hp hrr', _, _, ρ => fun hΔ hρ => by
        rw [Ty.dsubst1_tren]
        exact .papp_cong (hp.tren hΔ hρ) hrr'
    | _, _, _, _, _, _, _, .split_cong hcov hA hφ hψ ht hu hov, _, _, ρ => fun hΔ hρ =>
        .split_cong hcov (hA.tren hΔ hρ) hφ hψ
          (ht.tren (hΔ.faceCons _) hρ) (hu.tren (hΔ.faceCons _) hρ)
          (hov.tren ((hΔ.faceCons _).faceCons _) hρ)
    | _, _, _, _, _, _, _, .com_cong hA hr hr' hφ ht hb hcap, _, _, ρ => fun hΔ hρ =>
        tren_mk_com_cong ρ (hA.tren hΔ.dshift hρ.dshift) hr hr' hφ
          (ht.tren (hΔ.dshift.faceCons _) hρ.dshift) (hb.tren hΔ hρ) (hcap.tren (hΔ.faceCons _) hρ)
    | _, _, _, _, _, _, _, .fhcom_cong hd1 hd2 hA hr hr' hφ ht hb hcap, _, _, ρ => fun hΔ hρ =>
        tren_mk_fhcom_cong ρ hd1 hd2 (hA.tren hΔ hρ) hr hr' hφ
          (ht.tren (hΔ.dshift.faceCons _) hρ.dshift) (hb.tren hΔ hρ) (hcap.tren (hΔ.faceCons _) hρ)
    | _, _, _, _, _, _, _, .ann_cong hA ht, _, _, ρ => fun hΔ hρ => .ann_cong (hA.tren hΔ hρ) (ht.tren hΔ hρ)
    | _, _, _, _, _, _, _, .com_glue hT hB he ht hb hcap, _, _, ρ => fun hΔ hρ =>
        tren_mk_com_glue ρ (hT.tren (hΔ.dshift.faceCons _) hρ.dshift) (hB.tren hΔ.dshift hρ.dshift)
          (he.tren (hΔ.dshift.faceCons _) hρ.dshift) (ht.tren (hΔ.dshift.faceCons _) hρ.dshift)
          (hb.tren hΔ hρ) (hcap.tren (hΔ.faceCons _) hρ)
    | _, _, _, _, _, _, _, .com_u _ ht hb hcap, _, _, ρ => fun hΔ hρ =>
        tren_mk_com_u ρ hΔ (ht.tren (hΔ.dshift.faceCons _) hρ.dshift) (hb.tren hΔ hρ) (hcap.tren (hΔ.faceCons _) hρ)
    | _, _, _, _, _, _, _, .lift_cEmpty l _, _, _, _ => fun hΔ _ => .lift_cEmpty l hΔ
    | _, _, _, _, _, _, _, .lift_cUnit l _, _, _, _ => fun hΔ _ => .lift_cUnit l hΔ
    | _, _, _, _, _, _, _, .lift_cBool l _, _, _, _ => fun hΔ _ => .lift_cBool l hΔ
    | _, _, _, _, _, _, _, .lift_cNat l _, _, _, _ => fun hΔ _ => .lift_cNat l hΔ
    | _, _, _, _, _, _, _, .lift_cU hjl _, _, _, _ => fun hΔ _ => .lift_cU hjl hΔ
    | _, _, _, _, _, _, _, .lift_cSum ha hb, _, _, _ => fun hΔ hρ => .lift_cSum (ha.tren hΔ hρ) (hb.tren hΔ hρ)
    | _, _, _, _, _, _, _, .lift_cPi ha hb, _, _, _ => fun hΔ hρ =>
        let ha' := ha.tren hΔ hρ
        .lift_cPi ha' (hb.tren (.snoc hΔ (.el ha')) (hρ.lift _))
    | _, _, _, _, _, _, _, .lift_cSigma ha hb, _, _, _ => fun hΔ hρ =>
        let ha' := ha.tren hΔ hρ
        .lift_cSigma ha' (hb.tren (.snoc hΔ (.el ha')) (hρ.lift _))
    | _, _, _, _, _, _, _, .lift_cPathP ha h0 h1, _, _, _ => fun hΔ hρ => by
        have ha' := ha.tren hΔ.dshift hρ.dshift
        have h0' := h0.tren hΔ hρ; change HasType S _ _ _ (.el (Tm.tren _ _)) at h0'; rw [Tm.dsubst1_tren] at h0'
        have h1' := h1.tren hΔ hρ; change HasType S _ _ _ (.el (Tm.tren _ _)) at h1'; rw [Tm.dsubst1_tren] at h1'
        exact .lift_cPathP ha' h0' h1'
    | _, _, _, _, _, _, _, .lift_cGlue ht hb he, _, _, _ => fun hΔ hρ => by
        have he' := he.tren (hΔ.faceCons _) hρ; rw [equivTy_tren] at he'
        exact .lift_cGlue (ht.tren (hΔ.faceCons _) hρ) (hb.tren hΔ hρ) he'
    | _, _, _, _, _, _, _, .cGlue_face hφ ht hb he, _, _, _ => fun hΔ hρ => by
        have he' := he.tren (hΔ.faceCons _) hρ; rw [equivTy_tren] at he'
        exact .cGlue_face hφ (ht.tren (hΔ.faceCons _) hρ) (hb.tren hΔ hρ) he'
    | _, _, _, _, _, _, _, .glueTm_face hφ hT hB he ht ha hbd, _, _, _ => fun hΔ hρ => by
        have he' := he.tren (hΔ.faceCons _) hρ; rw [equivTy_tren] at he'
        exact .glueTm_face hφ (hT.tren (hΔ.faceCons _) hρ) (hB.tren hΔ hρ) he'
          (ht.tren (hΔ.faceCons _) hρ) (ha.tren hΔ hρ) (hbd.tren (hΔ.faceCons _) hρ)
    | _, _, _, _, _, _, _, .unglue_face hφ hT hB he hg, _, _, _ => fun hΔ hρ => by
        have he' := he.tren (hΔ.faceCons _) hρ; rw [equivTy_tren] at he'
        exact .unglue_face hφ (hT.tren (hΔ.faceCons _) hρ) (hB.tren hΔ hρ) he' (hg.tren hΔ hρ)
    | _, _, _, _, _, _, _, .unglue_beta hT hB he ht ha hbd, _, _, _ => fun hΔ hρ => by
        have he' := he.tren (hΔ.faceCons _) hρ; rw [equivTy_tren] at he'
        exact .unglue_beta (hT.tren (hΔ.faceCons _) hρ) (hB.tren hΔ hρ) he'
          (ht.tren (hΔ.faceCons _) hρ) (ha.tren hΔ hρ) (hbd.tren (hΔ.faceCons _) hρ)
    | _, _, _, _, _, _, _, .glue_eta hT hB he hg1 hg2 hface hung, _, _, _ => fun hΔ hρ => by
        have he' := he.tren (hΔ.faceCons _) hρ; rw [equivTy_tren] at he'
        exact .glue_eta (hT.tren (hΔ.faceCons _) hρ) (hB.tren hΔ hρ) he'
          (hg1.tren hΔ hρ) (hg2.tren hΔ hρ) (hface.tren (hΔ.faceCons _) hρ) (hung.tren hΔ hρ)
    | _, _, _, _, _, _, _, .cEmpty_cong _ hEq, _, _, _ => fun hΔ _ => .cEmpty_cong hΔ hEq
    | _, _, _, _, _, _, _, .cUnit_cong _ hEq, _, _, _ => fun hΔ _ => .cUnit_cong hΔ hEq
    | _, _, _, _, _, _, _, .cBool_cong _ hEq, _, _, _ => fun hΔ _ => .cBool_cong hΔ hEq
    | _, _, _, _, _, _, _, .cNat_cong _ hEq, _, _, _ => fun hΔ _ => .cNat_cong hΔ hEq
    | _, _, _, _, _, _, _, .cU_cong _ hlt hl hj, _, _, _ => fun hΔ _ => .cU_cong hΔ hlt hl hj
    | _, _, _, _, _, _, _, .cSum_cong ha hb, _, _, _ => fun hΔ hρ => .cSum_cong (ha.tren hΔ hρ) (hb.tren hΔ hρ)
    | _, _, _, _, _, _, _, .cPi_cong hawf ha hb, _, _, _ => fun hΔ hρ =>
        let hawf' := hawf.tren hΔ hρ
        .cPi_cong hawf' (ha.tren hΔ hρ) (hb.tren (.snoc hΔ (.el hawf')) (hρ.lift _))
    | _, _, _, _, _, _, _, .cSigma_cong hawf ha hb, _, _, _ => fun hΔ hρ =>
        let hawf' := hawf.tren hΔ hρ
        .cSigma_cong hawf' (ha.tren hΔ hρ) (hb.tren (.snoc hΔ (.el hawf')) (hρ.lift _))
    | _, _, _, _, _, _, _, .cPathP_cong ha h0 h1, _, _, _ => fun hΔ hρ => by
        have ha' := ha.tren hΔ.dshift hρ.dshift
        have h0' := h0.tren hΔ hρ; change TmEq S _ _ _ _ (.el (Tm.tren _ _)) at h0'; rw [Tm.dsubst1_tren] at h0'
        have h1' := h1.tren hΔ hρ; change TmEq S _ _ _ _ (.el (Tm.tren _ _)) at h1'; rw [Tm.dsubst1_tren] at h1'
        exact .cPathP_cong ha' h0' h1'
    | _, _, _, _, _, _, _, .cGlue_cong hφ ht hb he, _, _, _ => fun hΔ hρ => by
        have he' := he.tren (hΔ.faceCons _) hρ; rw [equivTy_tren] at he'
        exact .cGlue_cong hφ (ht.tren (hΔ.faceCons _) hρ) (hb.tren hΔ hρ) he'
    | _, _, _, _, _, _, _, .lift_cong ha, _, _, _ => fun hΔ hρ => .lift_cong (ha.tren hΔ hρ)
    | _, _, _, _, _, _, _, .glueTm_cong hφ hT hB he ht ha hbd, _, _, _ => fun hΔ hρ => by
        have he' := he.tren (hΔ.faceCons _) hρ; rw [equivTy_tren] at he'
        exact .glueTm_cong hφ (hT.tren (hΔ.faceCons _) hρ) (hB.tren hΔ hρ) he'
          (ht.tren (hΔ.faceCons _) hρ) (ha.tren hΔ hρ) (hbd.tren (hΔ.faceCons _) hρ)
    | _, _, _, _, _, _, _, .unglue_cong hφ hT hB he hg, _, _, _ => fun hΔ hρ => by
        have he' := he.tren (hΔ.faceCons _) hρ; rw [equivTy_tren] at he'
        exact .unglue_cong hφ (hT.tren (hΔ.faceCons _) hρ) (hB.tren hΔ hρ) he' (hg.tren hΔ hρ)
    | _, _, Φ, Γ, _, _, _, .listRec_nil (A := A0) (C := C0) hA hC hz hc, _, Δ, ρ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren]
        have hA' := hA.tren hΔ hρ
        have hA's : TyWf S Φ (.snoc Δ (A0.tren ρ)) (A0.tren ρ).tshift := by
          rw [Ty.tshift, Ty.tren_comp]; exact hA.tren (.snoc hΔ hA') ((RenValid.shift Δ (A0.tren ρ)).comp hρ)
        have hΔ2 : CtxWf S Φ (.snoc (.snoc Δ (A0.tren ρ)) (.list (A0.tren ρ).tshift)) :=
          .snoc (.snoc hΔ hA') (.list hA's)
        have hC' := hC.tren (.snoc hΔ (.list hA')) (hρ.lift (.list A0))
        have hCm : TyWf S Φ (.snoc (.snoc Δ (A0.tren ρ)) (.list (A0.tren ρ).tshift)) ((C0.tren (TRen.lift ρ)).tren TRen.listMotive) := by
          rw [Ty.tren_comp]; exact hC.tren hΔ2 ((RenValid.listMotive Δ (A0.tren ρ)).comp (hρ.lift (.list A0)))
        have hz' := hz.tren hΔ hρ; rw [Ty.tsubst1_tren] at hz'
        have hρ2 : RenValid (.snoc (.snoc Δ (A0.tren ρ)) (.list (A0.tren ρ).tshift))
            (.snoc (.snoc Γ A0) (.list A0.tshift)) (TRen.lift2 ρ) := by
          have h := (hρ.lift A0).lift (.list A0.tshift); simpa only [TRen.lift2, Ty.tren, Ty.tshift_tren] using h
        have hρ3 : RenValid (.snoc (.snoc (.snoc Δ (A0.tren ρ)) (.list (A0.tren ρ).tshift)) ((C0.tren (TRen.lift ρ)).tren TRen.listMotive))
            (.snoc (.snoc (.snoc Γ A0) (.list A0.tshift)) (C0.tren TRen.listMotive)) (TRen.lift3 ρ) := by
          have h := hρ2.lift (C0.tren TRen.listMotive); simpa only [TRen.lift3, Ty.listMotive_tren] using h
        have hc' := hc.tren (.snoc hΔ2 hCm) hρ3; rw [Ty.listStep_tren] at hc'
        exact .listRec_nil hA' hC' hz' hc'
    | _, _, Φ, Γ, _, _, _, .listRec_cons (A := A0) (C := C0) hA hC hz hc hh ht, _, Δ, ρ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren, Tm.tsubst3_tren]
        have hA' := hA.tren hΔ hρ
        have hA's : TyWf S Φ (.snoc Δ (A0.tren ρ)) (A0.tren ρ).tshift := by
          rw [Ty.tshift, Ty.tren_comp]; exact hA.tren (.snoc hΔ hA') ((RenValid.shift Δ (A0.tren ρ)).comp hρ)
        have hΔ2 : CtxWf S Φ (.snoc (.snoc Δ (A0.tren ρ)) (.list (A0.tren ρ).tshift)) :=
          .snoc (.snoc hΔ hA') (.list hA's)
        have hC' := hC.tren (.snoc hΔ (.list hA')) (hρ.lift (.list A0))
        have hCm : TyWf S Φ (.snoc (.snoc Δ (A0.tren ρ)) (.list (A0.tren ρ).tshift)) ((C0.tren (TRen.lift ρ)).tren TRen.listMotive) := by
          rw [Ty.tren_comp]; exact hC.tren hΔ2 ((RenValid.listMotive Δ (A0.tren ρ)).comp (hρ.lift (.list A0)))
        have hz' := hz.tren hΔ hρ; rw [Ty.tsubst1_tren] at hz'
        have hρ2 : RenValid (.snoc (.snoc Δ (A0.tren ρ)) (.list (A0.tren ρ).tshift))
            (.snoc (.snoc Γ A0) (.list A0.tshift)) (TRen.lift2 ρ) := by
          have h := (hρ.lift A0).lift (.list A0.tshift); simpa only [TRen.lift2, Ty.tren, Ty.tshift_tren] using h
        have hρ3 : RenValid (.snoc (.snoc (.snoc Δ (A0.tren ρ)) (.list (A0.tren ρ).tshift)) ((C0.tren (TRen.lift ρ)).tren TRen.listMotive))
            (.snoc (.snoc (.snoc Γ A0) (.list A0.tshift)) (C0.tren TRen.listMotive)) (TRen.lift3 ρ) := by
          have h := hρ2.lift (C0.tren TRen.listMotive); simpa only [TRen.lift3, Ty.listMotive_tren] using h
        have hc' := hc.tren (.snoc hΔ2 hCm) hρ3; rw [Ty.listStep_tren] at hc'
        exact .listRec_cons hA' hC' hz' hc' (hh.tren hΔ hρ) (ht.tren hΔ hρ)
    | _, _, _, _, _, _, _, .com_list_nil hA ht hteq hb hbeq, _, _, ρ => fun hΔ hρ =>
        tren_mk_com_list_nil ρ (hA.tren hΔ.dshift hρ.dshift)
          (ht.tren (hΔ.dshift.faceCons _) hρ.dshift) (hteq.tren (hΔ.dshift.faceCons _) hρ.dshift)
          (hb.tren hΔ hρ) (hbeq.tren hΔ hρ)
    | _, _, _, _, _, _, _, .com_list_cons hA ht hth htt hteq hb hbh hbt hbeq hcap hcaph hcapt, _, _, ρ => fun hΔ hρ =>
        tren_mk_com_list_cons ρ (hA.tren hΔ.dshift hρ.dshift)
          (ht.tren (hΔ.dshift.faceCons _) hρ.dshift) (hth.tren (hΔ.dshift.faceCons _) hρ.dshift)
          (htt.tren (hΔ.dshift.faceCons _) hρ.dshift) (hteq.tren (hΔ.dshift.faceCons _) hρ.dshift)
          (hb.tren hΔ hρ) (hbh.tren hΔ hρ) (hbt.tren hΔ hρ) (hbeq.tren hΔ hρ)
          (hcap.tren (hΔ.faceCons _) hρ) (hcaph.tren (hΔ.faceCons _) hρ) (hcapt.tren (hΔ.faceCons _) hρ)
    | _, _, _, _, _, _, _, .fhcom_nil hA ht hteq hb hbeq, _, _, ρ => fun hΔ hρ =>
        tren_mk_fhcom_nil ρ (hA.tren hΔ hρ)
          (ht.tren (hΔ.dshift.faceCons _) hρ.dshift) (hteq.tren (hΔ.dshift.faceCons _) hρ.dshift)
          (hb.tren hΔ hρ) (hbeq.tren hΔ hρ)
    | _, _, _, _, _, _, _, .fhcom_cons hA ht hth htt hteq hb hbh hbt hbeq hcap hcaph hcapt, _, _, ρ => fun hΔ hρ =>
        tren_mk_fhcom_cons ρ (hA.tren hΔ hρ)
          (ht.tren (hΔ.dshift.faceCons _) hρ.dshift) (hth.tren (hΔ.dshift.faceCons _) hρ.dshift)
          (htt.tren (hΔ.dshift.faceCons _) hρ.dshift) (hteq.tren (hΔ.dshift.faceCons _) hρ.dshift)
          (hb.tren hΔ hρ) (hbh.tren hΔ hρ) (hbt.tren hΔ hρ) (hbeq.tren hΔ hρ)
          (hcap.tren (hΔ.faceCons _) hρ) (hcaph.tren (hΔ.faceCons _) hρ) (hcapt.tren (hΔ.faceCons _) hρ)
    | _, _, _, _, _, _, _, .lift_cList ha, _, _, _ => fun hΔ hρ => .lift_cList (ha.tren hΔ hρ)
    | _, _, _, _, _, _, _, .cons_cong hh ht, _, _, _ => fun hΔ hρ => .cons_cong (hh.tren hΔ hρ) (ht.tren hΔ hρ)
    | _, _, Φ, Γ, _, _, _, .listRec_cong (A := A0) (C := C0) hA hCwf hC hz hc hxs, _, Δ, ρ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren]
        have hA' := hA.tren hΔ hρ
        have hA's : TyWf S Φ (.snoc Δ (A0.tren ρ)) (A0.tren ρ).tshift := by
          rw [Ty.tshift, Ty.tren_comp]; exact hA.tren (.snoc hΔ hA') ((RenValid.shift Δ (A0.tren ρ)).comp hρ)
        have hΔ2 : CtxWf S Φ (.snoc (.snoc Δ (A0.tren ρ)) (.list (A0.tren ρ).tshift)) :=
          .snoc (.snoc hΔ hA') (.list hA's)
        have hCwf' := hCwf.tren (.snoc hΔ (.list hA')) (hρ.lift (.list A0))
        have hC' := hC.tren (.snoc hΔ (.list hA')) (hρ.lift (.list A0))
        have hCm : TyWf S Φ (.snoc (.snoc Δ (A0.tren ρ)) (.list (A0.tren ρ).tshift)) ((C0.tren (TRen.lift ρ)).tren TRen.listMotive) := by
          rw [Ty.tren_comp]; exact hCwf.tren hΔ2 ((RenValid.listMotive Δ (A0.tren ρ)).comp (hρ.lift (.list A0)))
        have hz' := hz.tren hΔ hρ; rw [Ty.tsubst1_tren] at hz'
        have hρ2 : RenValid (.snoc (.snoc Δ (A0.tren ρ)) (.list (A0.tren ρ).tshift))
            (.snoc (.snoc Γ A0) (.list A0.tshift)) (TRen.lift2 ρ) := by
          have h := (hρ.lift A0).lift (.list A0.tshift); simpa only [TRen.lift2, Ty.tren, Ty.tshift_tren] using h
        have hρ3 : RenValid (.snoc (.snoc (.snoc Δ (A0.tren ρ)) (.list (A0.tren ρ).tshift)) ((C0.tren (TRen.lift ρ)).tren TRen.listMotive))
            (.snoc (.snoc (.snoc Γ A0) (.list A0.tshift)) (C0.tren TRen.listMotive)) (TRen.lift3 ρ) := by
          have h := hρ2.lift (C0.tren TRen.listMotive); simpa only [TRen.lift3, Ty.listMotive_tren] using h
        have hc' := hc.tren (.snoc hΔ2 hCm) hρ3; rw [Ty.listStep_tren] at hc'
        exact .listRec_cong hA' hCwf' hC' hz' hc' (hxs.tren hΔ hρ)
    | _, _, _, _, _, _, _, .cList_cong ha, _, _, _ => fun hΔ hρ => .cList_cong (ha.tren hΔ hρ)
    | _, _, _, _, _, _, _, .loop_zero _, _, _, _ => fun hΔ _ => .loop_zero hΔ
    | _, _, _, _, _, _, _, .loop_one _, _, _, _ => fun hΔ _ => .loop_one hΔ
    | _, _, _, _, _, _, _, .loop_cong _ hrr', _, _, _ => fun hΔ _ => .loop_cong hΔ hrr'
    | _, _, _, _, _, _, _, .s1Rec_base hC hb hl hl0 hl1, _, _, ρ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren]
        have hC' := hC.tren (.snoc hΔ (.s1 hΔ)) (hρ.lift .s1)
        have hb' := hb.tren hΔ hρ; rw [Ty.tsubst1_tren] at hb'
        have hl' := hl.tren hΔ.dshift hρ.dshift
        rw [Ty.tsubst1_tren, ← Ty.dsubst_tren_comm] at hl'
        have hl0' := hl0.tren hΔ hρ; rw [Tm.dsubst1_tren, Ty.tsubst1_tren] at hl0'
        have hl1' := hl1.tren hΔ hρ; rw [Tm.dsubst1_tren, Ty.tsubst1_tren] at hl1'
        exact .s1Rec_base hC' hb' hl' hl0' hl1'
    | _, _, _, _, _, _, _, .s1Rec_loop r hC hb hl hl0 hl1, _, _, ρ => fun hΔ hρ => by
        rw [Tm.dsubst1_tren, Ty.tsubst1_tren]
        have hC' := hC.tren (.snoc hΔ (.s1 hΔ)) (hρ.lift .s1)
        have hb' := hb.tren hΔ hρ; rw [Ty.tsubst1_tren] at hb'
        have hl' := hl.tren hΔ.dshift hρ.dshift
        rw [Ty.tsubst1_tren, ← Ty.dsubst_tren_comm] at hl'
        have hl0' := hl0.tren hΔ hρ; rw [Tm.dsubst1_tren, Ty.tsubst1_tren] at hl0'
        have hl1' := hl1.tren hΔ hρ; rw [Tm.dsubst1_tren, Ty.tsubst1_tren] at hl1'
        exact .s1Rec_loop r hC' hb' hl' hl0' hl1'
    | _, _, _, _, _, _, _, .s1Rec_fhcom hC hb hl hl0 hl1 ht ha hcap, _, _, ρ => fun hΔ hρ => by
        rw [s1RecFhcomReduct_tren, Ty.tsubst1_tren]
        have hC' := hC.tren (.snoc hΔ (.s1 hΔ)) (hρ.lift .s1)
        have hb' := hb.tren hΔ hρ; rw [Ty.tsubst1_tren] at hb'
        have hl' := hl.tren hΔ.dshift hρ.dshift
        rw [Ty.tsubst1_tren, ← Ty.dsubst_tren_comm] at hl'
        have hl0' := hl0.tren hΔ hρ; rw [Tm.dsubst1_tren, Ty.tsubst1_tren] at hl0'
        have hl1' := hl1.tren hΔ hρ; rw [Tm.dsubst1_tren, Ty.tsubst1_tren] at hl1'
        have ht' := ht.tren (hΔ.dshift.faceCons _) hρ.dshift
        have hcap' := hcap.tren (hΔ.faceCons _) hρ; rw [Tm.dsubst1_tren] at hcap'
        exact .s1Rec_fhcom hC' hb' hl' hl0' hl1' ht' (ha.tren hΔ hρ) hcap'
    | _, _, _, _, _, _, _, .lift_cS1 l _, _, _, _ => fun hΔ _ => .lift_cS1 l hΔ
    | _, _, _, _, _, _, _, .cS1_cong _ hEq, _, _, _ => fun hΔ _ => .cS1_cong hΔ hEq
    | _, _, _, _, _, _, _, .s1Rec_cong hCwf hC hb hl hl0 hl1 hx, _, _, ρ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren]
        have hCwf' := hCwf.tren (.snoc hΔ (.s1 hΔ)) (hρ.lift .s1)
        have hC' := hC.tren (.snoc hΔ (.s1 hΔ)) (hρ.lift .s1)
        have hb' := hb.tren hΔ hρ; rw [Ty.tsubst1_tren] at hb'
        have hl' := hl.tren hΔ.dshift hρ.dshift
        rw [Ty.tsubst1_tren, ← Ty.dsubst_tren_comm] at hl'
        have hl0_r := hl0.tren hΔ hρ; rw [Tm.dsubst1_tren, Ty.tsubst1_tren] at hl0_r
        have hl1_r := hl1.tren hΔ hρ; rw [Tm.dsubst1_tren, Ty.tsubst1_tren] at hl1_r
        exact .s1Rec_cong hCwf' hC' hb' hl' hl0_r hl1_r (hx.tren hΔ hρ)
    | _, _, _, _, _, _, _, .merid_zero ha, _, _, _ => fun hΔ hρ => .merid_zero (ha.tren hΔ hρ)
    | _, _, _, _, _, _, _, .merid_one ha, _, _, _ => fun hΔ hρ => .merid_one (ha.tren hΔ hρ)
    | _, _, _, _, _, _, _, .merid_cong ha hrr', _, _, _ => fun hΔ hρ => .merid_cong (ha.tren hΔ hρ) hrr'
    | _, _, _, _, _, _, _, .suspRec_north (A := A0) hA hC hn hs hm hm0 hm1, _, _, ρ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren]
        have hA' := hA.tren hΔ hρ
        have hC' := hC.tren (.snoc hΔ (.susp hA')) (hρ.lift (.susp A0))
        have hn' := hn.tren hΔ hρ; rw [Ty.tsubst1_tren] at hn'
        have hs' := hs.tren hΔ hρ; rw [Ty.tsubst1_tren] at hs'
        have hm' := hm.tren (.snoc hΔ.dshift hA'.dshift) (by
          simpa only [Ty.dsubst_tren_comm] using hρ.dshift.lift A0.dshift)
        rw [Ty.suspMerid_tren] at hm'
        have hm0' := hm0.tren (.snoc hΔ hA') (hρ.lift A0)
        rw [Tm.dsubst1_tren, ← Tm.tshift_tren, ← Ty.tshift_tren, Ty.tsubst1_tren] at hm0'
        have hm1' := hm1.tren (.snoc hΔ hA') (hρ.lift A0)
        rw [Tm.dsubst1_tren, ← Tm.tshift_tren, ← Ty.tshift_tren, Ty.tsubst1_tren] at hm1'
        exact .suspRec_north hA' hC' hn' hs' hm' hm0' hm1'
    | _, _, _, _, _, _, _, .suspRec_south (A := A0) hA hC hn hs hm hm0 hm1, _, _, ρ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren]
        have hA' := hA.tren hΔ hρ
        have hC' := hC.tren (.snoc hΔ (.susp hA')) (hρ.lift (.susp A0))
        have hn' := hn.tren hΔ hρ; rw [Ty.tsubst1_tren] at hn'
        have hs' := hs.tren hΔ hρ; rw [Ty.tsubst1_tren] at hs'
        have hm' := hm.tren (.snoc hΔ.dshift hA'.dshift) (by
          simpa only [Ty.dsubst_tren_comm] using hρ.dshift.lift A0.dshift)
        rw [Ty.suspMerid_tren] at hm'
        have hm0' := hm0.tren (.snoc hΔ hA') (hρ.lift A0)
        rw [Tm.dsubst1_tren, ← Tm.tshift_tren, ← Ty.tshift_tren, Ty.tsubst1_tren] at hm0'
        have hm1' := hm1.tren (.snoc hΔ hA') (hρ.lift A0)
        rw [Tm.dsubst1_tren, ← Tm.tshift_tren, ← Ty.tshift_tren, Ty.tsubst1_tren] at hm1'
        exact .suspRec_south hA' hC' hn' hs' hm' hm0' hm1'
    | _, _, _, _, _, _, _, .suspRec_merid (A := A0) r hA hC hn hs hm hm0 hm1 ha, _, _, ρ => fun hΔ hρ => by
        rw [Tm.tsubst1_tren, Tm.dsubst1_tren, Ty.tsubst1_tren]
        have hA' := hA.tren hΔ hρ
        have hC' := hC.tren (.snoc hΔ (.susp hA')) (hρ.lift (.susp A0))
        have hn' := hn.tren hΔ hρ; rw [Ty.tsubst1_tren] at hn'
        have hs' := hs.tren hΔ hρ; rw [Ty.tsubst1_tren] at hs'
        have hm' := hm.tren (.snoc hΔ.dshift hA'.dshift) (by
          simpa only [Ty.dsubst_tren_comm] using hρ.dshift.lift A0.dshift)
        rw [Ty.suspMerid_tren] at hm'
        have hm0' := hm0.tren (.snoc hΔ hA') (hρ.lift A0)
        rw [Tm.dsubst1_tren, ← Tm.tshift_tren, ← Ty.tshift_tren, Ty.tsubst1_tren] at hm0'
        have hm1' := hm1.tren (.snoc hΔ hA') (hρ.lift A0)
        rw [Tm.dsubst1_tren, ← Tm.tshift_tren, ← Ty.tshift_tren, Ty.tsubst1_tren] at hm1'
        exact .suspRec_merid r hA' hC' hn' hs' hm' hm0' hm1' (ha.tren hΔ hρ)
    | _, _, _, _, _, _, _, .suspRec_fhcom (A := A0) hA hC hn hs hm hm0 hm1 ht ha hcap, _, _, ρ => fun hΔ hρ => by
        rw [suspRecFhcomReduct_tren, Ty.tsubst1_tren]
        have hA' := hA.tren hΔ hρ
        have hC' := hC.tren (.snoc hΔ (.susp hA')) (hρ.lift (.susp A0))
        have hn' := hn.tren hΔ hρ; rw [Ty.tsubst1_tren] at hn'
        have hs' := hs.tren hΔ hρ; rw [Ty.tsubst1_tren] at hs'
        have hm' := hm.tren (.snoc hΔ.dshift hA'.dshift) (by
          simpa only [Ty.dsubst_tren_comm] using hρ.dshift.lift A0.dshift)
        rw [Ty.suspMerid_tren] at hm'
        have hm0' := hm0.tren (.snoc hΔ hA') (hρ.lift A0)
        rw [Tm.dsubst1_tren, ← Tm.tshift_tren, ← Ty.tshift_tren, Ty.tsubst1_tren] at hm0'
        have hm1' := hm1.tren (.snoc hΔ hA') (hρ.lift A0)
        rw [Tm.dsubst1_tren, ← Tm.tshift_tren, ← Ty.tshift_tren, Ty.tsubst1_tren] at hm1'
        have ht' := ht.tren (hΔ.dshift.faceCons _) hρ.dshift
        rw [Ty.tren, ← Ty.dsubst_tren_comm] at ht'
        have hcap' := hcap.tren (hΔ.faceCons _) hρ; rw [Tm.dsubst1_tren] at hcap'
        exact .suspRec_fhcom hA' hC' hn' hs' hm' hm0' hm1' ht' (ha.tren hΔ hρ) hcap'
    | _, _, _, _, _, _, _, .suspRec_cong (A := A0) hA hCwf hC hn hs hm hm0 hm1 hx, _, _, ρ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren]
        have hA' := hA.tren hΔ hρ
        have hCwf' := hCwf.tren (.snoc hΔ (.susp hA')) (hρ.lift (.susp A0))
        have hC' := hC.tren (.snoc hΔ (.susp hA')) (hρ.lift (.susp A0))
        have hn' := hn.tren hΔ hρ; rw [Ty.tsubst1_tren] at hn'
        have hs' := hs.tren hΔ hρ; rw [Ty.tsubst1_tren] at hs'
        have hm' := hm.tren (.snoc hΔ.dshift hA'.dshift) (by
          simpa only [Ty.dsubst_tren_comm] using hρ.dshift.lift A0.dshift)
        rw [Ty.suspMerid_tren] at hm'
        have hm0' := hm0.tren (.snoc hΔ hA') (hρ.lift A0)
        rw [Tm.dsubst1_tren, ← Tm.tshift_tren, ← Ty.tshift_tren, Ty.tsubst1_tren] at hm0'
        have hm1' := hm1.tren (.snoc hΔ hA') (hρ.lift A0)
        rw [Tm.dsubst1_tren, ← Tm.tshift_tren, ← Ty.tshift_tren, Ty.tsubst1_tren] at hm1'
        exact .suspRec_cong hA' hCwf' hC' hn' hs' hm' hm0' hm1' (hx.tren hΔ hρ)
    | _, _, _, _, _, _, _, .coeSusp_refl hrr' hA hb, _, _, ρ => fun hΔ hρ => by
        simp only [Ty.tren, Ty.dsubst1_tren]
        have hb' := hb.tren hΔ hρ; simp only [Ty.tren, Ty.dsubst1_tren] at hb'
        exact .coeSusp_refl hrr' (hA.tren hΔ.dshift hρ.dshift) hb'
    | _, _, _, _, _, _, _, .coeSusp_north hA, _, _, ρ => fun hΔ hρ => by
        simp only [Ty.tren, Ty.dsubst1_tren]
        exact .coeSusp_north (hA.tren hΔ.dshift hρ.dshift)
    | _, _, _, _, _, _, _, .coeSusp_south hA, _, _, ρ => fun hΔ hρ => by
        simp only [Ty.tren, Ty.dsubst1_tren]
        exact .coeSusp_south (hA.tren hΔ.dshift hρ.dshift)
    | _, _, _, _, _, _, _, .coeSusp_merid hA ha, _, _, ρ => fun hΔ hρ => by
        simp only [Tm.tren, Tm.coe, Ty.tren, Ty.dsubst1_tren]
        have ha' := ha.tren hΔ hρ; rw [Ty.dsubst1_tren] at ha'
        exact .coeSusp_merid (hA.tren hΔ.dshift hρ.dshift) ha'
    | _, _, _, _, _, _, _, .coeSusp_fhcom hA hv hc hcap, _, _, ρ => fun hΔ hρ => by
        rw [coeSuspFhcomReduct_tren]
        simp only [Tm.tren, Ty.tren, Ty.dsubst1_tren]
        have hv' := hv.tren (hΔ.dshift.faceCons _) hρ.dshift
        rw [Ty.tren, ← Ty.dsubst_tren_comm, Ty.dsubst1_tren] at hv'
        have hc' := hc.tren hΔ hρ; simp only [Ty.tren, Ty.dsubst1_tren] at hc'
        have hcap' := hcap.tren (hΔ.faceCons _) hρ
        simp only [Tm.dsubst1_tren, Ty.tren, Ty.dsubst1_tren] at hcap'
        exact .coeSusp_fhcom (hA.tren hΔ.dshift hρ.dshift) hv' hc' hcap'
    | _, _, _, _, _, _, _, .coeSusp_cong hA hr hr' hb, _, _, ρ => fun hΔ hρ => by
        simp only [Ty.tren, Ty.dsubst1_tren]
        have hb' := hb.tren hΔ hρ; simp only [Ty.tren, Ty.dsubst1_tren] at hb'
        exact .coeSusp_cong (hA.tren hΔ.dshift hρ.dshift) hr hr' hb'
    | _, _, _, _, _, _, _, .com_susp hA hu hb hcap, _, _, ρ => fun hΔ hρ => by
        rw [comSuspReduct_tren]
        simp only [Tm.tren, Ty.tren, Ty.dsubst1_tren]
        have hu' := hu.tren (hΔ.dshift.faceCons _) hρ.dshift
        have hb' := hb.tren hΔ hρ; simp only [Ty.tren, Ty.dsubst1_tren] at hb'
        have hcap' := hcap.tren (hΔ.faceCons _) hρ
        simp only [Tm.dsubst1_tren, Ty.tren, Ty.dsubst1_tren] at hcap'
        exact .com_susp (hA.tren hΔ.dshift hρ.dshift) hu' hb' hcap'
    | _, _, _, _, _, _, _, .lift_cSusp ha, _, _, _ => fun hΔ hρ => .lift_cSusp (ha.tren hΔ hρ)
    | _, _, _, _, _, _, _, .cSusp_cong ha, _, _, _ => fun hΔ hρ => .cSusp_cong (ha.tren hΔ hρ)
    | _, _, _, _, _, _, _, .inTrunc_cong ha, _, _, _ => fun hΔ hρ => .inTrunc_cong (ha.tren hΔ hρ)
    | _, _, _, _, _, _, _, .squash_zero hx hy, _, _, _ => fun hΔ hρ => .squash_zero (hx.tren hΔ hρ) (hy.tren hΔ hρ)
    | _, _, _, _, _, _, _, .squash_one hx hy, _, _, _ => fun hΔ hρ => .squash_one (hx.tren hΔ hρ) (hy.tren hΔ hρ)
    | _, _, _, _, _, _, _, .squash_cong hx hy hrr', _, _, _ => fun hΔ hρ =>
        .squash_cong (hx.tren hΔ hρ) (hy.tren hΔ hρ) hrr'
    | _, _, _, _, _, _, _, .truncRec_inTrunc (A := A0) hA hC hf hsq ha, _, _, ρ => fun hΔ hρ => by
        rw [Tm.tsubst1_tren, Ty.tsubst1_tren]
        have hA' := hA.tren hΔ hρ
        have hC' := hC.tren (.snoc hΔ (.trunc hA')) (hρ.lift (.trunc A0))
        have hf' := hf.tren (.snoc hΔ hA') (hρ.lift A0); rw [Ty.inTruncSub_tren] at hf'
        have hsq' := hsq.tren hΔ hρ; rw [truncSqTy_tren] at hsq'
        exact .truncRec_inTrunc hA' hC' hf' hsq' (ha.tren hΔ hρ)
    | _, _, _, _, _, _, _, .truncRec_squash (A := A0) r hA hC hf hsq hx hy, _, _, ρ => fun hΔ hρ => by
        rw [truncRecSquashReduct_tren, Ty.tsubst1_tren]
        have hA' := hA.tren hΔ hρ
        have hC' := hC.tren (.snoc hΔ (.trunc hA')) (hρ.lift (.trunc A0))
        have hf' := hf.tren (.snoc hΔ hA') (hρ.lift A0); rw [Ty.inTruncSub_tren] at hf'
        have hsq' := hsq.tren hΔ hρ; rw [truncSqTy_tren] at hsq'
        exact .truncRec_squash r hA' hC' hf' hsq' (hx.tren hΔ hρ) (hy.tren hΔ hρ)
    | _, _, _, _, _, _, _, .truncRec_fhcom (A := A0) hA hC hf hsq ht ha hcap, _, _, ρ => fun hΔ hρ => by
        rw [truncRecFhcomReduct_tren, Ty.tsubst1_tren]
        have hA' := hA.tren hΔ hρ
        have hC' := hC.tren (.snoc hΔ (.trunc hA')) (hρ.lift (.trunc A0))
        have hf' := hf.tren (.snoc hΔ hA') (hρ.lift A0); rw [Ty.inTruncSub_tren] at hf'
        have hsq' := hsq.tren hΔ hρ; rw [truncSqTy_tren] at hsq'
        have ht' := ht.tren (hΔ.dshift.faceCons _) hρ.dshift
        rw [Ty.tren, ← Ty.dsubst_tren_comm] at ht'
        have hcap' := hcap.tren (hΔ.faceCons _) hρ; rw [Tm.dsubst1_tren] at hcap'
        exact .truncRec_fhcom hA' hC' hf' hsq' ht' (ha.tren hΔ hρ) hcap'
    | _, _, _, _, _, _, _, .truncRec_cong (A := A0) hA hCwf hC hf hsq hx, _, _, ρ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren]
        have hA' := hA.tren hΔ hρ
        have hCwf' := hCwf.tren (.snoc hΔ (.trunc hA')) (hρ.lift (.trunc A0))
        have hC' := hC.tren (.snoc hΔ (.trunc hA')) (hρ.lift (.trunc A0))
        have hf' := hf.tren (.snoc hΔ hA') (hρ.lift A0); rw [Ty.inTruncSub_tren] at hf'
        have hsq' := hsq.tren hΔ hρ; rw [truncSqTy_tren] at hsq'
        exact .truncRec_cong hA' hCwf' hC' hf' hsq' (hx.tren hΔ hρ)
    | _, _, _, _, _, _, _, .coeTrunc_refl hrr' hA hb, _, _, ρ => fun hΔ hρ => by
        simp only [Ty.tren, Ty.dsubst1_tren]
        have hb' := hb.tren hΔ hρ; simp only [Ty.tren, Ty.dsubst1_tren] at hb'
        exact .coeTrunc_refl hrr' (hA.tren hΔ.dshift hρ.dshift) hb'
    | _, _, _, _, _, _, _, .coeTrunc_inTrunc hA ha, _, _, ρ => fun hΔ hρ => by
        simp only [Tm.tren, Tm.coe, Ty.tren, Ty.dsubst1_tren]
        have ha' := ha.tren hΔ hρ; rw [Ty.dsubst1_tren] at ha'
        exact .coeTrunc_inTrunc (hA.tren hΔ.dshift hρ.dshift) ha'
    | _, _, _, _, _, _, _, .coeTrunc_squash hA hx hy, _, _, ρ => fun hΔ hρ => by
        simp only [Tm.tren, Ty.tren, Ty.dsubst1_tren]
        have hx' := hx.tren hΔ hρ; simp only [Ty.tren, Ty.dsubst1_tren] at hx'
        have hy' := hy.tren hΔ hρ; simp only [Ty.tren, Ty.dsubst1_tren] at hy'
        exact .coeTrunc_squash (hA.tren hΔ.dshift hρ.dshift) hx' hy'
    | _, _, _, _, _, _, _, .coeTrunc_fhcom hA hv hc hcap, _, _, ρ => fun hΔ hρ => by
        rw [coeTruncFhcomReduct_tren]
        simp only [Tm.tren, Ty.tren, Ty.dsubst1_tren]
        have hv' := hv.tren (hΔ.dshift.faceCons _) hρ.dshift
        rw [Ty.tren, ← Ty.dsubst_tren_comm, Ty.dsubst1_tren] at hv'
        have hc' := hc.tren hΔ hρ; simp only [Ty.tren, Ty.dsubst1_tren] at hc'
        have hcap' := hcap.tren (hΔ.faceCons _) hρ
        simp only [Tm.dsubst1_tren, Ty.tren, Ty.dsubst1_tren] at hcap'
        exact .coeTrunc_fhcom (hA.tren hΔ.dshift hρ.dshift) hv' hc' hcap'
    | _, _, _, _, _, _, _, .coeTrunc_cong hA hr hr' hb, _, _, ρ => fun hΔ hρ => by
        simp only [Ty.tren, Ty.dsubst1_tren]
        have hb' := hb.tren hΔ hρ; simp only [Ty.tren, Ty.dsubst1_tren] at hb'
        exact .coeTrunc_cong (hA.tren hΔ.dshift hρ.dshift) hr hr' hb'
    | _, _, _, _, _, _, _, .com_trunc hA hu hb hcap, _, _, ρ => fun hΔ hρ => by
        rw [comTruncReduct_tren]
        simp only [Tm.tren, Ty.tren, Ty.dsubst1_tren]
        have hu' := hu.tren (hΔ.dshift.faceCons _) hρ.dshift
        have hb' := hb.tren hΔ hρ; simp only [Ty.tren, Ty.dsubst1_tren] at hb'
        have hcap' := hcap.tren (hΔ.faceCons _) hρ
        simp only [Tm.dsubst1_tren, Ty.tren, Ty.dsubst1_tren] at hcap'
        exact .com_trunc (hA.tren hΔ.dshift hρ.dshift) hu' hb' hcap'
    | _, _, _, _, _, _, _, .lift_cTrunc ha, _, _, _ => fun hΔ hρ => .lift_cTrunc (ha.tren hΔ hρ)
    | _, _, _, _, _, _, _, .cTrunc_cong ha, _, _, _ => fun hΔ hρ => .cTrunc_cong (ha.tren hΔ hρ)
    | _, _, _, _, _, _, _, .id_inj_left h, _, _, _ => fun hΔ hρ => .id_inj_left (h.tren hΔ hρ)
    | _, _, _, _, _, _, _, .id_inj_right h, _, _, _ => fun hΔ hρ => .id_inj_right (h.tren hΔ hρ)
    | _, _, _, _, _, _, _, .idIn_cong hA h0 h1 hφ hp hc, _, _, ρ => fun hΔ hρ => by
        have hp' := hp.tren hΔ hρ; simp only [Ty.tren, ← Ty.dsubst_tren_comm] at hp'
        have hc' := hc.tren (hΔ.dshift.faceCons _) hρ.dshift
        simp only [Tm.tren, ← Tm.dsubst_tren_comm, ← Ty.dsubst_tren_comm] at hc'
        exact .idIn_cong (hA.tren hΔ hρ) (h0.tren hΔ hρ) (h1.tren hΔ hρ) hφ hp' hc'
    | _, _, Φ, Γ, _, _, _, .idRec_idIn (A := A0) (a0 := a0) hA h0 h1 hC hd hp hc, _, Δ, ρ => fun hΔ hρ => by
        rw [idRecIdInReduct_tren, Ty.tsubst2_tren]
        have hA' := hA.tren hΔ hρ
        have h0' := h0.tren hΔ hρ
        have hΔ1 : CtxWf S Φ (.snoc Δ (A0.tren ρ)) := .snoc hΔ hA'
        have hA's : TyWf S Φ (.snoc Δ (A0.tren ρ)) (A0.tren ρ).tshift := by
          rw [Ty.tshift, Ty.tren_comp]; exact hA.tren hΔ1 ((RenValid.shift Δ _).comp hρ)
        have h0's : HasType S Φ (.snoc Δ (A0.tren ρ)) (a0.tren ρ).tshift (A0.tren ρ).tshift := by
          rw [Ty.tshift, Tm.tshift, Ty.tren_comp, Tm.tren_comp]
          exact h0.tren hΔ1 ((RenValid.shift Δ _).comp hρ)
        have hIdTy : TyWf S Φ (.snoc Δ (A0.tren ρ)) (.id (A0.tren ρ).tshift (a0.tren ρ).tshift (.var 0)) :=
          .id hA's h0's (.var hΔ1 0)
        have hρ2 : RenValid (.snoc (.snoc Δ (A0.tren ρ)) (.id (A0.tren ρ).tshift (a0.tren ρ).tshift (.var 0)))
            (.snoc (.snoc Γ A0) (.id A0.tshift a0.tshift (.var 0))) (TRen.lift2 ρ) := by
          have h := (hρ.lift A0).lift (.id A0.tshift a0.tshift (.var 0))
          simpa only [TRen.lift2, Ty.tren, Ty.tshift_tren, Tm.tshift_tren, Tm.tren, TRen.lift, Fin.cases_zero] using h
        have hC' := hC.tren (.snoc hΔ1 hIdTy) hρ2
        have hd' := hd.tren hΔ hρ; rw [Ty.tsubst2_tren, Tm.reflId_tren] at hd'
        have hp' := hp.tren hΔ hρ; simp only [Ty.tren, ← Ty.dsubst_tren_comm] at hp'
        have hc' := hc.tren (hΔ.dshift.faceCons _) hρ.dshift
        simp only [Tm.tren, ← Tm.dsubst_tren_comm, ← Ty.dsubst_tren_comm] at hc'
        exact .idRec_idIn hA' h0' (h1.tren hΔ hρ) hC' hd' hp' hc'
    | _, _, Φ, Γ, _, _, _, .idRec_fhcom (A := A0) (a0 := a0) hA h0 h1 hC hd ht ha hcap, _, Δ, ρ => fun hΔ hρ => by
        rw [idRecFhcomReduct_tren, Ty.tsubst2_tren]
        have hA' := hA.tren hΔ hρ
        have h0' := h0.tren hΔ hρ
        have hΔ1 : CtxWf S Φ (.snoc Δ (A0.tren ρ)) := .snoc hΔ hA'
        have hA's : TyWf S Φ (.snoc Δ (A0.tren ρ)) (A0.tren ρ).tshift := by
          rw [Ty.tshift, Ty.tren_comp]; exact hA.tren hΔ1 ((RenValid.shift Δ _).comp hρ)
        have h0's : HasType S Φ (.snoc Δ (A0.tren ρ)) (a0.tren ρ).tshift (A0.tren ρ).tshift := by
          rw [Ty.tshift, Tm.tshift, Ty.tren_comp, Tm.tren_comp]
          exact h0.tren hΔ1 ((RenValid.shift Δ _).comp hρ)
        have hIdTy : TyWf S Φ (.snoc Δ (A0.tren ρ)) (.id (A0.tren ρ).tshift (a0.tren ρ).tshift (.var 0)) :=
          .id hA's h0's (.var hΔ1 0)
        have hρ2 : RenValid (.snoc (.snoc Δ (A0.tren ρ)) (.id (A0.tren ρ).tshift (a0.tren ρ).tshift (.var 0)))
            (.snoc (.snoc Γ A0) (.id A0.tshift a0.tshift (.var 0))) (TRen.lift2 ρ) := by
          have h := (hρ.lift A0).lift (.id A0.tshift a0.tshift (.var 0))
          simpa only [TRen.lift2, Ty.tren, Ty.tshift_tren, Tm.tshift_tren, Tm.tren, TRen.lift, Fin.cases_zero] using h
        have hC' := hC.tren (.snoc hΔ1 hIdTy) hρ2
        have hd' := hd.tren hΔ hρ; rw [Ty.tsubst2_tren, Tm.reflId_tren] at hd'
        have ht' := ht.tren (hΔ.dshift.faceCons _) hρ.dshift
        simp only [Ty.tren, ← Ty.dsubst_tren_comm, ← Tm.dsubst_tren_comm] at ht'
        have hcap' := hcap.tren (hΔ.faceCons _) hρ; rw [Tm.dsubst1_tren] at hcap'
        exact .idRec_fhcom hA' h0' (h1.tren hΔ hρ) hC' hd' ht' (ha.tren hΔ hρ) hcap'
    | _, _, Φ, Γ, _, _, _, .idRec_cong (A := A0) (a0 := a0) hAwf hA h0wf h0 hCwf hC hd he, _, Δ, ρ => fun hΔ hρ => by
        rw [Ty.tsubst2_tren]
        have hAwf' := hAwf.tren hΔ hρ
        have h0wf' := h0wf.tren hΔ hρ
        have hΔ1 : CtxWf S Φ (.snoc Δ (A0.tren ρ)) := .snoc hΔ hAwf'
        have hA's : TyWf S Φ (.snoc Δ (A0.tren ρ)) (A0.tren ρ).tshift := by
          rw [Ty.tshift, Ty.tren_comp]; exact hAwf.tren hΔ1 ((RenValid.shift Δ _).comp hρ)
        have h0's : HasType S Φ (.snoc Δ (A0.tren ρ)) (a0.tren ρ).tshift (A0.tren ρ).tshift := by
          rw [Ty.tshift, Tm.tshift, Ty.tren_comp, Tm.tren_comp]
          exact h0wf.tren hΔ1 ((RenValid.shift Δ _).comp hρ)
        have hIdTy : TyWf S Φ (.snoc Δ (A0.tren ρ)) (.id (A0.tren ρ).tshift (a0.tren ρ).tshift (.var 0)) :=
          .id hA's h0's (.var hΔ1 0)
        have hρ2 : RenValid (.snoc (.snoc Δ (A0.tren ρ)) (.id (A0.tren ρ).tshift (a0.tren ρ).tshift (.var 0)))
            (.snoc (.snoc Γ A0) (.id A0.tshift a0.tshift (.var 0))) (TRen.lift2 ρ) := by
          have h := (hρ.lift A0).lift (.id A0.tshift a0.tshift (.var 0))
          simpa only [TRen.lift2, Ty.tren, Ty.tshift_tren, Tm.tshift_tren, Tm.tren, TRen.lift, Fin.cases_zero] using h
        have hCwf' := hCwf.tren (.snoc hΔ1 hIdTy) hρ2
        have hC' := hC.tren (.snoc hΔ1 hIdTy) hρ2
        have hd' := hd.tren hΔ hρ; rw [Ty.tsubst2_tren, Tm.reflId_tren] at hd'
        exact .idRec_cong hAwf' (hA.tren hΔ hρ) h0wf' (h0.tren hΔ hρ) hCwf' hC' hd' (he.tren hΔ hρ)
    | _, _, _, _, _, _, _, .coeId_refl hrr' hA h0 h1 hb, _, _, ρ => fun hΔ hρ => by
        simp only [Ty.tren, Ty.dsubst1_tren, Tm.dsubst1_tren]
        have hb' := hb.tren hΔ hρ; simp only [Ty.tren, Ty.dsubst1_tren, Tm.dsubst1_tren] at hb'
        exact .coeId_refl hrr' (hA.tren hΔ.dshift hρ.dshift) (h0.tren hΔ.dshift hρ.dshift)
          (h1.tren hΔ.dshift hρ.dshift) hb'
    | _, _, _, _, _, _, _, .coeId_idIn hA h0 h1 hp hc, _, _, ρ => fun hΔ hρ => by
        rw [coeIdIdInReduct_tren]
        simp only [Tm.tren, Ty.tren, Ty.dsubst1_tren, Tm.dsubst1_tren]
        have hp' := hp.tren hΔ hρ
        simp only [Ty.tren, ← Ty.dsubst_tren_comm, Tm.dsubst1_tren] at hp'
        have hc' := hc.tren (hΔ.dshift.faceCons _) hρ.dshift
        simp only [Tm.tren, ← Tm.dsubst_tren_comm, ← Ty.dsubst_tren_comm] at hc'
        exact .coeId_idIn (hA.tren hΔ.dshift hρ.dshift) (h0.tren hΔ.dshift hρ.dshift)
          (h1.tren hΔ.dshift hρ.dshift) hp' hc'
    | _, _, _, _, _, _, _, .coeId_fhcom hA h0 h1 hv hc hcap, _, _, ρ => fun hΔ hρ => by
        rw [coeIdFhcomReduct_tren]
        simp only [Tm.tren, Ty.tren, Ty.dsubst1_tren, Tm.dsubst1_tren]
        have hv' := hv.tren (hΔ.dshift.faceCons _) hρ.dshift
        simp only [Ty.tren, ← Ty.dsubst_tren_comm, ← Tm.dsubst_tren_comm] at hv'
        have hc' := hc.tren hΔ hρ; simp only [Ty.tren, Ty.dsubst1_tren, Tm.dsubst1_tren] at hc'
        have hcap' := hcap.tren (hΔ.faceCons _) hρ
        simp only [Tm.dsubst1_tren, Ty.tren, Ty.dsubst1_tren] at hcap'
        exact .coeId_fhcom (hA.tren hΔ.dshift hρ.dshift) (h0.tren hΔ.dshift hρ.dshift)
          (h1.tren hΔ.dshift hρ.dshift) hv' hc' hcap'
    | _, _, _, _, _, _, _, .coeId_cong hA h0 h1 hr hr' hb, _, _, ρ => fun hΔ hρ => by
        simp only [Ty.tren, Ty.dsubst1_tren, Tm.dsubst1_tren]
        have hb' := hb.tren hΔ hρ; simp only [Ty.tren, Ty.dsubst1_tren, Tm.dsubst1_tren] at hb'
        exact .coeId_cong (hA.tren hΔ.dshift hρ.dshift) (h0.tren hΔ.dshift hρ.dshift)
          (h1.tren hΔ.dshift hρ.dshift) hr hr' hb'
    | _, _, _, _, _, _, _, .com_id hA h0 h1 hu hb hcap, _, _, ρ => fun hΔ hρ => by
        rw [comIdReduct_tren]
        simp only [Tm.tren, Ty.tren, Ty.dsubst1_tren, Tm.dsubst1_tren]
        have hu' := hu.tren (hΔ.dshift.faceCons _) hρ.dshift
        have hb' := hb.tren hΔ hρ; simp only [Ty.tren, Ty.dsubst1_tren, Tm.dsubst1_tren] at hb'
        have hcap' := hcap.tren (hΔ.faceCons _) hρ
        simp only [Tm.dsubst1_tren, Ty.tren, Ty.dsubst1_tren] at hcap'
        exact .com_id (hA.tren hΔ.dshift hρ.dshift) (h0.tren hΔ.dshift hρ.dshift)
          (h1.tren hΔ.dshift hρ.dshift) hu' hb' hcap'
    | _, _, _, _, _, _, _, .lift_cId ha h0 h1, _, _, _ => fun hΔ hρ =>
        .lift_cId (ha.tren hΔ hρ) (h0.tren hΔ hρ) (h1.tren hΔ hρ)
    | _, _, _, _, _, _, _, .cId_cong ha h0 h1, _, _, _ => fun hΔ hρ =>
        .cId_cong (ha.tren hΔ hρ) (h0.tren hΔ hρ) (h1.tren hΔ hρ)
    | _, _, _, _, _, _, _, .quotIn_cong (A := A0) hA hR ha, _, Δ, ρ => fun hΔ hρ => by
        have hA' := hA.tren hΔ hρ
        have hΔ1 := CtxWf.snoc hΔ hA'
        have hA's := hA.tren hΔ1 ((RenValid.shift Δ _).comp hρ); rw [← Ty.tren_comp] at hA's
        exact .quotIn_cong hA' (hR.tren (.snoc hΔ1 hA's) (hρ.lift2_same A0)) (ha.tren hΔ hρ)
    | _, _, _, _, _, _, _, .quotEq_zero (A := A0) hA hR h0 h1 hrel, _, Δ, ρ => fun hΔ hρ => by
        have hA' := hA.tren hΔ hρ
        have hΔ1 := CtxWf.snoc hΔ hA'
        have hA's := hA.tren hΔ1 ((RenValid.shift Δ _).comp hρ); rw [← Ty.tren_comp] at hA's
        have hrel' := hrel.tren hΔ hρ; rw [Ty.tsubst2_tren] at hrel'
        exact .quotEq_zero hA' (hR.tren (.snoc hΔ1 hA's) (hρ.lift2_same A0)) (h0.tren hΔ hρ) (h1.tren hΔ hρ) hrel'
    | _, _, _, _, _, _, _, .quotEq_one (A := A0) hA hR h0 h1 hrel, _, Δ, ρ => fun hΔ hρ => by
        have hA' := hA.tren hΔ hρ
        have hΔ1 := CtxWf.snoc hΔ hA'
        have hA's := hA.tren hΔ1 ((RenValid.shift Δ _).comp hρ); rw [← Ty.tren_comp] at hA's
        have hrel' := hrel.tren hΔ hρ; rw [Ty.tsubst2_tren] at hrel'
        exact .quotEq_one hA' (hR.tren (.snoc hΔ1 hA's) (hρ.lift2_same A0)) (h0.tren hΔ hρ) (h1.tren hΔ hρ) hrel'
    | _, _, _, _, _, _, _, .quotEq_cong (A := A0) hA hR h0 h1 hrel hr, _, Δ, ρ => fun hΔ hρ => by
        have hA' := hA.tren hΔ hρ
        have hΔ1 := CtxWf.snoc hΔ hA'
        have hA's := hA.tren hΔ1 ((RenValid.shift Δ _).comp hρ); rw [← Ty.tren_comp] at hA's
        have hrel' := hrel.tren hΔ hρ; rw [Ty.tsubst2_tren] at hrel'
        exact .quotEq_cong hA' (hR.tren (.snoc hΔ1 hA's) (hρ.lift2_same A0)) (h0.tren hΔ hρ) (h1.tren hΔ hρ) hrel' hr
    | _, _, _, _, _, _, _, .quotTrunc_r0 s hx hy hp hq, _, _, ρ => fun hΔ hρ => by
        have hp' := hp.tren hΔ hρ; simp only [Ty.tren, ← Ty.dsubst_tren_comm] at hp'
        have hq' := hq.tren hΔ hρ; simp only [Ty.tren, ← Ty.dsubst_tren_comm] at hq'
        exact .quotTrunc_r0 s (hx.tren hΔ hρ) (hy.tren hΔ hρ) hp' hq'
    | _, _, _, _, _, _, _, .quotTrunc_r1 s hx hy hp hq, _, _, ρ => fun hΔ hρ => by
        have hp' := hp.tren hΔ hρ; simp only [Ty.tren, ← Ty.dsubst_tren_comm] at hp'
        have hq' := hq.tren hΔ hρ; simp only [Ty.tren, ← Ty.dsubst_tren_comm] at hq'
        exact .quotTrunc_r1 s (hx.tren hΔ hρ) (hy.tren hΔ hρ) hp' hq'
    | _, _, _, _, _, _, _, .quotTrunc_s0 r hx hy hp hq, _, _, ρ => fun hΔ hρ => by
        have hp' := hp.tren hΔ hρ; simp only [Ty.tren, ← Ty.dsubst_tren_comm] at hp'
        have hq' := hq.tren hΔ hρ; simp only [Ty.tren, ← Ty.dsubst_tren_comm] at hq'
        exact .quotTrunc_s0 r (hx.tren hΔ hρ) (hy.tren hΔ hρ) hp' hq'
    | _, _, _, _, _, _, _, .quotTrunc_s1 r hx hy hp hq, _, _, ρ => fun hΔ hρ => by
        have hp' := hp.tren hΔ hρ; simp only [Ty.tren, ← Ty.dsubst_tren_comm] at hp'
        have hq' := hq.tren hΔ hρ; simp only [Ty.tren, ← Ty.dsubst_tren_comm] at hq'
        exact .quotTrunc_s1 r (hx.tren hΔ hρ) (hy.tren hΔ hρ) hp' hq'
    | _, _, _, _, _, _, _, .quotTrunc_cong hx hy hp hq hr hs, _, _, ρ => fun hΔ hρ => by
        have hp' := hp.tren hΔ hρ; simp only [Ty.tren, ← Ty.dsubst_tren_comm] at hp'
        have hq' := hq.tren hΔ hρ; simp only [Ty.tren, ← Ty.dsubst_tren_comm] at hq'
        exact .quotTrunc_cong (hx.tren hΔ hρ) (hy.tren hΔ hρ) hp' hq' hr hs
    | _, _, _, _, _, _, _, .quotRec_quotIn (A := A0) (R := R0) hA hR hC hf heq htr ha, _, Δ, ρ => fun hΔ hρ => by
        rw [Tm.tsubst1_tren, Ty.tsubst1_tren]
        have hA' := hA.tren hΔ hρ
        have hΔ1 := CtxWf.snoc hΔ hA'
        have hA's := hA.tren hΔ1 ((RenValid.shift Δ _).comp hρ); rw [← Ty.tren_comp] at hA's
        have hR' := hR.tren (.snoc hΔ1 hA's) (hρ.lift2_same A0)
        have hC' := hC.tren (.snoc hΔ (.quot hA' hR')) (hρ.lift (.quot A0 R0))
        have hf' := hf.tren hΔ1 (hρ.lift A0); rw [Ty.quotInSub_tren] at hf'
        have heq' := heq.tren hΔ hρ; rw [quotEqTy_tren] at heq'
        have htr' := htr.tren hΔ hρ; rw [quotSetTy_tren] at htr'
        exact .quotRec_quotIn hA' hR' hC' hf' heq' htr' (ha.tren hΔ hρ)
    | _, _, _, _, _, _, _, .quotRec_quotEq (A := A0) (R := R0) r hA hR hC hf heq htr h0 h1 hrel, _, Δ, ρ => fun hΔ hρ => by
        rw [quotRecEqReduct_tren, Ty.tsubst1_tren]
        have hA' := hA.tren hΔ hρ
        have hΔ1 := CtxWf.snoc hΔ hA'
        have hA's := hA.tren hΔ1 ((RenValid.shift Δ _).comp hρ); rw [← Ty.tren_comp] at hA's
        have hR' := hR.tren (.snoc hΔ1 hA's) (hρ.lift2_same A0)
        have hC' := hC.tren (.snoc hΔ (.quot hA' hR')) (hρ.lift (.quot A0 R0))
        have hf' := hf.tren hΔ1 (hρ.lift A0); rw [Ty.quotInSub_tren] at hf'
        have heq' := heq.tren hΔ hρ; rw [quotEqTy_tren] at heq'
        have htr' := htr.tren hΔ hρ; rw [quotSetTy_tren] at htr'
        have hrel' := hrel.tren hΔ hρ; rw [Ty.tsubst2_tren] at hrel'
        exact .quotRec_quotEq r hA' hR' hC' hf' heq' htr' (h0.tren hΔ hρ) (h1.tren hΔ hρ) hrel'
    | _, _, _, _, _, _, _, .quotRec_quotTrunc (A := A0) (R := R0) r s hA hR hC hf heq htr hx hy hp hq, _, Δ, ρ => fun hΔ hρ => by
        rw [quotRecTruncReduct_tren, Ty.tsubst1_tren]
        have hA' := hA.tren hΔ hρ
        have hΔ1 := CtxWf.snoc hΔ hA'
        have hA's := hA.tren hΔ1 ((RenValid.shift Δ _).comp hρ); rw [← Ty.tren_comp] at hA's
        have hR' := hR.tren (.snoc hΔ1 hA's) (hρ.lift2_same A0)
        have hC' := hC.tren (.snoc hΔ (.quot hA' hR')) (hρ.lift (.quot A0 R0))
        have hf' := hf.tren hΔ1 (hρ.lift A0); rw [Ty.quotInSub_tren] at hf'
        have heq' := heq.tren hΔ hρ; rw [quotEqTy_tren] at heq'
        have htr' := htr.tren hΔ hρ; rw [quotSetTy_tren] at htr'
        have hp' := hp.tren hΔ hρ; simp only [Ty.tren, ← Ty.dsubst_tren_comm] at hp'
        have hq' := hq.tren hΔ hρ; simp only [Ty.tren, ← Ty.dsubst_tren_comm] at hq'
        exact .quotRec_quotTrunc r s hA' hR' hC' hf' heq' htr' (hx.tren hΔ hρ) (hy.tren hΔ hρ) hp' hq'
    | _, _, _, _, _, _, _, .quotRec_fhcom (A := A0) (R := R0) hA hR hC hf heq htr ht ha hcap, _, Δ, ρ => fun hΔ hρ => by
        rw [quotRecFhcomReduct_tren, Ty.tsubst1_tren]
        have hA' := hA.tren hΔ hρ
        have hΔ1 := CtxWf.snoc hΔ hA'
        have hA's := hA.tren hΔ1 ((RenValid.shift Δ _).comp hρ); rw [← Ty.tren_comp] at hA's
        have hR' := hR.tren (.snoc hΔ1 hA's) (hρ.lift2_same A0)
        have hC' := hC.tren (.snoc hΔ (.quot hA' hR')) (hρ.lift (.quot A0 R0))
        have hf' := hf.tren hΔ1 (hρ.lift A0); rw [Ty.quotInSub_tren] at hf'
        have heq' := heq.tren hΔ hρ; rw [quotEqTy_tren] at heq'
        have htr' := htr.tren hΔ hρ; rw [quotSetTy_tren] at htr'
        have ht' := ht.tren (hΔ.dshift.faceCons _) hρ.dshift
        simp only [Ty.tren, ← Ty.dsubst_tren_comm] at ht'
        have hcap' := hcap.tren (hΔ.faceCons _) hρ; rw [Tm.dsubst1_tren] at hcap'
        exact .quotRec_fhcom hA' hR' hC' hf' heq' htr' ht' (ha.tren hΔ hρ) hcap'
    | _, _, _, _, _, _, _, .quotRec_cong (A := A0) (R := R0) hA hR hCwf hC hf heq htr hx, _, Δ, ρ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren]
        have hA' := hA.tren hΔ hρ
        have hΔ1 := CtxWf.snoc hΔ hA'
        have hA's := hA.tren hΔ1 ((RenValid.shift Δ _).comp hρ); rw [← Ty.tren_comp] at hA's
        have hR' := hR.tren (.snoc hΔ1 hA's) (hρ.lift2_same A0)
        have hCwf' := hCwf.tren (.snoc hΔ (.quot hA' hR')) (hρ.lift (.quot A0 R0))
        have hC' := hC.tren (.snoc hΔ (.quot hA' hR')) (hρ.lift (.quot A0 R0))
        have hf' := hf.tren hΔ1 (hρ.lift A0); rw [Ty.quotInSub_tren] at hf'
        have heq' := heq.tren hΔ hρ; rw [quotEqTy_tren] at heq'
        have htr' := htr.tren hΔ hρ; rw [quotSetTy_tren] at htr'
        exact .quotRec_cong hA' hR' hCwf' hC' hf' heq' htr' (hx.tren hΔ hρ)
    | _, _, _, _, _, _, _, .coeQuot_refl (A := A0) hrr' hA hR hb, _, Δ, ρ => fun hΔ hρ => by
        simp only [Ty.tren, Ty.dsubst1_tren]
        have hA' := hA.tren hΔ.dshift hρ.dshift
        have hΔ1 := CtxWf.snoc hΔ.dshift hA'
        have hA's := hA.tren hΔ1 ((RenValid.shift Δ.dshift _).comp hρ.dshift); rw [← Ty.tren_comp] at hA's
        have hR' := hR.tren (.snoc hΔ1 hA's) (hρ.dshift.lift2_same A0)
        have hb' := hb.tren hΔ hρ; simp only [Ty.tren, Ty.dsubst1_tren] at hb'
        exact .coeQuot_refl hrr' hA' hR' hb'
    | _, _, _, _, _, _, _, .coeQuot_quotIn (A := A0) hA hR ha, _, Δ, ρ => fun hΔ hρ => by
        simp only [Tm.tren, Tm.coe, Ty.tren, Ty.dsubst1_tren]
        have hA' := hA.tren hΔ.dshift hρ.dshift
        have hΔ1 := CtxWf.snoc hΔ.dshift hA'
        have hA's := hA.tren hΔ1 ((RenValid.shift Δ.dshift _).comp hρ.dshift); rw [← Ty.tren_comp] at hA's
        have hR' := hR.tren (.snoc hΔ1 hA's) (hρ.dshift.lift2_same A0)
        have ha' := ha.tren hΔ hρ; rw [Ty.dsubst1_tren] at ha'
        exact .coeQuot_quotIn hA' hR' ha'
    | _, _, _, _, _, _, _, .coeQuot_quotEq (A := A0) hA hR h0 h1 hrel, _, Δ, ρ => fun hΔ hρ => by
        rw [coeQuotEqReduct_tren]
        simp only [Tm.tren, Ty.tren, Ty.dsubst1_tren]
        have hA' := hA.tren hΔ.dshift hρ.dshift
        have hΔ1 := CtxWf.snoc hΔ.dshift hA'
        have hA's := hA.tren hΔ1 ((RenValid.shift Δ.dshift _).comp hρ.dshift); rw [← Ty.tren_comp] at hA's
        have hR' := hR.tren (.snoc hΔ1 hA's) (hρ.dshift.lift2_same A0)
        have h0' := h0.tren hΔ hρ; rw [Ty.dsubst1_tren] at h0'
        have h1' := h1.tren hΔ hρ; rw [Ty.dsubst1_tren] at h1'
        have hrel' := hrel.tren hΔ hρ; rw [Ty.tsubst2_tren, Ty.dsubst1_tren] at hrel'
        exact .coeQuot_quotEq hA' hR' h0' h1' hrel'
    | _, _, _, _, _, _, _, .coeQuot_quotTrunc (A := A0) hA hR hx hy hp hq, _, Δ, ρ => fun hΔ hρ => by
        rw [coeQuotTruncReduct_tren]
        simp only [Tm.tren, Ty.tren, Ty.dsubst1_tren]
        have hA' := hA.tren hΔ.dshift hρ.dshift
        have hΔ1 := CtxWf.snoc hΔ.dshift hA'
        have hA's := hA.tren hΔ1 ((RenValid.shift Δ.dshift _).comp hρ.dshift); rw [← Ty.tren_comp] at hA's
        have hR' := hR.tren (.snoc hΔ1 hA's) (hρ.dshift.lift2_same A0)
        have hx' := hx.tren hΔ hρ; simp only [Ty.tren, Ty.dsubst1_tren] at hx'
        have hy' := hy.tren hΔ hρ; simp only [Ty.tren, Ty.dsubst1_tren] at hy'
        have hp' := hp.tren hΔ hρ; simp only [Ty.tren, ← Ty.dsubst_tren_comm] at hp'
        have hq' := hq.tren hΔ hρ; simp only [Ty.tren, ← Ty.dsubst_tren_comm] at hq'
        exact .coeQuot_quotTrunc hA' hR' hx' hy' hp' hq'
    | _, _, _, _, _, _, _, .coeQuot_fhcom (A := A0) hA hR hv hc hcap, _, Δ, ρ => fun hΔ hρ => by
        rw [coeQuotFhcomReduct_tren]
        simp only [Tm.tren, Ty.tren, Ty.dsubst1_tren]
        have hA' := hA.tren hΔ.dshift hρ.dshift
        have hΔ1 := CtxWf.snoc hΔ.dshift hA'
        have hA's := hA.tren hΔ1 ((RenValid.shift Δ.dshift _).comp hρ.dshift); rw [← Ty.tren_comp] at hA's
        have hR' := hR.tren (.snoc hΔ1 hA's) (hρ.dshift.lift2_same A0)
        have hv' := hv.tren (hΔ.dshift.faceCons _) hρ.dshift
        simp only [Ty.tren, ← Ty.dsubst_tren_comm] at hv'
        have hc' := hc.tren hΔ hρ; simp only [Ty.tren, Ty.dsubst1_tren] at hc'
        have hcap' := hcap.tren (hΔ.faceCons _) hρ; simp only [Tm.dsubst1_tren, Ty.tren, Ty.dsubst1_tren] at hcap'
        exact .coeQuot_fhcom hA' hR' hv' hc' hcap'
    | _, _, _, _, _, _, _, .coeQuot_cong (A := A0) hAwf hA hR hr hr' hb, _, Δ, ρ => fun hΔ hρ => by
        simp only [Ty.tren, Ty.dsubst1_tren]
        have hAwf' := hAwf.tren hΔ.dshift hρ.dshift
        have hΔ1 := CtxWf.snoc hΔ.dshift hAwf'
        have hA's := hAwf.tren hΔ1 ((RenValid.shift Δ.dshift _).comp hρ.dshift); rw [← Ty.tren_comp] at hA's
        have hR' := hR.tren (.snoc hΔ1 hA's) (hρ.dshift.lift2_same A0)
        have hb' := hb.tren hΔ hρ; simp only [Ty.tren, Ty.dsubst1_tren] at hb'
        exact .coeQuot_cong hAwf' (hA.tren hΔ.dshift hρ.dshift) hR' hr hr' hb'
    | _, _, _, _, _, _, _, .com_quot (A := A0) hA hR hu hb hcap, _, Δ, ρ => fun hΔ hρ => by
        rw [comQuotReduct_tren]
        simp only [Tm.tren, Ty.tren, Ty.dsubst1_tren]
        have hA' := hA.tren hΔ.dshift hρ.dshift
        have hΔ1 := CtxWf.snoc hΔ.dshift hA'
        have hA's := hA.tren hΔ1 ((RenValid.shift Δ.dshift _).comp hρ.dshift); rw [← Ty.tren_comp] at hA's
        have hR' := hR.tren (.snoc hΔ1 hA's) (hρ.dshift.lift2_same A0)
        have hu' := hu.tren (hΔ.dshift.faceCons _) hρ.dshift
        have hb' := hb.tren hΔ hρ; simp only [Ty.tren, Ty.dsubst1_tren] at hb'
        have hcap' := hcap.tren (hΔ.faceCons _) hρ; simp only [Tm.dsubst1_tren, Ty.tren, Ty.dsubst1_tren] at hcap'
        exact .com_quot hA' hR' hu' hb' hcap'
    | _, _, _, _, _, _, _, .lift_cQuot (a := a0) ha hr, _, Δ, ρ => fun hΔ hρ => by
        have ha' := ha.tren hΔ hρ
        have hΔ1 := CtxWf.snoc hΔ (.el ha')
        have ha's := TyWf.el (ha.tren hΔ1 ((RenValid.shift Δ _).comp hρ)); rw [← Tm.tren_comp] at ha's
        exact .lift_cQuot ha' (hr.tren (.snoc hΔ1 ha's) (hρ.lift2_same (.el a0)))
    | _, _, _, _, _, _, _, .cQuot_cong (a := a0) hawf ha hr, _, Δ, ρ => fun hΔ hρ => by
        have hawf' := hawf.tren hΔ hρ
        have hΔ1 := CtxWf.snoc hΔ (.el hawf')
        have ha's := TyWf.el (hawf.tren hΔ1 ((RenValid.shift Δ _).comp hρ)); rw [← Tm.tren_comp] at ha's
        exact .cQuot_cong hawf' (ha.tren hΔ hρ) (hr.tren (.snoc hΔ1 ha's) (hρ.lift2_same (.el a0)))
    | _, _, _, _, _, _, _, .pushout_inj_f h, _, _, _ => fun hΔ hρ => by
        simp only [Ty.tren, ← Ty.tshift_tren]
        exact .pushout_inj_f (h.tren hΔ hρ)
    | _, _, _, _, _, _, _, .pushout_inj_g h, _, _, _ => fun hΔ hρ => by
        simp only [Ty.tren, ← Ty.tshift_tren]
        exact .pushout_inj_g (h.tren hΔ hρ)
    | _, _, _, _, _, _, _, .inlP_cong hA hB hC hf hg ha, _, _, _ => fun hΔ hρ => by
        have hf' := hf.tren hΔ hρ; simp only [Ty.tren, ← Ty.tshift_tren] at hf'
        have hg' := hg.tren hΔ hρ; simp only [Ty.tren, ← Ty.tshift_tren] at hg'
        exact .inlP_cong (hA.tren hΔ hρ) (hB.tren hΔ hρ) (hC.tren hΔ hρ) hf' hg' (ha.tren hΔ hρ)
    | _, _, _, _, _, _, _, .inrP_cong hA hB hC hf hg hb, _, _, _ => fun hΔ hρ => by
        have hf' := hf.tren hΔ hρ; simp only [Ty.tren, ← Ty.tshift_tren] at hf'
        have hg' := hg.tren hΔ hρ; simp only [Ty.tren, ← Ty.tshift_tren] at hg'
        exact .inrP_cong (hA.tren hΔ hρ) (hB.tren hΔ hρ) (hC.tren hΔ hρ) hf' hg' (hb.tren hΔ hρ)
    | _, _, _, _, _, _, _, .glueP_zero hA hB hC hf hg hc, _, _, _ => fun hΔ hρ => by
        have hf' := hf.tren hΔ hρ; simp only [Ty.tren, ← Ty.tshift_tren] at hf'
        have hg' := hg.tren hΔ hρ; simp only [Ty.tren, ← Ty.tshift_tren] at hg'
        exact .glueP_zero (hA.tren hΔ hρ) (hB.tren hΔ hρ) (hC.tren hΔ hρ) hf' hg' (hc.tren hΔ hρ)
    | _, _, _, _, _, _, _, .glueP_one hA hB hC hf hg hc, _, _, _ => fun hΔ hρ => by
        have hf' := hf.tren hΔ hρ; simp only [Ty.tren, ← Ty.tshift_tren] at hf'
        have hg' := hg.tren hΔ hρ; simp only [Ty.tren, ← Ty.tshift_tren] at hg'
        exact .glueP_one (hA.tren hΔ hρ) (hB.tren hΔ hρ) (hC.tren hΔ hρ) hf' hg' (hc.tren hΔ hρ)
    | _, _, _, _, _, _, _, .glueP_cong hA hB hC hf hg hc hr, _, _, _ => fun hΔ hρ => by
        have hf' := hf.tren hΔ hρ; simp only [Ty.tren, ← Ty.tshift_tren] at hf'
        have hg' := hg.tren hΔ hρ; simp only [Ty.tren, ← Ty.tshift_tren] at hg'
        exact .glueP_cong (hA.tren hΔ hρ) (hB.tren hΔ hρ) (hC.tren hΔ hρ) hf' hg' (hc.tren hΔ hρ) hr
    | _, _, _, _, _, _, _, .pushoutRec_inlP (A := A0) (B := B0) (C := C0) (f := f0) (g := g0)
        hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1 ha, _, _, ρ => fun hΔ hρ => by
        rw [Tm.tsubst1_tren, Ty.tsubst1_tren]
        have hA' := hA.tren hΔ hρ
        have hB' := hB.tren hΔ hρ
        have hC' := hC.tren hΔ hρ
        have hf' := hf.tren hΔ hρ; simp only [Ty.tren, ← Ty.tshift_tren] at hf'
        have hg' := hg.tren hΔ hρ; simp only [Ty.tren, ← Ty.tshift_tren] at hg'
        have hM' := hM.tren (.snoc hΔ (.pushout hA' hB' hC' hf' hg')) (hρ.lift (.pushout A0 B0 C0 f0 g0))
        have hfl' := hfl.tren (.snoc hΔ hA') (hρ.lift A0)
        rw [Ty.tren_tsubst, TSub.inlPSub_ren, ← Ty.tsubst_tren] at hfl'
        have hfr' := hfr.tren (.snoc hΔ hB') (hρ.lift B0)
        rw [Ty.tren_tsubst, TSub.inrPSub_ren, ← Ty.tsubst_tren] at hfr'
        have hfg' := hfg.tren (.snoc hΔ.dshift hC'.dshift) (by
          simpa only [Ty.dsubst_tren_comm] using hρ.dshift.lift C0.dshift)
        rw [Ty.tren_tsubst, TSub.gluePSub_ren, ← Ty.tsubst_tren, ← Ty.dsubst_tren_comm] at hfg'
        have hfg0' := hfg0.tren (.snoc hΔ hC') (hρ.lift C0)
        rw [Tm.dsubst1_tren, Tm.tren_tsubst, TSub.appVarSub_ren, ← Tm.tsubst_tren,
          tren_tsubst_appVarSub_inlP] at hfg0'
        have hfg1' := hfg1.tren (.snoc hΔ hC') (hρ.lift C0)
        rw [Tm.dsubst1_tren, Tm.tren_tsubst, TSub.appVarSub_ren, ← Tm.tsubst_tren,
          tren_tsubst_appVarSub_inrP] at hfg1'
        exact .pushoutRec_inlP hA' hB' hC' hf' hg' hM' hfl' hfr' hfg' hfg0' hfg1' (ha.tren hΔ hρ)
    | _, _, _, _, _, _, _, .pushoutRec_inrP (A := A0) (B := B0) (C := C0) (f := f0) (g := g0)
        hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1 hb, _, _, ρ => fun hΔ hρ => by
        rw [Tm.tsubst1_tren, Ty.tsubst1_tren]
        have hA' := hA.tren hΔ hρ
        have hB' := hB.tren hΔ hρ
        have hC' := hC.tren hΔ hρ
        have hf' := hf.tren hΔ hρ; simp only [Ty.tren, ← Ty.tshift_tren] at hf'
        have hg' := hg.tren hΔ hρ; simp only [Ty.tren, ← Ty.tshift_tren] at hg'
        have hM' := hM.tren (.snoc hΔ (.pushout hA' hB' hC' hf' hg')) (hρ.lift (.pushout A0 B0 C0 f0 g0))
        have hfl' := hfl.tren (.snoc hΔ hA') (hρ.lift A0)
        rw [Ty.tren_tsubst, TSub.inlPSub_ren, ← Ty.tsubst_tren] at hfl'
        have hfr' := hfr.tren (.snoc hΔ hB') (hρ.lift B0)
        rw [Ty.tren_tsubst, TSub.inrPSub_ren, ← Ty.tsubst_tren] at hfr'
        have hfg' := hfg.tren (.snoc hΔ.dshift hC'.dshift) (by
          simpa only [Ty.dsubst_tren_comm] using hρ.dshift.lift C0.dshift)
        rw [Ty.tren_tsubst, TSub.gluePSub_ren, ← Ty.tsubst_tren, ← Ty.dsubst_tren_comm] at hfg'
        have hfg0' := hfg0.tren (.snoc hΔ hC') (hρ.lift C0)
        rw [Tm.dsubst1_tren, Tm.tren_tsubst, TSub.appVarSub_ren, ← Tm.tsubst_tren,
          tren_tsubst_appVarSub_inlP] at hfg0'
        have hfg1' := hfg1.tren (.snoc hΔ hC') (hρ.lift C0)
        rw [Tm.dsubst1_tren, Tm.tren_tsubst, TSub.appVarSub_ren, ← Tm.tsubst_tren,
          tren_tsubst_appVarSub_inrP] at hfg1'
        exact .pushoutRec_inrP hA' hB' hC' hf' hg' hM' hfl' hfr' hfg' hfg0' hfg1' (hb.tren hΔ hρ)
    | _, _, _, _, _, _, _, .pushoutRec_glueP (A := A0) (B := B0) (C := C0) (f := f0) (g := g0)
        r hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1 hc, _, _, ρ => fun hΔ hρ => by
        rw [Tm.tsubst1_tren, Tm.dsubst1_tren, Ty.tsubst1_tren]
        have hA' := hA.tren hΔ hρ
        have hB' := hB.tren hΔ hρ
        have hC' := hC.tren hΔ hρ
        have hf' := hf.tren hΔ hρ; simp only [Ty.tren, ← Ty.tshift_tren] at hf'
        have hg' := hg.tren hΔ hρ; simp only [Ty.tren, ← Ty.tshift_tren] at hg'
        have hM' := hM.tren (.snoc hΔ (.pushout hA' hB' hC' hf' hg')) (hρ.lift (.pushout A0 B0 C0 f0 g0))
        have hfl' := hfl.tren (.snoc hΔ hA') (hρ.lift A0)
        rw [Ty.tren_tsubst, TSub.inlPSub_ren, ← Ty.tsubst_tren] at hfl'
        have hfr' := hfr.tren (.snoc hΔ hB') (hρ.lift B0)
        rw [Ty.tren_tsubst, TSub.inrPSub_ren, ← Ty.tsubst_tren] at hfr'
        have hfg' := hfg.tren (.snoc hΔ.dshift hC'.dshift) (by
          simpa only [Ty.dsubst_tren_comm] using hρ.dshift.lift C0.dshift)
        rw [Ty.tren_tsubst, TSub.gluePSub_ren, ← Ty.tsubst_tren, ← Ty.dsubst_tren_comm] at hfg'
        have hfg0' := hfg0.tren (.snoc hΔ hC') (hρ.lift C0)
        rw [Tm.dsubst1_tren, Tm.tren_tsubst, TSub.appVarSub_ren, ← Tm.tsubst_tren,
          tren_tsubst_appVarSub_inlP] at hfg0'
        have hfg1' := hfg1.tren (.snoc hΔ hC') (hρ.lift C0)
        rw [Tm.dsubst1_tren, Tm.tren_tsubst, TSub.appVarSub_ren, ← Tm.tsubst_tren,
          tren_tsubst_appVarSub_inrP] at hfg1'
        exact .pushoutRec_glueP r hA' hB' hC' hf' hg' hM' hfl' hfr' hfg' hfg0' hfg1' (hc.tren hΔ hρ)
    | _, _, _, _, _, _, _, .pushoutRec_fhcom (A := A0) (B := B0) (C := C0) (f := f0) (g := g0)
        hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1 ht ha hcap, _, _, ρ => fun hΔ hρ => by
        rw [pushoutRecFhcomReduct_tren, Ty.tsubst1_tren]
        have hA' := hA.tren hΔ hρ
        have hB' := hB.tren hΔ hρ
        have hC' := hC.tren hΔ hρ
        have hf' := hf.tren hΔ hρ; simp only [Ty.tren, ← Ty.tshift_tren] at hf'
        have hg' := hg.tren hΔ hρ; simp only [Ty.tren, ← Ty.tshift_tren] at hg'
        have hM' := hM.tren (.snoc hΔ (.pushout hA' hB' hC' hf' hg')) (hρ.lift (.pushout A0 B0 C0 f0 g0))
        have hfl' := hfl.tren (.snoc hΔ hA') (hρ.lift A0)
        rw [Ty.tren_tsubst, TSub.inlPSub_ren, ← Ty.tsubst_tren] at hfl'
        have hfr' := hfr.tren (.snoc hΔ hB') (hρ.lift B0)
        rw [Ty.tren_tsubst, TSub.inrPSub_ren, ← Ty.tsubst_tren] at hfr'
        have hfg' := hfg.tren (.snoc hΔ.dshift hC'.dshift) (by
          simpa only [Ty.dsubst_tren_comm] using hρ.dshift.lift C0.dshift)
        rw [Ty.tren_tsubst, TSub.gluePSub_ren, ← Ty.tsubst_tren, ← Ty.dsubst_tren_comm] at hfg'
        have hfg0' := hfg0.tren (.snoc hΔ hC') (hρ.lift C0)
        rw [Tm.dsubst1_tren, Tm.tren_tsubst, TSub.appVarSub_ren, ← Tm.tsubst_tren,
          tren_tsubst_appVarSub_inlP] at hfg0'
        have hfg1' := hfg1.tren (.snoc hΔ hC') (hρ.lift C0)
        rw [Tm.dsubst1_tren, Tm.tren_tsubst, TSub.appVarSub_ren, ← Tm.tsubst_tren,
          tren_tsubst_appVarSub_inrP] at hfg1'
        have ht' := ht.tren (hΔ.dshift.faceCons _) hρ.dshift
        simp only [Ty.tren, ← Ty.dsubst_tren_comm, ← Tm.dsubst_tren_comm] at ht'
        have hcap' := hcap.tren (hΔ.faceCons _) hρ; rw [Tm.dsubst1_tren] at hcap'
        exact .pushoutRec_fhcom hA' hB' hC' hf' hg' hM' hfl' hfr' hfg' hfg0' hfg1' ht' (ha.tren hΔ hρ) hcap'
    | _, _, _, _, _, _, _, .pushoutRec_cong (A := A0) (B := B0) (C := C0) (f := f0) (g := g0)
        hA hB hC hf hg hMwf hM hfl hfr hfg hfg0 hfg1 hx, _, _, ρ => fun hΔ hρ => by
        rw [Ty.tsubst1_tren]
        have hA' := hA.tren hΔ hρ
        have hB' := hB.tren hΔ hρ
        have hC' := hC.tren hΔ hρ
        have hf' := hf.tren hΔ hρ; simp only [Ty.tren, ← Ty.tshift_tren] at hf'
        have hg' := hg.tren hΔ hρ; simp only [Ty.tren, ← Ty.tshift_tren] at hg'
        have hMwf' := hMwf.tren (.snoc hΔ (.pushout hA' hB' hC' hf' hg')) (hρ.lift (.pushout A0 B0 C0 f0 g0))
        have hM' := hM.tren (.snoc hΔ (.pushout hA' hB' hC' hf' hg')) (hρ.lift (.pushout A0 B0 C0 f0 g0))
        have hfl' := hfl.tren (.snoc hΔ hA') (hρ.lift A0)
        rw [Ty.tren_tsubst, TSub.inlPSub_ren, ← Ty.tsubst_tren] at hfl'
        have hfr' := hfr.tren (.snoc hΔ hB') (hρ.lift B0)
        rw [Ty.tren_tsubst, TSub.inrPSub_ren, ← Ty.tsubst_tren] at hfr'
        have hfg' := hfg.tren (.snoc hΔ.dshift hC'.dshift) (by
          simpa only [Ty.dsubst_tren_comm] using hρ.dshift.lift C0.dshift)
        rw [Ty.tren_tsubst, TSub.gluePSub_ren, ← Ty.tsubst_tren, ← Ty.dsubst_tren_comm] at hfg'
        have hfg0' := hfg0.tren (.snoc hΔ hC') (hρ.lift C0)
        rw [Tm.dsubst1_tren, Tm.tren_tsubst, TSub.appVarSub_ren, ← Tm.tsubst_tren,
          tren_tsubst_appVarSub_inlP] at hfg0'
        have hfg1' := hfg1.tren (.snoc hΔ hC') (hρ.lift C0)
        rw [Tm.dsubst1_tren, Tm.tren_tsubst, TSub.appVarSub_ren, ← Tm.tsubst_tren,
          tren_tsubst_appVarSub_inrP] at hfg1'
        exact .pushoutRec_cong hA' hB' hC' hf' hg' hMwf' hM' hfl' hfr' hfg' hfg0' hfg1' (hx.tren hΔ hρ)
    | _, _, _, _, _, _, _, .coePushout_refl hrr' hA hB hC hf hg hb, _, _, _ => fun hΔ hρ => by
        simp only [Ty.tren, Ty.dsubst1_tren, Tm.dsubst1_tren]
        have hf' := hf.tren hΔ.dshift hρ.dshift; simp only [Ty.tren, ← Ty.tshift_tren] at hf'
        have hg' := hg.tren hΔ.dshift hρ.dshift; simp only [Ty.tren, ← Ty.tshift_tren] at hg'
        have hb' := hb.tren hΔ hρ; simp only [Ty.tren, Ty.dsubst1_tren, Tm.dsubst1_tren] at hb'
        exact .coePushout_refl hrr' (hA.tren hΔ.dshift hρ.dshift) (hB.tren hΔ.dshift hρ.dshift)
          (hC.tren hΔ.dshift hρ.dshift) hf' hg' hb'
    | _, _, _, _, _, _, _, .coePushout_inlP hA hB hC hf hg ha, _, _, _ => fun hΔ hρ => by
        simp only [Tm.tren, Tm.coe, Ty.tren, Ty.dsubst1_tren, Tm.dsubst1_tren]
        have hf' := hf.tren hΔ.dshift hρ.dshift; simp only [Ty.tren, ← Ty.tshift_tren] at hf'
        have hg' := hg.tren hΔ.dshift hρ.dshift; simp only [Ty.tren, ← Ty.tshift_tren] at hg'
        have ha' := ha.tren hΔ hρ; rw [Ty.dsubst1_tren] at ha'
        exact .coePushout_inlP (hA.tren hΔ.dshift hρ.dshift) (hB.tren hΔ.dshift hρ.dshift)
          (hC.tren hΔ.dshift hρ.dshift) hf' hg' ha'
    | _, _, _, _, _, _, _, .coePushout_inrP hA hB hC hf hg hb, _, _, _ => fun hΔ hρ => by
        simp only [Tm.tren, Tm.coe, Ty.tren, Ty.dsubst1_tren, Tm.dsubst1_tren]
        have hf' := hf.tren hΔ.dshift hρ.dshift; simp only [Ty.tren, ← Ty.tshift_tren] at hf'
        have hg' := hg.tren hΔ.dshift hρ.dshift; simp only [Ty.tren, ← Ty.tshift_tren] at hg'
        have hb' := hb.tren hΔ hρ; rw [Ty.dsubst1_tren] at hb'
        exact .coePushout_inrP (hA.tren hΔ.dshift hρ.dshift) (hB.tren hΔ.dshift hρ.dshift)
          (hC.tren hΔ.dshift hρ.dshift) hf' hg' hb'
    | _, _, _, _, _, _, _, .coePushout_glueP hA hB hC hf hg hc, _, _, _ => fun hΔ hρ => by
        rw [coePushoutGlueReduct_tren]
        simp only [Tm.tren, Ty.tren, Ty.dsubst1_tren, Tm.dsubst1_tren]
        have hf' := hf.tren hΔ.dshift hρ.dshift; simp only [Ty.tren, ← Ty.tshift_tren] at hf'
        have hg' := hg.tren hΔ.dshift hρ.dshift; simp only [Ty.tren, ← Ty.tshift_tren] at hg'
        have hc' := hc.tren hΔ hρ; rw [Ty.dsubst1_tren] at hc'
        exact .coePushout_glueP (hA.tren hΔ.dshift hρ.dshift) (hB.tren hΔ.dshift hρ.dshift)
          (hC.tren hΔ.dshift hρ.dshift) hf' hg' hc'
    | _, _, _, _, _, _, _, .coePushout_fhcom hA hB hC hf hg hv hc hcap, _, _, _ => fun hΔ hρ => by
        rw [coePushoutFhcomReduct_tren]
        simp only [Tm.tren, Ty.tren, Ty.dsubst1_tren, Tm.dsubst1_tren]
        have hf' := hf.tren hΔ.dshift hρ.dshift; simp only [Ty.tren, ← Ty.tshift_tren] at hf'
        have hg' := hg.tren hΔ.dshift hρ.dshift; simp only [Ty.tren, ← Ty.tshift_tren] at hg'
        have hv' := hv.tren (hΔ.dshift.faceCons _) hρ.dshift
        simp only [Ty.tren, ← Ty.dsubst_tren_comm, ← Tm.dsubst_tren_comm] at hv'
        have hc' := hc.tren hΔ hρ; simp only [Ty.tren, Ty.dsubst1_tren, Tm.dsubst1_tren] at hc'
        have hcap' := hcap.tren (hΔ.faceCons _) hρ; simp only [Tm.dsubst1_tren, Ty.tren, Ty.dsubst1_tren] at hcap'
        exact .coePushout_fhcom (hA.tren hΔ.dshift hρ.dshift) (hB.tren hΔ.dshift hρ.dshift)
          (hC.tren hΔ.dshift hρ.dshift) hf' hg' hv' hc' hcap'
    | _, _, _, _, _, _, _, .coePushout_cong hA hB hC hf hg hr hr' hb, _, _, _ => fun hΔ hρ => by
        simp only [Ty.tren, Ty.dsubst1_tren, Tm.dsubst1_tren]
        have hf' := hf.tren hΔ.dshift hρ.dshift; simp only [Ty.tren, ← Ty.tshift_tren] at hf'
        have hg' := hg.tren hΔ.dshift hρ.dshift; simp only [Ty.tren, ← Ty.tshift_tren] at hg'
        have hb' := hb.tren hΔ hρ; simp only [Ty.tren, Ty.dsubst1_tren, Tm.dsubst1_tren] at hb'
        exact .coePushout_cong (hA.tren hΔ.dshift hρ.dshift) (hB.tren hΔ.dshift hρ.dshift)
          (hC.tren hΔ.dshift hρ.dshift) hf' hg' hr hr' hb'
    | _, _, _, _, _, _, _, .com_pushout hA hB hC hf hg hu hb hcap, _, _, _ => fun hΔ hρ => by
        rw [comPushoutReduct_tren]
        simp only [Tm.tren, Ty.tren, Ty.dsubst1_tren, Tm.dsubst1_tren]
        have hf' := hf.tren hΔ.dshift hρ.dshift; simp only [Ty.tren, ← Ty.tshift_tren] at hf'
        have hg' := hg.tren hΔ.dshift hρ.dshift; simp only [Ty.tren, ← Ty.tshift_tren] at hg'
        have hu' := hu.tren (hΔ.dshift.faceCons _) hρ.dshift
        have hb' := hb.tren hΔ hρ; simp only [Ty.tren, Ty.dsubst1_tren, Tm.dsubst1_tren] at hb'
        have hcap' := hcap.tren (hΔ.faceCons _) hρ; simp only [Tm.dsubst1_tren, Ty.tren, Ty.dsubst1_tren] at hcap'
        exact .com_pushout (hA.tren hΔ.dshift hρ.dshift) (hB.tren hΔ.dshift hρ.dshift)
          (hC.tren hΔ.dshift hρ.dshift) hf' hg' hu' hb' hcap'
    | _, _, _, _, _, _, _, .lift_cPushout ha hb hc hf hg, _, _, _ => fun hΔ hρ => by
        have hf' := hf.tren hΔ hρ; rw [Ty.tren, ← Ty.tshift_tren] at hf'
        have hg' := hg.tren hΔ hρ; rw [Ty.tren, ← Ty.tshift_tren] at hg'
        exact .lift_cPushout (ha.tren hΔ hρ) (hb.tren hΔ hρ) (hc.tren hΔ hρ) hf' hg'
    | _, _, _, _, _, _, _, .cPushout_cong ha hb hc hf hg, _, _, _ => fun hΔ hρ => by
        have hf' := hf.tren hΔ hρ; rw [Ty.tren, ← Ty.tshift_tren] at hf'
        have hg' := hg.tren hΔ hρ; rw [Ty.tren, ← Ty.tshift_tren] at hg'
        exact .cPushout_cong (ha.tren hΔ hρ) (hb.tren hΔ hρ) (hc.tren hΔ hρ) hf' hg'
end

theorem TyWf.tshift {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n}
    (hΓ : CtxWf S Φ Γ) (hA : TyWf S Φ Γ A) (hB : TyWf S Φ Γ B) :
    TyWf S Φ (.snoc Γ A) B.tshift :=
  hB.tren (.snoc hΓ hA) (RenValid.shift Γ A)

theorem HasType.tshift {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n} {t : Tm d n}
    (hΓ : CtxWf S Φ Γ) (hA : TyWf S Φ Γ A) (ht : HasType S Φ Γ t B) :
    HasType S Φ (.snoc Γ A) t.tshift B.tshift :=
  ht.tren (.snoc hΓ hA) (RenValid.shift Γ A)

theorem TyEq.tshift {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B B' : Ty d n}
    (hΓ : CtxWf S Φ Γ) (hA : TyWf S Φ Γ A) (hB : TyEq S Φ Γ B B') :
    TyEq S Φ (.snoc Γ A) B.tshift B'.tshift :=
  hB.tren (.snoc hΓ hA) (RenValid.shift Γ A)

theorem TmEq.tshift {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n} {t u : Tm d n}
    (hΓ : CtxWf S Φ Γ) (hA : TyWf S Φ Γ A) (h : TmEq S Φ Γ t u B) :
    TmEq S Φ (.snoc Γ A) t.tshift u.tshift B.tshift :=
  h.tren (.snoc hΓ hA) (RenValid.shift Γ A)

theorem TyWf.closedShift {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty 0 0}
    (hΓ : CtxWf S Φ Γ) (hA : TyWf S [] .nil A) : TyWf S Φ Γ A.closedShift := by
  have h1 : TyWf S [] (Ctx.nil (d := d)) (A.dsubst DSub.closed) := hA.dsubst DSub.closed
  have h2 : TyWf S Φ (Ctx.nil (d := d)) (A.dsubst DSub.closed) := h1.faceCut (FaceEntails.empty Φ)
  exact h2.tren hΓ (fun x => Fin.elim0 x)

theorem HasType.closedShift {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t : Tm 0 0} {A : Ty 0 0}
    (hΓ : CtxWf S Φ Γ) (ht : HasType S [] .nil t A) : HasType S Φ Γ t.closedShift A.closedShift := by
  have h1 : HasType S [] (Ctx.nil (d := d)) (t.dsubst DSub.closed) (A.dsubst DSub.closed) :=
    ht.dsubst DSub.closed
  have h2 : HasType S Φ (Ctx.nil (d := d)) (t.dsubst DSub.closed) (A.dsubst DSub.closed) :=
    h1.faceCut (FaceEntails.empty Φ)
  exact h2.tren hΓ (fun x => Fin.elim0 x)

theorem TyEq.closedShift {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B : Ty 0 0}
    (hΓ : CtxWf S Φ Γ) (hAB : TyEq S [] .nil A B) : TyEq S Φ Γ A.closedShift B.closedShift := by
  have h1 : TyEq S [] (Ctx.nil (d := d)) (A.dsubst DSub.closed) (B.dsubst DSub.closed) :=
    hAB.dsubst DSub.closed
  have h2 : TyEq S Φ (Ctx.nil (d := d)) (A.dsubst DSub.closed) (B.dsubst DSub.closed) :=
    h1.faceCut (FaceEntails.empty Φ)
  exact h2.tren hΓ (fun x => Fin.elim0 x)

end Feijoa.Rules
