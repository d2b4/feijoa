module

public import Feijoa.Rules.Stability.DSubst
public import Feijoa.Rules.Stability.TRen

@[expose] public section

namespace Feijoa.Rules

open Feijoa.Syntax

/-! ## 6. Parallel Term Substitution Stability (`tsubst`, `tsubst1`, `tsubst2`) -/

/-- A parallel term substitution `γ : Δ → Γ` maps every variable in `Γ` to a well-typed term in `Δ`. -/
def SubValid (S : Sig) {d m n : Nat} (Φ : FaceCtx d) (Δ : Ctx d m) (Γ : Ctx d n) (γ : TSub d m n) : Prop :=
  ∀ x : Fin n, HasType S Φ Δ (γ x) ((Γ.lookup x).tsubst γ)

theorem SubValid.faceCut {S : Sig} {d m n : Nat} {Φ Ψ : FaceCtx d}
    {Δ : Ctx d m} {Γ : Ctx d n} {γ : TSub d m n}
    (hγ : SubValid S Φ Δ Γ γ) (hΨ : FaceEntails Ψ Φ) : SubValid S Ψ Δ Γ γ :=
  fun x => (hγ x).faceCut hΨ

theorem SubValid.faceCons {S : Sig} {d m n : Nat} {Φ : FaceCtx d}
    {Δ : Ctx d m} {Γ : Ctx d n} {γ : TSub d m n} (φ : Cof d)
    (hγ : SubValid S Φ Δ Γ γ) : SubValid S (φ :: Φ) Δ Γ γ :=
  hγ.faceCut (FaceEntails.tail Φ φ)

theorem SubValid.lift {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m} {Γ : Ctx d n}
    {γ : TSub d m n}
    (hΔ : CtxWf S Φ Δ) (hγ : SubValid S Φ Δ Γ γ) (A : Ty d n) (hAγ : TyWf S Φ Δ (A.tsubst γ)) :
    SubValid S Φ (.snoc Δ (A.tsubst γ)) (.snoc Γ A) (TSub.lift γ) := by
  intro x
  refine Fin.cases ?_ (fun j => ?_) x
  · simp only [Ctx.lookup_zero, TSub.lift, Fin.cases_zero, ← Ty.tshift_tsubst]
    exact HasType.var (.snoc hΔ hAγ) 0
  · simp only [Ctx.lookup_succ, TSub.lift, Fin.cases_succ, ← Ty.tshift_tsubst]
    exact (hγ j).tshift hΔ hAγ

theorem SubValid.dshift {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m} {Γ : Ctx d n}
    {γ : TSub d m n} (hγ : SubValid S Φ Δ Γ γ) :
    SubValid S Φ.dshift Δ.dshift Γ.dshift (TSub.dshift γ) := by
  intro x
  simp only [Ctx.dshift, Ctx.lookup_dsubst, TSub.dshift, ← Ty.tsubst_dsubst_comm]
  exact (hγ x).dsubst DSub.shift

private theorem tsubst_appVarSub_inlP {d m n : Nat} (γ : TSub d m n) (f : Tm d n)
    (M : Ty d (n + 1)) :
    (Ty.tsubst (TSub.appVarSub f) (Ty.tsubst TSub.inlPSub M)).tsubst (TSub.lift γ) =
    Ty.tsubst (TSub.appVarSub (f.tsubst γ)) (Ty.tsubst TSub.inlPSub (M.tsubst (TSub.lift γ))) := by
  rw [Ty.tsubst_comp, ← TSub.appVarSub_lift, ← Ty.tsubst_comp]
  congr 1
  rw [Ty.tsubst_comp, ← TSub.inlPSub_lift, ← Ty.tsubst_comp]

private theorem tsubst_appVarSub_inrP {d m n : Nat} (γ : TSub d m n) (g : Tm d n)
    (M : Ty d (n + 1)) :
    (Ty.tsubst (TSub.appVarSub g) (Ty.tsubst TSub.inrPSub M)).tsubst (TSub.lift γ) =
    Ty.tsubst (TSub.appVarSub (g.tsubst γ)) (Ty.tsubst TSub.inrPSub (M.tsubst (TSub.lift γ))) := by
  rw [Ty.tsubst_comp, ← TSub.appVarSub_lift, ← Ty.tsubst_comp]
  congr 1
  rw [Ty.tsubst_comp, ← TSub.inrPSub_lift, ← Ty.tsubst_comp]

theorem SubValid.single {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {u : Tm d n}
    (hΓ : CtxWf S Φ Γ) (hu : HasType S Φ Γ u A) :
    SubValid S Φ Γ (.snoc Γ A) (TSub.single u) := by
  intro x
  refine Fin.cases ?_ (fun j => ?_) x
  · change HasType S Φ Γ u (A.tshift.tsubst1 u)
    rw [Ty.tsubst1_tshift]
    exact hu
  · change HasType S Φ Γ (.var j) ((Γ.lookup j).tshift.tsubst1 u)
    rw [Ty.tsubst1_tshift]
    exact HasType.var hΓ j

theorem SubValid.pair2 {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {B : Ty d (n + 1)} {u1 u0 : Tm d n}
    (hΓ : CtxWf S Φ Γ) (h1 : HasType S Φ Γ u1 A) (h0 : HasType S Φ Γ u0 (B.tsubst1 u1)) :
    SubValid S Φ Γ (.snoc (.snoc Γ A) B) (TSub.pair2 u1 u0) := by
  intro x
  refine Fin.cases ?_ (fun y => ?_) x
  · change HasType S Φ Γ u0 (B.tshift.tsubst (TSub.pair2 u1 u0))
    rw [Ty.tshift, Ty.tsubst_tren]
    have hsub : (fun z : Fin (n + 1) => TSub.pair2 u1 u0 (TRen.shift z)) = TSub.single u1 := by
      funext z; refine Fin.cases rfl (fun _ => rfl) z
    rw [hsub]
    exact h0
  · refine Fin.cases ?_ (fun j => ?_) y
    · change HasType S Φ Γ u1 (A.tshift.tshift.tsubst (TSub.pair2 u1 u0))
      rw [Ty.tshift, Ty.tshift, Ty.tren_comp, Ty.tsubst_tren]
      have hsub : (fun z : Fin n => TSub.pair2 u1 u0 (TRen.comp TRen.shift TRen.shift z)) = TSub.id := by
        funext z; rfl
      rw [hsub, Ty.tsubst_id]
      exact h1
    · change HasType S Φ Γ (.var j) ((Γ.lookup j).tshift.tshift.tsubst (TSub.pair2 u1 u0))
      rw [Ty.tshift, Ty.tshift, Ty.tren_comp, Ty.tsubst_tren]
      have hsub : (fun z : Fin n => TSub.pair2 u1 u0 (TRen.comp TRen.shift TRen.shift z)) = TSub.id := by
        funext z; rfl
      rw [hsub, Ty.tsubst_id]
      exact HasType.var hΓ j

theorem SubValid.pair3 {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {B : Ty d (n + 1)} {C : Ty d (n + 2)} {u2 u1 u0 : Tm d n}
    (hΓ : CtxWf S Φ Γ) (h2 : HasType S Φ Γ u2 A)
    (h1 : HasType S Φ Γ u1 (B.tsubst1 u2))
    (h0 : HasType S Φ Γ u0 (C.tsubst2 u2 u1)) :
    SubValid S Φ Γ (.snoc (.snoc (.snoc Γ A) B) C) (TSub.pair3 u2 u1 u0) := by
  intro x
  refine Fin.cases ?_ (fun y => ?_) x
  · change HasType S Φ Γ u0 (C.tshift.tsubst (TSub.pair3 u2 u1 u0))
    rw [Ty.tshift, Ty.tsubst_tren]
    have hsub : (fun z : Fin (n + 2) => TSub.pair3 u2 u1 u0 (TRen.shift z)) = TSub.pair2 u2 u1 := by
      funext z; refine Fin.cases rfl (fun w => Fin.cases rfl (fun _ => rfl) w) z
    rw [hsub]; exact h0
  · refine Fin.cases ?_ (fun z => ?_) y
    · change HasType S Φ Γ u1 (B.tshift.tshift.tsubst (TSub.pair3 u2 u1 u0))
      rw [Ty.tshift, Ty.tshift, Ty.tren_comp, Ty.tsubst_tren]
      have hsub : (fun w : Fin (n + 1) => TSub.pair3 u2 u1 u0 (TRen.comp TRen.shift TRen.shift w)) = TSub.single u2 := by
        funext w; refine Fin.cases rfl (fun _ => rfl) w
      rw [hsub]; exact h1
    · refine Fin.cases ?_ (fun j => ?_) z
      · change HasType S Φ Γ u2 (A.tshift.tshift.tshift.tsubst (TSub.pair3 u2 u1 u0))
        rw [Ty.tshift, Ty.tshift, Ty.tshift, Ty.tren_comp, Ty.tren_comp, Ty.tsubst_tren]
        have hsub : (fun w : Fin n => TSub.pair3 u2 u1 u0 (TRen.comp (TRen.comp TRen.shift TRen.shift) TRen.shift w)) = TSub.id := by
          funext w; rfl
        rw [hsub, Ty.tsubst_id]; exact h2
      · change HasType S Φ Γ (.var j) ((Γ.lookup j).tshift.tshift.tshift.tsubst (TSub.pair3 u2 u1 u0))
        rw [Ty.tshift, Ty.tshift, Ty.tshift, Ty.tren_comp, Ty.tren_comp, Ty.tsubst_tren]
        have hsub : (fun w : Fin n => TSub.pair3 u2 u1 u0 (TRen.comp (TRen.comp TRen.shift TRen.shift) TRen.shift w)) = TSub.id := by
          funext w; rfl
        rw [hsub, Ty.tsubst_id]; exact HasType.var hΓ j

private theorem tsubst_mk_com {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (γ : TSub d m n) {A : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hA : TyWf S Φ.dshift Δ.dshift (A.tsubst γ.dshift))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) (A.tsubst γ.dshift))
    (hb : HasType S Φ Δ (b.tsubst γ) ((A.dsubst1 r).tsubst γ))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tsubst γ) (b.tsubst γ) ((A.dsubst1 r).tsubst γ)) :
    HasType S Φ Δ ((Tm.com A r r' φ t b).tsubst γ) ((A.dsubst1 r').tsubst γ) := by
  rw [Ty.dsubst1_tsubst]; rw [Ty.dsubst1_tsubst] at hb; rw [Tm.dsubst1_tsubst, Ty.dsubst1_tsubst] at hcap
  exact .com hA ht hb hcap

private theorem tsubst_mk_fhcom {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (γ : TSub d m n) {A : Ty d n} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hd : A.hasFhcom = true) (hA : TyWf S Φ Δ (A.tsubst γ))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) (A.dshift.tsubst γ.dshift))
    (hb : HasType S Φ Δ (b.tsubst γ) (A.tsubst γ))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tsubst γ) (b.tsubst γ) (A.tsubst γ)) :
    HasType S Φ Δ ((Tm.fhcom A r r' φ t b).tsubst γ) (A.tsubst γ) := by
  have hd' : (A.tsubst γ).hasFhcom = true := by rw [Ty.hasFhcom_tsubst]; exact hd
  rw [← Ty.dshift_tsubst] at ht; rw [Tm.dsubst1_tsubst] at hcap
  exact .fhcom hd' hA ht hb hcap

private theorem tsubst_mk_com_refl {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (γ : TSub d m n) {A : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hrr' : CofEntails Φ (.ceq r r')) (hA : TyWf S Φ.dshift Δ.dshift (A.tsubst γ.dshift))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) (A.tsubst γ.dshift))
    (hb : HasType S Φ Δ (b.tsubst γ) ((A.dsubst1 r).tsubst γ))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tsubst γ) (b.tsubst γ) ((A.dsubst1 r).tsubst γ)) :
    TmEq S Φ Δ ((Tm.com A r r' φ t b).tsubst γ) (b.tsubst γ) ((A.dsubst1 r').tsubst γ) := by
  rw [Ty.dsubst1_tsubst]; rw [Ty.dsubst1_tsubst] at hb; rw [Tm.dsubst1_tsubst, Ty.dsubst1_tsubst] at hcap
  exact .com_refl hrr' hA ht hb hcap

private theorem tsubst_mk_com_face {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (γ : TSub d m n) {A : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hφ : CofEntails Φ φ) (hA : TyWf S Φ.dshift Δ.dshift (A.tsubst γ.dshift))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) (A.tsubst γ.dshift))
    (hb : HasType S Φ Δ (b.tsubst γ) ((A.dsubst1 r).tsubst γ))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tsubst γ) (b.tsubst γ) ((A.dsubst1 r).tsubst γ)) :
    TmEq S Φ Δ ((Tm.com A r r' φ t b).tsubst γ) ((t.dsubst1 r').tsubst γ) ((A.dsubst1 r').tsubst γ) := by
  rw [Tm.dsubst1_tsubst, Ty.dsubst1_tsubst]; rw [Ty.dsubst1_tsubst] at hb; rw [Tm.dsubst1_tsubst, Ty.dsubst1_tsubst] at hcap
  exact .com_face hφ hA ht hb hcap

private theorem tsubst_mk_com_fhcom {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (γ : TSub d m n) {A : Ty d n} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hd : A.isDiscreteHead = true) (hA : TyWf S Φ Δ (A.tsubst γ))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) (A.dshift.tsubst γ.dshift))
    (hb : HasType S Φ Δ (b.tsubst γ) (A.tsubst γ))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tsubst γ) (b.tsubst γ) (A.tsubst γ)) :
    TmEq S Φ Δ ((Tm.com A.dshift r r' φ t b).tsubst γ) ((Tm.fhcom A r r' φ t b).tsubst γ) (A.tsubst γ) := by
  simp only [Tm.tsubst, ← Ty.dshift_tsubst]
  have hd' : (A.tsubst γ).isDiscreteHead = true := by rw [Ty.isDiscreteHead_tsubst]; exact hd
  rw [← Ty.dshift_tsubst] at ht; rw [Tm.dsubst1_tsubst] at hcap
  exact .com_fhcom hd' hA ht hb hcap

private theorem tsubst_mk_fhcom_refl {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (γ : TSub d m n) {A : Ty d n} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hd : A.hasFhcom = true) (hrr' : CofEntails Φ (.ceq r r')) (hA : TyWf S Φ Δ (A.tsubst γ))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) (A.dshift.tsubst γ.dshift))
    (hb : HasType S Φ Δ (b.tsubst γ) (A.tsubst γ))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tsubst γ) (b.tsubst γ) (A.tsubst γ)) :
    TmEq S Φ Δ ((Tm.fhcom A r r' φ t b).tsubst γ) (b.tsubst γ) (A.tsubst γ) := by
  have hd' : (A.tsubst γ).hasFhcom = true := by rw [Ty.hasFhcom_tsubst]; exact hd
  rw [← Ty.dshift_tsubst] at ht; rw [Tm.dsubst1_tsubst] at hcap
  exact .fhcom_refl hd' hrr' hA ht hb hcap

private theorem tsubst_mk_fhcom_face {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (γ : TSub d m n) {A : Ty d n} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hd : A.hasFhcom = true) (hφ : CofEntails Φ φ) (hA : TyWf S Φ Δ (A.tsubst γ))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) (A.dshift.tsubst γ.dshift))
    (hb : HasType S Φ Δ (b.tsubst γ) (A.tsubst γ))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tsubst γ) (b.tsubst γ) (A.tsubst γ)) :
    TmEq S Φ Δ ((Tm.fhcom A r r' φ t b).tsubst γ) ((t.dsubst1 r').tsubst γ) (A.tsubst γ) := by
  rw [Tm.dsubst1_tsubst]
  have hd' : (A.tsubst γ).hasFhcom = true := by rw [Ty.hasFhcom_tsubst]; exact hd
  rw [← Ty.dshift_tsubst] at ht; rw [Tm.dsubst1_tsubst] at hcap
  exact .fhcom_face hd' hφ hA ht hb hcap

private theorem tsubst_mk_com_cong {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (γ : TSub d m n) {A A' : Ty (d + 1) n} {r1 r2 r1' r2' : Dim d} {φ1 φ2 : Cof d}
    {t1 t2 : Tm (d + 1) n} {b1 b2 : Tm d n}
    (hA : TyEq S Φ.dshift Δ.dshift (A.tsubst γ.dshift) (A'.tsubst γ.dshift))
    (hr : CofEntails Φ (.ceq r1 r2)) (hr' : CofEntails Φ (.ceq r1' r2')) (hφ : CofEq Φ φ1 φ2)
    (ht : TmEq S (φ1.dshift :: Φ.dshift) Δ.dshift (t1.tsubst γ.dshift) (t2.tsubst γ.dshift) (A.tsubst γ.dshift))
    (hb : TmEq S Φ Δ (b1.tsubst γ) (b2.tsubst γ) ((A.dsubst1 r1).tsubst γ))
    (hcap : TmEq S (φ1 :: Φ) Δ ((t1.dsubst1 r1).tsubst γ) (b1.tsubst γ) ((A.dsubst1 r1).tsubst γ)) :
    TmEq S Φ Δ ((Tm.com A r1 r1' φ1 t1 b1).tsubst γ) ((Tm.com A' r2 r2' φ2 t2 b2).tsubst γ)
      ((A.dsubst1 r1').tsubst γ) := by
  rw [Ty.dsubst1_tsubst]; rw [Ty.dsubst1_tsubst] at hb; rw [Tm.dsubst1_tsubst, Ty.dsubst1_tsubst] at hcap
  exact .com_cong hA hr hr' hφ ht hb hcap

private theorem tsubst_mk_fhcom_cong {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (γ : TSub d m n) {A A' : Ty d n} {r1 r2 r1' r2' : Dim d} {φ1 φ2 : Cof d}
    {t1 t2 : Tm (d + 1) n} {b1 b2 : Tm d n}
    (hd1 : A.hasFhcom = true) (hd2 : A'.hasFhcom = true)
    (hA : TyEq S Φ Δ (A.tsubst γ) (A'.tsubst γ))
    (hr : CofEntails Φ (.ceq r1 r2)) (hr' : CofEntails Φ (.ceq r1' r2')) (hφ : CofEq Φ φ1 φ2)
    (ht : TmEq S (φ1.dshift :: Φ.dshift) Δ.dshift (t1.tsubst γ.dshift) (t2.tsubst γ.dshift) (A.dshift.tsubst γ.dshift))
    (hb : TmEq S Φ Δ (b1.tsubst γ) (b2.tsubst γ) (A.tsubst γ))
    (hcap : TmEq S (φ1 :: Φ) Δ ((t1.dsubst1 r1).tsubst γ) (b1.tsubst γ) (A.tsubst γ)) :
    TmEq S Φ Δ ((Tm.fhcom A r1 r1' φ1 t1 b1).tsubst γ) ((Tm.fhcom A' r2 r2' φ2 t2 b2).tsubst γ) (A.tsubst γ) := by
  have hd1' : (A.tsubst γ).hasFhcom = true := by rw [Ty.hasFhcom_tsubst]; exact hd1
  have hd2' : (A'.tsubst γ).hasFhcom = true := by rw [Ty.hasFhcom_tsubst]; exact hd2
  rw [← Ty.dshift_tsubst] at ht; rw [Tm.dsubst1_tsubst] at hcap
  exact .fhcom_cong hd1' hd2' hA hr hr' hφ ht hb hcap

private theorem tsubst_mk_com_pi {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (γ : TSub d m n) {A : Ty (d + 1) n} {B : Ty (d + 1) (n + 1)}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hA : TyWf S Φ.dshift Δ.dshift (A.tsubst γ.dshift))
    (hB : TyWf S Φ.dshift (.snoc Δ.dshift (A.tsubst γ.dshift)) (B.tsubst (TSub.lift γ.dshift)))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) ((Ty.pi A B).tsubst γ.dshift))
    (hb : HasType S Φ Δ (b.tsubst γ) ((Ty.pi (A.dsubst1 r) (B.dsubst1 r)).tsubst γ))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tsubst γ) (b.tsubst γ) ((Ty.pi (A.dsubst1 r) (B.dsubst1 r)).tsubst γ)) :
    TmEq S Φ Δ ((Tm.com (.pi A B) r r' φ t b).tsubst γ) ((comPiReduct A B r r' φ t b).tsubst γ)
      ((Ty.pi (A.dsubst1 r') (B.dsubst1 r')).tsubst γ) := by
  rw [comPiReduct_tsubst]
  simp only [Tm.tsubst, Ty.tsubst, Ty.dsubst1_tsubst, tsub_dshift_lift]
  simp only [Ty.tsubst, Ty.dsubst1_tsubst, tsub_dshift_lift] at hb
  simp only [Tm.dsubst1_tsubst, Ty.tsubst, Ty.dsubst1_tsubst, tsub_dshift_lift] at hcap
  exact .com_pi hA hB ht hb hcap

private theorem tsubst_mk_com_sigma {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (γ : TSub d m n) {A : Ty (d + 1) n} {B : Ty (d + 1) (n + 1)}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hA : TyWf S Φ.dshift Δ.dshift (A.tsubst γ.dshift))
    (hB : TyWf S Φ.dshift (.snoc Δ.dshift (A.tsubst γ.dshift)) (B.tsubst (TSub.lift γ.dshift)))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) ((Ty.sigma A B).tsubst γ.dshift))
    (hb : HasType S Φ Δ (b.tsubst γ) ((Ty.sigma (A.dsubst1 r) (B.dsubst1 r)).tsubst γ))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tsubst γ) (b.tsubst γ) ((Ty.sigma (A.dsubst1 r) (B.dsubst1 r)).tsubst γ)) :
    TmEq S Φ Δ ((Tm.com (.sigma A B) r r' φ t b).tsubst γ) ((comSigmaReduct A B r r' φ t b).tsubst γ)
      ((Ty.sigma (A.dsubst1 r') (B.dsubst1 r')).tsubst γ) := by
  rw [comSigmaReduct_tsubst]
  simp only [Tm.tsubst, Ty.tsubst, Ty.dsubst1_tsubst, tsub_dshift_lift]
  simp only [Ty.tsubst, Ty.dsubst1_tsubst, tsub_dshift_lift] at hb
  simp only [Tm.dsubst1_tsubst, Ty.tsubst, Ty.dsubst1_tsubst, tsub_dshift_lift] at hcap
  exact .com_sigma hA hB ht hb hcap

private theorem tsubst_mk_com_pathP {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (γ : TSub d m n) {A : Ty (d + 2) n} {a0 a1 : Tm (d + 1) n}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hA : TyWf S Φ.dshift.dshift Δ.dshift.dshift (A.tsubst γ.dshift.dshift))
    (ha0 : HasType S Φ.dshift Δ.dshift (a0.tsubst γ.dshift) ((A.dsubst1 .zero).tsubst γ.dshift))
    (ha1 : HasType S Φ.dshift Δ.dshift (a1.tsubst γ.dshift) ((A.dsubst1 .one).tsubst γ.dshift))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) ((Ty.pathP A a0 a1).tsubst γ.dshift))
    (hb : HasType S Φ Δ (b.tsubst γ) (((Ty.pathP A a0 a1).dsubst1 r).tsubst γ))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tsubst γ) (b.tsubst γ) (((Ty.pathP A a0 a1).dsubst1 r).tsubst γ)) :
    TmEq S Φ Δ ((Tm.com (.pathP A a0 a1) r r' φ t b).tsubst γ) ((comPathPReduct A a0 a1 r r' φ t b).tsubst γ)
      (((Ty.pathP A a0 a1).dsubst1 r').tsubst γ) := by
  rw [comPathPReduct_tsubst, Ty.dsubst1_tsubst]
  rw [Ty.dsubst1_tsubst] at ha0 ha1 hb
  rw [Tm.dsubst1_tsubst, Ty.dsubst1_tsubst] at hcap
  exact .com_pathP hA ha0 ha1 ht hb hcap

private theorem tsubst_mk_com_sum_inl {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (γ : TSub d m n) {A B : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d}
    {t t0 : Tm (d + 1) n} {b b0 : Tm d n}
    (hA : TyWf S Φ.dshift Δ.dshift (A.tsubst γ.dshift))
    (hB : TyWf S Φ.dshift Δ.dshift (B.tsubst γ.dshift))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) ((Ty.sum A B).tsubst γ.dshift))
    (ht0 : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t0.tsubst γ.dshift) (A.tsubst γ.dshift))
    (hteq : TmEq S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) ((Tm.inl t0).tsubst γ.dshift) ((Ty.sum A B).tsubst γ.dshift))
    (hb : HasType S Φ Δ (b.tsubst γ) ((Ty.sum (A.dsubst1 r) (B.dsubst1 r)).tsubst γ))
    (hb0 : HasType S Φ Δ (b0.tsubst γ) ((A.dsubst1 r).tsubst γ))
    (hbeq : TmEq S Φ Δ (b.tsubst γ) ((Tm.inl b0).tsubst γ) ((Ty.sum (A.dsubst1 r) (B.dsubst1 r)).tsubst γ))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tsubst γ) (b.tsubst γ) ((Ty.sum (A.dsubst1 r) (B.dsubst1 r)).tsubst γ))
    (hcap0 : TmEq S (φ :: Φ) Δ ((t0.dsubst1 r).tsubst γ) (b0.tsubst γ) ((A.dsubst1 r).tsubst γ)) :
    TmEq S Φ Δ ((Tm.com (.sum A B) r r' φ t b).tsubst γ) ((Tm.inl (.com A r r' φ t0 b0)).tsubst γ)
      ((Ty.sum (A.dsubst1 r') (B.dsubst1 r')).tsubst γ) := by
  simp only [Tm.tsubst, Ty.tsubst, Ty.dsubst1_tsubst]
  simp only [Ty.tsubst, Ty.dsubst1_tsubst] at hb hbeq
  rw [Ty.dsubst1_tsubst] at hb0
  simp only [Tm.dsubst1_tsubst, Ty.tsubst, Ty.dsubst1_tsubst] at hcap
  rw [Tm.dsubst1_tsubst, Ty.dsubst1_tsubst] at hcap0
  exact .com_sum_inl hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0

private theorem tsubst_mk_com_sum_inr {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (γ : TSub d m n) {A B : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d}
    {t t0 : Tm (d + 1) n} {b b0 : Tm d n}
    (hA : TyWf S Φ.dshift Δ.dshift (A.tsubst γ.dshift))
    (hB : TyWf S Φ.dshift Δ.dshift (B.tsubst γ.dshift))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) ((Ty.sum A B).tsubst γ.dshift))
    (ht0 : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t0.tsubst γ.dshift) (B.tsubst γ.dshift))
    (hteq : TmEq S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) ((Tm.inr t0).tsubst γ.dshift) ((Ty.sum A B).tsubst γ.dshift))
    (hb : HasType S Φ Δ (b.tsubst γ) ((Ty.sum (A.dsubst1 r) (B.dsubst1 r)).tsubst γ))
    (hb0 : HasType S Φ Δ (b0.tsubst γ) ((B.dsubst1 r).tsubst γ))
    (hbeq : TmEq S Φ Δ (b.tsubst γ) ((Tm.inr b0).tsubst γ) ((Ty.sum (A.dsubst1 r) (B.dsubst1 r)).tsubst γ))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tsubst γ) (b.tsubst γ) ((Ty.sum (A.dsubst1 r) (B.dsubst1 r)).tsubst γ))
    (hcap0 : TmEq S (φ :: Φ) Δ ((t0.dsubst1 r).tsubst γ) (b0.tsubst γ) ((B.dsubst1 r).tsubst γ)) :
    TmEq S Φ Δ ((Tm.com (.sum A B) r r' φ t b).tsubst γ) ((Tm.inr (.com B r r' φ t0 b0)).tsubst γ)
      ((Ty.sum (A.dsubst1 r') (B.dsubst1 r')).tsubst γ) := by
  simp only [Tm.tsubst, Ty.tsubst, Ty.dsubst1_tsubst]
  simp only [Ty.tsubst, Ty.dsubst1_tsubst] at hb hbeq
  rw [Ty.dsubst1_tsubst] at hb0
  simp only [Tm.dsubst1_tsubst, Ty.tsubst, Ty.dsubst1_tsubst] at hcap
  rw [Tm.dsubst1_tsubst, Ty.dsubst1_tsubst] at hcap0
  exact .com_sum_inr hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0

private theorem tsubst_mk_fhcom_inl {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (γ : TSub d m n) {A B : Ty d n} {r r' : Dim d} {φ : Cof d}
    {t t0 : Tm (d + 1) n} {b b0 : Tm d n}
    (hA : TyWf S Φ Δ (A.tsubst γ)) (hB : TyWf S Φ Δ (B.tsubst γ))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) ((Ty.sum A B).dshift.tsubst γ.dshift))
    (ht0 : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t0.tsubst γ.dshift) (A.dshift.tsubst γ.dshift))
    (hteq : TmEq S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) ((Tm.inl t0).tsubst γ.dshift) ((Ty.sum A B).dshift.tsubst γ.dshift))
    (hb : HasType S Φ Δ (b.tsubst γ) ((Ty.sum A B).tsubst γ))
    (hb0 : HasType S Φ Δ (b0.tsubst γ) (A.tsubst γ))
    (hbeq : TmEq S Φ Δ (b.tsubst γ) ((Tm.inl b0).tsubst γ) ((Ty.sum A B).tsubst γ))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tsubst γ) (b.tsubst γ) ((Ty.sum A B).tsubst γ))
    (hcap0 : TmEq S (φ :: Φ) Δ ((t0.dsubst1 r).tsubst γ) (b0.tsubst γ) (A.tsubst γ)) :
    TmEq S Φ Δ ((Tm.fhcom (.sum A B) r r' φ t b).tsubst γ) ((Tm.inl (.com A.dshift r r' φ t0 b0)).tsubst γ)
      ((Ty.sum A B).tsubst γ) := by
  simp only [Tm.tsubst, Ty.tsubst, ← Ty.dshift_tsubst]
  rw [← Ty.dshift_tsubst] at ht ht0 hteq
  rw [Tm.dsubst1_tsubst] at hcap hcap0
  exact .fhcom_inl hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0

private theorem tsubst_mk_fhcom_inr {S : Sig} {d m n : Nat} {Φ : FaceCtx d} {Δ : Ctx d m}
    (γ : TSub d m n) {A B : Ty d n} {r r' : Dim d} {φ : Cof d}
    {t t0 : Tm (d + 1) n} {b b0 : Tm d n}
    (hA : TyWf S Φ Δ (A.tsubst γ)) (hB : TyWf S Φ Δ (B.tsubst γ))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) ((Ty.sum A B).dshift.tsubst γ.dshift))
    (ht0 : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t0.tsubst γ.dshift) (B.dshift.tsubst γ.dshift))
    (hteq : TmEq S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) ((Tm.inr t0).tsubst γ.dshift) ((Ty.sum A B).dshift.tsubst γ.dshift))
    (hb : HasType S Φ Δ (b.tsubst γ) ((Ty.sum A B).tsubst γ))
    (hb0 : HasType S Φ Δ (b0.tsubst γ) (B.tsubst γ))
    (hbeq : TmEq S Φ Δ (b.tsubst γ) ((Tm.inr b0).tsubst γ) ((Ty.sum A B).tsubst γ))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tsubst γ) (b.tsubst γ) ((Ty.sum A B).tsubst γ))
    (hcap0 : TmEq S (φ :: Φ) Δ ((t0.dsubst1 r).tsubst γ) (b0.tsubst γ) (B.tsubst γ)) :
    TmEq S Φ Δ ((Tm.fhcom (.sum A B) r r' φ t b).tsubst γ) ((Tm.inr (.com B.dshift r r' φ t0 b0)).tsubst γ)
      ((Ty.sum A B).tsubst γ) := by
  simp only [Tm.tsubst, Ty.tsubst, ← Ty.dshift_tsubst]
  rw [← Ty.dshift_tsubst] at ht ht0 hteq
  rw [Tm.dsubst1_tsubst] at hcap hcap0
  exact .fhcom_inr hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0

private theorem tsubst_mk_com_glue {S : Sig} {d m n : Nat} (γ : TSub d m n)
    {Φ : FaceCtx d} {Δ : Ctx d m}
    {α : Cof (d + 1)} {T B : Ty (d + 1) n} {e : Tm (d + 1) n}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hT : TyWf S (α :: Φ.dshift) Δ.dshift (T.tsubst γ.dshift))
    (hB : TyWf S Φ.dshift Δ.dshift (B.tsubst γ.dshift))
    (he : HasType S (α :: Φ.dshift) Δ.dshift (e.tsubst γ.dshift) ((equivTy T B).tsubst γ.dshift))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) ((Ty.glue α T e B).tsubst γ.dshift))
    (hb : HasType S Φ Δ (b.tsubst γ) (((Ty.glue α T e B).dsubst1 r).tsubst γ))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tsubst γ) (b.tsubst γ) (((Ty.glue α T e B).dsubst1 r).tsubst γ)) :
    TmEq S Φ Δ
      ((Tm.com (.glue α T e B) r r' φ t b).tsubst γ)
      ((comGlueReduct α T e B r r' φ t b).tsubst γ)
      (((Ty.glue α T e B).dsubst1 r').tsubst γ) := by
  rw [Ty.dsubst1_tsubst, comGlueReduct_tsubst]
  rw [equivTy_tsubst] at he
  rw [Ty.dsubst1_tsubst] at hb
  rw [Tm.dsubst1_tsubst, Ty.dsubst1_tsubst] at hcap
  exact .com_glue hT hB he ht hb hcap

private theorem tsubst_mk_com_u {S : Sig} {d m n : Nat} (γ : TSub d m n)
    {Φ : FaceCtx d} {Δ : Ctx d m} {l : Lvl}
    {r r' : Dim d} {α : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hΔ : CtxWf S Φ Δ)
    (ht : HasType S (α.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) (.u l))
    (hb : HasType S Φ Δ (b.tsubst γ) (.u l))
    (hcap : TmEq S (α :: Φ) Δ ((t.dsubst1 r).tsubst γ) (b.tsubst γ) (.u l)) :
    TmEq S Φ Δ
      ((Tm.com (.u l) r r' α t b).tsubst γ)
      ((comUReduct r r' α t b).tsubst γ)
      (.u l) := by
  rw [comUReduct_tsubst]
  rw [Tm.dsubst1_tsubst] at hcap
  exact .com_u hΔ ht hb hcap

private theorem tsubst_mk_com_list_nil {S : Sig} {d m n : Nat} (γ : TSub d m n)
    {Φ : FaceCtx d} {Δ : Ctx d m} {A : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d}
    {t : Tm (d + 1) n} {b : Tm d n}
    (hA : TyWf S Φ.dshift Δ.dshift (A.tsubst γ.dshift))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) (.list (A.tsubst γ.dshift)))
    (hteq : TmEq S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) .nil (.list (A.tsubst γ.dshift)))
    (hb : HasType S Φ Δ (b.tsubst γ) (.list ((A.dsubst1 r).tsubst γ)))
    (hbeq : TmEq S Φ Δ (b.tsubst γ) .nil (.list ((A.dsubst1 r).tsubst γ))) :
    TmEq S Φ Δ ((Tm.com (.list A) r r' φ t b).tsubst γ) .nil (.list ((A.dsubst1 r').tsubst γ)) := by
  rw [Ty.dsubst1_tsubst]; rw [Ty.dsubst1_tsubst] at hb hbeq
  exact .com_list_nil hA ht hteq hb hbeq

private theorem tsubst_mk_com_list_cons {S : Sig} {d m n : Nat} (γ : TSub d m n)
    {Φ : FaceCtx d} {Δ : Ctx d m} {A : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d}
    {t th tt : Tm (d + 1) n} {b bh bt : Tm d n}
    (hA : TyWf S Φ.dshift Δ.dshift (A.tsubst γ.dshift))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) (.list (A.tsubst γ.dshift)))
    (hth : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (th.tsubst γ.dshift) (A.tsubst γ.dshift))
    (htt : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (tt.tsubst γ.dshift) (.list (A.tsubst γ.dshift)))
    (hteq : TmEq S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) (.cons (th.tsubst γ.dshift) (tt.tsubst γ.dshift)) (.list (A.tsubst γ.dshift)))
    (hb : HasType S Φ Δ (b.tsubst γ) (.list ((A.dsubst1 r).tsubst γ)))
    (hbh : HasType S Φ Δ (bh.tsubst γ) ((A.dsubst1 r).tsubst γ))
    (hbt : HasType S Φ Δ (bt.tsubst γ) (.list ((A.dsubst1 r).tsubst γ)))
    (hbeq : TmEq S Φ Δ (b.tsubst γ) (.cons (bh.tsubst γ) (bt.tsubst γ)) (.list ((A.dsubst1 r).tsubst γ)))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tsubst γ) (b.tsubst γ) (.list ((A.dsubst1 r).tsubst γ)))
    (hcaph : TmEq S (φ :: Φ) Δ ((th.dsubst1 r).tsubst γ) (bh.tsubst γ) ((A.dsubst1 r).tsubst γ))
    (hcapt : TmEq S (φ :: Φ) Δ ((tt.dsubst1 r).tsubst γ) (bt.tsubst γ) (.list ((A.dsubst1 r).tsubst γ))) :
    TmEq S Φ Δ ((Tm.com (.list A) r r' φ t b).tsubst γ)
      ((Tm.cons (.com A r r' φ th bh) (.com (.list A) r r' φ tt bt)).tsubst γ)
      (.list ((A.dsubst1 r').tsubst γ)) := by
  rw [Ty.dsubst1_tsubst]; rw [Ty.dsubst1_tsubst] at hb hbh hbt hbeq
  rw [Tm.dsubst1_tsubst, Ty.dsubst1_tsubst] at hcap hcaph hcapt
  exact .com_list_cons hA ht hth htt hteq hb hbh hbt hbeq hcap hcaph hcapt

private theorem tsubst_mk_fhcom_nil {S : Sig} {d m n : Nat} (γ : TSub d m n)
    {Φ : FaceCtx d} {Δ : Ctx d m} {A : Ty d n} {r r' : Dim d} {φ : Cof d}
    {t : Tm (d + 1) n} {b : Tm d n}
    (hA : TyWf S Φ Δ (A.tsubst γ))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) ((Ty.list A).dshift.tsubst γ.dshift))
    (hteq : TmEq S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) .nil ((Ty.list A).dshift.tsubst γ.dshift))
    (hb : HasType S Φ Δ (b.tsubst γ) (.list (A.tsubst γ)))
    (hbeq : TmEq S Φ Δ (b.tsubst γ) .nil (.list (A.tsubst γ))) :
    TmEq S Φ Δ ((Tm.fhcom (.list A) r r' φ t b).tsubst γ) .nil (.list (A.tsubst γ)) := by
  rw [← Ty.dshift_tsubst] at ht hteq
  exact .fhcom_nil hA ht hteq hb hbeq

private theorem tsubst_mk_fhcom_cons {S : Sig} {d m n : Nat} (γ : TSub d m n)
    {Φ : FaceCtx d} {Δ : Ctx d m} {A : Ty d n} {r r' : Dim d} {φ : Cof d}
    {t th tt : Tm (d + 1) n} {b bh bt : Tm d n}
    (hA : TyWf S Φ Δ (A.tsubst γ))
    (ht : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) ((Ty.list A).dshift.tsubst γ.dshift))
    (hth : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (th.tsubst γ.dshift) (A.dshift.tsubst γ.dshift))
    (htt : HasType S (φ.dshift :: Φ.dshift) Δ.dshift (tt.tsubst γ.dshift) ((Ty.list A).dshift.tsubst γ.dshift))
    (hteq : TmEq S (φ.dshift :: Φ.dshift) Δ.dshift (t.tsubst γ.dshift) (.cons (th.tsubst γ.dshift) (tt.tsubst γ.dshift)) ((Ty.list A).dshift.tsubst γ.dshift))
    (hb : HasType S Φ Δ (b.tsubst γ) (.list (A.tsubst γ)))
    (hbh : HasType S Φ Δ (bh.tsubst γ) (A.tsubst γ))
    (hbt : HasType S Φ Δ (bt.tsubst γ) (.list (A.tsubst γ)))
    (hbeq : TmEq S Φ Δ (b.tsubst γ) (.cons (bh.tsubst γ) (bt.tsubst γ)) (.list (A.tsubst γ)))
    (hcap : TmEq S (φ :: Φ) Δ ((t.dsubst1 r).tsubst γ) (b.tsubst γ) (.list (A.tsubst γ)))
    (hcaph : TmEq S (φ :: Φ) Δ ((th.dsubst1 r).tsubst γ) (bh.tsubst γ) (A.tsubst γ))
    (hcapt : TmEq S (φ :: Φ) Δ ((tt.dsubst1 r).tsubst γ) (bt.tsubst γ) (.list (A.tsubst γ))) :
    TmEq S Φ Δ ((Tm.fhcom (.list A) r r' φ t b).tsubst γ)
      ((Tm.cons (.com A.dshift r r' φ th bh) (.fhcom (.list A) r r' φ tt bt)).tsubst γ)
      (.list (A.tsubst γ)) := by
  simp only [Tm.tsubst, Ty.tsubst, ← Ty.dshift_tsubst]
  rw [← Ty.dshift_tsubst] at ht hth htt hteq
  rw [Tm.dsubst1_tsubst] at hcap hcaph hcapt
  exact .fhcom_cons hA ht hth htt hteq hb hbh hbt hbeq hcap hcaph hcapt

theorem SubValid.lift2_same {S : Sig} {d m n : Nat} {Φ : FaceCtx d}
    {Δ : Ctx d m} {Γ : Ctx d n} {γ : TSub d m n}
    (hΔ : CtxWf S Φ Δ) (hγ : SubValid S Φ Δ Γ γ) (A : Ty d n) (hA' : TyWf S Φ Δ (A.tsubst γ)) :
    SubValid S Φ (.snoc (.snoc Δ (A.tsubst γ)) (A.tsubst γ).tshift) (.snoc (.snoc Γ A) A.tshift) (TSub.lift2 γ) := by
  have hΔ1 := CtxWf.snoc hΔ hA'
  have h := (hγ.lift hΔ A hA').lift hΔ1 A.tshift (by
    simpa only [Ty.tshift_tsubst] using hA'.tshift hΔ hA')
  simpa only [TSub.lift2, Ty.tshift_tsubst] using h

set_option maxHeartbeats 3600000 in
mutual
  theorem TyWf.tsubst {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}, TyWf S Φ Γ A → ∀ {m : Nat} {Δ : Ctx d m} {γ : TSub d m n}, CtxWf S Φ Δ → SubValid S Φ Δ Γ γ → TyWf S Φ Δ (A.tsubst γ)
    | _, _, _, _, _, .empty _, _, _, γ => fun hΔ hγ => .empty hΔ
    | _, _, _, _, _, .unit _, _, _, γ => fun hΔ hγ => .unit hΔ
    | _, _, _, _, _, .bool _, _, _, γ => fun hΔ hγ => .bool hΔ
    | _, _, _, _, _, .nat _, _, _, γ => fun hΔ hγ => .nat hΔ
    | _, _, _, _, _, .sum hA hB, _, _, γ => fun hΔ hγ => .sum (hA.tsubst hΔ hγ) (hB.tsubst hΔ hγ)
    | _, _, _, _, _, .pi hA hB, _, _, γ => fun hΔ hγ =>
        let hA' := hA.tsubst hΔ hγ
        .pi hA' (hB.tsubst (.snoc hΔ hA') (hγ.lift hΔ _ hA'))
    | _, _, _, _, _, .sigma hA hB, _, _, γ => fun hΔ hγ =>
        let hA' := hA.tsubst hΔ hγ
        .sigma hA' (hB.tsubst (.snoc hΔ hA') (hγ.lift hΔ _ hA'))
    | _, _, _, _, _, .pathP hA h0 h1, _, _, γ => fun hΔ hγ => by
        have hA' := hA.tsubst hΔ.dshift hγ.dshift
        have h0' := h0.tsubst hΔ hγ; rw [Ty.dsubst1_tsubst] at h0'
        have h1' := h1.tsubst hΔ hγ; rw [Ty.dsubst1_tsubst] at h1'
        exact .pathP hA' h0' h1'
    | _, _, _, _, _, .u l _, _, _, _ => fun hΔ _ => .u l hΔ
    | _, _, _, _, _, .el ha, _, _, _ => fun hΔ hγ => .el (ha.tsubst hΔ hγ)
    | _, _, _, _, _, .glue hT hB he, _, _, _ => fun hΔ hγ => by
        have he' := he.tsubst (hΔ.faceCons _) (hγ.faceCons _); rw [equivTy_tsubst] at he'
        exact .glue (hT.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (hB.tsubst hΔ hγ) he'
    | _, _, _, _, _, .list hA, _, _, _ => fun hΔ hγ => .list (hA.tsubst hΔ hγ)
    | _, _, _, _, _, .s1 _, _, _, _ => fun hΔ _ => .s1 hΔ
    | _, _, _, _, _, .susp hA, _, _, _ => fun hΔ hγ => .susp (hA.tsubst hΔ hγ)
    | _, _, _, _, _, .trunc hA, _, _, _ => fun hΔ hγ => .trunc (hA.tsubst hΔ hγ)
    | _, _, _, _, _, .id hA h0 h1, _, _, _ => fun hΔ hγ => .id (hA.tsubst hΔ hγ) (h0.tsubst hΔ hγ) (h1.tsubst hΔ hγ)
    | _, _, _, _, _, .quot (A := A0) hA hR, _, _, _ => fun hΔ hγ =>
        let hA' := hA.tsubst hΔ hγ
        .quot hA' (hR.tsubst (.snoc (.snoc hΔ hA') (hA'.tshift hΔ hA')) (hγ.lift2_same hΔ A0 hA'))
    | _, _, _, _, _, .pushout hA hB hC hf hg, _, _, _ => fun hΔ hγ => by
        have hf' := hf.tsubst hΔ hγ; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hf'
        have hg' := hg.tsubst hΔ hγ; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hg'
        exact .pushout (hA.tsubst hΔ hγ) (hB.tsubst hΔ hγ) (hC.tsubst hΔ hγ) hf' hg'

  theorem HasType.tsubst {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n}, HasType S Φ Γ t A → ∀ {m : Nat} {Δ : Ctx d m} {γ : TSub d m n}, CtxWf S Φ Δ → SubValid S Φ Δ Γ γ → HasType S Φ Δ (t.tsubst γ) (A.tsubst γ)
    | _, _, _, _, _, _, .var _ x, _, _, γ => fun hΔ hγ => hγ x
    | _, _, _, _, _, _, .const _ hc hlen, _, _, γ => fun hΔ _ => by rw [Ty.closedShift_tsubst]; exact .const hΔ hc hlen
    | _, _, _, _, _, _, .emptyRec hC ht, _, _, γ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst]
        exact .emptyRec (hC.tsubst (.snoc hΔ (.empty hΔ)) (hγ.lift hΔ .empty (.empty hΔ))) (ht.tsubst hΔ hγ)
    | _, _, _, _, _, _, .tt _, _, _, γ => fun hΔ hγ => .tt hΔ
    | _, _, _, _, _, _, .true _, _, _, γ => fun hΔ hγ => .true hΔ
    | _, _, _, _, _, _, .false _, _, _, γ => fun hΔ hγ => .false hΔ
    | _, _, _, _, _, _, .boolRec hC ht h0 h1, _, _, γ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst]
        have h0' := h0.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at h0'
        have h1' := h1.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at h1'
        exact .boolRec (hC.tsubst (.snoc hΔ (.bool hΔ)) (hγ.lift hΔ .bool (.bool hΔ))) (ht.tsubst hΔ hγ) h0' h1'
    | _, _, _, _, _, _, .zero _, _, _, γ => fun hΔ hγ => .zero hΔ
    | _, _, _, _, _, _, .natLit k _, _, _, _ => fun hΔ _ => .natLit k hΔ
    | _, _, _, _, _, _, .succ ht, _, _, γ => fun hΔ hγ => .succ (ht.tsubst hΔ hγ)
    | _, _, _, _, _, _, .natRec hC hz hs ht, _, _, γ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst]
        have hC' := hC.tsubst (.snoc hΔ (.nat hΔ)) (hγ.lift hΔ .nat (.nat hΔ))
        have hz' := hz.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hz'
        have hs' := hs.tsubst (.snoc (.snoc hΔ (.nat hΔ)) hC')
          ((hγ.lift hΔ .nat (.nat hΔ)).lift (.snoc hΔ (.nat hΔ)) _ hC')
        change HasType S _ _ (Tm.tsubst (TSub.lift2 γ) _) (Ty.tsubst (TSub.lift2 γ) _) at hs'
        rw [Ty.natStep_tsubst] at hs'
        exact .natRec hC' hz' hs' (ht.tsubst hΔ hγ)
    | _, _, _, _, _, _, .inl hA hB ht, _, _, γ => fun hΔ hγ => .inl (hA.tsubst hΔ hγ) (hB.tsubst hΔ hγ) (ht.tsubst hΔ hγ)
    | _, _, _, _, _, _, .inr hA hB hu, _, _, γ => fun hΔ hγ => .inr (hA.tsubst hΔ hγ) (hB.tsubst hΔ hγ) (hu.tsubst hΔ hγ)
    | _, _, _, _, _, _, .sumRec (A := A0) (B := B0) hA hB hC hu hv ht, _, _, γ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst]
        have hA' := hA.tsubst hΔ hγ
        have hB' := hB.tsubst hΔ hγ
        have hC' := hC.tsubst (.snoc hΔ (.sum hA' hB')) (hγ.lift hΔ (.sum A0 B0) (.sum hA' hB'))
        have hu' := hu.tsubst (.snoc hΔ hA') (hγ.lift hΔ A0 hA'); rw [Ty.inlSub_tsubst] at hu'
        have hv' := hv.tsubst (.snoc hΔ hB') (hγ.lift hΔ B0 hB'); rw [Ty.inrSub_tsubst] at hv'
        exact .sumRec hA' hB' hC' hu' hv' (ht.tsubst hΔ hγ)
    | _, _, _, _, _, _, .lam hA ht, _, _, γ => fun hΔ hγ =>
        let hA' := hA.tsubst hΔ hγ
        .lam hA' (ht.tsubst (.snoc hΔ hA') (hγ.lift hΔ _ hA'))
    | _, _, _, _, _, _, .app hf hu, _, _, γ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst]
        exact .app (hf.tsubst hΔ hγ) (hu.tsubst hΔ hγ)
    | _, _, _, _, _, _, .pair hA hB ht hu, _, _, γ => fun hΔ hγ => by
        have hA' := hA.tsubst hΔ hγ
        have hu' := hu.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hu'
        exact .pair hA' (hB.tsubst (.snoc hΔ hA') (hγ.lift hΔ _ hA')) (ht.tsubst hΔ hγ) hu'
    | _, _, _, _, _, _, .fst hp, _, _, γ => fun hΔ hγ => .fst (hp.tsubst hΔ hγ)
    | _, _, _, _, _, _, .snd hp, _, _, γ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst]
        exact .snd (hp.tsubst hΔ hγ)
    | _, _, _, _, _, _, .plam hA ht h0 h1, _, _, γ => fun hΔ hγ => by
        have hA' := hA.tsubst hΔ.dshift hγ.dshift
        have ht' := ht.tsubst hΔ.dshift hγ.dshift
        have h0' := h0.tsubst hΔ hγ; rw [Tm.dsubst1_tsubst, Ty.dsubst1_tsubst] at h0'
        have h1' := h1.tsubst hΔ hγ; rw [Tm.dsubst1_tsubst, Ty.dsubst1_tsubst] at h1'
        exact .plam hA' ht' h0' h1'
    | _, _, _, _, _, _, .papp hp r, _, _, γ => fun hΔ hγ => by
        rw [Ty.dsubst1_tsubst]
        exact .papp (hp.tsubst hΔ hγ) r
    | _, _, _, _, _, _, .abort hbot hA, _, _, γ => fun hΔ hγ => .abort hbot (hA.tsubst hΔ hγ)
    | _, _, _, _, _, _, .split hcov hA ht hu hov, _, _, γ => fun hΔ hγ =>
        .split hcov (hA.tsubst hΔ hγ)
          (ht.tsubst (hΔ.faceCons _) (hγ.faceCons _))
          (hu.tsubst (hΔ.faceCons _) (hγ.faceCons _))
          (hov.tsubst ((hΔ.faceCons _).faceCons _) ((hγ.faceCons _).faceCons _))
    | _, _, _, _, _, _, .com hA ht hb hcap, _, _, γ => fun hΔ hγ =>
        tsubst_mk_com γ (hA.tsubst hΔ.dshift hγ.dshift) (ht.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (hb.tsubst hΔ hγ) (hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _))
    | _, _, _, _, _, _, .fhcom hd hA ht hb hcap, _, _, γ => fun hΔ hγ =>
        tsubst_mk_fhcom γ hd (hA.tsubst hΔ hγ) (ht.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (hb.tsubst hΔ hγ) (hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _))
    | _, _, _, _, _, _, .ann hA ht, _, _, γ => fun hΔ hγ => .ann (hA.tsubst hΔ hγ) (ht.tsubst hΔ hγ)
    | _, _, _, _, _, _, .cEmpty l _, _, _, _ => fun hΔ _ => .cEmpty l hΔ
    | _, _, _, _, _, _, .cUnit l _, _, _, _ => fun hΔ _ => .cUnit l hΔ
    | _, _, _, _, _, _, .cBool l _, _, _, _ => fun hΔ _ => .cBool l hΔ
    | _, _, _, _, _, _, .cNat l _, _, _, _ => fun hΔ _ => .cNat l hΔ
    | _, _, _, _, _, _, .cU hjl _, _, _, _ => fun hΔ _ => .cU hjl hΔ
    | _, _, _, _, _, _, .cSum ha hb, _, _, _ => fun hΔ hγ => .cSum (ha.tsubst hΔ hγ) (hb.tsubst hΔ hγ)
    | _, _, _, _, _, _, .cPi (a := a0) ha hb, _, _, _ => fun hΔ hγ =>
        let ha' := ha.tsubst hΔ hγ
        .cPi ha' (hb.tsubst (.snoc hΔ (.el ha')) (hγ.lift hΔ (.el a0) (.el ha')))
    | _, _, _, _, _, _, .cSigma (a := a0) ha hb, _, _, _ => fun hΔ hγ =>
        let ha' := ha.tsubst hΔ hγ
        .cSigma ha' (hb.tsubst (.snoc hΔ (.el ha')) (hγ.lift hΔ (.el a0) (.el ha')))
    | _, _, _, _, _, _, .cPathP ha h0 h1, _, _, _ => fun hΔ hγ => by
        have ha' := ha.tsubst hΔ.dshift hγ.dshift
        have h0' := h0.tsubst hΔ hγ; change HasType S _ _ _ (.el (Tm.tsubst _ _)) at h0'; rw [Tm.dsubst1_tsubst] at h0'
        have h1' := h1.tsubst hΔ hγ; change HasType S _ _ _ (.el (Tm.tsubst _ _)) at h1'; rw [Tm.dsubst1_tsubst] at h1'
        exact .cPathP ha' h0' h1'
    | _, _, _, _, _, _, .cGlue ht hb he, _, _, _ => fun hΔ hγ => by
        have he' := he.tsubst (hΔ.faceCons _) (hγ.faceCons _); rw [equivTy_tsubst] at he'
        exact .cGlue (ht.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (hb.tsubst hΔ hγ) he'
    | _, _, _, _, _, _, .lift ha, _, _, _ => fun hΔ hγ => .lift (ha.tsubst hΔ hγ)
    | _, _, _, _, _, _, .glueTm hT hB he ht ha hbd, _, _, _ => fun hΔ hγ => by
        have he' := he.tsubst (hΔ.faceCons _) (hγ.faceCons _); rw [equivTy_tsubst] at he'
        exact .glueTm (hT.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (hB.tsubst hΔ hγ) he'
          (ht.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (ha.tsubst hΔ hγ) (hbd.tsubst (hΔ.faceCons _) (hγ.faceCons _))
    | _, _, _, _, _, _, .unglue hT hB he hg, _, _, _ => fun hΔ hγ => by
        have he' := he.tsubst (hΔ.faceCons _) (hγ.faceCons _); rw [equivTy_tsubst] at he'
        exact .unglue (hT.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (hB.tsubst hΔ hγ) he' (hg.tsubst hΔ hγ)
    | _, _, _, _, _, _, .nil hA, _, _, _ => fun hΔ hγ => .nil (hA.tsubst hΔ hγ)
    | _, _, _, _, _, _, .cons hh ht, _, _, _ => fun hΔ hγ => .cons (hh.tsubst hΔ hγ) (ht.tsubst hΔ hγ)
    | _, _, Φ, Γ, _, _, .listRec (A := A0) (C := C0) hA hC hz hc hxs, _, Δ, γ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst]
        have hA' := hA.tsubst hΔ hγ
        have hA's := hA'.tshift hΔ hA'
        have hΔ2 : CtxWf S Φ (.snoc (.snoc Δ (A0.tsubst γ)) (.list (A0.tsubst γ).tshift)) :=
          .snoc (.snoc hΔ hA') (.list hA's)
        have hC' := hC.tsubst (.snoc hΔ (.list hA')) (hγ.lift hΔ (.list A0) (.list hA'))
        have hCm : TyWf S Φ (.snoc (.snoc Δ (A0.tsubst γ)) (.list (A0.tsubst γ).tshift))
            ((C0.tsubst (TSub.lift γ)).tren TRen.listMotive) :=
          hC'.tren hΔ2 (RenValid.listMotive Δ (A0.tsubst γ))
        have hz' := hz.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hz'
        have hγ2 : SubValid S Φ (.snoc (.snoc Δ (A0.tsubst γ)) (.list (A0.tsubst γ).tshift))
            (.snoc (.snoc Γ A0) (.list A0.tshift)) (TSub.lift2 γ) := by
          have h := (hγ.lift hΔ A0 hA').lift (.snoc hΔ hA') (.list A0.tshift) (by
            simpa only [Ty.tsubst, Ty.tshift_tsubst] using TyWf.list hA's)
          simpa only [TSub.lift2, Ty.tsubst, Ty.tshift_tsubst] using h
        have hγ3 : SubValid S Φ (.snoc (.snoc (.snoc Δ (A0.tsubst γ)) (.list (A0.tsubst γ).tshift)) ((C0.tsubst (TSub.lift γ)).tren TRen.listMotive))
            (.snoc (.snoc (.snoc Γ A0) (.list A0.tshift)) (C0.tren TRen.listMotive)) (TSub.lift3 γ) := by
          have h := hγ2.lift hΔ2 (C0.tren TRen.listMotive) (by
            simpa only [Ty.listMotive_tsubst] using hCm)
          simpa only [TSub.lift3, Ty.listMotive_tsubst] using h
        have hc' := hc.tsubst (.snoc hΔ2 hCm) hγ3
        rw [Ty.listStep_tsubst] at hc'
        exact .listRec hA' hC' hz' hc' (hxs.tsubst hΔ hγ)
    | _, _, _, _, _, _, .cList ha, _, _, _ => fun hΔ hγ => .cList (ha.tsubst hΔ hγ)
    | _, _, _, _, _, _, .base _, _, _, _ => fun hΔ _ => .base hΔ
    | _, _, _, _, _, _, .loop r _, _, _, _ => fun hΔ _ => .loop r hΔ
    | _, _, _, _, _, _, .s1Rec hC hb hl hl0 hl1 hx, _, _, γ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst]
        have hC' := hC.tsubst (.snoc hΔ (.s1 hΔ)) (hγ.lift hΔ .s1 (.s1 hΔ))
        have hb' := hb.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hb'
        have hl' := hl.tsubst hΔ.dshift hγ.dshift
        rw [Ty.tsubst1_tsubst, ← tsub_dshift_lift, ← Ty.dshift_tsubst] at hl'
        have hl0' := hl0.tsubst hΔ hγ; rw [Tm.dsubst1_tsubst, Ty.tsubst1_tsubst] at hl0'
        have hl1' := hl1.tsubst hΔ hγ; rw [Tm.dsubst1_tsubst, Ty.tsubst1_tsubst] at hl1'
        exact .s1Rec hC' hb' hl' hl0' hl1' (hx.tsubst hΔ hγ)
    | _, _, _, _, _, _, .cS1 l _, _, _, _ => fun hΔ _ => .cS1 l hΔ
    | _, _, _, _, _, _, .north hA, _, _, _ => fun hΔ hγ => .north (hA.tsubst hΔ hγ)
    | _, _, _, _, _, _, .south hA, _, _, _ => fun hΔ hγ => .south (hA.tsubst hΔ hγ)
    | _, _, _, _, _, _, .merid r ha, _, _, _ => fun hΔ hγ => .merid r (ha.tsubst hΔ hγ)
    | _, _, Φ, Γ, _, _, .suspRec (A := A0) hA hC hn hs hm hm0 hm1 hx, _, Δ, γ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst]
        have hA' := hA.tsubst hΔ hγ
        have hC' := hC.tsubst (.snoc hΔ (.susp hA')) (hγ.lift hΔ (.susp A0) (.susp hA'))
        have hn' := hn.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hn'
        have hs' := hs.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hs'
        have hγA : SubValid S Φ.dshift (.snoc Δ.dshift (A0.tsubst γ).dshift)
            (.snoc Γ.dshift A0.dshift) (TSub.lift (TSub.dshift γ)) := by
          have h := hγ.dshift.lift hΔ.dshift A0.dshift (by rw [← Ty.dshift_tsubst]; exact hA'.dshift)
          simpa only [← Ty.dshift_tsubst] using h
        have hm' := hm.tsubst (.snoc hΔ.dshift hA'.dshift) hγA
        rw [Ty.suspMerid_tsubst] at hm'
        have hm0' := hm0.tsubst (.snoc hΔ hA') (hγ.lift hΔ A0 hA')
        rw [Tm.dsubst1_tsubst, tsub_dshift_lift, ← Tm.tshift_tsubst, ← Ty.tshift_tsubst, Ty.tsubst1_tsubst] at hm0'
        have hm1' := hm1.tsubst (.snoc hΔ hA') (hγ.lift hΔ A0 hA')
        rw [Tm.dsubst1_tsubst, tsub_dshift_lift, ← Tm.tshift_tsubst, ← Ty.tshift_tsubst, Ty.tsubst1_tsubst] at hm1'
        exact .suspRec hA' hC' hn' hs' hm' hm0' hm1' (hx.tsubst hΔ hγ)
    | _, _, _, _, _, _, .coeSusp hA hb, _, _, γ => fun hΔ hγ => by
        simp only [Ty.tsubst, Ty.dsubst1_tsubst]
        have hb' := hb.tsubst hΔ hγ; simp only [Ty.tsubst, Ty.dsubst1_tsubst] at hb'
        exact .coeSusp (hA.tsubst hΔ.dshift hγ.dshift) hb'
    | _, _, _, _, _, _, .cSusp ha, _, _, _ => fun hΔ hγ => .cSusp (ha.tsubst hΔ hγ)
    | _, _, _, _, _, _, .inTrunc ha, _, _, _ => fun hΔ hγ => .inTrunc (ha.tsubst hΔ hγ)
    | _, _, _, _, _, _, .squash r hx hy, _, _, _ => fun hΔ hγ => .squash r (hx.tsubst hΔ hγ) (hy.tsubst hΔ hγ)
    | _, _, _, _, _, _, .truncRec (A := A0) hA hC hf hsq hx, _, _, γ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst]
        have hA' := hA.tsubst hΔ hγ
        have hC' := hC.tsubst (.snoc hΔ (.trunc hA')) (hγ.lift hΔ (.trunc A0) (.trunc hA'))
        have hf' := hf.tsubst (.snoc hΔ hA') (hγ.lift hΔ A0 hA'); rw [Ty.inTruncSub_tsubst] at hf'
        have hsq' := hsq.tsubst hΔ hγ; rw [truncSqTy_tsubst] at hsq'
        exact .truncRec hA' hC' hf' hsq' (hx.tsubst hΔ hγ)
    | _, _, _, _, _, _, .coeTrunc hA hb, _, _, γ => fun hΔ hγ => by
        simp only [Ty.tsubst, Ty.dsubst1_tsubst]
        have hb' := hb.tsubst hΔ hγ; simp only [Ty.tsubst, Ty.dsubst1_tsubst] at hb'
        exact .coeTrunc (hA.tsubst hΔ.dshift hγ.dshift) hb'
    | _, _, _, _, _, _, .cTrunc ha, _, _, _ => fun hΔ hγ => .cTrunc (ha.tsubst hΔ hγ)
    | _, _, _, _, _, _, .idIn hA h0 h1 hp hc, _, _, γ => fun hΔ hγ => by
        have hp' := hp.tsubst hΔ hγ; simp only [Ty.tsubst, ← Ty.dshift_tsubst] at hp'
        have hc' := hc.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _)
        simp only [Tm.tsubst, ← Tm.dshift_tsubst, ← Ty.dshift_tsubst] at hc'
        exact .idIn (hA.tsubst hΔ hγ) (h0.tsubst hΔ hγ) (h1.tsubst hΔ hγ) hp' hc'
    | _, _, Φ, Γ, _, _, .idRec (A := A0) (a0 := a0) hA h0 hC hd he, _, Δ, γ => fun hΔ hγ => by
        rw [Ty.tsubst2_tsubst]
        have hA' := hA.tsubst hΔ hγ
        have h0' := h0.tsubst hΔ hγ
        have hΔ1 : CtxWf S Φ (.snoc Δ (A0.tsubst γ)) := .snoc hΔ hA'
        have hIdTy : TyWf S Φ (.snoc Δ (A0.tsubst γ)) (.id (A0.tsubst γ).tshift (a0.tsubst γ).tshift (.var 0)) :=
          .id (hA'.tshift hΔ hA') (h0'.tshift hΔ hA') (.var hΔ1 0)
        have hγ2 : SubValid S Φ (.snoc (.snoc Δ (A0.tsubst γ)) (.id (A0.tsubst γ).tshift (a0.tsubst γ).tshift (.var 0)))
            (.snoc (.snoc Γ A0) (.id A0.tshift a0.tshift (.var 0))) (TSub.lift2 γ) := by
          have h := (hγ.lift hΔ A0 hA').lift hΔ1 (.id A0.tshift a0.tshift (.var 0)) (by
            simpa only [Ty.tsubst, Tm.tsubst, TSub.lift, Fin.cases_zero, Ty.tshift_tsubst, Tm.tshift_tsubst] using hIdTy)
          simpa only [TSub.lift2, Ty.tsubst, Tm.tsubst, TSub.lift, Fin.cases_zero, Ty.tshift_tsubst, Tm.tshift_tsubst] using h
        have hC' := hC.tsubst (.snoc hΔ1 hIdTy) hγ2
        have hd' := hd.tsubst hΔ hγ; rw [Ty.tsubst2_tsubst, Tm.reflId_tsubst] at hd'
        exact .idRec hA' h0' hC' hd' (he.tsubst hΔ hγ)
    | _, _, _, _, _, _, .coeId hA h0 h1 hb, _, _, γ => fun hΔ hγ => by
        simp only [Ty.tsubst, Ty.dsubst1_tsubst, Tm.dsubst1_tsubst]
        have hb' := hb.tsubst hΔ hγ; simp only [Ty.tsubst, Ty.dsubst1_tsubst, Tm.dsubst1_tsubst] at hb'
        exact .coeId (hA.tsubst hΔ.dshift hγ.dshift) (h0.tsubst hΔ.dshift hγ.dshift) (h1.tsubst hΔ.dshift hγ.dshift) hb'
    | _, _, _, _, _, _, .cId ha h0 h1, _, _, _ => fun hΔ hγ => .cId (ha.tsubst hΔ hγ) (h0.tsubst hΔ hγ) (h1.tsubst hΔ hγ)
    | _, _, _, _, _, _, .quotIn (A := A0) hA hR ha, _, _, _ => fun hΔ hγ =>
        let hA' := hA.tsubst hΔ hγ
        .quotIn hA' (hR.tsubst (.snoc (.snoc hΔ hA') (hA'.tshift hΔ hA')) (hγ.lift2_same hΔ A0 hA')) (ha.tsubst hΔ hγ)
    | _, _, _, _, _, _, .quotEq (A := A0) r hA hR h0 h1 hrel, _, _, _ => fun hΔ hγ => by
        have hA' := hA.tsubst hΔ hγ
        have hrel' := hrel.tsubst hΔ hγ; rw [Ty.tsubst2_tsubst] at hrel'
        exact .quotEq r hA' (hR.tsubst (.snoc (.snoc hΔ hA') (hA'.tshift hΔ hA')) (hγ.lift2_same hΔ A0 hA'))
          (h0.tsubst hΔ hγ) (h1.tsubst hΔ hγ) hrel'
    | _, _, _, _, _, _, .quotTrunc r s hx hy hp hq, _, _, _ => fun hΔ hγ => by
        have hp' := hp.tsubst hΔ hγ; simp only [Ty.tsubst, ← Ty.dshift_tsubst] at hp'
        have hq' := hq.tsubst hΔ hγ; simp only [Ty.tsubst, ← Ty.dshift_tsubst] at hq'
        exact .quotTrunc r s (hx.tsubst hΔ hγ) (hy.tsubst hΔ hγ) hp' hq'
    | _, _, _, _, _, _, .quotRec (A := A0) (R := R0) hA hR hC hf heq htr hx, _, _, _ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst]
        have hA' := hA.tsubst hΔ hγ
        have hR' := hR.tsubst (.snoc (.snoc hΔ hA') (hA'.tshift hΔ hA')) (hγ.lift2_same hΔ A0 hA')
        have hC' := hC.tsubst (.snoc hΔ (.quot hA' hR')) (hγ.lift hΔ (.quot A0 R0) (.quot hA' hR'))
        have hf' := hf.tsubst (.snoc hΔ hA') (hγ.lift hΔ A0 hA'); rw [Ty.quotInSub_tsubst] at hf'
        have heq' := heq.tsubst hΔ hγ; rw [quotEqTy_tsubst] at heq'
        have htr' := htr.tsubst hΔ hγ; rw [quotSetTy_tsubst] at htr'
        exact .quotRec hA' hR' hC' hf' heq' htr' (hx.tsubst hΔ hγ)
    | _, _, _, _, _, _, .coeQuot (A := A0) hA hR hb, _, _, _ => fun hΔ hγ => by
        simp only [Ty.tsubst, Ty.dsubst1_tsubst, tsub_dshift_lift2]
        have hA' := hA.tsubst hΔ.dshift hγ.dshift
        have hR' := hR.tsubst (.snoc (.snoc hΔ.dshift hA') (hA'.tshift hΔ.dshift hA'))
          (hγ.dshift.lift2_same hΔ.dshift A0 hA')
        have hb' := hb.tsubst hΔ hγ; simp only [Ty.tsubst, Ty.dsubst1_tsubst, tsub_dshift_lift2] at hb'
        exact .coeQuot hA' hR' hb'
    | _, _, _, _, _, _, .cQuot (a := a0) ha hr, _, _, _ => fun hΔ hγ =>
        let ha' := ha.tsubst hΔ hγ
        .cQuot ha' (hr.tsubst (.snoc (.snoc hΔ (.el ha')) ((TyWf.el ha').tshift hΔ (.el ha')))
          (hγ.lift2_same hΔ (.el a0) (.el ha')))
    | _, _, _, _, _, _, .inlP hA hB hC hf hg ha, _, _, _ => fun hΔ hγ => by
        have hf' := hf.tsubst hΔ hγ; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hf'
        have hg' := hg.tsubst hΔ hγ; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hg'
        exact .inlP (hA.tsubst hΔ hγ) (hB.tsubst hΔ hγ) (hC.tsubst hΔ hγ) hf' hg' (ha.tsubst hΔ hγ)
    | _, _, _, _, _, _, .inrP hA hB hC hf hg hb, _, _, _ => fun hΔ hγ => by
        have hf' := hf.tsubst hΔ hγ; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hf'
        have hg' := hg.tsubst hΔ hγ; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hg'
        exact .inrP (hA.tsubst hΔ hγ) (hB.tsubst hΔ hγ) (hC.tsubst hΔ hγ) hf' hg' (hb.tsubst hΔ hγ)
    | _, _, _, _, _, _, .glueP r hA hB hC hf hg hc, _, _, _ => fun hΔ hγ => by
        have hf' := hf.tsubst hΔ hγ; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hf'
        have hg' := hg.tsubst hΔ hγ; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hg'
        exact .glueP r (hA.tsubst hΔ hγ) (hB.tsubst hΔ hγ) (hC.tsubst hΔ hγ) hf' hg' (hc.tsubst hΔ hγ)
    | _, _, Φ, Γ, _, _, .pushoutRec (A := A0) (B := B0) (C := C0) (f := f0) (g := g0)
        hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1 hx, _, Δ, γ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst]
        have hA' := hA.tsubst hΔ hγ
        have hB' := hB.tsubst hΔ hγ
        have hC' := hC.tsubst hΔ hγ
        have hf' := hf.tsubst hΔ hγ; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hf'
        have hg' := hg.tsubst hΔ hγ; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hg'
        have hM' := hM.tsubst (.snoc hΔ (.pushout hA' hB' hC' hf' hg'))
          (hγ.lift hΔ (.pushout A0 B0 C0 f0 g0) (.pushout hA' hB' hC' hf' hg'))
        have hfl' := hfl.tsubst (.snoc hΔ hA') (hγ.lift hΔ A0 hA')
        rw [Ty.tsubst_comp, ← TSub.inlPSub_lift, ← Ty.tsubst_comp] at hfl'
        have hfr' := hfr.tsubst (.snoc hΔ hB') (hγ.lift hΔ B0 hB')
        rw [Ty.tsubst_comp, ← TSub.inrPSub_lift, ← Ty.tsubst_comp] at hfr'
        have hγC : SubValid S Φ.dshift (.snoc Δ.dshift (C0.tsubst γ).dshift)
            (.snoc Γ.dshift C0.dshift) (TSub.lift (TSub.dshift γ)) := by
          have h := hγ.dshift.lift hΔ.dshift C0.dshift (by rw [← Ty.dshift_tsubst]; exact hC'.dshift)
          simpa only [← Ty.dshift_tsubst] using h
        have hfg' := hfg.tsubst (.snoc hΔ.dshift hC'.dshift) hγC
        rw [Ty.tsubst_comp, ← TSub.gluePSub_lift, ← Ty.tsubst_comp, ← tsub_dshift_lift, ← Ty.dshift_tsubst, tsub_dshift_lift] at hfg'
        have hfg0' := hfg0.tsubst (.snoc hΔ hC') (hγ.lift hΔ C0 hC')
        rw [Tm.dsubst1_tsubst, tsub_dshift_lift, Tm.tsubst_comp, ← TSub.appVarSub_lift, ← Tm.tsubst_comp,
          tsubst_appVarSub_inlP] at hfg0'
        have hfg1' := hfg1.tsubst (.snoc hΔ hC') (hγ.lift hΔ C0 hC')
        rw [Tm.dsubst1_tsubst, tsub_dshift_lift, Tm.tsubst_comp, ← TSub.appVarSub_lift, ← Tm.tsubst_comp,
          tsubst_appVarSub_inrP] at hfg1'
        exact .pushoutRec hA' hB' hC' hf' hg' hM' hfl' hfr' hfg' hfg0' hfg1' (hx.tsubst hΔ hγ)
    | _, _, _, _, _, _, .coePushout hA hB hC hf hg hb, _, _, _ => fun hΔ hγ => by
        simp only [Ty.tsubst, Ty.dsubst1_tsubst, Tm.dsubst1_tsubst]
        have hf' := hf.tsubst hΔ.dshift hγ.dshift; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hf'
        have hg' := hg.tsubst hΔ.dshift hγ.dshift; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hg'
        have hb' := hb.tsubst hΔ hγ; simp only [Ty.tsubst, Ty.dsubst1_tsubst, Tm.dsubst1_tsubst] at hb'
        exact .coePushout (hA.tsubst hΔ.dshift hγ.dshift) (hB.tsubst hΔ.dshift hγ.dshift)
          (hC.tsubst hΔ.dshift hγ.dshift) hf' hg' hb'
    | _, _, _, _, _, _, .cPushout ha hb hc hf hg, _, _, _ => fun hΔ hγ => by
        have hf' := hf.tsubst hΔ hγ; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hf'
        have hg' := hg.tsubst hΔ hγ; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hg'
        exact .cPushout (ha.tsubst hΔ hγ) (hb.tsubst hΔ hγ) (hc.tsubst hΔ hγ) hf' hg'
    | _, _, _, _, _, _, .conv ht hAB, _, _, γ => fun hΔ hγ => .conv (ht.tsubst hΔ hγ) (hAB.tsubst hΔ hγ)

  theorem TyEq.tsubst {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n}, TyEq S Φ Γ A B → ∀ {m : Nat} {Δ : Ctx d m} {γ : TSub d m n}, CtxWf S Φ Δ → SubValid S Φ Δ Γ γ → TyEq S Φ Δ (A.tsubst γ) (B.tsubst γ)
    | _, _, _, _, _, _, .refl hA, _, _, γ => fun hΔ hγ => .refl (hA.tsubst hΔ hγ)
    | _, _, _, _, _, _, .sym h', _, _, γ => fun hΔ hγ => .sym (h'.tsubst hΔ hγ)
    | _, _, _, _, _, _, .trans h1 h2, _, _, γ => fun hΔ hγ => .trans (h1.tsubst hΔ hγ) (h2.tsubst hΔ hγ)
    | _, _, _, _, _, _, .absurd hbot hA hB, _, _, γ => fun hΔ hγ => .absurd hbot (hA.tsubst hΔ hγ) (hB.tsubst hΔ hγ)
    | _, _, _, _, _, _, .split hcov hA hB h1 h2, _, _, γ => fun hΔ hγ =>
        .split hcov (hA.tsubst hΔ hγ) (hB.tsubst hΔ hγ)
          (h1.tsubst (hΔ.faceCons _) (hγ.faceCons _))
          (h2.tsubst (hΔ.faceCons _) (hγ.faceCons _))
    | _, _, _, _, _, _, .sum hA hB, _, _, γ => fun hΔ hγ => .sum (hA.tsubst hΔ hγ) (hB.tsubst hΔ hγ)
    | _, _, _, _, _, _, .pi hAwf hA hB, _, _, γ => fun hΔ hγ =>
        let hAwf' := hAwf.tsubst hΔ hγ
        .pi hAwf' (hA.tsubst hΔ hγ) (hB.tsubst (.snoc hΔ hAwf') (hγ.lift hΔ _ hAwf'))
    | _, _, _, _, _, _, .sigma hAwf hA hB, _, _, γ => fun hΔ hγ =>
        let hAwf' := hAwf.tsubst hΔ hγ
        .sigma hAwf' (hA.tsubst hΔ hγ) (hB.tsubst (.snoc hΔ hAwf') (hγ.lift hΔ _ hAwf'))
    | _, _, _, _, _, _, .pathP hA h0 h1, _, _, γ => fun hΔ hγ => by
        have hA' := hA.tsubst hΔ.dshift hγ.dshift
        have h0' := h0.tsubst hΔ hγ; rw [Ty.dsubst1_tsubst] at h0'
        have h1' := h1.tsubst hΔ hγ; rw [Ty.dsubst1_tsubst] at h1'
        exact .pathP hA' h0' h1'
    | _, _, _, _, _, _, .u_cong _ hEq, _, _, _ => fun hΔ _ => .u_cong hΔ hEq
    | _, _, _, _, _, _, .el_cong ha, _, _, _ => fun hΔ hγ => .el_cong (ha.tsubst hΔ hγ)
    | _, _, _, _, _, _, .el_cEmpty l _, _, _, _ => fun hΔ _ => .el_cEmpty l hΔ
    | _, _, _, _, _, _, .el_cUnit l _, _, _, _ => fun hΔ _ => .el_cUnit l hΔ
    | _, _, _, _, _, _, .el_cBool l _, _, _, _ => fun hΔ _ => .el_cBool l hΔ
    | _, _, _, _, _, _, .el_cNat l _, _, _, _ => fun hΔ _ => .el_cNat l hΔ
    | _, _, _, _, _, _, .el_cU hjl _, _, _, _ => fun hΔ _ => .el_cU hjl hΔ
    | _, _, _, _, _, _, .el_cSum ha hb, _, _, _ => fun hΔ hγ => .el_cSum (ha.tsubst hΔ hγ) (hb.tsubst hΔ hγ)
    | _, _, _, _, _, _, .el_cPi (a := a0) ha hb, _, _, _ => fun hΔ hγ =>
        let ha' := ha.tsubst hΔ hγ
        .el_cPi ha' (hb.tsubst (.snoc hΔ (.el ha')) (hγ.lift hΔ (.el a0) (.el ha')))
    | _, _, _, _, _, _, .el_cSigma (a := a0) ha hb, _, _, _ => fun hΔ hγ =>
        let ha' := ha.tsubst hΔ hγ
        .el_cSigma ha' (hb.tsubst (.snoc hΔ (.el ha')) (hγ.lift hΔ (.el a0) (.el ha')))
    | _, _, _, _, _, _, .el_cPathP ha h0 h1, _, _, _ => fun hΔ hγ => by
        have ha' := ha.tsubst hΔ.dshift hγ.dshift
        have h0' := h0.tsubst hΔ hγ; change HasType S _ _ _ (.el (Tm.tsubst _ _)) at h0'; rw [Tm.dsubst1_tsubst] at h0'
        have h1' := h1.tsubst hΔ hγ; change HasType S _ _ _ (.el (Tm.tsubst _ _)) at h1'; rw [Tm.dsubst1_tsubst] at h1'
        exact .el_cPathP ha' h0' h1'
    | _, _, _, _, _, _, .el_cGlue ht hb he, _, _, _ => fun hΔ hγ => by
        have he' := he.tsubst (hΔ.faceCons _) (hγ.faceCons _); rw [equivTy_tsubst] at he'
        exact .el_cGlue (ht.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (hb.tsubst hΔ hγ) he'
    | _, _, _, _, _, _, .el_lift ha, _, _, _ => fun hΔ hγ => .el_lift (ha.tsubst hΔ hγ)
    | _, _, _, _, _, _, .glue_face hφ hT hB he, _, _, _ => fun hΔ hγ => by
        have he' := he.tsubst (hΔ.faceCons _) (hγ.faceCons _); rw [equivTy_tsubst] at he'
        exact .glue_face hφ (hT.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (hB.tsubst hΔ hγ) he'
    | _, _, _, _, _, _, .glue_cong hφ hT hB he, _, _, _ => fun hΔ hγ => by
        have he' := he.tsubst (hΔ.faceCons _) (hγ.faceCons _); rw [equivTy_tsubst] at he'
        exact .glue_cong hφ (hT.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (hB.tsubst hΔ hγ) he'
    | _, _, _, _, _, _, .sum_inj_l h, _, _, _ => fun hΔ hγ => .sum_inj_l (h.tsubst hΔ hγ)
    | _, _, _, _, _, _, .sum_inj_r h, _, _, _ => fun hΔ hγ => .sum_inj_r (h.tsubst hΔ hγ)
    | _, _, _, _, _, _, .pi_inj_dom h, _, _, _ => fun hΔ hγ => .pi_inj_dom (h.tsubst hΔ hγ)
    | _, _, _, _, _, _, .pi_inj_cod h ha, _, _, _ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst, Ty.tsubst1_tsubst]; exact .pi_inj_cod (h.tsubst hΔ hγ) (ha.tsubst hΔ hγ)
    | _, _, _, _, _, _, .sigma_inj_dom h, _, _, _ => fun hΔ hγ => .sigma_inj_dom (h.tsubst hΔ hγ)
    | _, _, _, _, _, _, .sigma_inj_cod h ha, _, _, _ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst, Ty.tsubst1_tsubst]; exact .sigma_inj_cod (h.tsubst hΔ hγ) (ha.tsubst hΔ hγ)
    | _, _, _, _, _, _, .pathP_inj_ty r h, _, _, _ => fun hΔ hγ => by
        rw [Ty.dsubst1_tsubst, Ty.dsubst1_tsubst]; exact .pathP_inj_ty r (h.tsubst hΔ hγ)
    | _, _, _, _, _, _, .u_pred_inj h, _, _, _ => fun hΔ hγ => .u_pred_inj (h.tsubst hΔ hγ)
    | _, _, _, _, _, _, .u_succ_cong h, _, _, _ => fun hΔ hγ => .u_succ_cong (h.tsubst hΔ hγ)
    | _, _, _, _, _, _, .u_lmax_cong h1 h2, _, _, _ => fun hΔ hγ => .u_lmax_cong (h1.tsubst hΔ hγ) (h2.tsubst hΔ hγ)
    | _, _, _, _, _, _, .list h, _, _, _ => fun hΔ hγ => .list (h.tsubst hΔ hγ)
    | _, _, _, _, _, _, .el_cList ha, _, _, _ => fun hΔ hγ => .el_cList (ha.tsubst hΔ hγ)
    | _, _, _, _, _, _, .list_inj h, _, _, _ => fun hΔ hγ => .list_inj (h.tsubst hΔ hγ)
    | _, _, _, _, _, _, .el_cS1 l _, _, _, _ => fun hΔ _ => .el_cS1 l hΔ
    | _, _, _, _, _, _, .susp h, _, _, _ => fun hΔ hγ => .susp (h.tsubst hΔ hγ)
    | _, _, _, _, _, _, .el_cSusp ha, _, _, _ => fun hΔ hγ => .el_cSusp (ha.tsubst hΔ hγ)
    | _, _, _, _, _, _, .susp_inj h, _, _, _ => fun hΔ hγ => .susp_inj (h.tsubst hΔ hγ)
    | _, _, _, _, _, _, .trunc h, _, _, _ => fun hΔ hγ => .trunc (h.tsubst hΔ hγ)
    | _, _, _, _, _, _, .el_cTrunc ha, _, _, _ => fun hΔ hγ => .el_cTrunc (ha.tsubst hΔ hγ)
    | _, _, _, _, _, _, .trunc_inj h, _, _, _ => fun hΔ hγ => .trunc_inj (h.tsubst hΔ hγ)
    | _, _, _, _, _, _, .id hA h0 h1, _, _, _ => fun hΔ hγ => .id (hA.tsubst hΔ hγ) (h0.tsubst hΔ hγ) (h1.tsubst hΔ hγ)
    | _, _, _, _, _, _, .el_cId ha h0 h1, _, _, _ => fun hΔ hγ => .el_cId (ha.tsubst hΔ hγ) (h0.tsubst hΔ hγ) (h1.tsubst hΔ hγ)
    | _, _, _, _, _, _, .id_inj_ty h, _, _, _ => fun hΔ hγ => .id_inj_ty (h.tsubst hΔ hγ)
    | _, _, _, _, _, _, .quot (A := A0) hAwf hA hR, _, _, _ => fun hΔ hγ =>
        let hAwf' := hAwf.tsubst hΔ hγ
        .quot hAwf' (hA.tsubst hΔ hγ) (hR.tsubst (.snoc (.snoc hΔ hAwf') (hAwf'.tshift hΔ hAwf')) (hγ.lift2_same hΔ A0 hAwf'))
    | _, _, _, _, _, _, .el_cQuot (a := a0) ha hr, _, _, _ => fun hΔ hγ =>
        let ha' := ha.tsubst hΔ hγ
        .el_cQuot ha' (hr.tsubst (.snoc (.snoc hΔ (.el ha')) ((TyWf.el ha').tshift hΔ (.el ha')))
          (hγ.lift2_same hΔ (.el a0) (.el ha')))
    | _, _, _, _, _, _, .quot_inj_A h, _, _, _ => fun hΔ hγ => .quot_inj_A (h.tsubst hΔ hγ)
    | _, _, _, _, _, _, .quot_inj_R h h0 h1, _, _, _ => fun hΔ hγ => by
        rw [Ty.tsubst2_tsubst, Ty.tsubst2_tsubst]
        exact .quot_inj_R (h.tsubst hΔ hγ) (h0.tsubst hΔ hγ) (h1.tsubst hΔ hγ)
    | _, _, _, _, _, _, .pushout hA hB hC hf hg, _, _, _ => fun hΔ hγ => by
        have hf' := hf.tsubst hΔ hγ; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hf'
        have hg' := hg.tsubst hΔ hγ; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hg'
        exact .pushout (hA.tsubst hΔ hγ) (hB.tsubst hΔ hγ) (hC.tsubst hΔ hγ) hf' hg'
    | _, _, _, _, _, _, .el_cPushout ha hb hc hf hg, _, _, _ => fun hΔ hγ => by
        have hf' := hf.tsubst hΔ hγ; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hf'
        have hg' := hg.tsubst hΔ hγ; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hg'
        exact .el_cPushout (ha.tsubst hΔ hγ) (hb.tsubst hΔ hγ) (hc.tsubst hΔ hγ) hf' hg'
    | _, _, _, _, _, _, .pushout_inj_A h, _, _, _ => fun hΔ hγ => .pushout_inj_A (h.tsubst hΔ hγ)
    | _, _, _, _, _, _, .pushout_inj_B h, _, _, _ => fun hΔ hγ => .pushout_inj_B (h.tsubst hΔ hγ)
    | _, _, _, _, _, _, .pushout_inj_C h, _, _, _ => fun hΔ hγ => .pushout_inj_C (h.tsubst hΔ hγ)

  theorem TmEq.tsubst {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t u : Tm d n} {A : Ty d n}, TmEq S Φ Γ t u A → ∀ {m : Nat} {Δ : Ctx d m} {γ : TSub d m n}, CtxWf S Φ Δ → SubValid S Φ Δ Γ γ → TmEq S Φ Δ (t.tsubst γ) (u.tsubst γ) (A.tsubst γ)
    | _, _, _, _, _, _, _, .refl ht, _, _, γ => fun hΔ hγ => .refl (ht.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .sym h', _, _, γ => fun hΔ hγ => .sym (h'.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .trans h1 h2, _, _, γ => fun hΔ hγ => .trans (h1.tsubst hΔ hγ) (h2.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .conv h' hAB, _, _, γ => fun hΔ hγ => .conv (h'.tsubst hΔ hγ) (hAB.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .absurd hbot ht hu, _, _, γ => fun hΔ hγ => .absurd hbot (ht.tsubst hΔ hγ) (hu.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .split hcov ht hu h1 h2, _, _, γ => fun hΔ hγ =>
        .split hcov (ht.tsubst hΔ hγ) (hu.tsubst hΔ hγ)
          (h1.tsubst (hΔ.faceCons _) (hγ.faceCons _))
          (h2.tsubst (hΔ.faceCons _) (hγ.faceCons _))
    | _, _, _, _, _, _, _, .const_delta _ hc hlen, _, _, γ => fun hΔ _ => by
        rw [Tm.closedShift_tsubst, Ty.closedShift_tsubst]
        exact .const_delta hΔ hc hlen
    | _, _, _, _, _, _, _, .const_cong _ hc hlen hEq, _, _, γ => fun hΔ _ => by
        rw [Ty.closedShift_tsubst]
        exact .const_cong hΔ hc hlen hEq
    | _, _, _, _, _, _, _, .ann_beta hA ht, _, _, γ => fun hΔ hγ => .ann_beta (hA.tsubst hΔ hγ) (ht.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .unit_eta ht hu, _, _, γ => fun hΔ hγ => .unit_eta (ht.tsubst hΔ hγ) (hu.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .boolRec_true hC h0 h1, _, _, γ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst]
        have h0' := h0.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at h0'
        have h1' := h1.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at h1'
        exact .boolRec_true (hC.tsubst (.snoc hΔ (.bool hΔ)) (hγ.lift hΔ .bool (.bool hΔ))) h0' h1'
    | _, _, _, _, _, _, _, .boolRec_false hC h0 h1, _, _, γ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst]
        have h0' := h0.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at h0'
        have h1' := h1.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at h1'
        exact .boolRec_false (hC.tsubst (.snoc hΔ (.bool hΔ)) (hγ.lift hΔ .bool (.bool hΔ))) h0' h1'
    | _, _, _, _, _, _, _, .natLit_zero _, _, _, _ => fun hΔ _ => .natLit_zero hΔ
    | _, _, _, _, _, _, _, .natLit_succ k _, _, _, _ => fun hΔ _ => .natLit_succ k hΔ
    | _, _, _, _, _, _, _, .natRec_zero hC hz hs, _, _, γ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst]
        have hC' := hC.tsubst (.snoc hΔ (.nat hΔ)) (hγ.lift hΔ .nat (.nat hΔ))
        have hz' := hz.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hz'
        have hs' := hs.tsubst (.snoc (.snoc hΔ (.nat hΔ)) hC')
          ((hγ.lift hΔ .nat (.nat hΔ)).lift (.snoc hΔ (.nat hΔ)) _ hC')
        change HasType S _ _ (Tm.tsubst (TSub.lift2 γ) _) (Ty.tsubst (TSub.lift2 γ) _) at hs'
        rw [Ty.natStep_tsubst] at hs'
        exact .natRec_zero hC' hz' hs'
    | _, _, _, _, _, _, _, .natRec_succ hC hz hs ht, _, _, γ => fun hΔ hγ => by
        rw [Tm.tsubst2_tsubst, Ty.tsubst1_tsubst]
        have hC' := hC.tsubst (.snoc hΔ (.nat hΔ)) (hγ.lift hΔ .nat (.nat hΔ))
        have hz' := hz.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hz'
        have hs' := hs.tsubst (.snoc (.snoc hΔ (.nat hΔ)) hC')
          ((hγ.lift hΔ .nat (.nat hΔ)).lift (.snoc hΔ (.nat hΔ)) _ hC')
        change HasType S _ _ (Tm.tsubst (TSub.lift2 γ) _) (Ty.tsubst (TSub.lift2 γ) _) at hs'
        rw [Ty.natStep_tsubst] at hs'
        exact .natRec_succ hC' hz' hs' (ht.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .sumRec_inl (A := A0) (B := B0) hA hB hC hu hv ha, _, _, γ => fun hΔ hγ => by
        rw [Tm.tsubst1_tsubst, Ty.tsubst1_tsubst]
        have hA' := hA.tsubst hΔ hγ
        have hB' := hB.tsubst hΔ hγ
        have hC' := hC.tsubst (.snoc hΔ (.sum hA' hB')) (hγ.lift hΔ (.sum A0 B0) (.sum hA' hB'))
        have hu' := hu.tsubst (.snoc hΔ hA') (hγ.lift hΔ A0 hA'); rw [Ty.inlSub_tsubst] at hu'
        have hv' := hv.tsubst (.snoc hΔ hB') (hγ.lift hΔ B0 hB'); rw [Ty.inrSub_tsubst] at hv'
        exact .sumRec_inl hA' hB' hC' hu' hv' (ha.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .sumRec_inr (A := A0) (B := B0) hA hB hC hu hv hb, _, _, γ => fun hΔ hγ => by
        rw [Tm.tsubst1_tsubst, Ty.tsubst1_tsubst]
        have hA' := hA.tsubst hΔ hγ
        have hB' := hB.tsubst hΔ hγ
        have hC' := hC.tsubst (.snoc hΔ (.sum hA' hB')) (hγ.lift hΔ (.sum A0 B0) (.sum hA' hB'))
        have hu' := hu.tsubst (.snoc hΔ hA') (hγ.lift hΔ A0 hA'); rw [Ty.inlSub_tsubst] at hu'
        have hv' := hv.tsubst (.snoc hΔ hB') (hγ.lift hΔ B0 hB'); rw [Ty.inrSub_tsubst] at hv'
        exact .sumRec_inr hA' hB' hC' hu' hv' (hb.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .pi_beta hA ht hu, _, _, γ => fun hΔ hγ => by
        rw [Tm.tsubst1_tsubst, Ty.tsubst1_tsubst]
        have hA' := hA.tsubst hΔ hγ
        exact .pi_beta hA' (ht.tsubst (.snoc hΔ hA') (hγ.lift hΔ _ hA')) (hu.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .pi_eta hA hf hg heta, _, _, γ => fun hΔ hγ => by
        have hA' := hA.tsubst hΔ hγ
        have h' := heta.tsubst (.snoc hΔ hA') (hγ.lift hΔ _ hA')
        simp only [Tm.tsubst, ← Tm.tshift_tsubst] at h'
        exact .pi_eta hA' (hf.tsubst hΔ hγ) (hg.tsubst hΔ hγ) h'
    | _, _, _, _, _, _, _, .sigma_fst_beta hA hB ht hu, _, _, γ => fun hΔ hγ => by
        have hA' := hA.tsubst hΔ hγ
        have hu' := hu.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hu'
        exact .sigma_fst_beta hA' (hB.tsubst (.snoc hΔ hA') (hγ.lift hΔ _ hA')) (ht.tsubst hΔ hγ) hu'
    | _, _, _, _, _, _, _, .sigma_snd_beta hA hB ht hu, _, _, γ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst]
        have hA' := hA.tsubst hΔ hγ
        have hu' := hu.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hu'
        exact .sigma_snd_beta hA' (hB.tsubst (.snoc hΔ hA') (hγ.lift hΔ _ hA')) (ht.tsubst hΔ hγ) hu'
    | _, _, _, _, _, _, _, .sigma_eta hp hq hfst hsnd, _, _, γ => fun hΔ hγ => by
        have hsnd' := hsnd.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hsnd'
        exact .sigma_eta (hp.tsubst hΔ hγ) (hq.tsubst hΔ hγ) (hfst.tsubst hΔ hγ) hsnd'
    | _, _, _, _, _, _, _, .papp_plam r hA ht h0 h1, _, _, γ => fun hΔ hγ => by
        rw [Tm.dsubst1_tsubst, Ty.dsubst1_tsubst]
        have hA' := hA.tsubst hΔ.dshift hγ.dshift
        have ht' := ht.tsubst hΔ.dshift hγ.dshift
        have h0' := h0.tsubst hΔ hγ; rw [Tm.dsubst1_tsubst, Ty.dsubst1_tsubst] at h0'
        have h1' := h1.tsubst hΔ hγ; rw [Tm.dsubst1_tsubst, Ty.dsubst1_tsubst] at h1'
        exact .papp_plam r hA' ht' h0' h1'
    | _, _, _, _, _, _, _, .papp_zero hp, _, _, γ => fun hΔ hγ => by
        rw [Ty.dsubst1_tsubst]
        exact .papp_zero (hp.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .papp_one hp, _, _, γ => fun hΔ hγ => by
        rw [Ty.dsubst1_tsubst]
        exact .papp_one (hp.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .pathP_eta hp hq heta, _, _, γ => fun hΔ hγ => by
        have h' := heta.tsubst hΔ.dshift hγ.dshift
        simp only [Tm.tsubst, ← Tm.dshift_tsubst] at h'
        exact .pathP_eta (hp.tsubst hΔ hγ) (hq.tsubst hΔ hγ) h'
    | _, _, _, _, _, _, _, .split_l hφ hA ht hu hov, _, _, γ => fun hΔ hγ =>
        .split_l hφ (hA.tsubst hΔ hγ)
          (ht.tsubst (hΔ.faceCons _) (hγ.faceCons _))
          (hu.tsubst (hΔ.faceCons _) (hγ.faceCons _))
          (hov.tsubst ((hΔ.faceCons _).faceCons _) ((hγ.faceCons _).faceCons _))
    | _, _, _, _, _, _, _, .split_r hψ hA ht hu hov, _, _, γ => fun hΔ hγ =>
        .split_r hψ (hA.tsubst hΔ hγ)
          (ht.tsubst (hΔ.faceCons _) (hγ.faceCons _))
          (hu.tsubst (hΔ.faceCons _) (hγ.faceCons _))
          (hov.tsubst ((hΔ.faceCons _).faceCons _) ((hγ.faceCons _).faceCons _))
    | _, _, _, _, _, _, _, .com_refl hrr' hA ht hb hcap, _, _, γ => fun hΔ hγ =>
        tsubst_mk_com_refl γ hrr' (hA.tsubst hΔ.dshift hγ.dshift)
          (ht.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (hb.tsubst hΔ hγ) (hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _))
    | _, _, _, _, _, _, _, .com_face hφ hA ht hb hcap, _, _, γ => fun hΔ hγ =>
        tsubst_mk_com_face γ hφ (hA.tsubst hΔ.dshift hγ.dshift)
          (ht.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (hb.tsubst hΔ hγ) (hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _))
    | _, _, _, _, _, _, _, .com_fhcom hd hA ht hb hcap, _, _, γ => fun hΔ hγ =>
        tsubst_mk_com_fhcom γ hd (hA.tsubst hΔ hγ)
          (ht.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (hb.tsubst hΔ hγ) (hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _))
    | _, _, _, _, _, _, _, .com_pi hA hB ht hb hcap, _, _, γ => fun hΔ hγ =>
        let hA' := hA.tsubst hΔ.dshift hγ.dshift
        tsubst_mk_com_pi γ hA' (hB.tsubst (.snoc hΔ.dshift hA') (hγ.dshift.lift hΔ.dshift _ hA'))
          (ht.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _)) (hb.tsubst hΔ hγ)
          (hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _))
    | _, _, _, _, _, _, _, .com_sigma hA hB ht hb hcap, _, _, γ => fun hΔ hγ =>
        let hA' := hA.tsubst hΔ.dshift hγ.dshift
        tsubst_mk_com_sigma γ hA' (hB.tsubst (.snoc hΔ.dshift hA') (hγ.dshift.lift hΔ.dshift _ hA'))
          (ht.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _)) (hb.tsubst hΔ hγ)
          (hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _))
    | _, _, _, _, _, _, _, .com_pathP hA ha0 ha1 ht hb hcap, _, _, γ => fun hΔ hγ =>
        tsubst_mk_com_pathP γ (hA.tsubst hΔ.dshift.dshift hγ.dshift.dshift)
          (ha0.tsubst hΔ.dshift hγ.dshift) (ha1.tsubst hΔ.dshift hγ.dshift)
          (ht.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _)) (hb.tsubst hΔ hγ)
          (hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _))
    | _, _, _, _, _, _, _, .com_sum_inl hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0, _, _, γ => fun hΔ hγ =>
        tsubst_mk_com_sum_inl γ (hA.tsubst hΔ.dshift hγ.dshift) (hB.tsubst hΔ.dshift hγ.dshift)
          (ht.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (ht0.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (hteq.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (hb.tsubst hΔ hγ) (hb0.tsubst hΔ hγ) (hbeq.tsubst hΔ hγ)
          (hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (hcap0.tsubst (hΔ.faceCons _) (hγ.faceCons _))
    | _, _, _, _, _, _, _, .com_sum_inr hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0, _, _, γ => fun hΔ hγ =>
        tsubst_mk_com_sum_inr γ (hA.tsubst hΔ.dshift hγ.dshift) (hB.tsubst hΔ.dshift hγ.dshift)
          (ht.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (ht0.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (hteq.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (hb.tsubst hΔ hγ) (hb0.tsubst hΔ hγ) (hbeq.tsubst hΔ hγ)
          (hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (hcap0.tsubst (hΔ.faceCons _) (hγ.faceCons _))
    | _, _, _, _, _, _, _, .fhcom_refl hd hrr' hA ht hb hcap, _, _, γ => fun hΔ hγ =>
        tsubst_mk_fhcom_refl γ hd hrr' (hA.tsubst hΔ hγ)
          (ht.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (hb.tsubst hΔ hγ) (hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _))
    | _, _, _, _, _, _, _, .fhcom_face hd hφ hA ht hb hcap, _, _, γ => fun hΔ hγ =>
        tsubst_mk_fhcom_face γ hd hφ (hA.tsubst hΔ hγ)
          (ht.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (hb.tsubst hΔ hγ) (hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _))
    | _, _, _, _, _, _, _, .fhcom_true ht hb hteq hbeq, _, _, γ => fun hΔ hγ =>
        .fhcom_true (ht.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _)) (hb.tsubst hΔ hγ)
          (hteq.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _)) (hbeq.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .fhcom_false ht hb hteq hbeq, _, _, γ => fun hΔ hγ =>
        .fhcom_false (ht.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _)) (hb.tsubst hΔ hγ)
          (hteq.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _)) (hbeq.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .fhcom_zero ht hb hteq hbeq, _, _, γ => fun hΔ hγ =>
        .fhcom_zero (ht.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _)) (hb.tsubst hΔ hγ)
          (hteq.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _)) (hbeq.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .fhcom_succ ht ht0 hteq hb hb0 hbeq hcap hcap0, _, _, γ => fun hΔ hγ => by
        have hcap' := hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _); rw [Tm.dsubst1_tsubst] at hcap'
        have hcap0' := hcap0.tsubst (hΔ.faceCons _) (hγ.faceCons _); rw [Tm.dsubst1_tsubst] at hcap0'
        exact .fhcom_succ (ht.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (ht0.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (hteq.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (hb.tsubst hΔ hγ) (hb0.tsubst hΔ hγ) (hbeq.tsubst hΔ hγ) hcap' hcap0'
    | _, _, _, _, _, _, _, .fhcom_inl hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0, _, _, γ => fun hΔ hγ =>
        tsubst_mk_fhcom_inl γ (hA.tsubst hΔ hγ) (hB.tsubst hΔ hγ)
          (ht.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (ht0.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (hteq.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (hb.tsubst hΔ hγ) (hb0.tsubst hΔ hγ) (hbeq.tsubst hΔ hγ)
          (hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (hcap0.tsubst (hΔ.faceCons _) (hγ.faceCons _))
    | _, _, _, _, _, _, _, .fhcom_inr hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0, _, _, γ => fun hΔ hγ =>
        tsubst_mk_fhcom_inr γ (hA.tsubst hΔ hγ) (hB.tsubst hΔ hγ)
          (ht.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (ht0.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (hteq.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (hb.tsubst hΔ hγ) (hb0.tsubst hΔ hγ) (hbeq.tsubst hΔ hγ)
          (hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (hcap0.tsubst (hΔ.faceCons _) (hγ.faceCons _))
    | _, _, _, _, _, _, _, .emptyRec_cong hC ht, _, _, γ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst]
        exact .emptyRec_cong (hC.tsubst (.snoc hΔ (.empty hΔ)) (hγ.lift hΔ .empty (.empty hΔ))) (ht.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .boolRec_cong hC ht h0 h1, _, _, γ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst]
        have h0' := h0.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at h0'
        have h1' := h1.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at h1'
        exact .boolRec_cong (hC.tsubst (.snoc hΔ (.bool hΔ)) (hγ.lift hΔ .bool (.bool hΔ))) (ht.tsubst hΔ hγ) h0' h1'
    | _, _, _, _, _, _, _, .succ_cong ht, _, _, γ => fun hΔ hγ => .succ_cong (ht.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .natRec_cong hCwf hC hz hs ht, _, _, γ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst]
        have hCwf' := hCwf.tsubst (.snoc hΔ (.nat hΔ)) (hγ.lift hΔ .nat (.nat hΔ))
        have hC' := hC.tsubst (.snoc hΔ (.nat hΔ)) (hγ.lift hΔ .nat (.nat hΔ))
        have hz' := hz.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hz'
        have hs' := hs.tsubst (.snoc (.snoc hΔ (.nat hΔ)) hCwf')
          ((hγ.lift hΔ .nat (.nat hΔ)).lift (.snoc hΔ (.nat hΔ)) _ hCwf')
        change TmEq S _ _ (Tm.tsubst (TSub.lift2 γ) _) (Tm.tsubst (TSub.lift2 γ) _) (Ty.tsubst (TSub.lift2 γ) _) at hs'
        rw [Ty.natStep_tsubst] at hs'
        exact .natRec_cong hCwf' hC' hz' hs' (ht.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .inl_cong hA hB ht, _, _, γ => fun hΔ hγ => .inl_cong (hA.tsubst hΔ hγ) (hB.tsubst hΔ hγ) (ht.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .inr_cong hA hB hu, _, _, γ => fun hΔ hγ => .inr_cong (hA.tsubst hΔ hγ) (hB.tsubst hΔ hγ) (hu.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .sumRec_cong (A := A0) (B := B0) hA hB hC hu hv ht, _, _, γ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst]
        have hA' := hA.tsubst hΔ hγ
        have hB' := hB.tsubst hΔ hγ
        have hC' := hC.tsubst (.snoc hΔ (.sum hA' hB')) (hγ.lift hΔ (.sum A0 B0) (.sum hA' hB'))
        have hu' := hu.tsubst (.snoc hΔ hA') (hγ.lift hΔ A0 hA'); rw [Ty.inlSub_tsubst] at hu'
        have hv' := hv.tsubst (.snoc hΔ hB') (hγ.lift hΔ B0 hB'); rw [Ty.inrSub_tsubst] at hv'
        exact .sumRec_cong hA' hB' hC' hu' hv' (ht.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .lam_cong hAwf hA ht, _, _, γ => fun hΔ hγ =>
        let hAwf' := hAwf.tsubst hΔ hγ
        .lam_cong hAwf' (hA.tsubst hΔ hγ) (ht.tsubst (.snoc hΔ hAwf') (hγ.lift hΔ _ hAwf'))
    | _, _, _, _, _, _, _, .app_cong hf hu, _, _, γ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst]
        exact .app_cong (hf.tsubst hΔ hγ) (hu.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .pair_cong hA hB ht hu, _, _, γ => fun hΔ hγ => by
        have hA' := hA.tsubst hΔ hγ
        have hu' := hu.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hu'
        exact .pair_cong hA' (hB.tsubst (.snoc hΔ hA') (hγ.lift hΔ _ hA')) (ht.tsubst hΔ hγ) hu'
    | _, _, _, _, _, _, _, .fst_cong hp, _, _, γ => fun hΔ hγ => .fst_cong (hp.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .snd_cong hp, _, _, γ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst]
        exact .snd_cong (hp.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .plam_cong hA ht h0 h1, _, _, γ => fun hΔ hγ => by
        have hA' := hA.tsubst hΔ.dshift hγ.dshift
        have ht' := ht.tsubst hΔ.dshift hγ.dshift
        have h0' := h0.tsubst hΔ hγ; rw [Tm.dsubst1_tsubst, Ty.dsubst1_tsubst] at h0'
        have h1' := h1.tsubst hΔ hγ; rw [Tm.dsubst1_tsubst, Ty.dsubst1_tsubst] at h1'
        exact .plam_cong hA' ht' h0' h1'
    | _, _, _, _, _, _, _, .papp_cong hp hrr', _, _, γ => fun hΔ hγ => by
        rw [Ty.dsubst1_tsubst]
        exact .papp_cong (hp.tsubst hΔ hγ) hrr'
    | _, _, _, _, _, _, _, .split_cong hcov hA hφ hψ ht hu hov, _, _, γ => fun hΔ hγ =>
        .split_cong hcov (hA.tsubst hΔ hγ) hφ hψ
          (ht.tsubst (hΔ.faceCons _) (hγ.faceCons _))
          (hu.tsubst (hΔ.faceCons _) (hγ.faceCons _))
          (hov.tsubst ((hΔ.faceCons _).faceCons _) ((hγ.faceCons _).faceCons _))
    | _, _, _, _, _, _, _, .com_cong hA hr hr' hφ ht hb hcap, _, _, γ => fun hΔ hγ =>
        tsubst_mk_com_cong γ (hA.tsubst hΔ.dshift hγ.dshift) hr hr' hφ
          (ht.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (hb.tsubst hΔ hγ) (hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _))
    | _, _, _, _, _, _, _, .fhcom_cong hd1 hd2 hA hr hr' hφ ht hb hcap, _, _, γ => fun hΔ hγ =>
        tsubst_mk_fhcom_cong γ hd1 hd2 (hA.tsubst hΔ hγ) hr hr' hφ
          (ht.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (hb.tsubst hΔ hγ) (hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _))
    | _, _, _, _, _, _, _, .ann_cong hA ht, _, _, γ => fun hΔ hγ => .ann_cong (hA.tsubst hΔ hγ) (ht.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .com_glue hT hB he ht hb hcap, _, _, γ => fun hΔ hγ =>
        tsubst_mk_com_glue γ (hT.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (hB.tsubst hΔ.dshift hγ.dshift)
          (he.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (ht.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (hb.tsubst hΔ hγ) (hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _))
    | _, _, _, _, _, _, _, .com_u _ ht hb hcap, _, _, γ => fun hΔ hγ =>
        tsubst_mk_com_u γ hΔ (ht.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (hb.tsubst hΔ hγ) (hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _))
    | _, _, _, _, _, _, _, .lift_cEmpty l _, _, _, _ => fun hΔ _ => .lift_cEmpty l hΔ
    | _, _, _, _, _, _, _, .lift_cUnit l _, _, _, _ => fun hΔ _ => .lift_cUnit l hΔ
    | _, _, _, _, _, _, _, .lift_cBool l _, _, _, _ => fun hΔ _ => .lift_cBool l hΔ
    | _, _, _, _, _, _, _, .lift_cNat l _, _, _, _ => fun hΔ _ => .lift_cNat l hΔ
    | _, _, _, _, _, _, _, .lift_cU hjl _, _, _, _ => fun hΔ _ => .lift_cU hjl hΔ
    | _, _, _, _, _, _, _, .lift_cSum ha hb, _, _, _ => fun hΔ hγ => .lift_cSum (ha.tsubst hΔ hγ) (hb.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .lift_cPi (a := a0) ha hb, _, _, _ => fun hΔ hγ =>
        let ha' := ha.tsubst hΔ hγ
        .lift_cPi ha' (hb.tsubst (.snoc hΔ (.el ha')) (hγ.lift hΔ (.el a0) (.el ha')))
    | _, _, _, _, _, _, _, .lift_cSigma (a := a0) ha hb, _, _, _ => fun hΔ hγ =>
        let ha' := ha.tsubst hΔ hγ
        .lift_cSigma ha' (hb.tsubst (.snoc hΔ (.el ha')) (hγ.lift hΔ (.el a0) (.el ha')))
    | _, _, _, _, _, _, _, .lift_cPathP ha h0 h1, _, _, _ => fun hΔ hγ => by
        have ha' := ha.tsubst hΔ.dshift hγ.dshift
        have h0' := h0.tsubst hΔ hγ; change HasType S _ _ _ (.el (Tm.tsubst _ _)) at h0'; rw [Tm.dsubst1_tsubst] at h0'
        have h1' := h1.tsubst hΔ hγ; change HasType S _ _ _ (.el (Tm.tsubst _ _)) at h1'; rw [Tm.dsubst1_tsubst] at h1'
        exact .lift_cPathP ha' h0' h1'
    | _, _, _, _, _, _, _, .lift_cGlue ht hb he, _, _, _ => fun hΔ hγ => by
        have he' := he.tsubst (hΔ.faceCons _) (hγ.faceCons _); rw [equivTy_tsubst] at he'
        exact .lift_cGlue (ht.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (hb.tsubst hΔ hγ) he'
    | _, _, _, _, _, _, _, .cGlue_face hφ ht hb he, _, _, _ => fun hΔ hγ => by
        have he' := he.tsubst (hΔ.faceCons _) (hγ.faceCons _); rw [equivTy_tsubst] at he'
        exact .cGlue_face hφ (ht.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (hb.tsubst hΔ hγ) he'
    | _, _, _, _, _, _, _, .glueTm_face hφ hT hB he ht ha hbd, _, _, _ => fun hΔ hγ => by
        have he' := he.tsubst (hΔ.faceCons _) (hγ.faceCons _); rw [equivTy_tsubst] at he'
        exact .glueTm_face hφ (hT.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (hB.tsubst hΔ hγ) he'
          (ht.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (ha.tsubst hΔ hγ) (hbd.tsubst (hΔ.faceCons _) (hγ.faceCons _))
    | _, _, _, _, _, _, _, .unglue_face hφ hT hB he hg, _, _, _ => fun hΔ hγ => by
        have he' := he.tsubst (hΔ.faceCons _) (hγ.faceCons _); rw [equivTy_tsubst] at he'
        exact .unglue_face hφ (hT.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (hB.tsubst hΔ hγ) he' (hg.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .unglue_beta hT hB he ht ha hbd, _, _, _ => fun hΔ hγ => by
        have he' := he.tsubst (hΔ.faceCons _) (hγ.faceCons _); rw [equivTy_tsubst] at he'
        exact .unglue_beta (hT.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (hB.tsubst hΔ hγ) he'
          (ht.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (ha.tsubst hΔ hγ) (hbd.tsubst (hΔ.faceCons _) (hγ.faceCons _))
    | _, _, _, _, _, _, _, .glue_eta hT hB he hg1 hg2 hface hung, _, _, _ => fun hΔ hγ => by
        have he' := he.tsubst (hΔ.faceCons _) (hγ.faceCons _); rw [equivTy_tsubst] at he'
        exact .glue_eta (hT.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (hB.tsubst hΔ hγ) he'
          (hg1.tsubst hΔ hγ) (hg2.tsubst hΔ hγ) (hface.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (hung.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .cEmpty_cong _ hEq, _, _, _ => fun hΔ _ => .cEmpty_cong hΔ hEq
    | _, _, _, _, _, _, _, .cUnit_cong _ hEq, _, _, _ => fun hΔ _ => .cUnit_cong hΔ hEq
    | _, _, _, _, _, _, _, .cBool_cong _ hEq, _, _, _ => fun hΔ _ => .cBool_cong hΔ hEq
    | _, _, _, _, _, _, _, .cNat_cong _ hEq, _, _, _ => fun hΔ _ => .cNat_cong hΔ hEq
    | _, _, _, _, _, _, _, .cU_cong _ hlt hl hj, _, _, _ => fun hΔ _ => .cU_cong hΔ hlt hl hj
    | _, _, _, _, _, _, _, .cSum_cong ha hb, _, _, _ => fun hΔ hγ => .cSum_cong (ha.tsubst hΔ hγ) (hb.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .cPi_cong (a := a0) hawf ha hb, _, _, _ => fun hΔ hγ =>
        let hawf' := hawf.tsubst hΔ hγ
        .cPi_cong hawf' (ha.tsubst hΔ hγ) (hb.tsubst (.snoc hΔ (.el hawf')) (hγ.lift hΔ (.el a0) (.el hawf')))
    | _, _, _, _, _, _, _, .cSigma_cong (a := a0) hawf ha hb, _, _, _ => fun hΔ hγ =>
        let hawf' := hawf.tsubst hΔ hγ
        .cSigma_cong hawf' (ha.tsubst hΔ hγ) (hb.tsubst (.snoc hΔ (.el hawf')) (hγ.lift hΔ (.el a0) (.el hawf')))
    | _, _, _, _, _, _, _, .cPathP_cong ha h0 h1, _, _, _ => fun hΔ hγ => by
        have ha' := ha.tsubst hΔ.dshift hγ.dshift
        have h0' := h0.tsubst hΔ hγ; change TmEq S _ _ _ _ (.el (Tm.tsubst _ _)) at h0'; rw [Tm.dsubst1_tsubst] at h0'
        have h1' := h1.tsubst hΔ hγ; change TmEq S _ _ _ _ (.el (Tm.tsubst _ _)) at h1'; rw [Tm.dsubst1_tsubst] at h1'
        exact .cPathP_cong ha' h0' h1'
    | _, _, _, _, _, _, _, .cGlue_cong hφ ht hb he, _, _, _ => fun hΔ hγ => by
        have he' := he.tsubst (hΔ.faceCons _) (hγ.faceCons _); rw [equivTy_tsubst] at he'
        exact .cGlue_cong hφ (ht.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (hb.tsubst hΔ hγ) he'
    | _, _, _, _, _, _, _, .lift_cong ha, _, _, _ => fun hΔ hγ => .lift_cong (ha.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .glueTm_cong hφ hT hB he ht ha hbd, _, _, _ => fun hΔ hγ => by
        have he' := he.tsubst (hΔ.faceCons _) (hγ.faceCons _); rw [equivTy_tsubst] at he'
        exact .glueTm_cong hφ (hT.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (hB.tsubst hΔ hγ) he'
          (ht.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (ha.tsubst hΔ hγ) (hbd.tsubst (hΔ.faceCons _) (hγ.faceCons _))
    | _, _, _, _, _, _, _, .unglue_cong hφ hT hB he hg, _, _, _ => fun hΔ hγ => by
        have he' := he.tsubst (hΔ.faceCons _) (hγ.faceCons _); rw [equivTy_tsubst] at he'
        exact .unglue_cong hφ (hT.tsubst (hΔ.faceCons _) (hγ.faceCons _)) (hB.tsubst hΔ hγ) he' (hg.tsubst hΔ hγ)
    | _, _, Φ, Γ, _, _, _, .listRec_nil (A := A0) (C := C0) hA hC hz hc, _, Δ, γ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst]
        have hA' := hA.tsubst hΔ hγ
        have hA's := hA'.tshift hΔ hA'
        have hΔ2 : CtxWf S Φ (.snoc (.snoc Δ (A0.tsubst γ)) (.list (A0.tsubst γ).tshift)) :=
          .snoc (.snoc hΔ hA') (.list hA's)
        have hC' := hC.tsubst (.snoc hΔ (.list hA')) (hγ.lift hΔ (.list A0) (.list hA'))
        have hCm := hC'.tren hΔ2 (RenValid.listMotive Δ (A0.tsubst γ))
        have hz' := hz.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hz'
        have hγ2 : SubValid S Φ (.snoc (.snoc Δ (A0.tsubst γ)) (.list (A0.tsubst γ).tshift))
            (.snoc (.snoc Γ A0) (.list A0.tshift)) (TSub.lift2 γ) := by
          have h := (hγ.lift hΔ A0 hA').lift (.snoc hΔ hA') (.list A0.tshift) (by
            simpa only [Ty.tsubst, Ty.tshift_tsubst] using TyWf.list hA's)
          simpa only [TSub.lift2, Ty.tsubst, Ty.tshift_tsubst] using h
        have hγ3 : SubValid S Φ (.snoc (.snoc (.snoc Δ (A0.tsubst γ)) (.list (A0.tsubst γ).tshift)) ((C0.tsubst (TSub.lift γ)).tren TRen.listMotive))
            (.snoc (.snoc (.snoc Γ A0) (.list A0.tshift)) (C0.tren TRen.listMotive)) (TSub.lift3 γ) := by
          have h := hγ2.lift hΔ2 (C0.tren TRen.listMotive) (by
            simpa only [Ty.listMotive_tsubst] using hCm)
          simpa only [TSub.lift3, Ty.listMotive_tsubst] using h
        have hc' := hc.tsubst (.snoc hΔ2 hCm) hγ3; rw [Ty.listStep_tsubst] at hc'
        exact .listRec_nil hA' hC' hz' hc'
    | _, _, Φ, Γ, _, _, _, .listRec_cons (A := A0) (C := C0) hA hC hz hc hh ht, _, Δ, γ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst, Tm.tsubst3_tsubst]
        have hA' := hA.tsubst hΔ hγ
        have hA's := hA'.tshift hΔ hA'
        have hΔ2 : CtxWf S Φ (.snoc (.snoc Δ (A0.tsubst γ)) (.list (A0.tsubst γ).tshift)) :=
          .snoc (.snoc hΔ hA') (.list hA's)
        have hC' := hC.tsubst (.snoc hΔ (.list hA')) (hγ.lift hΔ (.list A0) (.list hA'))
        have hCm := hC'.tren hΔ2 (RenValid.listMotive Δ (A0.tsubst γ))
        have hz' := hz.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hz'
        have hγ2 : SubValid S Φ (.snoc (.snoc Δ (A0.tsubst γ)) (.list (A0.tsubst γ).tshift))
            (.snoc (.snoc Γ A0) (.list A0.tshift)) (TSub.lift2 γ) := by
          have h := (hγ.lift hΔ A0 hA').lift (.snoc hΔ hA') (.list A0.tshift) (by
            simpa only [Ty.tsubst, Ty.tshift_tsubst] using TyWf.list hA's)
          simpa only [TSub.lift2, Ty.tsubst, Ty.tshift_tsubst] using h
        have hγ3 : SubValid S Φ (.snoc (.snoc (.snoc Δ (A0.tsubst γ)) (.list (A0.tsubst γ).tshift)) ((C0.tsubst (TSub.lift γ)).tren TRen.listMotive))
            (.snoc (.snoc (.snoc Γ A0) (.list A0.tshift)) (C0.tren TRen.listMotive)) (TSub.lift3 γ) := by
          have h := hγ2.lift hΔ2 (C0.tren TRen.listMotive) (by
            simpa only [Ty.listMotive_tsubst] using hCm)
          simpa only [TSub.lift3, Ty.listMotive_tsubst] using h
        have hc' := hc.tsubst (.snoc hΔ2 hCm) hγ3; rw [Ty.listStep_tsubst] at hc'
        exact .listRec_cons hA' hC' hz' hc' (hh.tsubst hΔ hγ) (ht.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .com_list_nil hA ht hteq hb hbeq, _, _, γ => fun hΔ hγ =>
        tsubst_mk_com_list_nil γ (hA.tsubst hΔ.dshift hγ.dshift)
          (ht.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (hteq.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (hb.tsubst hΔ hγ) (hbeq.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .com_list_cons hA ht hth htt hteq hb hbh hbt hbeq hcap hcaph hcapt, _, _, γ => fun hΔ hγ =>
        tsubst_mk_com_list_cons γ (hA.tsubst hΔ.dshift hγ.dshift)
          (ht.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (hth.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (htt.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (hteq.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (hb.tsubst hΔ hγ) (hbh.tsubst hΔ hγ) (hbt.tsubst hΔ hγ) (hbeq.tsubst hΔ hγ)
          (hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _))
          (hcaph.tsubst (hΔ.faceCons _) (hγ.faceCons _))
          (hcapt.tsubst (hΔ.faceCons _) (hγ.faceCons _))
    | _, _, _, _, _, _, _, .fhcom_nil hA ht hteq hb hbeq, _, _, γ => fun hΔ hγ =>
        tsubst_mk_fhcom_nil γ (hA.tsubst hΔ hγ)
          (ht.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (hteq.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (hb.tsubst hΔ hγ) (hbeq.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .fhcom_cons hA ht hth htt hteq hb hbh hbt hbeq hcap hcaph hcapt, _, _, γ => fun hΔ hγ =>
        tsubst_mk_fhcom_cons γ (hA.tsubst hΔ hγ)
          (ht.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (hth.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (htt.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (hteq.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _))
          (hb.tsubst hΔ hγ) (hbh.tsubst hΔ hγ) (hbt.tsubst hΔ hγ) (hbeq.tsubst hΔ hγ)
          (hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _))
          (hcaph.tsubst (hΔ.faceCons _) (hγ.faceCons _))
          (hcapt.tsubst (hΔ.faceCons _) (hγ.faceCons _))
    | _, _, _, _, _, _, _, .lift_cList ha, _, _, _ => fun hΔ hγ => .lift_cList (ha.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .cons_cong hh ht, _, _, _ => fun hΔ hγ => .cons_cong (hh.tsubst hΔ hγ) (ht.tsubst hΔ hγ)
    | _, _, Φ, Γ, _, _, _, .listRec_cong (A := A0) (C := C0) hA hCwf hC hz hc hxs, _, Δ, γ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst]
        have hA' := hA.tsubst hΔ hγ
        have hA's := hA'.tshift hΔ hA'
        have hΔ2 : CtxWf S Φ (.snoc (.snoc Δ (A0.tsubst γ)) (.list (A0.tsubst γ).tshift)) :=
          .snoc (.snoc hΔ hA') (.list hA's)
        have hCwf' := hCwf.tsubst (.snoc hΔ (.list hA')) (hγ.lift hΔ (.list A0) (.list hA'))
        have hC' := hC.tsubst (.snoc hΔ (.list hA')) (hγ.lift hΔ (.list A0) (.list hA'))
        have hCm := hCwf'.tren hΔ2 (RenValid.listMotive Δ (A0.tsubst γ))
        have hz' := hz.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hz'
        have hγ2 : SubValid S Φ (.snoc (.snoc Δ (A0.tsubst γ)) (.list (A0.tsubst γ).tshift))
            (.snoc (.snoc Γ A0) (.list A0.tshift)) (TSub.lift2 γ) := by
          have h := (hγ.lift hΔ A0 hA').lift (.snoc hΔ hA') (.list A0.tshift) (by
            simpa only [Ty.tsubst, Ty.tshift_tsubst] using TyWf.list hA's)
          simpa only [TSub.lift2, Ty.tsubst, Ty.tshift_tsubst] using h
        have hγ3 : SubValid S Φ (.snoc (.snoc (.snoc Δ (A0.tsubst γ)) (.list (A0.tsubst γ).tshift)) ((C0.tsubst (TSub.lift γ)).tren TRen.listMotive))
            (.snoc (.snoc (.snoc Γ A0) (.list A0.tshift)) (C0.tren TRen.listMotive)) (TSub.lift3 γ) := by
          have h := hγ2.lift hΔ2 (C0.tren TRen.listMotive) (by
            simpa only [Ty.listMotive_tsubst] using hCm)
          simpa only [TSub.lift3, Ty.listMotive_tsubst] using h
        have hc' := hc.tsubst (.snoc hΔ2 hCm) hγ3; rw [Ty.listStep_tsubst] at hc'
        exact .listRec_cong hA' hCwf' hC' hz' hc' (hxs.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .cList_cong ha, _, _, _ => fun hΔ hγ => .cList_cong (ha.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .loop_zero _, _, _, _ => fun hΔ _ => .loop_zero hΔ
    | _, _, _, _, _, _, _, .loop_one _, _, _, _ => fun hΔ _ => .loop_one hΔ
    | _, _, _, _, _, _, _, .loop_cong _ hrr', _, _, _ => fun hΔ _ => .loop_cong hΔ hrr'
    | _, _, _, _, _, _, _, .s1Rec_base hC hb hl hl0 hl1, _, _, γ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst]
        have hC' := hC.tsubst (.snoc hΔ (.s1 hΔ)) (hγ.lift hΔ .s1 (.s1 hΔ))
        have hb' := hb.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hb'
        have hl' := hl.tsubst hΔ.dshift hγ.dshift
        rw [Ty.tsubst1_tsubst, ← tsub_dshift_lift, ← Ty.dshift_tsubst] at hl'
        have hl0' := hl0.tsubst hΔ hγ; rw [Tm.dsubst1_tsubst, Ty.tsubst1_tsubst] at hl0'
        have hl1' := hl1.tsubst hΔ hγ; rw [Tm.dsubst1_tsubst, Ty.tsubst1_tsubst] at hl1'
        exact .s1Rec_base hC' hb' hl' hl0' hl1'
    | _, _, _, _, _, _, _, .s1Rec_loop r hC hb hl hl0 hl1, _, _, γ => fun hΔ hγ => by
        rw [Tm.dsubst1_tsubst, Ty.tsubst1_tsubst]
        have hC' := hC.tsubst (.snoc hΔ (.s1 hΔ)) (hγ.lift hΔ .s1 (.s1 hΔ))
        have hb' := hb.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hb'
        have hl' := hl.tsubst hΔ.dshift hγ.dshift
        rw [Ty.tsubst1_tsubst, ← tsub_dshift_lift, ← Ty.dshift_tsubst] at hl'
        have hl0' := hl0.tsubst hΔ hγ; rw [Tm.dsubst1_tsubst, Ty.tsubst1_tsubst] at hl0'
        have hl1' := hl1.tsubst hΔ hγ; rw [Tm.dsubst1_tsubst, Ty.tsubst1_tsubst] at hl1'
        exact .s1Rec_loop r hC' hb' hl' hl0' hl1'
    | _, _, _, _, _, _, _, .s1Rec_fhcom hC hb hl hl0 hl1 ht ha hcap, _, _, γ => fun hΔ hγ => by
        rw [s1RecFhcomReduct_tsubst, Ty.tsubst1_tsubst]
        have hC' := hC.tsubst (.snoc hΔ (.s1 hΔ)) (hγ.lift hΔ .s1 (.s1 hΔ))
        have hb' := hb.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hb'
        have hl' := hl.tsubst hΔ.dshift hγ.dshift
        rw [Ty.tsubst1_tsubst, ← tsub_dshift_lift, ← Ty.dshift_tsubst] at hl'
        have hl0' := hl0.tsubst hΔ hγ; rw [Tm.dsubst1_tsubst, Ty.tsubst1_tsubst] at hl0'
        have hl1' := hl1.tsubst hΔ hγ; rw [Tm.dsubst1_tsubst, Ty.tsubst1_tsubst] at hl1'
        have ht' := ht.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _)
        have hcap' := hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _); rw [Tm.dsubst1_tsubst] at hcap'
        exact .s1Rec_fhcom hC' hb' hl' hl0' hl1' ht' (ha.tsubst hΔ hγ) hcap'
    | _, _, _, _, _, _, _, .lift_cS1 l _, _, _, _ => fun hΔ _ => .lift_cS1 l hΔ
    | _, _, _, _, _, _, _, .cS1_cong _ hEq, _, _, _ => fun hΔ _ => .cS1_cong hΔ hEq
    | _, _, _, _, _, _, _, .s1Rec_cong hCwf hC hb hl hl0 hl1 hx, _, _, γ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst]
        have hCwf' := hCwf.tsubst (.snoc hΔ (.s1 hΔ)) (hγ.lift hΔ .s1 (.s1 hΔ))
        have hC' := hC.tsubst (.snoc hΔ (.s1 hΔ)) (hγ.lift hΔ .s1 (.s1 hΔ))
        have hb' := hb.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hb'
        have hl' := hl.tsubst hΔ.dshift hγ.dshift
        rw [Ty.tsubst1_tsubst, ← tsub_dshift_lift, ← Ty.dshift_tsubst] at hl'
        have hl0_t := hl0.tsubst hΔ hγ; rw [Tm.dsubst1_tsubst, Ty.tsubst1_tsubst] at hl0_t
        have hl1_t := hl1.tsubst hΔ hγ; rw [Tm.dsubst1_tsubst, Ty.tsubst1_tsubst] at hl1_t
        exact .s1Rec_cong hCwf' hC' hb' hl' hl0_t hl1_t (hx.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .merid_zero ha, _, _, _ => fun hΔ hγ => .merid_zero (ha.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .merid_one ha, _, _, _ => fun hΔ hγ => .merid_one (ha.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .merid_cong ha hrr', _, _, _ => fun hΔ hγ => .merid_cong (ha.tsubst hΔ hγ) hrr'
    | _, _, Φ, Γ, _, _, _, .suspRec_north (A := A0) hA hC hn hs hm hm0 hm1, _, Δ, γ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst]
        have hA' := hA.tsubst hΔ hγ
        have hC' := hC.tsubst (.snoc hΔ (.susp hA')) (hγ.lift hΔ (.susp A0) (.susp hA'))
        have hn' := hn.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hn'
        have hs' := hs.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hs'
        have hγA : SubValid S Φ.dshift (.snoc Δ.dshift (A0.tsubst γ).dshift)
            (.snoc Γ.dshift A0.dshift) (TSub.lift (TSub.dshift γ)) := by
          have h := hγ.dshift.lift hΔ.dshift A0.dshift (by rw [← Ty.dshift_tsubst]; exact hA'.dshift)
          simpa only [← Ty.dshift_tsubst] using h
        have hm' := hm.tsubst (.snoc hΔ.dshift hA'.dshift) hγA
        rw [Ty.suspMerid_tsubst] at hm'
        have hm0' := hm0.tsubst (.snoc hΔ hA') (hγ.lift hΔ A0 hA')
        rw [Tm.dsubst1_tsubst, tsub_dshift_lift, ← Tm.tshift_tsubst, ← Ty.tshift_tsubst, Ty.tsubst1_tsubst] at hm0'
        have hm1' := hm1.tsubst (.snoc hΔ hA') (hγ.lift hΔ A0 hA')
        rw [Tm.dsubst1_tsubst, tsub_dshift_lift, ← Tm.tshift_tsubst, ← Ty.tshift_tsubst, Ty.tsubst1_tsubst] at hm1'
        exact .suspRec_north hA' hC' hn' hs' hm' hm0' hm1'
    | _, _, Φ, Γ, _, _, _, .suspRec_south (A := A0) hA hC hn hs hm hm0 hm1, _, Δ, γ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst]
        have hA' := hA.tsubst hΔ hγ
        have hC' := hC.tsubst (.snoc hΔ (.susp hA')) (hγ.lift hΔ (.susp A0) (.susp hA'))
        have hn' := hn.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hn'
        have hs' := hs.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hs'
        have hγA : SubValid S Φ.dshift (.snoc Δ.dshift (A0.tsubst γ).dshift)
            (.snoc Γ.dshift A0.dshift) (TSub.lift (TSub.dshift γ)) := by
          have h := hγ.dshift.lift hΔ.dshift A0.dshift (by rw [← Ty.dshift_tsubst]; exact hA'.dshift)
          simpa only [← Ty.dshift_tsubst] using h
        have hm' := hm.tsubst (.snoc hΔ.dshift hA'.dshift) hγA
        rw [Ty.suspMerid_tsubst] at hm'
        have hm0' := hm0.tsubst (.snoc hΔ hA') (hγ.lift hΔ A0 hA')
        rw [Tm.dsubst1_tsubst, tsub_dshift_lift, ← Tm.tshift_tsubst, ← Ty.tshift_tsubst, Ty.tsubst1_tsubst] at hm0'
        have hm1' := hm1.tsubst (.snoc hΔ hA') (hγ.lift hΔ A0 hA')
        rw [Tm.dsubst1_tsubst, tsub_dshift_lift, ← Tm.tshift_tsubst, ← Ty.tshift_tsubst, Ty.tsubst1_tsubst] at hm1'
        exact .suspRec_south hA' hC' hn' hs' hm' hm0' hm1'
    | _, _, Φ, Γ, _, _, _, .suspRec_merid (A := A0) r hA hC hn hs hm hm0 hm1 ha, _, Δ, γ => fun hΔ hγ => by
        rw [Tm.tsubst1_tsubst, Tm.dsubst1_tsubst, tsub_dshift_lift, Ty.tsubst1_tsubst]
        have hA' := hA.tsubst hΔ hγ
        have hC' := hC.tsubst (.snoc hΔ (.susp hA')) (hγ.lift hΔ (.susp A0) (.susp hA'))
        have hn' := hn.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hn'
        have hs' := hs.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hs'
        have hγA : SubValid S Φ.dshift (.snoc Δ.dshift (A0.tsubst γ).dshift)
            (.snoc Γ.dshift A0.dshift) (TSub.lift (TSub.dshift γ)) := by
          have h := hγ.dshift.lift hΔ.dshift A0.dshift (by rw [← Ty.dshift_tsubst]; exact hA'.dshift)
          simpa only [← Ty.dshift_tsubst] using h
        have hm' := hm.tsubst (.snoc hΔ.dshift hA'.dshift) hγA
        rw [Ty.suspMerid_tsubst] at hm'
        have hm0' := hm0.tsubst (.snoc hΔ hA') (hγ.lift hΔ A0 hA')
        rw [Tm.dsubst1_tsubst, tsub_dshift_lift, ← Tm.tshift_tsubst, ← Ty.tshift_tsubst, Ty.tsubst1_tsubst] at hm0'
        have hm1' := hm1.tsubst (.snoc hΔ hA') (hγ.lift hΔ A0 hA')
        rw [Tm.dsubst1_tsubst, tsub_dshift_lift, ← Tm.tshift_tsubst, ← Ty.tshift_tsubst, Ty.tsubst1_tsubst] at hm1'
        exact .suspRec_merid r hA' hC' hn' hs' hm' hm0' hm1' (ha.tsubst hΔ hγ)
    | _, _, Φ, Γ, _, _, _, .suspRec_fhcom (A := A0) hA hC hn hs hm hm0 hm1 ht ha hcap, _, Δ, γ => fun hΔ hγ => by
        rw [suspRecFhcomReduct_tsubst, Ty.tsubst1_tsubst]
        have hA' := hA.tsubst hΔ hγ
        have hC' := hC.tsubst (.snoc hΔ (.susp hA')) (hγ.lift hΔ (.susp A0) (.susp hA'))
        have hn' := hn.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hn'
        have hs' := hs.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hs'
        have hγA : SubValid S Φ.dshift (.snoc Δ.dshift (A0.tsubst γ).dshift)
            (.snoc Γ.dshift A0.dshift) (TSub.lift (TSub.dshift γ)) := by
          have h := hγ.dshift.lift hΔ.dshift A0.dshift (by rw [← Ty.dshift_tsubst]; exact hA'.dshift)
          simpa only [← Ty.dshift_tsubst] using h
        have hm' := hm.tsubst (.snoc hΔ.dshift hA'.dshift) hγA
        rw [Ty.suspMerid_tsubst] at hm'
        have hm0' := hm0.tsubst (.snoc hΔ hA') (hγ.lift hΔ A0 hA')
        rw [Tm.dsubst1_tsubst, tsub_dshift_lift, ← Tm.tshift_tsubst, ← Ty.tshift_tsubst, Ty.tsubst1_tsubst] at hm0'
        have hm1' := hm1.tsubst (.snoc hΔ hA') (hγ.lift hΔ A0 hA')
        rw [Tm.dsubst1_tsubst, tsub_dshift_lift, ← Tm.tshift_tsubst, ← Ty.tshift_tsubst, Ty.tsubst1_tsubst] at hm1'
        have ht' := ht.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _)
        rw [Ty.tsubst, ← Ty.dshift_tsubst] at ht'
        have hcap' := hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _); rw [Tm.dsubst1_tsubst] at hcap'
        exact .suspRec_fhcom hA' hC' hn' hs' hm' hm0' hm1' ht' (ha.tsubst hΔ hγ) hcap'
    | _, _, Φ, Γ, _, _, _, .suspRec_cong (A := A0) hA hCwf hC hn hs hm hm0 hm1 hx, _, Δ, γ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst]
        have hA' := hA.tsubst hΔ hγ
        have hCwf' := hCwf.tsubst (.snoc hΔ (.susp hA')) (hγ.lift hΔ (.susp A0) (.susp hA'))
        have hC' := hC.tsubst (.snoc hΔ (.susp hA')) (hγ.lift hΔ (.susp A0) (.susp hA'))
        have hn' := hn.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hn'
        have hs' := hs.tsubst hΔ hγ; rw [Ty.tsubst1_tsubst] at hs'
        have hγA : SubValid S Φ.dshift (.snoc Δ.dshift (A0.tsubst γ).dshift)
            (.snoc Γ.dshift A0.dshift) (TSub.lift (TSub.dshift γ)) := by
          have h := hγ.dshift.lift hΔ.dshift A0.dshift (by rw [← Ty.dshift_tsubst]; exact hA'.dshift)
          simpa only [← Ty.dshift_tsubst] using h
        have hm' := hm.tsubst (.snoc hΔ.dshift hA'.dshift) hγA
        rw [Ty.suspMerid_tsubst] at hm'
        have hm0' := hm0.tsubst (.snoc hΔ hA') (hγ.lift hΔ A0 hA')
        rw [Tm.dsubst1_tsubst, tsub_dshift_lift, ← Tm.tshift_tsubst, ← Ty.tshift_tsubst, Ty.tsubst1_tsubst] at hm0'
        have hm1' := hm1.tsubst (.snoc hΔ hA') (hγ.lift hΔ A0 hA')
        rw [Tm.dsubst1_tsubst, tsub_dshift_lift, ← Tm.tshift_tsubst, ← Ty.tshift_tsubst, Ty.tsubst1_tsubst] at hm1'
        exact .suspRec_cong hA' hCwf' hC' hn' hs' hm' hm0' hm1' (hx.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .coeSusp_refl hrr' hA hb, _, _, γ => fun hΔ hγ => by
        simp only [Ty.tsubst, Ty.dsubst1_tsubst]
        have hb' := hb.tsubst hΔ hγ; simp only [Ty.tsubst, Ty.dsubst1_tsubst] at hb'
        exact .coeSusp_refl hrr' (hA.tsubst hΔ.dshift hγ.dshift) hb'
    | _, _, _, _, _, _, _, .coeSusp_north hA, _, _, γ => fun hΔ hγ => by
        simp only [Ty.tsubst, Ty.dsubst1_tsubst]
        exact .coeSusp_north (hA.tsubst hΔ.dshift hγ.dshift)
    | _, _, _, _, _, _, _, .coeSusp_south hA, _, _, γ => fun hΔ hγ => by
        simp only [Ty.tsubst, Ty.dsubst1_tsubst]
        exact .coeSusp_south (hA.tsubst hΔ.dshift hγ.dshift)
    | _, _, _, _, _, _, _, .coeSusp_merid hA ha, _, _, γ => fun hΔ hγ => by
        simp only [Tm.tsubst, Tm.coe, Ty.tsubst, Ty.dsubst1_tsubst]
        have ha' := ha.tsubst hΔ hγ; rw [Ty.dsubst1_tsubst] at ha'
        exact .coeSusp_merid (hA.tsubst hΔ.dshift hγ.dshift) ha'
    | _, _, _, _, _, _, _, .coeSusp_fhcom hA hv hc hcap, _, _, γ => fun hΔ hγ => by
        rw [coeSuspFhcomReduct_tsubst]
        simp only [Tm.tsubst, Ty.tsubst, Ty.dsubst1_tsubst]
        have hv' := hv.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _)
        rw [Ty.tsubst, ← Ty.dshift_tsubst, Ty.dsubst1_tsubst] at hv'
        have hc' := hc.tsubst hΔ hγ; simp only [Ty.tsubst, Ty.dsubst1_tsubst] at hc'
        have hcap' := hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _)
        simp only [Tm.dsubst1_tsubst, Ty.tsubst, Ty.dsubst1_tsubst] at hcap'
        exact .coeSusp_fhcom (hA.tsubst hΔ.dshift hγ.dshift) hv' hc' hcap'
    | _, _, _, _, _, _, _, .coeSusp_cong hA hr hr' hb, _, _, γ => fun hΔ hγ => by
        simp only [Ty.tsubst, Ty.dsubst1_tsubst]
        have hb' := hb.tsubst hΔ hγ; simp only [Ty.tsubst, Ty.dsubst1_tsubst] at hb'
        exact .coeSusp_cong (hA.tsubst hΔ.dshift hγ.dshift) hr hr' hb'
    | _, _, _, _, _, _, _, .com_susp hA hu hb hcap, _, _, γ => fun hΔ hγ => by
        rw [comSuspReduct_tsubst]
        simp only [Tm.tsubst, Ty.tsubst, Ty.dsubst1_tsubst]
        have hu' := hu.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _)
        have hb' := hb.tsubst hΔ hγ; simp only [Ty.tsubst, Ty.dsubst1_tsubst] at hb'
        have hcap' := hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _)
        simp only [Tm.dsubst1_tsubst, Ty.tsubst, Ty.dsubst1_tsubst] at hcap'
        exact .com_susp (hA.tsubst hΔ.dshift hγ.dshift) hu' hb' hcap'
    | _, _, _, _, _, _, _, .lift_cSusp ha, _, _, _ => fun hΔ hγ => .lift_cSusp (ha.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .cSusp_cong ha, _, _, _ => fun hΔ hγ => .cSusp_cong (ha.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .inTrunc_cong ha, _, _, _ => fun hΔ hγ => .inTrunc_cong (ha.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .squash_zero hx hy, _, _, _ => fun hΔ hγ =>
        .squash_zero (hx.tsubst hΔ hγ) (hy.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .squash_one hx hy, _, _, _ => fun hΔ hγ =>
        .squash_one (hx.tsubst hΔ hγ) (hy.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .squash_cong hx hy hrr', _, _, _ => fun hΔ hγ =>
        .squash_cong (hx.tsubst hΔ hγ) (hy.tsubst hΔ hγ) hrr'
    | _, _, _, _, _, _, _, .truncRec_inTrunc (A := A0) hA hC hf hsq ha, _, _, γ => fun hΔ hγ => by
        rw [Tm.tsubst1_tsubst, Ty.tsubst1_tsubst]
        have hA' := hA.tsubst hΔ hγ
        have hC' := hC.tsubst (.snoc hΔ (.trunc hA')) (hγ.lift hΔ (.trunc A0) (.trunc hA'))
        have hf' := hf.tsubst (.snoc hΔ hA') (hγ.lift hΔ A0 hA'); rw [Ty.inTruncSub_tsubst] at hf'
        have hsq' := hsq.tsubst hΔ hγ; rw [truncSqTy_tsubst] at hsq'
        exact .truncRec_inTrunc hA' hC' hf' hsq' (ha.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .truncRec_squash (A := A0) r hA hC hf hsq hx hy, _, _, γ => fun hΔ hγ => by
        rw [truncRecSquashReduct_tsubst, Ty.tsubst1_tsubst]
        have hA' := hA.tsubst hΔ hγ
        have hC' := hC.tsubst (.snoc hΔ (.trunc hA')) (hγ.lift hΔ (.trunc A0) (.trunc hA'))
        have hf' := hf.tsubst (.snoc hΔ hA') (hγ.lift hΔ A0 hA'); rw [Ty.inTruncSub_tsubst] at hf'
        have hsq' := hsq.tsubst hΔ hγ; rw [truncSqTy_tsubst] at hsq'
        exact .truncRec_squash r hA' hC' hf' hsq' (hx.tsubst hΔ hγ) (hy.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .truncRec_fhcom (A := A0) hA hC hf hsq ht ha hcap, _, _, γ => fun hΔ hγ => by
        rw [truncRecFhcomReduct_tsubst, Ty.tsubst1_tsubst]
        have hA' := hA.tsubst hΔ hγ
        have hC' := hC.tsubst (.snoc hΔ (.trunc hA')) (hγ.lift hΔ (.trunc A0) (.trunc hA'))
        have hf' := hf.tsubst (.snoc hΔ hA') (hγ.lift hΔ A0 hA'); rw [Ty.inTruncSub_tsubst] at hf'
        have hsq' := hsq.tsubst hΔ hγ; rw [truncSqTy_tsubst] at hsq'
        have ht' := ht.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _)
        rw [Ty.tsubst, ← Ty.dshift_tsubst] at ht'
        have hcap' := hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _); rw [Tm.dsubst1_tsubst] at hcap'
        exact .truncRec_fhcom hA' hC' hf' hsq' ht' (ha.tsubst hΔ hγ) hcap'
    | _, _, _, _, _, _, _, .truncRec_cong (A := A0) hA hCwf hC hf hsq hx, _, _, γ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst]
        have hA' := hA.tsubst hΔ hγ
        have hCwf' := hCwf.tsubst (.snoc hΔ (.trunc hA')) (hγ.lift hΔ (.trunc A0) (.trunc hA'))
        have hC' := hC.tsubst (.snoc hΔ (.trunc hA')) (hγ.lift hΔ (.trunc A0) (.trunc hA'))
        have hf' := hf.tsubst (.snoc hΔ hA') (hγ.lift hΔ A0 hA'); rw [Ty.inTruncSub_tsubst] at hf'
        have hsq' := hsq.tsubst hΔ hγ; rw [truncSqTy_tsubst] at hsq'
        exact .truncRec_cong hA' hCwf' hC' hf' hsq' (hx.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .coeTrunc_refl hrr' hA hb, _, _, γ => fun hΔ hγ => by
        simp only [Ty.tsubst, Ty.dsubst1_tsubst]
        have hb' := hb.tsubst hΔ hγ; simp only [Ty.tsubst, Ty.dsubst1_tsubst] at hb'
        exact .coeTrunc_refl hrr' (hA.tsubst hΔ.dshift hγ.dshift) hb'
    | _, _, _, _, _, _, _, .coeTrunc_inTrunc hA ha, _, _, γ => fun hΔ hγ => by
        simp only [Tm.tsubst, Tm.coe, Ty.tsubst, Ty.dsubst1_tsubst]
        have ha' := ha.tsubst hΔ hγ; rw [Ty.dsubst1_tsubst] at ha'
        exact .coeTrunc_inTrunc (hA.tsubst hΔ.dshift hγ.dshift) ha'
    | _, _, _, _, _, _, _, .coeTrunc_squash hA hx hy, _, _, γ => fun hΔ hγ => by
        simp only [Tm.tsubst, Ty.tsubst, Ty.dsubst1_tsubst]
        have hx' := hx.tsubst hΔ hγ; simp only [Ty.tsubst, Ty.dsubst1_tsubst] at hx'
        have hy' := hy.tsubst hΔ hγ; simp only [Ty.tsubst, Ty.dsubst1_tsubst] at hy'
        exact .coeTrunc_squash (hA.tsubst hΔ.dshift hγ.dshift) hx' hy'
    | _, _, _, _, _, _, _, .coeTrunc_fhcom hA hv hc hcap, _, _, γ => fun hΔ hγ => by
        rw [coeTruncFhcomReduct_tsubst]
        simp only [Tm.tsubst, Ty.tsubst, Ty.dsubst1_tsubst]
        have hv' := hv.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _)
        rw [Ty.tsubst, ← Ty.dshift_tsubst, Ty.dsubst1_tsubst] at hv'
        have hc' := hc.tsubst hΔ hγ; simp only [Ty.tsubst, Ty.dsubst1_tsubst] at hc'
        have hcap' := hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _)
        simp only [Tm.dsubst1_tsubst, Ty.tsubst, Ty.dsubst1_tsubst] at hcap'
        exact .coeTrunc_fhcom (hA.tsubst hΔ.dshift hγ.dshift) hv' hc' hcap'
    | _, _, _, _, _, _, _, .coeTrunc_cong hA hr hr' hb, _, _, γ => fun hΔ hγ => by
        simp only [Ty.tsubst, Ty.dsubst1_tsubst]
        have hb' := hb.tsubst hΔ hγ; simp only [Ty.tsubst, Ty.dsubst1_tsubst] at hb'
        exact .coeTrunc_cong (hA.tsubst hΔ.dshift hγ.dshift) hr hr' hb'
    | _, _, _, _, _, _, _, .com_trunc hA hu hb hcap, _, _, γ => fun hΔ hγ => by
        rw [comTruncReduct_tsubst]
        simp only [Tm.tsubst, Ty.tsubst, Ty.dsubst1_tsubst]
        have hu' := hu.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _)
        have hb' := hb.tsubst hΔ hγ; simp only [Ty.tsubst, Ty.dsubst1_tsubst] at hb'
        have hcap' := hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _)
        simp only [Tm.dsubst1_tsubst, Ty.tsubst, Ty.dsubst1_tsubst] at hcap'
        exact .com_trunc (hA.tsubst hΔ.dshift hγ.dshift) hu' hb' hcap'
    | _, _, _, _, _, _, _, .lift_cTrunc ha, _, _, _ => fun hΔ hγ => .lift_cTrunc (ha.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .cTrunc_cong ha, _, _, _ => fun hΔ hγ => .cTrunc_cong (ha.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .id_inj_left h, _, _, _ => fun hΔ hγ => .id_inj_left (h.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .id_inj_right h, _, _, _ => fun hΔ hγ => .id_inj_right (h.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .idIn_cong hA h0 h1 hφ hp hc, _, _, γ => fun hΔ hγ => by
        have hp' := hp.tsubst hΔ hγ; simp only [Ty.tsubst, ← Ty.dshift_tsubst] at hp'
        have hc' := hc.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _)
        simp only [Tm.tsubst, ← Tm.dshift_tsubst, ← Ty.dshift_tsubst] at hc'
        exact .idIn_cong (hA.tsubst hΔ hγ) (h0.tsubst hΔ hγ) (h1.tsubst hΔ hγ) hφ hp' hc'
    | _, _, Φ, Γ, _, _, _, .idRec_idIn (A := A0) (a0 := a0) hA h0 h1 hC hd hp hc, _, Δ, γ => fun hΔ hγ => by
        rw [idRecIdInReduct_tsubst, Ty.tsubst2_tsubst]
        have hA' := hA.tsubst hΔ hγ
        have h0' := h0.tsubst hΔ hγ
        have hΔ1 : CtxWf S Φ (.snoc Δ (A0.tsubst γ)) := .snoc hΔ hA'
        have hIdTy : TyWf S Φ (.snoc Δ (A0.tsubst γ)) (.id (A0.tsubst γ).tshift (a0.tsubst γ).tshift (.var 0)) :=
          .id (hA'.tshift hΔ hA') (h0'.tshift hΔ hA') (.var hΔ1 0)
        have hγ2 : SubValid S Φ (.snoc (.snoc Δ (A0.tsubst γ)) (.id (A0.tsubst γ).tshift (a0.tsubst γ).tshift (.var 0)))
            (.snoc (.snoc Γ A0) (.id A0.tshift a0.tshift (.var 0))) (TSub.lift2 γ) := by
          have h := (hγ.lift hΔ A0 hA').lift hΔ1 (.id A0.tshift a0.tshift (.var 0)) (by
            simpa only [Ty.tsubst, Tm.tsubst, TSub.lift, Fin.cases_zero, Ty.tshift_tsubst, Tm.tshift_tsubst] using hIdTy)
          simpa only [TSub.lift2, Ty.tsubst, Tm.tsubst, TSub.lift, Fin.cases_zero, Ty.tshift_tsubst, Tm.tshift_tsubst] using h
        have hC' := hC.tsubst (.snoc hΔ1 hIdTy) hγ2
        have hd' := hd.tsubst hΔ hγ; rw [Ty.tsubst2_tsubst, Tm.reflId_tsubst] at hd'
        have hp' := hp.tsubst hΔ hγ; simp only [Ty.tsubst, ← Ty.dshift_tsubst] at hp'
        have hc' := hc.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _)
        simp only [Tm.tsubst, ← Tm.dshift_tsubst, ← Ty.dshift_tsubst] at hc'
        exact .idRec_idIn hA' h0' (h1.tsubst hΔ hγ) hC' hd' hp' hc'
    | _, _, Φ, Γ, _, _, _, .idRec_fhcom (A := A0) (a0 := a0) hA h0 h1 hC hd ht ha hcap, _, Δ, γ => fun hΔ hγ => by
        rw [idRecFhcomReduct_tsubst, Ty.tsubst2_tsubst]
        have hA' := hA.tsubst hΔ hγ
        have h0' := h0.tsubst hΔ hγ
        have hΔ1 : CtxWf S Φ (.snoc Δ (A0.tsubst γ)) := .snoc hΔ hA'
        have hIdTy : TyWf S Φ (.snoc Δ (A0.tsubst γ)) (.id (A0.tsubst γ).tshift (a0.tsubst γ).tshift (.var 0)) :=
          .id (hA'.tshift hΔ hA') (h0'.tshift hΔ hA') (.var hΔ1 0)
        have hγ2 : SubValid S Φ (.snoc (.snoc Δ (A0.tsubst γ)) (.id (A0.tsubst γ).tshift (a0.tsubst γ).tshift (.var 0)))
            (.snoc (.snoc Γ A0) (.id A0.tshift a0.tshift (.var 0))) (TSub.lift2 γ) := by
          have h := (hγ.lift hΔ A0 hA').lift hΔ1 (.id A0.tshift a0.tshift (.var 0)) (by
            simpa only [Ty.tsubst, Tm.tsubst, TSub.lift, Fin.cases_zero, Ty.tshift_tsubst, Tm.tshift_tsubst] using hIdTy)
          simpa only [TSub.lift2, Ty.tsubst, Tm.tsubst, TSub.lift, Fin.cases_zero, Ty.tshift_tsubst, Tm.tshift_tsubst] using h
        have hC' := hC.tsubst (.snoc hΔ1 hIdTy) hγ2
        have hd' := hd.tsubst hΔ hγ; rw [Ty.tsubst2_tsubst, Tm.reflId_tsubst] at hd'
        have ht' := ht.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _)
        simp only [Ty.tsubst, ← Ty.dshift_tsubst, ← Tm.dshift_tsubst] at ht'
        have hcap' := hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _); rw [Tm.dsubst1_tsubst] at hcap'
        exact .idRec_fhcom hA' h0' (h1.tsubst hΔ hγ) hC' hd' ht' (ha.tsubst hΔ hγ) hcap'
    | _, _, Φ, Γ, _, _, _, .idRec_cong (A := A0) (a0 := a0) hAwf hA h0wf h0 hCwf hC hd he, _, Δ, γ => fun hΔ hγ => by
        rw [Ty.tsubst2_tsubst]
        have hAwf' := hAwf.tsubst hΔ hγ
        have h0wf' := h0wf.tsubst hΔ hγ
        have hΔ1 : CtxWf S Φ (.snoc Δ (A0.tsubst γ)) := .snoc hΔ hAwf'
        have hIdTy : TyWf S Φ (.snoc Δ (A0.tsubst γ)) (.id (A0.tsubst γ).tshift (a0.tsubst γ).tshift (.var 0)) :=
          .id (hAwf'.tshift hΔ hAwf') (h0wf'.tshift hΔ hAwf') (.var hΔ1 0)
        have hγ2 : SubValid S Φ (.snoc (.snoc Δ (A0.tsubst γ)) (.id (A0.tsubst γ).tshift (a0.tsubst γ).tshift (.var 0)))
            (.snoc (.snoc Γ A0) (.id A0.tshift a0.tshift (.var 0))) (TSub.lift2 γ) := by
          have h := (hγ.lift hΔ A0 hAwf').lift hΔ1 (.id A0.tshift a0.tshift (.var 0)) (by
            simpa only [Ty.tsubst, Tm.tsubst, TSub.lift, Fin.cases_zero, Ty.tshift_tsubst, Tm.tshift_tsubst] using hIdTy)
          simpa only [TSub.lift2, Ty.tsubst, Tm.tsubst, TSub.lift, Fin.cases_zero, Ty.tshift_tsubst, Tm.tshift_tsubst] using h
        have hCwf' := hCwf.tsubst (.snoc hΔ1 hIdTy) hγ2
        have hC' := hC.tsubst (.snoc hΔ1 hIdTy) hγ2
        have hd' := hd.tsubst hΔ hγ; rw [Ty.tsubst2_tsubst, Tm.reflId_tsubst] at hd'
        exact .idRec_cong hAwf' (hA.tsubst hΔ hγ) h0wf' (h0.tsubst hΔ hγ) hCwf' hC' hd' (he.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .coeId_refl hrr' hA h0 h1 hb, _, _, γ => fun hΔ hγ => by
        simp only [Ty.tsubst, Ty.dsubst1_tsubst, Tm.dsubst1_tsubst]
        have hb' := hb.tsubst hΔ hγ; simp only [Ty.tsubst, Ty.dsubst1_tsubst, Tm.dsubst1_tsubst] at hb'
        exact .coeId_refl hrr' (hA.tsubst hΔ.dshift hγ.dshift) (h0.tsubst hΔ.dshift hγ.dshift)
          (h1.tsubst hΔ.dshift hγ.dshift) hb'
    | _, _, _, _, _, _, _, .coeId_idIn hA h0 h1 hp hc, _, _, γ => fun hΔ hγ => by
        rw [coeIdIdInReduct_tsubst]
        simp only [Tm.tsubst, Ty.tsubst, Ty.dsubst1_tsubst, Tm.dsubst1_tsubst]
        have hp' := hp.tsubst hΔ hγ
        simp only [Ty.tsubst, ← Ty.dshift_tsubst, Ty.dsubst1_tsubst, Tm.dsubst1_tsubst] at hp'
        have hc' := hc.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _)
        simp only [Tm.tsubst, ← Tm.dshift_tsubst, ← Ty.dshift_tsubst, Ty.dsubst1_tsubst, Tm.dsubst1_tsubst] at hc'
        exact .coeId_idIn (hA.tsubst hΔ.dshift hγ.dshift) (h0.tsubst hΔ.dshift hγ.dshift)
          (h1.tsubst hΔ.dshift hγ.dshift) hp' hc'
    | _, _, _, _, _, _, _, .coeId_fhcom hA h0 h1 hv hc hcap, _, _, γ => fun hΔ hγ => by
        rw [coeIdFhcomReduct_tsubst]
        simp only [Tm.tsubst, Ty.tsubst, Ty.dsubst1_tsubst, Tm.dsubst1_tsubst]
        have hv' := hv.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _)
        simp only [Ty.tsubst, ← Ty.dshift_tsubst, ← Tm.dshift_tsubst, Ty.dsubst1_tsubst, Tm.dsubst1_tsubst] at hv'
        have hc' := hc.tsubst hΔ hγ; simp only [Ty.tsubst, Ty.dsubst1_tsubst, Tm.dsubst1_tsubst] at hc'
        have hcap' := hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _)
        simp only [Tm.dsubst1_tsubst, Ty.tsubst, Ty.dsubst1_tsubst] at hcap'
        exact .coeId_fhcom (hA.tsubst hΔ.dshift hγ.dshift) (h0.tsubst hΔ.dshift hγ.dshift)
          (h1.tsubst hΔ.dshift hγ.dshift) hv' hc' hcap'
    | _, _, _, _, _, _, _, .coeId_cong hA h0 h1 hr hr' hb, _, _, γ => fun hΔ hγ => by
        simp only [Ty.tsubst, Ty.dsubst1_tsubst, Tm.dsubst1_tsubst]
        have hb' := hb.tsubst hΔ hγ; simp only [Ty.tsubst, Ty.dsubst1_tsubst, Tm.dsubst1_tsubst] at hb'
        exact .coeId_cong (hA.tsubst hΔ.dshift hγ.dshift) (h0.tsubst hΔ.dshift hγ.dshift)
          (h1.tsubst hΔ.dshift hγ.dshift) hr hr' hb'
    | _, _, _, _, _, _, _, .com_id hA h0 h1 hu hb hcap, _, _, γ => fun hΔ hγ => by
        rw [comIdReduct_tsubst]
        simp only [Tm.tsubst, Ty.tsubst, Ty.dsubst1_tsubst, Tm.dsubst1_tsubst]
        have hu' := hu.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _)
        have hb' := hb.tsubst hΔ hγ; simp only [Ty.tsubst, Ty.dsubst1_tsubst, Tm.dsubst1_tsubst] at hb'
        have hcap' := hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _)
        simp only [Tm.dsubst1_tsubst, Ty.tsubst, Ty.dsubst1_tsubst] at hcap'
        exact .com_id (hA.tsubst hΔ.dshift hγ.dshift) (h0.tsubst hΔ.dshift hγ.dshift)
          (h1.tsubst hΔ.dshift hγ.dshift) hu' hb' hcap'
    | _, _, _, _, _, _, _, .lift_cId ha h0 h1, _, _, _ => fun hΔ hγ =>
        .lift_cId (ha.tsubst hΔ hγ) (h0.tsubst hΔ hγ) (h1.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .cId_cong ha h0 h1, _, _, _ => fun hΔ hγ =>
        .cId_cong (ha.tsubst hΔ hγ) (h0.tsubst hΔ hγ) (h1.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .quotIn_cong (A := A0) hA hR ha, _, _, _ => fun hΔ hγ =>
        let hA' := hA.tsubst hΔ hγ
        .quotIn_cong hA' (hR.tsubst (.snoc (.snoc hΔ hA') (hA'.tshift hΔ hA')) (hγ.lift2_same hΔ A0 hA'))
          (ha.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .quotEq_zero (A := A0) hA hR h0 h1 hrel, _, _, _ => fun hΔ hγ => by
        have hA' := hA.tsubst hΔ hγ
        have hrel' := hrel.tsubst hΔ hγ; rw [Ty.tsubst2_tsubst] at hrel'
        exact .quotEq_zero hA' (hR.tsubst (.snoc (.snoc hΔ hA') (hA'.tshift hΔ hA')) (hγ.lift2_same hΔ A0 hA'))
          (h0.tsubst hΔ hγ) (h1.tsubst hΔ hγ) hrel'
    | _, _, _, _, _, _, _, .quotEq_one (A := A0) hA hR h0 h1 hrel, _, _, _ => fun hΔ hγ => by
        have hA' := hA.tsubst hΔ hγ
        have hrel' := hrel.tsubst hΔ hγ; rw [Ty.tsubst2_tsubst] at hrel'
        exact .quotEq_one hA' (hR.tsubst (.snoc (.snoc hΔ hA') (hA'.tshift hΔ hA')) (hγ.lift2_same hΔ A0 hA'))
          (h0.tsubst hΔ hγ) (h1.tsubst hΔ hγ) hrel'
    | _, _, _, _, _, _, _, .quotEq_cong (A := A0) hA hR h0 h1 hrel hr, _, _, _ => fun hΔ hγ => by
        have hA' := hA.tsubst hΔ hγ
        have hrel' := hrel.tsubst hΔ hγ; rw [Ty.tsubst2_tsubst] at hrel'
        exact .quotEq_cong hA' (hR.tsubst (.snoc (.snoc hΔ hA') (hA'.tshift hΔ hA')) (hγ.lift2_same hΔ A0 hA'))
          (h0.tsubst hΔ hγ) (h1.tsubst hΔ hγ) hrel' hr
    | _, _, _, _, _, _, _, .quotTrunc_r0 s hx hy hp hq, _, _, _ => fun hΔ hγ => by
        have hp' := hp.tsubst hΔ hγ; simp only [Ty.tsubst, ← Ty.dshift_tsubst] at hp'
        have hq' := hq.tsubst hΔ hγ; simp only [Ty.tsubst, ← Ty.dshift_tsubst] at hq'
        exact .quotTrunc_r0 s (hx.tsubst hΔ hγ) (hy.tsubst hΔ hγ) hp' hq'
    | _, _, _, _, _, _, _, .quotTrunc_r1 s hx hy hp hq, _, _, _ => fun hΔ hγ => by
        have hp' := hp.tsubst hΔ hγ; simp only [Ty.tsubst, ← Ty.dshift_tsubst] at hp'
        have hq' := hq.tsubst hΔ hγ; simp only [Ty.tsubst, ← Ty.dshift_tsubst] at hq'
        exact .quotTrunc_r1 s (hx.tsubst hΔ hγ) (hy.tsubst hΔ hγ) hp' hq'
    | _, _, _, _, _, _, _, .quotTrunc_s0 r hx hy hp hq, _, _, _ => fun hΔ hγ => by
        have hp' := hp.tsubst hΔ hγ; simp only [Ty.tsubst, ← Ty.dshift_tsubst] at hp'
        have hq' := hq.tsubst hΔ hγ; simp only [Ty.tsubst, ← Ty.dshift_tsubst] at hq'
        exact .quotTrunc_s0 r (hx.tsubst hΔ hγ) (hy.tsubst hΔ hγ) hp' hq'
    | _, _, _, _, _, _, _, .quotTrunc_s1 r hx hy hp hq, _, _, _ => fun hΔ hγ => by
        have hp' := hp.tsubst hΔ hγ; simp only [Ty.tsubst, ← Ty.dshift_tsubst] at hp'
        have hq' := hq.tsubst hΔ hγ; simp only [Ty.tsubst, ← Ty.dshift_tsubst] at hq'
        exact .quotTrunc_s1 r (hx.tsubst hΔ hγ) (hy.tsubst hΔ hγ) hp' hq'
    | _, _, _, _, _, _, _, .quotTrunc_cong hx hy hp hq hr hs, _, _, _ => fun hΔ hγ => by
        have hp' := hp.tsubst hΔ hγ; simp only [Ty.tsubst, ← Ty.dshift_tsubst] at hp'
        have hq' := hq.tsubst hΔ hγ; simp only [Ty.tsubst, ← Ty.dshift_tsubst] at hq'
        exact .quotTrunc_cong (hx.tsubst hΔ hγ) (hy.tsubst hΔ hγ) hp' hq' hr hs
    | _, _, _, _, _, _, _, .quotRec_quotIn (A := A0) (R := R0) hA hR hC hf heq htr ha, _, _, _ => fun hΔ hγ => by
        rw [Tm.tsubst1_tsubst, Ty.tsubst1_tsubst]
        have hA' := hA.tsubst hΔ hγ
        have hR' := hR.tsubst (.snoc (.snoc hΔ hA') (hA'.tshift hΔ hA')) (hγ.lift2_same hΔ A0 hA')
        have hC' := hC.tsubst (.snoc hΔ (.quot hA' hR')) (hγ.lift hΔ (.quot A0 R0) (.quot hA' hR'))
        have hf' := hf.tsubst (.snoc hΔ hA') (hγ.lift hΔ A0 hA'); rw [Ty.quotInSub_tsubst] at hf'
        have heq' := heq.tsubst hΔ hγ; rw [quotEqTy_tsubst] at heq'
        have htr' := htr.tsubst hΔ hγ; rw [quotSetTy_tsubst] at htr'
        exact .quotRec_quotIn hA' hR' hC' hf' heq' htr' (ha.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .quotRec_quotEq (A := A0) (R := R0) r hA hR hC hf heq htr h0 h1 hrel, _, _, _ => fun hΔ hγ => by
        rw [quotRecEqReduct_tsubst, Ty.tsubst1_tsubst]
        have hA' := hA.tsubst hΔ hγ
        have hR' := hR.tsubst (.snoc (.snoc hΔ hA') (hA'.tshift hΔ hA')) (hγ.lift2_same hΔ A0 hA')
        have hC' := hC.tsubst (.snoc hΔ (.quot hA' hR')) (hγ.lift hΔ (.quot A0 R0) (.quot hA' hR'))
        have hf' := hf.tsubst (.snoc hΔ hA') (hγ.lift hΔ A0 hA'); rw [Ty.quotInSub_tsubst] at hf'
        have heq' := heq.tsubst hΔ hγ; rw [quotEqTy_tsubst] at heq'
        have htr' := htr.tsubst hΔ hγ; rw [quotSetTy_tsubst] at htr'
        have hrel' := hrel.tsubst hΔ hγ; rw [Ty.tsubst2_tsubst] at hrel'
        exact .quotRec_quotEq r hA' hR' hC' hf' heq' htr' (h0.tsubst hΔ hγ) (h1.tsubst hΔ hγ) hrel'
    | _, _, _, _, _, _, _, .quotRec_quotTrunc (A := A0) (R := R0) r s hA hR hC hf heq htr hx hy hp hq, _, _, _ => fun hΔ hγ => by
        rw [quotRecTruncReduct_tsubst, Ty.tsubst1_tsubst]
        have hA' := hA.tsubst hΔ hγ
        have hR' := hR.tsubst (.snoc (.snoc hΔ hA') (hA'.tshift hΔ hA')) (hγ.lift2_same hΔ A0 hA')
        have hC' := hC.tsubst (.snoc hΔ (.quot hA' hR')) (hγ.lift hΔ (.quot A0 R0) (.quot hA' hR'))
        have hf' := hf.tsubst (.snoc hΔ hA') (hγ.lift hΔ A0 hA'); rw [Ty.quotInSub_tsubst] at hf'
        have heq' := heq.tsubst hΔ hγ; rw [quotEqTy_tsubst] at heq'
        have htr' := htr.tsubst hΔ hγ; rw [quotSetTy_tsubst] at htr'
        have hp' := hp.tsubst hΔ hγ; simp only [Ty.tsubst, ← Ty.dshift_tsubst] at hp'
        have hq' := hq.tsubst hΔ hγ; simp only [Ty.tsubst, ← Ty.dshift_tsubst] at hq'
        exact .quotRec_quotTrunc r s hA' hR' hC' hf' heq' htr' (hx.tsubst hΔ hγ) (hy.tsubst hΔ hγ) hp' hq'
    | _, _, _, _, _, _, _, .quotRec_fhcom (A := A0) (R := R0) hA hR hC hf heq htr ht ha hcap, _, _, _ => fun hΔ hγ => by
        rw [quotRecFhcomReduct_tsubst, Ty.tsubst1_tsubst]
        have hA' := hA.tsubst hΔ hγ
        have hR' := hR.tsubst (.snoc (.snoc hΔ hA') (hA'.tshift hΔ hA')) (hγ.lift2_same hΔ A0 hA')
        have hC' := hC.tsubst (.snoc hΔ (.quot hA' hR')) (hγ.lift hΔ (.quot A0 R0) (.quot hA' hR'))
        have hf' := hf.tsubst (.snoc hΔ hA') (hγ.lift hΔ A0 hA'); rw [Ty.quotInSub_tsubst] at hf'
        have heq' := heq.tsubst hΔ hγ; rw [quotEqTy_tsubst] at heq'
        have htr' := htr.tsubst hΔ hγ; rw [quotSetTy_tsubst] at htr'
        have ht' := ht.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _)
        simp only [Ty.tsubst, ← Ty.dshift_tsubst, ← tsub_dshift_lift2] at ht'
        have hcap' := hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _); rw [Tm.dsubst1_tsubst] at hcap'
        exact .quotRec_fhcom hA' hR' hC' hf' heq' htr' ht' (ha.tsubst hΔ hγ) hcap'
    | _, _, _, _, _, _, _, .quotRec_cong (A := A0) (R := R0) hA hR hCwf hC hf heq htr hx, _, _, _ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst]
        have hA' := hA.tsubst hΔ hγ
        have hR' := hR.tsubst (.snoc (.snoc hΔ hA') (hA'.tshift hΔ hA')) (hγ.lift2_same hΔ A0 hA')
        have hCwf' := hCwf.tsubst (.snoc hΔ (.quot hA' hR')) (hγ.lift hΔ (.quot A0 R0) (.quot hA' hR'))
        have hC' := hC.tsubst (.snoc hΔ (.quot hA' hR')) (hγ.lift hΔ (.quot A0 R0) (.quot hA' hR'))
        have hf' := hf.tsubst (.snoc hΔ hA') (hγ.lift hΔ A0 hA'); rw [Ty.quotInSub_tsubst] at hf'
        have heq' := heq.tsubst hΔ hγ; rw [quotEqTy_tsubst] at heq'
        have htr' := htr.tsubst hΔ hγ; rw [quotSetTy_tsubst] at htr'
        exact .quotRec_cong hA' hR' hCwf' hC' hf' heq' htr' (hx.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .coeQuot_refl (A := A0) hrr' hA hR hb, _, _, _ => fun hΔ hγ => by
        simp only [Ty.tsubst, Ty.dsubst1_tsubst, tsub_dshift_lift2]
        have hA' := hA.tsubst hΔ.dshift hγ.dshift
        have hR' := hR.tsubst (.snoc (.snoc hΔ.dshift hA') (hA'.tshift hΔ.dshift hA'))
          (hγ.dshift.lift2_same hΔ.dshift A0 hA')
        have hb' := hb.tsubst hΔ hγ; simp only [Ty.tsubst, Ty.dsubst1_tsubst, tsub_dshift_lift2] at hb'
        exact .coeQuot_refl hrr' hA' hR' hb'
    | _, _, _, _, _, _, _, .coeQuot_quotIn (A := A0) hA hR ha, _, _, _ => fun hΔ hγ => by
        simp only [Tm.tsubst, Tm.coe, Ty.tsubst, Ty.dsubst1_tsubst, tsub_dshift_lift2]
        have hA' := hA.tsubst hΔ.dshift hγ.dshift
        have hR' := hR.tsubst (.snoc (.snoc hΔ.dshift hA') (hA'.tshift hΔ.dshift hA'))
          (hγ.dshift.lift2_same hΔ.dshift A0 hA')
        have ha' := ha.tsubst hΔ hγ; rw [Ty.dsubst1_tsubst] at ha'
        exact .coeQuot_quotIn hA' hR' ha'
    | _, _, _, _, _, _, _, .coeQuot_quotEq (A := A0) hA hR h0 h1 hrel, _, _, _ => fun hΔ hγ => by
        rw [coeQuotEqReduct_tsubst]
        simp only [Tm.tsubst, Ty.tsubst, Ty.dsubst1_tsubst, tsub_dshift_lift2]
        have hA' := hA.tsubst hΔ.dshift hγ.dshift
        have hR' := hR.tsubst (.snoc (.snoc hΔ.dshift hA') (hA'.tshift hΔ.dshift hA'))
          (hγ.dshift.lift2_same hΔ.dshift A0 hA')
        have h0' := h0.tsubst hΔ hγ; rw [Ty.dsubst1_tsubst] at h0'
        have h1' := h1.tsubst hΔ hγ; rw [Ty.dsubst1_tsubst] at h1'
        have hrel' := hrel.tsubst hΔ hγ; rw [Ty.tsubst2_tsubst, Ty.dsubst1_tsubst, tsub_dshift_lift2] at hrel'
        exact .coeQuot_quotEq hA' hR' h0' h1' hrel'
    | _, _, _, _, _, _, _, .coeQuot_quotTrunc (A := A0) hA hR hx hy hp hq, _, _, _ => fun hΔ hγ => by
        rw [coeQuotTruncReduct_tsubst]
        simp only [Tm.tsubst, Ty.tsubst, Ty.dsubst1_tsubst, tsub_dshift_lift2]
        have hA' := hA.tsubst hΔ.dshift hγ.dshift
        have hR' := hR.tsubst (.snoc (.snoc hΔ.dshift hA') (hA'.tshift hΔ.dshift hA'))
          (hγ.dshift.lift2_same hΔ.dshift A0 hA')
        have hx' := hx.tsubst hΔ hγ; simp only [Ty.tsubst, Ty.dsubst1_tsubst, tsub_dshift_lift2] at hx'
        have hy' := hy.tsubst hΔ hγ; simp only [Ty.tsubst, Ty.dsubst1_tsubst, tsub_dshift_lift2] at hy'
        have hp' := hp.tsubst hΔ hγ; simp only [Ty.tsubst, ← Ty.dshift_tsubst, Ty.dsubst1_tsubst, tsub_dshift_lift2] at hp'
        have hq' := hq.tsubst hΔ hγ; simp only [Ty.tsubst, ← Ty.dshift_tsubst, Ty.dsubst1_tsubst, tsub_dshift_lift2] at hq'
        exact .coeQuot_quotTrunc hA' hR' hx' hy' hp' hq'
    | _, _, _, _, _, _, _, .coeQuot_fhcom (A := A0) hA hR hv hc hcap, _, _, _ => fun hΔ hγ => by
        rw [coeQuotFhcomReduct_tsubst]
        simp only [Tm.tsubst, Ty.tsubst, Ty.dsubst1_tsubst, tsub_dshift_lift2]
        have hA' := hA.tsubst hΔ.dshift hγ.dshift
        have hR' := hR.tsubst (.snoc (.snoc hΔ.dshift hA') (hA'.tshift hΔ.dshift hA'))
          (hγ.dshift.lift2_same hΔ.dshift A0 hA')
        have hv' := hv.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _)
        rw [Ty.tsubst, ← tsub_dshift_lift2, ← Ty.dshift_tsubst, ← Ty.dshift_tsubst,
          Ty.dsubst1_tsubst, Ty.dsubst1_tsubst, tsub_dshift_lift2] at hv'
        have hc' := hc.tsubst hΔ hγ; simp only [Ty.tsubst, Ty.dsubst1_tsubst, tsub_dshift_lift2] at hc'
        have hcap' := hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _)
        simp only [Tm.dsubst1_tsubst, Ty.tsubst, Ty.dsubst1_tsubst, tsub_dshift_lift2] at hcap'
        exact .coeQuot_fhcom hA' hR' hv' hc' hcap'
    | _, _, _, _, _, _, _, .coeQuot_cong (A := A0) hAwf hA hR hr hr' hb, _, _, _ => fun hΔ hγ => by
        simp only [Ty.tsubst, Ty.dsubst1_tsubst, tsub_dshift_lift2]
        have hAwf' := hAwf.tsubst hΔ.dshift hγ.dshift
        have hR' := hR.tsubst (.snoc (.snoc hΔ.dshift hAwf') (hAwf'.tshift hΔ.dshift hAwf'))
          (hγ.dshift.lift2_same hΔ.dshift A0 hAwf')
        have hb' := hb.tsubst hΔ hγ; simp only [Ty.tsubst, Ty.dsubst1_tsubst, tsub_dshift_lift2] at hb'
        exact .coeQuot_cong hAwf' (hA.tsubst hΔ.dshift hγ.dshift) hR' hr hr' hb'
    | _, _, _, _, _, _, _, .com_quot (A := A0) hA hR hu hb hcap, _, _, _ => fun hΔ hγ => by
        rw [comQuotReduct_tsubst]
        simp only [Tm.tsubst, Ty.tsubst, Ty.dsubst1_tsubst, tsub_dshift_lift2]
        have hA' := hA.tsubst hΔ.dshift hγ.dshift
        have hR' := hR.tsubst (.snoc (.snoc hΔ.dshift hA') (hA'.tshift hΔ.dshift hA'))
          (hγ.dshift.lift2_same hΔ.dshift A0 hA')
        have hu' := hu.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _)
        have hb' := hb.tsubst hΔ hγ; simp only [Ty.tsubst, Ty.dsubst1_tsubst, tsub_dshift_lift2] at hb'
        have hcap' := hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _)
        simp only [Tm.dsubst1_tsubst, Ty.tsubst, Ty.dsubst1_tsubst, tsub_dshift_lift2] at hcap'
        exact .com_quot hA' hR' hu' hb' hcap'
    | _, _, _, _, _, _, _, .lift_cQuot (a := a0) ha hr, _, _, _ => fun hΔ hγ =>
        let ha' := ha.tsubst hΔ hγ
        .lift_cQuot ha' (hr.tsubst (.snoc (.snoc hΔ (.el ha')) ((TyWf.el ha').tshift hΔ (.el ha')))
          (hγ.lift2_same hΔ (.el a0) (.el ha')))
    | _, _, _, _, _, _, _, .cQuot_cong (a := a0) hawf ha hr, _, _, _ => fun hΔ hγ =>
        let hawf' := hawf.tsubst hΔ hγ
        .cQuot_cong hawf' (ha.tsubst hΔ hγ)
          (hr.tsubst (.snoc (.snoc hΔ (.el hawf')) ((TyWf.el hawf').tshift hΔ (.el hawf')))
            (hγ.lift2_same hΔ (.el a0) (.el hawf')))
    | _, _, _, _, _, _, _, .pushout_inj_f h, _, _, _ => fun hΔ hγ => by
        simp only [Ty.tsubst, ← Ty.tshift_tsubst]
        exact .pushout_inj_f (h.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .pushout_inj_g h, _, _, _ => fun hΔ hγ => by
        simp only [Ty.tsubst, ← Ty.tshift_tsubst]
        exact .pushout_inj_g (h.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .inlP_cong hA hB hC hf hg ha, _, _, _ => fun hΔ hγ => by
        have hf' := hf.tsubst hΔ hγ; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hf'
        have hg' := hg.tsubst hΔ hγ; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hg'
        exact .inlP_cong (hA.tsubst hΔ hγ) (hB.tsubst hΔ hγ) (hC.tsubst hΔ hγ) hf' hg' (ha.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .inrP_cong hA hB hC hf hg hb, _, _, _ => fun hΔ hγ => by
        have hf' := hf.tsubst hΔ hγ; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hf'
        have hg' := hg.tsubst hΔ hγ; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hg'
        exact .inrP_cong (hA.tsubst hΔ hγ) (hB.tsubst hΔ hγ) (hC.tsubst hΔ hγ) hf' hg' (hb.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .glueP_zero hA hB hC hf hg hc, _, _, _ => fun hΔ hγ => by
        have hf' := hf.tsubst hΔ hγ; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hf'
        have hg' := hg.tsubst hΔ hγ; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hg'
        exact .glueP_zero (hA.tsubst hΔ hγ) (hB.tsubst hΔ hγ) (hC.tsubst hΔ hγ) hf' hg' (hc.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .glueP_one hA hB hC hf hg hc, _, _, _ => fun hΔ hγ => by
        have hf' := hf.tsubst hΔ hγ; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hf'
        have hg' := hg.tsubst hΔ hγ; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hg'
        exact .glueP_one (hA.tsubst hΔ hγ) (hB.tsubst hΔ hγ) (hC.tsubst hΔ hγ) hf' hg' (hc.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .glueP_cong hA hB hC hf hg hc hr, _, _, _ => fun hΔ hγ => by
        have hf' := hf.tsubst hΔ hγ; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hf'
        have hg' := hg.tsubst hΔ hγ; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hg'
        exact .glueP_cong (hA.tsubst hΔ hγ) (hB.tsubst hΔ hγ) (hC.tsubst hΔ hγ) hf' hg' (hc.tsubst hΔ hγ) hr
    | _, _, Φ, Γ, _, _, _, .pushoutRec_inlP (A := A0) (B := B0) (C := C0) (f := f0) (g := g0)
        hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1 ha, _, Δ, γ => fun hΔ hγ => by
        rw [Tm.tsubst1_tsubst, Ty.tsubst1_tsubst]
        have hA' := hA.tsubst hΔ hγ
        have hB' := hB.tsubst hΔ hγ
        have hC' := hC.tsubst hΔ hγ
        have hf' := hf.tsubst hΔ hγ; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hf'
        have hg' := hg.tsubst hΔ hγ; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hg'
        have hM' := hM.tsubst (.snoc hΔ (.pushout hA' hB' hC' hf' hg'))
          (hγ.lift hΔ (.pushout A0 B0 C0 f0 g0) (.pushout hA' hB' hC' hf' hg'))
        have hfl' := hfl.tsubst (.snoc hΔ hA') (hγ.lift hΔ A0 hA')
        rw [Ty.tsubst_comp, ← TSub.inlPSub_lift, ← Ty.tsubst_comp] at hfl'
        have hfr' := hfr.tsubst (.snoc hΔ hB') (hγ.lift hΔ B0 hB')
        rw [Ty.tsubst_comp, ← TSub.inrPSub_lift, ← Ty.tsubst_comp] at hfr'
        have hγC : SubValid S Φ.dshift (.snoc Δ.dshift (C0.tsubst γ).dshift)
            (.snoc Γ.dshift C0.dshift) (TSub.lift (TSub.dshift γ)) := by
          have h := hγ.dshift.lift hΔ.dshift C0.dshift (by rw [← Ty.dshift_tsubst]; exact hC'.dshift)
          simpa only [← Ty.dshift_tsubst] using h
        have hfg' := hfg.tsubst (.snoc hΔ.dshift hC'.dshift) hγC
        rw [Ty.tsubst_comp, ← TSub.gluePSub_lift, ← Ty.tsubst_comp, ← tsub_dshift_lift, ← Ty.dshift_tsubst, tsub_dshift_lift] at hfg'
        have hfg0' := hfg0.tsubst (.snoc hΔ hC') (hγ.lift hΔ C0 hC')
        rw [Tm.dsubst1_tsubst, tsub_dshift_lift, Tm.tsubst_comp, ← TSub.appVarSub_lift, ← Tm.tsubst_comp,
          tsubst_appVarSub_inlP] at hfg0'
        have hfg1' := hfg1.tsubst (.snoc hΔ hC') (hγ.lift hΔ C0 hC')
        rw [Tm.dsubst1_tsubst, tsub_dshift_lift, Tm.tsubst_comp, ← TSub.appVarSub_lift, ← Tm.tsubst_comp,
          tsubst_appVarSub_inrP] at hfg1'
        exact .pushoutRec_inlP hA' hB' hC' hf' hg' hM' hfl' hfr' hfg' hfg0' hfg1' (ha.tsubst hΔ hγ)
    | _, _, Φ, Γ, _, _, _, .pushoutRec_inrP (A := A0) (B := B0) (C := C0) (f := f0) (g := g0)
        hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1 hb, _, Δ, γ => fun hΔ hγ => by
        rw [Tm.tsubst1_tsubst, Ty.tsubst1_tsubst]
        have hA' := hA.tsubst hΔ hγ
        have hB' := hB.tsubst hΔ hγ
        have hC' := hC.tsubst hΔ hγ
        have hf' := hf.tsubst hΔ hγ; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hf'
        have hg' := hg.tsubst hΔ hγ; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hg'
        have hM' := hM.tsubst (.snoc hΔ (.pushout hA' hB' hC' hf' hg'))
          (hγ.lift hΔ (.pushout A0 B0 C0 f0 g0) (.pushout hA' hB' hC' hf' hg'))
        have hfl' := hfl.tsubst (.snoc hΔ hA') (hγ.lift hΔ A0 hA')
        rw [Ty.tsubst_comp, ← TSub.inlPSub_lift, ← Ty.tsubst_comp] at hfl'
        have hfr' := hfr.tsubst (.snoc hΔ hB') (hγ.lift hΔ B0 hB')
        rw [Ty.tsubst_comp, ← TSub.inrPSub_lift, ← Ty.tsubst_comp] at hfr'
        have hγC : SubValid S Φ.dshift (.snoc Δ.dshift (C0.tsubst γ).dshift)
            (.snoc Γ.dshift C0.dshift) (TSub.lift (TSub.dshift γ)) := by
          have h := hγ.dshift.lift hΔ.dshift C0.dshift (by rw [← Ty.dshift_tsubst]; exact hC'.dshift)
          simpa only [← Ty.dshift_tsubst] using h
        have hfg' := hfg.tsubst (.snoc hΔ.dshift hC'.dshift) hγC
        rw [Ty.tsubst_comp, ← TSub.gluePSub_lift, ← Ty.tsubst_comp, ← tsub_dshift_lift, ← Ty.dshift_tsubst, tsub_dshift_lift] at hfg'
        have hfg0' := hfg0.tsubst (.snoc hΔ hC') (hγ.lift hΔ C0 hC')
        rw [Tm.dsubst1_tsubst, tsub_dshift_lift, Tm.tsubst_comp, ← TSub.appVarSub_lift, ← Tm.tsubst_comp,
          tsubst_appVarSub_inlP] at hfg0'
        have hfg1' := hfg1.tsubst (.snoc hΔ hC') (hγ.lift hΔ C0 hC')
        rw [Tm.dsubst1_tsubst, tsub_dshift_lift, Tm.tsubst_comp, ← TSub.appVarSub_lift, ← Tm.tsubst_comp,
          tsubst_appVarSub_inrP] at hfg1'
        exact .pushoutRec_inrP hA' hB' hC' hf' hg' hM' hfl' hfr' hfg' hfg0' hfg1' (hb.tsubst hΔ hγ)
    | _, _, Φ, Γ, _, _, _, .pushoutRec_glueP (A := A0) (B := B0) (C := C0) (f := f0) (g := g0)
        r hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1 hc, _, Δ, γ => fun hΔ hγ => by
        rw [Tm.tsubst1_tsubst, Tm.dsubst1_tsubst, tsub_dshift_lift, Ty.tsubst1_tsubst]
        have hA' := hA.tsubst hΔ hγ
        have hB' := hB.tsubst hΔ hγ
        have hC' := hC.tsubst hΔ hγ
        have hf' := hf.tsubst hΔ hγ; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hf'
        have hg' := hg.tsubst hΔ hγ; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hg'
        have hM' := hM.tsubst (.snoc hΔ (.pushout hA' hB' hC' hf' hg'))
          (hγ.lift hΔ (.pushout A0 B0 C0 f0 g0) (.pushout hA' hB' hC' hf' hg'))
        have hfl' := hfl.tsubst (.snoc hΔ hA') (hγ.lift hΔ A0 hA')
        rw [Ty.tsubst_comp, ← TSub.inlPSub_lift, ← Ty.tsubst_comp] at hfl'
        have hfr' := hfr.tsubst (.snoc hΔ hB') (hγ.lift hΔ B0 hB')
        rw [Ty.tsubst_comp, ← TSub.inrPSub_lift, ← Ty.tsubst_comp] at hfr'
        have hγC : SubValid S Φ.dshift (.snoc Δ.dshift (C0.tsubst γ).dshift)
            (.snoc Γ.dshift C0.dshift) (TSub.lift (TSub.dshift γ)) := by
          have h := hγ.dshift.lift hΔ.dshift C0.dshift (by rw [← Ty.dshift_tsubst]; exact hC'.dshift)
          simpa only [← Ty.dshift_tsubst] using h
        have hfg' := hfg.tsubst (.snoc hΔ.dshift hC'.dshift) hγC
        rw [Ty.tsubst_comp, ← TSub.gluePSub_lift, ← Ty.tsubst_comp, ← tsub_dshift_lift, ← Ty.dshift_tsubst, tsub_dshift_lift] at hfg'
        have hfg0' := hfg0.tsubst (.snoc hΔ hC') (hγ.lift hΔ C0 hC')
        rw [Tm.dsubst1_tsubst, tsub_dshift_lift, Tm.tsubst_comp, ← TSub.appVarSub_lift, ← Tm.tsubst_comp,
          tsubst_appVarSub_inlP] at hfg0'
        have hfg1' := hfg1.tsubst (.snoc hΔ hC') (hγ.lift hΔ C0 hC')
        rw [Tm.dsubst1_tsubst, tsub_dshift_lift, Tm.tsubst_comp, ← TSub.appVarSub_lift, ← Tm.tsubst_comp,
          tsubst_appVarSub_inrP] at hfg1'
        exact .pushoutRec_glueP r hA' hB' hC' hf' hg' hM' hfl' hfr' hfg' hfg0' hfg1' (hc.tsubst hΔ hγ)
    | _, _, Φ, Γ, _, _, _, .pushoutRec_fhcom (A := A0) (B := B0) (C := C0) (f := f0) (g := g0)
        hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1 ht ha hcap, _, Δ, γ => fun hΔ hγ => by
        rw [pushoutRecFhcomReduct_tsubst, Ty.tsubst1_tsubst]
        have hA' := hA.tsubst hΔ hγ
        have hB' := hB.tsubst hΔ hγ
        have hC' := hC.tsubst hΔ hγ
        have hf' := hf.tsubst hΔ hγ; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hf'
        have hg' := hg.tsubst hΔ hγ; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hg'
        have hM' := hM.tsubst (.snoc hΔ (.pushout hA' hB' hC' hf' hg'))
          (hγ.lift hΔ (.pushout A0 B0 C0 f0 g0) (.pushout hA' hB' hC' hf' hg'))
        have hfl' := hfl.tsubst (.snoc hΔ hA') (hγ.lift hΔ A0 hA')
        rw [Ty.tsubst_comp, ← TSub.inlPSub_lift, ← Ty.tsubst_comp] at hfl'
        have hfr' := hfr.tsubst (.snoc hΔ hB') (hγ.lift hΔ B0 hB')
        rw [Ty.tsubst_comp, ← TSub.inrPSub_lift, ← Ty.tsubst_comp] at hfr'
        have hγC : SubValid S Φ.dshift (.snoc Δ.dshift (C0.tsubst γ).dshift)
            (.snoc Γ.dshift C0.dshift) (TSub.lift (TSub.dshift γ)) := by
          have h := hγ.dshift.lift hΔ.dshift C0.dshift (by rw [← Ty.dshift_tsubst]; exact hC'.dshift)
          simpa only [← Ty.dshift_tsubst] using h
        have hfg' := hfg.tsubst (.snoc hΔ.dshift hC'.dshift) hγC
        rw [Ty.tsubst_comp, ← TSub.gluePSub_lift, ← Ty.tsubst_comp, ← tsub_dshift_lift, ← Ty.dshift_tsubst, tsub_dshift_lift] at hfg'
        have hfg0' := hfg0.tsubst (.snoc hΔ hC') (hγ.lift hΔ C0 hC')
        rw [Tm.dsubst1_tsubst, tsub_dshift_lift, Tm.tsubst_comp, ← TSub.appVarSub_lift, ← Tm.tsubst_comp,
          tsubst_appVarSub_inlP] at hfg0'
        have hfg1' := hfg1.tsubst (.snoc hΔ hC') (hγ.lift hΔ C0 hC')
        rw [Tm.dsubst1_tsubst, tsub_dshift_lift, Tm.tsubst_comp, ← TSub.appVarSub_lift, ← Tm.tsubst_comp,
          tsubst_appVarSub_inrP] at hfg1'
        have ht' := ht.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _)
        simp only [Ty.tsubst, ← Ty.dshift_tsubst, ← Tm.dshift_tsubst] at ht'
        have hcap' := hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _)
        rw [Tm.dsubst1_tsubst] at hcap'
        exact .pushoutRec_fhcom hA' hB' hC' hf' hg' hM' hfl' hfr' hfg' hfg0' hfg1' ht' (ha.tsubst hΔ hγ) hcap'
    | _, _, Φ, Γ, _, _, _, .pushoutRec_cong (A := A0) (B := B0) (C := C0) (f := f0) (g := g0)
        hA hB hC hf hg hMwf hM hfl hfr hfg hfg0 hfg1 hx, _, Δ, γ => fun hΔ hγ => by
        rw [Ty.tsubst1_tsubst]
        have hA' := hA.tsubst hΔ hγ
        have hB' := hB.tsubst hΔ hγ
        have hC' := hC.tsubst hΔ hγ
        have hf' := hf.tsubst hΔ hγ; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hf'
        have hg' := hg.tsubst hΔ hγ; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hg'
        have hMwf' := hMwf.tsubst (.snoc hΔ (.pushout hA' hB' hC' hf' hg'))
          (hγ.lift hΔ (.pushout A0 B0 C0 f0 g0) (.pushout hA' hB' hC' hf' hg'))
        have hM' := hM.tsubst (.snoc hΔ (.pushout hA' hB' hC' hf' hg'))
          (hγ.lift hΔ (.pushout A0 B0 C0 f0 g0) (.pushout hA' hB' hC' hf' hg'))
        have hfl' := hfl.tsubst (.snoc hΔ hA') (hγ.lift hΔ A0 hA')
        rw [Ty.tsubst_comp, ← TSub.inlPSub_lift, ← Ty.tsubst_comp] at hfl'
        have hfr' := hfr.tsubst (.snoc hΔ hB') (hγ.lift hΔ B0 hB')
        rw [Ty.tsubst_comp, ← TSub.inrPSub_lift, ← Ty.tsubst_comp] at hfr'
        have hγC : SubValid S Φ.dshift (.snoc Δ.dshift (C0.tsubst γ).dshift)
            (.snoc Γ.dshift C0.dshift) (TSub.lift (TSub.dshift γ)) := by
          have h := hγ.dshift.lift hΔ.dshift C0.dshift (by rw [← Ty.dshift_tsubst]; exact hC'.dshift)
          simpa only [← Ty.dshift_tsubst] using h
        have hfg' := hfg.tsubst (.snoc hΔ.dshift hC'.dshift) hγC
        rw [Ty.tsubst_comp, ← TSub.gluePSub_lift, ← Ty.tsubst_comp, ← tsub_dshift_lift, ← Ty.dshift_tsubst, tsub_dshift_lift] at hfg'
        have hfg0' := hfg0.tsubst (.snoc hΔ hC') (hγ.lift hΔ C0 hC')
        rw [Tm.dsubst1_tsubst, tsub_dshift_lift, Tm.tsubst_comp, ← TSub.appVarSub_lift, ← Tm.tsubst_comp,
          tsubst_appVarSub_inlP] at hfg0'
        have hfg1' := hfg1.tsubst (.snoc hΔ hC') (hγ.lift hΔ C0 hC')
        rw [Tm.dsubst1_tsubst, tsub_dshift_lift, Tm.tsubst_comp, ← TSub.appVarSub_lift, ← Tm.tsubst_comp,
          tsubst_appVarSub_inrP] at hfg1'
        exact .pushoutRec_cong hA' hB' hC' hf' hg' hMwf' hM' hfl' hfr' hfg' hfg0' hfg1' (hx.tsubst hΔ hγ)
    | _, _, _, _, _, _, _, .coePushout_refl hrr' hA hB hC hf hg hb, _, _, _ => fun hΔ hγ => by
        simp only [Ty.tsubst, Ty.dsubst1_tsubst, Tm.dsubst1_tsubst]
        have hf' := hf.tsubst hΔ.dshift hγ.dshift; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hf'
        have hg' := hg.tsubst hΔ.dshift hγ.dshift; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hg'
        have hb' := hb.tsubst hΔ hγ; simp only [Ty.tsubst, Ty.dsubst1_tsubst, Tm.dsubst1_tsubst] at hb'
        exact .coePushout_refl hrr' (hA.tsubst hΔ.dshift hγ.dshift) (hB.tsubst hΔ.dshift hγ.dshift)
          (hC.tsubst hΔ.dshift hγ.dshift) hf' hg' hb'
    | _, _, _, _, _, _, _, .coePushout_inlP hA hB hC hf hg ha, _, _, _ => fun hΔ hγ => by
        simp only [Tm.tsubst, Tm.coe, Ty.tsubst, Ty.dsubst1_tsubst, Tm.dsubst1_tsubst]
        have hf' := hf.tsubst hΔ.dshift hγ.dshift; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hf'
        have hg' := hg.tsubst hΔ.dshift hγ.dshift; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hg'
        have ha' := ha.tsubst hΔ hγ; rw [Ty.dsubst1_tsubst] at ha'
        exact .coePushout_inlP (hA.tsubst hΔ.dshift hγ.dshift) (hB.tsubst hΔ.dshift hγ.dshift)
          (hC.tsubst hΔ.dshift hγ.dshift) hf' hg' ha'
    | _, _, _, _, _, _, _, .coePushout_inrP hA hB hC hf hg hb, _, _, _ => fun hΔ hγ => by
        simp only [Tm.tsubst, Tm.coe, Ty.tsubst, Ty.dsubst1_tsubst, Tm.dsubst1_tsubst]
        have hf' := hf.tsubst hΔ.dshift hγ.dshift; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hf'
        have hg' := hg.tsubst hΔ.dshift hγ.dshift; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hg'
        have hb' := hb.tsubst hΔ hγ; rw [Ty.dsubst1_tsubst] at hb'
        exact .coePushout_inrP (hA.tsubst hΔ.dshift hγ.dshift) (hB.tsubst hΔ.dshift hγ.dshift)
          (hC.tsubst hΔ.dshift hγ.dshift) hf' hg' hb'
    | _, _, _, _, _, _, _, .coePushout_glueP hA hB hC hf hg hc, _, _, _ => fun hΔ hγ => by
        rw [coePushoutGlueReduct_tsubst]
        simp only [Tm.tsubst, Ty.tsubst, Ty.dsubst1_tsubst, Tm.dsubst1_tsubst]
        have hf' := hf.tsubst hΔ.dshift hγ.dshift; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hf'
        have hg' := hg.tsubst hΔ.dshift hγ.dshift; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hg'
        have hc' := hc.tsubst hΔ hγ; rw [Ty.dsubst1_tsubst] at hc'
        exact .coePushout_glueP (hA.tsubst hΔ.dshift hγ.dshift) (hB.tsubst hΔ.dshift hγ.dshift)
          (hC.tsubst hΔ.dshift hγ.dshift) hf' hg' hc'
    | _, _, _, _, _, _, _, .coePushout_fhcom hA hB hC hf hg hv hc hcap, _, _, _ => fun hΔ hγ => by
        rw [coePushoutFhcomReduct_tsubst]
        simp only [Tm.tsubst, Ty.tsubst, Ty.dsubst1_tsubst, Tm.dsubst1_tsubst]
        have hf' := hf.tsubst hΔ.dshift hγ.dshift; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hf'
        have hg' := hg.tsubst hΔ.dshift hγ.dshift; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hg'
        have hv' := hv.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _)
        simp only [Ty.tsubst, ← Ty.dshift_tsubst, ← Tm.dshift_tsubst, Ty.dsubst1_tsubst, Tm.dsubst1_tsubst] at hv'
        have hc' := hc.tsubst hΔ hγ; simp only [Ty.tsubst, Ty.dsubst1_tsubst, Tm.dsubst1_tsubst] at hc'
        have hcap' := hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _)
        simp only [Tm.dsubst1_tsubst, Ty.tsubst, Ty.dsubst1_tsubst] at hcap'
        exact .coePushout_fhcom (hA.tsubst hΔ.dshift hγ.dshift) (hB.tsubst hΔ.dshift hγ.dshift)
          (hC.tsubst hΔ.dshift hγ.dshift) hf' hg' hv' hc' hcap'
    | _, _, _, _, _, _, _, .coePushout_cong hA hB hC hf hg hr hr' hb, _, _, _ => fun hΔ hγ => by
        simp only [Ty.tsubst, Ty.dsubst1_tsubst, Tm.dsubst1_tsubst]
        have hf' := hf.tsubst hΔ.dshift hγ.dshift; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hf'
        have hg' := hg.tsubst hΔ.dshift hγ.dshift; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hg'
        have hb' := hb.tsubst hΔ hγ; simp only [Ty.tsubst, Ty.dsubst1_tsubst, Tm.dsubst1_tsubst] at hb'
        exact .coePushout_cong (hA.tsubst hΔ.dshift hγ.dshift) (hB.tsubst hΔ.dshift hγ.dshift)
          (hC.tsubst hΔ.dshift hγ.dshift) hf' hg' hr hr' hb'
    | _, _, _, _, _, _, _, .com_pushout hA hB hC hf hg hu hb hcap, _, _, _ => fun hΔ hγ => by
        rw [comPushoutReduct_tsubst]
        simp only [Tm.tsubst, Ty.tsubst, Ty.dsubst1_tsubst, Tm.dsubst1_tsubst]
        have hf' := hf.tsubst hΔ.dshift hγ.dshift; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hf'
        have hg' := hg.tsubst hΔ.dshift hγ.dshift; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hg'
        have hu' := hu.tsubst (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _)
        have hb' := hb.tsubst hΔ hγ; simp only [Ty.tsubst, Ty.dsubst1_tsubst, Tm.dsubst1_tsubst] at hb'
        have hcap' := hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _)
        simp only [Tm.dsubst1_tsubst, Ty.tsubst, Ty.dsubst1_tsubst] at hcap'
        exact .com_pushout (hA.tsubst hΔ.dshift hγ.dshift) (hB.tsubst hΔ.dshift hγ.dshift)
          (hC.tsubst hΔ.dshift hγ.dshift) hf' hg' hu' hb' hcap'
    | _, _, _, _, _, _, _, .lift_cPushout ha hb hc hf hg, _, _, _ => fun hΔ hγ => by
        have hf' := hf.tsubst hΔ hγ; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hf'
        have hg' := hg.tsubst hΔ hγ; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hg'
        exact .lift_cPushout (ha.tsubst hΔ hγ) (hb.tsubst hΔ hγ) (hc.tsubst hΔ hγ) hf' hg'
    | _, _, _, _, _, _, _, .cPushout_cong ha hb hc hf hg, _, _, _ => fun hΔ hγ => by
        have hf' := hf.tsubst hΔ hγ; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hf'
        have hg' := hg.tsubst hΔ hγ; simp only [Ty.tsubst, ← Ty.tshift_tsubst] at hg'
        exact .cPushout_cong (ha.tsubst hΔ hγ) (hb.tsubst hΔ hγ) (hc.tsubst hΔ hγ) hf' hg'
end

theorem TyWf.tsubst1 {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {B : Ty d (n + 1)} {u : Tm d n}
    (hΓ : CtxWf S Φ Γ) (hB : TyWf S Φ (.snoc Γ A) B) (hu : HasType S Φ Γ u A) :
    TyWf S Φ Γ (B.tsubst1 u) :=
  hB.tsubst hΓ (SubValid.single hΓ hu)

theorem HasType.tsubst1 {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {B : Ty d (n + 1)} {t : Tm d (n + 1)} {u : Tm d n}
    (hΓ : CtxWf S Φ Γ) (ht : HasType S Φ (.snoc Γ A) t B) (hu : HasType S Φ Γ u A) :
    HasType S Φ Γ (t.tsubst1 u) (B.tsubst1 u) :=
  ht.tsubst hΓ (SubValid.single hΓ hu)

theorem TyWf.tsubst2 {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {B : Ty d (n + 1)} {C : Ty d (n + 2)} {u1 u0 : Tm d n}
    (hΓ : CtxWf S Φ Γ) (hC : TyWf S Φ (.snoc (.snoc Γ A) B) C)
    (h1 : HasType S Φ Γ u1 A) (h0 : HasType S Φ Γ u0 (B.tsubst1 u1)) :
    TyWf S Φ Γ (C.tsubst2 u1 u0) :=
  hC.tsubst hΓ (SubValid.pair2 hΓ h1 h0)

theorem HasType.tsubst2 {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {B : Ty d (n + 1)} {C : Ty d (n + 2)} {t : Tm d (n + 2)} {u1 u0 : Tm d n}
    (hΓ : CtxWf S Φ Γ) (ht : HasType S Φ (.snoc (.snoc Γ A) B) t C)
    (h1 : HasType S Φ Γ u1 A) (h0 : HasType S Φ Γ u0 (B.tsubst1 u1)) :
    HasType S Φ Γ (t.tsubst2 u1 u0) (C.tsubst2 u1 u0) :=
  ht.tsubst hΓ (SubValid.pair2 hΓ h1 h0)

theorem HasType.tsubst3 {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {B : Ty d (n + 1)} {C : Ty d (n + 2)} {D : Ty d (n + 3)}
    {t : Tm d (n + 3)} {u2 u1 u0 : Tm d n}
    (hΓ : CtxWf S Φ Γ) (ht : HasType S Φ (.snoc (.snoc (.snoc Γ A) B) C) t D)
    (h2 : HasType S Φ Γ u2 A) (h1 : HasType S Φ Γ u1 (B.tsubst1 u2))
    (h0 : HasType S Φ Γ u0 (C.tsubst2 u2 u1)) :
    HasType S Φ Γ (t.tsubst3 u2 u1 u0) (D.tsubst3 u2 u1 u0) :=
  ht.tsubst hΓ (SubValid.pair3 hΓ h2 h1 h0)

theorem TyEq.tsubst1 {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {B B' : Ty d (n + 1)} {u : Tm d n}
    (hΓ : CtxWf S Φ Γ) (hB : TyEq S Φ (.snoc Γ A) B B') (hu : HasType S Φ Γ u A) :
    TyEq S Φ Γ (B.tsubst1 u) (B'.tsubst1 u) :=
  hB.tsubst hΓ (SubValid.single hΓ hu)

theorem TmEq.tsubst1 {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {B : Ty d (n + 1)} {t t' : Tm d (n + 1)} {u : Tm d n}
    (hΓ : CtxWf S Φ Γ) (ht : TmEq S Φ (.snoc Γ A) t t' B) (hu : HasType S Φ Γ u A) :
    TmEq S Φ Γ (t.tsubst1 u) (t'.tsubst1 u) (B.tsubst1 u) :=
  ht.tsubst hΓ (SubValid.single hΓ hu)

end Feijoa.Rules
