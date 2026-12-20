module

public import Feijoa.Rules.Stability.SigFace

@[expose] public section

namespace Feijoa.Rules

open Feijoa.Syntax

/-! ## 4. Dimension Substitution Stability (`dsubst`, Including Diagonals) -/

private theorem dsubst_mk_pathP_ty {S : Sig} {k d n : Nat} (σ : DSub k d)
    {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n} {a0 a1 : Tm d n}
    (hA : TyWf S (Φ.dshift.dsubst (DSub.lift σ)) (Γ.dshift.dsubst (DSub.lift σ)) (A.dsubst (DSub.lift σ)))
    (h0 : HasType S (Φ.dsubst σ) (Γ.dsubst σ) (a0.dsubst σ) ((A.dsubst1 .zero).dsubst σ))
    (h1 : HasType S (Φ.dsubst σ) (Γ.dsubst σ) (a1.dsubst σ) ((A.dsubst1 .one).dsubst σ)) :
    TyWf S (Φ.dsubst σ) (Γ.dsubst σ) ((Ty.pathP A a0 a1).dsubst σ) := by
  rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA
  rw [Ty.dsubst1_dsubst] at h0 h1
  exact .pathP hA h0 h1

private theorem dsubst_mk_com {S : Sig} {k d n : Nat} (σ : DSub k d)
    {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d}
    {t : Tm (d + 1) n} {b : Tm d n}
    (hA : TyWf S (Φ.dshift.dsubst (DSub.lift σ)) (Γ.dshift.dsubst (DSub.lift σ)) (A.dsubst (DSub.lift σ)))
    (ht : HasType S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (t.dsubst (DSub.lift σ)) (A.dsubst (DSub.lift σ)))
    (hb : HasType S (Φ.dsubst σ) (Γ.dsubst σ) (b.dsubst σ) ((A.dsubst1 r).dsubst σ))
    (hcap : TmEq S (FaceCtx.dsubst σ (φ :: Φ)) (Γ.dsubst σ) ((t.dsubst1 r).dsubst σ) (b.dsubst σ) ((A.dsubst1 r).dsubst σ)) :
    HasType S (Φ.dsubst σ) (Γ.dsubst σ) ((Tm.com A r r' φ t b).dsubst σ) ((A.dsubst1 r').dsubst σ) := by
  rw [Ty.dsubst1_dsubst]
  rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA
  rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at ht
  rw [Ty.dsubst1_dsubst] at hb
  rw [Tm.dsubst1_dsubst, Ty.dsubst1_dsubst] at hcap
  exact .com hA ht hb hcap

private theorem dsubst_mk_fhcom {S : Sig} {k d n : Nat} (σ : DSub k d)
    {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {r r' : Dim d} {φ : Cof d}
    {t : Tm (d + 1) n} {b : Tm d n}
    (hd : A.hasFhcom = true)
    (hA : TyWf S (Φ.dsubst σ) (Γ.dsubst σ) (A.dsubst σ))
    (ht : HasType S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (t.dsubst (DSub.lift σ)) (A.dshift.dsubst (DSub.lift σ)))
    (hb : HasType S (Φ.dsubst σ) (Γ.dsubst σ) (b.dsubst σ) (A.dsubst σ))
    (hcap : TmEq S (FaceCtx.dsubst σ (φ :: Φ)) (Γ.dsubst σ) ((t.dsubst1 r).dsubst σ) (b.dsubst σ) (A.dsubst σ)) :
    HasType S (Φ.dsubst σ) (Γ.dsubst σ) ((Tm.fhcom A r r' φ t b).dsubst σ) (A.dsubst σ) := by
  have hd' : (A.dsubst σ).hasFhcom = true := by rw [Ty.hasFhcom_dsubst]; exact hd
  rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst, ← Ty.dshift_dsubst] at ht
  rw [Tm.dsubst1_dsubst] at hcap
  exact .fhcom hd' hA ht hb hcap

private theorem dsubst_mk_com_pi {S : Sig} {k d n : Nat} (σ : DSub k d)
    {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n} {B : Ty (d + 1) (n + 1)}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hA : TyWf S (Φ.dshift.dsubst (DSub.lift σ)) (Γ.dshift.dsubst (DSub.lift σ)) (A.dsubst (DSub.lift σ)))
    (hB : TyWf S (Φ.dshift.dsubst (DSub.lift σ)) ((Ctx.snoc Γ.dshift A).dsubst (DSub.lift σ)) (B.dsubst (DSub.lift σ)))
    (ht : HasType S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (t.dsubst (DSub.lift σ)) ((Ty.pi A B).dsubst (DSub.lift σ)))
    (hb : HasType S (Φ.dsubst σ) (Γ.dsubst σ) (b.dsubst σ) ((Ty.pi (A.dsubst1 r) (B.dsubst1 r)).dsubst σ))
    (hcap : TmEq S (FaceCtx.dsubst σ (φ :: Φ)) (Γ.dsubst σ) ((t.dsubst1 r).dsubst σ) (b.dsubst σ) ((Ty.pi (A.dsubst1 r) (B.dsubst1 r)).dsubst σ)) :
    TmEq S (Φ.dsubst σ) (Γ.dsubst σ) ((Tm.com (.pi A B) r r' φ t b).dsubst σ)
      ((comPiReduct A B r r' φ t b).dsubst σ) ((Ty.pi (A.dsubst1 r') (B.dsubst1 r')).dsubst σ) := by
  rw [comPiReduct_dsubst]
  simp only [Tm.dsubst, Ty.dsubst, Ty.dsubst1_dsubst]
  rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA
  simp only [Ctx.dsubst, FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hB
  rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at ht
  simp only [Ty.dsubst, Ty.dsubst1_dsubst] at hb
  simp only [Tm.dsubst1_dsubst, Ty.dsubst, Ty.dsubst1_dsubst] at hcap
  exact .com_pi hA hB ht hb hcap

private theorem dsubst_mk_com_sigma {S : Sig} {k d n : Nat} (σ : DSub k d)
    {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n} {B : Ty (d + 1) (n + 1)}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hA : TyWf S (Φ.dshift.dsubst (DSub.lift σ)) (Γ.dshift.dsubst (DSub.lift σ)) (A.dsubst (DSub.lift σ)))
    (hB : TyWf S (Φ.dshift.dsubst (DSub.lift σ)) ((Ctx.snoc Γ.dshift A).dsubst (DSub.lift σ)) (B.dsubst (DSub.lift σ)))
    (ht : HasType S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (t.dsubst (DSub.lift σ)) ((Ty.sigma A B).dsubst (DSub.lift σ)))
    (hb : HasType S (Φ.dsubst σ) (Γ.dsubst σ) (b.dsubst σ) ((Ty.sigma (A.dsubst1 r) (B.dsubst1 r)).dsubst σ))
    (hcap : TmEq S (FaceCtx.dsubst σ (φ :: Φ)) (Γ.dsubst σ) ((t.dsubst1 r).dsubst σ) (b.dsubst σ) ((Ty.sigma (A.dsubst1 r) (B.dsubst1 r)).dsubst σ)) :
    TmEq S (Φ.dsubst σ) (Γ.dsubst σ) ((Tm.com (.sigma A B) r r' φ t b).dsubst σ)
      ((comSigmaReduct A B r r' φ t b).dsubst σ) ((Ty.sigma (A.dsubst1 r') (B.dsubst1 r')).dsubst σ) := by
  rw [comSigmaReduct_dsubst]
  simp only [Tm.dsubst, Ty.dsubst, Ty.dsubst1_dsubst]
  rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA
  simp only [Ctx.dsubst, FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hB
  rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at ht
  simp only [Ty.dsubst, Ty.dsubst1_dsubst] at hb
  simp only [Tm.dsubst1_dsubst, Ty.dsubst, Ty.dsubst1_dsubst] at hcap
  exact .com_sigma hA hB ht hb hcap

private theorem dsubst_mk_com_pathP {S : Sig} {k d n : Nat} (σ : DSub k d)
    {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 2) n} {a0 a1 : Tm (d + 1) n}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hA : TyWf S (Φ.dshift.dshift.dsubst (DSub.lift (DSub.lift σ))) (Γ.dshift.dshift.dsubst (DSub.lift (DSub.lift σ))) (A.dsubst (DSub.lift (DSub.lift σ))))
    (ha0 : HasType S (Φ.dshift.dsubst (DSub.lift σ)) (Γ.dshift.dsubst (DSub.lift σ)) (a0.dsubst (DSub.lift σ)) ((A.dsubst1 .zero).dsubst (DSub.lift σ)))
    (ha1 : HasType S (Φ.dshift.dsubst (DSub.lift σ)) (Γ.dshift.dsubst (DSub.lift σ)) (a1.dsubst (DSub.lift σ)) ((A.dsubst1 .one).dsubst (DSub.lift σ)))
    (ht : HasType S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (t.dsubst (DSub.lift σ)) ((Ty.pathP A a0 a1).dsubst (DSub.lift σ)))
    (hb : HasType S (Φ.dsubst σ) (Γ.dsubst σ) (b.dsubst σ) (((Ty.pathP A a0 a1).dsubst1 r).dsubst σ))
    (hcap : TmEq S (FaceCtx.dsubst σ (φ :: Φ)) (Γ.dsubst σ) ((t.dsubst1 r).dsubst σ) (b.dsubst σ) (((Ty.pathP A a0 a1).dsubst1 r).dsubst σ)) :
    TmEq S (Φ.dsubst σ) (Γ.dsubst σ) ((Tm.com (.pathP A a0 a1) r r' φ t b).dsubst σ)
      ((comPathPReduct A a0 a1 r r' φ t b).dsubst σ) (((Ty.pathP A a0 a1).dsubst1 r').dsubst σ) := by
  rw [comPathPReduct_dsubst, Ty.dsubst1_dsubst]
  rw [FaceCtx.dshift_dsubst, FaceCtx.dshift_dsubst, ctx_dshift_dsubst, ctx_dshift_dsubst] at hA
  rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst, Ty.dsubst1_dsubst] at ha0 ha1
  rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at ht
  rw [Ty.dsubst1_dsubst] at hb
  rw [Tm.dsubst1_dsubst, Ty.dsubst1_dsubst] at hcap
  exact .com_pathP hA ha0 ha1 ht hb hcap

private theorem dsubst_mk_com_sum_inl {S : Sig} {k d n : Nat} (σ : DSub k d)
    {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d}
    {t t0 : Tm (d + 1) n} {b b0 : Tm d n}
    (hA : TyWf S (Φ.dshift.dsubst (DSub.lift σ)) (Γ.dshift.dsubst (DSub.lift σ)) (A.dsubst (DSub.lift σ)))
    (hB : TyWf S (Φ.dshift.dsubst (DSub.lift σ)) (Γ.dshift.dsubst (DSub.lift σ)) (B.dsubst (DSub.lift σ)))
    (ht : HasType S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (t.dsubst (DSub.lift σ)) ((Ty.sum A B).dsubst (DSub.lift σ)))
    (ht0 : HasType S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (t0.dsubst (DSub.lift σ)) (A.dsubst (DSub.lift σ)))
    (hteq : TmEq S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (t.dsubst (DSub.lift σ)) ((Tm.inl t0).dsubst (DSub.lift σ)) ((Ty.sum A B).dsubst (DSub.lift σ)))
    (hb : HasType S (Φ.dsubst σ) (Γ.dsubst σ) (b.dsubst σ) ((Ty.sum (A.dsubst1 r) (B.dsubst1 r)).dsubst σ))
    (hb0 : HasType S (Φ.dsubst σ) (Γ.dsubst σ) (b0.dsubst σ) ((A.dsubst1 r).dsubst σ))
    (hbeq : TmEq S (Φ.dsubst σ) (Γ.dsubst σ) (b.dsubst σ) ((Tm.inl b0).dsubst σ) ((Ty.sum (A.dsubst1 r) (B.dsubst1 r)).dsubst σ))
    (hcap : TmEq S (FaceCtx.dsubst σ (φ :: Φ)) (Γ.dsubst σ) ((t.dsubst1 r).dsubst σ) (b.dsubst σ) ((Ty.sum (A.dsubst1 r) (B.dsubst1 r)).dsubst σ))
    (hcap0 : TmEq S (FaceCtx.dsubst σ (φ :: Φ)) (Γ.dsubst σ) ((t0.dsubst1 r).dsubst σ) (b0.dsubst σ) ((A.dsubst1 r).dsubst σ)) :
    TmEq S (Φ.dsubst σ) (Γ.dsubst σ) ((Tm.com (.sum A B) r r' φ t b).dsubst σ)
      ((Tm.inl (.com A r r' φ t0 b0)).dsubst σ) ((Ty.sum (A.dsubst1 r') (B.dsubst1 r')).dsubst σ) := by
  simp only [Tm.dsubst, Ty.dsubst, Ty.dsubst1_dsubst]
  rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA hB
  rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at ht ht0 hteq
  simp only [Ty.dsubst, Ty.dsubst1_dsubst] at hb hbeq
  rw [Ty.dsubst1_dsubst] at hb0
  simp only [Tm.dsubst1_dsubst, Ty.dsubst, Ty.dsubst1_dsubst] at hcap
  rw [Tm.dsubst1_dsubst, Ty.dsubst1_dsubst] at hcap0
  exact .com_sum_inl hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0

private theorem dsubst_mk_com_sum_inr {S : Sig} {k d n : Nat} (σ : DSub k d)
    {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d}
    {t t0 : Tm (d + 1) n} {b b0 : Tm d n}
    (hA : TyWf S (Φ.dshift.dsubst (DSub.lift σ)) (Γ.dshift.dsubst (DSub.lift σ)) (A.dsubst (DSub.lift σ)))
    (hB : TyWf S (Φ.dshift.dsubst (DSub.lift σ)) (Γ.dshift.dsubst (DSub.lift σ)) (B.dsubst (DSub.lift σ)))
    (ht : HasType S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (t.dsubst (DSub.lift σ)) ((Ty.sum A B).dsubst (DSub.lift σ)))
    (ht0 : HasType S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (t0.dsubst (DSub.lift σ)) (B.dsubst (DSub.lift σ)))
    (hteq : TmEq S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (t.dsubst (DSub.lift σ)) ((Tm.inr t0).dsubst (DSub.lift σ)) ((Ty.sum A B).dsubst (DSub.lift σ)))
    (hb : HasType S (Φ.dsubst σ) (Γ.dsubst σ) (b.dsubst σ) ((Ty.sum (A.dsubst1 r) (B.dsubst1 r)).dsubst σ))
    (hb0 : HasType S (Φ.dsubst σ) (Γ.dsubst σ) (b0.dsubst σ) ((B.dsubst1 r).dsubst σ))
    (hbeq : TmEq S (Φ.dsubst σ) (Γ.dsubst σ) (b.dsubst σ) ((Tm.inr b0).dsubst σ) ((Ty.sum (A.dsubst1 r) (B.dsubst1 r)).dsubst σ))
    (hcap : TmEq S (FaceCtx.dsubst σ (φ :: Φ)) (Γ.dsubst σ) ((t.dsubst1 r).dsubst σ) (b.dsubst σ) ((Ty.sum (A.dsubst1 r) (B.dsubst1 r)).dsubst σ))
    (hcap0 : TmEq S (FaceCtx.dsubst σ (φ :: Φ)) (Γ.dsubst σ) ((t0.dsubst1 r).dsubst σ) (b0.dsubst σ) ((B.dsubst1 r).dsubst σ)) :
    TmEq S (Φ.dsubst σ) (Γ.dsubst σ) ((Tm.com (.sum A B) r r' φ t b).dsubst σ)
      ((Tm.inr (.com B r r' φ t0 b0)).dsubst σ) ((Ty.sum (A.dsubst1 r') (B.dsubst1 r')).dsubst σ) := by
  simp only [Tm.dsubst, Ty.dsubst, Ty.dsubst1_dsubst]
  rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA hB
  rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at ht ht0 hteq
  simp only [Ty.dsubst, Ty.dsubst1_dsubst] at hb hbeq
  rw [Ty.dsubst1_dsubst] at hb0
  simp only [Tm.dsubst1_dsubst, Ty.dsubst, Ty.dsubst1_dsubst] at hcap
  rw [Tm.dsubst1_dsubst, Ty.dsubst1_dsubst] at hcap0
  exact .com_sum_inr hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0

private theorem dsubst_mk_fhcom_inl {S : Sig} {k d n : Nat} (σ : DSub k d)
    {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n} {r r' : Dim d} {φ : Cof d}
    {t t0 : Tm (d + 1) n} {b b0 : Tm d n}
    (hA : TyWf S (Φ.dsubst σ) (Γ.dsubst σ) (A.dsubst σ))
    (hB : TyWf S (Φ.dsubst σ) (Γ.dsubst σ) (B.dsubst σ))
    (ht : HasType S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (t.dsubst (DSub.lift σ)) ((Ty.sum A B).dshift.dsubst (DSub.lift σ)))
    (ht0 : HasType S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (t0.dsubst (DSub.lift σ)) (A.dshift.dsubst (DSub.lift σ)))
    (hteq : TmEq S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (t.dsubst (DSub.lift σ)) ((Tm.inl t0).dsubst (DSub.lift σ)) ((Ty.sum A B).dshift.dsubst (DSub.lift σ)))
    (hb : HasType S (Φ.dsubst σ) (Γ.dsubst σ) (b.dsubst σ) ((Ty.sum A B).dsubst σ))
    (hb0 : HasType S (Φ.dsubst σ) (Γ.dsubst σ) (b0.dsubst σ) (A.dsubst σ))
    (hbeq : TmEq S (Φ.dsubst σ) (Γ.dsubst σ) (b.dsubst σ) ((Tm.inl b0).dsubst σ) ((Ty.sum A B).dsubst σ))
    (hcap : TmEq S (FaceCtx.dsubst σ (φ :: Φ)) (Γ.dsubst σ) ((t.dsubst1 r).dsubst σ) (b.dsubst σ) ((Ty.sum A B).dsubst σ))
    (hcap0 : TmEq S (FaceCtx.dsubst σ (φ :: Φ)) (Γ.dsubst σ) ((t0.dsubst1 r).dsubst σ) (b0.dsubst σ) (A.dsubst σ)) :
    TmEq S (Φ.dsubst σ) (Γ.dsubst σ) ((Tm.fhcom (.sum A B) r r' φ t b).dsubst σ)
      ((Tm.inl (.com A.dshift r r' φ t0 b0)).dsubst σ) ((Ty.sum A B).dsubst σ) := by
  simp only [Tm.dsubst, Ty.dsubst, ← Ty.dshift_dsubst]
  rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst, ← Ty.dshift_dsubst] at ht ht0 hteq
  rw [Tm.dsubst1_dsubst] at hcap hcap0
  exact .fhcom_inl hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0

private theorem dsubst_mk_fhcom_inr {S : Sig} {k d n : Nat} (σ : DSub k d)
    {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n} {r r' : Dim d} {φ : Cof d}
    {t t0 : Tm (d + 1) n} {b b0 : Tm d n}
    (hA : TyWf S (Φ.dsubst σ) (Γ.dsubst σ) (A.dsubst σ))
    (hB : TyWf S (Φ.dsubst σ) (Γ.dsubst σ) (B.dsubst σ))
    (ht : HasType S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (t.dsubst (DSub.lift σ)) ((Ty.sum A B).dshift.dsubst (DSub.lift σ)))
    (ht0 : HasType S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (t0.dsubst (DSub.lift σ)) (B.dshift.dsubst (DSub.lift σ)))
    (hteq : TmEq S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (t.dsubst (DSub.lift σ)) ((Tm.inr t0).dsubst (DSub.lift σ)) ((Ty.sum A B).dshift.dsubst (DSub.lift σ)))
    (hb : HasType S (Φ.dsubst σ) (Γ.dsubst σ) (b.dsubst σ) ((Ty.sum A B).dsubst σ))
    (hb0 : HasType S (Φ.dsubst σ) (Γ.dsubst σ) (b0.dsubst σ) (B.dsubst σ))
    (hbeq : TmEq S (Φ.dsubst σ) (Γ.dsubst σ) (b.dsubst σ) ((Tm.inr b0).dsubst σ) ((Ty.sum A B).dsubst σ))
    (hcap : TmEq S (FaceCtx.dsubst σ (φ :: Φ)) (Γ.dsubst σ) ((t.dsubst1 r).dsubst σ) (b.dsubst σ) ((Ty.sum A B).dsubst σ))
    (hcap0 : TmEq S (FaceCtx.dsubst σ (φ :: Φ)) (Γ.dsubst σ) ((t0.dsubst1 r).dsubst σ) (b0.dsubst σ) (B.dsubst σ)) :
    TmEq S (Φ.dsubst σ) (Γ.dsubst σ) ((Tm.fhcom (.sum A B) r r' φ t b).dsubst σ)
      ((Tm.inr (.com B.dshift r r' φ t0 b0)).dsubst σ) ((Ty.sum A B).dsubst σ) := by
  simp only [Tm.dsubst, Ty.dsubst, ← Ty.dshift_dsubst]
  rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst, ← Ty.dshift_dsubst] at ht ht0 hteq
  rw [Tm.dsubst1_dsubst] at hcap hcap0
  exact .fhcom_inr hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0

private theorem dsubst_mk_com_cong {S : Sig} {k d n : Nat} (σ : DSub k d)
    {Φ : FaceCtx d} {Γ : Ctx d n} {A A' : Ty (d + 1) n} {r1 r2 r1' r2' : Dim d} {φ1 φ2 : Cof d}
    {t1 t2 : Tm (d + 1) n} {b1 b2 : Tm d n}
    (hA : TyEq S (Φ.dshift.dsubst (DSub.lift σ)) (Γ.dshift.dsubst (DSub.lift σ)) (A.dsubst (DSub.lift σ)) (A'.dsubst (DSub.lift σ)))
    (hr : CofEntails Φ (.ceq r1 r2)) (hr' : CofEntails Φ (.ceq r1' r2')) (hφ : CofEq Φ φ1 φ2)
    (ht : TmEq S (FaceCtx.dsubst (DSub.lift σ) (φ1.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (t1.dsubst (DSub.lift σ)) (t2.dsubst (DSub.lift σ)) (A.dsubst (DSub.lift σ)))
    (hb : TmEq S (Φ.dsubst σ) (Γ.dsubst σ) (b1.dsubst σ) (b2.dsubst σ) ((A.dsubst1 r1).dsubst σ))
    (hcap : TmEq S (FaceCtx.dsubst σ (φ1 :: Φ)) (Γ.dsubst σ) ((t1.dsubst1 r1).dsubst σ) (b1.dsubst σ) ((A.dsubst1 r1).dsubst σ)) :
    TmEq S (Φ.dsubst σ) (Γ.dsubst σ) ((Tm.com A r1 r1' φ1 t1 b1).dsubst σ)
      ((Tm.com A' r2 r2' φ2 t2 b2).dsubst σ) ((A.dsubst1 r1').dsubst σ) := by
  rw [Ty.dsubst1_dsubst]
  rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA
  rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at ht
  rw [Ty.dsubst1_dsubst] at hb
  rw [Tm.dsubst1_dsubst, Ty.dsubst1_dsubst] at hcap
  exact .com_cong hA (hr.dsubst σ) (hr'.dsubst σ) (hφ.dsubst σ) ht hb hcap

private theorem dsubst_mk_fhcom_cong {S : Sig} {k d n : Nat} (σ : DSub k d)
    {Φ : FaceCtx d} {Γ : Ctx d n} {A A' : Ty d n} {r1 r2 r1' r2' : Dim d} {φ1 φ2 : Cof d}
    {t1 t2 : Tm (d + 1) n} {b1 b2 : Tm d n}
    (hd1 : A.hasFhcom = true) (hd2 : A'.hasFhcom = true)
    (hA : TyEq S (Φ.dsubst σ) (Γ.dsubst σ) (A.dsubst σ) (A'.dsubst σ))
    (hr : CofEntails Φ (.ceq r1 r2)) (hr' : CofEntails Φ (.ceq r1' r2')) (hφ : CofEq Φ φ1 φ2)
    (ht : TmEq S (FaceCtx.dsubst (DSub.lift σ) (φ1.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (t1.dsubst (DSub.lift σ)) (t2.dsubst (DSub.lift σ)) (A.dshift.dsubst (DSub.lift σ)))
    (hb : TmEq S (Φ.dsubst σ) (Γ.dsubst σ) (b1.dsubst σ) (b2.dsubst σ) (A.dsubst σ))
    (hcap : TmEq S (FaceCtx.dsubst σ (φ1 :: Φ)) (Γ.dsubst σ) ((t1.dsubst1 r1).dsubst σ) (b1.dsubst σ) (A.dsubst σ)) :
    TmEq S (Φ.dsubst σ) (Γ.dsubst σ) ((Tm.fhcom A r1 r1' φ1 t1 b1).dsubst σ)
      ((Tm.fhcom A' r2 r2' φ2 t2 b2).dsubst σ) (A.dsubst σ) := by
  have hd1' : (A.dsubst σ).hasFhcom = true := by rw [Ty.hasFhcom_dsubst]; exact hd1
  have hd2' : (A'.dsubst σ).hasFhcom = true := by rw [Ty.hasFhcom_dsubst]; exact hd2
  rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst, ← Ty.dshift_dsubst] at ht
  rw [Tm.dsubst1_dsubst] at hcap
  exact .fhcom_cong hd1' hd2' hA (hr.dsubst σ) (hr'.dsubst σ) (hφ.dsubst σ) ht hb hcap

private theorem dsubst_mk_com_glue {S : Sig} {k d n : Nat} (σ : DSub k d)
    {Φ : FaceCtx d} {Γ : Ctx d n}
    {α : Cof (d + 1)} {T B : Ty (d + 1) n} {e : Tm (d + 1) n}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hT : TyWf S (FaceCtx.dsubst (DSub.lift σ) (α :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (T.dsubst (DSub.lift σ)))
    (hB : TyWf S (Φ.dshift.dsubst (DSub.lift σ)) (Γ.dshift.dsubst (DSub.lift σ)) (B.dsubst (DSub.lift σ)))
    (he : HasType S (FaceCtx.dsubst (DSub.lift σ) (α :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (e.dsubst (DSub.lift σ)) ((equivTy T B).dsubst (DSub.lift σ)))
    (ht : HasType S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (t.dsubst (DSub.lift σ)) ((Ty.glue α T e B).dsubst (DSub.lift σ)))
    (hb : HasType S (Φ.dsubst σ) (Γ.dsubst σ) (b.dsubst σ) (((Ty.glue α T e B).dsubst1 r).dsubst σ))
    (hcap : TmEq S (FaceCtx.dsubst σ (φ :: Φ)) (Γ.dsubst σ) ((t.dsubst1 r).dsubst σ) (b.dsubst σ) (((Ty.glue α T e B).dsubst1 r).dsubst σ)) :
    TmEq S (Φ.dsubst σ) (Γ.dsubst σ)
      ((Tm.com (.glue α T e B) r r' φ t b).dsubst σ)
      ((comGlueReduct α T e B r r' φ t b).dsubst σ)
      (((Ty.glue α T e B).dsubst1 r').dsubst σ) := by
  rw [Ty.dsubst1_dsubst, comGlueReduct_dsubst]
  change TyWf S ((α.dsubst (DSub.lift σ)) :: (Φ.dshift.dsubst (DSub.lift σ))) _ _ at hT
  rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hT
  rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hB
  change HasType S ((α.dsubst (DSub.lift σ)) :: (Φ.dshift.dsubst (DSub.lift σ))) _ _ _ at he
  rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst, equivTy_dsubst] at he
  rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at ht
  rw [Ty.dsubst1_dsubst] at hb
  rw [Tm.dsubst1_dsubst, Ty.dsubst1_dsubst] at hcap
  exact .com_glue hT hB he ht hb hcap

private theorem dsubst_mk_com_u {S : Sig} {k d n : Nat} (σ : DSub k d)
    {Φ : FaceCtx d} {Γ : Ctx d n} {l : Lvl}
    {r r' : Dim d} {α : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hΓ : CtxWf S (Φ.dsubst σ) (Γ.dsubst σ))
    (ht : HasType S (FaceCtx.dsubst (DSub.lift σ) (α.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ)) (t.dsubst (DSub.lift σ)) (.u l))
    (hb : HasType S (Φ.dsubst σ) (Γ.dsubst σ) (b.dsubst σ) (.u l))
    (hcap : TmEq S (FaceCtx.dsubst σ (α :: Φ)) (Γ.dsubst σ) ((t.dsubst1 r).dsubst σ) (b.dsubst σ) (.u l)) :
    TmEq S (Φ.dsubst σ) (Γ.dsubst σ)
      ((Tm.com (.u l) r r' α t b).dsubst σ)
      ((comUReduct r r' α t b).dsubst σ)
      (.u l) := by
  rw [comUReduct_dsubst]
  rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at ht
  rw [Tm.dsubst1_dsubst] at hcap
  exact .com_u hΓ ht hb hcap

private theorem dsubst_mk_com_list_nil {S : Sig} {k d n : Nat} (σ : DSub k d)
    {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d}
    {t : Tm (d + 1) n} {b : Tm d n}
    (hA : TyWf S (Φ.dshift.dsubst (DSub.lift σ)) (Γ.dshift.dsubst (DSub.lift σ)) (A.dsubst (DSub.lift σ)))
    (ht : HasType S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ))
      (t.dsubst (DSub.lift σ)) (.list (A.dsubst (DSub.lift σ))))
    (hteq : TmEq S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ))
      (t.dsubst (DSub.lift σ)) .nil (.list (A.dsubst (DSub.lift σ))))
    (hb : HasType S (Φ.dsubst σ) (Γ.dsubst σ) (b.dsubst σ) (.list ((A.dsubst1 r).dsubst σ)))
    (hbeq : TmEq S (Φ.dsubst σ) (Γ.dsubst σ) (b.dsubst σ) .nil (.list ((A.dsubst1 r).dsubst σ))) :
    TmEq S (Φ.dsubst σ) (Γ.dsubst σ)
      ((Tm.com (.list A) r r' φ t b).dsubst σ) .nil (.list ((A.dsubst1 r').dsubst σ)) := by
  rw [Ty.dsubst1_dsubst]
  rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA
  rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at ht hteq
  rw [Ty.dsubst1_dsubst] at hb hbeq
  exact .com_list_nil hA ht hteq hb hbeq

private theorem dsubst_mk_com_list_cons {S : Sig} {k d n : Nat} (σ : DSub k d)
    {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d}
    {t th tt : Tm (d + 1) n} {b bh bt : Tm d n}
    (hA : TyWf S (Φ.dshift.dsubst (DSub.lift σ)) (Γ.dshift.dsubst (DSub.lift σ)) (A.dsubst (DSub.lift σ)))
    (ht : HasType S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ))
      (t.dsubst (DSub.lift σ)) (.list (A.dsubst (DSub.lift σ))))
    (hth : HasType S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ))
      (th.dsubst (DSub.lift σ)) (A.dsubst (DSub.lift σ)))
    (htt : HasType S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ))
      (tt.dsubst (DSub.lift σ)) (.list (A.dsubst (DSub.lift σ))))
    (hteq : TmEq S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ))
      (t.dsubst (DSub.lift σ)) (.cons (th.dsubst (DSub.lift σ)) (tt.dsubst (DSub.lift σ))) (.list (A.dsubst (DSub.lift σ))))
    (hb : HasType S (Φ.dsubst σ) (Γ.dsubst σ) (b.dsubst σ) (.list ((A.dsubst1 r).dsubst σ)))
    (hbh : HasType S (Φ.dsubst σ) (Γ.dsubst σ) (bh.dsubst σ) ((A.dsubst1 r).dsubst σ))
    (hbt : HasType S (Φ.dsubst σ) (Γ.dsubst σ) (bt.dsubst σ) (.list ((A.dsubst1 r).dsubst σ)))
    (hbeq : TmEq S (Φ.dsubst σ) (Γ.dsubst σ) (b.dsubst σ) (.cons (bh.dsubst σ) (bt.dsubst σ)) (.list ((A.dsubst1 r).dsubst σ)))
    (hcap : TmEq S (FaceCtx.dsubst σ (φ :: Φ)) (Γ.dsubst σ) ((t.dsubst1 r).dsubst σ) (b.dsubst σ) (.list ((A.dsubst1 r).dsubst σ)))
    (hcaph : TmEq S (FaceCtx.dsubst σ (φ :: Φ)) (Γ.dsubst σ) ((th.dsubst1 r).dsubst σ) (bh.dsubst σ) ((A.dsubst1 r).dsubst σ))
    (hcapt : TmEq S (FaceCtx.dsubst σ (φ :: Φ)) (Γ.dsubst σ) ((tt.dsubst1 r).dsubst σ) (bt.dsubst σ) (.list ((A.dsubst1 r).dsubst σ))) :
    TmEq S (Φ.dsubst σ) (Γ.dsubst σ)
      ((Tm.com (.list A) r r' φ t b).dsubst σ)
      ((Tm.cons (.com A r r' φ th bh) (.com (.list A) r r' φ tt bt)).dsubst σ)
      (.list ((A.dsubst1 r').dsubst σ)) := by
  rw [Ty.dsubst1_dsubst]
  rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA
  rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at ht hth htt hteq
  rw [Ty.dsubst1_dsubst] at hb hbh hbt hbeq
  rw [Tm.dsubst1_dsubst, Ty.dsubst1_dsubst] at hcap hcaph hcapt
  exact .com_list_cons hA ht hth htt hteq hb hbh hbt hbeq hcap hcaph hcapt

private theorem dsubst_mk_fhcom_nil {S : Sig} {k d n : Nat} (σ : DSub k d)
    {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {r r' : Dim d} {φ : Cof d}
    {t : Tm (d + 1) n} {b : Tm d n}
    (hA : TyWf S (Φ.dsubst σ) (Γ.dsubst σ) (A.dsubst σ))
    (ht : HasType S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ))
      (t.dsubst (DSub.lift σ)) ((Ty.list A).dshift.dsubst (DSub.lift σ)))
    (hteq : TmEq S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ))
      (t.dsubst (DSub.lift σ)) .nil ((Ty.list A).dshift.dsubst (DSub.lift σ)))
    (hb : HasType S (Φ.dsubst σ) (Γ.dsubst σ) (b.dsubst σ) (.list (A.dsubst σ)))
    (hbeq : TmEq S (Φ.dsubst σ) (Γ.dsubst σ) (b.dsubst σ) .nil (.list (A.dsubst σ))) :
    TmEq S (Φ.dsubst σ) (Γ.dsubst σ)
      ((Tm.fhcom (.list A) r r' φ t b).dsubst σ) .nil (.list (A.dsubst σ)) := by
  rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst, ← Ty.dshift_dsubst] at ht hteq
  exact .fhcom_nil hA ht hteq hb hbeq

private theorem dsubst_mk_fhcom_cons {S : Sig} {k d n : Nat} (σ : DSub k d)
    {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {r r' : Dim d} {φ : Cof d}
    {t th tt : Tm (d + 1) n} {b bh bt : Tm d n}
    (hA : TyWf S (Φ.dsubst σ) (Γ.dsubst σ) (A.dsubst σ))
    (ht : HasType S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ))
      (t.dsubst (DSub.lift σ)) ((Ty.list A).dshift.dsubst (DSub.lift σ)))
    (hth : HasType S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ))
      (th.dsubst (DSub.lift σ)) (A.dshift.dsubst (DSub.lift σ)))
    (htt : HasType S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ))
      (tt.dsubst (DSub.lift σ)) ((Ty.list A).dshift.dsubst (DSub.lift σ)))
    (hteq : TmEq S (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) (Γ.dshift.dsubst (DSub.lift σ))
      (t.dsubst (DSub.lift σ)) (.cons (th.dsubst (DSub.lift σ)) (tt.dsubst (DSub.lift σ))) ((Ty.list A).dshift.dsubst (DSub.lift σ)))
    (hb : HasType S (Φ.dsubst σ) (Γ.dsubst σ) (b.dsubst σ) (.list (A.dsubst σ)))
    (hbh : HasType S (Φ.dsubst σ) (Γ.dsubst σ) (bh.dsubst σ) (A.dsubst σ))
    (hbt : HasType S (Φ.dsubst σ) (Γ.dsubst σ) (bt.dsubst σ) (.list (A.dsubst σ)))
    (hbeq : TmEq S (Φ.dsubst σ) (Γ.dsubst σ) (b.dsubst σ) (.cons (bh.dsubst σ) (bt.dsubst σ)) (.list (A.dsubst σ)))
    (hcap : TmEq S (FaceCtx.dsubst σ (φ :: Φ)) (Γ.dsubst σ) ((t.dsubst1 r).dsubst σ) (b.dsubst σ) (.list (A.dsubst σ)))
    (hcaph : TmEq S (FaceCtx.dsubst σ (φ :: Φ)) (Γ.dsubst σ) ((th.dsubst1 r).dsubst σ) (bh.dsubst σ) (A.dsubst σ))
    (hcapt : TmEq S (FaceCtx.dsubst σ (φ :: Φ)) (Γ.dsubst σ) ((tt.dsubst1 r).dsubst σ) (bt.dsubst σ) (.list (A.dsubst σ))) :
    TmEq S (Φ.dsubst σ) (Γ.dsubst σ)
      ((Tm.fhcom (.list A) r r' φ t b).dsubst σ)
      ((Tm.cons (.com A.dshift r r' φ th bh) (.fhcom (.list A) r r' φ tt bt)).dsubst σ)
      (.list (A.dsubst σ)) := by
  simp only [Tm.dsubst, Ty.dsubst, ← Ty.dshift_dsubst]
  rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst, ← Ty.dshift_dsubst] at ht hth htt hteq
  rw [Tm.dsubst1_dsubst] at hcap hcaph hcapt
  exact .fhcom_cons hA ht hth htt hteq hb hbh hbt hbeq hcap hcaph hcapt

set_option maxHeartbeats 3600000 in
mutual
  theorem CtxWf.dsubst {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}, CtxWf S Φ Γ → ∀ {k : Nat} (σ : DSub k d), CtxWf S (Φ.dsubst σ) (Γ.dsubst σ)
    | _, _, _, _, .nil, _, _ => .nil
    | _, _, _, _, .snoc hΓ hA, _, σ => .snoc (hΓ.dsubst σ) (hA.dsubst σ)

  theorem TyWf.dsubst {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}, TyWf S Φ Γ A → ∀ {k : Nat} (σ : DSub k d), TyWf S (Φ.dsubst σ) (Γ.dsubst σ) (A.dsubst σ)
    | _, _, _, _, _, .empty hΓ, _, σ => .empty (hΓ.dsubst σ)
    | _, _, _, _, _, .unit hΓ, _, σ => .unit (hΓ.dsubst σ)
    | _, _, _, _, _, .bool hΓ, _, σ => .bool (hΓ.dsubst σ)
    | _, _, _, _, _, .nat hΓ, _, σ => .nat (hΓ.dsubst σ)
    | _, _, _, _, _, .sum hA hB, _, σ => .sum (hA.dsubst σ) (hB.dsubst σ)
    | _, _, _, _, _, .pi hA hB, _, σ => .pi (hA.dsubst σ) (hB.dsubst σ)
    | _, _, _, _, _, .sigma hA hB, _, σ => .sigma (hA.dsubst σ) (hB.dsubst σ)
    | _, _, _, _, _, .pathP hA h0 h1, _, σ =>
        dsubst_mk_pathP_ty σ (hA.dsubst (DSub.lift σ)) (h0.dsubst σ) (h1.dsubst σ)
    | _, _, _, _, _, .u l hΓ, _, σ => .u l (hΓ.dsubst σ)
    | _, _, _, _, _, .el ha, _, σ => .el (ha.dsubst σ)
    | _, _, _, _, _, .glue hT hB he, _, σ => by
        have he' := he.dsubst σ; rw [equivTy_dsubst] at he'
        exact .glue (hT.dsubst σ) (hB.dsubst σ) he'
    | _, _, _, _, _, .list hA, _, σ => .list (hA.dsubst σ)
    | _, _, _, _, _, .s1 hΓ, _, σ => .s1 (hΓ.dsubst σ)
    | _, _, _, _, _, .susp hA, _, σ => .susp (hA.dsubst σ)
    | _, _, _, _, _, .trunc hA, _, σ => .trunc (hA.dsubst σ)
    | _, _, _, _, _, .id hA h0 h1, _, σ => .id (hA.dsubst σ) (h0.dsubst σ) (h1.dsubst σ)
    | _, _, _, _, _, .quot hA hR, _, σ => by
        have hR' := hR.dsubst σ
        simp only [Ctx.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hR'
        exact .quot (hA.dsubst σ) hR'
    | _, _, _, _, _, .pushout hA hB hC hf hg, _, σ => by
        have hf' := hf.dsubst σ; simp only [Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hf'
        have hg' := hg.dsubst σ; simp only [Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hg'
        exact .pushout (hA.dsubst σ) (hB.dsubst σ) (hC.dsubst σ) hf' hg'

  theorem HasType.dsubst {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n}, HasType S Φ Γ t A → ∀ {k : Nat} (σ : DSub k d), HasType S (Φ.dsubst σ) (Γ.dsubst σ) (t.dsubst σ) (A.dsubst σ)
    | _, _, _, _, _, _, .var hΓ x, _, σ => by
        rw [← Ctx.lookup_dsubst]
        exact .var (hΓ.dsubst σ) x
    | _, _, _, _, _, _, .const hΓ hc hlen, _, σ => by
        rw [Ty.closedShift_dsubst]
        exact .const (hΓ.dsubst σ) hc hlen
    | _, _, _, _, _, _, .emptyRec hC ht, _, σ => by
        rw [Ty.tsubst1_dsubst]
        exact .emptyRec (hC.dsubst σ) (ht.dsubst σ)
    | _, _, _, _, _, _, .tt hΓ, _, σ => .tt (hΓ.dsubst σ)
    | _, _, _, _, _, _, .true hΓ, _, σ => .true (hΓ.dsubst σ)
    | _, _, _, _, _, _, .false hΓ, _, σ => .false (hΓ.dsubst σ)
    | _, _, _, _, _, _, .boolRec hC ht h0 h1, _, σ => by
        rw [Ty.tsubst1_dsubst]
        have h0' := h0.dsubst σ; rw [Ty.tsubst1_dsubst] at h0'
        have h1' := h1.dsubst σ; rw [Ty.tsubst1_dsubst] at h1'
        exact .boolRec (hC.dsubst σ) (ht.dsubst σ) h0' h1'
    | _, _, _, _, _, _, .zero hΓ, _, σ => .zero (hΓ.dsubst σ)
    | _, _, _, _, _, _, .natLit k hΓ, _, σ => .natLit k (hΓ.dsubst σ)
    | _, _, _, _, _, _, .succ ht, _, σ => .succ (ht.dsubst σ)
    | _, _, _, _, _, _, .natRec hC hz hs ht, _, σ => by
        rw [Ty.tsubst1_dsubst]
        have hz' := hz.dsubst σ; rw [Ty.tsubst1_dsubst] at hz'
        have hs' := hs.dsubst σ; rw [Ty.natStep_dsubst] at hs'
        exact .natRec (hC.dsubst σ) hz' hs' (ht.dsubst σ)
    | _, _, _, _, _, _, .inl hA hB ht, _, σ => .inl (hA.dsubst σ) (hB.dsubst σ) (ht.dsubst σ)
    | _, _, _, _, _, _, .inr hA hB hu, _, σ => .inr (hA.dsubst σ) (hB.dsubst σ) (hu.dsubst σ)
    | _, _, _, _, _, _, .sumRec hA hB hC hu hv ht, _, σ => by
        rw [Ty.tsubst1_dsubst]
        have hu' := hu.dsubst σ; rw [Ty.inlSub_dsubst] at hu'
        have hv' := hv.dsubst σ; rw [Ty.inrSub_dsubst] at hv'
        exact .sumRec (hA.dsubst σ) (hB.dsubst σ) (hC.dsubst σ) hu' hv' (ht.dsubst σ)
    | _, _, _, _, _, _, .lam hA ht, _, σ => .lam (hA.dsubst σ) (ht.dsubst σ)
    | _, _, _, _, _, _, .app hf hu, _, σ => by
        rw [Ty.tsubst1_dsubst]
        exact .app (hf.dsubst σ) (hu.dsubst σ)
    | _, _, _, _, _, _, .pair hA hB ht hu, _, σ => by
        have hu' := hu.dsubst σ; rw [Ty.tsubst1_dsubst] at hu'
        exact .pair (hA.dsubst σ) (hB.dsubst σ) (ht.dsubst σ) hu'
    | _, _, _, _, _, _, .fst hp, _, σ => .fst (hp.dsubst σ)
    | _, _, _, _, _, _, .snd hp, _, σ => by
        rw [Ty.tsubst1_dsubst]
        exact .snd (hp.dsubst σ)
    | _, _, _, _, _, _, .plam hA ht h0 h1, _, σ => by
        have hA' := hA.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA'
        have ht' := ht.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at ht'
        have h0' := h0.dsubst σ; rw [Tm.dsubst1_dsubst, Ty.dsubst1_dsubst] at h0'
        have h1' := h1.dsubst σ; rw [Tm.dsubst1_dsubst, Ty.dsubst1_dsubst] at h1'
        exact .plam hA' ht' h0' h1'
    | _, _, _, _, _, _, .papp hp r, _, σ => by
        rw [Ty.dsubst1_dsubst]
        exact .papp (hp.dsubst σ) (r.subst σ)
    | _, _, _, _, _, _, .abort hbot hA, _, σ => .abort (hbot.dsubst σ) (hA.dsubst σ)
    | _, _, _, _, _, _, .split hcov hA ht hu hov, _, σ =>
        .split (hcov.dsubst σ) (hA.dsubst σ) (ht.dsubst σ) (hu.dsubst σ) (hov.dsubst σ)
    | _, _, _, _, _, _, .com hA ht hb hcap, _, σ =>
        dsubst_mk_com σ (hA.dsubst (DSub.lift σ)) (ht.dsubst (DSub.lift σ)) (hb.dsubst σ) (hcap.dsubst σ)
    | _, _, _, _, _, _, .fhcom hd hA ht hb hcap, _, σ =>
        dsubst_mk_fhcom σ hd (hA.dsubst σ) (ht.dsubst (DSub.lift σ)) (hb.dsubst σ) (hcap.dsubst σ)
    | _, _, _, _, _, _, .ann hA ht, _, σ => .ann (hA.dsubst σ) (ht.dsubst σ)
    | _, _, _, _, _, _, .cEmpty l hΓ, _, σ => .cEmpty l (hΓ.dsubst σ)
    | _, _, _, _, _, _, .cUnit l hΓ, _, σ => .cUnit l (hΓ.dsubst σ)
    | _, _, _, _, _, _, .cBool l hΓ, _, σ => .cBool l (hΓ.dsubst σ)
    | _, _, _, _, _, _, .cNat l hΓ, _, σ => .cNat l (hΓ.dsubst σ)
    | _, _, _, _, _, _, .cU hjl hΓ, _, σ => .cU hjl (hΓ.dsubst σ)
    | _, _, _, _, _, _, .cSum ha hb, _, σ => .cSum (ha.dsubst σ) (hb.dsubst σ)
    | _, _, _, _, _, _, .cPi ha hb, _, σ => .cPi (ha.dsubst σ) (hb.dsubst σ)
    | _, _, _, _, _, _, .cSigma ha hb, _, σ => .cSigma (ha.dsubst σ) (hb.dsubst σ)
    | _, _, _, _, _, _, .cPathP ha h0 h1, _, σ => by
        have ha' := ha.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at ha'
        have h0' := h0.dsubst σ; change HasType S _ _ _ (.el (Tm.dsubst σ _)) at h0'; rw [Tm.dsubst1_dsubst] at h0'
        have h1' := h1.dsubst σ; change HasType S _ _ _ (.el (Tm.dsubst σ _)) at h1'; rw [Tm.dsubst1_dsubst] at h1'
        exact .cPathP ha' h0' h1'
    | _, _, _, _, _, _, .cGlue ht hb he, _, σ => by
        have he' := he.dsubst σ; rw [equivTy_dsubst] at he'
        exact .cGlue (ht.dsubst σ) (hb.dsubst σ) he'
    | _, _, _, _, _, _, .lift ha, _, σ => .lift (ha.dsubst σ)
    | _, _, _, _, _, _, .glueTm hT hB he ht ha hbd, _, σ => by
        have he' := he.dsubst σ; rw [equivTy_dsubst] at he'
        exact .glueTm (hT.dsubst σ) (hB.dsubst σ) he' (ht.dsubst σ) (ha.dsubst σ) (hbd.dsubst σ)
    | _, _, _, _, _, _, .unglue hT hB he hg, _, σ => by
        have he' := he.dsubst σ; rw [equivTy_dsubst] at he'
        exact .unglue (hT.dsubst σ) (hB.dsubst σ) he' (hg.dsubst σ)
    | _, _, _, _, _, _, .nil hA, _, σ => .nil (hA.dsubst σ)
    | _, _, _, _, _, _, .cons hh ht, _, σ => .cons (hh.dsubst σ) (ht.dsubst σ)
    | _, _, _, _, _, _, .listRec hA hC hz hc hxs, _, σ => by
        rw [Ty.tsubst1_dsubst]
        have hz' := hz.dsubst σ; rw [Ty.tsubst1_dsubst] at hz'
        have hc' := hc.dsubst σ
        rw [Ty.listStep_dsubst, Ctx.dsubst, Ty.listMotive_dsubst, Ctx.dsubst, Ty.dsubst, Ty.dsubst_tren_comm] at hc'
        exact .listRec (hA.dsubst σ) (hC.dsubst σ) hz' hc' (hxs.dsubst σ)
    | _, _, _, _, _, _, .cList ha, _, σ => .cList (ha.dsubst σ)
    | _, _, _, _, _, _, .base hΓ, _, σ => .base (hΓ.dsubst σ)
    | _, _, _, _, _, _, .loop r hΓ, _, σ => .loop (r.subst σ) (hΓ.dsubst σ)
    | _, _, _, _, _, _, .s1Rec hC hb hl hl0 hl1 hx, _, σ => by
        rw [Ty.tsubst1_dsubst]
        have hb' := hb.dsubst σ; rw [Ty.tsubst1_dsubst] at hb'
        have hl' := hl.dsubst (DSub.lift σ)
        rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst, Ty.tsubst1_dsubst, ← Ty.dshift_dsubst] at hl'
        have hl0' := hl0.dsubst σ; rw [Tm.dsubst1_dsubst, Ty.tsubst1_dsubst] at hl0'
        have hl1' := hl1.dsubst σ; rw [Tm.dsubst1_dsubst, Ty.tsubst1_dsubst] at hl1'
        exact .s1Rec (hC.dsubst σ) hb' hl' hl0' hl1' (hx.dsubst σ)
    | _, _, _, _, _, _, .cS1 l hΓ, _, σ => .cS1 l (hΓ.dsubst σ)
    | _, _, _, _, _, _, .north hA, _, σ => .north (hA.dsubst σ)
    | _, _, _, _, _, _, .south hA, _, σ => .south (hA.dsubst σ)
    | _, _, _, _, _, _, .merid r ha, _, σ => .merid (r.subst σ) (ha.dsubst σ)
    | _, _, _, _, _, _, .suspRec hA hC hn hs hm hm0 hm1 hx, _, σ => by
        rw [Ty.tsubst1_dsubst]
        have hn' := hn.dsubst σ; rw [Ty.tsubst1_dsubst] at hn'
        have hs' := hs.dsubst σ; rw [Ty.tsubst1_dsubst] at hs'
        have hm' := hm.dsubst (DSub.lift σ)
        rw [FaceCtx.dshift_dsubst, Ctx.dsubst, ctx_dshift_dsubst, ← Ty.dshift_dsubst, Ty.suspMerid_dsubst] at hm'
        have hm0' := hm0.dsubst σ
        rw [Tm.dsubst1_dsubst, Tm.tshift, Tm.dsubst_tren_comm, Ty.tshift, Ty.dsubst_tren_comm, Ty.tsubst1_dsubst] at hm0'
        have hm1' := hm1.dsubst σ
        rw [Tm.dsubst1_dsubst, Tm.tshift, Tm.dsubst_tren_comm, Ty.tshift, Ty.dsubst_tren_comm, Ty.tsubst1_dsubst] at hm1'
        exact .suspRec (hA.dsubst σ) (hC.dsubst σ) hn' hs' hm' hm0' hm1' (hx.dsubst σ)
    | _, _, _, _, _, _, .coeSusp hA hb, _, σ => by
        simp only [Ty.dsubst, Ty.dsubst1_dsubst]
        have hA' := hA.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA'
        have hb' := hb.dsubst σ; simp only [Ty.dsubst, Ty.dsubst1_dsubst] at hb'
        exact .coeSusp hA' hb'
    | _, _, _, _, _, _, .cSusp ha, _, σ => .cSusp (ha.dsubst σ)
    | _, _, _, _, _, _, .inTrunc ha, _, σ => .inTrunc (ha.dsubst σ)
    | _, _, _, _, _, _, .squash r hx hy, _, σ => .squash (r.subst σ) (hx.dsubst σ) (hy.dsubst σ)
    | _, _, _, _, _, _, .truncRec hA hC hf hsq hx, _, σ => by
        rw [Ty.tsubst1_dsubst]
        have hf' := hf.dsubst σ; rw [Ty.inTruncSub_dsubst] at hf'
        have hsq' := hsq.dsubst σ; rw [truncSqTy_dsubst] at hsq'
        exact .truncRec (hA.dsubst σ) (hC.dsubst σ) hf' hsq' (hx.dsubst σ)
    | _, _, _, _, _, _, .coeTrunc hA hb, _, σ => by
        simp only [Ty.dsubst, Ty.dsubst1_dsubst]
        have hA' := hA.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA'
        have hb' := hb.dsubst σ; simp only [Ty.dsubst, Ty.dsubst1_dsubst] at hb'
        exact .coeTrunc hA' hb'
    | _, _, _, _, _, _, .cTrunc ha, _, σ => .cTrunc (ha.dsubst σ)
    | _, _, _, _, _, _, .idIn hA h0 h1 hp hc, _, σ => by
        have hp' := hp.dsubst σ; simp only [Ty.dsubst, ← Ty.dshift_dsubst] at hp'
        have hc' := hc.dsubst (DSub.lift σ)
        rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at hc'
        simp only [Tm.dsubst, ← Tm.dshift_dsubst, ← Ty.dshift_dsubst] at hc'
        exact .idIn (hA.dsubst σ) (h0.dsubst σ) (h1.dsubst σ) hp' hc'
    | _, _, _, _, _, _, .idRec hA h0 hC hd he, _, σ => by
        rw [Ty.tsubst2_dsubst]
        have hC' := hC.dsubst σ
        simp only [Ctx.dsubst, Ty.dsubst, Tm.dsubst, Ty.tshift, Tm.tshift,
          Ty.dsubst_tren_comm, Tm.dsubst_tren_comm] at hC'
        have hd' := hd.dsubst σ; rw [Ty.tsubst2_dsubst, Tm.reflId_dsubst] at hd'
        exact .idRec (hA.dsubst σ) (h0.dsubst σ) hC' hd' (he.dsubst σ)
    | _, _, _, _, _, _, .coeId hA h0 h1 hb, _, σ => by
        simp only [Ty.dsubst, Ty.dsubst1_dsubst, Tm.dsubst1_dsubst]
        have hA' := hA.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA'
        have h0' := h0.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at h0'
        have h1' := h1.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at h1'
        have hb' := hb.dsubst σ; simp only [Ty.dsubst, Ty.dsubst1_dsubst, Tm.dsubst1_dsubst] at hb'
        exact .coeId hA' h0' h1' hb'
    | _, _, _, _, _, _, .cId ha h0 h1, _, σ => .cId (ha.dsubst σ) (h0.dsubst σ) (h1.dsubst σ)
    | _, _, _, _, _, _, .quotIn hA hR ha, _, σ => by
        have hR' := hR.dsubst σ; simp only [Ctx.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hR'
        exact .quotIn (hA.dsubst σ) hR' (ha.dsubst σ)
    | _, _, _, _, _, _, .quotEq r hA hR h0 h1 hrel, _, σ => by
        have hR' := hR.dsubst σ; simp only [Ctx.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hR'
        have hrel' := hrel.dsubst σ; rw [Ty.tsubst2_dsubst] at hrel'
        exact .quotEq (r.subst σ) (hA.dsubst σ) hR' (h0.dsubst σ) (h1.dsubst σ) hrel'
    | _, _, _, _, _, _, .quotTrunc r s hx hy hp hq, _, σ => by
        have hp' := hp.dsubst σ; simp only [Ty.dsubst, ← Ty.dshift_dsubst] at hp'
        have hq' := hq.dsubst σ; simp only [Ty.dsubst, ← Ty.dshift_dsubst] at hq'
        exact .quotTrunc (r.subst σ) (s.subst σ) (hx.dsubst σ) (hy.dsubst σ) hp' hq'
    | _, _, _, _, _, _, .quotRec hA hR hC hf heq htr hx, _, σ => by
        rw [Ty.tsubst1_dsubst]
        have hR' := hR.dsubst σ; simp only [Ctx.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hR'
        have hf' := hf.dsubst σ; rw [Ty.quotInSub_dsubst] at hf'
        have heq' := heq.dsubst σ; rw [quotEqTy_dsubst] at heq'
        have htr' := htr.dsubst σ; rw [quotSetTy_dsubst] at htr'
        exact .quotRec (hA.dsubst σ) hR' (hC.dsubst σ) hf' heq' htr' (hx.dsubst σ)
    | _, _, _, _, _, _, .coeQuot hA hR hb, _, σ => by
        simp only [Ty.dsubst, Ty.dsubst1_dsubst]
        have hA' := hA.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA'
        have hR' := hR.dsubst (DSub.lift σ)
        simp only [FaceCtx.dshift_dsubst, Ctx.dsubst, ctx_dshift_dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hR'
        have hb' := hb.dsubst σ; simp only [Ty.dsubst, Ty.dsubst1_dsubst] at hb'
        exact .coeQuot hA' hR' hb'
    | _, _, _, _, _, _, .cQuot ha hr, _, σ => by
        have hr' := hr.dsubst σ
        simp only [Ctx.dsubst, Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hr'
        exact .cQuot (ha.dsubst σ) hr'
    | _, _, _, _, _, _, .inlP hA hB hC hf hg ha, _, σ => by
        have hf' := hf.dsubst σ; simp only [Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hf'
        have hg' := hg.dsubst σ; simp only [Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hg'
        exact .inlP (hA.dsubst σ) (hB.dsubst σ) (hC.dsubst σ) hf' hg' (ha.dsubst σ)
    | _, _, _, _, _, _, .inrP hA hB hC hf hg hb, _, σ => by
        have hf' := hf.dsubst σ; simp only [Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hf'
        have hg' := hg.dsubst σ; simp only [Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hg'
        exact .inrP (hA.dsubst σ) (hB.dsubst σ) (hC.dsubst σ) hf' hg' (hb.dsubst σ)
    | _, _, _, _, _, _, .glueP r hA hB hC hf hg hc, _, σ => by
        have hf' := hf.dsubst σ; simp only [Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hf'
        have hg' := hg.dsubst σ; simp only [Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hg'
        exact .glueP (r.subst σ) (hA.dsubst σ) (hB.dsubst σ) (hC.dsubst σ) hf' hg' (hc.dsubst σ)
    | _, _, _, _, _, _, .pushoutRec hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1 hx, _, σ => by
        rw [Ty.tsubst1_dsubst]
        have hf' := hf.dsubst σ; simp only [Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hf'
        have hg' := hg.dsubst σ; simp only [Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hg'
        have hfl' := hfl.dsubst σ; rw [Ty.tsubst_dsubst_comm, TSub.inlPSub_dsubst] at hfl'
        have hfr' := hfr.dsubst σ; rw [Ty.tsubst_dsubst_comm, TSub.inrPSub_dsubst] at hfr'
        have hfg' := hfg.dsubst (DSub.lift σ)
        rw [FaceCtx.dshift_dsubst, Ctx.dsubst, ctx_dshift_dsubst, ← Ty.dshift_dsubst,
          Ty.tsubst_dsubst_comm, TSub.gluePSub_dsubst_lift, ← Ty.dshift_dsubst] at hfg'
        have hfg0' := hfg0.dsubst σ
        rw [Tm.dsubst1_dsubst, Tm.tsubst_dsubst_comm, TSub.appVarSub_dsubst,
          Ty.tsubst_dsubst_comm, TSub.appVarSub_dsubst, Ty.tsubst_dsubst_comm, TSub.inlPSub_dsubst] at hfg0'
        have hfg1' := hfg1.dsubst σ
        rw [Tm.dsubst1_dsubst, Tm.tsubst_dsubst_comm, TSub.appVarSub_dsubst,
          Ty.tsubst_dsubst_comm, TSub.appVarSub_dsubst, Ty.tsubst_dsubst_comm, TSub.inrPSub_dsubst] at hfg1'
        exact .pushoutRec (hA.dsubst σ) (hB.dsubst σ) (hC.dsubst σ) hf' hg'
          (hM.dsubst σ) hfl' hfr' hfg' hfg0' hfg1' (hx.dsubst σ)
    | _, _, _, _, _, _, .coePushout hA hB hC hf hg hb, _, σ => by
        simp only [Ty.dsubst, Ty.dsubst1_dsubst, Tm.dsubst1_dsubst]
        have hA' := hA.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA'
        have hB' := hB.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hB'
        have hC' := hC.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hC'
        have hf' := hf.dsubst (DSub.lift σ)
        simp only [FaceCtx.dshift_dsubst, ctx_dshift_dsubst, Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hf'
        have hg' := hg.dsubst (DSub.lift σ)
        simp only [FaceCtx.dshift_dsubst, ctx_dshift_dsubst, Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hg'
        have hb' := hb.dsubst σ; simp only [Ty.dsubst, Ty.dsubst1_dsubst, Tm.dsubst1_dsubst] at hb'
        exact .coePushout hA' hB' hC' hf' hg' hb'
    | _, _, _, _, _, _, .cPushout ha hb hc hf hg, _, σ => by
        have hf' := hf.dsubst σ; simp only [Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hf'
        have hg' := hg.dsubst σ; simp only [Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hg'
        exact .cPushout (ha.dsubst σ) (hb.dsubst σ) (hc.dsubst σ) hf' hg'
    | _, _, _, _, _, _, .conv ht hAB, _, σ => .conv (ht.dsubst σ) (hAB.dsubst σ)

  theorem TyEq.dsubst {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n}, TyEq S Φ Γ A B → ∀ {k : Nat} (σ : DSub k d), TyEq S (Φ.dsubst σ) (Γ.dsubst σ) (A.dsubst σ) (B.dsubst σ)
    | _, _, _, _, _, _, .refl hA, _, σ => .refl (hA.dsubst σ)
    | _, _, _, _, _, _, .sym h, _, σ => .sym (h.dsubst σ)
    | _, _, _, _, _, _, .trans h1 h2, _, σ => .trans (h1.dsubst σ) (h2.dsubst σ)
    | _, _, _, _, _, _, .absurd hbot hA hB, _, σ => .absurd (hbot.dsubst σ) (hA.dsubst σ) (hB.dsubst σ)
    | _, _, _, _, _, _, .split hcov hA hB h1 h2, _, σ =>
        .split (hcov.dsubst σ) (hA.dsubst σ) (hB.dsubst σ) (h1.dsubst σ) (h2.dsubst σ)
    | _, _, _, _, _, _, .sum hA hB, _, σ => .sum (hA.dsubst σ) (hB.dsubst σ)
    | _, _, _, _, _, _, .pi hAwf hA hB, _, σ => .pi (hAwf.dsubst σ) (hA.dsubst σ) (hB.dsubst σ)
    | _, _, _, _, _, _, .sigma hAwf hA hB, _, σ => .sigma (hAwf.dsubst σ) (hA.dsubst σ) (hB.dsubst σ)
    | _, _, _, _, _, _, .pathP hA h0 h1, _, σ => by
        have hA' := hA.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA'
        have h0' := h0.dsubst σ; rw [Ty.dsubst1_dsubst] at h0'
        have h1' := h1.dsubst σ; rw [Ty.dsubst1_dsubst] at h1'
        exact .pathP hA' h0' h1'
    | _, _, _, _, _, _, .u_cong hΓ hEq, _, σ => .u_cong (hΓ.dsubst σ) hEq
    | _, _, _, _, _, _, .el_cong ha, _, σ => .el_cong (ha.dsubst σ)
    | _, _, _, _, _, _, .el_cEmpty l hΓ, _, σ => .el_cEmpty l (hΓ.dsubst σ)
    | _, _, _, _, _, _, .el_cUnit l hΓ, _, σ => .el_cUnit l (hΓ.dsubst σ)
    | _, _, _, _, _, _, .el_cBool l hΓ, _, σ => .el_cBool l (hΓ.dsubst σ)
    | _, _, _, _, _, _, .el_cNat l hΓ, _, σ => .el_cNat l (hΓ.dsubst σ)
    | _, _, _, _, _, _, .el_cU hjl hΓ, _, σ => .el_cU hjl (hΓ.dsubst σ)
    | _, _, _, _, _, _, .el_cSum ha hb, _, σ => .el_cSum (ha.dsubst σ) (hb.dsubst σ)
    | _, _, _, _, _, _, .el_cPi ha hb, _, σ => .el_cPi (ha.dsubst σ) (hb.dsubst σ)
    | _, _, _, _, _, _, .el_cSigma ha hb, _, σ => .el_cSigma (ha.dsubst σ) (hb.dsubst σ)
    | _, _, _, _, _, _, .el_cPathP ha h0 h1, _, σ => by
        have ha' := ha.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at ha'
        have h0' := h0.dsubst σ; change HasType S _ _ _ (.el (Tm.dsubst σ _)) at h0'; rw [Tm.dsubst1_dsubst] at h0'
        have h1' := h1.dsubst σ; change HasType S _ _ _ (.el (Tm.dsubst σ _)) at h1'; rw [Tm.dsubst1_dsubst] at h1'
        exact .el_cPathP ha' h0' h1'
    | _, _, _, _, _, _, .el_cGlue ht hb he, _, σ => by
        have he' := he.dsubst σ; rw [equivTy_dsubst] at he'
        exact .el_cGlue (ht.dsubst σ) (hb.dsubst σ) he'
    | _, _, _, _, _, _, .el_lift ha, _, σ => .el_lift (ha.dsubst σ)
    | _, _, _, _, _, _, .glue_face hφ hT hB he, _, σ => by
        have he' := he.dsubst σ; rw [equivTy_dsubst] at he'
        exact .glue_face (hφ.dsubst σ) (hT.dsubst σ) (hB.dsubst σ) he'
    | _, _, _, _, _, _, .glue_cong hφ hT hB he, _, σ => by
        have he' := he.dsubst σ; rw [equivTy_dsubst] at he'
        exact .glue_cong (hφ.dsubst σ) (hT.dsubst σ) (hB.dsubst σ) he'
    | _, _, _, _, _, _, .sum_inj_l h, _, σ => .sum_inj_l (h.dsubst σ)
    | _, _, _, _, _, _, .sum_inj_r h, _, σ => .sum_inj_r (h.dsubst σ)
    | _, _, _, _, _, _, .pi_inj_dom h, _, σ => .pi_inj_dom (h.dsubst σ)
    | _, _, _, _, _, _, .pi_inj_cod h ha, _, σ => by
        rw [Ty.tsubst1_dsubst, Ty.tsubst1_dsubst]; exact .pi_inj_cod (h.dsubst σ) (ha.dsubst σ)
    | _, _, _, _, _, _, .sigma_inj_dom h, _, σ => .sigma_inj_dom (h.dsubst σ)
    | _, _, _, _, _, _, .sigma_inj_cod h ha, _, σ => by
        rw [Ty.tsubst1_dsubst, Ty.tsubst1_dsubst]; exact .sigma_inj_cod (h.dsubst σ) (ha.dsubst σ)
    | _, _, _, _, _, _, .pathP_inj_ty r h, _, σ => by
        rw [Ty.dsubst1_dsubst, Ty.dsubst1_dsubst]; exact .pathP_inj_ty (r.subst σ) (h.dsubst σ)
    | _, _, _, _, _, _, .u_pred_inj h, _, σ => .u_pred_inj (h.dsubst σ)
    | _, _, _, _, _, _, .u_succ_cong h, _, σ => .u_succ_cong (h.dsubst σ)
    | _, _, _, _, _, _, .u_lmax_cong h1 h2, _, σ => .u_lmax_cong (h1.dsubst σ) (h2.dsubst σ)
    | _, _, _, _, _, _, .list h, _, σ => .list (h.dsubst σ)
    | _, _, _, _, _, _, .el_cList ha, _, σ => .el_cList (ha.dsubst σ)
    | _, _, _, _, _, _, .list_inj h, _, σ => .list_inj (h.dsubst σ)
    | _, _, _, _, _, _, .el_cS1 l hΓ, _, σ => .el_cS1 l (hΓ.dsubst σ)
    | _, _, _, _, _, _, .susp h, _, σ => .susp (h.dsubst σ)
    | _, _, _, _, _, _, .el_cSusp ha, _, σ => .el_cSusp (ha.dsubst σ)
    | _, _, _, _, _, _, .susp_inj h, _, σ => .susp_inj (h.dsubst σ)
    | _, _, _, _, _, _, .trunc h, _, σ => .trunc (h.dsubst σ)
    | _, _, _, _, _, _, .el_cTrunc ha, _, σ => .el_cTrunc (ha.dsubst σ)
    | _, _, _, _, _, _, .trunc_inj h, _, σ => .trunc_inj (h.dsubst σ)
    | _, _, _, _, _, _, .id hA h0 h1, _, σ => .id (hA.dsubst σ) (h0.dsubst σ) (h1.dsubst σ)
    | _, _, _, _, _, _, .el_cId ha h0 h1, _, σ => .el_cId (ha.dsubst σ) (h0.dsubst σ) (h1.dsubst σ)
    | _, _, _, _, _, _, .id_inj_ty h, _, σ => .id_inj_ty (h.dsubst σ)
    | _, _, _, _, _, _, .quot hAwf hA hR, _, σ => by
        have hR' := hR.dsubst σ; simp only [Ctx.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hR'
        exact .quot (hAwf.dsubst σ) (hA.dsubst σ) hR'
    | _, _, _, _, _, _, .el_cQuot ha hr, _, σ => by
        have hr' := hr.dsubst σ; simp only [Ctx.dsubst, Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hr'
        exact .el_cQuot (ha.dsubst σ) hr'
    | _, _, _, _, _, _, .quot_inj_A h, _, σ => .quot_inj_A (h.dsubst σ)
    | _, _, _, _, _, _, .quot_inj_R h h0 h1, _, σ => by
        rw [Ty.tsubst2_dsubst, Ty.tsubst2_dsubst]
        exact .quot_inj_R (h.dsubst σ) (h0.dsubst σ) (h1.dsubst σ)
    | _, _, _, _, _, _, .pushout hA hB hC hf hg, _, σ => by
        have hf' := hf.dsubst σ; simp only [Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hf'
        have hg' := hg.dsubst σ; simp only [Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hg'
        exact .pushout (hA.dsubst σ) (hB.dsubst σ) (hC.dsubst σ) hf' hg'
    | _, _, _, _, _, _, .el_cPushout ha hb hc hf hg, _, σ => by
        have hf' := hf.dsubst σ; simp only [Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hf'
        have hg' := hg.dsubst σ; simp only [Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hg'
        exact .el_cPushout (ha.dsubst σ) (hb.dsubst σ) (hc.dsubst σ) hf' hg'
    | _, _, _, _, _, _, .pushout_inj_A h, _, σ => .pushout_inj_A (h.dsubst σ)
    | _, _, _, _, _, _, .pushout_inj_B h, _, σ => .pushout_inj_B (h.dsubst σ)
    | _, _, _, _, _, _, .pushout_inj_C h, _, σ => .pushout_inj_C (h.dsubst σ)

  theorem TmEq.dsubst {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t u : Tm d n} {A : Ty d n}, TmEq S Φ Γ t u A → ∀ {k : Nat} (σ : DSub k d), TmEq S (Φ.dsubst σ) (Γ.dsubst σ) (t.dsubst σ) (u.dsubst σ) (A.dsubst σ)
    | _, _, _, _, _, _, _, .refl ht, _, σ => .refl (ht.dsubst σ)
    | _, _, _, _, _, _, _, .sym h, _, σ => .sym (h.dsubst σ)
    | _, _, _, _, _, _, _, .trans h1 h2, _, σ => .trans (h1.dsubst σ) (h2.dsubst σ)
    | _, _, _, _, _, _, _, .conv h hAB, _, σ => .conv (h.dsubst σ) (hAB.dsubst σ)
    | _, _, _, _, _, _, _, .absurd hbot ht hu, _, σ => .absurd (hbot.dsubst σ) (ht.dsubst σ) (hu.dsubst σ)
    | _, _, _, _, _, _, _, .split hcov ht hu h1 h2, _, σ =>
        .split (hcov.dsubst σ) (ht.dsubst σ) (hu.dsubst σ) (h1.dsubst σ) (h2.dsubst σ)
    | _, _, _, _, _, _, _, .const_delta hΓ hc hlen, _, σ => by
        rw [Tm.closedShift_dsubst, Ty.closedShift_dsubst]
        exact .const_delta (hΓ.dsubst σ) hc hlen
    | _, _, _, _, _, _, _, .const_cong hΓ hc hlen hEq, _, σ => by
        rw [Ty.closedShift_dsubst]
        exact .const_cong (hΓ.dsubst σ) hc hlen hEq
    | _, _, _, _, _, _, _, .ann_beta hA ht, _, σ => .ann_beta (hA.dsubst σ) (ht.dsubst σ)
    | _, _, _, _, _, _, _, .unit_eta ht hu, _, σ => .unit_eta (ht.dsubst σ) (hu.dsubst σ)
    | _, _, _, _, _, _, _, .boolRec_true hC h0 h1, _, σ => by
        rw [Ty.tsubst1_dsubst]
        have h0' := h0.dsubst σ; rw [Ty.tsubst1_dsubst] at h0'
        have h1' := h1.dsubst σ; rw [Ty.tsubst1_dsubst] at h1'
        exact .boolRec_true (hC.dsubst σ) h0' h1'
    | _, _, _, _, _, _, _, .boolRec_false hC h0 h1, _, σ => by
        rw [Ty.tsubst1_dsubst]
        have h0' := h0.dsubst σ; rw [Ty.tsubst1_dsubst] at h0'
        have h1' := h1.dsubst σ; rw [Ty.tsubst1_dsubst] at h1'
        exact .boolRec_false (hC.dsubst σ) h0' h1'
    | _, _, _, _, _, _, _, .natLit_zero hΓ, _, σ => .natLit_zero (hΓ.dsubst σ)
    | _, _, _, _, _, _, _, .natLit_succ k hΓ, _, σ => .natLit_succ k (hΓ.dsubst σ)
    | _, _, _, _, _, _, _, .natRec_zero hC hz hs, _, σ => by
        rw [Ty.tsubst1_dsubst]
        have hz' := hz.dsubst σ; rw [Ty.tsubst1_dsubst] at hz'
        have hs' := hs.dsubst σ; rw [Ty.natStep_dsubst] at hs'
        exact .natRec_zero (hC.dsubst σ) hz' hs'
    | _, _, _, _, _, _, _, .natRec_succ hC hz hs ht, _, σ => by
        rw [Tm.tsubst2_dsubst, Ty.tsubst1_dsubst]
        have hz' := hz.dsubst σ; rw [Ty.tsubst1_dsubst] at hz'
        have hs' := hs.dsubst σ; rw [Ty.natStep_dsubst] at hs'
        exact .natRec_succ (hC.dsubst σ) hz' hs' (ht.dsubst σ)
    | _, _, _, _, _, _, _, .sumRec_inl hA hB hC hu hv ha, _, σ => by
        rw [Tm.tsubst1_dsubst, Ty.tsubst1_dsubst]
        have hu' := hu.dsubst σ; rw [Ty.inlSub_dsubst] at hu'
        have hv' := hv.dsubst σ; rw [Ty.inrSub_dsubst] at hv'
        exact .sumRec_inl (hA.dsubst σ) (hB.dsubst σ) (hC.dsubst σ) hu' hv' (ha.dsubst σ)
    | _, _, _, _, _, _, _, .sumRec_inr hA hB hC hu hv hb, _, σ => by
        rw [Tm.tsubst1_dsubst, Ty.tsubst1_dsubst]
        have hu' := hu.dsubst σ; rw [Ty.inlSub_dsubst] at hu'
        have hv' := hv.dsubst σ; rw [Ty.inrSub_dsubst] at hv'
        exact .sumRec_inr (hA.dsubst σ) (hB.dsubst σ) (hC.dsubst σ) hu' hv' (hb.dsubst σ)
    | _, _, _, _, _, _, _, .pi_beta hA ht hu, _, σ => by
        rw [Tm.tsubst1_dsubst, Ty.tsubst1_dsubst]
        exact .pi_beta (hA.dsubst σ) (ht.dsubst σ) (hu.dsubst σ)
    | _, _, _, _, _, _, _, .pi_eta hA hf hg h, _, σ => by
        have h' := h.dsubst σ
        simp only [Tm.dsubst, Tm.tshift, Tm.dsubst_tren_comm] at h'
        exact .pi_eta (hA.dsubst σ) (hf.dsubst σ) (hg.dsubst σ) h'
    | _, _, _, _, _, _, _, .sigma_fst_beta hA hB ht hu, _, σ => by
        have hu' := hu.dsubst σ; rw [Ty.tsubst1_dsubst] at hu'
        exact .sigma_fst_beta (hA.dsubst σ) (hB.dsubst σ) (ht.dsubst σ) hu'
    | _, _, _, _, _, _, _, .sigma_snd_beta hA hB ht hu, _, σ => by
        rw [Ty.tsubst1_dsubst]
        have hu' := hu.dsubst σ; rw [Ty.tsubst1_dsubst] at hu'
        exact .sigma_snd_beta (hA.dsubst σ) (hB.dsubst σ) (ht.dsubst σ) hu'
    | _, _, _, _, _, _, _, .sigma_eta hp hq hfst hsnd, _, σ => by
        have hsnd' := hsnd.dsubst σ; rw [Ty.tsubst1_dsubst] at hsnd'
        exact .sigma_eta (hp.dsubst σ) (hq.dsubst σ) (hfst.dsubst σ) hsnd'
    | _, _, _, _, _, _, _, .papp_plam r hA ht h0 h1, _, σ => by
        rw [Tm.dsubst1_dsubst, Ty.dsubst1_dsubst]
        have hA' := hA.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA'
        have ht' := ht.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at ht'
        have h0' := h0.dsubst σ; rw [Tm.dsubst1_dsubst, Ty.dsubst1_dsubst] at h0'
        have h1' := h1.dsubst σ; rw [Tm.dsubst1_dsubst, Ty.dsubst1_dsubst] at h1'
        exact .papp_plam (r.subst σ) hA' ht' h0' h1'
    | _, _, _, _, _, _, _, .papp_zero hp, _, σ => by
        rw [Ty.dsubst1_dsubst]
        exact .papp_zero (hp.dsubst σ)
    | _, _, _, _, _, _, _, .papp_one hp, _, σ => by
        rw [Ty.dsubst1_dsubst]
        exact .papp_one (hp.dsubst σ)
    | _, _, _, _, _, _, _, .pathP_eta hp hq h, _, σ => by
        have h' := h.dsubst (DSub.lift σ)
        rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at h'
        simp only [Tm.dsubst, ← Tm.dshift_dsubst] at h'
        exact .pathP_eta (hp.dsubst σ) (hq.dsubst σ) h'
    | _, _, _, _, _, _, _, .split_l hφ hA ht hu hov, _, σ =>
        .split_l (hφ.dsubst σ) (hA.dsubst σ) (ht.dsubst σ) (hu.dsubst σ) (hov.dsubst σ)
    | _, _, _, _, _, _, _, .split_r hψ hA ht hu hov, _, σ =>
        .split_r (hψ.dsubst σ) (hA.dsubst σ) (ht.dsubst σ) (hu.dsubst σ) (hov.dsubst σ)
    | _, _, _, _, _, _, _, .com_refl hrr' hA ht hb hcap, _, σ => by
        rw [Ty.dsubst1_dsubst]
        have hA' := hA.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA'
        have ht' := ht.dsubst (DSub.lift σ); rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at ht'
        have hb' := hb.dsubst σ; rw [Ty.dsubst1_dsubst] at hb'
        have hcap' := hcap.dsubst σ; rw [Tm.dsubst1_dsubst, Ty.dsubst1_dsubst] at hcap'
        exact .com_refl (hrr'.dsubst σ) hA' ht' hb' hcap'
    | _, _, _, _, _, _, _, .com_face hφ hA ht hb hcap, _, σ => by
        rw [Tm.dsubst1_dsubst, Ty.dsubst1_dsubst]
        have hA' := hA.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA'
        have ht' := ht.dsubst (DSub.lift σ); rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at ht'
        have hb' := hb.dsubst σ; rw [Ty.dsubst1_dsubst] at hb'
        have hcap' := hcap.dsubst σ; rw [Tm.dsubst1_dsubst, Ty.dsubst1_dsubst] at hcap'
        exact .com_face (hφ.dsubst σ) hA' ht' hb' hcap'
    | _, _, _, _, _, _, _, .com_fhcom (A := A0) hd hA ht hb hcap, _, σ => by
        simp only [Tm.dsubst, ← Ty.dshift_dsubst]
        have hd' : (A0.dsubst σ).isDiscreteHead = true := by rw [Ty.isDiscreteHead_dsubst]; exact hd
        have ht' := ht.dsubst (DSub.lift σ)
        rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst, ← Ty.dshift_dsubst] at ht'
        have hcap' := hcap.dsubst σ; rw [Tm.dsubst1_dsubst] at hcap'
        exact .com_fhcom hd' (hA.dsubst σ) ht' (hb.dsubst σ) hcap'
    | _, _, _, _, _, _, _, .com_pi hA hB ht hb hcap, _, σ =>
        dsubst_mk_com_pi σ (hA.dsubst (DSub.lift σ)) (hB.dsubst (DSub.lift σ))
          (ht.dsubst (DSub.lift σ)) (hb.dsubst σ) (hcap.dsubst σ)
    | _, _, _, _, _, _, _, .com_sigma hA hB ht hb hcap, _, σ =>
        dsubst_mk_com_sigma σ (hA.dsubst (DSub.lift σ)) (hB.dsubst (DSub.lift σ))
          (ht.dsubst (DSub.lift σ)) (hb.dsubst σ) (hcap.dsubst σ)
    | _, _, _, _, _, _, _, .com_pathP hA ha0 ha1 ht hb hcap, _, σ =>
        dsubst_mk_com_pathP σ (hA.dsubst (DSub.lift (DSub.lift σ)))
          (ha0.dsubst (DSub.lift σ)) (ha1.dsubst (DSub.lift σ))
          (ht.dsubst (DSub.lift σ)) (hb.dsubst σ) (hcap.dsubst σ)
    | _, _, _, _, _, _, _, .com_sum_inl hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0, _, σ =>
        dsubst_mk_com_sum_inl σ (hA.dsubst (DSub.lift σ)) (hB.dsubst (DSub.lift σ))
          (ht.dsubst (DSub.lift σ)) (ht0.dsubst (DSub.lift σ)) (hteq.dsubst (DSub.lift σ))
          (hb.dsubst σ) (hb0.dsubst σ) (hbeq.dsubst σ) (hcap.dsubst σ) (hcap0.dsubst σ)
    | _, _, _, _, _, _, _, .com_sum_inr hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0, _, σ =>
        dsubst_mk_com_sum_inr σ (hA.dsubst (DSub.lift σ)) (hB.dsubst (DSub.lift σ))
          (ht.dsubst (DSub.lift σ)) (ht0.dsubst (DSub.lift σ)) (hteq.dsubst (DSub.lift σ))
          (hb.dsubst σ) (hb0.dsubst σ) (hbeq.dsubst σ) (hcap.dsubst σ) (hcap0.dsubst σ)
    | _, _, _, _, _, _, _, .fhcom_refl (A := A0) hd hrr' hA ht hb hcap, _, σ => by
        have hd' : (A0.dsubst σ).hasFhcom = true := by rw [Ty.hasFhcom_dsubst]; exact hd
        have ht' := ht.dsubst (DSub.lift σ)
        rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst, ← Ty.dshift_dsubst] at ht'
        have hcap' := hcap.dsubst σ; rw [Tm.dsubst1_dsubst] at hcap'
        exact .fhcom_refl hd' (hrr'.dsubst σ) (hA.dsubst σ) ht' (hb.dsubst σ) hcap'
    | _, _, _, _, _, _, _, .fhcom_face (A := A0) hd hφ hA ht hb hcap, _, σ => by
        rw [Tm.dsubst1_dsubst]
        have hd' : (A0.dsubst σ).hasFhcom = true := by rw [Ty.hasFhcom_dsubst]; exact hd
        have ht' := ht.dsubst (DSub.lift σ)
        rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst, ← Ty.dshift_dsubst] at ht'
        have hcap' := hcap.dsubst σ; rw [Tm.dsubst1_dsubst] at hcap'
        exact .fhcom_face hd' (hφ.dsubst σ) (hA.dsubst σ) ht' (hb.dsubst σ) hcap'
    | _, _, _, _, _, _, _, .fhcom_true ht hb hteq hbeq, _, σ => by
        have ht' := ht.dsubst (DSub.lift σ); rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at ht'
        have hteq' := hteq.dsubst (DSub.lift σ); rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at hteq'
        exact .fhcom_true ht' (hb.dsubst σ) hteq' (hbeq.dsubst σ)
    | _, _, _, _, _, _, _, .fhcom_false ht hb hteq hbeq, _, σ => by
        have ht' := ht.dsubst (DSub.lift σ); rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at ht'
        have hteq' := hteq.dsubst (DSub.lift σ); rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at hteq'
        exact .fhcom_false ht' (hb.dsubst σ) hteq' (hbeq.dsubst σ)
    | _, _, _, _, _, _, _, .fhcom_zero ht hb hteq hbeq, _, σ => by
        have ht' := ht.dsubst (DSub.lift σ); rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at ht'
        have hteq' := hteq.dsubst (DSub.lift σ); rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at hteq'
        exact .fhcom_zero ht' (hb.dsubst σ) hteq' (hbeq.dsubst σ)
    | _, _, _, _, _, _, _, .fhcom_succ ht ht0 hteq hb hb0 hbeq hcap hcap0, _, σ => by
        have ht' := ht.dsubst (DSub.lift σ); rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at ht'
        have ht0' := ht0.dsubst (DSub.lift σ); rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at ht0'
        have hteq' := hteq.dsubst (DSub.lift σ); rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at hteq'
        have hcap' := hcap.dsubst σ; rw [Tm.dsubst1_dsubst] at hcap'
        have hcap0' := hcap0.dsubst σ; rw [Tm.dsubst1_dsubst] at hcap0'
        exact .fhcom_succ ht' ht0' hteq' (hb.dsubst σ) (hb0.dsubst σ) (hbeq.dsubst σ) hcap' hcap0'
    | _, _, _, _, _, _, _, .fhcom_inl hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0, _, σ =>
        dsubst_mk_fhcom_inl σ (hA.dsubst σ) (hB.dsubst σ)
          (ht.dsubst (DSub.lift σ)) (ht0.dsubst (DSub.lift σ)) (hteq.dsubst (DSub.lift σ))
          (hb.dsubst σ) (hb0.dsubst σ) (hbeq.dsubst σ) (hcap.dsubst σ) (hcap0.dsubst σ)
    | _, _, _, _, _, _, _, .fhcom_inr hA hB ht ht0 hteq hb hb0 hbeq hcap hcap0, _, σ =>
        dsubst_mk_fhcom_inr σ (hA.dsubst σ) (hB.dsubst σ)
          (ht.dsubst (DSub.lift σ)) (ht0.dsubst (DSub.lift σ)) (hteq.dsubst (DSub.lift σ))
          (hb.dsubst σ) (hb0.dsubst σ) (hbeq.dsubst σ) (hcap.dsubst σ) (hcap0.dsubst σ)
    | _, _, _, _, _, _, _, .emptyRec_cong hC ht, _, σ => by
        rw [Ty.tsubst1_dsubst]
        exact .emptyRec_cong (hC.dsubst σ) (ht.dsubst σ)
    | _, _, _, _, _, _, _, .boolRec_cong hC ht h0 h1, _, σ => by
        rw [Ty.tsubst1_dsubst]
        have h0' := h0.dsubst σ; rw [Ty.tsubst1_dsubst] at h0'
        have h1' := h1.dsubst σ; rw [Ty.tsubst1_dsubst] at h1'
        exact .boolRec_cong (hC.dsubst σ) (ht.dsubst σ) h0' h1'
    | _, _, _, _, _, _, _, .succ_cong ht, _, σ => .succ_cong (ht.dsubst σ)
    | _, _, _, _, _, _, _, .natRec_cong hCwf hC hz hs ht, _, σ => by
        rw [Ty.tsubst1_dsubst]
        have hz' := hz.dsubst σ; rw [Ty.tsubst1_dsubst] at hz'
        have hs' := hs.dsubst σ; rw [Ty.natStep_dsubst] at hs'
        exact .natRec_cong (hCwf.dsubst σ) (hC.dsubst σ) hz' hs' (ht.dsubst σ)
    | _, _, _, _, _, _, _, .inl_cong hA hB ht, _, σ => .inl_cong (hA.dsubst σ) (hB.dsubst σ) (ht.dsubst σ)
    | _, _, _, _, _, _, _, .inr_cong hA hB hu, _, σ => .inr_cong (hA.dsubst σ) (hB.dsubst σ) (hu.dsubst σ)
    | _, _, _, _, _, _, _, .sumRec_cong hA hB hC hu hv ht, _, σ => by
        rw [Ty.tsubst1_dsubst]
        have hu' := hu.dsubst σ; rw [Ty.inlSub_dsubst] at hu'
        have hv' := hv.dsubst σ; rw [Ty.inrSub_dsubst] at hv'
        exact .sumRec_cong (hA.dsubst σ) (hB.dsubst σ) (hC.dsubst σ) hu' hv' (ht.dsubst σ)
    | _, _, _, _, _, _, _, .lam_cong hAwf hA ht, _, σ => .lam_cong (hAwf.dsubst σ) (hA.dsubst σ) (ht.dsubst σ)
    | _, _, _, _, _, _, _, .app_cong hf hu, _, σ => by
        rw [Ty.tsubst1_dsubst]
        exact .app_cong (hf.dsubst σ) (hu.dsubst σ)
    | _, _, _, _, _, _, _, .pair_cong hA hB ht hu, _, σ => by
        have hu' := hu.dsubst σ; rw [Ty.tsubst1_dsubst] at hu'
        exact .pair_cong (hA.dsubst σ) (hB.dsubst σ) (ht.dsubst σ) hu'
    | _, _, _, _, _, _, _, .fst_cong hp, _, σ => .fst_cong (hp.dsubst σ)
    | _, _, _, _, _, _, _, .snd_cong hp, _, σ => by
        rw [Ty.tsubst1_dsubst]
        exact .snd_cong (hp.dsubst σ)
    | _, _, _, _, _, _, _, .plam_cong hA ht h0 h1, _, σ => by
        have hA' := hA.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA'
        have ht' := ht.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at ht'
        have h0' := h0.dsubst σ; rw [Tm.dsubst1_dsubst, Ty.dsubst1_dsubst] at h0'
        have h1' := h1.dsubst σ; rw [Tm.dsubst1_dsubst, Ty.dsubst1_dsubst] at h1'
        exact .plam_cong hA' ht' h0' h1'
    | _, _, _, _, _, _, _, .papp_cong hp hrr', _, σ => by
        rw [Ty.dsubst1_dsubst]
        exact .papp_cong (hp.dsubst σ) (hrr'.dsubst σ)
    | _, _, _, _, _, _, _, .split_cong hcov hA hφ hψ ht hu hov, _, σ =>
        .split_cong (hcov.dsubst σ) (hA.dsubst σ) (hφ.dsubst σ) (hψ.dsubst σ)
          (ht.dsubst σ) (hu.dsubst σ) (hov.dsubst σ)
    | _, _, _, _, _, _, _, .com_cong hA hr hr' hφ ht hb hcap, _, σ =>
        dsubst_mk_com_cong σ (hA.dsubst (DSub.lift σ)) hr hr' hφ (ht.dsubst (DSub.lift σ)) (hb.dsubst σ) (hcap.dsubst σ)
    | _, _, _, _, _, _, _, .fhcom_cong hd1 hd2 hA hr hr' hφ ht hb hcap, _, σ =>
        dsubst_mk_fhcom_cong σ hd1 hd2 (hA.dsubst σ) hr hr' hφ (ht.dsubst (DSub.lift σ)) (hb.dsubst σ) (hcap.dsubst σ)
    | _, _, _, _, _, _, _, .ann_cong hA ht, _, σ => .ann_cong (hA.dsubst σ) (ht.dsubst σ)
    | _, _, _, _, _, _, _, .com_glue hT hB he ht hb hcap, _, σ =>
        dsubst_mk_com_glue σ (hT.dsubst (DSub.lift σ)) (hB.dsubst (DSub.lift σ)) (he.dsubst (DSub.lift σ))
          (ht.dsubst (DSub.lift σ)) (hb.dsubst σ) (hcap.dsubst σ)
    | _, _, _, _, _, _, _, .com_u hΓ ht hb hcap, _, σ =>
        dsubst_mk_com_u σ (hΓ.dsubst σ) (ht.dsubst (DSub.lift σ)) (hb.dsubst σ) (hcap.dsubst σ)
    | _, _, _, _, _, _, _, .lift_cEmpty l hΓ, _, σ => .lift_cEmpty l (hΓ.dsubst σ)
    | _, _, _, _, _, _, _, .lift_cUnit l hΓ, _, σ => .lift_cUnit l (hΓ.dsubst σ)
    | _, _, _, _, _, _, _, .lift_cBool l hΓ, _, σ => .lift_cBool l (hΓ.dsubst σ)
    | _, _, _, _, _, _, _, .lift_cNat l hΓ, _, σ => .lift_cNat l (hΓ.dsubst σ)
    | _, _, _, _, _, _, _, .lift_cU hjl hΓ, _, σ => .lift_cU hjl (hΓ.dsubst σ)
    | _, _, _, _, _, _, _, .lift_cSum ha hb, _, σ => .lift_cSum (ha.dsubst σ) (hb.dsubst σ)
    | _, _, _, _, _, _, _, .lift_cPi ha hb, _, σ => .lift_cPi (ha.dsubst σ) (hb.dsubst σ)
    | _, _, _, _, _, _, _, .lift_cSigma ha hb, _, σ => .lift_cSigma (ha.dsubst σ) (hb.dsubst σ)
    | _, _, _, _, _, _, _, .lift_cPathP ha h0 h1, _, σ => by
        have ha' := ha.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at ha'
        have h0' := h0.dsubst σ; change HasType S _ _ _ (.el (Tm.dsubst σ _)) at h0'; rw [Tm.dsubst1_dsubst] at h0'
        have h1' := h1.dsubst σ; change HasType S _ _ _ (.el (Tm.dsubst σ _)) at h1'; rw [Tm.dsubst1_dsubst] at h1'
        exact .lift_cPathP ha' h0' h1'
    | _, _, _, _, _, _, _, .lift_cGlue ht hb he, _, σ => by
        have he' := he.dsubst σ; rw [equivTy_dsubst] at he'
        exact .lift_cGlue (ht.dsubst σ) (hb.dsubst σ) he'
    | _, _, _, _, _, _, _, .cGlue_face hφ ht hb he, _, σ => by
        have he' := he.dsubst σ; rw [equivTy_dsubst] at he'
        exact .cGlue_face (hφ.dsubst σ) (ht.dsubst σ) (hb.dsubst σ) he'
    | _, _, _, _, _, _, _, .glueTm_face hφ hT hB he ht ha hbd, _, σ => by
        have he' := he.dsubst σ; rw [equivTy_dsubst] at he'
        exact .glueTm_face (hφ.dsubst σ) (hT.dsubst σ) (hB.dsubst σ) he' (ht.dsubst σ) (ha.dsubst σ) (hbd.dsubst σ)
    | _, _, _, _, _, _, _, .unglue_face hφ hT hB he hg, _, σ => by
        have he' := he.dsubst σ; rw [equivTy_dsubst] at he'
        exact .unglue_face (hφ.dsubst σ) (hT.dsubst σ) (hB.dsubst σ) he' (hg.dsubst σ)
    | _, _, _, _, _, _, _, .unglue_beta hT hB he ht ha hbd, _, σ => by
        have he' := he.dsubst σ; rw [equivTy_dsubst] at he'
        exact .unglue_beta (hT.dsubst σ) (hB.dsubst σ) he' (ht.dsubst σ) (ha.dsubst σ) (hbd.dsubst σ)
    | _, _, _, _, _, _, _, .glue_eta hT hB he hg1 hg2 hface hung, _, σ => by
        have he' := he.dsubst σ; rw [equivTy_dsubst] at he'
        exact .glue_eta (hT.dsubst σ) (hB.dsubst σ) he' (hg1.dsubst σ) (hg2.dsubst σ) (hface.dsubst σ) (hung.dsubst σ)
    | _, _, _, _, _, _, _, .cEmpty_cong hΓ hEq, _, σ => .cEmpty_cong (hΓ.dsubst σ) hEq
    | _, _, _, _, _, _, _, .cUnit_cong hΓ hEq, _, σ => .cUnit_cong (hΓ.dsubst σ) hEq
    | _, _, _, _, _, _, _, .cBool_cong hΓ hEq, _, σ => .cBool_cong (hΓ.dsubst σ) hEq
    | _, _, _, _, _, _, _, .cNat_cong hΓ hEq, _, σ => .cNat_cong (hΓ.dsubst σ) hEq
    | _, _, _, _, _, _, _, .cU_cong hΓ hlt hl hj, _, σ => .cU_cong (hΓ.dsubst σ) hlt hl hj
    | _, _, _, _, _, _, _, .cSum_cong ha hb, _, σ => .cSum_cong (ha.dsubst σ) (hb.dsubst σ)
    | _, _, _, _, _, _, _, .cPi_cong hawf ha hb, _, σ => .cPi_cong (hawf.dsubst σ) (ha.dsubst σ) (hb.dsubst σ)
    | _, _, _, _, _, _, _, .cSigma_cong hawf ha hb, _, σ => .cSigma_cong (hawf.dsubst σ) (ha.dsubst σ) (hb.dsubst σ)
    | _, _, _, _, _, _, _, .cPathP_cong ha h0 h1, _, σ => by
        have ha' := ha.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at ha'
        have h0' := h0.dsubst σ; change TmEq S _ _ _ _ (.el (Tm.dsubst σ _)) at h0'; rw [Tm.dsubst1_dsubst] at h0'
        have h1' := h1.dsubst σ; change TmEq S _ _ _ _ (.el (Tm.dsubst σ _)) at h1'; rw [Tm.dsubst1_dsubst] at h1'
        exact .cPathP_cong ha' h0' h1'
    | _, _, _, _, _, _, _, .cGlue_cong hφ ht hb he, _, σ => by
        have he' := he.dsubst σ; rw [equivTy_dsubst] at he'
        exact .cGlue_cong (hφ.dsubst σ) (ht.dsubst σ) (hb.dsubst σ) he'
    | _, _, _, _, _, _, _, .lift_cong ha, _, σ => .lift_cong (ha.dsubst σ)
    | _, _, _, _, _, _, _, .glueTm_cong hφ hT hB he ht ha hbd, _, σ => by
        have he' := he.dsubst σ; rw [equivTy_dsubst] at he'
        exact .glueTm_cong (hφ.dsubst σ) (hT.dsubst σ) (hB.dsubst σ) he' (ht.dsubst σ) (ha.dsubst σ) (hbd.dsubst σ)
    | _, _, _, _, _, _, _, .unglue_cong hφ hT hB he hg, _, σ => by
        have he' := he.dsubst σ; rw [equivTy_dsubst] at he'
        exact .unglue_cong (hφ.dsubst σ) (hT.dsubst σ) (hB.dsubst σ) he' (hg.dsubst σ)
    | _, _, _, _, _, _, _, .listRec_nil hA hC hz hc, _, σ => by
        rw [Ty.tsubst1_dsubst]
        have hz' := hz.dsubst σ; rw [Ty.tsubst1_dsubst] at hz'
        have hc' := hc.dsubst σ
        rw [Ty.listStep_dsubst, Ctx.dsubst, Ty.listMotive_dsubst, Ctx.dsubst, Ty.dsubst, Ty.dsubst_tren_comm] at hc'
        exact .listRec_nil (hA.dsubst σ) (hC.dsubst σ) hz' hc'
    | _, _, _, _, _, _, _, .listRec_cons hA hC hz hc hh ht, _, σ => by
        rw [Ty.tsubst1_dsubst, Tm.tsubst3_dsubst]
        have hz' := hz.dsubst σ; rw [Ty.tsubst1_dsubst] at hz'
        have hc' := hc.dsubst σ
        rw [Ty.listStep_dsubst, Ctx.dsubst, Ty.listMotive_dsubst, Ctx.dsubst, Ty.dsubst, Ty.dsubst_tren_comm] at hc'
        exact .listRec_cons (hA.dsubst σ) (hC.dsubst σ) hz' hc' (hh.dsubst σ) (ht.dsubst σ)
    | _, _, _, _, _, _, _, .com_list_nil hA ht hteq hb hbeq, _, σ =>
        dsubst_mk_com_list_nil σ (hA.dsubst (DSub.lift σ)) (ht.dsubst (DSub.lift σ)) (hteq.dsubst (DSub.lift σ))
          (hb.dsubst σ) (hbeq.dsubst σ)
    | _, _, _, _, _, _, _, .com_list_cons hA ht hth htt hteq hb hbh hbt hbeq hcap hcaph hcapt, _, σ =>
        dsubst_mk_com_list_cons σ (hA.dsubst (DSub.lift σ)) (ht.dsubst (DSub.lift σ)) (hth.dsubst (DSub.lift σ))
          (htt.dsubst (DSub.lift σ)) (hteq.dsubst (DSub.lift σ))
          (hb.dsubst σ) (hbh.dsubst σ) (hbt.dsubst σ) (hbeq.dsubst σ)
          (hcap.dsubst σ) (hcaph.dsubst σ) (hcapt.dsubst σ)
    | _, _, _, _, _, _, _, .fhcom_nil hA ht hteq hb hbeq, _, σ =>
        dsubst_mk_fhcom_nil σ (hA.dsubst σ) (ht.dsubst (DSub.lift σ)) (hteq.dsubst (DSub.lift σ))
          (hb.dsubst σ) (hbeq.dsubst σ)
    | _, _, _, _, _, _, _, .fhcom_cons hA ht hth htt hteq hb hbh hbt hbeq hcap hcaph hcapt, _, σ =>
        dsubst_mk_fhcom_cons σ (hA.dsubst σ) (ht.dsubst (DSub.lift σ)) (hth.dsubst (DSub.lift σ))
          (htt.dsubst (DSub.lift σ)) (hteq.dsubst (DSub.lift σ))
          (hb.dsubst σ) (hbh.dsubst σ) (hbt.dsubst σ) (hbeq.dsubst σ)
          (hcap.dsubst σ) (hcaph.dsubst σ) (hcapt.dsubst σ)
    | _, _, _, _, _, _, _, .lift_cList ha, _, σ => .lift_cList (ha.dsubst σ)
    | _, _, _, _, _, _, _, .cons_cong hh ht, _, σ => .cons_cong (hh.dsubst σ) (ht.dsubst σ)
    | _, _, _, _, _, _, _, .listRec_cong hA hCwf hC hz hc hxs, _, σ => by
        rw [Ty.tsubst1_dsubst]
        have hz' := hz.dsubst σ; rw [Ty.tsubst1_dsubst] at hz'
        have hc' := hc.dsubst σ
        rw [Ty.listStep_dsubst, Ctx.dsubst, Ty.listMotive_dsubst, Ctx.dsubst, Ty.dsubst, Ty.dsubst_tren_comm] at hc'
        exact .listRec_cong (hA.dsubst σ) (hCwf.dsubst σ) (hC.dsubst σ) hz' hc' (hxs.dsubst σ)
    | _, _, _, _, _, _, _, .cList_cong ha, _, σ => .cList_cong (ha.dsubst σ)
    | _, _, _, _, _, _, _, .loop_zero hΓ, _, σ => .loop_zero (hΓ.dsubst σ)
    | _, _, _, _, _, _, _, .loop_one hΓ, _, σ => .loop_one (hΓ.dsubst σ)
    | _, _, _, _, _, _, _, .loop_cong hΓ hrr', _, σ => .loop_cong (hΓ.dsubst σ) (hrr'.dsubst σ)
    | _, _, _, _, _, _, _, .s1Rec_base hC hb hl hl0 hl1, _, σ => by
        rw [Ty.tsubst1_dsubst]
        have hb' := hb.dsubst σ; rw [Ty.tsubst1_dsubst] at hb'
        have hl' := hl.dsubst (DSub.lift σ)
        rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst, Ty.tsubst1_dsubst, ← Ty.dshift_dsubst] at hl'
        have hl0' := hl0.dsubst σ; rw [Tm.dsubst1_dsubst, Ty.tsubst1_dsubst] at hl0'
        have hl1' := hl1.dsubst σ; rw [Tm.dsubst1_dsubst, Ty.tsubst1_dsubst] at hl1'
        exact .s1Rec_base (hC.dsubst σ) hb' hl' hl0' hl1'
    | _, _, _, _, _, _, _, .s1Rec_loop r hC hb hl hl0 hl1, _, σ => by
        rw [Tm.dsubst1_dsubst, Ty.tsubst1_dsubst]
        have hb' := hb.dsubst σ; rw [Ty.tsubst1_dsubst] at hb'
        have hl' := hl.dsubst (DSub.lift σ)
        rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst, Ty.tsubst1_dsubst, ← Ty.dshift_dsubst] at hl'
        have hl0' := hl0.dsubst σ; rw [Tm.dsubst1_dsubst, Ty.tsubst1_dsubst] at hl0'
        have hl1' := hl1.dsubst σ; rw [Tm.dsubst1_dsubst, Ty.tsubst1_dsubst] at hl1'
        exact .s1Rec_loop (r.subst σ) (hC.dsubst σ) hb' hl' hl0' hl1'
    | _, _, _, _, _, _, _, .s1Rec_fhcom hC hb hl hl0 hl1 ht ha hcap, _, σ => by
        rw [s1RecFhcomReduct_dsubst, Ty.tsubst1_dsubst]
        have hb' := hb.dsubst σ; rw [Ty.tsubst1_dsubst] at hb'
        have hl' := hl.dsubst (DSub.lift σ)
        rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst, Ty.tsubst1_dsubst, ← Ty.dshift_dsubst] at hl'
        have hl0' := hl0.dsubst σ; rw [Tm.dsubst1_dsubst, Ty.tsubst1_dsubst] at hl0'
        have hl1' := hl1.dsubst σ; rw [Tm.dsubst1_dsubst, Ty.tsubst1_dsubst] at hl1'
        have ht' := ht.dsubst (DSub.lift σ)
        rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at ht'
        have hcap' := hcap.dsubst σ; rw [Tm.dsubst1_dsubst] at hcap'
        exact .s1Rec_fhcom (hC.dsubst σ) hb' hl' hl0' hl1' ht' (ha.dsubst σ) hcap'
    | _, _, _, _, _, _, _, .lift_cS1 l hΓ, _, σ => .lift_cS1 l (hΓ.dsubst σ)
    | _, _, _, _, _, _, _, .cS1_cong hΓ hEq, _, σ => .cS1_cong (hΓ.dsubst σ) hEq
    | _, _, _, _, _, _, _, .s1Rec_cong hCwf hC hb hl hl0 hl1 hx, _, σ => by
        rw [Ty.tsubst1_dsubst]
        have hb' := hb.dsubst σ; rw [Ty.tsubst1_dsubst] at hb'
        have hl' := hl.dsubst (DSub.lift σ)
        rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst, Ty.tsubst1_dsubst, ← Ty.dshift_dsubst] at hl'
        have hl0_d := hl0.dsubst σ; rw [Tm.dsubst1_dsubst, Ty.tsubst1_dsubst] at hl0_d
        have hl1_d := hl1.dsubst σ; rw [Tm.dsubst1_dsubst, Ty.tsubst1_dsubst] at hl1_d
        exact .s1Rec_cong (hCwf.dsubst σ) (hC.dsubst σ) hb' hl' hl0_d hl1_d (hx.dsubst σ)
    | _, _, _, _, _, _, _, .merid_zero ha, _, σ => .merid_zero (ha.dsubst σ)
    | _, _, _, _, _, _, _, .merid_one ha, _, σ => .merid_one (ha.dsubst σ)
    | _, _, _, _, _, _, _, .merid_cong ha hrr', _, σ => .merid_cong (ha.dsubst σ) (hrr'.dsubst σ)
    | _, _, _, _, _, _, _, .suspRec_north hA hC hn hs hm hm0 hm1, _, σ => by
        rw [Ty.tsubst1_dsubst]
        have hn' := hn.dsubst σ; rw [Ty.tsubst1_dsubst] at hn'
        have hs' := hs.dsubst σ; rw [Ty.tsubst1_dsubst] at hs'
        have hm' := hm.dsubst (DSub.lift σ)
        rw [FaceCtx.dshift_dsubst, Ctx.dsubst, ctx_dshift_dsubst, ← Ty.dshift_dsubst, Ty.suspMerid_dsubst] at hm'
        have hm0' := hm0.dsubst σ
        rw [Tm.dsubst1_dsubst, Tm.tshift, Tm.dsubst_tren_comm, Ty.tshift, Ty.dsubst_tren_comm, Ty.tsubst1_dsubst] at hm0'
        have hm1' := hm1.dsubst σ
        rw [Tm.dsubst1_dsubst, Tm.tshift, Tm.dsubst_tren_comm, Ty.tshift, Ty.dsubst_tren_comm, Ty.tsubst1_dsubst] at hm1'
        exact .suspRec_north (hA.dsubst σ) (hC.dsubst σ) hn' hs' hm' hm0' hm1'
    | _, _, _, _, _, _, _, .suspRec_south hA hC hn hs hm hm0 hm1, _, σ => by
        rw [Ty.tsubst1_dsubst]
        have hn' := hn.dsubst σ; rw [Ty.tsubst1_dsubst] at hn'
        have hs' := hs.dsubst σ; rw [Ty.tsubst1_dsubst] at hs'
        have hm' := hm.dsubst (DSub.lift σ)
        rw [FaceCtx.dshift_dsubst, Ctx.dsubst, ctx_dshift_dsubst, ← Ty.dshift_dsubst, Ty.suspMerid_dsubst] at hm'
        have hm0' := hm0.dsubst σ
        rw [Tm.dsubst1_dsubst, Tm.tshift, Tm.dsubst_tren_comm, Ty.tshift, Ty.dsubst_tren_comm, Ty.tsubst1_dsubst] at hm0'
        have hm1' := hm1.dsubst σ
        rw [Tm.dsubst1_dsubst, Tm.tshift, Tm.dsubst_tren_comm, Ty.tshift, Ty.dsubst_tren_comm, Ty.tsubst1_dsubst] at hm1'
        exact .suspRec_south (hA.dsubst σ) (hC.dsubst σ) hn' hs' hm' hm0' hm1'
    | _, _, _, _, _, _, _, .suspRec_merid r hA hC hn hs hm hm0 hm1 ha, _, σ => by
        rw [Tm.tsubst1_dsubst, Tm.dsubst1_dsubst, Ty.tsubst1_dsubst]
        have hn' := hn.dsubst σ; rw [Ty.tsubst1_dsubst] at hn'
        have hs' := hs.dsubst σ; rw [Ty.tsubst1_dsubst] at hs'
        have hm' := hm.dsubst (DSub.lift σ)
        rw [FaceCtx.dshift_dsubst, Ctx.dsubst, ctx_dshift_dsubst, ← Ty.dshift_dsubst, Ty.suspMerid_dsubst] at hm'
        have hm0' := hm0.dsubst σ
        rw [Tm.dsubst1_dsubst, Tm.tshift, Tm.dsubst_tren_comm, Ty.tshift, Ty.dsubst_tren_comm, Ty.tsubst1_dsubst] at hm0'
        have hm1' := hm1.dsubst σ
        rw [Tm.dsubst1_dsubst, Tm.tshift, Tm.dsubst_tren_comm, Ty.tshift, Ty.dsubst_tren_comm, Ty.tsubst1_dsubst] at hm1'
        exact .suspRec_merid (r.subst σ) (hA.dsubst σ) (hC.dsubst σ) hn' hs' hm' hm0' hm1' (ha.dsubst σ)
    | _, _, _, _, _, _, _, .suspRec_fhcom hA hC hn hs hm hm0 hm1 ht ha hcap, _, σ => by
        rw [suspRecFhcomReduct_dsubst, Ty.tsubst1_dsubst]
        have hn' := hn.dsubst σ; rw [Ty.tsubst1_dsubst] at hn'
        have hs' := hs.dsubst σ; rw [Ty.tsubst1_dsubst] at hs'
        have hm' := hm.dsubst (DSub.lift σ)
        rw [FaceCtx.dshift_dsubst, Ctx.dsubst, ctx_dshift_dsubst, ← Ty.dshift_dsubst, Ty.suspMerid_dsubst] at hm'
        have hm0' := hm0.dsubst σ
        rw [Tm.dsubst1_dsubst, Tm.tshift, Tm.dsubst_tren_comm, Ty.tshift, Ty.dsubst_tren_comm, Ty.tsubst1_dsubst] at hm0'
        have hm1' := hm1.dsubst σ
        rw [Tm.dsubst1_dsubst, Tm.tshift, Tm.dsubst_tren_comm, Ty.tshift, Ty.dsubst_tren_comm, Ty.tsubst1_dsubst] at hm1'
        have ht' := ht.dsubst (DSub.lift σ)
        rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst, Ty.dsubst, ← Ty.dshift_dsubst] at ht'
        have hcap' := hcap.dsubst σ; rw [Tm.dsubst1_dsubst] at hcap'
        exact .suspRec_fhcom (hA.dsubst σ) (hC.dsubst σ) hn' hs' hm' hm0' hm1' ht' (ha.dsubst σ) hcap'
    | _, _, _, _, _, _, _, .suspRec_cong hA hCwf hC hn hs hm hm0 hm1 hx, _, σ => by
        rw [Ty.tsubst1_dsubst]
        have hn' := hn.dsubst σ; rw [Ty.tsubst1_dsubst] at hn'
        have hs' := hs.dsubst σ; rw [Ty.tsubst1_dsubst] at hs'
        have hm' := hm.dsubst (DSub.lift σ)
        rw [FaceCtx.dshift_dsubst, Ctx.dsubst, ctx_dshift_dsubst, ← Ty.dshift_dsubst, Ty.suspMerid_dsubst] at hm'
        have hm0' := hm0.dsubst σ
        rw [Tm.dsubst1_dsubst, Tm.tshift, Tm.dsubst_tren_comm, Ty.tshift, Ty.dsubst_tren_comm, Ty.tsubst1_dsubst] at hm0'
        have hm1' := hm1.dsubst σ
        rw [Tm.dsubst1_dsubst, Tm.tshift, Tm.dsubst_tren_comm, Ty.tshift, Ty.dsubst_tren_comm, Ty.tsubst1_dsubst] at hm1'
        exact .suspRec_cong (hA.dsubst σ) (hCwf.dsubst σ) (hC.dsubst σ) hn' hs' hm' hm0' hm1' (hx.dsubst σ)
    | _, _, _, _, _, _, _, .coeSusp_refl hrr' hA hb, _, σ => by
        simp only [Ty.dsubst, Ty.dsubst1_dsubst]
        have hA' := hA.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA'
        have hb' := hb.dsubst σ; simp only [Ty.dsubst, Ty.dsubst1_dsubst] at hb'
        exact .coeSusp_refl (hrr'.dsubst σ) hA' hb'
    | _, _, _, _, _, _, _, .coeSusp_north hA, _, σ => by
        simp only [Ty.dsubst, Ty.dsubst1_dsubst]
        have hA' := hA.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA'
        exact .coeSusp_north hA'
    | _, _, _, _, _, _, _, .coeSusp_south hA, _, σ => by
        simp only [Ty.dsubst, Ty.dsubst1_dsubst]
        have hA' := hA.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA'
        exact .coeSusp_south hA'
    | _, _, _, _, _, _, _, .coeSusp_merid hA ha, _, σ => by
        simp only [Tm.dsubst, Tm.coe, Cof.dsubst, Ty.dsubst, Ty.dsubst1_dsubst]
        have hA' := hA.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA'
        have ha' := ha.dsubst σ; rw [Ty.dsubst1_dsubst] at ha'
        exact .coeSusp_merid hA' ha'
    | _, _, _, _, _, _, _, .coeSusp_fhcom hA hv hc hcap, _, σ => by
        rw [coeSuspFhcomReduct_dsubst]
        simp only [Tm.dsubst, Ty.dsubst, Ty.dsubst1_dsubst]
        have hA' := hA.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA'
        have hv' := hv.dsubst (DSub.lift σ)
        rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst, Ty.dsubst, ← Ty.dshift_dsubst, Ty.dsubst1_dsubst] at hv'
        have hc' := hc.dsubst σ; simp only [Ty.dsubst, Ty.dsubst1_dsubst] at hc'
        have hcap' := hcap.dsubst σ; simp only [Tm.dsubst1_dsubst, Ty.dsubst, Ty.dsubst1_dsubst] at hcap'
        exact .coeSusp_fhcom hA' hv' hc' hcap'
    | _, _, _, _, _, _, _, .coeSusp_cong hA hr hr' hb, _, σ => by
        simp only [Ty.dsubst, Ty.dsubst1_dsubst]
        have hA' := hA.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA'
        have hb' := hb.dsubst σ; simp only [Ty.dsubst, Ty.dsubst1_dsubst] at hb'
        exact .coeSusp_cong hA' (hr.dsubst σ) (hr'.dsubst σ) hb'
    | _, _, _, _, _, _, _, .com_susp hA hu hb hcap, _, σ => by
        rw [comSuspReduct_dsubst]
        simp only [Tm.dsubst, Ty.dsubst, Ty.dsubst1_dsubst]
        have hA' := hA.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA'
        have hu' := hu.dsubst (DSub.lift σ); rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at hu'
        have hb' := hb.dsubst σ; simp only [Ty.dsubst, Ty.dsubst1_dsubst] at hb'
        have hcap' := hcap.dsubst σ; simp only [Tm.dsubst1_dsubst, Ty.dsubst, Ty.dsubst1_dsubst] at hcap'
        exact .com_susp hA' hu' hb' hcap'
    | _, _, _, _, _, _, _, .lift_cSusp ha, _, σ => .lift_cSusp (ha.dsubst σ)
    | _, _, _, _, _, _, _, .cSusp_cong ha, _, σ => .cSusp_cong (ha.dsubst σ)
    | _, _, _, _, _, _, _, .inTrunc_cong ha, _, σ => .inTrunc_cong (ha.dsubst σ)
    | _, _, _, _, _, _, _, .squash_zero hx hy, _, σ => .squash_zero (hx.dsubst σ) (hy.dsubst σ)
    | _, _, _, _, _, _, _, .squash_one hx hy, _, σ => .squash_one (hx.dsubst σ) (hy.dsubst σ)
    | _, _, _, _, _, _, _, .squash_cong hx hy hrr', _, σ =>
        .squash_cong (hx.dsubst σ) (hy.dsubst σ) (hrr'.dsubst σ)
    | _, _, _, _, _, _, _, .truncRec_inTrunc hA hC hf hsq ha, _, σ => by
        rw [Tm.tsubst1_dsubst, Ty.tsubst1_dsubst]
        have hf' := hf.dsubst σ; rw [Ty.inTruncSub_dsubst] at hf'
        have hsq' := hsq.dsubst σ; rw [truncSqTy_dsubst] at hsq'
        exact .truncRec_inTrunc (hA.dsubst σ) (hC.dsubst σ) hf' hsq' (ha.dsubst σ)
    | _, _, _, _, _, _, _, .truncRec_squash r hA hC hf hsq hx hy, _, σ => by
        rw [truncRecSquashReduct_dsubst, Ty.tsubst1_dsubst]
        have hf' := hf.dsubst σ; rw [Ty.inTruncSub_dsubst] at hf'
        have hsq' := hsq.dsubst σ; rw [truncSqTy_dsubst] at hsq'
        exact .truncRec_squash (r.subst σ) (hA.dsubst σ) (hC.dsubst σ) hf' hsq' (hx.dsubst σ) (hy.dsubst σ)
    | _, _, _, _, _, _, _, .truncRec_fhcom hA hC hf hsq ht ha hcap, _, σ => by
        rw [truncRecFhcomReduct_dsubst, Ty.tsubst1_dsubst]
        have hf' := hf.dsubst σ; rw [Ty.inTruncSub_dsubst] at hf'
        have hsq' := hsq.dsubst σ; rw [truncSqTy_dsubst] at hsq'
        have ht' := ht.dsubst (DSub.lift σ)
        rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst, Ty.dsubst, ← Ty.dshift_dsubst] at ht'
        have hcap' := hcap.dsubst σ; rw [Tm.dsubst1_dsubst] at hcap'
        exact .truncRec_fhcom (hA.dsubst σ) (hC.dsubst σ) hf' hsq' ht' (ha.dsubst σ) hcap'
    | _, _, _, _, _, _, _, .truncRec_cong hA hCwf hC hf hsq hx, _, σ => by
        rw [Ty.tsubst1_dsubst]
        have hf' := hf.dsubst σ; rw [Ty.inTruncSub_dsubst] at hf'
        have hsq' := hsq.dsubst σ; rw [truncSqTy_dsubst] at hsq'
        exact .truncRec_cong (hA.dsubst σ) (hCwf.dsubst σ) (hC.dsubst σ) hf' hsq' (hx.dsubst σ)
    | _, _, _, _, _, _, _, .coeTrunc_refl hrr' hA hb, _, σ => by
        simp only [Ty.dsubst, Ty.dsubst1_dsubst]
        have hA' := hA.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA'
        have hb' := hb.dsubst σ; simp only [Ty.dsubst, Ty.dsubst1_dsubst] at hb'
        exact .coeTrunc_refl (hrr'.dsubst σ) hA' hb'
    | _, _, _, _, _, _, _, .coeTrunc_inTrunc hA ha, _, σ => by
        simp only [Tm.dsubst, Tm.coe, Cof.dsubst, Ty.dsubst, Ty.dsubst1_dsubst]
        have hA' := hA.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA'
        have ha' := ha.dsubst σ; rw [Ty.dsubst1_dsubst] at ha'
        exact .coeTrunc_inTrunc hA' ha'
    | _, _, _, _, _, _, _, .coeTrunc_squash hA hx hy, _, σ => by
        simp only [Tm.dsubst, Ty.dsubst, Ty.dsubst1_dsubst]
        have hA' := hA.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA'
        have hx' := hx.dsubst σ; simp only [Ty.dsubst, Ty.dsubst1_dsubst] at hx'
        have hy' := hy.dsubst σ; simp only [Ty.dsubst, Ty.dsubst1_dsubst] at hy'
        exact .coeTrunc_squash hA' hx' hy'
    | _, _, _, _, _, _, _, .coeTrunc_fhcom hA hv hc hcap, _, σ => by
        rw [coeTruncFhcomReduct_dsubst]
        simp only [Tm.dsubst, Ty.dsubst, Ty.dsubst1_dsubst]
        have hA' := hA.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA'
        have hv' := hv.dsubst (DSub.lift σ)
        rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst, Ty.dsubst, ← Ty.dshift_dsubst, Ty.dsubst1_dsubst] at hv'
        have hc' := hc.dsubst σ; simp only [Ty.dsubst, Ty.dsubst1_dsubst] at hc'
        have hcap' := hcap.dsubst σ; simp only [Tm.dsubst1_dsubst, Ty.dsubst, Ty.dsubst1_dsubst] at hcap'
        exact .coeTrunc_fhcom hA' hv' hc' hcap'
    | _, _, _, _, _, _, _, .coeTrunc_cong hA hr hr' hb, _, σ => by
        simp only [Ty.dsubst, Ty.dsubst1_dsubst]
        have hA' := hA.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA'
        have hb' := hb.dsubst σ; simp only [Ty.dsubst, Ty.dsubst1_dsubst] at hb'
        exact .coeTrunc_cong hA' (hr.dsubst σ) (hr'.dsubst σ) hb'
    | _, _, _, _, _, _, _, .com_trunc hA hu hb hcap, _, σ => by
        rw [comTruncReduct_dsubst]
        simp only [Tm.dsubst, Ty.dsubst, Ty.dsubst1_dsubst]
        have hA' := hA.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA'
        have hu' := hu.dsubst (DSub.lift σ); rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at hu'
        have hb' := hb.dsubst σ; simp only [Ty.dsubst, Ty.dsubst1_dsubst] at hb'
        have hcap' := hcap.dsubst σ; simp only [Tm.dsubst1_dsubst, Ty.dsubst, Ty.dsubst1_dsubst] at hcap'
        exact .com_trunc hA' hu' hb' hcap'
    | _, _, _, _, _, _, _, .lift_cTrunc ha, _, σ => .lift_cTrunc (ha.dsubst σ)
    | _, _, _, _, _, _, _, .cTrunc_cong ha, _, σ => .cTrunc_cong (ha.dsubst σ)
    | _, _, _, _, _, _, _, .id_inj_left h, _, σ => .id_inj_left (h.dsubst σ)
    | _, _, _, _, _, _, _, .id_inj_right h, _, σ => .id_inj_right (h.dsubst σ)
    | _, _, _, _, _, _, _, .idIn_cong hA h0 h1 hφ hp hc, _, σ => by
        have hp' := hp.dsubst σ; simp only [Ty.dsubst, ← Ty.dshift_dsubst] at hp'
        have hc' := hc.dsubst (DSub.lift σ)
        rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at hc'
        simp only [Tm.dsubst, ← Tm.dshift_dsubst, ← Ty.dshift_dsubst] at hc'
        exact .idIn_cong (hA.dsubst σ) (h0.dsubst σ) (h1.dsubst σ) (hφ.dsubst σ) hp' hc'
    | _, _, _, _, _, _, _, .idRec_idIn hA h0 h1 hC hd hp hc, _, σ => by
        rw [idRecIdInReduct_dsubst, Ty.tsubst2_dsubst]
        have hC' := hC.dsubst σ
        simp only [Ctx.dsubst, Ty.dsubst, Tm.dsubst, Ty.tshift, Tm.tshift,
          Ty.dsubst_tren_comm, Tm.dsubst_tren_comm] at hC'
        have hd' := hd.dsubst σ; rw [Ty.tsubst2_dsubst, Tm.reflId_dsubst] at hd'
        have hp' := hp.dsubst σ; simp only [Ty.dsubst, ← Ty.dshift_dsubst] at hp'
        have hc' := hc.dsubst (DSub.lift σ)
        rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at hc'
        simp only [Tm.dsubst, ← Tm.dshift_dsubst, ← Ty.dshift_dsubst] at hc'
        exact .idRec_idIn (hA.dsubst σ) (h0.dsubst σ) (h1.dsubst σ) hC' hd' hp' hc'
    | _, _, _, _, _, _, _, .idRec_fhcom hA h0 h1 hC hd ht ha hcap, _, σ => by
        rw [idRecFhcomReduct_dsubst, Ty.tsubst2_dsubst]
        have hC' := hC.dsubst σ
        simp only [Ctx.dsubst, Ty.dsubst, Tm.dsubst, Ty.tshift, Tm.tshift,
          Ty.dsubst_tren_comm, Tm.dsubst_tren_comm] at hC'
        have hd' := hd.dsubst σ; rw [Ty.tsubst2_dsubst, Tm.reflId_dsubst] at hd'
        have ht' := ht.dsubst (DSub.lift σ)
        rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst, Ty.dsubst, ← Ty.dshift_dsubst,
          ← Tm.dshift_dsubst, ← Tm.dshift_dsubst] at ht'
        have hcap' := hcap.dsubst σ; rw [Tm.dsubst1_dsubst] at hcap'
        exact .idRec_fhcom (hA.dsubst σ) (h0.dsubst σ) (h1.dsubst σ) hC' hd' ht' (ha.dsubst σ) hcap'
    | _, _, _, _, _, _, _, .idRec_cong hAwf hA h0wf h0 hCwf hC hd he, _, σ => by
        rw [Ty.tsubst2_dsubst]
        have hCwf' := hCwf.dsubst σ
        simp only [Ctx.dsubst, Ty.dsubst, Tm.dsubst, Ty.tshift, Tm.tshift,
          Ty.dsubst_tren_comm, Tm.dsubst_tren_comm] at hCwf'
        have hC' := hC.dsubst σ
        simp only [Ctx.dsubst, Ty.dsubst, Tm.dsubst, Ty.tshift, Tm.tshift,
          Ty.dsubst_tren_comm, Tm.dsubst_tren_comm] at hC'
        have hd' := hd.dsubst σ; rw [Ty.tsubst2_dsubst, Tm.reflId_dsubst] at hd'
        exact .idRec_cong (hAwf.dsubst σ) (hA.dsubst σ) (h0wf.dsubst σ) (h0.dsubst σ)
          hCwf' hC' hd' (he.dsubst σ)
    | _, _, _, _, _, _, _, .coeId_refl hrr' hA h0 h1 hb, _, σ => by
        simp only [Ty.dsubst, Ty.dsubst1_dsubst, Tm.dsubst1_dsubst]
        have hA' := hA.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA'
        have h0' := h0.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at h0'
        have h1' := h1.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at h1'
        have hb' := hb.dsubst σ; simp only [Ty.dsubst, Ty.dsubst1_dsubst, Tm.dsubst1_dsubst] at hb'
        exact .coeId_refl (hrr'.dsubst σ) hA' h0' h1' hb'
    | _, _, _, _, _, _, _, .coeId_idIn hA h0 h1 hp hc, _, σ => by
        rw [coeIdIdInReduct_dsubst]
        simp only [Tm.dsubst, Ty.dsubst, Ty.dsubst1_dsubst, Tm.dsubst1_dsubst]
        have hA' := hA.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA'
        have h0' := h0.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at h0'
        have h1' := h1.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at h1'
        have hp' := hp.dsubst σ
        rw [Ty.dsubst, ← Ty.dshift_dsubst, Ty.dsubst1_dsubst, Tm.dsubst1_dsubst, Tm.dsubst1_dsubst] at hp'
        have hc' := hc.dsubst (DSub.lift σ)
        rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at hc'
        rw [Tm.dsubst, ← Tm.dshift_dsubst, ← Tm.dshift_dsubst, ← Ty.dshift_dsubst,
          Tm.dsubst1_dsubst, Ty.dsubst1_dsubst] at hc'
        exact .coeId_idIn hA' h0' h1' hp' hc'
    | _, _, _, _, _, _, _, .coeId_fhcom hA h0 h1 hv hc hcap, _, σ => by
        rw [coeIdFhcomReduct_dsubst]
        simp only [Tm.dsubst, Ty.dsubst, Ty.dsubst1_dsubst, Tm.dsubst1_dsubst]
        have hA' := hA.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA'
        have h0' := h0.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at h0'
        have h1' := h1.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at h1'
        have hv' := hv.dsubst (DSub.lift σ)
        rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at hv'
        rw [Ty.dsubst, ← Ty.dshift_dsubst, ← Tm.dshift_dsubst, ← Tm.dshift_dsubst,
          Ty.dsubst1_dsubst, Tm.dsubst1_dsubst, Tm.dsubst1_dsubst] at hv'
        have hc' := hc.dsubst σ; simp only [Ty.dsubst, Ty.dsubst1_dsubst, Tm.dsubst1_dsubst] at hc'
        have hcap' := hcap.dsubst σ
        simp only [Tm.dsubst1_dsubst, Ty.dsubst, Ty.dsubst1_dsubst] at hcap'
        exact .coeId_fhcom hA' h0' h1' hv' hc' hcap'
    | _, _, _, _, _, _, _, .coeId_cong hA h0 h1 hr hr' hb, _, σ => by
        simp only [Ty.dsubst, Ty.dsubst1_dsubst, Tm.dsubst1_dsubst]
        have hA' := hA.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA'
        have h0' := h0.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at h0'
        have h1' := h1.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at h1'
        have hb' := hb.dsubst σ; simp only [Ty.dsubst, Ty.dsubst1_dsubst, Tm.dsubst1_dsubst] at hb'
        exact .coeId_cong hA' h0' h1' (hr.dsubst σ) (hr'.dsubst σ) hb'
    | _, _, _, _, _, _, _, .com_id hA h0 h1 hu hb hcap, _, σ => by
        rw [comIdReduct_dsubst]
        simp only [Tm.dsubst, Ty.dsubst, Ty.dsubst1_dsubst, Tm.dsubst1_dsubst]
        have hA' := hA.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA'
        have h0' := h0.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at h0'
        have h1' := h1.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at h1'
        have hu' := hu.dsubst (DSub.lift σ); rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at hu'
        have hb' := hb.dsubst σ; simp only [Ty.dsubst, Ty.dsubst1_dsubst, Tm.dsubst1_dsubst] at hb'
        have hcap' := hcap.dsubst σ; simp only [Tm.dsubst1_dsubst, Ty.dsubst, Ty.dsubst1_dsubst] at hcap'
        exact .com_id hA' h0' h1' hu' hb' hcap'
    | _, _, _, _, _, _, _, .lift_cId ha h0 h1, _, σ => .lift_cId (ha.dsubst σ) (h0.dsubst σ) (h1.dsubst σ)
    | _, _, _, _, _, _, _, .cId_cong ha h0 h1, _, σ => .cId_cong (ha.dsubst σ) (h0.dsubst σ) (h1.dsubst σ)
    | _, _, _, _, _, _, _, .quotIn_cong hA hR ha, _, σ => by
        have hR' := hR.dsubst σ; simp only [Ctx.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hR'
        exact .quotIn_cong (hA.dsubst σ) hR' (ha.dsubst σ)
    | _, _, _, _, _, _, _, .quotEq_zero hA hR h0 h1 hrel, _, σ => by
        have hR' := hR.dsubst σ; simp only [Ctx.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hR'
        have hrel' := hrel.dsubst σ; rw [Ty.tsubst2_dsubst] at hrel'
        exact .quotEq_zero (hA.dsubst σ) hR' (h0.dsubst σ) (h1.dsubst σ) hrel'
    | _, _, _, _, _, _, _, .quotEq_one hA hR h0 h1 hrel, _, σ => by
        have hR' := hR.dsubst σ; simp only [Ctx.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hR'
        have hrel' := hrel.dsubst σ; rw [Ty.tsubst2_dsubst] at hrel'
        exact .quotEq_one (hA.dsubst σ) hR' (h0.dsubst σ) (h1.dsubst σ) hrel'
    | _, _, _, _, _, _, _, .quotEq_cong hA hR h0 h1 hrel hr, _, σ => by
        have hR' := hR.dsubst σ; simp only [Ctx.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hR'
        have hrel' := hrel.dsubst σ; rw [Ty.tsubst2_dsubst] at hrel'
        exact .quotEq_cong (hA.dsubst σ) hR' (h0.dsubst σ) (h1.dsubst σ) hrel' (hr.dsubst σ)
    | _, _, _, _, _, _, _, .quotTrunc_r0 s hx hy hp hq, _, σ => by
        have hp' := hp.dsubst σ; simp only [Ty.dsubst, ← Ty.dshift_dsubst] at hp'
        have hq' := hq.dsubst σ; simp only [Ty.dsubst, ← Ty.dshift_dsubst] at hq'
        exact .quotTrunc_r0 (s.subst σ) (hx.dsubst σ) (hy.dsubst σ) hp' hq'
    | _, _, _, _, _, _, _, .quotTrunc_r1 s hx hy hp hq, _, σ => by
        have hp' := hp.dsubst σ; simp only [Ty.dsubst, ← Ty.dshift_dsubst] at hp'
        have hq' := hq.dsubst σ; simp only [Ty.dsubst, ← Ty.dshift_dsubst] at hq'
        exact .quotTrunc_r1 (s.subst σ) (hx.dsubst σ) (hy.dsubst σ) hp' hq'
    | _, _, _, _, _, _, _, .quotTrunc_s0 r hx hy hp hq, _, σ => by
        have hp' := hp.dsubst σ; simp only [Ty.dsubst, ← Ty.dshift_dsubst] at hp'
        have hq' := hq.dsubst σ; simp only [Ty.dsubst, ← Ty.dshift_dsubst] at hq'
        exact .quotTrunc_s0 (r.subst σ) (hx.dsubst σ) (hy.dsubst σ) hp' hq'
    | _, _, _, _, _, _, _, .quotTrunc_s1 r hx hy hp hq, _, σ => by
        have hp' := hp.dsubst σ; simp only [Ty.dsubst, ← Ty.dshift_dsubst] at hp'
        have hq' := hq.dsubst σ; simp only [Ty.dsubst, ← Ty.dshift_dsubst] at hq'
        exact .quotTrunc_s1 (r.subst σ) (hx.dsubst σ) (hy.dsubst σ) hp' hq'
    | _, _, _, _, _, _, _, .quotTrunc_cong hx hy hp hq hr hs, _, σ => by
        have hp' := hp.dsubst σ; simp only [Ty.dsubst, ← Ty.dshift_dsubst] at hp'
        have hq' := hq.dsubst σ; simp only [Ty.dsubst, ← Ty.dshift_dsubst] at hq'
        exact .quotTrunc_cong (hx.dsubst σ) (hy.dsubst σ) hp' hq' (hr.dsubst σ) (hs.dsubst σ)
    | _, _, _, _, _, _, _, .quotRec_quotIn hA hR hC hf heq htr ha, _, σ => by
        rw [Tm.tsubst1_dsubst, Ty.tsubst1_dsubst]
        have hR' := hR.dsubst σ; simp only [Ctx.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hR'
        have hf' := hf.dsubst σ; rw [Ty.quotInSub_dsubst] at hf'
        have heq' := heq.dsubst σ; rw [quotEqTy_dsubst] at heq'
        have htr' := htr.dsubst σ; rw [quotSetTy_dsubst] at htr'
        exact .quotRec_quotIn (hA.dsubst σ) hR' (hC.dsubst σ) hf' heq' htr' (ha.dsubst σ)
    | _, _, _, _, _, _, _, .quotRec_quotEq r hA hR hC hf heq htr h0 h1 hrel, _, σ => by
        rw [quotRecEqReduct_dsubst, Ty.tsubst1_dsubst]
        have hR' := hR.dsubst σ; simp only [Ctx.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hR'
        have hf' := hf.dsubst σ; rw [Ty.quotInSub_dsubst] at hf'
        have heq' := heq.dsubst σ; rw [quotEqTy_dsubst] at heq'
        have htr' := htr.dsubst σ; rw [quotSetTy_dsubst] at htr'
        have hrel' := hrel.dsubst σ; rw [Ty.tsubst2_dsubst] at hrel'
        exact .quotRec_quotEq (r.subst σ) (hA.dsubst σ) hR' (hC.dsubst σ) hf' heq' htr'
          (h0.dsubst σ) (h1.dsubst σ) hrel'
    | _, _, _, _, _, _, _, .quotRec_quotTrunc r s hA hR hC hf heq htr hx hy hp hq, _, σ => by
        rw [quotRecTruncReduct_dsubst, Ty.tsubst1_dsubst]
        have hR' := hR.dsubst σ; simp only [Ctx.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hR'
        have hf' := hf.dsubst σ; rw [Ty.quotInSub_dsubst] at hf'
        have heq' := heq.dsubst σ; rw [quotEqTy_dsubst] at heq'
        have htr' := htr.dsubst σ; rw [quotSetTy_dsubst] at htr'
        have hp' := hp.dsubst σ; simp only [Ty.dsubst, ← Ty.dshift_dsubst] at hp'
        have hq' := hq.dsubst σ; simp only [Ty.dsubst, ← Ty.dshift_dsubst] at hq'
        exact .quotRec_quotTrunc (r.subst σ) (s.subst σ) (hA.dsubst σ) hR' (hC.dsubst σ)
          hf' heq' htr' (hx.dsubst σ) (hy.dsubst σ) hp' hq'
    | _, _, _, _, _, _, _, .quotRec_fhcom hA hR hC hf heq htr ht ha hcap, _, σ => by
        rw [quotRecFhcomReduct_dsubst, Ty.tsubst1_dsubst]
        have hR' := hR.dsubst σ; simp only [Ctx.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hR'
        have hf' := hf.dsubst σ; rw [Ty.quotInSub_dsubst] at hf'
        have heq' := heq.dsubst σ; rw [quotEqTy_dsubst] at heq'
        have htr' := htr.dsubst σ; rw [quotSetTy_dsubst] at htr'
        have ht' := ht.dsubst (DSub.lift σ)
        rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst, Ty.dsubst, ← Ty.dshift_dsubst, ← Ty.dshift_dsubst] at ht'
        have hcap' := hcap.dsubst σ; rw [Tm.dsubst1_dsubst] at hcap'
        exact .quotRec_fhcom (hA.dsubst σ) hR' (hC.dsubst σ) hf' heq' htr' ht' (ha.dsubst σ) hcap'
    | _, _, _, _, _, _, _, .quotRec_cong hA hR hCwf hC hf heq htr hx, _, σ => by
        rw [Ty.tsubst1_dsubst]
        have hR' := hR.dsubst σ; simp only [Ctx.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hR'
        have hf' := hf.dsubst σ; rw [Ty.quotInSub_dsubst] at hf'
        have heq' := heq.dsubst σ; rw [quotEqTy_dsubst] at heq'
        have htr' := htr.dsubst σ; rw [quotSetTy_dsubst] at htr'
        exact .quotRec_cong (hA.dsubst σ) hR' (hCwf.dsubst σ) (hC.dsubst σ) hf' heq' htr' (hx.dsubst σ)
    | _, _, _, _, _, _, _, .coeQuot_refl hrr' hA hR hb, _, σ => by
        simp only [Ty.dsubst, Ty.dsubst1_dsubst]
        have hA' := hA.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA'
        have hR' := hR.dsubst (DSub.lift σ)
        simp only [FaceCtx.dshift_dsubst, Ctx.dsubst, ctx_dshift_dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hR'
        have hb' := hb.dsubst σ; simp only [Ty.dsubst, Ty.dsubst1_dsubst] at hb'
        exact .coeQuot_refl (hrr'.dsubst σ) hA' hR' hb'
    | _, _, _, _, _, _, _, .coeQuot_quotIn hA hR ha, _, σ => by
        simp only [Tm.dsubst, Tm.coe, Cof.cbot, Cof.dsubst, Dim.subst, Ty.dsubst, Ty.dsubst1_dsubst]
        have hA' := hA.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA'
        have hR' := hR.dsubst (DSub.lift σ)
        simp only [FaceCtx.dshift_dsubst, Ctx.dsubst, ctx_dshift_dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hR'
        have ha' := ha.dsubst σ; rw [Ty.dsubst1_dsubst] at ha'
        exact .coeQuot_quotIn hA' hR' ha'
    | _, _, _, _, _, _, _, .coeQuot_quotEq hA hR h0 h1 hrel, _, σ => by
        rw [coeQuotEqReduct_dsubst]
        simp only [Tm.dsubst, Ty.dsubst, Ty.dsubst1_dsubst]
        have hA' := hA.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA'
        have hR' := hR.dsubst (DSub.lift σ)
        simp only [FaceCtx.dshift_dsubst, Ctx.dsubst, ctx_dshift_dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hR'
        have h0' := h0.dsubst σ; rw [Ty.dsubst1_dsubst] at h0'
        have h1' := h1.dsubst σ; rw [Ty.dsubst1_dsubst] at h1'
        have hrel' := hrel.dsubst σ; rw [Ty.tsubst2_dsubst, Ty.dsubst1_dsubst] at hrel'
        exact .coeQuot_quotEq hA' hR' h0' h1' hrel'
    | _, _, _, _, _, _, _, .coeQuot_quotTrunc hA hR hx hy hp hq, _, σ => by
        rw [coeQuotTruncReduct_dsubst]
        simp only [Tm.dsubst, Ty.dsubst, Ty.dsubst1_dsubst]
        have hA' := hA.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA'
        have hR' := hR.dsubst (DSub.lift σ)
        simp only [FaceCtx.dshift_dsubst, Ctx.dsubst, ctx_dshift_dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hR'
        have hx' := hx.dsubst σ; simp only [Ty.dsubst, Ty.dsubst1_dsubst] at hx'
        have hy' := hy.dsubst σ; simp only [Ty.dsubst, Ty.dsubst1_dsubst] at hy'
        have hp' := hp.dsubst σ; rw [Ty.dsubst, ← Ty.dshift_dsubst, Ty.dsubst, Ty.dsubst1_dsubst, Ty.dsubst1_dsubst] at hp'
        have hq' := hq.dsubst σ; rw [Ty.dsubst, ← Ty.dshift_dsubst, Ty.dsubst, Ty.dsubst1_dsubst, Ty.dsubst1_dsubst] at hq'
        exact .coeQuot_quotTrunc hA' hR' hx' hy' hp' hq'
    | _, _, _, _, _, _, _, .coeQuot_fhcom hA hR hv hc hcap, _, σ => by
        rw [coeQuotFhcomReduct_dsubst]
        simp only [Tm.dsubst, Ty.dsubst, Ty.dsubst1_dsubst]
        have hA' := hA.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA'
        have hR' := hR.dsubst (DSub.lift σ)
        simp only [FaceCtx.dshift_dsubst, Ctx.dsubst, ctx_dshift_dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hR'
        have hv' := hv.dsubst (DSub.lift σ)
        rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst, Ty.dsubst, ← Ty.dshift_dsubst, ← Ty.dshift_dsubst,
          Ty.dsubst1_dsubst, Ty.dsubst1_dsubst] at hv'
        have hc' := hc.dsubst σ; simp only [Ty.dsubst, Ty.dsubst1_dsubst] at hc'
        have hcap' := hcap.dsubst σ; simp only [Tm.dsubst1_dsubst, Ty.dsubst, Ty.dsubst1_dsubst] at hcap'
        exact .coeQuot_fhcom hA' hR' hv' hc' hcap'
    | _, _, _, _, _, _, _, .coeQuot_cong hAwf hA hR hr hr' hb, _, σ => by
        simp only [Ty.dsubst, Ty.dsubst1_dsubst]
        have hAwf' := hAwf.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hAwf'
        have hA' := hA.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA'
        have hR' := hR.dsubst (DSub.lift σ)
        simp only [FaceCtx.dshift_dsubst, Ctx.dsubst, ctx_dshift_dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hR'
        have hb' := hb.dsubst σ; simp only [Ty.dsubst, Ty.dsubst1_dsubst] at hb'
        exact .coeQuot_cong hAwf' hA' hR' (hr.dsubst σ) (hr'.dsubst σ) hb'
    | _, _, _, _, _, _, _, .com_quot hA hR hu hb hcap, _, σ => by
        rw [comQuotReduct_dsubst]
        simp only [Tm.dsubst, Ty.dsubst, Ty.dsubst1_dsubst]
        have hA' := hA.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA'
        have hR' := hR.dsubst (DSub.lift σ)
        simp only [FaceCtx.dshift_dsubst, Ctx.dsubst, ctx_dshift_dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hR'
        have hu' := hu.dsubst (DSub.lift σ); rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at hu'
        have hb' := hb.dsubst σ; simp only [Ty.dsubst, Ty.dsubst1_dsubst] at hb'
        have hcap' := hcap.dsubst σ; simp only [Tm.dsubst1_dsubst, Ty.dsubst, Ty.dsubst1_dsubst] at hcap'
        exact .com_quot hA' hR' hu' hb' hcap'
    | _, _, _, _, _, _, _, .lift_cQuot ha hr, _, σ => by
        have hr' := hr.dsubst σ; simp only [Ctx.dsubst, Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hr'
        exact .lift_cQuot (ha.dsubst σ) hr'
    | _, _, _, _, _, _, _, .cQuot_cong hawf ha hr, _, σ => by
        have hr' := hr.dsubst σ; simp only [Ctx.dsubst, Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hr'
        exact .cQuot_cong (hawf.dsubst σ) (ha.dsubst σ) hr'
    | _, _, _, _, _, _, _, .pushout_inj_f h, _, σ => by
        simp only [Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm]
        exact .pushout_inj_f (h.dsubst σ)
    | _, _, _, _, _, _, _, .pushout_inj_g h, _, σ => by
        simp only [Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm]
        exact .pushout_inj_g (h.dsubst σ)
    | _, _, _, _, _, _, _, .inlP_cong hA hB hC hf hg ha, _, σ => by
        have hf' := hf.dsubst σ; simp only [Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hf'
        have hg' := hg.dsubst σ; simp only [Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hg'
        exact .inlP_cong (hA.dsubst σ) (hB.dsubst σ) (hC.dsubst σ) hf' hg' (ha.dsubst σ)
    | _, _, _, _, _, _, _, .inrP_cong hA hB hC hf hg hb, _, σ => by
        have hf' := hf.dsubst σ; simp only [Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hf'
        have hg' := hg.dsubst σ; simp only [Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hg'
        exact .inrP_cong (hA.dsubst σ) (hB.dsubst σ) (hC.dsubst σ) hf' hg' (hb.dsubst σ)
    | _, _, _, _, _, _, _, .glueP_zero hA hB hC hf hg hc, _, σ => by
        have hf' := hf.dsubst σ; simp only [Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hf'
        have hg' := hg.dsubst σ; simp only [Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hg'
        exact .glueP_zero (hA.dsubst σ) (hB.dsubst σ) (hC.dsubst σ) hf' hg' (hc.dsubst σ)
    | _, _, _, _, _, _, _, .glueP_one hA hB hC hf hg hc, _, σ => by
        have hf' := hf.dsubst σ; simp only [Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hf'
        have hg' := hg.dsubst σ; simp only [Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hg'
        exact .glueP_one (hA.dsubst σ) (hB.dsubst σ) (hC.dsubst σ) hf' hg' (hc.dsubst σ)
    | _, _, _, _, _, _, _, .glueP_cong hA hB hC hf hg hc hr, _, σ => by
        have hf' := hf.dsubst σ; simp only [Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hf'
        have hg' := hg.dsubst σ; simp only [Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hg'
        exact .glueP_cong (hA.dsubst σ) (hB.dsubst σ) (hC.dsubst σ) hf' hg' (hc.dsubst σ) (hr.dsubst σ)
    | _, _, _, _, _, _, _, .pushoutRec_inlP hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1 ha, _, σ => by
        rw [Tm.tsubst1_dsubst, Ty.tsubst1_dsubst]
        have hf' := hf.dsubst σ; simp only [Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hf'
        have hg' := hg.dsubst σ; simp only [Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hg'
        have hfl' := hfl.dsubst σ; rw [Ty.tsubst_dsubst_comm, TSub.inlPSub_dsubst] at hfl'
        have hfr' := hfr.dsubst σ; rw [Ty.tsubst_dsubst_comm, TSub.inrPSub_dsubst] at hfr'
        have hfg' := hfg.dsubst (DSub.lift σ)
        rw [FaceCtx.dshift_dsubst, Ctx.dsubst, ctx_dshift_dsubst, ← Ty.dshift_dsubst,
          Ty.tsubst_dsubst_comm, TSub.gluePSub_dsubst_lift, ← Ty.dshift_dsubst] at hfg'
        have hfg0' := hfg0.dsubst σ
        rw [Tm.dsubst1_dsubst, Tm.tsubst_dsubst_comm, TSub.appVarSub_dsubst,
          Ty.tsubst_dsubst_comm, TSub.appVarSub_dsubst, Ty.tsubst_dsubst_comm, TSub.inlPSub_dsubst] at hfg0'
        have hfg1' := hfg1.dsubst σ
        rw [Tm.dsubst1_dsubst, Tm.tsubst_dsubst_comm, TSub.appVarSub_dsubst,
          Ty.tsubst_dsubst_comm, TSub.appVarSub_dsubst, Ty.tsubst_dsubst_comm, TSub.inrPSub_dsubst] at hfg1'
        exact .pushoutRec_inlP (hA.dsubst σ) (hB.dsubst σ) (hC.dsubst σ) hf' hg'
          (hM.dsubst σ) hfl' hfr' hfg' hfg0' hfg1' (ha.dsubst σ)
    | _, _, _, _, _, _, _, .pushoutRec_inrP hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1 hb, _, σ => by
        rw [Tm.tsubst1_dsubst, Ty.tsubst1_dsubst]
        have hf' := hf.dsubst σ; simp only [Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hf'
        have hg' := hg.dsubst σ; simp only [Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hg'
        have hfl' := hfl.dsubst σ; rw [Ty.tsubst_dsubst_comm, TSub.inlPSub_dsubst] at hfl'
        have hfr' := hfr.dsubst σ; rw [Ty.tsubst_dsubst_comm, TSub.inrPSub_dsubst] at hfr'
        have hfg' := hfg.dsubst (DSub.lift σ)
        rw [FaceCtx.dshift_dsubst, Ctx.dsubst, ctx_dshift_dsubst, ← Ty.dshift_dsubst,
          Ty.tsubst_dsubst_comm, TSub.gluePSub_dsubst_lift, ← Ty.dshift_dsubst] at hfg'
        have hfg0' := hfg0.dsubst σ
        rw [Tm.dsubst1_dsubst, Tm.tsubst_dsubst_comm, TSub.appVarSub_dsubst,
          Ty.tsubst_dsubst_comm, TSub.appVarSub_dsubst, Ty.tsubst_dsubst_comm, TSub.inlPSub_dsubst] at hfg0'
        have hfg1' := hfg1.dsubst σ
        rw [Tm.dsubst1_dsubst, Tm.tsubst_dsubst_comm, TSub.appVarSub_dsubst,
          Ty.tsubst_dsubst_comm, TSub.appVarSub_dsubst, Ty.tsubst_dsubst_comm, TSub.inrPSub_dsubst] at hfg1'
        exact .pushoutRec_inrP (hA.dsubst σ) (hB.dsubst σ) (hC.dsubst σ) hf' hg'
          (hM.dsubst σ) hfl' hfr' hfg' hfg0' hfg1' (hb.dsubst σ)
    | _, _, _, _, _, _, _, .pushoutRec_glueP r hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1 hc, _, σ => by
        rw [Tm.tsubst1_dsubst, Tm.dsubst1_dsubst, Ty.tsubst1_dsubst]
        have hf' := hf.dsubst σ; simp only [Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hf'
        have hg' := hg.dsubst σ; simp only [Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hg'
        have hfl' := hfl.dsubst σ; rw [Ty.tsubst_dsubst_comm, TSub.inlPSub_dsubst] at hfl'
        have hfr' := hfr.dsubst σ; rw [Ty.tsubst_dsubst_comm, TSub.inrPSub_dsubst] at hfr'
        have hfg' := hfg.dsubst (DSub.lift σ)
        rw [FaceCtx.dshift_dsubst, Ctx.dsubst, ctx_dshift_dsubst, ← Ty.dshift_dsubst,
          Ty.tsubst_dsubst_comm, TSub.gluePSub_dsubst_lift, ← Ty.dshift_dsubst] at hfg'
        have hfg0' := hfg0.dsubst σ
        rw [Tm.dsubst1_dsubst, Tm.tsubst_dsubst_comm, TSub.appVarSub_dsubst,
          Ty.tsubst_dsubst_comm, TSub.appVarSub_dsubst, Ty.tsubst_dsubst_comm, TSub.inlPSub_dsubst] at hfg0'
        have hfg1' := hfg1.dsubst σ
        rw [Tm.dsubst1_dsubst, Tm.tsubst_dsubst_comm, TSub.appVarSub_dsubst,
          Ty.tsubst_dsubst_comm, TSub.appVarSub_dsubst, Ty.tsubst_dsubst_comm, TSub.inrPSub_dsubst] at hfg1'
        exact .pushoutRec_glueP (r.subst σ) (hA.dsubst σ) (hB.dsubst σ) (hC.dsubst σ) hf' hg'
          (hM.dsubst σ) hfl' hfr' hfg' hfg0' hfg1' (hc.dsubst σ)
    | _, _, _, _, _, _, _, .pushoutRec_fhcom hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1 ht ha hcap, _, σ => by
        rw [pushoutRecFhcomReduct_dsubst, Ty.tsubst1_dsubst]
        have hf' := hf.dsubst σ; simp only [Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hf'
        have hg' := hg.dsubst σ; simp only [Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hg'
        have hfl' := hfl.dsubst σ; rw [Ty.tsubst_dsubst_comm, TSub.inlPSub_dsubst] at hfl'
        have hfr' := hfr.dsubst σ; rw [Ty.tsubst_dsubst_comm, TSub.inrPSub_dsubst] at hfr'
        have hfg' := hfg.dsubst (DSub.lift σ)
        rw [FaceCtx.dshift_dsubst, Ctx.dsubst, ctx_dshift_dsubst, ← Ty.dshift_dsubst,
          Ty.tsubst_dsubst_comm, TSub.gluePSub_dsubst_lift, ← Ty.dshift_dsubst] at hfg'
        have hfg0' := hfg0.dsubst σ
        rw [Tm.dsubst1_dsubst, Tm.tsubst_dsubst_comm, TSub.appVarSub_dsubst,
          Ty.tsubst_dsubst_comm, TSub.appVarSub_dsubst, Ty.tsubst_dsubst_comm, TSub.inlPSub_dsubst] at hfg0'
        have hfg1' := hfg1.dsubst σ
        rw [Tm.dsubst1_dsubst, Tm.tsubst_dsubst_comm, TSub.appVarSub_dsubst,
          Ty.tsubst_dsubst_comm, TSub.appVarSub_dsubst, Ty.tsubst_dsubst_comm, TSub.inrPSub_dsubst] at hfg1'
        have ht' := ht.dsubst (DSub.lift σ)
        rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst, Ty.dsubst,
          ← Ty.dshift_dsubst, ← Ty.dshift_dsubst, ← Ty.dshift_dsubst,
          ← Tm.dshift_dsubst, ← Tm.dshift_dsubst] at ht'
        have hcap' := hcap.dsubst σ; rw [Tm.dsubst1_dsubst] at hcap'
        exact .pushoutRec_fhcom (hA.dsubst σ) (hB.dsubst σ) (hC.dsubst σ) hf' hg'
          (hM.dsubst σ) hfl' hfr' hfg' hfg0' hfg1' ht' (ha.dsubst σ) hcap'
    | _, _, _, _, _, _, _, .pushoutRec_cong hA hB hC hf hg hMwf hM hfl hfr hfg hfg0 hfg1 hx, _, σ => by
        rw [Ty.tsubst1_dsubst]
        have hf' := hf.dsubst σ; simp only [Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hf'
        have hg' := hg.dsubst σ; simp only [Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hg'
        have hfl' := hfl.dsubst σ; rw [Ty.tsubst_dsubst_comm, TSub.inlPSub_dsubst] at hfl'
        have hfr' := hfr.dsubst σ; rw [Ty.tsubst_dsubst_comm, TSub.inrPSub_dsubst] at hfr'
        have hfg' := hfg.dsubst (DSub.lift σ)
        rw [FaceCtx.dshift_dsubst, Ctx.dsubst, ctx_dshift_dsubst, ← Ty.dshift_dsubst,
          Ty.tsubst_dsubst_comm, TSub.gluePSub_dsubst_lift, ← Ty.dshift_dsubst] at hfg'
        have hfg0' := hfg0.dsubst σ
        rw [Tm.dsubst1_dsubst, Tm.tsubst_dsubst_comm, TSub.appVarSub_dsubst,
          Ty.tsubst_dsubst_comm, TSub.appVarSub_dsubst, Ty.tsubst_dsubst_comm, TSub.inlPSub_dsubst] at hfg0'
        have hfg1' := hfg1.dsubst σ
        rw [Tm.dsubst1_dsubst, Tm.tsubst_dsubst_comm, TSub.appVarSub_dsubst,
          Ty.tsubst_dsubst_comm, TSub.appVarSub_dsubst, Ty.tsubst_dsubst_comm, TSub.inrPSub_dsubst] at hfg1'
        exact .pushoutRec_cong (hA.dsubst σ) (hB.dsubst σ) (hC.dsubst σ) hf' hg'
          (hMwf.dsubst σ) (hM.dsubst σ) hfl' hfr' hfg' hfg0' hfg1' (hx.dsubst σ)
    | _, _, _, _, _, _, _, .coePushout_refl hrr' hA hB hC hf hg hb, _, σ => by
        simp only [Ty.dsubst, Ty.dsubst1_dsubst, Tm.dsubst1_dsubst]
        have hA' := hA.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA'
        have hB' := hB.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hB'
        have hC' := hC.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hC'
        have hf' := hf.dsubst (DSub.lift σ)
        simp only [FaceCtx.dshift_dsubst, ctx_dshift_dsubst, Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hf'
        have hg' := hg.dsubst (DSub.lift σ)
        simp only [FaceCtx.dshift_dsubst, ctx_dshift_dsubst, Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hg'
        have hb' := hb.dsubst σ; simp only [Ty.dsubst, Ty.dsubst1_dsubst, Tm.dsubst1_dsubst] at hb'
        exact .coePushout_refl (hrr'.dsubst σ) hA' hB' hC' hf' hg' hb'
    | _, _, _, _, _, _, _, .coePushout_inlP hA hB hC hf hg ha, _, σ => by
        simp only [Tm.dsubst, Tm.coe, Cof.cbot, Cof.dsubst, Dim.subst, Ty.dsubst, Ty.dsubst1_dsubst, Tm.dsubst1_dsubst]
        have hA' := hA.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA'
        have hB' := hB.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hB'
        have hC' := hC.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hC'
        have hf' := hf.dsubst (DSub.lift σ)
        simp only [FaceCtx.dshift_dsubst, ctx_dshift_dsubst, Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hf'
        have hg' := hg.dsubst (DSub.lift σ)
        simp only [FaceCtx.dshift_dsubst, ctx_dshift_dsubst, Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hg'
        have ha' := ha.dsubst σ; rw [Ty.dsubst1_dsubst] at ha'
        exact .coePushout_inlP hA' hB' hC' hf' hg' ha'
    | _, _, _, _, _, _, _, .coePushout_inrP hA hB hC hf hg hb, _, σ => by
        simp only [Tm.dsubst, Tm.coe, Cof.cbot, Cof.dsubst, Dim.subst, Ty.dsubst, Ty.dsubst1_dsubst, Tm.dsubst1_dsubst]
        have hA' := hA.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA'
        have hB' := hB.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hB'
        have hC' := hC.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hC'
        have hf' := hf.dsubst (DSub.lift σ)
        simp only [FaceCtx.dshift_dsubst, ctx_dshift_dsubst, Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hf'
        have hg' := hg.dsubst (DSub.lift σ)
        simp only [FaceCtx.dshift_dsubst, ctx_dshift_dsubst, Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hg'
        have hb' := hb.dsubst σ; rw [Ty.dsubst1_dsubst] at hb'
        exact .coePushout_inrP hA' hB' hC' hf' hg' hb'
    | _, _, _, _, _, _, _, .coePushout_glueP hA hB hC hf hg hc, _, σ => by
        rw [coePushoutGlueReduct_dsubst]
        simp only [Tm.dsubst, Ty.dsubst, Ty.dsubst1_dsubst, Tm.dsubst1_dsubst]
        have hA' := hA.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA'
        have hB' := hB.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hB'
        have hC' := hC.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hC'
        have hf' := hf.dsubst (DSub.lift σ)
        simp only [FaceCtx.dshift_dsubst, ctx_dshift_dsubst, Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hf'
        have hg' := hg.dsubst (DSub.lift σ)
        simp only [FaceCtx.dshift_dsubst, ctx_dshift_dsubst, Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hg'
        have hc' := hc.dsubst σ; rw [Ty.dsubst1_dsubst] at hc'
        exact .coePushout_glueP hA' hB' hC' hf' hg' hc'
    | _, _, _, _, _, _, _, .coePushout_fhcom hA hB hC hf hg hv hc hcap, _, σ => by
        rw [coePushoutFhcomReduct_dsubst]
        simp only [Tm.dsubst, Ty.dsubst, Ty.dsubst1_dsubst, Tm.dsubst1_dsubst]
        have hA' := hA.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA'
        have hB' := hB.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hB'
        have hC' := hC.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hC'
        have hf' := hf.dsubst (DSub.lift σ)
        simp only [FaceCtx.dshift_dsubst, ctx_dshift_dsubst, Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hf'
        have hg' := hg.dsubst (DSub.lift σ)
        simp only [FaceCtx.dshift_dsubst, ctx_dshift_dsubst, Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hg'
        have hv' := hv.dsubst (DSub.lift σ)
        rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst, Ty.dsubst,
          ← Ty.dshift_dsubst, ← Ty.dshift_dsubst, ← Ty.dshift_dsubst,
          ← Tm.dshift_dsubst, ← Tm.dshift_dsubst,
          Ty.dsubst1_dsubst, Ty.dsubst1_dsubst, Ty.dsubst1_dsubst,
          Tm.dsubst1_dsubst, Tm.dsubst1_dsubst] at hv'
        have hc' := hc.dsubst σ; simp only [Ty.dsubst, Ty.dsubst1_dsubst, Tm.dsubst1_dsubst] at hc'
        have hcap' := hcap.dsubst σ; simp only [Tm.dsubst1_dsubst, Ty.dsubst, Ty.dsubst1_dsubst] at hcap'
        exact .coePushout_fhcom hA' hB' hC' hf' hg' hv' hc' hcap'
    | _, _, _, _, _, _, _, .coePushout_cong hA hB hC hf hg hr hr' hb, _, σ => by
        simp only [Ty.dsubst, Ty.dsubst1_dsubst, Tm.dsubst1_dsubst]
        have hA' := hA.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA'
        have hB' := hB.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hB'
        have hC' := hC.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hC'
        have hf' := hf.dsubst (DSub.lift σ)
        simp only [FaceCtx.dshift_dsubst, ctx_dshift_dsubst, Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hf'
        have hg' := hg.dsubst (DSub.lift σ)
        simp only [FaceCtx.dshift_dsubst, ctx_dshift_dsubst, Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hg'
        have hb' := hb.dsubst σ; simp only [Ty.dsubst, Ty.dsubst1_dsubst, Tm.dsubst1_dsubst] at hb'
        exact .coePushout_cong hA' hB' hC' hf' hg' (hr.dsubst σ) (hr'.dsubst σ) hb'
    | _, _, _, _, _, _, _, .com_pushout hA hB hC hf hg hu hb hcap, _, σ => by
        rw [comPushoutReduct_dsubst]
        simp only [Tm.dsubst, Ty.dsubst, Ty.dsubst1_dsubst, Tm.dsubst1_dsubst]
        have hA' := hA.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hA'
        have hB' := hB.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hB'
        have hC' := hC.dsubst (DSub.lift σ); rw [FaceCtx.dshift_dsubst, ctx_dshift_dsubst] at hC'
        have hf' := hf.dsubst (DSub.lift σ)
        simp only [FaceCtx.dshift_dsubst, ctx_dshift_dsubst, Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hf'
        have hg' := hg.dsubst (DSub.lift σ)
        simp only [FaceCtx.dshift_dsubst, ctx_dshift_dsubst, Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hg'
        have hu' := hu.dsubst (DSub.lift σ); rw [faceCtx_dshift_dsubst_cons, ctx_dshift_dsubst] at hu'
        have hb' := hb.dsubst σ; simp only [Ty.dsubst, Ty.dsubst1_dsubst, Tm.dsubst1_dsubst] at hb'
        have hcap' := hcap.dsubst σ; simp only [Tm.dsubst1_dsubst, Ty.dsubst, Ty.dsubst1_dsubst] at hcap'
        exact .com_pushout hA' hB' hC' hf' hg' hu' hb' hcap'
    | _, _, _, _, _, _, _, .lift_cPushout ha hb hc hf hg, _, σ => by
        have hf' := hf.dsubst σ; simp only [Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hf'
        have hg' := hg.dsubst σ; simp only [Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hg'
        exact .lift_cPushout (ha.dsubst σ) (hb.dsubst σ) (hc.dsubst σ) hf' hg'
    | _, _, _, _, _, _, _, .cPushout_cong ha hb hc hf hg, _, σ => by
        have hf' := hf.dsubst σ; simp only [Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hf'
        have hg' := hg.dsubst σ; simp only [Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] at hg'
        exact .cPushout_cong (ha.dsubst σ) (hb.dsubst σ) (hc.dsubst σ) hf' hg'
end

theorem CtxWf.dshift {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (h : CtxWf S Φ Γ) :
    CtxWf S Φ.dshift Γ.dshift := h.dsubst DSub.shift

theorem TyWf.dshift {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}
    (h : TyWf S Φ Γ A) : TyWf S Φ.dshift Γ.dshift A.dshift := h.dsubst DSub.shift

theorem HasType.dshift {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n}
    (h : HasType S Φ Γ t A) : HasType S Φ.dshift Γ.dshift t.dshift A.dshift := h.dsubst DSub.shift

theorem TyEq.dshift {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n}
    (h : TyEq S Φ Γ A B) : TyEq S Φ.dshift Γ.dshift A.dshift B.dshift := h.dsubst DSub.shift

theorem TmEq.dshift {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t u : Tm d n} {A : Ty d n}
    (h : TmEq S Φ Γ t u A) : TmEq S Φ.dshift Γ.dshift t.dshift u.dshift A.dshift := h.dsubst DSub.shift

theorem TyWf.dsubst1 {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n}
    (h : TyWf S Φ.dshift Γ.dshift A) (r : Dim d) : TyWf S Φ Γ (A.dsubst1 r) := by
  have h' := h.dsubst (DSub.single r)
  simp only [faceCtx_dsubst1_dshift, Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id] at h'
  exact h'

theorem HasType.dsubst1 {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t : Tm (d + 1) n} {A : Ty (d + 1) n}
    (h : HasType S Φ.dshift Γ.dshift t A) (r : Dim d) : HasType S Φ Γ (t.dsubst1 r) (A.dsubst1 r) := by
  have h' := h.dsubst (DSub.single r)
  simp only [faceCtx_dsubst1_dshift, Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id] at h'
  exact h'

theorem TyEq.dsubst1 {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A A' : Ty (d + 1) n}
    (h : TyEq S Φ.dshift Γ.dshift A A') (r : Dim d) : TyEq S Φ Γ (A.dsubst1 r) (A'.dsubst1 r) := by
  have h' := h.dsubst (DSub.single r)
  simp only [faceCtx_dsubst1_dshift, Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id] at h'
  exact h'

theorem TmEq.dsubst1 {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t u : Tm (d + 1) n} {A : Ty (d + 1) n}
    (h : TmEq S Φ.dshift Γ.dshift t u A) (r : Dim d) :
    TmEq S Φ Γ (t.dsubst1 r) (u.dsubst1 r) (A.dsubst1 r) := by
  have h' := h.dsubst (DSub.single r)
  simp only [faceCtx_dsubst1_dshift, Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id] at h'
  exact h'

private theorem faceCtx_dsubst1_dshift_cons {d : Nat} (r : Dim d) (φ : Cof d) (Φ : FaceCtx d) :
    FaceCtx.dsubst (DSub.single r) (φ.dshift :: Φ.dshift) = φ :: Φ := by
  change (φ.dshift.dsubst1 r) :: (Φ.dshift.dsubst (DSub.single r)) = φ :: Φ
  rw [Cof.dsubst1_dshift, faceCtx_dsubst1_dshift]

theorem HasType.dsubst1_face {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {φ : Cof d} {t : Tm (d + 1) n} {A : Ty (d + 1) n}
    (h : HasType S (φ.dshift :: Φ.dshift) Γ.dshift t A) (r : Dim d) :
    HasType S (φ :: Φ) Γ (t.dsubst1 r) (A.dsubst1 r) := by
  have h' := h.dsubst (DSub.single r)
  simp only [faceCtx_dsubst1_dshift_cons, Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id] at h'
  exact h'

theorem TmEq.dsubst1_face {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {φ : Cof d} {t u : Tm (d + 1) n} {A : Ty (d + 1) n}
    (h : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift t u A) (r : Dim d) :
    TmEq S (φ :: Φ) Γ (t.dsubst1 r) (u.dsubst1 r) (A.dsubst1 r) := by
  have h' := h.dsubst (DSub.single r)
  simp only [faceCtx_dsubst1_dshift_cons, Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id] at h'
  exact h'

end Feijoa.Rules
