import Feijoa.Kernel.Eval.Base

namespace Feijoa.Kernel

open Feijoa.Syntax
open Feijoa.Rules

/-! ## 3. Mutual Subject Reduction & Soundness (`whnfTy_sound`, `whnfTm_sound`) -/

/-- Helper: given a single type step `TyEq S Φ Γ A mid`, compose with an IH call on `mid`. -/
private theorem whnfTy_step {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A mid A' : Ty d n}
    (hstep : TyEq S Φ Γ A mid)
    (ih : TyWf S Φ Γ mid → TyEq S Φ Γ mid A' ∧ TyWf S Φ Γ A') :
    TyEq S Φ Γ A A' ∧ TyWf S Φ Γ A' := by
  have hmid := (hstep.tyWfs hSig).2
  let ⟨heq, hA'⟩ := ih hmid
  exact ⟨hstep.trans heq, hA'⟩

/-- `natCanon` keeps a term's meaning (`natLit_zero`, `natLit_succ`). -/
theorem natCanon_sound {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n}
    (ht : HasType S Φ Γ t .nat) :
    TmEq S Φ Γ t (natCanon t) .nat ∧ HasType S Φ Γ (natCanon t) .nat := by
  have hΓ := ht.ctxWf
  unfold natCanon
  split
  · exact ⟨.natLit_zero hΓ, .zero hΓ⟩
  · rename_i k; exact ⟨.natLit_succ k hΓ, .succ (.natLit k hΓ)⟩
  · exact ⟨.refl ht, ht⟩

/-- With no face holding, composition at `Nat` over a literal cap is that literal (`M10.0n`): by
    induction on `k`, `fhcom_succ` unfolds one `succ` and the tube becomes `abort`. -/
theorem fhcom_nat_natLit_bot {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {r r' : Dim d} {φ : Cof d} (hbot : CofEntails (φ.dshift :: Φ.dshift) .cbot) :
    ∀ (k : Nat) {u : Tm (d + 1) n} {b : Tm d n},
      HasType S (φ.dshift :: Φ.dshift) Γ.dshift u .nat → HasType S Φ Γ b .nat →
      TmEq S Φ Γ b (.natLit k) .nat → TmEq S (φ :: Φ) Γ (u.dsubst1 r) b .nat →
      TmEq S Φ Γ (.fhcom .nat r r' φ u b) (.natLit k) .nat
  | 0, _, _, hu, hb, hbEq, _ => by
      have hΓ := hb.ctxWf
      have huEq : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift _ .zero .nat := .absurd hbot hu (.zero hu.ctxWf)
      exact (TmEq.fhcom_zero hu hb huEq (hbEq.trans (.natLit_zero hΓ))).trans (TmEq.natLit_zero hΓ).sym
  | k + 1, _, _, hu, hb, hbEq, hcap => by
      have hΓ := hb.ctxWf
      have hbot0 := cofEntails_bot_down hbot
      have hab : HasType S (φ.dshift :: Φ.dshift) Γ.dshift .abort .nat := .abort hbot (.nat hu.ctxWf)
      have huEq : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift _ (.succ .abort) .nat := .absurd hbot hu (.succ hab)
      have hk : HasType S Φ Γ (.natLit k) .nat := .natLit k hΓ
      have hab0 : HasType S (φ :: Φ) Γ (Tm.abort.dsubst1 r) .nat := .abort hbot0 (.nat (hΓ.faceCons _))
      have hcap0 : TmEq S (φ :: Φ) Γ (Tm.abort.dsubst1 r) (.natLit k) .nat :=
        .absurd hbot0 hab0 (hk.faceCons _)
      have hstep : TmEq S Φ Γ (.fhcom .nat r r' φ _ _) (.succ (.fhcom .nat r r' φ .abort (.natLit k))) .nat :=
        .fhcom_succ hu hab huEq hb hk (hbEq.trans (.natLit_succ k hΓ)) hcap hcap0
      have ih := fhcom_nat_natLit_bot (r' := r') hbot k hab hk (.refl hk) hcap0
      exact hstep.trans ((TmEq.succ_cong ih).trans (TmEq.natLit_succ k hΓ).sym)

/-- Helper: given a single step `TmEq S Φ Γ t mid T`, compose with an IH call on `mid`. -/
private theorem whnf_step {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t mid t' : Tm d n} {T : Ty d n}
    (hstep : TmEq S Φ Γ t mid T)
    (ih : HasType S Φ Γ mid T → TmEq S Φ Γ mid t' T ∧ HasType S Φ Γ t' T) :
    TmEq S Φ Γ t t' T ∧ HasType S Φ Γ t' T := by
  have hmid := (hstep.hasTypes hSig).2
  let ⟨heq, ht'⟩ := ih hmid
  exact ⟨hstep.trans heq, ht'⟩

private theorem com_sum_inl_bot_step {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A0 B0 : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d} {u : Tm (d + 1) n} {b b0 : Tm d n} {T : Ty d n}
    (hA0 : TyWf S Φ.dshift Γ.dshift A0) (hB0 : TyWf S Φ.dshift Γ.dshift B0)
    (hu : HasType S (φ.dshift :: Φ.dshift) Γ.dshift u (.sum A0 B0))
    (hb : HasType S Φ Γ b (.sum (A0.dsubst1 r) (B0.dsubst1 r)))
    (hbEq : TmEq S Φ Γ b (.inl b0) (.sum (A0.dsubst1 r) (B0.dsubst1 r)))
    (hb' : HasType S Φ Γ (.inl b0) (.sum (A0.dsubst1 r) (B0.dsubst1 r)))
    (hcap : TmEq S (φ :: Φ) Γ (u.dsubst1 r) b (.sum (A0.dsubst1 r) (B0.dsubst1 r)))
    (hbot' : CofEntails (φ.dshift :: Φ.dshift) .cbot)
    (hTyEq : TyEq S Φ Γ (.sum (A0.dsubst1 r') (B0.dsubst1 r')) T) :
    TmEq S Φ Γ (.com (.sum A0 B0) r r' φ u b) (.inl (.com A0 r r' φ .abort b0)) T := by
  obtain ⟨_, _, _, _, hb0_raw, hSumB⟩ := hb'.inv_inl hSig
  have hb0 : HasType S Φ Γ b0 (A0.dsubst1 r) := .conv hb0_raw (hSumB.sum_inj hSig).1
  have hbot : CofEntails (φ :: Φ) .cbot := cofEntails_bot_down hbot'
  have hab : HasType S (φ.dshift :: Φ.dshift) Γ.dshift .abort A0 := .abort hbot' (hA0.faceCons _)
  have huEq : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift u (.inl .abort) (.sum A0 B0) :=
    .absurd hbot' hu (.inl (hA0.faceCons _) (hB0.faceCons _) hab)
  have hcap0 : TmEq S (φ :: Φ) Γ (Tm.abort.dsubst1 r) b0 (A0.dsubst1 r) :=
    .absurd hbot (.abort hbot ((hA0.dsubst1 r).faceCons _)) (hb0.faceCons _)
  exact .conv (.com_sum_inl hA0 hB0 hu hab huEq hb hb0 hbEq hcap hcap0) hTyEq

private theorem com_sum_inl_step {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A0 B0 : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d} {u u0 : Tm (d + 1) n} {b b0 : Tm d n} {T : Ty d n}
    (hA0 : TyWf S Φ.dshift Γ.dshift A0) (hB0 : TyWf S Φ.dshift Γ.dshift B0)
    (hu : HasType S (φ.dshift :: Φ.dshift) Γ.dshift u (.sum A0 B0))
    (huEq : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift u (.inl u0) (.sum A0 B0))
    (hu' : HasType S (φ.dshift :: Φ.dshift) Γ.dshift (.inl u0) (.sum A0 B0))
    (hb : HasType S Φ Γ b (.sum (A0.dsubst1 r) (B0.dsubst1 r)))
    (hbEq : TmEq S Φ Γ b (.inl b0) (.sum (A0.dsubst1 r) (B0.dsubst1 r)))
    (hb' : HasType S Φ Γ (.inl b0) (.sum (A0.dsubst1 r) (B0.dsubst1 r)))
    (hcap : TmEq S (φ :: Φ) Γ (u.dsubst1 r) b (.sum (A0.dsubst1 r) (B0.dsubst1 r)))
    (hTyEq : TyEq S Φ Γ (.sum (A0.dsubst1 r') (B0.dsubst1 r')) T) :
    TmEq S Φ Γ (.com (.sum A0 B0) r r' φ u b) (.inl (.com A0 r r' φ u0 b0)) T := by
  obtain ⟨_, _, _, _, hb0_raw, hSumB⟩ := hb'.inv_inl hSig
  have hb0 : HasType S Φ Γ b0 (A0.dsubst1 r) := .conv hb0_raw (hSumB.sum_inj hSig).1
  obtain ⟨_, _, _, _, hu0_raw, hSumU⟩ := hu'.inv_inl hSig
  have hu0 : HasType S (φ.dshift :: Φ.dshift) Γ.dshift u0 A0 := .conv hu0_raw (hSumU.sum_inj hSig).1
  have hcapInl : TmEq S (φ :: Φ) Γ (.inl (u0.dsubst1 r)) (.inl b0) (.sum (A0.dsubst1 r) (B0.dsubst1 r)) :=
    (huEq.dsubst1_face r).sym.trans (hcap.trans (hbEq.faceCons φ))
  have hcap0 := TmEq.inl_inj hSig hcapInl
  exact .conv (.com_sum_inl hA0 hB0 hu hu0 huEq hb hb0 hbEq hcap hcap0) hTyEq

private theorem com_sum_inr_bot_step {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A0 B0 : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d} {u : Tm (d + 1) n} {b b0 : Tm d n} {T : Ty d n}
    (hA0 : TyWf S Φ.dshift Γ.dshift A0) (hB0 : TyWf S Φ.dshift Γ.dshift B0)
    (hu : HasType S (φ.dshift :: Φ.dshift) Γ.dshift u (.sum A0 B0))
    (hb : HasType S Φ Γ b (.sum (A0.dsubst1 r) (B0.dsubst1 r)))
    (hbEq : TmEq S Φ Γ b (.inr b0) (.sum (A0.dsubst1 r) (B0.dsubst1 r)))
    (hb' : HasType S Φ Γ (.inr b0) (.sum (A0.dsubst1 r) (B0.dsubst1 r)))
    (hcap : TmEq S (φ :: Φ) Γ (u.dsubst1 r) b (.sum (A0.dsubst1 r) (B0.dsubst1 r)))
    (hbot' : CofEntails (φ.dshift :: Φ.dshift) .cbot)
    (hTyEq : TyEq S Φ Γ (.sum (A0.dsubst1 r') (B0.dsubst1 r')) T) :
    TmEq S Φ Γ (.com (.sum A0 B0) r r' φ u b) (.inr (.com B0 r r' φ .abort b0)) T := by
  obtain ⟨_, _, _, _, hb0_raw, hSumB⟩ := hb'.inv_inr hSig
  have hb0 : HasType S Φ Γ b0 (B0.dsubst1 r) := .conv hb0_raw (hSumB.sum_inj hSig).2
  have hbot : CofEntails (φ :: Φ) .cbot := cofEntails_bot_down hbot'
  have hab : HasType S (φ.dshift :: Φ.dshift) Γ.dshift .abort B0 := .abort hbot' (hB0.faceCons _)
  have huEq : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift u (.inr .abort) (.sum A0 B0) :=
    .absurd hbot' hu (.inr (hA0.faceCons _) (hB0.faceCons _) hab)
  have hcap0 : TmEq S (φ :: Φ) Γ (Tm.abort.dsubst1 r) b0 (B0.dsubst1 r) :=
    .absurd hbot (.abort hbot ((hB0.dsubst1 r).faceCons _)) (hb0.faceCons _)
  exact .conv (.com_sum_inr hA0 hB0 hu hab huEq hb hb0 hbEq hcap hcap0) hTyEq

private theorem com_sum_inr_step {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A0 B0 : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d} {u u0 : Tm (d + 1) n} {b b0 : Tm d n} {T : Ty d n}
    (hA0 : TyWf S Φ.dshift Γ.dshift A0) (hB0 : TyWf S Φ.dshift Γ.dshift B0)
    (hu : HasType S (φ.dshift :: Φ.dshift) Γ.dshift u (.sum A0 B0))
    (huEq : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift u (.inr u0) (.sum A0 B0))
    (hu' : HasType S (φ.dshift :: Φ.dshift) Γ.dshift (.inr u0) (.sum A0 B0))
    (hb : HasType S Φ Γ b (.sum (A0.dsubst1 r) (B0.dsubst1 r)))
    (hbEq : TmEq S Φ Γ b (.inr b0) (.sum (A0.dsubst1 r) (B0.dsubst1 r)))
    (hb' : HasType S Φ Γ (.inr b0) (.sum (A0.dsubst1 r) (B0.dsubst1 r)))
    (hcap : TmEq S (φ :: Φ) Γ (u.dsubst1 r) b (.sum (A0.dsubst1 r) (B0.dsubst1 r)))
    (hTyEq : TyEq S Φ Γ (.sum (A0.dsubst1 r') (B0.dsubst1 r')) T) :
    TmEq S Φ Γ (.com (.sum A0 B0) r r' φ u b) (.inr (.com B0 r r' φ u0 b0)) T := by
  obtain ⟨_, _, _, _, hb0_raw, hSumB⟩ := hb'.inv_inr hSig
  have hb0 : HasType S Φ Γ b0 (B0.dsubst1 r) := .conv hb0_raw (hSumB.sum_inj hSig).2
  obtain ⟨_, _, _, _, hu0_raw, hSumU⟩ := hu'.inv_inr hSig
  have hu0 : HasType S (φ.dshift :: Φ.dshift) Γ.dshift u0 B0 := .conv hu0_raw (hSumU.sum_inj hSig).2
  have hcapInr : TmEq S (φ :: Φ) Γ (.inr (u0.dsubst1 r)) (.inr b0) (.sum (A0.dsubst1 r) (B0.dsubst1 r)) :=
    (huEq.dsubst1_face r).sym.trans (hcap.trans (hbEq.faceCons φ))
  have hcap0 := TmEq.inr_inj hSig hcapInr
  exact .conv (.com_sum_inr hA0 hB0 hu hu0 huEq hb hb0 hbEq hcap hcap0) hTyEq

private theorem com_sum_fhcom_step {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A0 B0 : Ty (d + 1) n} {A' B' : Ty d n} {r r' : Dim d} {φ : Cof d} {u : Tm (d + 1) n} {b : Tm d n} {T : Ty d n}
    (hdown : tyDown0 (.sum A0 B0) = some (.sum A' B'))
    (hA : TyWf S Φ.dshift Γ.dshift (.sum A0 B0))
    (hu : HasType S (φ.dshift :: Φ.dshift) Γ.dshift u (.sum A0 B0))
    (hb : HasType S Φ Γ b ((Ty.sum A0 B0).dsubst1 r))
    (hcap : TmEq S (φ :: Φ) Γ (u.dsubst1 r) b ((Ty.sum A0 B0).dsubst1 r))
    (hTyEq : TyEq S Φ Γ ((Ty.sum A0 B0).dsubst1 r') T) :
    TmEq S Φ Γ (.com (.sum A0 B0) r r' φ u b) (.fhcom (.sum A' B') r r' φ u b) T := by
  have heq : (Ty.sum A' B').dshift = .sum A0 B0 := dshift_tyDown0 hdown
  rw [← heq] at hA hu hb hcap hTyEq ⊢
  rw [Ty.dsubst1_dshift] at hb hcap hTyEq
  have hA' : TyWf S Φ Γ (.sum A' B') := by
    have h := hA.dsubst1 .zero; rw [Ty.dsubst1_dshift] at h; exact h
  exact .conv (.com_fhcom rfl hA' hu hb hcap) hTyEq

private theorem fhcom_inl_bot_step {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A0 B0 : Ty d n} {r r' : Dim d} {φ : Cof d} {u : Tm (d + 1) n} {b b0 : Tm d n} {T : Ty d n}
    (hA0 : TyWf S Φ Γ A0) (hB0 : TyWf S Φ Γ B0)
    (hu : HasType S (φ.dshift :: Φ.dshift) Γ.dshift u (Ty.sum A0 B0).dshift)
    (hb : HasType S Φ Γ b (.sum A0 B0))
    (hbEq : TmEq S Φ Γ b (.inl b0) (.sum A0 B0))
    (hb' : HasType S Φ Γ (.inl b0) (.sum A0 B0))
    (hcap : TmEq S (φ :: Φ) Γ (u.dsubst1 r) b (.sum A0 B0))
    (hbot' : CofEntails (φ.dshift :: Φ.dshift) .cbot)
    (hTyEq : TyEq S Φ Γ (.sum A0 B0) T) :
    TmEq S Φ Γ (.fhcom (.sum A0 B0) r r' φ u b) (.inl (.com A0.dshift r r' φ .abort b0)) T := by
  obtain ⟨_, _, _, _, hb0_raw, hSumB⟩ := hb'.inv_inl hSig
  have hb0 : HasType S Φ Γ b0 A0 := .conv hb0_raw (hSumB.sum_inj hSig).1
  have hbot : CofEntails (φ :: Φ) .cbot := cofEntails_bot_down hbot'
  have hab : HasType S (φ.dshift :: Φ.dshift) Γ.dshift .abort A0.dshift := .abort hbot' (hA0.dshift.faceCons _)
  have huEq : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift u (.inl .abort) (Ty.sum A0 B0).dshift :=
    .absurd hbot' hu (.inl (hA0.dshift.faceCons _) (hB0.dshift.faceCons _) hab)
  have hcap0 : TmEq S (φ :: Φ) Γ (Tm.abort.dsubst1 r) b0 A0 :=
    .absurd hbot (.abort hbot (hA0.faceCons _)) (hb0.faceCons _)
  exact .conv (.fhcom_inl hA0 hB0 hu hab huEq hb hb0 hbEq hcap hcap0) hTyEq

private theorem fhcom_inl_step {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A0 B0 : Ty d n} {r r' : Dim d} {φ : Cof d} {u u0 : Tm (d + 1) n} {b b0 : Tm d n} {T : Ty d n}
    (hA0 : TyWf S Φ Γ A0) (hB0 : TyWf S Φ Γ B0)
    (hu : HasType S (φ.dshift :: Φ.dshift) Γ.dshift u (Ty.sum A0 B0).dshift)
    (huEq : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift u (.inl u0) (Ty.sum A0 B0).dshift)
    (hu' : HasType S (φ.dshift :: Φ.dshift) Γ.dshift (.inl u0) (Ty.sum A0 B0).dshift)
    (hb : HasType S Φ Γ b (.sum A0 B0))
    (hbEq : TmEq S Φ Γ b (.inl b0) (.sum A0 B0))
    (hb' : HasType S Φ Γ (.inl b0) (.sum A0 B0))
    (hcap : TmEq S (φ :: Φ) Γ (u.dsubst1 r) b (.sum A0 B0))
    (hTyEq : TyEq S Φ Γ (.sum A0 B0) T) :
    TmEq S Φ Γ (.fhcom (.sum A0 B0) r r' φ u b) (.inl (.com A0.dshift r r' φ u0 b0)) T := by
  obtain ⟨_, _, _, _, hb0_raw, hSumB⟩ := hb'.inv_inl hSig
  have hb0 : HasType S Φ Γ b0 A0 := .conv hb0_raw (hSumB.sum_inj hSig).1
  obtain ⟨_, _, _, _, hu0_raw, hSumU⟩ := hu'.inv_inl hSig
  have hu0 : HasType S (φ.dshift :: Φ.dshift) Γ.dshift u0 A0.dshift := .conv hu0_raw (hSumU.sum_inj hSig).1
  have huEqR := huEq.dsubst1_face r
  rw [Ty.dsubst1_dshift] at huEqR
  have hcapInl : TmEq S (φ :: Φ) Γ (.inl (u0.dsubst1 r)) (.inl b0) (.sum A0 B0) :=
    huEqR.sym.trans (hcap.trans (hbEq.faceCons φ))
  have hcap0 := TmEq.inl_inj hSig hcapInl
  exact .conv (.fhcom_inl hA0 hB0 hu hu0 huEq hb hb0 hbEq hcap hcap0) hTyEq

private theorem fhcom_inr_bot_step {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A0 B0 : Ty d n} {r r' : Dim d} {φ : Cof d} {u : Tm (d + 1) n} {b b0 : Tm d n} {T : Ty d n}
    (hA0 : TyWf S Φ Γ A0) (hB0 : TyWf S Φ Γ B0)
    (hu : HasType S (φ.dshift :: Φ.dshift) Γ.dshift u (Ty.sum A0 B0).dshift)
    (hb : HasType S Φ Γ b (.sum A0 B0))
    (hbEq : TmEq S Φ Γ b (.inr b0) (.sum A0 B0))
    (hb' : HasType S Φ Γ (.inr b0) (.sum A0 B0))
    (hcap : TmEq S (φ :: Φ) Γ (u.dsubst1 r) b (.sum A0 B0))
    (hbot' : CofEntails (φ.dshift :: Φ.dshift) .cbot)
    (hTyEq : TyEq S Φ Γ (.sum A0 B0) T) :
    TmEq S Φ Γ (.fhcom (.sum A0 B0) r r' φ u b) (.inr (.com B0.dshift r r' φ .abort b0)) T := by
  obtain ⟨_, _, _, _, hb0_raw, hSumB⟩ := hb'.inv_inr hSig
  have hb0 : HasType S Φ Γ b0 B0 := .conv hb0_raw (hSumB.sum_inj hSig).2
  have hbot : CofEntails (φ :: Φ) .cbot := cofEntails_bot_down hbot'
  have hab : HasType S (φ.dshift :: Φ.dshift) Γ.dshift .abort B0.dshift := .abort hbot' (hB0.dshift.faceCons _)
  have huEq : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift u (.inr .abort) (Ty.sum A0 B0).dshift :=
    .absurd hbot' hu (.inr (hA0.dshift.faceCons _) (hB0.dshift.faceCons _) hab)
  have hcap0 : TmEq S (φ :: Φ) Γ (Tm.abort.dsubst1 r) b0 B0 :=
    .absurd hbot (.abort hbot (hB0.faceCons _)) (hb0.faceCons _)
  exact .conv (.fhcom_inr hA0 hB0 hu hab huEq hb hb0 hbEq hcap hcap0) hTyEq

private theorem fhcom_inr_step {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A0 B0 : Ty d n} {r r' : Dim d} {φ : Cof d} {u u0 : Tm (d + 1) n} {b b0 : Tm d n} {T : Ty d n}
    (hA0 : TyWf S Φ Γ A0) (hB0 : TyWf S Φ Γ B0)
    (hu : HasType S (φ.dshift :: Φ.dshift) Γ.dshift u (Ty.sum A0 B0).dshift)
    (huEq : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift u (.inr u0) (Ty.sum A0 B0).dshift)
    (hu' : HasType S (φ.dshift :: Φ.dshift) Γ.dshift (.inr u0) (Ty.sum A0 B0).dshift)
    (hb : HasType S Φ Γ b (.sum A0 B0))
    (hbEq : TmEq S Φ Γ b (.inr b0) (.sum A0 B0))
    (hb' : HasType S Φ Γ (.inr b0) (.sum A0 B0))
    (hcap : TmEq S (φ :: Φ) Γ (u.dsubst1 r) b (.sum A0 B0))
    (hTyEq : TyEq S Φ Γ (.sum A0 B0) T) :
    TmEq S Φ Γ (.fhcom (.sum A0 B0) r r' φ u b) (.inr (.com B0.dshift r r' φ u0 b0)) T := by
  obtain ⟨_, _, _, _, hb0_raw, hSumB⟩ := hb'.inv_inr hSig
  have hb0 : HasType S Φ Γ b0 B0 := .conv hb0_raw (hSumB.sum_inj hSig).2
  obtain ⟨_, _, _, _, hu0_raw, hSumU⟩ := hu'.inv_inr hSig
  have hu0 : HasType S (φ.dshift :: Φ.dshift) Γ.dshift u0 B0.dshift := .conv hu0_raw (hSumU.sum_inj hSig).2
  have huEqR := huEq.dsubst1_face r
  rw [Ty.dsubst1_dshift] at huEqR
  have hcapInr : TmEq S (φ :: Φ) Γ (.inr (u0.dsubst1 r)) (.inr b0) (.sum A0 B0) :=
    huEqR.sym.trans (hcap.trans (hbEq.faceCons φ))
  have hcap0 := TmEq.inr_inj hSig hcapInr
  exact .conv (.fhcom_inr hA0 hB0 hu hu0 huEq hb hb0 hbEq hcap hcap0) hTyEq

private theorem com_list_cons_bot_step {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A0 : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d} {u : Tm (d + 1) n} {b bh bt : Tm d n} {T : Ty d n}
    (hA0 : TyWf S Φ.dshift Γ.dshift A0)
    (hu : HasType S (φ.dshift :: Φ.dshift) Γ.dshift u (.list A0))
    (hb : HasType S Φ Γ b (.list (A0.dsubst1 r)))
    (hbEq : TmEq S Φ Γ b (.cons bh bt) (.list (A0.dsubst1 r)))
    (hb' : HasType S Φ Γ (.cons bh bt) (.list (A0.dsubst1 r)))
    (hcap : TmEq S (φ :: Φ) Γ (u.dsubst1 r) b (.list (A0.dsubst1 r)))
    (hbot' : CofEntails (φ.dshift :: Φ.dshift) .cbot)
    (hTyEq : TyEq S Φ Γ (.list (A0.dsubst1 r')) T) :
    TmEq S Φ Γ (.com (.list A0) r r' φ u b)
      (.cons (.com A0 r r' φ .abort bh) (.com (.list A0) r r' φ .abort bt)) T := by
  obtain ⟨_, _, hbh_raw, hbt_raw, hListB⟩ := hb'.inv_cons hSig
  have hbh : HasType S Φ Γ bh (A0.dsubst1 r) := .conv hbh_raw hListB.list_inj
  have hbt : HasType S Φ Γ bt (.list (A0.dsubst1 r)) := .conv hbt_raw hListB
  have hbot : CofEntails (φ :: Φ) .cbot := cofEntails_bot_down hbot'
  have habh : HasType S (φ.dshift :: Φ.dshift) Γ.dshift .abort A0 := .abort hbot' (hA0.faceCons _)
  have habt : HasType S (φ.dshift :: Φ.dshift) Γ.dshift .abort (.list A0) := .abort hbot' (.list (hA0.faceCons _))
  have huEq : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift u (.cons .abort .abort) (.list A0) :=
    .absurd hbot' hu (.cons habh habt)
  have hcaph : TmEq S (φ :: Φ) Γ (Tm.abort.dsubst1 r) bh (A0.dsubst1 r) :=
    .absurd hbot (.abort hbot ((hA0.dsubst1 r).faceCons _)) (hbh.faceCons _)
  have hcapt : TmEq S (φ :: Φ) Γ (Tm.abort.dsubst1 r) bt (.list (A0.dsubst1 r)) :=
    .absurd hbot (.abort hbot (.list ((hA0.dsubst1 r).faceCons _))) (hbt.faceCons _)
  exact .conv (.com_list_cons hA0 hu habh habt huEq hb hbh hbt hbEq hcap hcaph hcapt) hTyEq

private theorem com_list_cons_step {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A0 : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d} {u uh ut : Tm (d + 1) n} {b bh bt : Tm d n} {T : Ty d n}
    (hA0 : TyWf S Φ.dshift Γ.dshift A0)
    (hu : HasType S (φ.dshift :: Φ.dshift) Γ.dshift u (.list A0))
    (huEq : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift u (.cons uh ut) (.list A0))
    (hu' : HasType S (φ.dshift :: Φ.dshift) Γ.dshift (.cons uh ut) (.list A0))
    (hb : HasType S Φ Γ b (.list (A0.dsubst1 r)))
    (hbEq : TmEq S Φ Γ b (.cons bh bt) (.list (A0.dsubst1 r)))
    (hb' : HasType S Φ Γ (.cons bh bt) (.list (A0.dsubst1 r)))
    (hcap : TmEq S (φ :: Φ) Γ (u.dsubst1 r) b (.list (A0.dsubst1 r)))
    (hTyEq : TyEq S Φ Γ (.list (A0.dsubst1 r')) T) :
    TmEq S Φ Γ (.com (.list A0) r r' φ u b)
      (.cons (.com A0 r r' φ uh bh) (.com (.list A0) r r' φ ut bt)) T := by
  obtain ⟨_, _, hbh_raw, hbt_raw, hListB⟩ := hb'.inv_cons hSig
  have hbh : HasType S Φ Γ bh (A0.dsubst1 r) := .conv hbh_raw hListB.list_inj
  have hbt : HasType S Φ Γ bt (.list (A0.dsubst1 r)) := .conv hbt_raw hListB
  obtain ⟨_, _, huh_raw, hut_raw, hListU⟩ := hu'.inv_cons hSig
  have huh : HasType S (φ.dshift :: Φ.dshift) Γ.dshift uh A0 := .conv huh_raw hListU.list_inj
  have hut : HasType S (φ.dshift :: Φ.dshift) Γ.dshift ut (.list A0) := .conv hut_raw hListU
  have hcapCons : TmEq S (φ :: Φ) Γ (.cons (uh.dsubst1 r) (ut.dsubst1 r)) (.cons bh bt) (.list (A0.dsubst1 r)) :=
    (huEq.dsubst1_face r).sym.trans (hcap.trans (hbEq.faceCons φ))
  have hcaph := TmEq.cons_inj_head hSig hcapCons
  have hcapt := TmEq.cons_inj_tail hSig hcapCons
  exact .conv (.com_list_cons hA0 hu huh hut huEq hb hbh hbt hbEq hcap hcaph hcapt) hTyEq

private theorem com_list_fhcom_step {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A0 : Ty (d + 1) n} {A' : Ty d n} {r r' : Dim d} {φ : Cof d} {u : Tm (d + 1) n} {b : Tm d n} {T : Ty d n}
    (hdown : tyDown0 (.list A0) = some (.list A'))
    (hA : TyWf S Φ.dshift Γ.dshift (.list A0))
    (hu : HasType S (φ.dshift :: Φ.dshift) Γ.dshift u (.list A0))
    (hb : HasType S Φ Γ b ((Ty.list A0).dsubst1 r))
    (hcap : TmEq S (φ :: Φ) Γ (u.dsubst1 r) b ((Ty.list A0).dsubst1 r))
    (hTyEq : TyEq S Φ Γ ((Ty.list A0).dsubst1 r') T) :
    TmEq S Φ Γ (.com (.list A0) r r' φ u b) (.fhcom (.list A') r r' φ u b) T := by
  have heq : (Ty.list A').dshift = .list A0 := dshift_tyDown0 hdown
  rw [← heq] at hA hu hb hcap hTyEq ⊢
  rw [Ty.dsubst1_dshift] at hb hcap hTyEq
  have hA' : TyWf S Φ Γ (.list A') := by
    have h := hA.dsubst1 .zero; rw [Ty.dsubst1_dshift] at h; exact h
  exact .conv (.com_fhcom rfl hA' hu hb hcap) hTyEq

private theorem fhcom_cons_bot_step {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A0 : Ty d n} {r r' : Dim d} {φ : Cof d} {u : Tm (d + 1) n} {b bh bt : Tm d n} {T : Ty d n}
    (hA0 : TyWf S Φ Γ A0)
    (hu : HasType S (φ.dshift :: Φ.dshift) Γ.dshift u (Ty.list A0).dshift)
    (hb : HasType S Φ Γ b (.list A0))
    (hbEq : TmEq S Φ Γ b (.cons bh bt) (.list A0))
    (hb' : HasType S Φ Γ (.cons bh bt) (.list A0))
    (hcap : TmEq S (φ :: Φ) Γ (u.dsubst1 r) b (.list A0))
    (hbot' : CofEntails (φ.dshift :: Φ.dshift) .cbot)
    (hTyEq : TyEq S Φ Γ (.list A0) T) :
    TmEq S Φ Γ (.fhcom (.list A0) r r' φ u b)
      (.cons (.com A0.dshift r r' φ .abort bh) (.fhcom (.list A0) r r' φ .abort bt)) T := by
  obtain ⟨_, _, hbh_raw, hbt_raw, hListB⟩ := hb'.inv_cons hSig
  have hbh : HasType S Φ Γ bh A0 := .conv hbh_raw hListB.list_inj
  have hbt : HasType S Φ Γ bt (.list A0) := .conv hbt_raw hListB
  have hbot : CofEntails (φ :: Φ) .cbot := cofEntails_bot_down hbot'
  have habh : HasType S (φ.dshift :: Φ.dshift) Γ.dshift .abort A0.dshift := .abort hbot' (hA0.dshift.faceCons _)
  have habt : HasType S (φ.dshift :: Φ.dshift) Γ.dshift .abort (Ty.list A0).dshift :=
    .abort hbot' ((TyWf.list hA0).dshift.faceCons _)
  have huEq : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift u (.cons .abort .abort) (Ty.list A0).dshift :=
    .absurd hbot' hu (.cons habh habt)
  have hcaph : TmEq S (φ :: Φ) Γ (Tm.abort.dsubst1 r) bh A0 :=
    .absurd hbot (.abort hbot (hA0.faceCons _)) (hbh.faceCons _)
  have hcapt : TmEq S (φ :: Φ) Γ (Tm.abort.dsubst1 r) bt (.list A0) :=
    .absurd hbot (.abort hbot ((TyWf.list hA0).faceCons _)) (hbt.faceCons _)
  exact .conv (.fhcom_cons hA0 hu habh habt huEq hb hbh hbt hbEq hcap hcaph hcapt) hTyEq

private theorem fhcom_cons_step {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A0 : Ty d n} {r r' : Dim d} {φ : Cof d} {u uh ut : Tm (d + 1) n} {b bh bt : Tm d n} {T : Ty d n}
    (hA0 : TyWf S Φ Γ A0)
    (hu : HasType S (φ.dshift :: Φ.dshift) Γ.dshift u (Ty.list A0).dshift)
    (huEq : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift u (.cons uh ut) (Ty.list A0).dshift)
    (hu' : HasType S (φ.dshift :: Φ.dshift) Γ.dshift (.cons uh ut) (Ty.list A0).dshift)
    (hb : HasType S Φ Γ b (.list A0))
    (hbEq : TmEq S Φ Γ b (.cons bh bt) (.list A0))
    (hb' : HasType S Φ Γ (.cons bh bt) (.list A0))
    (hcap : TmEq S (φ :: Φ) Γ (u.dsubst1 r) b (.list A0))
    (hTyEq : TyEq S Φ Γ (.list A0) T) :
    TmEq S Φ Γ (.fhcom (.list A0) r r' φ u b)
      (.cons (.com A0.dshift r r' φ uh bh) (.fhcom (.list A0) r r' φ ut bt)) T := by
  obtain ⟨_, _, hbh_raw, hbt_raw, hListB⟩ := hb'.inv_cons hSig
  have hbh : HasType S Φ Γ bh A0 := .conv hbh_raw hListB.list_inj
  have hbt : HasType S Φ Γ bt (.list A0) := .conv hbt_raw hListB
  obtain ⟨_, _, huh_raw, hut_raw, hListU⟩ := hu'.inv_cons hSig
  have huh : HasType S (φ.dshift :: Φ.dshift) Γ.dshift uh A0.dshift := .conv huh_raw hListU.list_inj
  have hut : HasType S (φ.dshift :: Φ.dshift) Γ.dshift ut (Ty.list A0).dshift := .conv hut_raw hListU
  have huEqR := huEq.dsubst1_face r
  rw [Ty.dsubst1_dshift] at huEqR
  have hcapCons : TmEq S (φ :: Φ) Γ (.cons (uh.dsubst1 r) (ut.dsubst1 r)) (.cons bh bt) (.list A0) :=
    huEqR.sym.trans (hcap.trans (hbEq.faceCons φ))
  have hcaph := TmEq.cons_inj_head hSig hcapCons
  have hcapt := TmEq.cons_inj_tail hSig hcapCons
  exact .conv (.fhcom_cons hA0 hu huh hut huEq hb hbh hbt hbEq hcap hcaph hcapt) hTyEq

set_option maxHeartbeats 400000 in
mutual
  theorem whnfTy_sound {S : Sig} (hSig : SigWf S) :
      ∀ (fuel : Nat) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A A' : Ty d n},
        TyWf S Φ Γ A →
        whnfTy fuel S Φ Γ A = .ok A' →
        TyEq S Φ Γ A A' ∧ TyWf S Φ Γ A'
    | 0, _, _, _, _, _, _, _, h => nomatch h
    | fuel + 1, d, _, Φ, Γ, A, A', hA, h => by
        cases A with
        | el a =>
            simp only [whnfTy] at h
            obtain ⟨a', ha_ok, h⟩ := CheckOutcome.bind_ok h
            cases hA with
            | el ha =>
                obtain ⟨haEq, ha'⟩ := whnfTm_sound hSig fuel true ha ha_ok
                have hCong : TyEq S Φ Γ (.el a) (.el a') := .el_cong haEq
                cases a' with
                | cEmpty l' =>
                    cases h
                    have hstep := hCong.trans (.el_cEmpty l' ha'.ctxWf)
                    exact ⟨hstep, (hstep.tyWfs hSig).2⟩
                | cUnit l' =>
                    cases h
                    have hstep := hCong.trans (.el_cUnit l' ha'.ctxWf)
                    exact ⟨hstep, (hstep.tyWfs hSig).2⟩
                | cBool l' =>
                    cases h
                    have hstep := hCong.trans (.el_cBool l' ha'.ctxWf)
                    exact ⟨hstep, (hstep.tyWfs hSig).2⟩
                | cNat l' =>
                    cases h
                    have hstep := hCong.trans (.el_cNat l' ha'.ctxWf)
                    exact ⟨hstep, (hstep.tyWfs hSig).2⟩
                | cU l' j =>
                    cases h
                    have hstep := hCong.trans (.el_cU (ha'.inv_cU hSig).1 ha'.ctxWf)
                    exact ⟨hstep, (hstep.tyWfs hSig).2⟩
                | cSum x y =>
                    cases h
                    obtain ⟨_, _, hx, hy, _⟩ := ha'.inv_cSum hSig
                    have hstep := hCong.trans (.el_cSum hx hy)
                    exact ⟨hstep, (hstep.tyWfs hSig).2⟩
                | cPi x y =>
                    cases h
                    obtain ⟨_, _, hx, hy, _⟩ := ha'.inv_cPi hSig
                    have hstep := hCong.trans (.el_cPi hx hy)
                    exact ⟨hstep, (hstep.tyWfs hSig).2⟩
                | cSigma x y =>
                    cases h
                    obtain ⟨_, _, hx, hy, _⟩ := ha'.inv_cSigma hSig
                    have hstep := hCong.trans (.el_cSigma hx hy)
                    exact ⟨hstep, (hstep.tyWfs hSig).2⟩
                | cPathP x x0 x1 =>
                    cases h
                    obtain ⟨_, hx, hx0, hx1, _⟩ := ha'.inv_cPathP hSig
                    have hstep := hCong.trans (.el_cPathP hx hx0 hx1)
                    exact ⟨hstep, (hstep.tyWfs hSig).2⟩
                | cGlue φ t e b =>
                    obtain ⟨_, ht, hb, he, _⟩ := ha'.inv_cGlue hSig
                    exact whnfTy_step hSig (hCong.trans (.el_cGlue ht hb he))
                      (fun hm => whnfTy_sound hSig fuel hm h)
                | cList x =>
                    cases h
                    obtain ⟨_, hx, _⟩ := ha'.inv_cList hSig
                    have hstep := hCong.trans (.el_cList hx)
                    exact ⟨hstep, (hstep.tyWfs hSig).2⟩
                | cS1 l' =>
                    cases h
                    have hstep := hCong.trans (.el_cS1 l' ha'.ctxWf)
                    exact ⟨hstep, (hstep.tyWfs hSig).2⟩
                | cSusp x =>
                    cases h
                    obtain ⟨_, hx, _⟩ := ha'.inv_cSusp hSig
                    have hstep := hCong.trans (.el_cSusp hx)
                    exact ⟨hstep, (hstep.tyWfs hSig).2⟩
                | cTrunc x =>
                    cases h
                    obtain ⟨_, hx, _⟩ := ha'.inv_cTrunc hSig
                    have hstep := hCong.trans (.el_cTrunc hx)
                    exact ⟨hstep, (hstep.tyWfs hSig).2⟩
                | cId x x0 x1 =>
                    cases h
                    obtain ⟨_, hx, hx0, hx1, _⟩ := ha'.inv_cId hSig
                    have hstep := hCong.trans (.el_cId hx hx0 hx1)
                    exact ⟨hstep, (hstep.tyWfs hSig).2⟩
                | lift x =>
                    obtain ⟨_, hx, _⟩ := ha'.inv_lift hSig
                    exact whnfTy_step hSig (hCong.trans (.el_lift hx))
                      (fun hm => whnfTy_sound hSig fuel hm h)
                | _ =>
                    cases h
                    exact ⟨hCong, (hCong.tyWfs hSig).2⟩
        | glue φ T e B =>
            simp only [whnfTy] at h
            cases hA with
            | glue hT hB he =>
                split at h
                · next hφ =>
                    exact whnfTy_step hSig (.glue_face (entailsDec_sound Φ φ hφ) hT hB he)
                      (fun hm => whnfTy_sound hSig fuel hm h)
                · cases h; exact ⟨.refl (.glue hT hB he), .glue hT hB he⟩
        | empty | unit | bool | nat | sum _ _ | pi _ _ | sigma _ _ | pathP _ _ _ | u _ | list _ | s1 | susp _ | trunc _ | id _ _ _ =>
            cases h; exact ⟨.refl hA, hA⟩

  theorem whnfTm_sound {S : Sig} (hSig : SigWf S) :
      ∀ (fuel : Nat) (unfoldConst : Bool) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {t t' : Tm d n} {T : Ty d n},
        HasType S Φ Γ t T →
        whnfTm fuel unfoldConst S Φ Γ t = .ok t' →
        TmEq S Φ Γ t t' T ∧ HasType S Φ Γ t' T
    | 0, _, _, _, _, _, _, _, _, _, h => nomatch h
    | fuel + 1, unfoldConst, d, n, Φ, Γ, t, t', T, ht, h => by
      cases t with
      | const c ls =>
          simp only [whnfTm] at h
          cases unfoldConst with
          | true =>
              simp only [↓reduceIte] at h
              obtain ⟨decl, hc, hlen, hTyEq⟩ := ht.inv_const hSig
              rw [hc] at h
              cases decl with
              | mk A kind u =>
                  cases kind with
                  | defDecl body =>
                      simp only [hlen, ↓reduceIte] at h
                      have hstep : TmEq S Φ Γ (.const c ls) (body.lsubst ls).closedShift T :=
                        .conv (.const_delta ht.ctxWf hc hlen) hTyEq
                      exact whnf_step hSig hstep (fun hm => whnfTm_sound hSig fuel true hm h)
                  | opaqueDecl _ => cases h; exact ⟨.refl ht, ht⟩
                  | axiomDecl => cases h; exact ⟨.refl ht, ht⟩
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h
              cases h; exact ⟨.refl ht, ht⟩
      | ann e A =>
          simp only [whnfTm] at h
          obtain ⟨hA, he, hTyEq⟩ := ht.inv_ann hSig
          have hstep : TmEq S Φ Γ (.ann e A) e T := .conv (.ann_beta hA he) hTyEq
          exact whnf_step hSig hstep (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
      | app f u =>
          simp only [whnfTm] at h
          obtain ⟨f', hf_ok, h⟩ := CheckOutcome.bind_ok h
          obtain ⟨A, B, hf, hu, hTyEq⟩ := ht.inv_app hSig
          obtain ⟨hfEq, hf'⟩ := whnfTm_sound hSig fuel true hf hf_ok
          have hCong : TmEq S Φ Γ (.app f u) (.app f' u) T :=
            .conv (.app_cong hfEq (.refl hu)) hTyEq
          cases f' with
          | lam A' body =>
              obtain ⟨B', hA', hbody, hPiEq⟩ := hf'.inv_lam hSig
              obtain ⟨hA'A, hB'B⟩ := hPiEq.pi_inj hSig
              have hu' : HasType S Φ Γ u A' := .conv hu hA'A.sym
              have hBeta : TmEq S Φ Γ (.app (.lam A' body) u) (body.tsubst1 u) (B'.tsubst1 u) :=
                .pi_beta hA' hbody hu'
              have hBConv : TyEq S Φ Γ (B'.tsubst1 u) T :=
                (hB'B.tsubst1 hu.ctxWf hu').trans hTyEq
              have hstep : TmEq S Φ Γ (.app f u) (body.tsubst1 u) T :=
                hCong.trans (.conv hBeta hBConv)
              exact whnf_step hSig hstep (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          | _ =>
              cases h
              exact ⟨hCong, (hCong.hasTypes hSig).2⟩
      | fst p =>
          simp only [whnfTm] at h
          obtain ⟨p', hp_ok, h⟩ := CheckOutcome.bind_ok h
          obtain ⟨A, B, hp, hTyEq⟩ := ht.inv_fst hSig
          obtain ⟨hpEq, hp'⟩ := whnfTm_sound hSig fuel true hp hp_ok
          have hCong : TmEq S Φ Γ (.fst p) (.fst p') T := .conv (.fst_cong hpEq) hTyEq
          cases p' with
          | pair a b =>
              obtain ⟨A', B', hA', hB', ha, hb, hSigEq⟩ := hp'.inv_pair hSig
              obtain ⟨hA'A, _⟩ := hSigEq.sigma_inj hSig
              have hBeta : TmEq S Φ Γ (.fst (.pair a b)) a T :=
                .conv (.sigma_fst_beta hA' hB' ha hb) (hA'A.trans hTyEq)
              exact whnf_step hSig (hCong.trans hBeta)
                (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          | _ =>
              cases h
              exact ⟨hCong, (hCong.hasTypes hSig).2⟩
      | snd p =>
          simp only [whnfTm] at h
          obtain ⟨p', hp_ok, h⟩ := CheckOutcome.bind_ok h
          obtain ⟨A, B, hp, hTyEq⟩ := ht.inv_snd hSig
          obtain ⟨hpEq, hp'⟩ := whnfTm_sound hSig fuel true hp hp_ok
          have hCong : TmEq S Φ Γ (.snd p) (.snd p') T := .conv (.snd_cong hpEq) hTyEq
          cases p' with
          | pair a b =>
              obtain ⟨A', B', hA', hB', ha, hb, hSigEq⟩ := hp'.inv_pair hSig
              obtain ⟨hA'A, hB'B⟩ := hSigEq.sigma_inj hSig
              have hBeta : TmEq S Φ Γ (.snd (.pair a b)) b (B'.tsubst1 a) :=
                .sigma_snd_beta hA' hB' ha hb
              have hBwf := (hSigEq.tyWfs hSig).2
              have hBwf2 : TyWf S Φ (.snoc Γ A) B := by cases hBwf with | sigma _ hB => exact hB
              have hFstPair : TmEq S Φ Γ (.fst (.pair a b)) a A :=
                .conv (.sigma_fst_beta hA' hB' ha hb) hA'A
              have hFstP : TmEq S Φ Γ (.fst p) a A := (TmEq.fst_cong hpEq).trans hFstPair
              have hBConv1 : TyEq S Φ Γ (B'.tsubst1 a) (B.tsubst1 a) := hB'B.tsubst1 ha.ctxWf ha
              have hBConv2 : TyEq S Φ Γ (B.tsubst1 (.fst p)) (B.tsubst1 a) :=
                TyEq.tsubst1_cong hp.ctxWf hBwf2 (.fst hp) hFstP
              have hBConv : TyEq S Φ Γ (B'.tsubst1 a) T :=
                hBConv1.trans (hBConv2.sym.trans hTyEq)
              exact whnf_step hSig (hCong.trans (.conv hBeta hBConv))
                (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          | _ =>
              cases h
              exact ⟨hCong, (hCong.hasTypes hSig).2⟩
      | papp p r =>
          simp only [whnfTm] at h
          obtain ⟨p', hp_ok, h⟩ := CheckOutcome.bind_ok h
          obtain ⟨A, a0, a1, hp, hTyEq⟩ := ht.inv_papp hSig
          obtain ⟨hpEq, hp'⟩ := whnfTm_sound hSig fuel true hp hp_ok
          have hCong : TmEq S Φ Γ (.papp p r) (.papp p' r) T :=
            .conv (.papp_cong hpEq (.refl r)) hTyEq
          have hA : TyWf S Φ.dshift Γ.dshift A := by
            cases hp'.tyWf hSig with | pathP hA _ _ => exact hA
          have hOther :
              (if entailsDec d Φ (.ceq r .zero) then
                 (synthNeutralTyWith (whnfTy fuel S Φ Γ) S Γ p').bind fun
                   | some Tp =>
                       (decodeIfF3Ty (whnfTy fuel S Φ Γ) Tp).bind fun
                         | .pathP _ a0 _ => whnfTm fuel unfoldConst S Φ Γ a0
                         | _ => .ok (.papp p' r)
                   | none => .ok (.papp p' r)
               else if entailsDec d Φ (.ceq r .one) then
                 (synthNeutralTyWith (whnfTy fuel S Φ Γ) S Γ p').bind fun
                   | some Tp =>
                       (decodeIfF3Ty (whnfTy fuel S Φ Γ) Tp).bind fun
                         | .pathP _ _ a1 => whnfTm fuel unfoldConst S Φ Γ a1
                         | _ => .ok (.papp p' r)
                   | none => .ok (.papp p' r)
               else .ok (.papp p' r)) = .ok t' →
              TmEq S Φ Γ (.papp p r) t' T ∧ HasType S Φ Γ t' T := by
            intro ho
            cases h0 : entailsDec d Φ (.ceq r .zero) with
            | true =>
                simp only [h0, ↓reduceIte] at ho
                have hr0 := entailsDec_sound Φ (.ceq r .zero) h0
                obtain ⟨mTp, hst, ho⟩ := CheckOutcome.bind_ok ho
                cases mTp with
                | none => cases ho; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
                | some Tp =>
                    obtain ⟨Tp', hwh, ho⟩ := CheckOutcome.bind_ok ho
                    have hTpEq := synthNeutralTyWith_sound hSig (fun hA' hw => whnfTy_sound hSig fuel hA' hw) hp' hst
                    obtain ⟨hWhEq, _⟩ := decodeIfF3Ty_sound (fun hA' hw => whnfTy_sound hSig fuel hA' hw) (hTpEq.tyWfs hSig).1 hwh
                    cases Tp' with
                    | pathP A' a0' a1' =>
                        have hPathEq : TyEq S Φ Γ (.pathP A' a0' a1') (.pathP A a0 a1) := hWhEq.sym.trans hTpEq
                        have hp'' : HasType S Φ Γ p' (.pathP A' a0' a1') := .conv hp' hPathEq.sym
                        have hpz : TmEq S Φ Γ (.papp p' r) (.papp p' .zero) (A.dsubst1 r) :=
                          .papp_cong (.refl hp') hr0
                        have hEnd : TmEq S Φ Γ (.papp p' .zero) a0' (A.dsubst1 r) :=
                          .conv (.papp_zero hp'') (((hPathEq.pathP_inj hSig).dsubst1 .zero).trans (hA.dsubst1_cong hr0).sym)
                        exact whnf_step hSig (hCong.trans (.conv (hpz.trans hEnd) hTyEq))
                          (fun hm => whnfTm_sound hSig fuel unfoldConst hm ho)
                    | _ => cases ho; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
            | false =>
                simp only [h0, Bool.false_eq_true, ↓reduceIte] at ho
                cases h1 : entailsDec d Φ (.ceq r .one) with
                | true =>
                    simp only [h1, ↓reduceIte] at ho
                    have hr1 := entailsDec_sound Φ (.ceq r .one) h1
                    obtain ⟨mTp, hst, ho⟩ := CheckOutcome.bind_ok ho
                    cases mTp with
                    | none => cases ho; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
                    | some Tp =>
                        obtain ⟨Tp', hwh, ho⟩ := CheckOutcome.bind_ok ho
                        have hTpEq := synthNeutralTyWith_sound hSig (fun hA' hw => whnfTy_sound hSig fuel hA' hw) hp' hst
                        obtain ⟨hWhEq, _⟩ := decodeIfF3Ty_sound (fun hA' hw => whnfTy_sound hSig fuel hA' hw) (hTpEq.tyWfs hSig).1 hwh
                        cases Tp' with
                        | pathP A' a0' a1' =>
                            have hPathEq : TyEq S Φ Γ (.pathP A' a0' a1') (.pathP A a0 a1) := hWhEq.sym.trans hTpEq
                            have hp'' : HasType S Φ Γ p' (.pathP A' a0' a1') := .conv hp' hPathEq.sym
                            have hpo : TmEq S Φ Γ (.papp p' r) (.papp p' .one) (A.dsubst1 r) :=
                              .papp_cong (.refl hp') hr1
                            have hEnd : TmEq S Φ Γ (.papp p' .one) a1' (A.dsubst1 r) :=
                              .conv (.papp_one hp'') (((hPathEq.pathP_inj hSig).dsubst1 .one).trans (hA.dsubst1_cong hr1).sym)
                            exact whnf_step hSig (hCong.trans (.conv (hpo.trans hEnd) hTyEq))
                              (fun hm => whnfTm_sound hSig fuel unfoldConst hm ho)
                        | _ => cases ho; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
                | false =>
                    simp only [h1, Bool.false_eq_true, ↓reduceIte] at ho
                    cases ho; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
          cases p' with
          | plam body =>
              obtain ⟨A', a0', a1', hA', hbody, h0', h1', hPathEq⟩ := hp'.inv_plam hSig
              have hA'A := hPathEq.pathP_inj hSig
              have hBeta : TmEq S Φ Γ (.papp (.plam body) r) (body.dsubst1 r) T :=
                .conv (.papp_plam r hA' hbody h0' h1') ((hA'A.dsubst1 r).trans hTyEq)
              exact whnf_step hSig (hCong.trans hBeta)
                (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          | _ => exact hOther h
      | emptyRec C s =>
          simp only [whnfTm] at h
          obtain ⟨s', hs_ok, h⟩ := CheckOutcome.bind_ok h
          obtain ⟨hC, hs, hTyEq⟩ := ht.inv_emptyRec hSig
          obtain ⟨hsEq, _⟩ := whnfTm_sound hSig fuel true hs hs_ok
          have hCong : TmEq S Φ Γ (.emptyRec C s) (.emptyRec C s') T :=
            .conv (.emptyRec_cong (.refl hC) hsEq) hTyEq
          cases h; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
      | boolRec C s u0 u1 =>
          simp only [whnfTm] at h
          obtain ⟨s', hs_ok, h⟩ := CheckOutcome.bind_ok h
          obtain ⟨hC, hs, h0, h1, hTyEq⟩ := ht.inv_boolRec hSig
          obtain ⟨hsEq, _⟩ := whnfTm_sound hSig fuel true hs hs_ok
          have hCong : TmEq S Φ Γ (.boolRec C s u0 u1) (.boolRec C s' u0 u1) T :=
            .conv (.boolRec_cong (.refl hC) hsEq (.refl h0) (.refl h1)) hTyEq
          have hCConv : TyEq S Φ Γ (C.tsubst1 s') T :=
            (TyEq.tsubst1_cong hs.ctxWf hC hs hsEq).sym.trans hTyEq
          cases s' with
          | true =>
              have hBeta : TmEq S Φ Γ (.boolRec C .true u0 u1) u0 T :=
                .conv (.boolRec_true hC h0 h1) hCConv
              exact whnf_step hSig (hCong.trans hBeta)
                (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          | false =>
              have hBeta : TmEq S Φ Γ (.boolRec C .false u0 u1) u1 T :=
                .conv (.boolRec_false hC h0 h1) hCConv
              exact whnf_step hSig (hCong.trans hBeta)
                (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          | _ => cases h; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
      | natRec C z step s =>
          simp only [whnfTm] at h
          obtain ⟨s', hs_ok, h⟩ := CheckOutcome.bind_ok h
          obtain ⟨hC, hz, hstep, hs, hTyEq⟩ := ht.inv_natRec hSig
          obtain ⟨hsEq, hs'⟩ := whnfTm_sound hSig fuel true hs hs_ok
          have hCong : TmEq S Φ Γ (.natRec C z step s) (.natRec C z step s') T :=
            .conv (.natRec_cong hC (.refl hC) (.refl hz) (.refl hstep) hsEq) hTyEq
          have hCConv : TyEq S Φ Γ (C.tsubst1 s') T :=
            (TyEq.tsubst1_cong hs.ctxWf hC hs hsEq).sym.trans hTyEq
          cases s' with
          | zero =>
              have hBeta : TmEq S Φ Γ (.natRec C z step .zero) z T :=
                .conv (.natRec_zero hC hz hstep) hCConv
              exact whnf_step hSig (hCong.trans hBeta)
                (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          | succ k =>
              have hk : HasType S Φ Γ k .nat := (hs'.inv_succ hSig).1
              have hBeta : TmEq S Φ Γ (.natRec C z step (.succ k)) (step.tsubst2 k (.natRec C z step k)) T :=
                .conv (.natRec_succ hC hz hstep hk) hCConv
              exact whnf_step hSig (hCong.trans hBeta)
                (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          | natLit k =>
              -- `natLit k` is first rewritten to the constructor it stands for (`natLit_zero`,
              -- `natLit_succ`), under `natRec_cong`; then the β rule applies.
              have hΓ := hs.ctxWf
              cases k with
              | zero =>
                  have hLit : TmEq S Φ Γ (.natRec C z step (.natLit 0)) (.natRec C z step .zero)
                      (C.tsubst1 (.natLit 0)) :=
                    .natRec_cong hC (.refl hC) (.refl hz) (.refl hstep) (.natLit_zero hΓ)
                  have hCz : TyEq S Φ Γ (C.tsubst1 .zero) T :=
                    (TyEq.tsubst1_cong hΓ hC (.natLit 0 hΓ) (.natLit_zero hΓ)).sym.trans hCConv
                  have hBeta : TmEq S Φ Γ (.natRec C z step .zero) z T :=
                    .conv (.natRec_zero hC hz hstep) hCz
                  exact whnf_step hSig (hCong.trans ((TmEq.conv hLit hCConv).trans hBeta))
                    (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
              | succ k =>
                  have hk : HasType S Φ Γ (.natLit k) .nat := .natLit k hΓ
                  have hLit : TmEq S Φ Γ (.natRec C z step (.natLit (k + 1)))
                      (.natRec C z step (.succ (.natLit k))) (C.tsubst1 (.natLit (k + 1))) :=
                    .natRec_cong hC (.refl hC) (.refl hz) (.refl hstep) (.natLit_succ k hΓ)
                  have hCs : TyEq S Φ Γ (C.tsubst1 (.succ (.natLit k))) T :=
                    (TyEq.tsubst1_cong hΓ hC (.natLit (k + 1) hΓ) (.natLit_succ k hΓ)).sym.trans hCConv
                  have hBeta : TmEq S Φ Γ (.natRec C z step (.succ (.natLit k)))
                      (step.tsubst2 (.natLit k) (.natRec C z step (.natLit k))) T :=
                    .conv (.natRec_succ hC hz hstep hk) hCs
                  exact whnf_step hSig (hCong.trans ((TmEq.conv hLit hCConv).trans hBeta))
                    (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          | _ => cases h; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
      | sumRec C u v s =>
          simp only [whnfTm] at h
          obtain ⟨s', hs_ok, h⟩ := CheckOutcome.bind_ok h
          obtain ⟨A, B, hA, hB, hC, hu, hv, hs, hTyEq⟩ := ht.inv_sumRec hSig
          obtain ⟨hsEq, hs'⟩ := whnfTm_sound hSig fuel true hs hs_ok
          have hCong : TmEq S Φ Γ (.sumRec C u v s) (.sumRec C u v s') T :=
            .conv (.sumRec_cong hA hB (.refl hC) (.refl hu) (.refl hv) hsEq) hTyEq
          have hCConv : TyEq S Φ Γ (C.tsubst1 s') T :=
            (TyEq.tsubst1_cong hs.ctxWf hC hs hsEq).sym.trans hTyEq
          cases s' with
          | inl a =>
              obtain ⟨A', B', _, _, ha, hSumEq⟩ := hs'.inv_inl hSig
              have ha' : HasType S Φ Γ a A := .conv ha (hSumEq.sum_inj hSig).1
              have hBeta : TmEq S Φ Γ (.sumRec C u v (.inl a)) (u.tsubst1 a) T :=
                .conv (.sumRec_inl hA hB hC hu hv ha') hCConv
              exact whnf_step hSig (hCong.trans hBeta)
                (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          | inr b =>
              obtain ⟨A', B', _, _, hb, hSumEq⟩ := hs'.inv_inr hSig
              have hb' : HasType S Φ Γ b B := .conv hb (hSumEq.sum_inj hSig).2
              have hBeta : TmEq S Φ Γ (.sumRec C u v (.inr b)) (v.tsubst1 b) T :=
                .conv (.sumRec_inr hA hB hC hu hv hb') hCConv
              exact whnf_step hSig (hCong.trans hBeta)
                (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          | _ => cases h; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
      | listRec C z c xs =>
          simp only [whnfTm] at h
          obtain ⟨xs', hxs_ok, h⟩ := CheckOutcome.bind_ok h
          obtain ⟨A, hA, hC, hz, hc, hxs, hTyEq⟩ := ht.inv_listRec hSig
          obtain ⟨hxsEq, hxs'⟩ := whnfTm_sound hSig fuel true hxs hxs_ok
          have hCong : TmEq S Φ Γ (.listRec C z c xs) (.listRec C z c xs') T :=
            .conv (.listRec_cong hA hC (.refl hC) (.refl hz) (.refl hc) hxsEq) hTyEq
          have hCConv : TyEq S Φ Γ (C.tsubst1 xs') T :=
            (TyEq.tsubst1_cong hxs.ctxWf hC hxs hxsEq).sym.trans hTyEq
          cases xs' with
          | nil =>
              have hBeta : TmEq S Φ Γ (.listRec C z c .nil) z T :=
                .conv (.listRec_nil hA hC hz hc) hCConv
              exact whnf_step hSig (hCong.trans hBeta)
                (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          | cons hd tl =>
              obtain ⟨A', _, hhd, htl, hListEq⟩ := hxs'.inv_cons hSig
              have hhd' : HasType S Φ Γ hd A := .conv hhd hListEq.list_inj
              have htl' : HasType S Φ Γ tl (.list A) := .conv htl hListEq
              have hBeta : TmEq S Φ Γ (.listRec C z c (.cons hd tl))
                  (c.tsubst3 hd tl (.listRec C z c tl)) T :=
                .conv (.listRec_cons hA hC hz hc hhd' htl') hCConv
              exact whnf_step hSig (hCong.trans hBeta)
                (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          | _ => cases h; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
      | loop r =>
          simp only [whnfTm] at h
          have hTyEq := ht.inv_loop hSig
          have hΓ := ht.ctxWf
          split at h
          · next h0 =>
              cases h
              have hstep : TmEq S Φ Γ (.loop r) .base T :=
                .conv ((TmEq.loop_cong hΓ (entailsDec_sound Φ (.ceq r .zero) h0)).trans (.loop_zero hΓ)) hTyEq
              exact ⟨hstep, (hstep.hasTypes hSig).2⟩
          · split at h
            · next h1 =>
                cases h
                have hstep : TmEq S Φ Γ (.loop r) .base T :=
                  .conv ((TmEq.loop_cong hΓ (entailsDec_sound Φ (.ceq r .one) h1)).trans (.loop_one hΓ)) hTyEq
                exact ⟨hstep, (hstep.hasTypes hSig).2⟩
            · cases h; exact ⟨.refl ht, ht⟩
      | s1Rec C b l x =>
          simp only [whnfTm] at h
          obtain ⟨x', hx_ok, h⟩ := CheckOutcome.bind_ok h
          obtain ⟨hC, hb, hl, hl0, hl1, hx, hTyEq⟩ := ht.inv_s1Rec hSig
          obtain ⟨hxEq, hx'⟩ := whnfTm_sound hSig fuel true hx hx_ok
          have hCong : TmEq S Φ Γ (.s1Rec C b l x) (.s1Rec C b l x') T :=
            .conv (.s1Rec_cong hC (.refl hC) (.refl hb) (.refl hl) hl0 hl1 hxEq) hTyEq
          have hCConv : TyEq S Φ Γ (C.tsubst1 x') T :=
            (TyEq.tsubst1_cong hx.ctxWf hC hx hxEq).sym.trans hTyEq
          cases x' with
          | base =>
              have hBeta : TmEq S Φ Γ (.s1Rec C b l .base) b T :=
                .conv (.s1Rec_base hC hb hl hl0 hl1) hCConv
              exact whnf_step hSig (hCong.trans hBeta)
                (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          | loop r =>
              have hBeta : TmEq S Φ Γ (.s1Rec C b l (.loop r)) (l.dsubst1 r) T :=
                .conv (.s1Rec_loop r hC hb hl hl0 hl1) hCConv
              exact whnf_step hSig (hCong.trans hBeta)
                (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          | fhcom A r r' φ u a =>
              cases A with
              | s1 =>
                  obtain ⟨_, _, hu, ha, hcap, _⟩ := hx'.inv_fhcom hSig
                  have hBeta : TmEq S Φ Γ (.s1Rec C b l (.fhcom .s1 r r' φ u a))
                      (s1RecFhcomReduct C b l r r' φ u a) T :=
                    .conv (.s1Rec_fhcom hC hb hl hl0 hl1 hu ha hcap) hCConv
                  exact whnf_step hSig (hCong.trans hBeta)
                    (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
              | _ => cases h; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
          | _ => cases h; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
      | merid a r =>
          simp only [whnfTm] at h
          obtain ⟨A, _, ha, hTyEq⟩ := ht.inv_merid hSig
          split at h
          · next h0 =>
              cases h
              have hstep : TmEq S Φ Γ (.merid a r) .north T :=
                .conv ((TmEq.merid_cong (.refl ha) (entailsDec_sound Φ (.ceq r .zero) h0)).trans (.merid_zero ha)) hTyEq
              exact ⟨hstep, (hstep.hasTypes hSig).2⟩
          · split at h
            · next h1 =>
                cases h
                have hstep : TmEq S Φ Γ (.merid a r) .south T :=
                  .conv ((TmEq.merid_cong (.refl ha) (entailsDec_sound Φ (.ceq r .one) h1)).trans (.merid_one ha)) hTyEq
                exact ⟨hstep, (hstep.hasTypes hSig).2⟩
            · cases h; exact ⟨.refl ht, ht⟩
      | suspRec C nTerm sTerm m x =>
          simp only [whnfTm] at h
          obtain ⟨x', hx_ok, h⟩ := CheckOutcome.bind_ok h
          obtain ⟨A, hA, hC, hn, hs, hm, hm0, hm1, hx, hTyEq⟩ := ht.inv_suspRec hSig
          obtain ⟨hxEq, hx'⟩ := whnfTm_sound hSig fuel true hx hx_ok
          have hCong : TmEq S Φ Γ (.suspRec C nTerm sTerm m x) (.suspRec C nTerm sTerm m x') T :=
            .conv (.suspRec_cong hA hC (.refl hC) (.refl hn) (.refl hs) (.refl hm) hm0 hm1 hxEq) hTyEq
          have hCConv : TyEq S Φ Γ (C.tsubst1 x') T :=
            (TyEq.tsubst1_cong hx.ctxWf hC hx hxEq).sym.trans hTyEq
          cases x' with
          | north =>
              have hBeta : TmEq S Φ Γ (.suspRec C nTerm sTerm m .north) nTerm T :=
                .conv (.suspRec_north hA hC hn hs hm hm0 hm1) hCConv
              exact whnf_step hSig (hCong.trans hBeta)
                (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
          | south =>
              have hBeta : TmEq S Φ Γ (.suspRec C nTerm sTerm m .south) sTerm T :=
                .conv (.suspRec_south hA hC hn hs hm hm0 hm1) hCConv
              exact whnf_step hSig (hCong.trans hBeta)
                (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
          | merid a r =>
              obtain ⟨A0, _, ha0, hSuspEq⟩ := hx'.inv_merid hSig
              have ha : HasType S Φ Γ a A := .conv ha0 (.susp_inj hSuspEq)
              have hBeta : TmEq S Φ Γ (.suspRec C nTerm sTerm m (.merid a r)) ((m.dsubst1 r).tsubst1 a) T :=
                .conv (.suspRec_merid r hA hC hn hs hm hm0 hm1 ha) hCConv
              exact whnf_step hSig (hCong.trans hBeta)
                (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
          | fhcom A_fh r r' φ u a =>
              cases A_fh with
              | susp A0 =>
                  obtain ⟨_, hSuspA0, hu, ha, hcap, hSuspEq⟩ := hx'.inv_fhcom hSig
                  have hA0 := hSuspA0.inv_susp
                  have hA0A : TyEq S Φ Γ A0 A := .susp_inj hSuspEq
                  have hC0 : TyWf S Φ (.snoc Γ (.susp A0)) C := hC.ctxConv1 hSuspA0 hSuspEq
                  have hm_0 : HasType S Φ.dshift (.snoc Γ.dshift A0.dshift) m (C.dshift.tsubst TSub.suspMerid) :=
                    hm.ctxConv1 hA0.dshift hA0A.dshift
                  have hm0_0 : TmEq S Φ (.snoc Γ A0) (m.dsubst1 .zero) nTerm.tshift (C.tsubst1 .north).tshift :=
                    hm0.ctxConv1 hA0 hA0A
                  have hm1_0 : TmEq S Φ (.snoc Γ A0) (m.dsubst1 .one) sTerm.tshift (C.tsubst1 .south).tshift :=
                    hm1.ctxConv1 hA0 hA0A
                  have hBeta : TmEq S Φ Γ (.suspRec C nTerm sTerm m (.fhcom (.susp A0) r r' φ u a))
                      (suspRecFhcomReduct A0 C nTerm sTerm m r r' φ u a) T :=
                    .conv (.suspRec_fhcom hA0 hC0 hn hs hm_0 hm0_0 hm1_0 hu ha hcap) hCConv
                  exact whnf_step hSig (hCong.trans hBeta)
                    (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
              | _ => cases h; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
          | _ => cases h; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
      | coeSusp A r r' b =>
          simp only [whnfTm] at h
          obtain ⟨hA, hb, hTyEq⟩ := ht.inv_coeSusp hSig
          split at h
          · next hrr' =>
              have hstep : TmEq S Φ Γ (.coeSusp A r r' b) b T :=
                .conv (.coeSusp_refl (entailsDec_sound Φ (.ceq r r') hrr') hA hb) hTyEq
              exact whnf_step hSig hstep (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
          · obtain ⟨b', hb_ok, h⟩ := CheckOutcome.bind_ok h
            obtain ⟨hbEq, hb'⟩ := whnfTm_sound hSig fuel true hb hb_ok
            have hCong : TmEq S Φ Γ (.coeSusp A r r' b) (.coeSusp A r r' b') T :=
              .conv (.coeSusp_cong (.refl hA) (.refl r) (.refl r') hbEq) hTyEq
            cases b' with
            | north =>
                cases h
                have hstep := hCong.trans (.conv (.coeSusp_north hA) hTyEq)
                exact ⟨hstep, (hstep.hasTypes hSig).2⟩
            | south =>
                cases h
                have hstep := hCong.trans (.conv (.coeSusp_south hA) hTyEq)
                exact ⟨hstep, (hstep.hasTypes hSig).2⟩
            | merid a s =>
                obtain ⟨A0, _, ha0, hSuspEq⟩ := hb'.inv_merid hSig
                have ha : HasType S Φ Γ a (A.dsubst1 r) := .conv ha0 (.susp_inj hSuspEq)
                have hstep := hCong.trans (.conv (.coeSusp_merid hA ha) hTyEq)
                exact whnf_step hSig hstep (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
            | fhcom A_fh s s' ψ v c =>
                cases A_fh with
                | susp A0 =>
                    obtain ⟨_, _, hv, hc, hcap, hSuspEq⟩ := hb'.inv_fhcom hSig
                    have hv' : HasType S (ψ.dshift :: Φ.dshift) Γ.dshift v (.susp (A.dsubst1 r).dshift) :=
                      .conv hv (hSuspEq.dshift.faceCons _)
                    have hc' : HasType S Φ Γ c (.susp (A.dsubst1 r)) := .conv hc hSuspEq
                    have hcap' : TmEq S (ψ :: Φ) Γ (v.dsubst1 s) c (.susp (A.dsubst1 r)) :=
                      .conv hcap (hSuspEq.faceCons _)
                    have hFhEq : TmEq S Φ Γ (.fhcom (.susp A0) s s' ψ v c)
                        (.fhcom (.susp (A.dsubst1 r)) s s' ψ v c) (.susp (A.dsubst1 r)) :=
                      .conv (.fhcom_cong rfl rfl hSuspEq (.refl s) (.refl s') (CofEq.refl Φ ψ) (.refl hv) (.refl hc) hcap) hSuspEq
                    have hCong2 : TmEq S Φ Γ (.coeSusp A r r' (.fhcom (.susp A0) s s' ψ v c))
                        (.coeSusp A r r' (.fhcom (.susp (A.dsubst1 r)) s s' ψ v c)) T :=
                      .conv (.coeSusp_cong (.refl hA) (.refl r) (.refl r') hFhEq) hTyEq
                    have hBeta : TmEq S Φ Γ (.coeSusp A r r' (.fhcom (.susp (A.dsubst1 r)) s s' ψ v c))
                        (coeSuspFhcomReduct A r r' s s' ψ v c) T :=
                      .conv (.coeSusp_fhcom hA hv' hc' hcap') hTyEq
                    exact whnf_step hSig ((hCong.trans hCong2).trans hBeta)
                      (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
                | _ => cases h; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
            | _ => cases h; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
      | squash x y r =>
          simp only [whnfTm] at h
          obtain ⟨A, _, hx, hy, hTyEq⟩ := ht.inv_squash hSig
          split at h
          · next h0 =>
              have hstep : TmEq S Φ Γ (.squash x y r) x T :=
                .conv ((TmEq.squash_cong (.refl hx) (.refl hy) (entailsDec_sound Φ (.ceq r .zero) h0)).trans (.squash_zero hx hy)) hTyEq
              exact whnf_step hSig hstep (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
          · split at h
            · next h1 =>
                have hstep : TmEq S Φ Γ (.squash x y r) y T :=
                  .conv ((TmEq.squash_cong (.refl hx) (.refl hy) (entailsDec_sound Φ (.ceq r .one) h1)).trans (.squash_one hx hy)) hTyEq
                exact whnf_step hSig hstep (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
            · cases h; exact ⟨.refl ht, ht⟩
      | truncRec C f sq x =>
          simp only [whnfTm] at h
          obtain ⟨x', hx_ok, h⟩ := CheckOutcome.bind_ok h
          obtain ⟨A, hA, hC, hf, hsq, hx, hTyEq⟩ := ht.inv_truncRec hSig
          obtain ⟨hxEq, hx'⟩ := whnfTm_sound hSig fuel true hx hx_ok
          have hCong : TmEq S Φ Γ (.truncRec C f sq x) (.truncRec C f sq x') T :=
            .conv (.truncRec_cong hA hC (.refl hC) (.refl hf) (.refl hsq) hxEq) hTyEq
          have hCConv : TyEq S Φ Γ (C.tsubst1 x') T :=
            (TyEq.tsubst1_cong hx.ctxWf hC hx hxEq).sym.trans hTyEq
          cases x' with
          | inTrunc a =>
              obtain ⟨A0, _, ha0, hTruncEq⟩ := hx'.inv_inTrunc hSig
              have ha : HasType S Φ Γ a A := .conv ha0 (.trunc_inj hTruncEq)
              have hBeta : TmEq S Φ Γ (.truncRec C f sq (.inTrunc a)) (f.tsubst1 a) T :=
                .conv (.truncRec_inTrunc hA hC hf hsq ha) hCConv
              exact whnf_step hSig (hCong.trans hBeta)
                (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
          | squash x0 y0 r =>
              obtain ⟨A0, _, hx0, hy0, hTruncEq⟩ := hx'.inv_squash hSig
              have hx0' : HasType S Φ Γ x0 (.trunc A) := .conv hx0 hTruncEq
              have hy0' : HasType S Φ Γ y0 (.trunc A) := .conv hy0 hTruncEq
              have hBeta : TmEq S Φ Γ (.truncRec C f sq (.squash x0 y0 r)) (truncRecSquashReduct C f sq x0 y0 r) T :=
                .conv (.truncRec_squash r hA hC hf hsq hx0' hy0') hCConv
              exact whnf_step hSig (hCong.trans hBeta)
                (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
          | fhcom A_fh r r' φ u a =>
              cases A_fh with
              | trunc A0 =>
                  obtain ⟨_, hTruncA0, hu, ha, hcap, hTruncEq⟩ := hx'.inv_fhcom hSig
                  have hA0 := hTruncA0.inv_trunc
                  have hA0A : TyEq S Φ Γ A0 A := .trunc_inj hTruncEq
                  have hC0 : TyWf S Φ (.snoc Γ (.trunc A0)) C := hC.ctxConv1 hTruncA0 hTruncEq
                  have hf_0 : HasType S Φ (.snoc Γ A0) f (C.tsubst TSub.inTruncSub) :=
                    hf.ctxConv1 hA0 hA0A
                  have hsq_0 : HasType S Φ Γ sq (truncSqTy A0 C) :=
                    .conv hsq (truncSqTy_tyEq hA0 hA0A hC0 (.refl hC0)).sym
                  have hBeta : TmEq S Φ Γ (.truncRec C f sq (.fhcom (.trunc A0) r r' φ u a))
                      (truncRecFhcomReduct A0 C f sq r r' φ u a) T :=
                    .conv (.truncRec_fhcom hA0 hC0 hf_0 hsq_0 hu ha hcap) hCConv
                  exact whnf_step hSig (hCong.trans hBeta)
                    (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
              | _ => cases h; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
          | _ => cases h; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
      | coeTrunc A r r' b =>
          simp only [whnfTm] at h
          obtain ⟨hA, hb, hTyEq⟩ := ht.inv_coeTrunc hSig
          split at h
          · next hrr' =>
              have hstep : TmEq S Φ Γ (.coeTrunc A r r' b) b T :=
                .conv (.coeTrunc_refl (entailsDec_sound Φ (.ceq r r') hrr') hA hb) hTyEq
              exact whnf_step hSig hstep (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
          · obtain ⟨b', hb_ok, h⟩ := CheckOutcome.bind_ok h
            obtain ⟨hbEq, hb'⟩ := whnfTm_sound hSig fuel true hb hb_ok
            have hCong : TmEq S Φ Γ (.coeTrunc A r r' b) (.coeTrunc A r r' b') T :=
              .conv (.coeTrunc_cong (.refl hA) (.refl r) (.refl r') hbEq) hTyEq
            cases b' with
            | inTrunc a =>
                cases h
                obtain ⟨A0, _, ha0, hTruncEq⟩ := hb'.inv_inTrunc hSig
                have ha : HasType S Φ Γ a (A.dsubst1 r) := .conv ha0 (.trunc_inj hTruncEq)
                have hstep := hCong.trans (.conv (.coeTrunc_inTrunc hA ha) hTyEq)
                exact ⟨hstep, (hstep.hasTypes hSig).2⟩
            | squash x y s =>
                obtain ⟨A0, _, hx0, hy0, hTruncEq⟩ := hb'.inv_squash hSig
                have hx : HasType S Φ Γ x (.trunc (A.dsubst1 r)) := .conv hx0 hTruncEq
                have hy : HasType S Φ Γ y (.trunc (A.dsubst1 r)) := .conv hy0 hTruncEq
                have hstep := hCong.trans (.conv (.coeTrunc_squash hA hx hy) hTyEq)
                exact whnf_step hSig hstep (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
            | fhcom A_fh s s' ψ v c =>
                cases A_fh with
                | trunc A0 =>
                    obtain ⟨_, _, hv, hc, hcap, hTruncEq⟩ := hb'.inv_fhcom hSig
                    have hv' : HasType S (ψ.dshift :: Φ.dshift) Γ.dshift v (.trunc (A.dsubst1 r).dshift) :=
                      .conv hv (hTruncEq.dshift.faceCons _)
                    have hc' : HasType S Φ Γ c (.trunc (A.dsubst1 r)) := .conv hc hTruncEq
                    have hcap' : TmEq S (ψ :: Φ) Γ (v.dsubst1 s) c (.trunc (A.dsubst1 r)) :=
                      .conv hcap (hTruncEq.faceCons _)
                    have hFhEq : TmEq S Φ Γ (.fhcom (.trunc A0) s s' ψ v c)
                        (.fhcom (.trunc (A.dsubst1 r)) s s' ψ v c) (.trunc (A.dsubst1 r)) :=
                      .conv (.fhcom_cong rfl rfl hTruncEq (.refl s) (.refl s') (CofEq.refl Φ ψ) (.refl hv) (.refl hc) hcap) hTruncEq
                    have hCong2 : TmEq S Φ Γ (.coeTrunc A r r' (.fhcom (.trunc A0) s s' ψ v c))
                        (.coeTrunc A r r' (.fhcom (.trunc (A.dsubst1 r)) s s' ψ v c)) T :=
                      .conv (.coeTrunc_cong (.refl hA) (.refl r) (.refl r') hFhEq) hTyEq
                    have hBeta : TmEq S Φ Γ (.coeTrunc A r r' (.fhcom (.trunc (A.dsubst1 r)) s s' ψ v c))
                        (coeTruncFhcomReduct A r r' s s' ψ v c) T :=
                      .conv (.coeTrunc_fhcom hA hv' hc' hcap') hTyEq
                    exact whnf_step hSig ((hCong.trans hCong2).trans hBeta)
                      (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
                | _ => cases h; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
            | _ => cases h; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
      | idRec A a0 C dTerm e =>
          simp only [whnfTm] at h
          obtain ⟨e', he_ok, h⟩ := CheckOutcome.bind_ok h
          obtain ⟨a1, hA, h0, hC, hd, he, hTyEq⟩ := ht.inv_idRec hSig
          have h1 : HasType S Φ Γ a1 A := (he.tyWf hSig).inv_id.2.2
          obtain ⟨heEq, he'⟩ := whnfTm_sound hSig fuel true he he_ok
          have hCong : TmEq S Φ Γ (.idRec A a0 C dTerm e) (.idRec A a0 C dTerm e') T :=
            .conv (.idRec_cong hA (.refl hA) h0 (.refl h0) hC (.refl hC) (.refl hd) heEq) hTyEq
          have hCConv : TyEq S Φ Γ (C.tsubst2 a1 e') T :=
            (TyEq.tsubst2_cong hA.ctxWf hC h1 (by rw [ty_id_motive_tsubst1]; exact he)
              (.refl h1) (by rw [ty_id_motive_tsubst1]; exact heEq)).sym.trans hTyEq
          cases e' with
          | idIn φ p =>
              obtain ⟨A', a0', a1', _, _, _, hp', hc', hIdEq⟩ := he'.inv_idIn hSig
              have hAA : TyEq S Φ Γ A' A := .id_inj_ty hIdEq
              have h00 : TmEq S Φ Γ a0' a0 A' := .id_inj_left hIdEq
              have h11 : TmEq S Φ Γ a1' a1 A' := .id_inj_right hIdEq
              have hp : HasType S Φ Γ p (.pathP A.dshift a0 a1) :=
                .conv hp' (.pathP hAA.dshift (by rw [Ty.dsubst1_dshift]; exact h00)
                  (by rw [Ty.dsubst1_dshift]; exact h11))
              have hc : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift (.papp p.dshift (.var 0)) a0.dshift A.dshift :=
                .conv (hc'.trans (h00.dshift.faceCons _)) (hAA.dshift.faceCons _)
              dsimp only at h
              split at h
              · next hφ =>
                  have hBeta : TmEq S Φ Γ (.idRec A a0 C dTerm (.idIn φ p)) dTerm T :=
                    .conv (.idRec_idIn_face hSig (entailsDec_sound Φ φ hφ) hA h0 h1 hC hd hp hc) hCConv
                  exact whnf_step hSig (hCong.trans hBeta)
                    (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
              · have hBeta : TmEq S Φ Γ (.idRec A a0 C dTerm (.idIn φ p))
                    (idRecIdInReduct A a0 C dTerm φ p) T :=
                  .conv (.idRec_idIn hA h0 h1 hC hd hp hc) hCConv
                exact whnf_step hSig (hCong.trans hBeta)
                  (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
          | fhcom A_fh r r' φ u a =>
              cases A_fh with
              | id A_f a0_f a1_f =>
                  obtain ⟨_, hId_f, hu, ha, hcap, hIdEq⟩ := he'.inv_fhcom hSig
                  have hAA : TyEq S Φ Γ A_f A := .id_inj_ty hIdEq
                  have h00 : TmEq S Φ Γ a0_f a0 A_f := .id_inj_left hIdEq
                  have h11 : TmEq S Φ Γ a1_f a1 A_f := .id_inj_right hIdEq
                  have ha1_f : HasType S Φ Γ a1_f A := .conv hId_f.inv_id.2.2 hAA
                  have h11A : TmEq S Φ Γ a1_f a1 A := .conv h11 hAA
                  have hId_mid : TyEq S Φ Γ (.id A_f a0_f a1_f) (.id A a0 a1_f) :=
                    .id hAA h00 (.refl hId_f.inv_id.2.2)
                  have hId_a1 : TyEq S Φ Γ (.id A a0 a1_f) (.id A a0 a1) :=
                    .id (.refl hA) (.refl h0) h11A
                  have hu' : HasType S (φ.dshift :: Φ.dshift) Γ.dshift u (.id A.dshift a0.dshift a1_f.dshift) :=
                    .conv hu (hId_mid.dshift.faceCons _)
                  have ha' : HasType S Φ Γ a (.id A a0 a1_f) := .conv ha hId_mid
                  have hcap' : TmEq S (φ :: Φ) Γ (u.dsubst1 r) a (.id A a0 a1_f) :=
                    .conv hcap (hId_mid.faceCons _)
                  have hFhEq : TmEq S Φ Γ (.fhcom (.id A_f a0_f a1_f) r r' φ u a)
                      (.fhcom (.id A a0 a1_f) r r' φ u a) (.id A a0 a1) :=
                    .conv (.fhcom_cong rfl rfl hId_mid (.refl r) (.refl r') (CofEq.refl Φ φ)
                      (.refl hu) (.refl ha) hcap) hIdEq
                  have hCong2 : TmEq S Φ Γ (.idRec A a0 C dTerm (.fhcom (.id A_f a0_f a1_f) r r' φ u a))
                      (.idRec A a0 C dTerm (.fhcom (.id A a0 a1_f) r r' φ u a)) T :=
                    .conv (.idRec_cong hA (.refl hA) h0 (.refl h0) hC (.refl hC) (.refl hd) hFhEq) hCConv
                  have hFh_a1f : HasType S Φ Γ (.fhcom (.id A a0 a1_f) r r' φ u a) (.id A a0 a1_f) :=
                    .fhcom rfl (.id hA h0 ha1_f) hu' ha' hcap'
                  have hCConv2 : TyEq S Φ Γ (C.tsubst2 a1_f (.fhcom (.id A a0 a1_f) r r' φ u a)) T := by
                    have hC_step := TyEq.tsubst2_cong hA.ctxWf hC ha1_f
                      (by rw [ty_id_motive_tsubst1]; exact hFh_a1f) h11A
                      (by rw [ty_id_motive_tsubst1]; exact .refl hFh_a1f)
                    have hC_e := TyEq.tsubst2_cong hA.ctxWf hC h1
                      (by rw [ty_id_motive_tsubst1]; exact .conv hFh_a1f hId_a1) (.refl h1)
                      (by rw [ty_id_motive_tsubst1]; exact hFhEq.sym)
                    exact (hC_step.trans hC_e).trans hCConv
                  have hBeta : TmEq S Φ Γ (.idRec A a0 C dTerm (.fhcom (.id A a0 a1_f) r r' φ u a))
                      (idRecFhcomReduct A a0 a1_f C dTerm r r' φ u a) T :=
                    .conv (.idRec_fhcom hA h0 ha1_f hC hd hu' ha' hcap') hCConv2
                  exact whnf_step hSig ((hCong.trans hCong2).trans hBeta)
                    (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
              | _ => cases h; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
          | _ => cases h; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
      | coeId A a0 a1 r r' b =>
          simp only [whnfTm] at h
          obtain ⟨hA, h0, h1, hb, hTyEq⟩ := ht.inv_coeId hSig
          split at h
          · next hrr' =>
              have hstep : TmEq S Φ Γ (.coeId A a0 a1 r r' b) b T :=
                .conv (.coeId_refl (entailsDec_sound Φ (.ceq r r') hrr') hA h0 h1 hb) hTyEq
              exact whnf_step hSig hstep (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
          · obtain ⟨b', hb_ok, h⟩ := CheckOutcome.bind_ok h
            obtain ⟨hbEq, hb'⟩ := whnfTm_sound hSig fuel true hb hb_ok
            have hCong : TmEq S Φ Γ (.coeId A a0 a1 r r' b) (.coeId A a0 a1 r r' b') T :=
              .conv (.coeId_cong (.refl hA) (.refl h0) (.refl h1) (.refl r) (.refl r') hbEq) hTyEq
            cases b' with
            | idIn φ p =>
                obtain ⟨A', a0', a1', _, _, _, hp', hc', hIdEq⟩ := hb'.inv_idIn hSig
                have hAA : TyEq S Φ Γ A' (A.dsubst1 r) := .id_inj_ty hIdEq
                have h00 : TmEq S Φ Γ a0' (a0.dsubst1 r) A' := .id_inj_left hIdEq
                have h11 : TmEq S Φ Γ a1' (a1.dsubst1 r) A' := .id_inj_right hIdEq
                have hp : HasType S Φ Γ p (.pathP (A.dsubst1 r).dshift (a0.dsubst1 r) (a1.dsubst1 r)) :=
                  .conv hp' (.pathP hAA.dshift (by rw [Ty.dsubst1_dshift]; exact h00)
                    (by rw [Ty.dsubst1_dshift]; exact h11))
                have hc : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift (.papp p.dshift (.var 0))
                    (a0.dsubst1 r).dshift (A.dsubst1 r).dshift :=
                  .conv (hc'.trans (h00.dshift.faceCons _)) (hAA.dshift.faceCons _)
                have hBeta : TmEq S Φ Γ (.coeId A a0 a1 r r' (.idIn φ p))
                    (coeIdIdInReduct A a0 a1 r r' φ p) T :=
                  .conv (.coeId_idIn hA h0 h1 hp hc) hTyEq
                exact whnf_step hSig (hCong.trans hBeta)
                  (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
            | fhcom A_fh s s' ψ v c =>
                cases A_fh with
                | id A0 x0 x1 =>
                    obtain ⟨_, _, hv, hc, hcap, hIdEq⟩ := hb'.inv_fhcom hSig
                    have hv' : HasType S (ψ.dshift :: Φ.dshift) Γ.dshift v
                        (.id (A.dsubst1 r).dshift (a0.dsubst1 r).dshift (a1.dsubst1 r).dshift) :=
                      .conv hv (hIdEq.dshift.faceCons _)
                    have hc' : HasType S Φ Γ c (.id (A.dsubst1 r) (a0.dsubst1 r) (a1.dsubst1 r)) :=
                      .conv hc hIdEq
                    have hcap' : TmEq S (ψ :: Φ) Γ (v.dsubst1 s) c (.id (A.dsubst1 r) (a0.dsubst1 r) (a1.dsubst1 r)) :=
                      .conv hcap (hIdEq.faceCons _)
                    have hFhEq : TmEq S Φ Γ (.fhcom (.id A0 x0 x1) s s' ψ v c)
                        (.fhcom (.id (A.dsubst1 r) (a0.dsubst1 r) (a1.dsubst1 r)) s s' ψ v c)
                        (.id (A.dsubst1 r) (a0.dsubst1 r) (a1.dsubst1 r)) :=
                      .conv (.fhcom_cong rfl rfl hIdEq (.refl s) (.refl s') (CofEq.refl Φ ψ)
                        (.refl hv) (.refl hc) hcap) hIdEq
                    have hCong2 : TmEq S Φ Γ (.coeId A a0 a1 r r' (.fhcom (.id A0 x0 x1) s s' ψ v c))
                        (.coeId A a0 a1 r r' (.fhcom (.id (A.dsubst1 r) (a0.dsubst1 r) (a1.dsubst1 r)) s s' ψ v c)) T :=
                      .conv (.coeId_cong (.refl hA) (.refl h0) (.refl h1) (.refl r) (.refl r') hFhEq) hTyEq
                    have hBeta : TmEq S Φ Γ
                        (.coeId A a0 a1 r r' (.fhcom (.id (A.dsubst1 r) (a0.dsubst1 r) (a1.dsubst1 r)) s s' ψ v c))
                        (coeIdFhcomReduct A a0 a1 r r' s s' ψ v c) T :=
                      .conv (.coeId_fhcom hA h0 h1 hv' hc' hcap') hTyEq
                    exact whnf_step hSig ((hCong.trans hCong2).trans hBeta)
                      (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
                | _ => cases h; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
            | _ => cases h; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
      | split φ u ψ v =>
          simp only [whnfTm] at h
          obtain ⟨_, hT, hu, hv, hov⟩ := ht.inv_split hSig
          split at h
          · next hφ =>
              have hstep : TmEq S Φ Γ (.split φ u ψ v) u T :=
                .split_l (entailsDec_sound Φ φ hφ) hT hu hv hov
              exact whnf_step hSig hstep (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          · split at h
            · next hψ =>
                have hstep : TmEq S Φ Γ (.split φ u ψ v) v T :=
                  .split_r (entailsDec_sound Φ ψ hψ) hT hu hv hov
                exact whnf_step hSig hstep (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
            · cases h; exact ⟨.refl ht, ht⟩
      | com A r r' φ u b =>
          simp only [whnfTm] at h
          obtain ⟨hA, hu, hb, hcap, hTyEq⟩ := ht.inv_com hSig
          split at h
          · next hrr' =>
              have hstep : TmEq S Φ Γ (.com A r r' φ u b) b T :=
                .conv (.com_refl (entailsDec_sound Φ (.ceq r r') hrr') hA hu hb hcap) hTyEq
              exact whnf_step hSig hstep (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          · split at h
            · next hφ =>
                have hstep : TmEq S Φ Γ (.com A r r' φ u b) (u.dsubst1 r') T :=
                  .conv (.com_face (entailsDec_sound Φ φ hφ) hA hu hb hcap) hTyEq
                exact whnf_step hSig hstep (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
            · obtain ⟨A', hA_ok, h⟩ := CheckOutcome.bind_ok h
              obtain ⟨hAEq, hA'⟩ := whnfTy_sound hSig fuel hA hA_ok
              have hComCong : TmEq S Φ Γ (.com A r r' φ u b) (.com A' r r' φ u b) T :=
                .conv (.com_cong hAEq (.refl r) (.refl r') (CofEq.refl Φ φ) (.refl hu) (.refl hb) hcap) hTyEq
              have hu' : HasType S (φ.dshift :: Φ.dshift) Γ.dshift u A' := .conv hu (hAEq.faceCons _)
              have hb' : HasType S Φ Γ b (A'.dsubst1 r) := .conv hb (hAEq.dsubst1 r)
              have hcap' : TmEq S (φ :: Φ) Γ (u.dsubst1 r) b (A'.dsubst1 r) :=
                .conv hcap ((hAEq.dsubst1 r).faceCons _)
              have hTyEq' : TyEq S Φ Γ (A'.dsubst1 r') T := (hAEq.sym.dsubst1 r').trans hTyEq
              cases A' with
              | unit =>
                  cases h
                  have hstep : TmEq S Φ Γ (.com .unit r r' φ u b) .tt T :=
                    .conv (.com_unit hu' hb' hcap') hTyEq'
                  have hall := hComCong.trans hstep
                  exact ⟨hall, (hall.hasTypes hSig).2⟩
              | empty =>
                  have hstep : TmEq S Φ Γ (.com .empty r r' φ u b) (.fhcom .empty r r' φ u b) T :=
                    .conv (.com_fhcom (A := .empty) rfl (.empty hb'.ctxWf) hu' hb' hcap') hTyEq'
                  exact whnf_step hSig (hComCong.trans hstep) (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
              | bool =>
                  have hstep : TmEq S Φ Γ (.com .bool r r' φ u b) (.fhcom .bool r r' φ u b) T :=
                    .conv (.com_fhcom (A := .bool) rfl (.bool hb'.ctxWf) hu' hb' hcap') hTyEq'
                  exact whnf_step hSig (hComCong.trans hstep) (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
              | nat =>
                  have hstep : TmEq S Φ Γ (.com .nat r r' φ u b) (.fhcom .nat r r' φ u b) T :=
                    .conv (.com_fhcom (A := .nat) rfl (.nat hb'.ctxWf) hu' hb' hcap') hTyEq'
                  exact whnf_step hSig (hComCong.trans hstep) (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
              | s1 =>
                  have hstep : TmEq S Φ Γ (.com .s1 r r' φ u b) (.fhcom .s1 r r' φ u b) T :=
                    .conv (.com_fhcom (A := .s1) rfl (.s1 hb'.ctxWf) hu' hb' hcap') hTyEq'
                  exact whnf_step hSig (hComCong.trans hstep) (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
              | susp A0 =>
                  cases hA' with
                  | susp hA0 =>
                      have hstep : TmEq S Φ Γ (.com (.susp A0) r r' φ u b) (comSuspReduct A0 r r' φ u b) T :=
                        .conv (.com_susp hA0 hu' hb' hcap') hTyEq'
                      exact whnf_step hSig (hComCong.trans hstep) (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
              | trunc A0 =>
                  cases hA' with
                  | trunc hA0 =>
                      have hstep : TmEq S Φ Γ (.com (.trunc A0) r r' φ u b) (comTruncReduct A0 r r' φ u b) T :=
                        .conv (.com_trunc hA0 hu' hb' hcap') hTyEq'
                      exact whnf_step hSig (hComCong.trans hstep) (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
              | id A0 a0 a1 =>
                  cases hA' with
                  | id hA0 ha0 ha1 =>
                      have hstep : TmEq S Φ Γ (.com (.id A0 a0 a1) r r' φ u b) (comIdReduct A0 a0 a1 r r' φ u b) T :=
                        .conv (.com_id hA0 ha0 ha1 hu' hb' hcap') hTyEq'
                      exact whnf_step hSig (hComCong.trans hstep) (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
              | pi Dom Cod =>
                  cases hA' with
                  | pi hDom hCod =>
                      have hstep : TmEq S Φ Γ (.com (.pi Dom Cod) r r' φ u b) (comPiReduct Dom Cod r r' φ u b) T :=
                        .conv (.com_pi hDom hCod hu' hb' hcap') hTyEq'
                      exact whnf_step hSig (hComCong.trans hstep) (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
              | sigma Dom Cod =>
                  cases hA' with
                  | sigma hDom hCod =>
                      have hstep : TmEq S Φ Γ (.com (.sigma Dom Cod) r r' φ u b) (comSigmaReduct Dom Cod r r' φ u b) T :=
                        .conv (.com_sigma hDom hCod hu' hb' hcap') hTyEq'
                      exact whnf_step hSig (hComCong.trans hstep) (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
              | pathP Body a0 a1 =>
                  cases hA' with
                  | pathP hBody ha0 ha1 =>
                      have hstep : TmEq S Φ Γ (.com (.pathP Body a0 a1) r r' φ u b) (comPathPReduct Body a0 a1 r r' φ u b) T :=
                        .conv (.com_pathP hBody ha0 ha1 hu' hb' hcap') hTyEq'
                      exact whnf_step hSig (hComCong.trans hstep) (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
              | sum A0 B0 =>
                  have hFallback :
                      (match tyDown0 (.sum A0 B0) with
                       | some (.sum A1 B1) => whnfTm fuel unfoldConst S Φ Γ (.fhcom (.sum A1 B1) r r' φ u b)
                       | _ => .ok (.com (.sum A0 B0) r r' φ u b)) = .ok t' →
                      TmEq S Φ Γ (.com A r r' φ u b) t' T ∧ HasType S Φ Γ t' T := by
                    intro hf
                    cases hdown : tyDown0 (.sum A0 B0) with
                    | none => rw [hdown] at hf; cases hf; exact ⟨hComCong, (hComCong.hasTypes hSig).2⟩
                    | some Ty' =>
                        rw [hdown] at hf
                        cases Ty' with
                        | sum A1 B1 =>
                            have hstep := com_sum_fhcom_step hdown hA' hu' hb' hcap' hTyEq'
                            exact whnf_step hSig (hComCong.trans hstep) (fun hm => whnfTm_sound hSig fuel unfoldConst hm hf)
                        | _ => cases hf; exact ⟨hComCong, (hComCong.hasTypes hSig).2⟩
                  cases hA' with
                  | sum hA0 hB0 =>
                      obtain ⟨b', hb_ok, h⟩ := CheckOutcome.bind_ok h
                      obtain ⟨hbEq, hb''⟩ := whnfTm_sound hSig fuel true hb' hb_ok
                      cases b' with
                      | inl b0 =>
                          dsimp only at h
                          cases hbot : entailsDec (d + 1) (φ.dshift :: Φ.dshift) .cbot with
                          | true =>
                              simp only [hbot, ↓reduceIte] at h
                              have hstep := com_sum_inl_bot_step hSig hA0 hB0 hu' hb' hbEq hb'' hcap'
                                (entailsDec_sound _ .cbot hbot) hTyEq'
                              exact whnf_step hSig (hComCong.trans hstep) (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
                          | false =>
                              simp only [hbot, Bool.false_eq_true, ↓reduceIte] at h
                              obtain ⟨u', hu_ok, h⟩ := CheckOutcome.bind_ok h
                              obtain ⟨huEq, hu''⟩ := whnfTm_sound hSig fuel true hu' hu_ok
                              cases u' with
                              | inl u0 =>
                                  dsimp only at h
                                  have hstep := com_sum_inl_step hSig hA0 hB0 hu' huEq hu'' hb' hbEq hb'' hcap' hTyEq'
                                  exact whnf_step hSig (hComCong.trans hstep) (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
                              | _ => dsimp only at h; exact hFallback h
                      | inr b0 =>
                          dsimp only at h
                          cases hbot : entailsDec (d + 1) (φ.dshift :: Φ.dshift) .cbot with
                          | true =>
                              simp only [hbot, ↓reduceIte] at h
                              have hstep := com_sum_inr_bot_step hSig hA0 hB0 hu' hb' hbEq hb'' hcap'
                                (entailsDec_sound _ .cbot hbot) hTyEq'
                              exact whnf_step hSig (hComCong.trans hstep) (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
                          | false =>
                              simp only [hbot, Bool.false_eq_true, ↓reduceIte] at h
                              obtain ⟨u', hu_ok, h⟩ := CheckOutcome.bind_ok h
                              obtain ⟨huEq, hu''⟩ := whnfTm_sound hSig fuel true hu' hu_ok
                              cases u' with
                              | inr u0 =>
                                  dsimp only at h
                                  have hstep := com_sum_inr_step hSig hA0 hB0 hu' huEq hu'' hb' hbEq hb'' hcap' hTyEq'
                                  exact whnf_step hSig (hComCong.trans hstep) (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
                              | _ => dsimp only at h; exact hFallback h
                      | _ => dsimp only at h; exact hFallback h
              | list A0 =>
                  have hFallback :
                      (match tyDown0 (.list A0) with
                       | some (.list A1) => whnfTm fuel unfoldConst S Φ Γ (.fhcom (.list A1) r r' φ u b)
                       | _ => .ok (.com (.list A0) r r' φ u b)) = .ok t' →
                      TmEq S Φ Γ (.com A r r' φ u b) t' T ∧ HasType S Φ Γ t' T := by
                    intro hf
                    cases hdown : tyDown0 (.list A0) with
                    | none => rw [hdown] at hf; cases hf; exact ⟨hComCong, (hComCong.hasTypes hSig).2⟩
                    | some Ty' =>
                        rw [hdown] at hf
                        cases Ty' with
                        | list A1 =>
                            have hstep := com_list_fhcom_step hdown hA' hu' hb' hcap' hTyEq'
                            exact whnf_step hSig (hComCong.trans hstep) (fun hm => whnfTm_sound hSig fuel unfoldConst hm hf)
                        | _ => cases hf; exact ⟨hComCong, (hComCong.hasTypes hSig).2⟩
                  cases hA' with
                  | list hA0 =>
                      obtain ⟨b', hb_ok, h⟩ := CheckOutcome.bind_ok h
                      obtain ⟨hbEq, hb''⟩ := whnfTm_sound hSig fuel true hb' hb_ok
                      cases b' with
                      | nil =>
                          dsimp only at h
                          cases hbot : entailsDec (d + 1) (φ.dshift :: Φ.dshift) .cbot with
                          | true =>
                              simp only [hbot, ↓reduceIte] at h; cases h
                              have hbot' := entailsDec_sound _ .cbot hbot
                              have huEq : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift u .nil (.list A0) :=
                                .absurd hbot' hu' (.nil (hA0.faceCons _))
                              have hstep := hComCong.trans (.conv (.com_list_nil (r := r) (r' := r') hA0 hu' huEq hb' hbEq) hTyEq')
                              exact ⟨hstep, (hstep.hasTypes hSig).2⟩
                          | false =>
                              simp only [hbot, Bool.false_eq_true, ↓reduceIte] at h
                              obtain ⟨u', hu_ok, h⟩ := CheckOutcome.bind_ok h
                              obtain ⟨huEq, _⟩ := whnfTm_sound hSig fuel true hu' hu_ok
                              cases u' with
                              | nil =>
                                  cases h
                                  have hstep := hComCong.trans (.conv (.com_list_nil (r := r) (r' := r') hA0 hu' huEq hb' hbEq) hTyEq')
                                  exact ⟨hstep, (hstep.hasTypes hSig).2⟩
                              | _ => dsimp only at h; exact hFallback h
                      | cons bh bt =>
                          dsimp only at h
                          cases hbot : entailsDec (d + 1) (φ.dshift :: Φ.dshift) .cbot with
                          | true =>
                              simp only [hbot, ↓reduceIte] at h
                              have hstep := com_list_cons_bot_step hSig hA0 hu' hb' hbEq hb'' hcap'
                                (entailsDec_sound _ .cbot hbot) hTyEq'
                              exact whnf_step hSig (hComCong.trans hstep) (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
                          | false =>
                              simp only [hbot, Bool.false_eq_true, ↓reduceIte] at h
                              obtain ⟨u', hu_ok, h⟩ := CheckOutcome.bind_ok h
                              obtain ⟨huEq, hu''⟩ := whnfTm_sound hSig fuel true hu' hu_ok
                              cases u' with
                              | cons uh ut =>
                                  dsimp only at h
                                  have hstep := com_list_cons_step hSig hA0 hu' huEq hu'' hb' hbEq hb'' hcap' hTyEq'
                                  exact whnf_step hSig (hComCong.trans hstep) (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
                              | _ => dsimp only at h; exact hFallback h
                      | _ => dsimp only at h; exact hFallback h
              | u l =>
                  have hstep : TmEq S Φ Γ (.com (.u l) r r' φ u b) (comUReduct r r' φ u b) T :=
                    .conv (.com_u hb'.ctxWf hu' hb' hcap') hTyEq'
                  exact whnf_step hSig (hComCong.trans hstep) (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
              | glue α T0 f0 B0 =>
                  cases hA' with
                  | glue hT0 hB0 hf0 =>
                      have hstep : TmEq S Φ Γ (.com (.glue α T0 f0 B0) r r' φ u b)
                          (comGlueReduct α T0 f0 B0 r r' φ u b) T :=
                        .conv (.com_glue hT0 hB0 hf0 hu' hb' hcap') hTyEq'
                      exact whnf_step hSig (hComCong.trans hstep) (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
              | el a =>
                  cases h; exact ⟨hComCong, (hComCong.hasTypes hSig).2⟩
      | fhcom A r r' φ u b =>
          simp only [whnfTm] at h
          obtain ⟨hd, hA, hu, hb, hcap, hTyEq⟩ := ht.inv_fhcom hSig
          cases hrr' : entailsDec d Φ (.ceq r r') with
          | true =>
              simp only [hrr', ↓reduceIte] at h
              have hstep : TmEq S Φ Γ (.fhcom A r r' φ u b) b T :=
                .conv (.fhcom_refl hd (entailsDec_sound Φ (.ceq r r') hrr') hA hu hb hcap) hTyEq
              exact whnf_step hSig hstep (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          | false =>
              simp only [hrr', Bool.false_eq_true, ↓reduceIte] at h
              cases hφ : entailsDec d Φ φ with
              | true =>
                  simp only [hφ, ↓reduceIte] at h
                  have hstep : TmEq S Φ Γ (.fhcom A r r' φ u b) (u.dsubst1 r') T :=
                    .conv (.fhcom_face hd (entailsDec_sound Φ φ hφ) hA hu hb hcap) hTyEq
                  exact whnf_step hSig hstep (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
              | false =>
                  simp only [hφ, Bool.false_eq_true, ↓reduceIte] at h
                  cases A with
                  | bool =>
                      dsimp only at h
                      obtain ⟨b', hb_ok, h⟩ := CheckOutcome.bind_ok h
                      obtain ⟨hbEq, _⟩ := whnfTm_sound hSig fuel true hb hb_ok
                      cases b' with
                      | true =>
                          dsimp only at h
                          cases hbot : entailsDec (d + 1) (φ.dshift :: Φ.dshift) .cbot with
                          | true =>
                              simp only [hbot, ↓reduceIte] at h
                              cases h
                              have hbot' := entailsDec_sound _ .cbot hbot
                              have huEq : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift u .true .bool :=
                                .absurd hbot' hu (.true hu.ctxWf)
                              have hstep := TmEq.conv (.fhcom_true (r := r) (r' := r') hu hb huEq hbEq) hTyEq
                              exact ⟨hstep, (hstep.hasTypes hSig).2⟩
                          | false =>
                              simp only [hbot, Bool.false_eq_true, ↓reduceIte] at h
                              obtain ⟨u', hu_ok, h⟩ := CheckOutcome.bind_ok h
                              obtain ⟨huEq, _⟩ := whnfTm_sound hSig fuel true hu hu_ok
                              cases u' with
                              | true =>
                                  cases h
                                  have hstep := TmEq.conv (.fhcom_true (r := r) (r' := r') hu hb huEq hbEq) hTyEq
                                  exact ⟨hstep, (hstep.hasTypes hSig).2⟩
                              | _ => cases h; exact ⟨.refl ht, ht⟩
                      | false =>
                          dsimp only at h
                          cases hbot : entailsDec (d + 1) (φ.dshift :: Φ.dshift) .cbot with
                          | true =>
                              simp only [hbot, ↓reduceIte] at h
                              cases h
                              have hbot' := entailsDec_sound _ .cbot hbot
                              have huEq : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift u .false .bool :=
                                .absurd hbot' hu (.false hu.ctxWf)
                              have hstep := TmEq.conv (.fhcom_false (r := r) (r' := r') hu hb huEq hbEq) hTyEq
                              exact ⟨hstep, (hstep.hasTypes hSig).2⟩
                          | false =>
                              simp only [hbot, Bool.false_eq_true, ↓reduceIte] at h
                              obtain ⟨u', hu_ok, h⟩ := CheckOutcome.bind_ok h
                              obtain ⟨huEq, _⟩ := whnfTm_sound hSig fuel true hu hu_ok
                              cases u' with
                              | false =>
                                  cases h
                                  have hstep := TmEq.conv (.fhcom_false (r := r) (r' := r') hu hb huEq hbEq) hTyEq
                                  exact ⟨hstep, (hstep.hasTypes hSig).2⟩
                              | _ => cases h; exact ⟨.refl ht, ht⟩
                      | _ => cases h; exact ⟨.refl ht, ht⟩
                  | nat =>
                      dsimp only at h
                      obtain ⟨b', hb_ok, h⟩ := CheckOutcome.bind_ok h
                      obtain ⟨hbEq0, hb'0⟩ := whnfTm_sound hSig fuel true hb hb_ok
                      by_cases hlit : (isNatLit b' && entailsDec (d + 1) (φ.dshift :: Φ.dshift) .cbot) = true
                      · simp only [hlit, ↓reduceIte] at h
                        simp only [Bool.and_eq_true] at hlit
                        obtain ⟨hl, hbotB⟩ := hlit
                        cases b' with
                        | natLit k =>
                            injection h with h; subst h
                            have hstep := fhcom_nat_natLit_bot (r' := r') (entailsDec_sound _ .cbot hbotB)
                              k hu hb hbEq0 hcap
                            exact ⟨.conv hstep hTyEq, (TmEq.conv hstep hTyEq |>.hasTypes hSig).2⟩
                        | _ => simp [isNatLit] at hl
                      simp only [hlit, Bool.false_eq_true, ↓reduceIte] at h
                      obtain ⟨hbC, hb'⟩ := natCanon_sound hb'0
                      have hbEq := hbEq0.trans hbC
                      generalize natCanon b' = b'' at h hbEq hb'
                      cases b'' with
                      | zero =>
                          dsimp only at h
                          cases hbot : entailsDec (d + 1) (φ.dshift :: Φ.dshift) .cbot with
                          | true =>
                              simp only [hbot, ↓reduceIte] at h
                              cases h
                              have hbot' := entailsDec_sound _ .cbot hbot
                              have huEq : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift u .zero .nat :=
                                .absurd hbot' hu (.zero hu.ctxWf)
                              have hstep := TmEq.conv (.fhcom_zero (r := r) (r' := r') hu hb huEq hbEq) hTyEq
                              exact ⟨hstep, (hstep.hasTypes hSig).2⟩
                          | false =>
                              simp only [hbot, Bool.false_eq_true, ↓reduceIte] at h
                              obtain ⟨u', hu_ok, h⟩ := CheckOutcome.bind_ok h
                              obtain ⟨huEq0, hu'0⟩ := whnfTm_sound hSig fuel true hu hu_ok
                              obtain ⟨huC, hu'⟩ := natCanon_sound hu'0
                              have huEq := huEq0.trans huC
                              generalize natCanon u' = u'' at h huEq hu'
                              cases u'' with
                              | zero =>
                                  cases h
                                  have hstep := TmEq.conv (.fhcom_zero (r := r) (r' := r') hu hb huEq hbEq) hTyEq
                                  exact ⟨hstep, (hstep.hasTypes hSig).2⟩
                              | _ => cases h; exact ⟨.refl ht, ht⟩
                      | succ b0 =>
                          dsimp only at h
                          have hb0 : HasType S Φ Γ b0 .nat := (hb'.inv_succ hSig).1
                          cases hbot : entailsDec (d + 1) (φ.dshift :: Φ.dshift) .cbot with
                          | true =>
                              simp only [hbot, ↓reduceIte] at h
                              have hbot' := entailsDec_sound _ .cbot hbot
                              have hbot0 := cofEntails_bot_down hbot'
                              have hab : HasType S (φ.dshift :: Φ.dshift) Γ.dshift .abort .nat :=
                                .abort hbot' (.nat hu.ctxWf)
                              have huEq : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift u (.succ .abort) .nat :=
                                .absurd hbot' hu (.succ hab)
                              have hcap0 : TmEq S (φ :: Φ) Γ (Tm.abort.dsubst1 r) b0 .nat :=
                                .absurd hbot0 (.abort hbot0 (.nat (hb0.ctxWf.faceCons _))) (hb0.faceCons _)
                              have hstep := TmEq.conv (.fhcom_succ (r' := r') hu hab huEq hb hb0 hbEq hcap hcap0) hTyEq
                              exact whnf_step hSig hstep (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
                          | false =>
                              simp only [hbot, Bool.false_eq_true, ↓reduceIte] at h
                              obtain ⟨u', hu_ok, h⟩ := CheckOutcome.bind_ok h
                              obtain ⟨huEq0, hu'0⟩ := whnfTm_sound hSig fuel true hu hu_ok
                              obtain ⟨huC, hu'⟩ := natCanon_sound hu'0
                              have huEq := huEq0.trans huC
                              generalize natCanon u' = u'' at h huEq hu'
                              cases u'' with
                              | succ u0 =>
                                  dsimp only at h
                                  have hu0 : HasType S (φ.dshift :: Φ.dshift) Γ.dshift u0 .nat :=
                                    (hu'.inv_succ hSig).1
                                  have hcapSucc : TmEq S (φ :: Φ) Γ (.succ (u0.dsubst1 r)) (.succ b0) .nat :=
                                    (huEq.dsubst1_face r).sym.trans (hcap.trans (hbEq.faceCons φ))
                                  have hcap0 := TmEq.succ_inj hSig hcapSucc
                                  have hstep := TmEq.conv (.fhcom_succ (r' := r') hu hu0 huEq hb hb0 hbEq hcap hcap0) hTyEq
                                  exact whnf_step hSig hstep (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
                              | _ => cases h; exact ⟨.refl ht, ht⟩
                      | _ => cases h; exact ⟨.refl ht, ht⟩
                  | sum A0 B0 =>
                      dsimp only at h
                      cases hA with
                      | sum hA0 hB0 =>
                          obtain ⟨b', hb_ok, h⟩ := CheckOutcome.bind_ok h
                          obtain ⟨hbEq, hb'⟩ := whnfTm_sound hSig fuel true hb hb_ok
                          cases b' with
                          | inl b0 =>
                              dsimp only at h
                              cases hbot : entailsDec (d + 1) (φ.dshift :: Φ.dshift) .cbot with
                              | true =>
                                  simp only [hbot, ↓reduceIte] at h
                                  have hstep := fhcom_inl_bot_step (r' := r') hSig hA0 hB0 hu hb hbEq hb' hcap
                                    (entailsDec_sound _ .cbot hbot) hTyEq
                                  exact whnf_step hSig hstep (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
                              | false =>
                                  simp only [hbot, Bool.false_eq_true, ↓reduceIte] at h
                                  obtain ⟨u', hu_ok, h⟩ := CheckOutcome.bind_ok h
                                  obtain ⟨huEq, hu'⟩ := whnfTm_sound hSig fuel true hu hu_ok
                                  cases u' with
                                  | inl u0 =>
                                      dsimp only at h
                                      have hstep := fhcom_inl_step (r' := r') hSig hA0 hB0 hu huEq hu' hb hbEq hb' hcap hTyEq
                                      exact whnf_step hSig hstep (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
                                  | _ => cases h; exact ⟨.refl ht, ht⟩
                          | inr b0 =>
                              dsimp only at h
                              cases hbot : entailsDec (d + 1) (φ.dshift :: Φ.dshift) .cbot with
                              | true =>
                                  simp only [hbot, ↓reduceIte] at h
                                  have hstep := fhcom_inr_bot_step (r' := r') hSig hA0 hB0 hu hb hbEq hb' hcap
                                    (entailsDec_sound _ .cbot hbot) hTyEq
                                  exact whnf_step hSig hstep (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
                              | false =>
                                  simp only [hbot, Bool.false_eq_true, ↓reduceIte] at h
                                  obtain ⟨u', hu_ok, h⟩ := CheckOutcome.bind_ok h
                                  obtain ⟨huEq, hu'⟩ := whnfTm_sound hSig fuel true hu hu_ok
                                  cases u' with
                                  | inr u0 =>
                                      dsimp only at h
                                      have hstep := fhcom_inr_step (r' := r') hSig hA0 hB0 hu huEq hu' hb hbEq hb' hcap hTyEq
                                      exact whnf_step hSig hstep (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
                                  | _ => cases h; exact ⟨.refl ht, ht⟩
                          | _ => cases h; exact ⟨.refl ht, ht⟩
                  | list A0 =>
                      dsimp only at h
                      cases hA with
                      | list hA0 =>
                          obtain ⟨b', hb_ok, h⟩ := CheckOutcome.bind_ok h
                          obtain ⟨hbEq, hb'⟩ := whnfTm_sound hSig fuel true hb hb_ok
                          cases b' with
                          | nil =>
                              dsimp only at h
                              cases hbot : entailsDec (d + 1) (φ.dshift :: Φ.dshift) .cbot with
                              | true =>
                                  simp only [hbot, ↓reduceIte] at h; cases h
                                  have hbot' := entailsDec_sound _ .cbot hbot
                                  have huEq : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift u .nil (Ty.list A0).dshift :=
                                    .absurd hbot' hu (.nil (hA0.dshift.faceCons _))
                                  have hstep := TmEq.conv (.fhcom_nil (r := r) (r' := r') hA0 hu huEq hb hbEq) hTyEq
                                  exact ⟨hstep, (hstep.hasTypes hSig).2⟩
                              | false =>
                                  simp only [hbot, Bool.false_eq_true, ↓reduceIte] at h
                                  obtain ⟨u', hu_ok, h⟩ := CheckOutcome.bind_ok h
                                  obtain ⟨huEq, _⟩ := whnfTm_sound hSig fuel true hu hu_ok
                                  cases u' with
                                  | nil =>
                                      cases h
                                      have hstep := TmEq.conv (.fhcom_nil (r := r) (r' := r') hA0 hu huEq hb hbEq) hTyEq
                                      exact ⟨hstep, (hstep.hasTypes hSig).2⟩
                                  | _ => cases h; exact ⟨.refl ht, ht⟩
                          | cons bh bt =>
                              dsimp only at h
                              cases hbot : entailsDec (d + 1) (φ.dshift :: Φ.dshift) .cbot with
                              | true =>
                                  simp only [hbot, ↓reduceIte] at h
                                  have hstep := fhcom_cons_bot_step (r' := r') hSig hA0 hu hb hbEq hb' hcap
                                    (entailsDec_sound _ .cbot hbot) hTyEq
                                  exact whnf_step hSig hstep (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
                              | false =>
                                  simp only [hbot, Bool.false_eq_true, ↓reduceIte] at h
                                  obtain ⟨u', hu_ok, h⟩ := CheckOutcome.bind_ok h
                                  obtain ⟨huEq, hu'⟩ := whnfTm_sound hSig fuel true hu hu_ok
                                  cases u' with
                                  | cons uh ut =>
                                      dsimp only at h
                                      have hstep := fhcom_cons_step (r' := r') hSig hA0 hu huEq hu' hb hbEq hb' hcap hTyEq
                                      exact whnf_step hSig hstep (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
                                  | _ => cases h; exact ⟨.refl ht, ht⟩
                          | _ => cases h; exact ⟨.refl ht, ht⟩
                  | _ => cases h; exact ⟨.refl ht, ht⟩
      | cGlue φ u e b =>
          simp only [whnfTm] at h
          obtain ⟨l, hu, hb, he, hTyEq⟩ := ht.inv_cGlue hSig
          split at h
          · next hφ =>
              have hstep : TmEq S Φ Γ (.cGlue φ u e b) u T :=
                .conv (.cGlue_face (entailsDec_sound Φ φ hφ) hu hb he) hTyEq
              exact whnf_step hSig hstep (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          · cases h; exact ⟨.refl ht, ht⟩
      | glueTm φ U e B u a =>
          simp only [whnfTm] at h
          obtain ⟨hU, hB, he, hu, ha, hbd, hTyEq⟩ := ht.inv_glueTm hSig
          split at h
          · next hφ =>
              have hstep : TmEq S Φ Γ (.glueTm φ U e B u a) u T :=
                .conv (.glueTm_face (entailsDec_sound Φ φ hφ) hU hB he hu ha hbd) hTyEq
              exact whnf_step hSig hstep (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          · cases h; exact ⟨.refl ht, ht⟩
      | unglue φ e B g =>
          simp only [whnfTm] at h
          obtain ⟨U, hU, hB, he, hg, hTyEq⟩ := ht.inv_unglue hSig
          split at h
          · next hφ =>
              have hstep : TmEq S Φ Γ (.unglue φ e B g) (.app (.fst e) g) T :=
                .conv (.unglue_face (entailsDec_sound Φ φ hφ) hU hB he hg) hTyEq
              exact whnf_step hSig hstep (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          · obtain ⟨g', hg_ok, h⟩ := CheckOutcome.bind_ok h
            obtain ⟨hgEq, hg'⟩ := whnfTm_sound hSig fuel true hg hg_ok
            have hCong : TmEq S Φ Γ (.unglue φ e B g) (.unglue φ e B g') T :=
              .conv (.unglue_cong (CofEq.refl Φ φ) hU (.refl hB) (.refl he) hgEq) hTyEq
            cases g' with
            | glueTm φ' U' e' B' u' a' =>
                dsimp only at h
                split at h
                · next hmatch =>
                    rcases hmatch with ⟨rfl, rfl, rfl⟩
                    obtain ⟨hU', hB', he', hu', ha', hbd', _⟩ := hg'.inv_glueTm hSig
                    have hBeta : TmEq S Φ Γ (.unglue φ e B (.glueTm φ U' e B u' a')) a' T :=
                      .conv (.unglue_beta hU' hB' he' hu' ha' hbd') hTyEq
                    exact whnf_step hSig (hCong.trans hBeta)
                      (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
                · cases h; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
            | _ => cases h; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
      | lift a =>
          simp only [whnfTm] at h
          obtain ⟨l, ha, hTyEq⟩ := ht.inv_lift hSig
          obtain ⟨a', ha_ok, h⟩ := CheckOutcome.bind_ok h
          obtain ⟨haEq, ha'⟩ := whnfTm_sound hSig fuel true ha ha_ok
          have hCong : TmEq S Φ Γ (.lift a) (.lift a') T :=
            .conv (.lift_cong haEq) hTyEq
          cases a' with
          | cEmpty l' =>
              cases h
              have hU := ha'.inv_cEmpty hSig
              have hstep := hCong.trans (.conv (.lift_cEmpty l' ha'.ctxWf) ((TyEq.u_succ_cong hU).trans hTyEq))
              exact ⟨hstep, (hstep.hasTypes hSig).2⟩
          | cUnit l' =>
              cases h
              have hU := ha'.inv_cUnit hSig
              have hstep := hCong.trans (.conv (.lift_cUnit l' ha'.ctxWf) ((TyEq.u_succ_cong hU).trans hTyEq))
              exact ⟨hstep, (hstep.hasTypes hSig).2⟩
          | cBool l' =>
              cases h
              have hU := ha'.inv_cBool hSig
              have hstep := hCong.trans (.conv (.lift_cBool l' ha'.ctxWf) ((TyEq.u_succ_cong hU).trans hTyEq))
              exact ⟨hstep, (hstep.hasTypes hSig).2⟩
          | cNat l' =>
              cases h
              have hU := ha'.inv_cNat hSig
              have hstep := hCong.trans (.conv (.lift_cNat l' ha'.ctxWf) ((TyEq.u_succ_cong hU).trans hTyEq))
              exact ⟨hstep, (hstep.hasTypes hSig).2⟩
          | cU l' j =>
              cases h
              obtain ⟨hjl, hU⟩ := ha'.inv_cU hSig
              have hstep := hCong.trans (.conv (.lift_cU hjl ha'.ctxWf) ((TyEq.u_succ_cong hU).trans hTyEq))
              exact ⟨hstep, (hstep.hasTypes hSig).2⟩
          | cSum x y =>
              cases h
              obtain ⟨_, _, hx, hy, hU⟩ := ha'.inv_cSum hSig
              have hstep := hCong.trans (.conv (.lift_cSum hx hy) ((TyEq.u_succ_cong hU).trans hTyEq))
              exact ⟨hstep, (hstep.hasTypes hSig).2⟩
          | cPi x y =>
              cases h
              obtain ⟨_, _, hx, hy, hU⟩ := ha'.inv_cPi hSig
              have hstep := hCong.trans (.conv (.lift_cPi hx hy) ((TyEq.u_succ_cong hU).trans hTyEq))
              exact ⟨hstep, (hstep.hasTypes hSig).2⟩
          | cSigma x y =>
              cases h
              obtain ⟨_, _, hx, hy, hU⟩ := ha'.inv_cSigma hSig
              have hstep := hCong.trans (.conv (.lift_cSigma hx hy) ((TyEq.u_succ_cong hU).trans hTyEq))
              exact ⟨hstep, (hstep.hasTypes hSig).2⟩
          | cPathP x x0 x1 =>
              cases h
              obtain ⟨_, hx, hx0, hx1, hU⟩ := ha'.inv_cPathP hSig
              have hstep := hCong.trans (.conv (.lift_cPathP hx hx0 hx1) ((TyEq.u_succ_cong hU).trans hTyEq))
              exact ⟨hstep, (hstep.hasTypes hSig).2⟩
          | cGlue φ u e b =>
              obtain ⟨_, hu, hb, he, hU⟩ := ha'.inv_cGlue hSig
              have hstep := hCong.trans (.conv (.lift_cGlue hu hb he) ((TyEq.u_succ_cong hU).trans hTyEq))
              exact whnf_step hSig hstep (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          | cList x =>
              cases h
              obtain ⟨_, hx, hU⟩ := ha'.inv_cList hSig
              have hstep := hCong.trans (.conv (.lift_cList hx) ((TyEq.u_succ_cong hU).trans hTyEq))
              exact ⟨hstep, (hstep.hasTypes hSig).2⟩
          | cS1 l' =>
              cases h
              have hU := ha'.inv_cS1 hSig
              have hstep := hCong.trans (.conv (.lift_cS1 l' ha'.ctxWf) ((TyEq.u_succ_cong hU).trans hTyEq))
              exact ⟨hstep, (hstep.hasTypes hSig).2⟩
          | cSusp x =>
              cases h
              obtain ⟨_, hx, hU⟩ := ha'.inv_cSusp hSig
              have hstep := hCong.trans (.conv (.lift_cSusp hx) ((TyEq.u_succ_cong hU).trans hTyEq))
              exact ⟨hstep, (hstep.hasTypes hSig).2⟩
          | cTrunc x =>
              cases h
              obtain ⟨_, hx, hU⟩ := ha'.inv_cTrunc hSig
              have hstep := hCong.trans (.conv (.lift_cTrunc hx) ((TyEq.u_succ_cong hU).trans hTyEq))
              exact ⟨hstep, (hstep.hasTypes hSig).2⟩
          | cId x x0 x1 =>
              cases h
              obtain ⟨_, hx, hx0, hx1, hU⟩ := ha'.inv_cId hSig
              have hstep := hCong.trans (.conv (.lift_cId hx hx0 hx1) ((TyEq.u_succ_cong hU).trans hTyEq))
              exact ⟨hstep, (hstep.hasTypes hSig).2⟩
          | _ =>
              cases h; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
      | var _ | tt | true | false | zero | natLit _ | succ _ | inl _ | inr _
      | lam _ _ | pair _ _ | plam _ | abort
      | cEmpty _ | cUnit _ | cBool _ | cNat _ | cU _ _
      | cSum _ _ | cPi _ _ | cSigma _ _ | cPathP _ _ _
      | nil | cons _ _ | cList _ | base | cS1 _
      | north | south | cSusp _ | inTrunc _ | cTrunc _
      | idIn _ _ | cId _ _ _ =>
          cases h; exact ⟨.refl ht, ht⟩
end


end Feijoa.Kernel
