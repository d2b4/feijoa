import Feijoa.Rules
import Feijoa.Syntax.FastSubst
import Feijoa.Syntax.LvlSubst
import Feijoa.Kernel.Cof
import Feijoa.Kernel.Eval.Base
import Feijoa.Kernel.Eval.SideSound

namespace Feijoa.Kernel

open Feijoa.Syntax
open Feijoa.Rules

private theorem faceCtx_dsubst1_dshift {d : Nat} (Φ : FaceCtx d) (r : Dim d) :
    Φ.dshift.dsubst (DSub.single r) = Φ := by
  induction Φ with
  | nil => rfl
  | cons ψ Φ ih =>
      change (ψ.dshift.dsubst1 r) :: (FaceCtx.dsubst (DSub.single r) (FaceCtx.dshift Φ)) = _
      rw [Cof.dsubst1_dshift, ih]

theorem dshift_tyDown0 {d n : Nat} {A : Ty (d + 1) n} {A0 : Ty d n}
    (h : tyDown0 A = some A0) : A0.dshift = A := by
  simp only [tyDown0] at h
  split at h
  · rename_i hA
    cases h
    rw [Ty.beqFast_eq, decide_eq_true_eq] at hA
    rw [← Ty.dshiftFast_eq]
    exact hA
  · cases h

theorem cofEntails_bot_down {d : Nat} {Φ : FaceCtx d} {φ : Cof d}
    (h : CofEntails (φ.dshift :: Φ.dshift) .cbot) : CofEntails (φ :: Φ) .cbot := by
  have h1 := h.dsubst (DSub.single .zero)
  have hΦ : FaceCtx.dsubst (DSub.single .zero) (φ.dshift :: Φ.dshift) = φ :: Φ := by
    change (φ.dshift.dsubst1 .zero) :: (Φ.dshift.dsubst (DSub.single .zero)) = φ :: Φ
    rw [Cof.dsubst1_dshift, faceCtx_dsubst1_dshift]
  rw [hΦ] at h1
  exact h1

theorem faceEntails_of_entails {d : Nat} {Φ : FaceCtx d} {φ : Cof d}
    (h : CofEntails Φ φ) : FaceEntails Φ (φ :: Φ) := by
  intro χ hm
  cases hm with
  | head => exact h
  | tail _ h' => exact .hyp h'


theorem decodeIfF3Ty_sound {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {wTy : Ty d n → CheckOutcome (Ty d n)}
    (hwTy : ∀ {A A' : Ty d n}, TyWf S Φ Γ A → wTy A = .ok A' → TyEq S Φ Γ A A' ∧ TyWf S Φ Γ A') :
    ∀ {A A' : Ty d n}, TyWf S Φ Γ A → decodeIfF3Ty wTy A = .ok A' →
    TyEq S Φ Γ A A' ∧ TyWf S Φ Γ A'
  | .el _, _, hA, h => hwTy hA h
  | .glue _ _ _ _, _, hA, h => hwTy hA h
  | .leaf _, _, hA, h | .unOp _ _, _, hA, h | .sum _ _, _, hA, h | .binder _ _ _, _, hA, h
  | .pathP _ _ _, _, hA, h | .id _ _ _, _, hA, h | .quot _ _, _, hA, h
  | .pushout _ _ _ _ _, _, hA, h => by
      cases h; exact ⟨.refl hA, hA⟩


theorem synthNeutralTyWith_sound {S : Sig} (hSig : SigWf S)
    {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {wTy : Ty d n → CheckOutcome (Ty d n)}
    (hwTy : ∀ {A A' : Ty d n}, TyWf S Φ Γ A → wTy A = .ok A' → TyEq S Φ Γ A A' ∧ TyWf S Φ Γ A') :
    ∀ {t : Tm d n} {T T' : Ty d n},
      HasType S Φ Γ t T →
      synthNeutralTyWith wTy S Γ t = .ok (some T') →
      TyEq S Φ Γ T' T
  | .var _, _, _, ht, hs => by
      simp only [synthNeutralTyWith, Ctx.lookupFast_eq, CheckOutcome.ok.injEq, Option.some.injEq] at hs
      subst hs; exact ht.inv_var hSig
  | .const _ _, _, _, ht, hs => by
      obtain ⟨decl, hc, hlen, hEq⟩ := ht.inv_const hSig
      simp only [synthNeutralTyWith, hc, Option.bind_some, hlen, ↓reduceIte,
        Ty.closedShiftFast_eq, CheckOutcome.ok.injEq, Option.some.injEq] at hs
      subst hs; exact hEq
  | .emptyRec _ _, _, _, ht, hs => by
      simp only [synthNeutralTyWith, Ty.tsubst1Fast_eq, CheckOutcome.ok.injEq, Option.some.injEq] at hs
      subst hs; exact (ht.inv_emptyRec hSig).2.2
  | .boolRec _ _ _ _, _, _, ht, hs => by
      simp only [synthNeutralTyWith, Ty.tsubst1Fast_eq, CheckOutcome.ok.injEq, Option.some.injEq] at hs
      subst hs; exact (ht.inv_boolRec hSig).2.2.2.2
  | .natRec _ _ _ _, _, _, ht, hs => by
      simp only [synthNeutralTyWith, Ty.tsubst1Fast_eq, CheckOutcome.ok.injEq, Option.some.injEq] at hs
      subst hs; exact (ht.inv_natRec hSig).2.2.2.2
  | .sumRec _ _ _ _, _, _, ht, hs => by
      simp only [synthNeutralTyWith, Ty.tsubst1Fast_eq, CheckOutcome.ok.injEq, Option.some.injEq] at hs
      subst hs
      obtain ⟨_, _, _, _, _, _, _, _, hEq⟩ := ht.inv_sumRec hSig
      exact hEq
  | .listRec _ _ _ _, _, _, ht, hs => by
      simp only [synthNeutralTyWith, Ty.tsubst1Fast_eq, CheckOutcome.ok.injEq, Option.some.injEq] at hs
      subst hs
      obtain ⟨_, _, _, _, _, _, hEq⟩ := ht.inv_listRec hSig
      exact hEq
  | .s1Rec _ _ _ _, _, _, ht, hs => by
      simp only [synthNeutralTyWith, Ty.tsubst1Fast_eq, CheckOutcome.ok.injEq, Option.some.injEq] at hs
      subst hs
      obtain ⟨_, _, _, _, _, _, hEq⟩ := ht.inv_s1Rec hSig
      exact hEq
  | .suspRec _ _ _ _ _, _, _, ht, hs => by
      simp only [synthNeutralTyWith, Ty.tsubst1Fast_eq, CheckOutcome.ok.injEq, Option.some.injEq] at hs
      subst hs
      obtain ⟨_, _, _, _, _, _, _, _, _, hEq⟩ := ht.inv_suspRec hSig
      exact hEq
  | .truncRec _ _ _ _, _, _, ht, hs => by
      simp only [synthNeutralTyWith, Ty.tsubst1Fast_eq, CheckOutcome.ok.injEq, Option.some.injEq] at hs
      subst hs
      obtain ⟨_, _, _, _, _, _, hEq⟩ := ht.inv_truncRec hSig
      exact hEq
  | .idRec A a0 C dTerm e, _, _, ht, hs => by
      obtain ⟨a1, hA, h0, hC, _, he, hEq⟩ := ht.inv_idRec hSig
      simp only [synthNeutralTyWith] at hs
      obtain ⟨mTe, hse, hs⟩ := CheckOutcome.bind_ok hs
      cases mTe with
      | none => cases hs
      | some Te =>
          obtain ⟨Te', hwh, hs⟩ := CheckOutcome.bind_ok hs
          have hTeEq := synthNeutralTyWith_sound hSig hwTy he hse
          obtain ⟨hWhEq, _⟩ := decodeIfF3Ty_sound hwTy (hTeEq.tyWfs hSig).1 hwh
          cases Te' with
          | id A' a0' a1' =>
              cases hs; unfold_fast
              have hIdEq : TyEq S Φ Γ (.id A' a0' a1') (.id A a0 a1) := hWhEq.sym.trans hTeEq
              have hAA : TyEq S Φ Γ A' A := .id_inj_ty hIdEq
              have h11 : TmEq S Φ Γ a1' a1 A := .conv (.id_inj_right hIdEq) hAA
              have ha1' : HasType S Φ Γ a1' A := (h11.hasTypes hSig).1
              have he' : HasType S Φ Γ e (.id A a0 a1') :=
                .conv he (.id (.refl hA) (.refl h0) h11.sym)
              have hCeq : TyEq S Φ Γ (C.tsubst2 a1' e) (C.tsubst2 a1 e) :=
                TyEq.tsubst2_cong hA.ctxWf hC ha1' (by rw [ty_id_motive_tsubst1]; exact he')
                  h11 (by rw [ty_id_motive_tsubst1]; exact .refl he')
              exact hCeq.trans hEq
          | _ => cases hs
  | .quotRec _ _ _ _ _, _, _, ht, hs => by
      simp only [synthNeutralTyWith, Ty.tsubst1Fast_eq, CheckOutcome.ok.injEq, Option.some.injEq] at hs
      subst hs
      obtain ⟨_, _, _, _, _, _, _, _, _, hEq⟩ := ht.inv_quotRec hSig
      exact hEq
  | .pushoutRec _ _ _ _ _, _, _, ht, hs => by
      simp only [synthNeutralTyWith, Ty.tsubst1Fast_eq, CheckOutcome.ok.injEq, Option.some.injEq] at hs
      subst hs
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hEq⟩ := ht.inv_pushoutRec hSig
      exact hEq
  | .coeHit A _ _ _, _, _, ht, hs => by
      match A, ht, hs with
      | .unOp .susp _, ht, hs =>
          simp only [synthNeutralTyWith, Ty.dsubst1Fast_eq, CheckOutcome.ok.injEq, Option.some.injEq] at hs
          subst hs
          exact (ht.inv_coeSusp hSig).2.2
      | .unOp .trunc _, ht, hs =>
          simp only [synthNeutralTyWith, Ty.dsubst1Fast_eq, CheckOutcome.ok.injEq, Option.some.injEq] at hs
          subst hs
          exact (ht.inv_coeTrunc hSig).2.2
      | .id _ _ _, ht, hs =>
          simp only [synthNeutralTyWith, Ty.dsubst1Fast_eq, Tm.dsubst1Fast_eq,
            CheckOutcome.ok.injEq, Option.some.injEq] at hs
          subst hs
          exact (ht.inv_coeId hSig).2.2.2.2
      | .quot _ _, ht, hs =>
          simp only [synthNeutralTyWith, Ty.dsubst1Fast_eq, CheckOutcome.ok.injEq, Option.some.injEq] at hs
          subst hs
          exact (ht.inv_coeQuot hSig).2.2.2
      | .pushout _ _ _ _ _, ht, hs =>
          simp only [synthNeutralTyWith, Ty.dsubst1Fast_eq, Tm.dsubst1Fast_eq,
            CheckOutcome.ok.injEq, Option.some.injEq] at hs
          subst hs
          exact (ht.inv_coePushout hSig).2.2.2.2.2.2
      | .leaf _, _, hs | .unOp .list _, _, hs | .sum _ _, _, hs | .binder _ _ _, _, hs
      | .pathP _ _ _, _, hs | .el _, _, hs | .glue _ _ _ _, _, hs =>
          cases hs
  | .app f u, _, _, ht, hs => by
      obtain ⟨A, B, hf, hu, hEq⟩ := ht.inv_app hSig
      simp only [synthNeutralTyWith] at hs
      obtain ⟨mTf, hsf, hs⟩ := CheckOutcome.bind_ok hs
      cases mTf with
      | none => cases hs
      | some Tf =>
          obtain ⟨Tf', hwh, hs⟩ := CheckOutcome.bind_ok hs
          have hTfEq := synthNeutralTyWith_sound hSig hwTy hf hsf
          obtain ⟨hWhEq, _⟩ := decodeIfF3Ty_sound hwTy (hTfEq.tyWfs hSig).1 hwh
          cases Tf' with
          | binder op A' B' =>
              cases op with
              | pi =>
                  cases hs; unfold_fast
                  have hPiEq : TyEq S Φ Γ (.pi A' B') (.pi A B) := hWhEq.sym.trans hTfEq
                  obtain ⟨hAA', hBB'⟩ := hPiEq.pi_inj hSig
                  have hu' : HasType S Φ Γ u A' := .conv hu hAA'.sym
                  exact (hBB'.tsubst1 hu.ctxWf hu').trans hEq
              | sigma => cases hs
          | _ => cases hs
  | .fst p, _, _, ht, hs => by
      obtain ⟨A, B, hp, hEq⟩ := ht.inv_fst hSig
      simp only [synthNeutralTyWith] at hs
      obtain ⟨mTp, hsp, hs⟩ := CheckOutcome.bind_ok hs
      cases mTp with
      | none => cases hs
      | some Tp =>
          obtain ⟨Tp', hwh, hs⟩ := CheckOutcome.bind_ok hs
          have hTpEq := synthNeutralTyWith_sound hSig hwTy hp hsp
          obtain ⟨hWhEq, _⟩ := decodeIfF3Ty_sound hwTy (hTpEq.tyWfs hSig).1 hwh
          cases Tp' with
          | binder op A' B' =>
              cases op with
              | sigma =>
                  have hSigEq : TyEq S Φ Γ (.sigma A' B') (.sigma A B) := hWhEq.sym.trans hTpEq
                  cases hs
                  exact (hSigEq.sigma_inj hSig).1.trans hEq
              | pi => cases hs
          | _ => cases hs
  | .snd p, _, _, ht, hs => by
      obtain ⟨A, B, hp, hEq⟩ := ht.inv_snd hSig
      simp only [synthNeutralTyWith] at hs
      obtain ⟨mTp, hsp, hs⟩ := CheckOutcome.bind_ok hs
      cases mTp with
      | none => cases hs
      | some Tp =>
          obtain ⟨Tp', hwh, hs⟩ := CheckOutcome.bind_ok hs
          have hTpEq := synthNeutralTyWith_sound hSig hwTy hp hsp
          obtain ⟨hWhEq, _⟩ := decodeIfF3Ty_sound hwTy (hTpEq.tyWfs hSig).1 hwh
          cases Tp' with
          | binder op A' B' =>
              cases op with
              | sigma =>
                  cases hs; unfold_fast
                  have hSigEq : TyEq S Φ Γ (.sigma A' B') (.sigma A B) := hWhEq.sym.trans hTpEq
                  obtain ⟨hAA', hBB'⟩ := hSigEq.sigma_inj hSig
                  have hfst : HasType S Φ Γ (.fst p) A' := .conv (.fst hp) hAA'.sym
                  exact (hBB'.tsubst1 hp.ctxWf hfst).trans hEq
              | pi => cases hs
          | _ => cases hs
  | .papp p r, _, _, ht, hs => by
      obtain ⟨A, a0, a1, hp, hEq⟩ := ht.inv_papp hSig
      simp only [synthNeutralTyWith] at hs
      obtain ⟨mTp, hsp, hs⟩ := CheckOutcome.bind_ok hs
      cases mTp with
      | none => cases hs
      | some Tp =>
          obtain ⟨Tp', hwh, hs⟩ := CheckOutcome.bind_ok hs
          have hTpEq := synthNeutralTyWith_sound hSig hwTy hp hsp
          obtain ⟨hWhEq, _⟩ := decodeIfF3Ty_sound hwTy (hTpEq.tyWfs hSig).1 hwh
          cases Tp' with
          | pathP A' a0' a1' =>
              cases hs; unfold_fast
              have hPathEq : TyEq S Φ Γ (.pathP A' a0' a1') (.pathP A a0 a1) := hWhEq.sym.trans hTpEq
              exact ((hPathEq.pathP_inj hSig).dsubst1 r).trans hEq
          | _ => cases hs
  | .com _ _ _ _ _ _, _, _, ht, hs => by
      simp only [synthNeutralTyWith, Ty.dsubst1Fast_eq, CheckOutcome.ok.injEq, Option.some.injEq] at hs
      subst hs; exact (ht.inv_com hSig).2.2.2.2
  | .fhcom _ _ _ _ _ _, _, _, ht, hs => by
      simp only [synthNeutralTyWith, CheckOutcome.ok.injEq, Option.some.injEq] at hs
      subst hs; exact (ht.inv_fhcom hSig).2.2.2.2.2
  | .ann _ _, _, _, ht, hs => by
      simp only [synthNeutralTyWith, CheckOutcome.ok.injEq, Option.some.injEq] at hs
      subst hs; exact (ht.inv_ann hSig).2.2
  | .cEmpty _, _, _, ht, hs => by
      simp only [synthNeutralTyWith, CheckOutcome.ok.injEq, Option.some.injEq] at hs
      subst hs; exact ht.inv_cEmpty hSig
  | .cUnit _, _, _, ht, hs => by
      simp only [synthNeutralTyWith, CheckOutcome.ok.injEq, Option.some.injEq] at hs
      subst hs; exact ht.inv_cUnit hSig
  | .cBool _, _, _, ht, hs => by
      simp only [synthNeutralTyWith, CheckOutcome.ok.injEq, Option.some.injEq] at hs
      subst hs; exact ht.inv_cBool hSig
  | .cNat _, _, _, ht, hs => by
      simp only [synthNeutralTyWith, CheckOutcome.ok.injEq, Option.some.injEq] at hs
      subst hs; exact ht.inv_cNat hSig
  | .cS1 _, _, _, ht, hs => by
      simp only [synthNeutralTyWith, CheckOutcome.ok.injEq, Option.some.injEq] at hs
      subst hs; exact ht.inv_cS1 hSig
  | .cU _ _, _, _, ht, hs => by
      simp only [synthNeutralTyWith, CheckOutcome.ok.injEq, Option.some.injEq] at hs
      subst hs; exact (ht.inv_cU hSig).2
  | .glueTm _ _ _ _ _ _, _, _, ht, hs => by
      simp only [synthNeutralTyWith, CheckOutcome.ok.injEq, Option.some.injEq] at hs
      subst hs; exact (ht.inv_glueTm hSig).2.2.2.2.2.2
  | .unglue _ _ _ _, _, _, ht, hs => by
      simp only [synthNeutralTyWith, CheckOutcome.ok.injEq, Option.some.injEq] at hs
      subst hs
      obtain ⟨_, _, _, _, _, hEq⟩ := ht.inv_unglue hSig
      exact hEq
  | .tt, _, _, _, hs | .true, _, _, _, hs | .false, _, _, _, hs | .zero, _, _, _, hs
  | .natLit _, _, _, _, hs
  | .succ _, _, _, _, hs | .inl _, _, _, _, hs | .inr _, _, _, _, hs | .lam _ _, _, _, _, hs
  | .pair _ _, _, _, _, hs | .plam _, _, _, _, hs | .abort, _, _, _, hs
  | .split _ _ _ _, _, _, _, hs
  | .cSum _ _, _, _, _, hs | .cPi _ _, _, _, _, hs | .cSigma _ _, _, _, _, hs
  | .cPathP _ _ _, _, _, _, hs | .cGlue _ _ _ _, _, _, _, hs | .lift _, _, _, _, hs
  | .nil, _, _, _, hs | .cons _ _, _, _, _, hs | .cList _, _, _, _, hs
  | .base, _, _, _, hs | .loop _, _, _, _, hs
  | .north, _, _, _, hs | .south, _, _, _, hs | .merid _ _, _, _, _, hs | .cSusp _, _, _, _, hs
  | .inTrunc _, _, _, _, hs | .squash _ _ _, _, _, _, hs | .cTrunc _, _, _, _, hs
  | .idIn _ _, _, _, _, hs | .cId _ _ _, _, _, _, hs
  | .quotIn _, _, _, _, hs | .quotEq _ _ _ _, _, _, _, hs
  | .quotTrunc _ _ _ _ _ _, _, _, _, hs | .cQuot _ _, _, _, _, hs
  | .inlP _, _, _, _, hs | .inrP _, _, _, _, hs
  | .glueP _ _ _ _, _, _, _, hs | .cPushout _ _ _ _ _, _, _, _, hs => by
      cases hs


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

theorem mkApps_hasType_inv {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {head : Tm d n} {args : List (Tm d n)} {T : Ty d n}
    (ht : HasType S Φ Γ (mkApps head args) T) :
    ∃ Th, HasType S Φ Γ head Th ∧
      ∀ {head'}, TmEq S Φ Γ head head' Th → TmEq S Φ Γ (mkApps head args) (mkApps head' args) T := by
  induction args generalizing head with
  | nil => exact ⟨T, ht, fun h => h⟩
  | cons u us ih =>
      obtain ⟨Th1, hApp, hLift⟩ := ih ht
      obtain ⟨A, B, hf, hu, hTyEq⟩ := hApp.inv_app hSig
      exact ⟨.pi A B, hf, fun hEq => hLift (.conv (.app_cong hEq (.refl hu)) hTyEq)⟩

theorem betaSpineStep_sound {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} :
    ∀ {k : Nat} (body : Tm d (n + k)) (acc : Array (Tm d n)) (hlen : acc.size = k)
      (args : List (Tm d n)) {T : Ty d n} {red : Tm d n} {rem : List (Tm d n)},
      HasType S Φ Γ (mkApps (body.tsubst (TSub.spine acc hlen)) args) T →
      betaSpineStep body acc hlen args = some (red, rem) →
      TmEq S Φ Γ (mkApps (body.tsubst (TSub.spine acc hlen)) args) (mkApps red rem) T
  | k, body, acc, hlen, [], T, red, rem, ht, hstep => by
      simp only [betaSpineStep] at hstep
      cases k with
      | zero => cases hstep
      | succ k' =>
          simp only [Tm.tsubstFast_eq, FastTSub.toTSub] at hstep
          injection hstep with hpair
          injection hpair with hred hrem
          subst hred; subst hrem
          exact .refl ht
  | k, body, acc, hlen, u :: us, T, red, rem, ht, hstep => by
      simp only [betaSpineStep] at hstep
      split at hstep
      · next A b =>
          simp only [Tm.tsubst] at ht
          obtain ⟨Th, hApp, hLift⟩ :=
            mkApps_hasType_inv hSig (head := .app (.lam _ _) u) (args := us) ht
          obtain ⟨A0, B0, hLamTy, hu, hTyEq⟩ := hApp.inv_app hSig
          obtain ⟨B', hA', hbody, hPiEq⟩ := hLamTy.inv_lam hSig
          obtain ⟨hA'A0, hB'B0⟩ := hPiEq.pi_inj hSig
          have hu' : HasType S Φ Γ u (A.tsubst (TSub.spine acc hlen)) := .conv hu hA'A0.sym
          have hBeta : TmEq S Φ Γ
              (.app (.lam (A.tsubst (TSub.spine acc hlen)) (b.tsubst (TSub.lift (TSub.spine acc hlen)))) u)
              ((b.tsubst (TSub.lift (TSub.spine acc hlen))).tsubst1 u)
              (B'.tsubst1 u) := .pi_beta hA' hbody hu'
          have hBConv : TyEq S Φ Γ (B'.tsubst1 u) Th :=
            (hB'B0.tsubst1 hu.ctxWf hu').trans hTyEq
          rw [Tm.tsubst_spine_push] at hBeta
          have hStep1 : TmEq S Φ Γ
              (mkApps (.app (.lam (A.tsubst (TSub.spine acc hlen))
                (b.tsubst (TSub.lift (TSub.spine acc hlen)))) u) us)
              (mkApps (b.tsubst (TSub.spine (k := k + 1) (acc.push u) (by simp [hlen]))) us) T :=
            hLift (.conv hBeta hBConv)
          have htNext := (hStep1.hasTypes hSig).2
          have hRest := betaSpineStep_sound hSig (k := k + 1) b (acc.push u) (by simp [hlen]) us htNext hstep
          exact hStep1.trans hRest
      · cases k with
        | zero => cases hstep
        | succ k' =>
            simp only [Tm.tsubstFast_eq, FastTSub.toTSub] at hstep
            injection hstep with hpair
            injection hpair with hred hrem
            subst hred; subst hrem
            exact .refl ht

/-- Helper: given a single step `TmEq S Φ Γ t mid T`, compose with an IH call on `mid`. -/
private theorem whnf_step {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t mid t' : Tm d n} {T : Ty d n}
    (hstep : TmEq S Φ Γ t mid T)
    (ih : HasType S Φ Γ mid T → TmEq S Φ Γ mid t' T ∧ HasType S Φ Γ t' T) :
    TmEq S Φ Γ t t' T ∧ HasType S Φ Γ t' T := by
  have hmid := (hstep.hasTypes hSig).2
  let ⟨heq, ht'⟩ := ih hmid
  exact ⟨hstep.trans heq, ht'⟩

/-- Replacing an unreachable tube by `abort` (`liveTube`) keeps the composition's premises and
    its value (issue #493). -/
private theorem com_liveTube {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d} {u : Tm (d + 1) n} {b : Tm d n}
    (hA : TyWf S Φ.dshift Γ.dshift A)
    (hu : HasType S (φ.dshift :: Φ.dshift) Γ.dshift u A)
    (hb : HasType S Φ Γ b (A.dsubst1 r))
    (hcap : TmEq S (φ :: Φ) Γ (u.dsubst1 r) b (A.dsubst1 r)) :
    HasType S (φ.dshift :: Φ.dshift) Γ.dshift (liveTube Φ φ u) A ∧
      TmEq S (φ :: Φ) Γ ((liveTube Φ φ u).dsubst1 r) b (A.dsubst1 r) ∧
      TmEq S Φ Γ (.com A r r' φ u b) (.com A r r' φ (liveTube Φ φ u) b) (A.dsubst1 r') := by
  unfold liveTube
  split
  · next h =>
      have hbot : CofEntails (φ :: Φ) .cbot := entailsDec_sound _ .cbot h
      have hbot' : CofEntails (φ.dshift :: Φ.dshift) .cbot := hbot.dshift
      have hab : HasType S (φ.dshift :: Φ.dshift) Γ.dshift .abort A := .abort hbot' (hA.faceCons _)
      exact ⟨hab,
        .absurd hbot (.abort hbot ((hA.dsubst1 r).faceCons _)) (hb.faceCons _),
        .com_cong (.refl hA) (.refl r) (.refl r') (CofEq.refl Φ φ) (.absurd hbot' hu hab)
          (.refl hb) hcap⟩
  · exact ⟨hu, hcap, .refl (.com hA hu hb hcap)⟩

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
    | fuel + 1, _, _, Φ, Γ, .el a, A', hA, h => by
        simp only [whnfTy] at h
        obtain ⟨a', ha_ok, h⟩ := CheckOutcome.bind_ok h
        cases hA with
        | el ha =>
            obtain ⟨haEq, ha'⟩ := whnfTm_sound hSig fuel true ha ha_ok
            have hCong : TyEq S Φ Γ (.el a) (.el a') := .el_cong haEq
            split at h
            · next l' =>
                cases h
                have hstep := hCong.trans (.el_cEmpty l' ha'.ctxWf)
                exact ⟨hstep, (hstep.tyWfs hSig).2⟩
            · next l' =>
                cases h
                have hstep := hCong.trans (.el_cUnit l' ha'.ctxWf)
                exact ⟨hstep, (hstep.tyWfs hSig).2⟩
            · next l' =>
                cases h
                have hstep := hCong.trans (.el_cBool l' ha'.ctxWf)
                exact ⟨hstep, (hstep.tyWfs hSig).2⟩
            · next l' =>
                cases h
                have hstep := hCong.trans (.el_cNat l' ha'.ctxWf)
                exact ⟨hstep, (hstep.tyWfs hSig).2⟩
            · next l' j =>
                cases h
                have hstep := hCong.trans (.el_cU (ha'.inv_cU hSig).1 ha'.ctxWf)
                exact ⟨hstep, (hstep.tyWfs hSig).2⟩
            · next x y =>
                cases h
                obtain ⟨_, _, hx, hy, _⟩ := ha'.inv_cSum hSig
                have hstep := hCong.trans (.el_cSum hx hy)
                exact ⟨hstep, (hstep.tyWfs hSig).2⟩
            · next x y =>
                cases h
                obtain ⟨_, _, hx, hy, _⟩ := ha'.inv_cPi hSig
                have hstep := hCong.trans (.el_cPi hx hy)
                exact ⟨hstep, (hstep.tyWfs hSig).2⟩
            · next x y =>
                cases h
                obtain ⟨_, _, hx, hy, _⟩ := ha'.inv_cSigma hSig
                have hstep := hCong.trans (.el_cSigma hx hy)
                exact ⟨hstep, (hstep.tyWfs hSig).2⟩
            · next x x0 x1 =>
                cases h
                obtain ⟨_, hx, hx0, hx1, _⟩ := ha'.inv_cPathP hSig
                have hstep := hCong.trans (.el_cPathP hx hx0 hx1)
                exact ⟨hstep, (hstep.tyWfs hSig).2⟩
            · next φ t e b =>
                obtain ⟨_, ht, hb, he, _⟩ := ha'.inv_cGlue hSig
                exact whnfTy_step hSig (hCong.trans (.el_cGlue ht hb he))
                  (fun hm => whnfTy_sound hSig fuel hm h)
            · next x =>
                cases h
                obtain ⟨_, hx, _⟩ := ha'.inv_cList hSig
                have hstep := hCong.trans (.el_cList hx)
                exact ⟨hstep, (hstep.tyWfs hSig).2⟩
            · next l' =>
                cases h
                have hstep := hCong.trans (.el_cS1 l' ha'.ctxWf)
                exact ⟨hstep, (hstep.tyWfs hSig).2⟩
            · next x =>
                cases h
                obtain ⟨_, hx, _⟩ := ha'.inv_cSusp hSig
                have hstep := hCong.trans (.el_cSusp hx)
                exact ⟨hstep, (hstep.tyWfs hSig).2⟩
            · next x =>
                cases h
                obtain ⟨_, hx, _⟩ := ha'.inv_cTrunc hSig
                have hstep := hCong.trans (.el_cTrunc hx)
                exact ⟨hstep, (hstep.tyWfs hSig).2⟩
            · next x x0 x1 =>
                cases h
                obtain ⟨_, hx, hx0, hx1, _⟩ := ha'.inv_cId hSig
                have hstep := hCong.trans (.el_cId hx hx0 hx1)
                exact ⟨hstep, (hstep.tyWfs hSig).2⟩
            · next x y =>
                cases h
                obtain ⟨_, _, hx, hy, _⟩ := ha'.inv_cQuot hSig
                have hstep := hCong.trans (.el_cQuot hx hy)
                exact ⟨hstep, (hstep.tyWfs hSig).2⟩
            · next a b c f g =>
                cases h
                obtain ⟨_, _, _, ha0, hb0, hc0, hf0, hg0, _⟩ := ha'.inv_cPushout hSig
                have hstep := hCong.trans (.el_cPushout ha0 hb0 hc0 hf0 hg0)
                exact ⟨hstep, (hstep.tyWfs hSig).2⟩
            · next x =>
                obtain ⟨_, hx, _⟩ := ha'.inv_lift hSig
                exact whnfTy_step hSig (hCong.trans (.el_lift hx))
                  (fun hm => whnfTy_sound hSig fuel hm h)
            · cases h
              exact ⟨hCong, (hCong.tyWfs hSig).2⟩
    | fuel + 1, _, _, Φ, Γ, .glue φ T e B, A', hA, h => by
        simp only [whnfTy] at h
        cases hA with
        | glue hT hB he =>
            split at h
            · next hφ =>
                exact whnfTy_step hSig (.glue_face (entailsDec_sound Φ φ hφ) hT hB he)
                  (fun hm => whnfTy_sound hSig fuel hm h)
            · cases h; exact ⟨.refl (.glue hT hB he), .glue hT hB he⟩
    | _ + 1, _, _, _, _, .leaf k, _, hA, h => by
        cases k <;> (cases h; exact ⟨.refl hA, hA⟩)
    | _ + 1, _, _, _, _, .unOp op _, _, hA, h => by
        cases op <;> (cases h; exact ⟨.refl hA, hA⟩)
    | _ + 1, _, _, _, _, .binder op _ _, _, hA, h => by
        cases op <;> (cases h; exact ⟨.refl hA, hA⟩)
    | _ + 1, _, _, _, _, .sum _ _, _, hA, h
    | _ + 1, _, _, _, _, .pathP _ _ _, _, hA, h
    | _ + 1, _, _, _, _, .id _ _ _, _, hA, h
    | _ + 1, _, _, _, _, .quot _ _, _, hA, h
    | _ + 1, _, _, _, _, .pushout _ _ _ _ _, _, hA, h => by
        cases h; exact ⟨.refl hA, hA⟩

  theorem whnfTm_sound {S : Sig} (hSig : SigWf S) :
      ∀ (fuel : Nat) (unfoldConst : Bool) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {t t' : Tm d n} {T : Ty d n},
        HasType S Φ Γ t T → whnfTm fuel unfoldConst S Φ Γ t = .ok t' →
        TmEq S Φ Γ t t' T ∧ HasType S Φ Γ t' T
    | 0, _, _, _, _, _, _, _, _, _, h => nomatch h
    | fuel + 1, unfoldConst, d, n, Φ, Γ, t, t', T, ht, h => by
      revert ht h
      match t with
      | .const c ls =>
          intro ht h
          simp only [whnfTm] at h; try unfold_reducts at h
          cases unfoldConst with
          | true =>
              simp only [↓reduceIte] at h
              obtain ⟨decl, hc, hlen, hTyEq⟩ := ht.inv_const hSig
              rw [hc] at h
              cases decl with
              | mk A kind u =>
                  cases kind with
                  | defDecl body =>
                      simp only [hlen, ↓reduceIte, Tm.closedShiftFast_eq] at h
                      have hstep : TmEq S Φ Γ (.const c ls) (body.lsubst ls).closedShift T :=
                        .conv (.const_delta ht.ctxWf hc hlen) hTyEq
                      exact whnf_step hSig hstep (fun hm => whnfTm_sound hSig fuel true hm h)
                  | opaqueDecl _ => cases h; exact ⟨.refl ht, ht⟩
                  | axiomDecl => cases h; exact ⟨.refl ht, ht⟩
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h
              cases h; exact ⟨.refl ht, ht⟩
      | .ann e A =>
          intro ht h
          simp only [whnfTm] at h; try unfold_reducts at h
          obtain ⟨hA, he, hTyEq⟩ := ht.inv_ann hSig
          have hstep : TmEq S Φ Γ (.ann e A) e T := .conv (.ann_beta hA he) hTyEq
          exact whnf_step hSig hstep (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
      | .app f u =>
          intro ht h
          simp only [whnfTm] at h; try unfold_reducts at h
          obtain ⟨head', hhd_ok, h⟩ := CheckOutcome.bind_ok h
          have hEqApp : mkApps (peelApps f [u]).1 (peelApps f [u]).2 = .app f u :=
            mkApps_peelApps f [u]
          rw [← hEqApp] at ht ⊢
          obtain ⟨Th, hhd, hLift⟩ := mkApps_hasType_inv hSig ht
          obtain ⟨hhdEq, _⟩ := whnfTm_sound hSig fuel true hhd hhd_ok
          have hCong : TmEq S Φ Γ (mkApps (peelApps f [u]).1 (peelApps f [u]).2)
              (mkApps head' (peelApps f [u]).2) T := hLift hhdEq
          cases hsp : betaSpineStep head' #[] rfl (peelApps f [u]).2 with
          | some p =>
              rcases p with ⟨reduced, rem⟩
              rw [hsp] at h
              have htHead' : HasType S Φ Γ
                  (mkApps (head'.tsubst (TSub.spine #[] rfl)) (peelApps f [u]).2) T := by
                rw [Tm.tsubst_spine_empty]; exact (hCong.hasTypes hSig).2
              have hBeta := betaSpineStep_sound hSig head' #[] rfl (peelApps f [u]).2 htHead' hsp
              rw [Tm.tsubst_spine_empty] at hBeta
              have hstep : TmEq S Φ Γ (mkApps (peelApps f [u]).1 (peelApps f [u]).2)
                  (mkApps reduced rem) T := hCong.trans hBeta
              exact whnf_step hSig hstep (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          | none =>
              rw [hsp] at h; cases h
              exact ⟨hCong, (hCong.hasTypes hSig).2⟩
      | .fst p =>
          intro ht h
          simp only [whnfTm] at h; try unfold_reducts at h
          obtain ⟨p', hp_ok, h⟩ := CheckOutcome.bind_ok h
          obtain ⟨A, B, hp, hTyEq⟩ := ht.inv_fst hSig
          obtain ⟨hpEq, hp'⟩ := whnfTm_sound hSig fuel true hp hp_ok
          have hCong : TmEq S Φ Γ (.fst p) (.fst p') T := .conv (.fst_cong hpEq) hTyEq
          split at h
          · next a b =>
              obtain ⟨A', B', hA', hB', ha, hb, hSigEq⟩ := hp'.inv_pair hSig
              obtain ⟨hA'A, _⟩ := hSigEq.sigma_inj hSig
              have hBeta : TmEq S Φ Γ (.fst (.pair a b)) a T :=
                .conv (.sigma_fst_beta hA' hB' ha hb) (hA'A.trans hTyEq)
              exact whnf_step hSig (hCong.trans hBeta)
                (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          · cases h
            exact ⟨hCong, (hCong.hasTypes hSig).2⟩
      | .snd p =>
          intro ht h
          simp only [whnfTm] at h; try unfold_reducts at h
          obtain ⟨p', hp_ok, h⟩ := CheckOutcome.bind_ok h
          obtain ⟨A, B, hp, hTyEq⟩ := ht.inv_snd hSig
          obtain ⟨hpEq, hp'⟩ := whnfTm_sound hSig fuel true hp hp_ok
          have hCong : TmEq S Φ Γ (.snd p) (.snd p') T := .conv (.snd_cong hpEq) hTyEq
          split at h
          · next a b =>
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
          · cases h
            exact ⟨hCong, (hCong.hasTypes hSig).2⟩
      | .papp p r =>
          intro ht h
          simp only [whnfTm] at h; try unfold_reducts at h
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
          split at h
          · next body =>
              unfold_fast at h
              obtain ⟨A', a0', a1', hA', hbody, h0', h1', hPathEq⟩ := hp'.inv_plam hSig
              have hA'A := hPathEq.pathP_inj hSig
              have hBeta : TmEq S Φ Γ (.papp (.plam body) r) (body.dsubst1 r) T :=
                .conv (.papp_plam r hA' hbody h0' h1') ((hA'A.dsubst1 r).trans hTyEq)
              exact whnf_step hSig (hCong.trans hBeta)
                (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          · exact hOther h
      | .emptyRec C s =>
          intro ht h
          simp only [whnfTm] at h; try unfold_reducts at h
          obtain ⟨s', hs_ok, h⟩ := CheckOutcome.bind_ok h
          obtain ⟨hC, hs, hTyEq⟩ := ht.inv_emptyRec hSig
          obtain ⟨hsEq, _⟩ := whnfTm_sound hSig fuel true hs hs_ok
          have hCong : TmEq S Φ Γ (.emptyRec C s) (.emptyRec C s') T :=
            .conv (.emptyRec_cong (.refl hC) hsEq) hTyEq
          cases h; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
      | .boolRec C s u0 u1 =>
          intro ht h
          simp only [whnfTm] at h; try unfold_reducts at h
          obtain ⟨s', hs_ok, h⟩ := CheckOutcome.bind_ok h
          obtain ⟨hC, hs, h0, h1, hTyEq⟩ := ht.inv_boolRec hSig
          obtain ⟨hsEq, _⟩ := whnfTm_sound hSig fuel true hs hs_ok
          have hCong : TmEq S Φ Γ (.boolRec C s u0 u1) (.boolRec C s' u0 u1) T :=
            .conv (.boolRec_cong (.refl hC) hsEq (.refl h0) (.refl h1)) hTyEq
          have hCConv : TyEq S Φ Γ (C.tsubst1 s') T :=
            (TyEq.tsubst1_cong hs.ctxWf hC hs hsEq).sym.trans hTyEq
          split at h
          · have hBeta : TmEq S Φ Γ (.boolRec C .true u0 u1) u0 T :=
              .conv (.boolRec_true hC h0 h1) hCConv
            exact whnf_step hSig (hCong.trans hBeta)
              (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          · have hBeta : TmEq S Φ Γ (.boolRec C .false u0 u1) u1 T :=
              .conv (.boolRec_false hC h0 h1) hCConv
            exact whnf_step hSig (hCong.trans hBeta)
              (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          · cases h; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
      | .natRec C z step s =>
          intro ht h
          simp only [whnfTm] at h; try unfold_reducts at h
          obtain ⟨s', hs_ok, h⟩ := CheckOutcome.bind_ok h
          obtain ⟨hC, hz, hstep, hs, hTyEq⟩ := ht.inv_natRec hSig
          obtain ⟨hsEq0, hs'0⟩ := whnfTm_sound hSig fuel true hs hs_ok
          have hCong0 : TmEq S Φ Γ (.natRec C z step s) (.natRec C z step s') T :=
            .conv (.natRec_cong hC (.refl hC) (.refl hz) (.refl hstep) hsEq0) hTyEq
          -- A literal scrutinee is read as the constructor it stands for (`natCanon_sound`).
          obtain ⟨hcEq, hs'⟩ := natCanon_sound hs'0
          have hsEq := hsEq0.trans hcEq
          have hCong : TmEq S Φ Γ (.natRec C z step s) (.natRec C z step (natCanon s')) T :=
            .conv (.natRec_cong hC (.refl hC) (.refl hz) (.refl hstep) hsEq) hTyEq
          have hCConv : TyEq S Φ Γ (C.tsubst1 (natCanon s')) T :=
            (TyEq.tsubst1_cong hs.ctxWf hC hs hsEq).sym.trans hTyEq
          split at h
          · next hzero =>
              rw [hzero] at hCong hCConv
              have hBeta : TmEq S Φ Γ (.natRec C z step .zero) z T :=
                .conv (.natRec_zero hC hz hstep) hCConv
              exact whnf_step hSig (hCong.trans hBeta)
                (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          · next k hsucc =>
              rw [hsucc] at hs' hCong hCConv
              unfold_fast at h
              have hk : HasType S Φ Γ k .nat := (hs'.inv_succ hSig).1
              have hBeta : TmEq S Φ Γ (.natRec C z step (.succ k)) (step.tsubst2 k (.natRec C z step k)) T :=
                .conv (.natRec_succ hC hz hstep hk) hCConv
              exact whnf_step hSig (hCong.trans hBeta)
                (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          · cases h; exact ⟨hCong0, (hCong0.hasTypes hSig).2⟩
      | .sumRec C u v s =>
          intro ht h
          simp only [whnfTm] at h; try unfold_reducts at h
          obtain ⟨s', hs_ok, h⟩ := CheckOutcome.bind_ok h
          obtain ⟨A, B, hA, hB, hC, hu, hv, hs, hTyEq⟩ := ht.inv_sumRec hSig
          obtain ⟨hsEq, hs'⟩ := whnfTm_sound hSig fuel true hs hs_ok
          have hCong : TmEq S Φ Γ (.sumRec C u v s) (.sumRec C u v s') T :=
            .conv (.sumRec_cong hA hB (.refl hC) (.refl hu) (.refl hv) hsEq) hTyEq
          have hCConv : TyEq S Φ Γ (C.tsubst1 s') T :=
            (TyEq.tsubst1_cong hs.ctxWf hC hs hsEq).sym.trans hTyEq
          split at h
          · next a =>
              unfold_fast at h
              obtain ⟨A', B', _, _, ha, hSumEq⟩ := hs'.inv_inl hSig
              have ha' : HasType S Φ Γ a A := .conv ha (hSumEq.sum_inj hSig).1
              have hBeta : TmEq S Φ Γ (.sumRec C u v (.inl a)) (u.tsubst1 a) T :=
                .conv (.sumRec_inl hA hB hC hu hv ha') hCConv
              exact whnf_step hSig (hCong.trans hBeta)
                (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          · next b =>
              unfold_fast at h
              obtain ⟨A', B', _, _, hb, hSumEq⟩ := hs'.inv_inr hSig
              have hb' : HasType S Φ Γ b B := .conv hb (hSumEq.sum_inj hSig).2
              have hBeta : TmEq S Φ Γ (.sumRec C u v (.inr b)) (v.tsubst1 b) T :=
                .conv (.sumRec_inr hA hB hC hu hv hb') hCConv
              exact whnf_step hSig (hCong.trans hBeta)
                (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          · cases h; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
      | .listRec C z c xs =>
          intro ht h
          simp only [whnfTm] at h; try unfold_reducts at h
          obtain ⟨xs', hxs_ok, h⟩ := CheckOutcome.bind_ok h
          obtain ⟨A, hA, hC, hz, hc, hxs, hTyEq⟩ := ht.inv_listRec hSig
          obtain ⟨hxsEq, hxs'⟩ := whnfTm_sound hSig fuel true hxs hxs_ok
          have hCong : TmEq S Φ Γ (.listRec C z c xs) (.listRec C z c xs') T :=
            .conv (.listRec_cong hA hC (.refl hC) (.refl hz) (.refl hc) hxsEq) hTyEq
          have hCConv : TyEq S Φ Γ (C.tsubst1 xs') T :=
            (TyEq.tsubst1_cong hxs.ctxWf hC hxs hxsEq).sym.trans hTyEq
          split at h
          · have hBeta : TmEq S Φ Γ (.listRec C z c .nil) z T :=
              .conv (.listRec_nil hA hC hz hc) hCConv
            exact whnf_step hSig (hCong.trans hBeta)
              (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          · next hd tl =>
              unfold_fast at h
              obtain ⟨A', _, hhd, htl, hListEq⟩ := hxs'.inv_cons hSig
              have hhd' : HasType S Φ Γ hd A := .conv hhd hListEq.list_inj
              have htl' : HasType S Φ Γ tl (.list A) := .conv htl hListEq
              have hBeta : TmEq S Φ Γ (.listRec C z c (.cons hd tl))
                  (c.tsubst3 hd tl (.listRec C z c tl)) T :=
                .conv (.listRec_cons hA hC hz hc hhd' htl') hCConv
              exact whnf_step hSig (hCong.trans hBeta)
                (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          · cases h; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
      | .loop r =>
          intro ht h
          simp only [whnfTm] at h; try unfold_reducts at h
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
      | .s1Rec C b l x =>
          intro ht h
          simp only [whnfTm] at h; try unfold_reducts at h
          obtain ⟨x', hx_ok, h⟩ := CheckOutcome.bind_ok h
          obtain ⟨hC, hb, hl, hl0, hl1, hx, hTyEq⟩ := ht.inv_s1Rec hSig
          obtain ⟨hxEq, hx'⟩ := whnfTm_sound hSig fuel true hx hx_ok
          have hCong : TmEq S Φ Γ (.s1Rec C b l x) (.s1Rec C b l x') T :=
            .conv (.s1Rec_cong hC (.refl hC) (.refl hb) (.refl hl) hl0 hl1 hxEq) hTyEq
          have hCConv : TyEq S Φ Γ (C.tsubst1 x') T :=
            (TyEq.tsubst1_cong hx.ctxWf hC hx hxEq).sym.trans hTyEq
          split at h
          · have hBeta : TmEq S Φ Γ (.s1Rec C b l .base) b T :=
              .conv (.s1Rec_base hC hb hl hl0 hl1) hCConv
            exact whnf_step hSig (hCong.trans hBeta)
              (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          · next r =>
              unfold_fast at h
              have hBeta : TmEq S Φ Γ (.s1Rec C b l (.loop r)) (l.dsubst1 r) T :=
                .conv (.s1Rec_loop r hC hb hl hl0 hl1) hCConv
              exact whnf_step hSig (hCong.trans hBeta)
                (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          · next r r' φ u a =>
              obtain ⟨_, _, hu, ha, hcap, _⟩ := hx'.inv_fhcom hSig
              have hBeta : TmEq S Φ Γ (.s1Rec C b l (.fhcom .s1 r r' φ u a))
                  (s1RecFhcomReduct C b l r r' φ u a) T :=
                .conv (.s1Rec_fhcom hC hb hl hl0 hl1 hu ha hcap) hCConv
              exact whnf_step hSig (hCong.trans hBeta)
                (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          · cases h; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
      | .merid a r =>
          intro ht h
          simp only [whnfTm] at h; try unfold_reducts at h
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
      | .suspRec C nTerm sTerm m x =>
          intro ht h
          simp only [whnfTm] at h; try unfold_reducts at h
          obtain ⟨x', hx_ok, h⟩ := CheckOutcome.bind_ok h
          obtain ⟨A, hA, hC, hn, hs, hm, hm0, hm1, hx, hTyEq⟩ := ht.inv_suspRec hSig
          obtain ⟨hxEq, hx'⟩ := whnfTm_sound hSig fuel true hx hx_ok
          have hCong : TmEq S Φ Γ (.suspRec C nTerm sTerm m x) (.suspRec C nTerm sTerm m x') T :=
            .conv (.suspRec_cong hA hC (.refl hC) (.refl hn) (.refl hs) (.refl hm) hm0 hm1 hxEq) hTyEq
          have hCConv : TyEq S Φ Γ (C.tsubst1 x') T :=
            (TyEq.tsubst1_cong hx.ctxWf hC hx hxEq).sym.trans hTyEq
          split at h
          · have hBeta : TmEq S Φ Γ (.suspRec C nTerm sTerm m .north) nTerm T :=
              .conv (.suspRec_north hA hC hn hs hm hm0 hm1) hCConv
            exact whnf_step hSig (hCong.trans hBeta)
              (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
          · have hBeta : TmEq S Φ Γ (.suspRec C nTerm sTerm m .south) sTerm T :=
              .conv (.suspRec_south hA hC hn hs hm hm0 hm1) hCConv
            exact whnf_step hSig (hCong.trans hBeta)
              (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
          · next a r =>
              unfold_fast at h
              obtain ⟨A0, _, ha0, hSuspEq⟩ := hx'.inv_merid hSig
              have ha : HasType S Φ Γ a A := .conv ha0 (.susp_inj hSuspEq)
              have hBeta : TmEq S Φ Γ (.suspRec C nTerm sTerm m (.merid a r)) ((m.dsubst1 r).tsubst1 a) T :=
                .conv (.suspRec_merid r hA hC hn hs hm hm0 hm1 ha) hCConv
              exact whnf_step hSig (hCong.trans hBeta)
                (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
          · next A0 r r' φ u a =>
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
          · cases h; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
      | .coeSusp A r r' b =>
          intro ht h
          simp only [whnfTm] at h; try unfold_reducts at h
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
            split at h
            · cases h
              have hstep := hCong.trans (.conv (.coeSusp_north hA) hTyEq)
              exact ⟨hstep, (hstep.hasTypes hSig).2⟩
            · cases h
              have hstep := hCong.trans (.conv (.coeSusp_south hA) hTyEq)
              exact ⟨hstep, (hstep.hasTypes hSig).2⟩
            · next a s =>
                obtain ⟨A0, _, ha0, hSuspEq⟩ := hb'.inv_merid hSig
                have ha : HasType S Φ Γ a (A.dsubst1 r) := .conv ha0 (.susp_inj hSuspEq)
                have hstep := hCong.trans (.conv (.coeSusp_merid hA ha) hTyEq)
                exact whnf_step hSig hstep (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
            · next A0 s s' ψ v c =>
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
            · cases h; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
      | .squash x y r =>
          intro ht h
          simp only [whnfTm] at h; try unfold_reducts at h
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
      | .truncRec C f sq x =>
          intro ht h
          simp only [whnfTm] at h; try unfold_reducts at h
          obtain ⟨x', hx_ok, h⟩ := CheckOutcome.bind_ok h
          obtain ⟨A, hA, hC, hf, hsq, hx, hTyEq⟩ := ht.inv_truncRec hSig
          obtain ⟨hxEq, hx'⟩ := whnfTm_sound hSig fuel true hx hx_ok
          have hCong : TmEq S Φ Γ (.truncRec C f sq x) (.truncRec C f sq x') T :=
            .conv (.truncRec_cong hA hC (.refl hC) (.refl hf) (.refl hsq) hxEq) hTyEq
          have hCConv : TyEq S Φ Γ (C.tsubst1 x') T :=
            (TyEq.tsubst1_cong hx.ctxWf hC hx hxEq).sym.trans hTyEq
          split at h
          · next a =>
              unfold_fast at h
              obtain ⟨A0, _, ha0, hTruncEq⟩ := hx'.inv_inTrunc hSig
              have ha : HasType S Φ Γ a A := .conv ha0 (.trunc_inj hTruncEq)
              have hBeta : TmEq S Φ Γ (.truncRec C f sq (.inTrunc a)) (f.tsubst1 a) T :=
                .conv (.truncRec_inTrunc hA hC hf hsq ha) hCConv
              exact whnf_step hSig (hCong.trans hBeta)
                (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
          · next x0 y0 r =>
              obtain ⟨A0, _, hx0, hy0, hTruncEq⟩ := hx'.inv_squash hSig
              have hx0' : HasType S Φ Γ x0 (.trunc A) := .conv hx0 hTruncEq
              have hy0' : HasType S Φ Γ y0 (.trunc A) := .conv hy0 hTruncEq
              have hBeta : TmEq S Φ Γ (.truncRec C f sq (.squash x0 y0 r)) (truncRecSquashReduct C f sq x0 y0 r) T :=
                .conv (.truncRec_squash r hA hC hf hsq hx0' hy0') hCConv
              exact whnf_step hSig (hCong.trans hBeta)
                (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
          · next A0 r r' φ u a =>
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
          · cases h; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
      | .coeTrunc A r r' b =>
          intro ht h
          simp only [whnfTm] at h; try unfold_reducts at h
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
            split at h
            · next a =>
                cases h
                obtain ⟨A0, _, ha0, hTruncEq⟩ := hb'.inv_inTrunc hSig
                have ha : HasType S Φ Γ a (A.dsubst1 r) := .conv ha0 (.trunc_inj hTruncEq)
                have hstep := hCong.trans (.conv (.coeTrunc_inTrunc hA ha) hTyEq)
                exact ⟨hstep, (hstep.hasTypes hSig).2⟩
            · next x y s =>
                obtain ⟨A0, _, hx0, hy0, hTruncEq⟩ := hb'.inv_squash hSig
                have hx : HasType S Φ Γ x (.trunc (A.dsubst1 r)) := .conv hx0 hTruncEq
                have hy : HasType S Φ Γ y (.trunc (A.dsubst1 r)) := .conv hy0 hTruncEq
                have hstep := hCong.trans (.conv (.coeTrunc_squash hA hx hy) hTyEq)
                exact whnf_step hSig hstep (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
            · next A0 s s' ψ v c =>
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
            · cases h; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
      | .idRec A a0 C dTerm e =>
          intro ht h
          simp only [whnfTm] at h; try unfold_reducts at h
          obtain ⟨e', he_ok, h⟩ := CheckOutcome.bind_ok h
          obtain ⟨a1, hA, h0, hC, hd, he, hTyEq⟩ := ht.inv_idRec hSig
          have h1 : HasType S Φ Γ a1 A := (he.tyWf hSig).inv_id.2.2
          obtain ⟨heEq, he'⟩ := whnfTm_sound hSig fuel true he he_ok
          have hCong : TmEq S Φ Γ (.idRec A a0 C dTerm e) (.idRec A a0 C dTerm e') T :=
            .conv (.idRec_cong hA (.refl hA) h0 (.refl h0) hC (.refl hC) (.refl hd) heEq) hTyEq
          have hCConv : TyEq S Φ Γ (C.tsubst2 a1 e') T :=
            (TyEq.tsubst2_cong hA.ctxWf hC h1 (by rw [ty_id_motive_tsubst1]; exact he)
              (.refl h1) (by rw [ty_id_motive_tsubst1]; exact heEq)).sym.trans hTyEq
          split at h
          · next φ p =>
              obtain ⟨A', a0', a1', _, _, _, hp', hc', hIdEq⟩ := he'.inv_idIn hSig
              have hAA : TyEq S Φ Γ A' A := .id_inj_ty hIdEq
              have h00 : TmEq S Φ Γ a0' a0 A' := .id_inj_left hIdEq
              have h11 : TmEq S Φ Γ a1' a1 A' := .id_inj_right hIdEq
              have hp : HasType S Φ Γ p (.pathP A.dshift a0 a1) :=
                .conv hp' (.pathP hAA.dshift (by rw [Ty.dsubst1_dshift]; exact h00)
                  (by rw [Ty.dsubst1_dshift]; exact h11))
              have hc : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift (.papp p.dshift (.var 0)) a0.dshift A.dshift :=
                .conv (hc'.trans (h00.dshift.faceCons _)) (hAA.dshift.faceCons _)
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
          · next A_f a0_f a1_f r r' φ u a =>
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
          · cases h; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
      | .coeId A a0 a1 r r' b =>
          intro ht h
          simp only [whnfTm] at h; try unfold_reducts at h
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
            split at h
            · next φ p =>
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
            · next A0 x0 x1 s s' ψ v c =>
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
            · cases h; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
      | .quotEq a0 a1 rel r =>
          intro ht h
          simp only [whnfTm] at h; try unfold_reducts at h
          obtain ⟨A, R, hA, hR, ha0, ha1, hrel, hTyEq⟩ := ht.inv_quotEq hSig
          split at h
          · next h0 =>
              cases h
              have hstep : TmEq S Φ Γ (.quotEq a0 a1 rel r) (.quotIn a0) T :=
                .conv ((TmEq.quotEq_cong hA hR (.refl ha0) (.refl ha1) (.refl hrel)
                  (entailsDec_sound Φ (.ceq r .zero) h0)).trans (.quotEq_zero hA hR ha0 ha1 hrel)) hTyEq
              exact ⟨hstep, (hstep.hasTypes hSig).2⟩
          · split at h
            · next h1 =>
                cases h
                have hstep : TmEq S Φ Γ (.quotEq a0 a1 rel r) (.quotIn a1) T :=
                  .conv ((TmEq.quotEq_cong hA hR (.refl ha0) (.refl ha1) (.refl hrel)
                    (entailsDec_sound Φ (.ceq r .one) h1)).trans (.quotEq_one hA hR ha0 ha1 hrel)) hTyEq
                exact ⟨hstep, (hstep.hasTypes hSig).2⟩
            · cases h; exact ⟨.refl ht, ht⟩
      | .quotTrunc x y p q r s =>
          intro ht h
          simp only [whnfTm] at h; try unfold_reducts at h
          obtain ⟨A, R, _, _, hx, hy, hp, hq, hTyEq⟩ := ht.inv_quotTrunc hSig
          split at h
          · next hr0 =>
              have hstep : TmEq S Φ Γ (.quotTrunc x y p q r s) (.papp p s) T :=
                .conv ((TmEq.quotTrunc_cong (.refl hx) (.refl hy) (.refl hp) (.refl hq)
                  (entailsDec_sound Φ (.ceq r .zero) hr0) (.refl s)).trans (.quotTrunc_r0 s hx hy hp hq)) hTyEq
              exact whnf_step hSig hstep (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
          · split at h
            · next hr1 =>
                have hstep : TmEq S Φ Γ (.quotTrunc x y p q r s) (.papp q s) T :=
                  .conv ((TmEq.quotTrunc_cong (.refl hx) (.refl hy) (.refl hp) (.refl hq)
                    (entailsDec_sound Φ (.ceq r .one) hr1) (.refl s)).trans (.quotTrunc_r1 s hx hy hp hq)) hTyEq
                exact whnf_step hSig hstep (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
            · split at h
              · next hs0 =>
                  have hstep : TmEq S Φ Γ (.quotTrunc x y p q r s) x T :=
                    .conv ((TmEq.quotTrunc_cong (.refl hx) (.refl hy) (.refl hp) (.refl hq)
                      (.refl r) (entailsDec_sound Φ (.ceq s .zero) hs0)).trans (.quotTrunc_s0 r hx hy hp hq)) hTyEq
                  exact whnf_step hSig hstep (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
              · split at h
                · next hs1 =>
                    have hstep : TmEq S Φ Γ (.quotTrunc x y p q r s) y T :=
                      .conv ((TmEq.quotTrunc_cong (.refl hx) (.refl hy) (.refl hp) (.refl hq)
                        (.refl r) (entailsDec_sound Φ (.ceq s .one) hs1)).trans (.quotTrunc_s1 r hx hy hp hq)) hTyEq
                    exact whnf_step hSig hstep (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
                · cases h; exact ⟨.refl ht, ht⟩
      | .quotRec C f eq tr x =>
          intro ht h
          simp only [whnfTm] at h; try unfold_reducts at h
          obtain ⟨x', hx_ok, h⟩ := CheckOutcome.bind_ok h
          obtain ⟨A, R, hA, hR, hC, hf, heq, htr, hx, hTyEq⟩ := ht.inv_quotRec hSig
          obtain ⟨hxEq, hx'⟩ := whnfTm_sound hSig fuel true hx hx_ok
          have hCong : TmEq S Φ Γ (.quotRec C f eq tr x) (.quotRec C f eq tr x') T :=
            .conv (.quotRec_cong hA hR hC (.refl hC) (.refl hf) (.refl heq) (.refl htr) hxEq) hTyEq
          have hCConv : TyEq S Φ Γ (C.tsubst1 x') T :=
            (TyEq.tsubst1_cong hx.ctxWf hC hx hxEq).sym.trans hTyEq
          split at h
          · next a =>
              unfold_fast at h
              obtain ⟨A0, R0, _, _, ha0, hQuotEq⟩ := hx'.inv_quotIn hSig
              obtain ⟨hAA, _⟩ := hQuotEq.quot_inj hSig
              have ha : HasType S Φ Γ a A := .conv ha0 hAA
              have hBeta : TmEq S Φ Γ (.quotRec C f eq tr (.quotIn a)) (f.tsubst1 a) T :=
                .conv (.quotRec_quotIn hA hR hC hf heq htr ha) hCConv
              exact whnf_step hSig (hCong.trans hBeta)
                (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
          · next a0 a1 rel r =>
              obtain ⟨A0, R0, hA0, _, ha0_0, ha1_0, hrel0, hQuotEq⟩ := hx'.inv_quotEq hSig
              obtain ⟨hAA, hRR⟩ := hQuotEq.quot_inj hSig
              have ha0 : HasType S Φ Γ a0 A := .conv ha0_0 hAA
              have ha1 : HasType S Φ Γ a1 A := .conv ha1_0 hAA
              have hRR' : TyEq S Φ Γ (R0.tsubst2 a0 a1) (R.tsubst2 a0 a1) :=
                hRR.tsubst hA0.ctxWf (SubValid.pair2 hA0.ctxWf ha0_0 (by rw [Ty.tsubst1_tshift]; exact ha1_0))
              have hrel : HasType S Φ Γ rel (R.tsubst2 a0 a1) := .conv hrel0 hRR'
              have hBeta : TmEq S Φ Γ (.quotRec C f eq tr (.quotEq a0 a1 rel r))
                  (quotRecEqReduct eq a0 a1 rel r) T :=
                .conv (.quotRec_quotEq r hA hR hC hf heq htr ha0 ha1 hrel) hCConv
              exact whnf_step hSig (hCong.trans hBeta)
                (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
          · next x0 y0 p q r s =>
              obtain ⟨A0, R0, _, _, hx0, hy0, hp0, hq0, hQuotEq⟩ := hx'.inv_quotTrunc hSig
              have hx0' : HasType S Φ Γ x0 (.quot A R) := .conv hx0 hQuotEq
              have hy0' : HasType S Φ Γ y0 (.quot A R) := .conv hy0 hQuotEq
              have hPathEq : TyEq S Φ Γ (.pathP (Ty.quot A0 R0).dshift x0 y0) (.pathP (Ty.quot A R).dshift x0 y0) :=
                .pathP hQuotEq.dshift (by rw [Ty.dsubst1_dshift]; exact .refl hx0)
                  (by rw [Ty.dsubst1_dshift]; exact .refl hy0)
              have hp0' : HasType S Φ Γ p (.pathP (Ty.quot A R).dshift x0 y0) := .conv hp0 hPathEq
              have hq0' : HasType S Φ Γ q (.pathP (Ty.quot A R).dshift x0 y0) := .conv hq0 hPathEq
              have hBeta : TmEq S Φ Γ (.quotRec C f eq tr (.quotTrunc x0 y0 p q r s))
                  (quotRecTruncReduct C f eq tr x0 y0 p q r s) T :=
                .conv (.quotRec_quotTrunc r s hA hR hC hf heq htr hx0' hy0' hp0' hq0') hCConv
              exact whnf_step hSig (hCong.trans hBeta)
                (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
          · next A0 R0 r r' φ u a =>
              obtain ⟨_, _, hu, ha, hcap, hQuotEq⟩ := hx'.inv_fhcom hSig
              have hu' : HasType S (φ.dshift :: Φ.dshift) Γ.dshift u (.quot A.dshift R.dshift) :=
                .conv hu (hQuotEq.dshift.faceCons _)
              have ha' : HasType S Φ Γ a (.quot A R) := .conv ha hQuotEq
              have hcap' : TmEq S (φ :: Φ) Γ (u.dsubst1 r) a (.quot A R) :=
                .conv hcap (hQuotEq.faceCons _)
              have hFhEq : TmEq S Φ Γ (.fhcom (.quot A0 R0) r r' φ u a)
                  (.fhcom (.quot A R) r r' φ u a) (.quot A R) :=
                .conv (.fhcom_cong rfl rfl hQuotEq (.refl r) (.refl r') (CofEq.refl Φ φ) (.refl hu) (.refl ha) hcap) hQuotEq
              have hCong2 : TmEq S Φ Γ (.quotRec C f eq tr (.fhcom (.quot A0 R0) r r' φ u a))
                  (.quotRec C f eq tr (.fhcom (.quot A R) r r' φ u a)) T :=
                .conv (.quotRec_cong hA hR hC (.refl hC) (.refl hf) (.refl heq) (.refl htr) hFhEq) hCConv
              have hCConv2 : TyEq S Φ Γ (C.tsubst1 (.fhcom (.quot A R) r r' φ u a)) T :=
                (TyEq.tsubst1_cong hx'.ctxWf hC hx' hFhEq).sym.trans hCConv
              have hBeta : TmEq S Φ Γ (.quotRec C f eq tr (.fhcom (.quot A R) r r' φ u a))
                  (quotRecFhcomReduct A R C f eq tr r r' φ u a) T :=
                .conv (.quotRec_fhcom hA hR hC hf heq htr hu' ha' hcap') hCConv2
              -- Bridge `quotRecFhcomReduct A R ...` to `quotRecFhcomReduct A0 R0 ...` via `com_cong`
              have hRedTy := (hBeta.hasTypes hSig).2
              obtain ⟨_, hTube, hCap, hCompat, hComTyEq⟩ := hRedTy.inv_com hSig
              have hFillEq : TmEq S Φ.dshift Γ.dshift
                  (fhcomFill (.quot A R) r φ u a)
                  (fhcomFill (.quot A0 R0) r φ u a) (.quot A.dshift R.dshift) := by
                have hls : DSub.shift.lift.comp (DSub.shift (d := d)) = DSub.shift.comp DSub.shift := by
                  funext i; rfl
                have huD : HasType S (φ.dshift.dshift :: Φ.dshift.dshift) Γ.dshift.dshift
                    (u.dsubst DSub.shift.lift) (.quot A.dshift.dshift R.dshift.dshift) := by
                  have := hu'.dsubst DSub.shift.lift
                  have hΦ : FaceCtx.dsubst DSub.shift.lift (φ.dshift :: Φ.dshift) =
                      φ.dshift.dshift :: Φ.dshift.dshift := by
                    simp only [FaceCtx.dshift, FaceCtx.dsubst, List.map_cons, List.map_map]
                    congr 1
                    · simp only [Cof.dshift, Cof.dsubst_comp, hls]
                    · apply List.map_congr_left; intro ψ _; simp only [Function.comp_def, Cof.dshift, Cof.dsubst_comp, hls]
                  rw [hΦ] at this
                  simpa only [Ctx.dshift, Ctx.dsubst_comp, Ty.dshift, Ty.dsubst, Ty.dsubst_comp, hls] using this
                have hcapD : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift
                    ((u.dsubst DSub.shift.lift).dsubst1 r.dshift) a.dshift (.quot A.dshift R.dshift) := by
                  have hdl : (u.dsubst DSub.shift.lift).dsubst1 r.dshift = (u.dsubst1 r).dshift := by
                    simp only [Tm.dsubst1, Tm.dshift, Tm.dsubst_comp]
                    congr 1; funext i; cases i using Fin.cases with | zero => rfl | succ j => rfl
                  rw [hdl]
                  simpa only [FaceCtx.dshift, List.map_cons, Ty.dshift, Ty.dsubst] using hcap'.dshift
                exact .fhcom_cong rfl rfl hQuotEq.dshift.sym (.refl r.dshift) (.refl (.var 0))
                  (CofEq.refl Φ.dshift φ.dshift) (.refl huD) (.refl ha'.dshift) hcapD
              have hFillTy : HasType S Φ.dshift Γ.dshift (fhcomFill (.quot A R) r φ u a) (.quot A.dshift R.dshift) :=
                (hFillEq.hasTypes hSig).1
              have hLineEq : TyEq S Φ.dshift Γ.dshift
                  (C.dshift.tsubst1 (fhcomFill (.quot A R) r φ u a))
                  (C.dshift.tsubst1 (fhcomFill (.quot A0 R0) r φ u a)) :=
                TyEq.tsubst1_cong hx'.ctxWf.dshift hC.dshift hFillTy hFillEq
              have hRedEq : TmEq S Φ Γ (quotRecFhcomReduct A R C f eq tr r r' φ u a)
                  (quotRecFhcomReduct A0 R0 C f eq tr r r' φ u a) T :=
                .conv (.com_cong hLineEq (.refl r) (.refl r') (CofEq.refl Φ φ)
                  (.refl hTube) (.refl hCap) hCompat) hComTyEq
              exact whnf_step hSig (((hCong.trans hCong2).trans hBeta).trans hRedEq)
                (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
          · cases h; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
      | .coeQuot A R r r' b =>
          intro ht h
          simp only [whnfTm] at h; try unfold_reducts at h
          obtain ⟨hA, hR, hb, hTyEq⟩ := ht.inv_coeQuot hSig
          split at h
          · next hrr' =>
              have hstep : TmEq S Φ Γ (.coeQuot A R r r' b) b T :=
                .conv (.coeQuot_refl (entailsDec_sound Φ (.ceq r r') hrr') hA hR hb) hTyEq
              exact whnf_step hSig hstep (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
          · obtain ⟨b', hb_ok, h⟩ := CheckOutcome.bind_ok h
            obtain ⟨hbEq, hb'⟩ := whnfTm_sound hSig fuel true hb hb_ok
            have hCong : TmEq S Φ Γ (.coeQuot A R r r' b) (.coeQuot A R r r' b') T :=
              .conv (.coeQuot_cong hA (.refl hA) (.refl hR) (.refl r) (.refl r') hbEq) hTyEq
            split at h
            · next a =>
                cases h
                obtain ⟨A0, R0, _, _, ha0, hQuotEq⟩ := hb'.inv_quotIn hSig
                obtain ⟨hAA, _⟩ := hQuotEq.quot_inj hSig
                have ha : HasType S Φ Γ a (A.dsubst1 r) := .conv ha0 hAA
                have hstep := hCong.trans (.conv (.coeQuot_quotIn hA hR ha) hTyEq)
                exact ⟨hstep, (hstep.hasTypes hSig).2⟩
            · next a0 a1 rel s =>
                obtain ⟨A0, R0, hA0, _, ha0_0, ha1_0, hrel0, hQuotEq⟩ := hb'.inv_quotEq hSig
                obtain ⟨hAA, hRR⟩ := hQuotEq.quot_inj hSig
                have ha0 : HasType S Φ Γ a0 (A.dsubst1 r) := .conv ha0_0 hAA
                have ha1 : HasType S Φ Γ a1 (A.dsubst1 r) := .conv ha1_0 hAA
                have hRR' : TyEq S Φ Γ (R0.tsubst2 a0 a1) ((R.dsubst1 r).tsubst2 a0 a1) :=
                  hRR.tsubst hA0.ctxWf (SubValid.pair2 hA0.ctxWf ha0_0 (by rw [Ty.tsubst1_tshift]; exact ha1_0))
                have hrel : HasType S Φ Γ rel ((R.dsubst1 r).tsubst2 a0 a1) := .conv hrel0 hRR'
                have hstep := hCong.trans (.conv (.coeQuot_quotEq hA hR ha0 ha1 hrel) hTyEq)
                exact whnf_step hSig hstep (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
            · next x y p q s1 s2 =>
                obtain ⟨A0, R0, _, _, hx0, hy0, hp0, hq0, hQuotEq⟩ := hb'.inv_quotTrunc hSig
                have hx : HasType S Φ Γ x (.quot (A.dsubst1 r) (R.dsubst1 r)) := .conv hx0 hQuotEq
                have hy : HasType S Φ Γ y (.quot (A.dsubst1 r) (R.dsubst1 r)) := .conv hy0 hQuotEq
                have hPathEq : TyEq S Φ Γ (.pathP (Ty.quot A0 R0).dshift x y)
                    (.pathP (Ty.quot (A.dsubst1 r) (R.dsubst1 r)).dshift x y) :=
                  .pathP hQuotEq.dshift (by rw [Ty.dsubst1_dshift]; exact .refl hx0)
                    (by rw [Ty.dsubst1_dshift]; exact .refl hy0)
                have hp : HasType S Φ Γ p (.pathP (Ty.quot (A.dsubst1 r) (R.dsubst1 r)).dshift x y) := .conv hp0 hPathEq
                have hq : HasType S Φ Γ q (.pathP (Ty.quot (A.dsubst1 r) (R.dsubst1 r)).dshift x y) := .conv hq0 hPathEq
                have hstep := hCong.trans (.conv (.coeQuot_quotTrunc hA hR hx hy hp hq) hTyEq)
                exact whnf_step hSig hstep (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
            · next A0 R0 s s' ψ v c =>
                obtain ⟨_, _, hv, hc, hcap, hQuotEq⟩ := hb'.inv_fhcom hSig
                have hv' : HasType S (ψ.dshift :: Φ.dshift) Γ.dshift v
                    (.quot (A.dsubst1 r).dshift (R.dsubst1 r).dshift) :=
                  .conv hv (hQuotEq.dshift.faceCons _)
                have hc' : HasType S Φ Γ c (.quot (A.dsubst1 r) (R.dsubst1 r)) := .conv hc hQuotEq
                have hcap' : TmEq S (ψ :: Φ) Γ (v.dsubst1 s) c (.quot (A.dsubst1 r) (R.dsubst1 r)) :=
                  .conv hcap (hQuotEq.faceCons _)
                have hFhEq : TmEq S Φ Γ (.fhcom (.quot A0 R0) s s' ψ v c)
                    (.fhcom (.quot (A.dsubst1 r) (R.dsubst1 r)) s s' ψ v c)
                    (.quot (A.dsubst1 r) (R.dsubst1 r)) :=
                  .conv (.fhcom_cong rfl rfl hQuotEq (.refl s) (.refl s') (CofEq.refl Φ ψ)
                    (.refl hv) (.refl hc) hcap) hQuotEq
                have hCong2 : TmEq S Φ Γ (.coeQuot A R r r' (.fhcom (.quot A0 R0) s s' ψ v c))
                    (.coeQuot A R r r' (.fhcom (.quot (A.dsubst1 r) (R.dsubst1 r)) s s' ψ v c)) T :=
                  .conv (.coeQuot_cong hA (.refl hA) (.refl hR) (.refl r) (.refl r') hFhEq) hTyEq
                have hBeta : TmEq S Φ Γ
                    (.coeQuot A R r r' (.fhcom (.quot (A.dsubst1 r) (R.dsubst1 r)) s s' ψ v c))
                    (coeQuotFhcomReduct A R r r' s s' ψ v c) T :=
                  .conv (.coeQuot_fhcom hA hR hv' hc' hcap') hTyEq
                exact whnf_step hSig ((hCong.trans hCong2).trans hBeta)
                  (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
            · cases h; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
      | .glueP f g c r =>
          intro ht h
          simp only [whnfTm] at h; try unfold_reducts at h
          obtain ⟨A, B, C, hA, hB, hC, hf, hg, hc, hTyEq⟩ := ht.inv_glueP hSig
          split at h
          · next h0 =>
              cases h
              have hstep : TmEq S Φ Γ (.glueP f g c r) (.inlP (.app f c)) T :=
                .conv ((TmEq.glueP_cong hA hB hC (.refl hf) (.refl hg) (.refl hc)
                  (entailsDec_sound Φ (.ceq r .zero) h0)).trans (.glueP_zero hA hB hC hf hg hc)) hTyEq
              exact ⟨hstep, (hstep.hasTypes hSig).2⟩
          · split at h
            · next h1 =>
                cases h
                have hstep : TmEq S Φ Γ (.glueP f g c r) (.inrP (.app g c)) T :=
                  .conv ((TmEq.glueP_cong hA hB hC (.refl hf) (.refl hg) (.refl hc)
                    (entailsDec_sound Φ (.ceq r .one) h1)).trans (.glueP_one hA hB hC hf hg hc)) hTyEq
                exact ⟨hstep, (hstep.hasTypes hSig).2⟩
            · cases h; exact ⟨.refl ht, ht⟩
      | .pushoutRec M fl fr fg x =>
          intro ht h
          simp only [whnfTm] at h; try unfold_reducts at h
          obtain ⟨x', hx_ok, h⟩ := CheckOutcome.bind_ok h
          obtain ⟨A, B, C, f, g, hA, hB, hC, hf, hg, hM, hfl, hfr, hfg, hfg0, hfg1, hx, hTyEq⟩ :=
            ht.inv_pushoutRec hSig
          obtain ⟨hxEq, hx'⟩ := whnfTm_sound hSig fuel true hx hx_ok
          have hCong : TmEq S Φ Γ (.pushoutRec M fl fr fg x) (.pushoutRec M fl fr fg x') T :=
            .conv (.pushoutRec_cong hA hB hC hf hg hM (.refl hM) (.refl hfl) (.refl hfr)
              (.refl hfg) hfg0 hfg1 hxEq) hTyEq
          have hMConv : TyEq S Φ Γ (M.tsubst1 x') T :=
            (TyEq.tsubst1_cong hx.ctxWf hM hx hxEq).sym.trans hTyEq
          split at h
          · next a =>
              unfold_fast at h
              obtain ⟨A0, B0, C0, f0, g0, _, _, _, _, _, ha0, hPushEq⟩ := hx'.inv_inlP hSig
              have ha : HasType S Φ Γ a A := .conv ha0 (.pushout_inj_A hPushEq)
              have hBeta : TmEq S Φ Γ (.pushoutRec M fl fr fg (.inlP a)) (fl.tsubst1 a) T :=
                .conv (.pushoutRec_inlP hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1 ha) hMConv
              exact whnf_step hSig (hCong.trans hBeta)
                (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
          · next b =>
              unfold_fast at h
              obtain ⟨A0, B0, C0, f0, g0, _, _, _, _, _, hb0, hPushEq⟩ := hx'.inv_inrP hSig
              have hb : HasType S Φ Γ b B := .conv hb0 (.pushout_inj_B hPushEq)
              have hBeta : TmEq S Φ Γ (.pushoutRec M fl fr fg (.inrP b)) (fr.tsubst1 b) T :=
                .conv (.pushoutRec_inrP hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1 hb) hMConv
              exact whnf_step hSig (hCong.trans hBeta)
                (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
          · next f0 g0 c r =>
              unfold_fast at h
              obtain ⟨A0, B0, C0, _, _, hC0, _, _, hc0, hPushEq⟩ := hx'.inv_glueP hSig
              have hAA : TyEq S Φ Γ A0 A := .pushout_inj_A hPushEq
              have hBB : TyEq S Φ Γ B0 B := .pushout_inj_B hPushEq
              have hCC : TyEq S Φ Γ C0 C := .pushout_inj_C hPushEq
              have hff : TmEq S Φ Γ f0 f (.pi C A.tshift) :=
                .conv (.pushout_inj_f hPushEq) (.pi hC0 hCC (hAA.tshift hC0.ctxWf hC0))
              have hgg : TmEq S Φ Γ g0 g (.pi C B.tshift) :=
                .conv (.pushout_inj_g hPushEq) (.pi hC0 hCC (hBB.tshift hC0.ctxWf hC0))
              have hc : HasType S Φ Γ c C := .conv hc0 hCC
              have hGlueEq : TmEq S Φ Γ (.glueP f0 g0 c r) (.glueP f g c r) (.pushout A B C f g) :=
                .conv (.glueP_cong hA hB hC hff hgg (.refl hc) (.refl r))
                  (.pushout (.refl hA) (.refl hB) (.refl hC) hff hgg)
              have hCong2 : TmEq S Φ Γ (.pushoutRec M fl fr fg (.glueP f0 g0 c r))
                  (.pushoutRec M fl fr fg (.glueP f g c r)) T :=
                .conv (.pushoutRec_cong hA hB hC hf hg hM (.refl hM) (.refl hfl) (.refl hfr)
                  (.refl hfg) hfg0 hfg1 hGlueEq) hMConv
              have hMConv2 : TyEq S Φ Γ (M.tsubst1 (.glueP f g c r)) T :=
                (TyEq.tsubst1_cong hx'.ctxWf hM hx' hGlueEq).sym.trans hMConv
              have hBeta : TmEq S Φ Γ (.pushoutRec M fl fr fg (.glueP f g c r))
                  ((fg.dsubst1 r).tsubst1 c) T :=
                .conv (.pushoutRec_glueP r hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1 hc) hMConv2
              exact whnf_step hSig ((hCong.trans hCong2).trans hBeta)
                (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
          · next A0 B0 C0 f0 g0 r r' φ u a =>
              obtain ⟨_, _, hu, ha, hcap, hPushEq⟩ := hx'.inv_fhcom hSig
              have hu' : HasType S (φ.dshift :: Φ.dshift) Γ.dshift u
                  (.pushout A.dshift B.dshift C.dshift f.dshift g.dshift) :=
                .conv hu (hPushEq.dshift.faceCons _)
              have ha' : HasType S Φ Γ a (.pushout A B C f g) := .conv ha hPushEq
              have hcap' : TmEq S (φ :: Φ) Γ (u.dsubst1 r) a (.pushout A B C f g) :=
                .conv hcap (hPushEq.faceCons _)
              have hFhEq : TmEq S Φ Γ (.fhcom (.pushout A0 B0 C0 f0 g0) r r' φ u a)
                  (.fhcom (.pushout A B C f g) r r' φ u a) (.pushout A B C f g) :=
                .conv (.fhcom_cong rfl rfl hPushEq (.refl r) (.refl r') (CofEq.refl Φ φ)
                  (.refl hu) (.refl ha) hcap) hPushEq
              have hCong2 : TmEq S Φ Γ (.pushoutRec M fl fr fg (.fhcom (.pushout A0 B0 C0 f0 g0) r r' φ u a))
                  (.pushoutRec M fl fr fg (.fhcom (.pushout A B C f g) r r' φ u a)) T :=
                .conv (.pushoutRec_cong hA hB hC hf hg hM (.refl hM) (.refl hfl) (.refl hfr)
                  (.refl hfg) hfg0 hfg1 hFhEq) hMConv
              have hMConv2 : TyEq S Φ Γ (M.tsubst1 (.fhcom (.pushout A B C f g) r r' φ u a)) T :=
                (TyEq.tsubst1_cong hx'.ctxWf hM hx' hFhEq).sym.trans hMConv
              have hBeta : TmEq S Φ Γ (.pushoutRec M fl fr fg (.fhcom (.pushout A B C f g) r r' φ u a))
                  (pushoutRecFhcomReduct A B C f g M fl fr fg r r' φ u a) T :=
                .conv (.pushoutRec_fhcom hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1 hu' ha' hcap') hMConv2
              have hRedTy := (hBeta.hasTypes hSig).2
              obtain ⟨_, hTube, hCap, hCompat, hComTyEq⟩ := hRedTy.inv_com hSig
              have hFillEq : TmEq S Φ.dshift Γ.dshift
                  (fhcomFill (.pushout A B C f g) r φ u a)
                  (fhcomFill (.pushout A0 B0 C0 f0 g0) r φ u a)
                  (.pushout A.dshift B.dshift C.dshift f.dshift g.dshift) := by
                have hls : DSub.shift.lift.comp (DSub.shift (d := d)) = DSub.shift.comp DSub.shift := by
                  funext i; rfl
                have huD : HasType S (φ.dshift.dshift :: Φ.dshift.dshift) Γ.dshift.dshift
                    (u.dsubst DSub.shift.lift)
                    (.pushout A.dshift.dshift B.dshift.dshift C.dshift.dshift
                      f.dshift.dshift g.dshift.dshift) := by
                  have := hu'.dsubst DSub.shift.lift
                  have hΦ : FaceCtx.dsubst DSub.shift.lift (φ.dshift :: Φ.dshift) =
                      φ.dshift.dshift :: Φ.dshift.dshift := by
                    simp only [FaceCtx.dshift, FaceCtx.dsubst, List.map_cons, List.map_map]
                    congr 1
                    · simp only [Cof.dshift, Cof.dsubst_comp, hls]
                    · apply List.map_congr_left; intro ψ _; simp only [Function.comp_def, Cof.dshift, Cof.dsubst_comp, hls]
                  rw [hΦ] at this
                  simpa only [Ctx.dshift, Ctx.dsubst_comp, Ty.dshift, Ty.dsubst, Ty.dsubst_comp,
                    Tm.dshift, Tm.dsubst_comp, hls] using this
                have hcapD : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift
                    ((u.dsubst DSub.shift.lift).dsubst1 r.dshift) a.dshift
                    (.pushout A.dshift B.dshift C.dshift f.dshift g.dshift) := by
                  have hdl : (u.dsubst DSub.shift.lift).dsubst1 r.dshift = (u.dsubst1 r).dshift := by
                    simp only [Tm.dsubst1, Tm.dshift, Tm.dsubst_comp]
                    congr 1; funext i; cases i using Fin.cases with | zero => rfl | succ j => rfl
                  rw [hdl]
                  simpa only [FaceCtx.dshift, List.map_cons, Ty.dshift, Ty.dsubst, Tm.dshift] using hcap'.dshift
                exact .fhcom_cong rfl rfl hPushEq.dshift.sym (.refl r.dshift) (.refl (.var 0))
                  (CofEq.refl Φ.dshift φ.dshift) (.refl huD) (.refl ha'.dshift) hcapD
              have hFillTy : HasType S Φ.dshift Γ.dshift (fhcomFill (.pushout A B C f g) r φ u a)
                  (.pushout A.dshift B.dshift C.dshift f.dshift g.dshift) :=
                (hFillEq.hasTypes hSig).1
              have hLineEq : TyEq S Φ.dshift Γ.dshift
                  (M.dshift.tsubst1 (fhcomFill (.pushout A B C f g) r φ u a))
                  (M.dshift.tsubst1 (fhcomFill (.pushout A0 B0 C0 f0 g0) r φ u a)) :=
                TyEq.tsubst1_cong hx'.ctxWf.dshift hM.dshift hFillTy hFillEq
              have hRedEq : TmEq S Φ Γ (pushoutRecFhcomReduct A B C f g M fl fr fg r r' φ u a)
                  (pushoutRecFhcomReduct A0 B0 C0 f0 g0 M fl fr fg r r' φ u a) T :=
                .conv (.com_cong hLineEq (.refl r) (.refl r') (CofEq.refl Φ φ)
                  (.refl hTube) (.refl hCap) hCompat) hComTyEq
              exact whnf_step hSig (((hCong.trans hCong2).trans hBeta).trans hRedEq)
                (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
          · cases h; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
      | .coePushout A B C f g r r' b =>
          intro ht h
          simp only [whnfTm] at h; try unfold_reducts at h
          obtain ⟨hA, hB, hC, hf, hg, hb, hTyEq⟩ := ht.inv_coePushout hSig
          split at h
          · next hrr' =>
              have hstep : TmEq S Φ Γ (.coePushout A B C f g r r' b) b T :=
                .conv (.coePushout_refl (entailsDec_sound Φ (.ceq r r') hrr') hA hB hC hf hg hb) hTyEq
              exact whnf_step hSig hstep (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
          · obtain ⟨b', hb_ok, h⟩ := CheckOutcome.bind_ok h
            obtain ⟨hbEq, hb'⟩ := whnfTm_sound hSig fuel true hb hb_ok
            have hCong : TmEq S Φ Γ (.coePushout A B C f g r r' b) (.coePushout A B C f g r r' b') T :=
              .conv (.coePushout_cong (.refl hA) (.refl hB) (.refl hC) (.refl hf) (.refl hg)
                (.refl r) (.refl r') hbEq) hTyEq
            split at h
            · next a =>
                cases h
                obtain ⟨_, _, _, _, _, _, _, _, _, _, ha0, hPushEq⟩ := hb'.inv_inlP hSig
                have ha : HasType S Φ Γ a (A.dsubst1 r) := .conv ha0 (.pushout_inj_A hPushEq)
                have hstep := hCong.trans (.conv (.coePushout_inlP hA hB hC hf hg ha) hTyEq)
                exact ⟨hstep, (hstep.hasTypes hSig).2⟩
            · next b0 =>
                cases h
                obtain ⟨_, _, _, _, _, _, _, _, _, _, hb0, hPushEq⟩ := hb'.inv_inrP hSig
                have hb1 : HasType S Φ Γ b0 (B.dsubst1 r) := .conv hb0 (.pushout_inj_B hPushEq)
                have hstep := hCong.trans (.conv (.coePushout_inrP hA hB hC hf hg hb1) hTyEq)
                exact ⟨hstep, (hstep.hasTypes hSig).2⟩
            · next f0 g0 c s =>
                obtain ⟨A0, B0, C0, _, _, hC0, _, _, hc0, hPushEq⟩ := hb'.inv_glueP hSig
                have hAA : TyEq S Φ Γ A0 (A.dsubst1 r) := .pushout_inj_A hPushEq
                have hBB : TyEq S Φ Γ B0 (B.dsubst1 r) := .pushout_inj_B hPushEq
                have hCC : TyEq S Φ Γ C0 (C.dsubst1 r) := .pushout_inj_C hPushEq
                have hff : TmEq S Φ Γ f0 (f.dsubst1 r) (.pi (C.dsubst1 r) (A.dsubst1 r).tshift) :=
                  .conv (.pushout_inj_f hPushEq) (.pi hC0 hCC (hAA.tshift hC0.ctxWf hC0))
                have hgg : TmEq S Φ Γ g0 (g.dsubst1 r) (.pi (C.dsubst1 r) (B.dsubst1 r).tshift) :=
                  .conv (.pushout_inj_g hPushEq) (.pi hC0 hCC (hBB.tshift hC0.ctxWf hC0))
                have hc : HasType S Φ Γ c (C.dsubst1 r) := .conv hc0 hCC
                have hGlueEq : TmEq S Φ Γ (.glueP f0 g0 c s)
                    (.glueP (f.dsubst1 r) (g.dsubst1 r) c s)
                    (.pushout (A.dsubst1 r) (B.dsubst1 r) (C.dsubst1 r) (f.dsubst1 r) (g.dsubst1 r)) :=
                  .conv (.glueP_cong (hA.dsubst1 r) (hB.dsubst1 r) (hC.dsubst1 r) hff hgg (.refl hc) (.refl s))
                    (.pushout (.refl (hA.dsubst1 r)) (.refl (hB.dsubst1 r)) (.refl (hC.dsubst1 r)) hff hgg)
                have hCong2 : TmEq S Φ Γ (.coePushout A B C f g r r' (.glueP f0 g0 c s))
                    (.coePushout A B C f g r r' (.glueP (f.dsubst1 r) (g.dsubst1 r) c s)) T :=
                  .conv (.coePushout_cong (.refl hA) (.refl hB) (.refl hC) (.refl hf) (.refl hg)
                    (.refl r) (.refl r') hGlueEq) hTyEq
                have hBeta : TmEq S Φ Γ
                    (.coePushout A B C f g r r' (.glueP (f.dsubst1 r) (g.dsubst1 r) c s))
                    (coePushoutGlueReduct A B C f g r r' c s) T :=
                  .conv (.coePushout_glueP hA hB hC hf hg hc) hTyEq
                exact whnf_step hSig ((hCong.trans hCong2).trans hBeta)
                  (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
            · next A0 B0 C0 f0 g0 s s' ψ v c =>
                obtain ⟨_, _, hv, hc, hcap, hPushEq⟩ := hb'.inv_fhcom hSig
                have hv' : HasType S (ψ.dshift :: Φ.dshift) Γ.dshift v
                    (.pushout (A.dsubst1 r).dshift (B.dsubst1 r).dshift (C.dsubst1 r).dshift
                      (f.dsubst1 r).dshift (g.dsubst1 r).dshift) :=
                  .conv hv (hPushEq.dshift.faceCons _)
                have hc' : HasType S Φ Γ c
                    (.pushout (A.dsubst1 r) (B.dsubst1 r) (C.dsubst1 r) (f.dsubst1 r) (g.dsubst1 r)) :=
                  .conv hc hPushEq
                have hcap' : TmEq S (ψ :: Φ) Γ (v.dsubst1 s) c
                    (.pushout (A.dsubst1 r) (B.dsubst1 r) (C.dsubst1 r) (f.dsubst1 r) (g.dsubst1 r)) :=
                  .conv hcap (hPushEq.faceCons _)
                have hFhEq : TmEq S Φ Γ (.fhcom (.pushout A0 B0 C0 f0 g0) s s' ψ v c)
                    (.fhcom (.pushout (A.dsubst1 r) (B.dsubst1 r) (C.dsubst1 r) (f.dsubst1 r) (g.dsubst1 r))
                      s s' ψ v c)
                    (.pushout (A.dsubst1 r) (B.dsubst1 r) (C.dsubst1 r) (f.dsubst1 r) (g.dsubst1 r)) :=
                  .conv (.fhcom_cong rfl rfl hPushEq (.refl s) (.refl s') (CofEq.refl Φ ψ)
                    (.refl hv) (.refl hc) hcap) hPushEq
                have hCong2 : TmEq S Φ Γ (.coePushout A B C f g r r' (.fhcom (.pushout A0 B0 C0 f0 g0) s s' ψ v c))
                    (.coePushout A B C f g r r'
                      (.fhcom (.pushout (A.dsubst1 r) (B.dsubst1 r) (C.dsubst1 r) (f.dsubst1 r) (g.dsubst1 r))
                        s s' ψ v c)) T :=
                  .conv (.coePushout_cong (.refl hA) (.refl hB) (.refl hC) (.refl hf) (.refl hg)
                    (.refl r) (.refl r') hFhEq) hTyEq
                have hBeta : TmEq S Φ Γ
                    (.coePushout A B C f g r r'
                      (.fhcom (.pushout (A.dsubst1 r) (B.dsubst1 r) (C.dsubst1 r) (f.dsubst1 r) (g.dsubst1 r))
                        s s' ψ v c))
                    (coePushoutFhcomReduct A B C f g r r' s s' ψ v c) T :=
                  .conv (.coePushout_fhcom hA hB hC hf hg hv' hc' hcap') hTyEq
                exact whnf_step hSig ((hCong.trans hCong2).trans hBeta)
                  (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
            · cases h; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
      | .coeHit (.leaf _) _ _ _ | .coeHit (.unOp .list _) _ _ _ | .coeHit (.sum _ _) _ _ _
      | .coeHit (.binder _ _ _) _ _ _ | .coeHit (.pathP _ _ _) _ _ _ | .coeHit (.el _) _ _ _
      | .coeHit (.glue _ _ _ _) _ _ _ =>
          intro ht h; cases h; exact ⟨.refl ht, ht⟩
      | .split φ u ψ v =>
          intro ht h
          simp only [whnfTm] at h; try unfold_reducts at h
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
      | .com A r r' φ u b =>
          intro ht h
          simp only [whnfTm, Tm.dsubst1Fast_eq, Ctx.dshiftFast_eq] at h; try unfold_reducts at h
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
              split at h
              · cases h
                have hstep : TmEq S Φ Γ (.com .unit r r' φ u b) .tt T :=
                  .conv (.com_unit hu' hb' hcap') hTyEq'
                have hall := hComCong.trans hstep
                exact ⟨hall, (hall.hasTypes hSig).2⟩
              · have hstep : TmEq S Φ Γ (.com .empty r r' φ u b) (.fhcom .empty r r' φ u b) T :=
                  .conv (.com_fhcom (A := .empty) rfl (.empty hb'.ctxWf) hu' hb' hcap') hTyEq'
                exact whnf_step hSig (hComCong.trans hstep) (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
              · have hstep : TmEq S Φ Γ (.com .bool r r' φ u b) (.fhcom .bool r r' φ u b) T :=
                  .conv (.com_fhcom (A := .bool) rfl (.bool hb'.ctxWf) hu' hb' hcap') hTyEq'
                exact whnf_step hSig (hComCong.trans hstep) (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
              · have hstep : TmEq S Φ Γ (.com .nat r r' φ u b) (.fhcom .nat r r' φ u b) T :=
                  .conv (.com_fhcom (A := .nat) rfl (.nat hb'.ctxWf) hu' hb' hcap') hTyEq'
                exact whnf_step hSig (hComCong.trans hstep) (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
              · have hstep : TmEq S Φ Γ (.com .s1 r r' φ u b) (.fhcom .s1 r r' φ u b) T :=
                  .conv (.com_fhcom (A := .s1) rfl (.s1 hb'.ctxWf) hu' hb' hcap') hTyEq'
                exact whnf_step hSig (hComCong.trans hstep) (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
              · next A0 =>
                  cases hA' with
                  | susp hA0 =>
                      have hstep : TmEq S Φ Γ (.com (.susp A0) r r' φ u b) (comSuspReduct A0 r r' φ u b) T :=
                        .conv (.com_susp hA0 hu' hb' hcap') hTyEq'
                      exact whnf_step hSig (hComCong.trans hstep) (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
              · next A0 =>
                  cases hA' with
                  | trunc hA0 =>
                      have hstep : TmEq S Φ Γ (.com (.trunc A0) r r' φ u b) (comTruncReduct A0 r r' φ u b) T :=
                        .conv (.com_trunc hA0 hu' hb' hcap') hTyEq'
                      exact whnf_step hSig (hComCong.trans hstep) (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
              · next A0 a0 a1 =>
                  cases hA' with
                  | id hA0 ha0 ha1 =>
                      have hstep : TmEq S Φ Γ (.com (.id A0 a0 a1) r r' φ u b) (comIdReduct A0 a0 a1 r r' φ u b) T :=
                        .conv (.com_id hA0 ha0 ha1 hu' hb' hcap') hTyEq'
                      exact whnf_step hSig (hComCong.trans hstep) (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
              · next A0 R0 =>
                  cases hA' with
                  | quot hA0 hR0 =>
                      have hstep : TmEq S Φ Γ (.com (.quot A0 R0) r r' φ u b) (comQuotReduct A0 R0 r r' φ u b) T :=
                        .conv (.com_quot hA0 hR0 hu' hb' hcap') hTyEq'
                      exact whnf_step hSig (hComCong.trans hstep) (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
              · next A0 B0 C0 f0 g0 =>
                  cases hA' with
                  | pushout hA0 hB0 hC0 hf0 hg0 =>
                      have hstep : TmEq S Φ Γ (.com (.pushout A0 B0 C0 f0 g0) r r' φ u b)
                          (comPushoutReduct A0 B0 C0 f0 g0 r r' φ u b) T :=
                        .conv (.com_pushout hA0 hB0 hC0 hf0 hg0 hu' hb' hcap') hTyEq'
                      exact whnf_step hSig (hComCong.trans hstep) (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
              · next Dom Cod =>
                  cases hA' with
                  | pi hDom hCod =>
                      have hstep : TmEq S Φ Γ (.com (.pi Dom Cod) r r' φ u b) (comPiReduct Dom Cod r r' φ u b) T :=
                        .conv (.com_pi hDom hCod hu' hb' hcap') hTyEq'
                      exact whnf_step hSig (hComCong.trans hstep) (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
              · next Dom Cod =>
                  cases hA' with
                  | sigma hDom hCod =>
                      have hstep : TmEq S Φ Γ (.com (.sigma Dom Cod) r r' φ u b) (comSigmaReduct Dom Cod r r' φ u b) T :=
                        .conv (.com_sigma hDom hCod hu' hb' hcap') hTyEq'
                      exact whnf_step hSig (hComCong.trans hstep) (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
              · next Body a0 a1 =>
                  cases hA' with
                  | pathP hBody ha0 ha1 =>
                      have hstep : TmEq S Φ Γ (.com (.pathP Body a0 a1) r r' φ u b) (comPathPReduct Body a0 a1 r r' φ u b) T :=
                        .conv (.com_pathP hBody ha0 ha1 hu' hb' hcap') hTyEq'
                      exact whnf_step hSig (hComCong.trans hstep) (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
              · next A0 B0 =>
                  have hFallback :
                      (match tyDown0 (.sum A0 B0) with
                       | some (.sum A1 B1) => whnfTm fuel unfoldConst S Φ Γ (.fhcom (.sum A1 B1) r r' φ u b)
                       | _ => .ok (.com (.sum A0 B0) r r' φ u b)) = .ok t' →
                      TmEq S Φ Γ (.com A r r' φ u b) t' T ∧ HasType S Φ Γ t' T := by
                    intro hf
                    split at hf
                    · next A1 B1 hdown =>
                        have hstep := com_sum_fhcom_step hdown hA' hu' hb' hcap' hTyEq'
                        exact whnf_step hSig (hComCong.trans hstep) (fun hm => whnfTm_sound hSig fuel unfoldConst hm hf)
                    · cases hf; exact ⟨hComCong, (hComCong.hasTypes hSig).2⟩
                  cases hA' with
                  | sum hA0 hB0 =>
                      obtain ⟨b', hb_ok, h⟩ := CheckOutcome.bind_ok h
                      obtain ⟨hbEq, hb''⟩ := whnfTm_sound hSig fuel true hb' hb_ok
                      split at h
                      · next b0 =>
                          cases hbot : entailsDec (d + 1) (φ.dshift :: Φ.dshift) .cbot with
                          | true =>
                              simp only [hbot, ↓reduceIte] at h
                              have hstep := com_sum_inl_bot_step hSig hA0 hB0 hu' hb' hbEq hb'' hcap'
                                (entailsDec_sound _ .cbot hbot) hTyEq'
                              exact whnf_step hSig (hComCong.trans hstep) (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
                          | false =>
                              simp only [hbot, Bool.false_eq_true, ↓reduceIte] at h
                              obtain ⟨u', hu_ok, h⟩ := CheckOutcome.bind_ok h
                              obtain ⟨huEq, hu''⟩ := whnfSideWith_sound hSig (fun hm h => whnfTm_sound hSig fuel true hm h) (by exact ⟨_, _, rfl⟩) hu' hu_ok
                              split at h
                              · next u0 =>
                                  have hstep := com_sum_inl_step hSig hA0 hB0 hu' huEq hu'' hb' hbEq hb'' hcap' hTyEq'
                                  exact whnf_step hSig (hComCong.trans hstep) (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
                              · exact hFallback h
                      · next b0 =>
                          cases hbot : entailsDec (d + 1) (φ.dshift :: Φ.dshift) .cbot with
                          | true =>
                              simp only [hbot, ↓reduceIte] at h
                              have hstep := com_sum_inr_bot_step hSig hA0 hB0 hu' hb' hbEq hb'' hcap'
                                (entailsDec_sound _ .cbot hbot) hTyEq'
                              exact whnf_step hSig (hComCong.trans hstep) (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
                          | false =>
                              simp only [hbot, Bool.false_eq_true, ↓reduceIte] at h
                              obtain ⟨u', hu_ok, h⟩ := CheckOutcome.bind_ok h
                              obtain ⟨huEq, hu''⟩ := whnfSideWith_sound hSig (fun hm h => whnfTm_sound hSig fuel true hm h) (by exact ⟨_, _, rfl⟩) hu' hu_ok
                              split at h
                              · next u0 =>
                                  have hstep := com_sum_inr_step hSig hA0 hB0 hu' huEq hu'' hb' hbEq hb'' hcap' hTyEq'
                                  exact whnf_step hSig (hComCong.trans hstep) (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
                              · exact hFallback h
                      · exact hFallback h
              · next A0 =>
                  have hFallback :
                      (match tyDown0 (.list A0) with
                       | some (.list A1) => whnfTm fuel unfoldConst S Φ Γ (.fhcom (.list A1) r r' φ u b)
                       | _ => .ok (.com (.list A0) r r' φ u b)) = .ok t' →
                      TmEq S Φ Γ (.com A r r' φ u b) t' T ∧ HasType S Φ Γ t' T := by
                    intro hf
                    split at hf
                    · next A1 hdown =>
                        have hstep := com_list_fhcom_step hdown hA' hu' hb' hcap' hTyEq'
                        exact whnf_step hSig (hComCong.trans hstep) (fun hm => whnfTm_sound hSig fuel unfoldConst hm hf)
                    · cases hf; exact ⟨hComCong, (hComCong.hasTypes hSig).2⟩
                  cases hA' with
                  | list hA0 =>
                      obtain ⟨b', hb_ok, h⟩ := CheckOutcome.bind_ok h
                      obtain ⟨hbEq, hb''⟩ := whnfTm_sound hSig fuel true hb' hb_ok
                      split at h
                      · cases hbot : entailsDec (d + 1) (φ.dshift :: Φ.dshift) .cbot with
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
                            obtain ⟨huEq, _⟩ := whnfSideWith_sound hSig (fun hm h => whnfTm_sound hSig fuel true hm h) (by exact ⟨_, rfl⟩) hu' hu_ok
                            split at h
                            · cases h
                              have hstep := hComCong.trans (.conv (.com_list_nil (r := r) (r' := r') hA0 hu' huEq hb' hbEq) hTyEq')
                              exact ⟨hstep, (hstep.hasTypes hSig).2⟩
                            · exact hFallback h
                      · next bh bt =>
                          cases hbot : entailsDec (d + 1) (φ.dshift :: Φ.dshift) .cbot with
                          | true =>
                              simp only [hbot, ↓reduceIte] at h
                              have hstep := com_list_cons_bot_step hSig hA0 hu' hb' hbEq hb'' hcap'
                                (entailsDec_sound _ .cbot hbot) hTyEq'
                              exact whnf_step hSig (hComCong.trans hstep) (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
                          | false =>
                              simp only [hbot, Bool.false_eq_true, ↓reduceIte] at h
                              obtain ⟨u', hu_ok, h⟩ := CheckOutcome.bind_ok h
                              obtain ⟨huEq, hu''⟩ := whnfSideWith_sound hSig (fun hm h => whnfTm_sound hSig fuel true hm h) (by exact ⟨_, rfl⟩) hu' hu_ok
                              split at h
                              · next uh ut =>
                                  have hstep := com_list_cons_step hSig hA0 hu' huEq hu'' hb' hbEq hb'' hcap' hTyEq'
                                  exact whnf_step hSig (hComCong.trans hstep) (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
                              · exact hFallback h
                      · exact hFallback h
              · next l =>
                  have hstep : TmEq S Φ Γ (.com (.u l) r r' φ u b) (comUReduct r r' φ u b) T :=
                    .conv (.com_u hb'.ctxWf hu' hb' hcap') hTyEq'
                  exact whnf_step hSig (hComCong.trans hstep) (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
              · next α T0 f0 B0 =>
                  cases hA' with
                  | glue hT0 hB0 hf0 =>
                      obtain ⟨hv, hvcap, hlive⟩ :=
                        com_liveTube (r' := r') (.glue hT0 hB0 hf0) hu' hb' hcap'
                      have hstep : TmEq S Φ Γ (.com (.glue α T0 f0 B0) r r' φ u b)
                          (comGlueReduct α T0 f0 B0 r r' φ (liveTube Φ φ u) b) T :=
                        .conv (hlive.trans (.com_glue hT0 hB0 hf0 hv hb' hvcap)) hTyEq'
                      exact whnf_step hSig (hComCong.trans hstep) (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
              · next a =>
                  cases h; exact ⟨hComCong, (hComCong.hasTypes hSig).2⟩
      | .fhcom A r r' φ u b =>
          intro ht h
          simp only [whnfTm, Tm.dsubst1Fast_eq, Ctx.dshiftFast_eq, Ty.dshiftFast_eq] at h; try unfold_reducts at h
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
                  split at h
                  · obtain ⟨b', hb_ok, h⟩ := CheckOutcome.bind_ok h
                    obtain ⟨hbEq, _⟩ := whnfTm_sound hSig fuel true hb hb_ok
                    split at h
                    · cases hbot : entailsDec (d + 1) (φ.dshift :: Φ.dshift) .cbot with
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
                          obtain ⟨huEq, _⟩ := whnfSideWith_sound hSig (fun hm h => whnfTm_sound hSig fuel true hm h) (by exact rfl) hu hu_ok
                          split at h
                          · cases h
                            have hstep := TmEq.conv (.fhcom_true (r := r) (r' := r') hu hb huEq hbEq) hTyEq
                            exact ⟨hstep, (hstep.hasTypes hSig).2⟩
                          · cases h; exact ⟨.refl ht, ht⟩
                    · cases hbot : entailsDec (d + 1) (φ.dshift :: Φ.dshift) .cbot with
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
                          obtain ⟨huEq, _⟩ := whnfSideWith_sound hSig (fun hm h => whnfTm_sound hSig fuel true hm h) (by exact rfl) hu hu_ok
                          split at h
                          · cases h
                            have hstep := TmEq.conv (.fhcom_false (r := r) (r' := r') hu hb huEq hbEq) hTyEq
                            exact ⟨hstep, (hstep.hasTypes hSig).2⟩
                          · cases h; exact ⟨.refl ht, ht⟩
                    · cases h; exact ⟨.refl ht, ht⟩
                  · obtain ⟨b', hb_ok, h⟩ := CheckOutcome.bind_ok h
                    obtain ⟨hbEq0, hb'0⟩ := whnfTm_sound hSig fuel true hb hb_ok
                    by_cases hlit : (isNatLit b' && entailsDec (d + 1) (φ.dshift :: Φ.dshift) .cbot) = true
                    · simp only [hlit, ↓reduceIte] at h
                      simp only [Bool.and_eq_true] at hlit
                      obtain ⟨hl, hbotB⟩ := hlit
                      cases b' with
                      | leaf k =>
                          cases k with
                          | natLit k =>
                              injection h with h; subst h
                              have hstep := fhcom_nat_natLit_bot (r' := r') (entailsDec_sound _ .cbot hbotB)
                                k hu hb hbEq0 hcap
                              exact ⟨.conv hstep hTyEq, (TmEq.conv hstep hTyEq |>.hasTypes hSig).2⟩
                          | _ => simp [isNatLit] at hl
                      | _ => simp [isNatLit] at hl
                    simp only [hlit, Bool.false_eq_true, ↓reduceIte] at h
                    obtain ⟨hbC, hb'⟩ := natCanon_sound hb'0
                    have hbEq := hbEq0.trans hbC
                    split at h
                    · next hbz =>
                        rw [hbz] at hbEq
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
                            obtain ⟨huEq0, hu'0⟩ := whnfSideWith_sound hSig (fun hm h => whnfTm_sound hSig fuel true hm h) (by exact rfl) hu hu_ok
                            obtain ⟨huC, hu'⟩ := natCanon_sound hu'0
                            have huEq := huEq0.trans huC
                            split at h
                            · next huz =>
                                rw [huz] at huEq; cases h
                                have hstep := TmEq.conv (.fhcom_zero (r := r) (r' := r') hu hb huEq hbEq) hTyEq
                                exact ⟨hstep, (hstep.hasTypes hSig).2⟩
                            · cases h; exact ⟨.refl ht, ht⟩
                    · next b0 hbs =>
                        rw [hbs] at hbEq hb'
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
                            obtain ⟨huEq0, hu'0⟩ := whnfSideWith_sound hSig (fun hm h => whnfTm_sound hSig fuel true hm h) (by exact rfl) hu hu_ok
                            obtain ⟨huC, hu'⟩ := natCanon_sound hu'0
                            have huEq := huEq0.trans huC
                            split at h
                            · next u0 hus =>
                                rw [hus] at huEq hu'
                                have hu0 : HasType S (φ.dshift :: Φ.dshift) Γ.dshift u0 .nat :=
                                  (hu'.inv_succ hSig).1
                                have hcapSucc : TmEq S (φ :: Φ) Γ (.succ (u0.dsubst1 r)) (.succ b0) .nat :=
                                  (huEq.dsubst1_face r).sym.trans (hcap.trans (hbEq.faceCons φ))
                                have hcap0 := TmEq.succ_inj hSig hcapSucc
                                have hstep := TmEq.conv (.fhcom_succ (r' := r') hu hu0 huEq hb hb0 hbEq hcap hcap0) hTyEq
                                exact whnf_step hSig hstep (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
                            · cases h; exact ⟨.refl ht, ht⟩
                    · cases h; exact ⟨.refl ht, ht⟩
                  · next A0 B0 =>
                      cases hA with
                      | sum hA0 hB0 =>
                          obtain ⟨b', hb_ok, h⟩ := CheckOutcome.bind_ok h
                          obtain ⟨hbEq, hb'⟩ := whnfTm_sound hSig fuel true hb hb_ok
                          split at h
                          · next b0 =>
                              cases hbot : entailsDec (d + 1) (φ.dshift :: Φ.dshift) .cbot with
                              | true =>
                                  simp only [hbot, ↓reduceIte] at h
                                  have hstep := fhcom_inl_bot_step (r' := r') hSig hA0 hB0 hu hb hbEq hb' hcap
                                    (entailsDec_sound _ .cbot hbot) hTyEq
                                  exact whnf_step hSig hstep (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
                              | false =>
                                  simp only [hbot, Bool.false_eq_true, ↓reduceIte] at h
                                  obtain ⟨u', hu_ok, h⟩ := CheckOutcome.bind_ok h
                                  obtain ⟨huEq, hu'⟩ := whnfSideWith_sound hSig (fun hm h => whnfTm_sound hSig fuel true hm h) (by exact ⟨_, _, rfl⟩) hu hu_ok
                                  split at h
                                  · next u0 =>
                                      have hstep := fhcom_inl_step (r' := r') hSig hA0 hB0 hu huEq hu' hb hbEq hb' hcap hTyEq
                                      exact whnf_step hSig hstep (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
                                  · cases h; exact ⟨.refl ht, ht⟩
                          · next b0 =>
                              cases hbot : entailsDec (d + 1) (φ.dshift :: Φ.dshift) .cbot with
                              | true =>
                                  simp only [hbot, ↓reduceIte] at h
                                  have hstep := fhcom_inr_bot_step (r' := r') hSig hA0 hB0 hu hb hbEq hb' hcap
                                    (entailsDec_sound _ .cbot hbot) hTyEq
                                  exact whnf_step hSig hstep (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
                              | false =>
                                  simp only [hbot, Bool.false_eq_true, ↓reduceIte] at h
                                  obtain ⟨u', hu_ok, h⟩ := CheckOutcome.bind_ok h
                                  obtain ⟨huEq, hu'⟩ := whnfSideWith_sound hSig (fun hm h => whnfTm_sound hSig fuel true hm h) (by exact ⟨_, _, rfl⟩) hu hu_ok
                                  split at h
                                  · next u0 =>
                                      have hstep := fhcom_inr_step (r' := r') hSig hA0 hB0 hu huEq hu' hb hbEq hb' hcap hTyEq
                                      exact whnf_step hSig hstep (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
                                  · cases h; exact ⟨.refl ht, ht⟩
                          · cases h; exact ⟨.refl ht, ht⟩
                  · next A0 =>
                      cases hA with
                      | list hA0 =>
                          obtain ⟨b', hb_ok, h⟩ := CheckOutcome.bind_ok h
                          obtain ⟨hbEq, hb'⟩ := whnfTm_sound hSig fuel true hb hb_ok
                          split at h
                          · cases hbot : entailsDec (d + 1) (φ.dshift :: Φ.dshift) .cbot with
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
                                obtain ⟨huEq, _⟩ := whnfSideWith_sound hSig (fun hm h => whnfTm_sound hSig fuel true hm h) (by exact ⟨_, rfl⟩) hu hu_ok
                                split at h
                                · cases h
                                  have hstep := TmEq.conv (.fhcom_nil (r := r) (r' := r') hA0 hu huEq hb hbEq) hTyEq
                                  exact ⟨hstep, (hstep.hasTypes hSig).2⟩
                                · cases h; exact ⟨.refl ht, ht⟩
                          · next bh bt =>
                              cases hbot : entailsDec (d + 1) (φ.dshift :: Φ.dshift) .cbot with
                              | true =>
                                  simp only [hbot, ↓reduceIte] at h
                                  have hstep := fhcom_cons_bot_step (r' := r') hSig hA0 hu hb hbEq hb' hcap
                                    (entailsDec_sound _ .cbot hbot) hTyEq
                                  exact whnf_step hSig hstep (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
                              | false =>
                                  simp only [hbot, Bool.false_eq_true, ↓reduceIte] at h
                                  obtain ⟨u', hu_ok, h⟩ := CheckOutcome.bind_ok h
                                  obtain ⟨huEq, hu'⟩ := whnfSideWith_sound hSig (fun hm h => whnfTm_sound hSig fuel true hm h) (by exact ⟨_, rfl⟩) hu hu_ok
                                  split at h
                                  · next uh ut =>
                                      have hstep := fhcom_cons_step (r' := r') hSig hA0 hu huEq hu' hb hbEq hb' hcap hTyEq
                                      exact whnf_step hSig hstep (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
                                  · cases h; exact ⟨.refl ht, ht⟩
                          · cases h; exact ⟨.refl ht, ht⟩
                  · cases h; exact ⟨.refl ht, ht⟩
      | .cGlue φ u e b =>
          intro ht h
          simp only [whnfTm] at h; try unfold_reducts at h
          obtain ⟨l, hu, hb, he, hTyEq⟩ := ht.inv_cGlue hSig
          split at h
          · next hφ =>
              have hstep : TmEq S Φ Γ (.cGlue φ u e b) u T :=
                .conv (.cGlue_face (entailsDec_sound Φ φ hφ) hu hb he) hTyEq
              exact whnf_step hSig hstep (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          · cases h; exact ⟨.refl ht, ht⟩
      | .glueTm φ U e B u a =>
          intro ht h
          simp only [whnfTm] at h; try unfold_reducts at h
          obtain ⟨hU, hB, he, hu, ha, hbd, hTyEq⟩ := ht.inv_glueTm hSig
          split at h
          · next hφ =>
              have hstep : TmEq S Φ Γ (.glueTm φ U e B u a) u T :=
                .conv (.glueTm_face (entailsDec_sound Φ φ hφ) hU hB he hu ha hbd) hTyEq
              exact whnf_step hSig hstep (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          · cases h; exact ⟨.refl ht, ht⟩
      | .unglue φ e B g =>
          intro ht h
          simp only [whnfTm] at h; try unfold_reducts at h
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
            split at h
            · next φ' U' e' B' u' a' =>
                split at h
                · next hmatch =>
                    rcases hmatch with ⟨rfl, rfl, rfl⟩
                    obtain ⟨hU', hB', he', hu', ha', hbd', _⟩ := hg'.inv_glueTm hSig
                    have hBeta : TmEq S Φ Γ (.unglue φ e B (.glueTm φ U' e B u' a')) a' T :=
                      .conv (.unglue_beta hU' hB' he' hu' ha' hbd') hTyEq
                    exact whnf_step hSig (hCong.trans hBeta)
                      (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
                · cases h; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
            · cases h; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
      | .lift a =>
          intro ht h
          simp only [whnfTm] at h; try unfold_reducts at h
          obtain ⟨l, ha, hTyEq⟩ := ht.inv_lift hSig
          obtain ⟨a', ha_ok, h⟩ := CheckOutcome.bind_ok h
          obtain ⟨haEq, ha'⟩ := whnfTm_sound hSig fuel true ha ha_ok
          have hCong : TmEq S Φ Γ (.lift a) (.lift a') T :=
            .conv (.lift_cong haEq) hTyEq
          split at h
          · next l' =>
              cases h
              have hU := ha'.inv_cEmpty hSig
              have hstep := hCong.trans (.conv (.lift_cEmpty l' ha'.ctxWf) ((TyEq.u_succ_cong hU).trans hTyEq))
              exact ⟨hstep, (hstep.hasTypes hSig).2⟩
          · next l' =>
              cases h
              have hU := ha'.inv_cUnit hSig
              have hstep := hCong.trans (.conv (.lift_cUnit l' ha'.ctxWf) ((TyEq.u_succ_cong hU).trans hTyEq))
              exact ⟨hstep, (hstep.hasTypes hSig).2⟩
          · next l' =>
              cases h
              have hU := ha'.inv_cBool hSig
              have hstep := hCong.trans (.conv (.lift_cBool l' ha'.ctxWf) ((TyEq.u_succ_cong hU).trans hTyEq))
              exact ⟨hstep, (hstep.hasTypes hSig).2⟩
          · next l' =>
              cases h
              have hU := ha'.inv_cNat hSig
              have hstep := hCong.trans (.conv (.lift_cNat l' ha'.ctxWf) ((TyEq.u_succ_cong hU).trans hTyEq))
              exact ⟨hstep, (hstep.hasTypes hSig).2⟩
          · next l' j =>
              cases h
              obtain ⟨hjl, hU⟩ := ha'.inv_cU hSig
              have hstep := hCong.trans (.conv (.lift_cU hjl ha'.ctxWf) ((TyEq.u_succ_cong hU).trans hTyEq))
              exact ⟨hstep, (hstep.hasTypes hSig).2⟩
          · next x y =>
              cases h
              obtain ⟨_, _, hx, hy, hU⟩ := ha'.inv_cSum hSig
              have hstep := hCong.trans (.conv (.lift_cSum hx hy) ((TyEq.u_succ_cong hU).trans hTyEq))
              exact ⟨hstep, (hstep.hasTypes hSig).2⟩
          · next x y =>
              cases h
              obtain ⟨_, _, hx, hy, hU⟩ := ha'.inv_cPi hSig
              have hstep := hCong.trans (.conv (.lift_cPi hx hy) ((TyEq.u_succ_cong hU).trans hTyEq))
              exact ⟨hstep, (hstep.hasTypes hSig).2⟩
          · next x y =>
              cases h
              obtain ⟨_, _, hx, hy, hU⟩ := ha'.inv_cSigma hSig
              have hstep := hCong.trans (.conv (.lift_cSigma hx hy) ((TyEq.u_succ_cong hU).trans hTyEq))
              exact ⟨hstep, (hstep.hasTypes hSig).2⟩
          · next x x0 x1 =>
              cases h
              obtain ⟨_, hx, hx0, hx1, hU⟩ := ha'.inv_cPathP hSig
              have hstep := hCong.trans (.conv (.lift_cPathP hx hx0 hx1) ((TyEq.u_succ_cong hU).trans hTyEq))
              exact ⟨hstep, (hstep.hasTypes hSig).2⟩
          · next φ u e b =>
              obtain ⟨_, hu, hb, he, hU⟩ := ha'.inv_cGlue hSig
              have hstep := hCong.trans (.conv (.lift_cGlue hu hb he) ((TyEq.u_succ_cong hU).trans hTyEq))
              exact whnf_step hSig hstep (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          · next x =>
              cases h
              obtain ⟨_, hx, hU⟩ := ha'.inv_cList hSig
              have hstep := hCong.trans (.conv (.lift_cList hx) ((TyEq.u_succ_cong hU).trans hTyEq))
              exact ⟨hstep, (hstep.hasTypes hSig).2⟩
          · next l' =>
              cases h
              have hU := ha'.inv_cS1 hSig
              have hstep := hCong.trans (.conv (.lift_cS1 l' ha'.ctxWf) ((TyEq.u_succ_cong hU).trans hTyEq))
              exact ⟨hstep, (hstep.hasTypes hSig).2⟩
          · next x =>
              cases h
              obtain ⟨_, hx, hU⟩ := ha'.inv_cSusp hSig
              have hstep := hCong.trans (.conv (.lift_cSusp hx) ((TyEq.u_succ_cong hU).trans hTyEq))
              exact ⟨hstep, (hstep.hasTypes hSig).2⟩
          · next x =>
              cases h
              obtain ⟨_, hx, hU⟩ := ha'.inv_cTrunc hSig
              have hstep := hCong.trans (.conv (.lift_cTrunc hx) ((TyEq.u_succ_cong hU).trans hTyEq))
              exact ⟨hstep, (hstep.hasTypes hSig).2⟩
          · next x x0 x1 =>
              cases h
              obtain ⟨_, hx, hx0, hx1, hU⟩ := ha'.inv_cId hSig
              have hstep := hCong.trans (.conv (.lift_cId hx hx0 hx1) ((TyEq.u_succ_cong hU).trans hTyEq))
              exact ⟨hstep, (hstep.hasTypes hSig).2⟩
          · next x y =>
              cases h
              obtain ⟨_, _, hx, hy, hU⟩ := ha'.inv_cQuot hSig
              have hstep := hCong.trans (.conv (.lift_cQuot hx hy) ((TyEq.u_succ_cong hU).trans hTyEq))
              exact ⟨hstep, (hstep.hasTypes hSig).2⟩
          · next a b c f g =>
              cases h
              obtain ⟨_, _, _, ha0, hb0, hc0, hf0, hg0, hU⟩ := ha'.inv_cPushout hSig
              have hstep := hCong.trans (.conv (.lift_cPushout ha0 hb0 hc0 hf0 hg0) ((TyEq.u_succ_cong hU).trans hTyEq))
              exact ⟨hstep, (hstep.hasTypes hSig).2⟩
          · cases h; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
      | .leaf k => intro ht h; cases k <;> (cases h; exact ⟨.refl ht, ht⟩)
      | .cBinder op _ _ => intro ht h; cases op <;> (cases h; exact ⟨.refl ht, ht⟩)
      | .var _
      | .succ _ | .inl _ | .inr _ | .cList _ | .cSusp _ | .inTrunc _ | .cTrunc _ | .quotIn _
      | .inlP _ | .inrP _
      | .pair _ _ | .cSum _ _ | .cons _ _
      | .lam _ _ | .plam _ | .cPathP _ _ _ | .idIn _ _ | .cId _ _ _ | .cQuot _ _
      | .cPushout _ _ _ _ _ =>
          intro ht h; cases h; exact ⟨.refl ht, ht⟩
end


end Feijoa.Kernel
