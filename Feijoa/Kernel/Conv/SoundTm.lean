import Feijoa.Kernel.Conv.Core

namespace Feijoa.Kernel

open Feijoa.Syntax
open Feijoa.Rules

/-! ## Soundness Proofs (`convTy_sound`, `convTm_sound`, `convNeut_sound`) -/

abbrev ConvTySound (S : Sig) (cty : ConvTyFn) : Prop :=
  ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n},
    TyWf S Φ Γ A → TyWf S Φ Γ B → cty Φ Γ A B = .ok true → TyEq S Φ Γ A B

abbrev ConvTmSound (S : Sig) (ctm : ConvTmFn) : Prop :=
  ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t u : Tm d n} {A : Ty d n},
    HasType S Φ Γ t A → HasType S Φ Γ u A → ctm Φ Γ t u A = .ok true → TmEq S Φ Γ t u A

abbrev ConvNeutSound (S : Sig) (cneut : ConvNeutFn) : Prop :=
  ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t u : Tm d n} {T1 T2 T0 : Ty d n},
    HasType S Φ Γ t T1 → HasType S Φ Γ u T2 → cneut Φ Γ t u = .ok (some T0) →
    TmEq S Φ Γ t u T0 ∧ TyEq S Φ Γ T0 T1 ∧ TyEq S Φ Γ T0 T2

private theorem convNeutBool_sound {S : Sig} {cneut : ConvNeutFn}
    (ihNeut : ConvNeutSound S cneut) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t u : Tm d n} {A : Ty d n} (ht : HasType S Φ Γ t A) (hu : HasType S Φ Γ u A)
    (h : convNeutBool cneut Φ Γ t u = .ok true) : TmEq S Φ Γ t u A := by
  obtain ⟨res, hr, hf⟩ := CheckOutcome.bind_ok h
  cases res with
  | none => cases hf
  | some T0 =>
      obtain ⟨heq0, hT0, _⟩ := ihNeut ht hu hr
      exact .conv heq0 hT0

private theorem stripLazyHead_sound {S : Sig} (hSig : SigWf S) {d n : Nat}
    {Φ : FaceCtx d} {Γ : Ctx d n} :
    ∀ {t : Tm d n} {T : Ty d n}, HasType S Φ Γ t T →
      TmEq S Φ Γ t (stripLazyHead Φ t) T ∧ HasType S Φ Γ (stripLazyHead Φ t) T
  | .ann e A, T, ht => by
      obtain ⟨hA, he, hTyEq⟩ := ht.inv_ann hSig
      have hstep : TmEq S Φ Γ (.ann e A) e T := .conv (.ann_beta hA he) hTyEq
      obtain ⟨heq, he'⟩ := stripLazyHead_sound hSig (hstep.hasTypes hSig).2
      exact ⟨hstep.trans heq, he'⟩
  | .com A r r' φ u b, T, ht => by
      simp only [stripLazyHead]
      cases hrr' : entailsDec d Φ (.ceq r r') with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨.refl ht, ht⟩
      | true =>
          simp only [↓reduceIte]
          obtain ⟨hA, hu, hb, hcap, hTyEq⟩ := ht.inv_com hSig
          have hstep : TmEq S Φ Γ (.com A r r' φ u b) b T :=
            .conv (.com_refl (entailsDec_sound Φ (.ceq r r') hrr') hA hu hb hcap) hTyEq
          obtain ⟨heq, hb'⟩ := stripLazyHead_sound hSig (hstep.hasTypes hSig).2
          exact ⟨hstep.trans heq, hb'⟩
  | .fhcom A r r' φ u b, T, ht => by
      simp only [stripLazyHead]
      cases hrr' : entailsDec d Φ (.ceq r r') with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨.refl ht, ht⟩
      | true =>
          simp only [↓reduceIte]
          obtain ⟨hd, hA, hu, hb, hcap, hTyEq⟩ := ht.inv_fhcom hSig
          have hstep : TmEq S Φ Γ (.fhcom A r r' φ u b) b T :=
            .conv (.fhcom_refl hd (entailsDec_sound Φ (.ceq r r') hrr') hA hu hb hcap) hTyEq
          obtain ⟨heq, hb'⟩ := stripLazyHead_sound hSig (hstep.hasTypes hSig).2
          exact ⟨hstep.trans heq, hb'⟩
  | .app f u, T, ht => by
      simp only [stripLazyHead]
      obtain ⟨A, B, hf, hu, hTyEq⟩ := ht.inv_app hSig
      obtain ⟨hfEq, hf'⟩ := stripLazyHead_sound hSig hf
      have hCong : TmEq S Φ Γ (.app f u) (.app (stripLazyHead Φ f) u) T :=
        .conv (.app_cong hfEq (.refl hu)) hTyEq
      cases hsf : stripLazyHead Φ f with
      | lam A' body =>
          rw [hsf] at hCong hf'
          dsimp only; unfold_fast
          obtain ⟨B', hA', hbody, hPiEq⟩ := hf'.inv_lam hSig
          obtain ⟨hA'A, hB'B⟩ := hPiEq.pi_inj hSig
          have hu' : HasType S Φ Γ u A' := .conv hu hA'A.sym
          have hBeta : TmEq S Φ Γ (.app (.lam A' body) u) (body.tsubst1 u) (B'.tsubst1 u) :=
            .pi_beta hA' hbody hu'
          have hBConv : TyEq S Φ Γ (B'.tsubst1 u) T :=
            (hB'B.tsubst1 hu.ctxWf hu').trans hTyEq
          have hEq := hCong.trans (.conv hBeta hBConv)
          exact ⟨hEq, (hEq.hasTypes hSig).2⟩
      | _ =>
          rw [hsf] at hCong
          exact ⟨hCong, (hCong.hasTypes hSig).2⟩
  | .fst p, T, ht => by
      simp only [stripLazyHead]
      obtain ⟨A, B, hp, hTyEq⟩ := ht.inv_fst hSig
      obtain ⟨hpEq, hp'⟩ := stripLazyHead_sound hSig hp
      have hCong : TmEq S Φ Γ (.fst p) (.fst (stripLazyHead Φ p)) T :=
        .conv (.fst_cong hpEq) hTyEq
      cases hsp : stripLazyHead Φ p with
      | pair a b =>
          rw [hsp] at hCong hp'
          obtain ⟨A', B', hA', hB', ha, hb, hSigEq⟩ := hp'.inv_pair hSig
          obtain ⟨hA'A, _⟩ := hSigEq.sigma_inj hSig
          have hEq := hCong.trans (.conv (.sigma_fst_beta hA' hB' ha hb) (hA'A.trans hTyEq))
          exact ⟨hEq, (hEq.hasTypes hSig).2⟩
      | _ =>
          rw [hsp] at hCong
          exact ⟨hCong, (hCong.hasTypes hSig).2⟩
  | .snd p, T, ht => by
      simp only [stripLazyHead]
      obtain ⟨A, B, hp, hTyEq⟩ := ht.inv_snd hSig
      obtain ⟨hpEq, hp'⟩ := stripLazyHead_sound hSig hp
      have hCong : TmEq S Φ Γ (.snd p) (.snd (stripLazyHead Φ p)) T :=
        .conv (.snd_cong hpEq) hTyEq
      cases hsp : stripLazyHead Φ p with
      | pair a b =>
          rw [hsp] at hCong hp'
          obtain ⟨A', B', hA', hB', ha, hb, hSigEq⟩ := hp'.inv_pair hSig
          obtain ⟨hA'A, hB'B⟩ := hSigEq.sigma_inj hSig
          have hBeta : TmEq S Φ Γ (.snd (.pair a b)) b (B'.tsubst1 a) :=
            .sigma_snd_beta hA' hB' ha hb
          have hBwf := (hSigEq.tyWfs hSig).2
          have hBwf2 : TyWf S Φ (.snoc Γ A) B := by cases hBwf with | sigma _ hB => exact hB
          have hFstP : TmEq S Φ Γ (.fst p) a A :=
            (TmEq.fst_cong hpEq).trans (by rw [hsp]; exact .conv (.sigma_fst_beta hA' hB' ha hb) hA'A)
          have hBConv1 : TyEq S Φ Γ (B'.tsubst1 a) (B.tsubst1 a) := hB'B.tsubst1 ha.ctxWf ha
          have hBConv2 : TyEq S Φ Γ (B.tsubst1 (.fst p)) (B.tsubst1 a) :=
            TyEq.tsubst1_cong hp.ctxWf hBwf2 (.fst hp) hFstP
          have hEq := hCong.trans (.conv hBeta (hBConv1.trans (hBConv2.sym.trans hTyEq)))
          exact ⟨hEq, (hEq.hasTypes hSig).2⟩
      | _ =>
          rw [hsp] at hCong
          exact ⟨hCong, (hCong.hasTypes hSig).2⟩
  | .papp p r, T, ht => by
      simp only [stripLazyHead]
      obtain ⟨A, a0, a1, hp, hTyEq⟩ := ht.inv_papp hSig
      obtain ⟨hpEq, hp'⟩ := stripLazyHead_sound hSig hp
      have hCong : TmEq S Φ Γ (.papp p r) (.papp (stripLazyHead Φ p) r) T :=
        .conv (.papp_cong hpEq (.refl r)) hTyEq
      cases hsp : stripLazyHead Φ p with
      | plam body =>
          rw [hsp] at hCong hp'
          dsimp only; unfold_fast
          obtain ⟨A', a0', a1', hA', hbody, h0', h1', hPathEq⟩ := hp'.inv_plam hSig
          have hA'A := hPathEq.pathP_inj hSig
          have hEq := hCong.trans (.conv (.papp_plam r hA' hbody h0' h1') ((hA'A.dsubst1 r).trans hTyEq))
          exact ⟨hEq, (hEq.hasTypes hSig).2⟩
      | _ =>
          rw [hsp] at hCong
          exact ⟨hCong, (hCong.hasTypes hSig).2⟩
  | .var _, _, ht | .const _ _, _, ht | .emptyRec _ _, _, ht | .tt, _, ht
  | .true, _, ht | .false, _, ht | .boolRec _ _ _ _, _, ht | .zero, _, ht | .natLit _, _, ht
  | .succ _, _, ht | .natRec _ _ _ _, _, ht | .inl _, _, ht | .inr _, _, ht
  | .sumRec _ _ _ _, _, ht | .lam _ _, _, ht | .pair _ _, _, ht | .plam _, _, ht
  | .abort, _, ht | .split _ _ _ _, _, ht | .cEmpty _, _, ht | .cUnit _, _, ht
  | .cBool _, _, ht | .cNat _, _, ht | .cU _ _, _, ht | .cSum _ _, _, ht
  | .cPi _ _, _, ht | .cSigma _ _, _, ht | .cPathP _ _ _, _, ht | .cGlue _ _ _ _, _, ht
  | .lift _, _, ht | .glueTm _ _ _ _ _ _, _, ht | .unglue _ _ _ _, _, ht
  | .nil, _, ht | .cons _ _, _, ht | .listRec _ _ _ _, _, ht | .cList _, _, ht
  | .base, _, ht | .loop _, _, ht | .s1Rec _ _ _ _, _, ht | .cS1 _, _, ht
  | .north, _, ht | .south, _, ht | .merid _ _, _, ht | .suspRec _ _ _ _ _, _, ht
  | .coeSusp _ _ _ _, _, ht | .cSusp _, _, ht
  | .inTrunc _, _, ht | .squash _ _ _, _, ht | .truncRec _ _ _ _, _, ht
  | .coeTrunc _ _ _ _, _, ht | .cTrunc _, _, ht
  | .idIn _ _, _, ht | .idRec _ _ _ _ _, _, ht
  | .coeId _ _ _ _ _ _, _, ht | .cId _ _ _, _, ht =>
      ⟨.refl ht, ht⟩

private theorem unfoldConstHeadOnce_sound {S : Sig} (hSig : SigWf S) {d n : Nat}
    {Φ : FaceCtx d} {Γ : Ctx d n} :
    ∀ {t t' : Tm d n} {T : Ty d n} {c : DeclId},
      HasType S Φ Γ t T → unfoldConstHeadOnce S t = some (c, t') →
      TmEq S Φ Γ t t' T ∧ HasType S Φ Γ t' T
  | .const c0 ls, t', T, c, ht, h => by
      simp only [unfoldConstHeadOnce] at h
      obtain ⟨decl, hc, hlen, hTyEq⟩ := ht.inv_const hSig
      rw [hc] at h
      cases decl with
      | mk A kind u =>
          cases kind with
          | defDecl body =>
              simp only [hlen, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, Tm.closedShiftFast_eq] at h
              obtain ⟨rfl, rfl⟩ := h
              have hEq : TmEq S Φ Γ (.const c0 ls) (body.lsubst ls).closedShift T :=
                .conv (.const_delta ht.ctxWf hc hlen) hTyEq
              exact ⟨hEq, (hEq.hasTypes hSig).2⟩
          | opaqueDecl _ => cases h
          | axiomDecl => cases h
  | .app f u, t', T, c, ht, h => by
      simp only [unfoldConstHeadOnce] at h
      cases hfU : unfoldConstHeadOnce S f with
      | none => rw [hfU] at h; cases h
      | some p =>
          rw [hfU] at h; cases h
          obtain ⟨A, B, hf, hu, hTyEq⟩ := ht.inv_app hSig
          obtain ⟨hfEq, _⟩ := unfoldConstHeadOnce_sound hSig hf hfU
          have hEq : TmEq S Φ Γ (.app f u) (.app p.2 u) T :=
            .conv (.app_cong hfEq (.refl hu)) hTyEq
          exact ⟨hEq, (hEq.hasTypes hSig).2⟩
  | .fst p, t', T, c, ht, h => by
      simp only [unfoldConstHeadOnce] at h
      cases hpU : unfoldConstHeadOnce S p with
      | none => rw [hpU] at h; cases h
      | some q =>
          rw [hpU] at h; cases h
          obtain ⟨A, B, hp, hTyEq⟩ := ht.inv_fst hSig
          obtain ⟨hpEq, _⟩ := unfoldConstHeadOnce_sound hSig hp hpU
          have hEq : TmEq S Φ Γ (.fst p) (.fst q.2) T := .conv (.fst_cong hpEq) hTyEq
          exact ⟨hEq, (hEq.hasTypes hSig).2⟩
  | .snd p, t', T, c, ht, h => by
      simp only [unfoldConstHeadOnce] at h
      cases hpU : unfoldConstHeadOnce S p with
      | none => rw [hpU] at h; cases h
      | some q =>
          rw [hpU] at h; cases h
          obtain ⟨A, B, hp, hTyEq⟩ := ht.inv_snd hSig
          obtain ⟨hpEq, _⟩ := unfoldConstHeadOnce_sound hSig hp hpU
          have hEq : TmEq S Φ Γ (.snd p) (.snd q.2) T := .conv (.snd_cong hpEq) hTyEq
          exact ⟨hEq, (hEq.hasTypes hSig).2⟩
  | .papp p r, t', T, c, ht, h => by
      simp only [unfoldConstHeadOnce] at h
      cases hpU : unfoldConstHeadOnce S p with
      | none => rw [hpU] at h; cases h
      | some q =>
          rw [hpU] at h; cases h
          obtain ⟨A, a0, a1, hp, hTyEq⟩ := ht.inv_papp hSig
          obtain ⟨hpEq, _⟩ := unfoldConstHeadOnce_sound hSig hp hpU
          have hEq : TmEq S Φ Γ (.papp p r) (.papp q.2 r) T :=
            .conv (.papp_cong hpEq (.refl r)) hTyEq
          exact ⟨hEq, (hEq.hasTypes hSig).2⟩
  | .var _, _, _, _, _, h | .emptyRec _ _, _, _, _, _, h | .tt, _, _, _, _, h
  | .true, _, _, _, _, h | .false, _, _, _, _, h | .boolRec _ _ _ _, _, _, _, _, h
  | .zero, _, _, _, _, h | .succ _, _, _, _, _, h | .natRec _ _ _ _, _, _, _, _, h
  | .inl _, _, _, _, _, h | .inr _, _, _, _, _, h | .sumRec _ _ _ _, _, _, _, _, h
  | .lam _ _, _, _, _, _, h | .pair _ _, _, _, _, _, h | .plam _, _, _, _, _, h
  | .abort, _, _, _, _, h | .split _ _ _ _, _, _, _, _, h | .com _ _ _ _ _ _, _, _, _, _, h
  | .fhcom _ _ _ _ _ _, _, _, _, _, h | .ann _ _, _, _, _, _, h
  | .cEmpty _, _, _, _, _, h | .cUnit _, _, _, _, _, h | .cBool _, _, _, _, _, h
  | .cNat _, _, _, _, _, h | .cU _ _, _, _, _, _, h | .cSum _ _, _, _, _, _, h
  | .cPi _ _, _, _, _, _, h | .cSigma _ _, _, _, _, _, h | .cPathP _ _ _, _, _, _, _, h
  | .cGlue _ _ _ _, _, _, _, _, h | .lift _, _, _, _, _, h | .glueTm _ _ _ _ _ _, _, _, _, _, h
  | .unglue _ _ _ _, _, _, _, _, h | .nil, _, _, _, _, h | .cons _ _, _, _, _, _, h
  | .listRec _ _ _ _, _, _, _, _, h | .cList _, _, _, _, _, h | .base, _, _, _, _, h
  | .loop _, _, _, _, _, h | .s1Rec _ _ _ _, _, _, _, _, h | .cS1 _, _, _, _, _, h
  | .north, _, _, _, _, h | .south, _, _, _, _, h | .merid _ _, _, _, _, _, h
  | .suspRec _ _ _ _ _, _, _, _, _, h | .coeSusp _ _ _ _, _, _, _, _, h | .cSusp _, _, _, _, _, h
  | .inTrunc _, _, _, _, _, h | .squash _ _ _, _, _, _, _, h | .truncRec _ _ _ _, _, _, _, _, h
  | .coeTrunc _ _ _ _, _, _, _, _, h | .cTrunc _, _, _, _, _, h
  | .idIn _ _, _, _, _, _, h | .idRec _ _ _ _ _, _, _, _, _, h
  | .coeId _ _ _ _ _ _, _, _, _, _, h | .cId _ _ _, _, _, _, _, h => by
      cases h

private theorem convTyDirectCore_sound {S : Sig} (hSig : SigWf S) (fuel : Nat)
    {cty : ConvTyFn} {ctm : ConvTmFn} {cneut : ConvNeutFn}
    (ihTy : ConvTySound S cty) (ihTm : ConvTmSound S ctm) (ihNeut : ConvNeutSound S cneut) :
    ConvTySound S (convTyDirectCore fuel S cty ctm cneut) := by
  intro d n Φ Γ A B hA hB h
  unfold convTyDirectCore at h
  obtain ⟨A', hA_ok, h⟩ := CheckOutcome.bind_ok h
  obtain ⟨B', hB_ok, h⟩ := CheckOutcome.bind_ok h
  obtain ⟨hAEq, hA'⟩ := whnfTy_sound hSig fuel hA hA_ok
  obtain ⟨hBEq, hB'⟩ := whnfTy_sound hSig fuel hB hB_ok
  by_cases heq : A' = B'
  · subst heq; exact hAEq.trans hBEq.sym
  · simp only [heq, ↓reduceIte] at h
    cases A' with
    | sum A1 B1 =>
        cases B' with
        | sum A2 B2 =>
            obtain ⟨h1, h2⟩ := convAnd_true h
            cases hA' with | sum hA1 hB1 => cases hB' with | sum hA2 hB2 =>
              exact hAEq.trans ((TyEq.sum (ihTy hA1 hA2 h1) (ihTy hB1 hB2 h2)).trans hBEq.sym)
        | _ => cases h
    | list A1 =>
        cases B' with
        | list A2 =>
            cases hA' with | list hA1 => cases hB' with | list hA2 =>
              exact hAEq.trans ((TyEq.list (ihTy hA1 hA2 h)).trans hBEq.sym)
        | _ => cases h
    | susp A1 =>
        cases B' with
        | susp A2 =>
            cases hA' with | susp hA1 => cases hB' with | susp hA2 =>
              exact hAEq.trans ((TyEq.susp (ihTy hA1 hA2 h)).trans hBEq.sym)
        | _ => cases h
    | trunc A1 =>
        cases B' with
        | trunc A2 =>
            cases hA' with | trunc hA1 => cases hB' with | trunc hA2 =>
              exact hAEq.trans ((TyEq.trunc (ihTy hA1 hA2 h)).trans hBEq.sym)
        | _ => cases h
    | id A1 a0 b0 =>
        cases B' with
        | id A2 a1 b1 =>
            obtain ⟨h1, hrest⟩ := convAnd_true h
            obtain ⟨h2, h3⟩ := convAnd_true hrest
            cases hA' with | id hA1 ha0 hb0 => cases hB' with | id hA2 ha1 hb1 =>
              have hAeq := ihTy hA1 hA2 h1
              have ha1' := HasType.conv ha1 hAeq.sym
              have hb1' := HasType.conv hb1 hAeq.sym
              exact hAEq.trans ((TyEq.id hAeq (ihTm ha0 ha1' h2) (ihTm hb0 hb1' h3)).trans hBEq.sym)
        | _ => cases h
    | pi A1 B1 =>
        cases B' with
        | pi A2 B2 =>
            obtain ⟨h1, h2⟩ := convAnd_true h
            cases hA' with | pi hA1 hB1 => cases hB' with | pi hA2 hB2 =>
              have hAeq := ihTy hA1 hA2 h1
              exact hAEq.trans ((TyEq.pi hA1 hAeq (ihTy hB1 (hB2.ctxConv1 hA1 hAeq) h2)).trans hBEq.sym)
        | _ => cases h
    | sigma A1 B1 =>
        cases B' with
        | sigma A2 B2 =>
            obtain ⟨h1, h2⟩ := convAnd_true h
            cases hA' with | sigma hA1 hB1 => cases hB' with | sigma hA2 hB2 =>
              have hAeq := ihTy hA1 hA2 h1
              exact hAEq.trans ((TyEq.sigma hA1 hAeq (ihTy hB1 (hB2.ctxConv1 hA1 hAeq) h2)).trans hBEq.sym)
        | _ => cases h
    | pathP A1 a0 b0 =>
        cases B' with
        | pathP A2 a1 b1 =>
            unfold_fast at h
            obtain ⟨h1, hrest⟩ := convAnd_true h
            obtain ⟨h2, h3⟩ := convAnd_true hrest
            cases hA' with | pathP hA1 ha0 hb0 => cases hB' with | pathP hA2 ha1 hb1 =>
              have hAeq := ihTy hA1 hA2 h1
              have ha1' := HasType.conv ha1 (hAeq.dsubst1 .zero).sym
              have hb1' := HasType.conv hb1 (hAeq.dsubst1 .one).sym
              exact hAEq.trans ((TyEq.pathP hAeq (ihTm ha0 ha1' h2) (ihTm hb0 hb1' h3)).trans hBEq.sym)
        | _ => cases h
    | u l1 =>
        cases B' with
        | u l2 =>
            simp only [CheckOutcome.ok.injEq] at h
            exact hAEq.trans ((TyEq.u_cong hA'.ctxWf ((Lvl.eqDec_iff _ _).mp h)).trans hBEq.sym)
        | _ => cases h
    | glue φ1 T1 e1 B1 =>
        cases B' with
        | glue φ2 T2 e2 B2 =>
            cases hφDec : cofEqDec d Φ φ1 φ2 with
            | false => simp only [hφDec, Bool.false_eq_true, ↓reduceIte] at h; cases h
            | true =>
                simp only [hφDec, ↓reduceIte] at h
                obtain ⟨h1, hrest⟩ := convAnd_true h
                obtain ⟨h2, h3⟩ := convAnd_true hrest
                cases hA' with | glue hT1 hB1 he1 => cases hB' with | glue hT2 hB2 he2 =>
                  have hφ := cofEqDec_sound Φ φ1 φ2 hφDec
                  have hT2' := hT2.faceCut (faceEntails_cons_of_cofEq (CofEq.symm hφ))
                  have hTEq := ihTy hT1 hT2' h1
                  have hBEq0 := ihTy hB1 hB2 h2
                  have he2_face := he2.faceCut (faceEntails_cons_of_cofEq (CofEq.symm hφ))
                  have hEqTy := equivTy_cong hT1 (hB1.faceCons φ1) hTEq (hBEq0.faceCons φ1)
                  have he2' := HasType.conv he2_face hEqTy.sym
                  exact hAEq.trans ((TyEq.glue_cong hφ hTEq hBEq0 (ihTm he1 he2' h3)).trans hBEq.sym)
        | _ => cases h
    | el a1 =>
        cases B' with
        | el a2 =>
            cases hA' with | el ha1 => cases hB' with | el ha2 =>
              have hNeut : convNeutBool cneut Φ Γ a1 a2 = .ok true → TyEq S Φ Γ A B := fun hn => by
                obtain ⟨res, hr, hf⟩ := CheckOutcome.bind_ok hn
                cases res with
                | none => cases hf
                | some T0 =>
                    obtain ⟨heq0, hT01, _⟩ := ihNeut ha1 ha2 hr
                    exact hAEq.trans ((TyEq.el_cong (.conv heq0 hT01)).trans hBEq.sym)
              have hRhs :
                  (match a2 with
                   | .split φ2 t2 ψ2 u2 =>
                       convAnd (cty (φ2 :: Φ) Γ (.el a1) (.el t2)) fun _ =>
                         cty (ψ2 :: Φ) Γ (.el a1) (.el u2)
                   | _ => convNeutBool cneut Φ Γ a1 a2) = .ok true → TyEq S Φ Γ A B := fun h2 => by
                cases a2 with
                | split φ2 t2 ψ2 u2 =>
                    obtain ⟨h21, h22⟩ := convAnd_true h2
                    obtain ⟨hcov, hU, ht2, hu2, hov⟩ := ha2.inv_split hSig
                    have hL : TyEq S (φ2 :: Φ) Γ (.el (.split φ2 t2 ψ2 u2)) (.el t2) :=
                      .el_cong (.split_l (.head Φ φ2) (hU.faceCons φ2)
                        (ht2.faceWeaken fun _ hx => by cases hx with | head => exact .head _ | tail _ h' => exact .tail _ (.tail _ h'))
                        (hu2.faceWeaken fun _ hx => by cases hx with | head => exact .head _ | tail _ h' => exact .tail _ (.tail _ h'))
                        (hov.faceWeaken fun _ hx => by
                          cases hx with | head => exact .head _ | tail _ hx2 => cases hx2 with | head => exact .tail _ (.head _) | tail _ h' => exact .tail _ (.tail _ (.tail _ h'))))
                    have hR : TyEq S (ψ2 :: Φ) Γ (.el (.split φ2 t2 ψ2 u2)) (.el u2) :=
                      .el_cong (.split_r (.head Φ ψ2) (hU.faceCons ψ2)
                        (ht2.faceWeaken fun _ hx => by cases hx with | head => exact .head _ | tail _ h' => exact .tail _ (.tail _ h'))
                        (hu2.faceWeaken fun _ hx => by cases hx with | head => exact .head _ | tail _ h' => exact .tail _ (.tail _ h'))
                        (hov.faceWeaken fun _ hx => by
                          cases hx with | head => exact .head _ | tail _ hx2 => cases hx2 with | head => exact .tail _ (.head _) | tail _ h' => exact .tail _ (.tail _ (.tail _ h'))))
                    have hmid := TyEq.split hcov (.el ha1) (.el ha2)
                      ((ihTy (.el (ha1.faceCons φ2)) (.el ht2) h21).trans hL.sym)
                      ((ihTy (.el (ha1.faceCons ψ2)) (.el hu2) h22).trans hR.sym)
                    exact hAEq.trans (hmid.trans hBEq.sym)
                | _ => exact hNeut h2
              cases a1 with
              | split φ1 t1 ψ1 u1 =>
                  obtain ⟨h11, h12⟩ := convAnd_true h
                  obtain ⟨hcov, hU, ht1, hu1, hov⟩ := ha1.inv_split hSig
                  have hL : TyEq S (φ1 :: Φ) Γ (.el (.split φ1 t1 ψ1 u1)) (.el t1) :=
                    .el_cong (.split_l (.head Φ φ1) (hU.faceCons φ1)
                      (ht1.faceWeaken fun _ hx => by cases hx with | head => exact .head _ | tail _ h' => exact .tail _ (.tail _ h'))
                      (hu1.faceWeaken fun _ hx => by cases hx with | head => exact .head _ | tail _ h' => exact .tail _ (.tail _ h'))
                      (hov.faceWeaken fun _ hx => by
                        cases hx with | head => exact .head _ | tail _ hx2 => cases hx2 with | head => exact .tail _ (.head _) | tail _ h' => exact .tail _ (.tail _ (.tail _ h'))))
                  have hR : TyEq S (ψ1 :: Φ) Γ (.el (.split φ1 t1 ψ1 u1)) (.el u1) :=
                    .el_cong (.split_r (.head Φ ψ1) (hU.faceCons ψ1)
                      (ht1.faceWeaken fun _ hx => by cases hx with | head => exact .head _ | tail _ h' => exact .tail _ (.tail _ h'))
                      (hu1.faceWeaken fun _ hx => by cases hx with | head => exact .head _ | tail _ h' => exact .tail _ (.tail _ h'))
                      (hov.faceWeaken fun _ hx => by
                        cases hx with | head => exact .head _ | tail _ hx2 => cases hx2 with | head => exact .tail _ (.head _) | tail _ h' => exact .tail _ (.tail _ (.tail _ h'))))
                  have hmid := TyEq.split hcov (.el ha1) (.el ha2)
                    (hL.trans (ihTy (.el ht1) (.el (ha2.faceCons φ1)) h11))
                    (hR.trans (ihTy (.el hu1) (.el (ha2.faceCons ψ1)) h12))
                  exact hAEq.trans (hmid.trans hBEq.sym)
              | _ => exact hRhs h
        | _ => cases h
    | empty | unit | bool | nat | s1 => cases h

private theorem convTyDirect_sound {S : Sig} (hSig : SigWf S) (tryFast : Bool) (fuel : Nat)
    {cty ctyNoFast : ConvTyFn} {ctm ctmNoFast : ConvTmFn} {cneut cneutNoFast : ConvNeutFn}
    (ihTy : ConvTySound S cty) (ihTyNoFast : ConvTySound S ctyNoFast)
    (ihTm : ConvTmSound S ctm) (ihTmNoFast : ConvTmSound S ctmNoFast)
    (ihNeut : ConvNeutSound S cneut) (ihNeutNoFast : ConvNeutSound S cneutNoFast) :
    ConvTySound S (convTyDirect tryFast fuel S cty ctyNoFast ctm ctmNoFast cneut cneutNoFast) := by
  intro d n Φ Γ A B hA hB h
  have hcore := convTyDirectCore_sound hSig fuel ihTy ihTm ihNeut hA hB
  have hcoreNF := convTyDirectCore_sound hSig fuel ihTyNoFast ihTmNoFast ihNeutNoFast hA hB
  cases A with
  | el a1 =>
      cases B with
      | el a2 =>
          simp only [convTyDirect] at h
          obtain ⟨l1, ha1⟩ := hA.inv_el
          obtain ⟨l2, ha2⟩ := hB.inv_el
          obtain ⟨ha1Eq, ha1'⟩ := stripLazyHead_sound hSig ha1
          obtain ⟨ha2Eq, ha2'⟩ := stripLazyHead_sound hSig ha2
          by_cases hEq : stripLazyHead Φ a1 = stripLazyHead Φ a2
          · rw [hEq] at ha1Eq
            exact (TyEq.el_cong ha1Eq).trans (TyEq.el_cong ha2Eq).sym
          · simp only [hEq, ↓reduceIte] at h
            by_cases hsf : (tryFast && sameFastHead (stripLazyHead Φ a1) (stripLazyHead Φ a2)) = true
            · simp only [hsf, ↓reduceIte] at h
              obtain ⟨okFast, hFast, h⟩ := CheckOutcome.bind_ok h
              cases okFast with
              | true =>
                  obtain ⟨res, hr, hf⟩ := CheckOutcome.bind_ok hFast
                  cases res with
                  | none => cases hf
                  | some T0 =>
                      obtain ⟨heq0, hT01, _⟩ := ihNeut ha1' ha2' hr
                      exact (TyEq.el_cong ha1Eq).trans ((TyEq.el_cong (.conv heq0 hT01)).trans (TyEq.el_cong ha2Eq).sym)
              | false => exact hcoreNF h
            · simp only [hsf] at h
              exact hcore h
      | _ => exact hcore h
  | _ => exact hcore h

theorem convTyStep_sound {S : Sig} (hSig : SigWf S) (tryFast : Bool) (fuel : Nat)
    {cty ctyNoFast : ConvTyFn} {ctm ctmNoFast : ConvTmFn} {cneut cneutNoFast : ConvNeutFn}
    (ihTy : ConvTySound S cty) (ihTyNoFast : ConvTySound S ctyNoFast)
    (ihTm : ConvTmSound S ctm) (ihTmNoFast : ConvTmSound S ctmNoFast)
    (ihNeut : ConvNeutSound S cneut) (ihNeutNoFast : ConvNeutSound S cneutNoFast) :
    ConvTySound S (convTyStep tryFast fuel S cty ctyNoFast ctm ctmNoFast cneut cneutNoFast) := by
  intro d n Φ Γ A B hA hB h
  unfold convTyStep at h
  by_cases heq : A = B
  · subst heq; exact .refl hA
  · simp only [heq, ↓reduceIte] at h
    cases hempty : Φ.isEmpty with
    | true =>
        simp only [hempty, ↓reduceIte] at h
        exact convTyDirect_sound hSig tryFast fuel ihTy ihTyNoFast ihTm ihTmNoFast ihNeut ihNeutNoFast hA hB h
    | false =>
        simp only [hempty, Bool.false_eq_true, ↓reduceIte] at h
        have hAll := convBranches_true h
        refine tyEq_split_choices (Φ.map cofNf) Φ (fun D hD => ?_) hA hB (fun C hC => ?_)
        · rcases List.mem_map.mp hD with ⟨c, hc, rfl⟩
          exact (cofNf_equiv c Φ).1 (.hyp hc)
        · have hC_Φ := faceEntails_of_choices hC
          have hAC : TyWf S (C.map eqc) Γ A := hA.faceCut hC_Φ
          have hBC : TyWf S (C.map eqc) Γ B := hB.faceCut hC_Φ
          have hC_self : ∀ e ∈ C, CofEntails (C.map eqc) (eqc e) :=
            fun e he => .hyp (List.mem_map_of_mem he)
          have hsolEnt := cofSolve_entails (C.map eqc) C DSub.id hC_self (fun k => .refl (.var k))
          have hbr := hAll C hC
          cases hsol : cofSolve DSub.id C with
          | none =>
              rw [hsol] at hsolEnt
              exact (TyEq.absurd hsolEnt hAC hBC).faceWeaken (fun _ hm => List.mem_append_left _ hm)
          | some θ =>
              rw [hsol] at hsolEnt hbr
              unfold_fast at hbr
              obtain ⟨_, _, hun⟩ := cofSolve_unifies C DSub.id θ (fun _ => rfl) hsol
              have hEmpty := faceEntails_empty_unifier hun
              have hAθ : TyWf S [] (Γ.dsubst θ) (A.dsubst θ) := (hAC.dsubst θ).faceCut hEmpty
              have hBθ : TyWf S [] (Γ.dsubst θ) (B.dsubst θ) := (hBC.dsubst θ).faceCut hEmpty
              have hEqθ := ihTy hAθ hBθ hbr
              have hθ : DSubEq (C.map eqc) DSub.id θ := fun k => hsolEnt k
              have hEqC := TyEq.of_unifier θ hθ hAC hBC (hEqθ.faceCut (FaceEntails.empty _))
              exact hEqC.faceWeaken (fun _ hm => List.mem_append_left _ hm)

private theorem inferCodeLvlExactStep_sound {S : Sig} (hSig : SigWf S) (fuel : Nat)
    {rec : {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → CheckOutcome (Option Lvl)}
    (ihRec : ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {l k : Lvl},
      HasType S Φ Γ t (.u l) → rec Φ Γ t = .ok (some k) → TyEq S Φ Γ (.u l) (.u k)) :
    ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {a : Tm d n} {l k : Lvl},
      HasType S Φ Γ a (.u l) →
      inferCodeLvlExactStep fuel S rec Φ Γ a = .ok (some k) →
      TyEq S Φ Γ (.u l) (.u k)
  | _, _, _, _, .cEmpty l', _, _, ha, h => by
      simp only [inferCodeLvlExactStep, CheckOutcome.ok.injEq, Option.some.injEq] at h
      subst h; exact (ha.inv_cEmpty hSig).sym
  | _, _, _, _, .cUnit l', _, _, ha, h => by
      simp only [inferCodeLvlExactStep, CheckOutcome.ok.injEq, Option.some.injEq] at h
      subst h; exact (ha.inv_cUnit hSig).sym
  | _, _, _, _, .cBool l', _, _, ha, h => by
      simp only [inferCodeLvlExactStep, CheckOutcome.ok.injEq, Option.some.injEq] at h
      subst h; exact (ha.inv_cBool hSig).sym
  | _, _, _, _, .cNat l', _, _, ha, h => by
      simp only [inferCodeLvlExactStep, CheckOutcome.ok.injEq, Option.some.injEq] at h
      subst h; exact (ha.inv_cNat hSig).sym
  | _, _, _, _, .cU l' _, _, _, ha, h => by
      simp only [inferCodeLvlExactStep, CheckOutcome.ok.injEq, Option.some.injEq] at h
      subst h; exact (ha.inv_cU hSig).2.sym
  | _, _, _, _, .cS1 l', _, _, ha, h => by
      simp only [inferCodeLvlExactStep, CheckOutcome.ok.injEq, Option.some.injEq] at h
      subst h; exact (ha.inv_cS1 hSig).sym
  | _, _, _, _, .cPi _ _, _, _, _, h => by simp only [inferCodeLvlExactStep] at h; cases h
  | _, _, _, _, .cSigma _ _, _, _, _, h => by simp only [inferCodeLvlExactStep] at h; cases h
  | _, _, _, _, .cSum a b, _, _, ha, h => by
      simp only [inferCodeLvlExactStep] at h
      obtain ⟨oa, ha_ok, h⟩ := CheckOutcome.bind_ok h
      cases oa with
      | none => cases h
      | some k1 =>
          obtain ⟨ob, hb_ok, h⟩ := CheckOutcome.bind_ok h
          cases ob with
          | none => cases h
          | some k2 =>
              simp only [CheckOutcome.ok.injEq, Option.some.injEq] at h
              subst h
              obtain ⟨_, _, ha1, hb1, hEq⟩ := ha.inv_cSum hSig
              exact hEq.sym.trans (.u_lmax_cong
                (inferCodeLvlExactStep_sound hSig fuel ihRec ha1 ha_ok)
                (inferCodeLvlExactStep_sound hSig fuel ihRec hb1 hb_ok))
  | _, _, Φ, Γ, .cPathP a _ _, _, _, ha, h => by
      simp only [inferCodeLvlExactStep, Ctx.dshiftFast_eq] at h
      obtain ⟨l', ha1, _, _, hEq⟩ := ha.inv_cPathP hSig
      have h1 := (inferCodeLvlExactStep_sound hSig fuel ihRec ha1 h).dsubst (DSub.single .zero)
      have hΦ : FaceCtx.dsubst (DSub.single .zero) Φ.dshift = Φ := by
        simp only [FaceCtx.dshift, FaceCtx.dsubst, List.map_map, Function.comp_def,
          Cof.dshift, Cof.dsubst_comp, DSub.single_shift, Cof.dsubst_id, List.map_id']
      rw [hΦ] at h1
      simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id, Ty.dsubst] at h1
      exact hEq.sym.trans h1
  | _, _, _, _, .cGlue _ _ _ b, _, _, ha, h => by
      simp only [inferCodeLvlExactStep] at h
      obtain ⟨_, _, hb1, _, hEq⟩ := ha.inv_cGlue hSig
      exact hEq.sym.trans (inferCodeLvlExactStep_sound hSig fuel ihRec hb1 h)
  | _, _, _, _, .lift a, _, _, ha, h => by
      simp only [inferCodeLvlExactStep] at h
      obtain ⟨oa, ha_ok, hmap⟩ := CheckOutcome.map_ok h
      cases oa with
      | none => cases hmap
      | some k1 =>
          simp only [Option.map_some, Option.some.injEq] at hmap
          subst hmap
          obtain ⟨_, ha1, hEq⟩ := ha.inv_lift hSig
          exact hEq.sym.trans (.u_succ_cong (inferCodeLvlExactStep_sound hSig fuel ihRec ha1 ha_ok))
  | _, _, _, _, .cList a, _, _, ha, h => by
      simp only [inferCodeLvlExactStep] at h
      obtain ⟨_, ha1, hEq⟩ := ha.inv_cList hSig
      exact hEq.sym.trans (inferCodeLvlExactStep_sound hSig fuel ihRec ha1 h)
  | _, _, _, _, .cSusp a, _, _, ha, h => by
      simp only [inferCodeLvlExactStep] at h
      obtain ⟨_, ha1, hEq⟩ := ha.inv_cSusp hSig
      exact hEq.sym.trans (inferCodeLvlExactStep_sound hSig fuel ihRec ha1 h)
  | _, _, _, _, .cTrunc a, _, _, ha, h => by
      simp only [inferCodeLvlExactStep] at h
      obtain ⟨_, ha1, hEq⟩ := ha.inv_cTrunc hSig
      exact hEq.sym.trans (inferCodeLvlExactStep_sound hSig fuel ihRec ha1 h)
  | _, _, _, _, .cId a _ _, _, _, ha, h => by
      simp only [inferCodeLvlExactStep] at h
      obtain ⟨_, ha1, _, _, hEq⟩ := ha.inv_cId hSig
      exact hEq.sym.trans (inferCodeLvlExactStep_sound hSig fuel ihRec ha1 h)
  | _, _, Φ, Γ, .app f u, l, k, ha, h => by
      have hfallback :
          ((synthNeutralTyWith (whnfTy fuel S Φ Γ) S Γ (.app f u)).bind fun
            | some T => (whnfTy fuel S Φ Γ T).bind fun
                | .u l' => .ok (some l')
                | _ => rec Φ Γ (.app f u)
            | none => rec Φ Γ (.app f u)) = .ok (some k) →
          TyEq S Φ Γ (.u l) (.u k) := by
        intro hf_ok
        obtain ⟨oT, hS_ok, hf_ok⟩ := CheckOutcome.bind_ok hf_ok
        cases oT with
        | none => exact ihRec ha hf_ok
        | some T =>
            obtain ⟨T', hW_ok, hf_ok⟩ := CheckOutcome.bind_ok hf_ok
            cases T' with
            | u k' =>
                simp only [CheckOutcome.ok.injEq, Option.some.injEq] at hf_ok
                subst hf_ok
                have hEq1 := synthNeutralTyWith_sound hSig (fun hA hw => whnfTy_sound hSig fuel hA hw) ha hS_ok
                have hEq2 := (whnfTy_sound hSig fuel (hEq1.tyWfs hSig).1 hW_ok).1
                exact hEq1.sym.trans hEq2
            | _ => exact ihRec ha hf_ok
      simp only [inferCodeLvlExactStep] at h
      cases f with
      | lam A body =>
          cases body with
          | var i =>
              cases i with
              | mk val isLt =>
                  cases val with
                  | zero =>
                      obtain ⟨A', hW_ok, h⟩ := CheckOutcome.bind_ok h
                      cases A' with
                      | u k' =>
                          simp only [CheckOutcome.ok.injEq, Option.some.injEq] at h
                          subst h
                          obtain ⟨A0, B0, hf, hu, hEq0⟩ := ha.inv_app hSig
                          obtain ⟨B1, hAwf, hVar, hPiEq⟩ := hf.inv_lam hSig
                          have hVarEq : TyEq S Φ (.snoc Γ A) A.tshift B1 := hVar.inv_var hSig
                          have hu' : HasType S Φ Γ u A := .conv hu hPiEq.pi_inj_dom.sym
                          have hB1 : TyEq S Φ Γ A (B1.tsubst1 u) := by
                            simpa only [Ty.tsubst1_tshift] using hVarEq.tsubst1 ha.ctxWf hu'
                          have hB10 : TyEq S Φ Γ (B1.tsubst1 u) (B0.tsubst1 u) := hPiEq.pi_inj_cod hu'
                          have hW := (whnfTy_sound hSig fuel hAwf hW_ok).1
                          exact hEq0.sym.trans (hB10.sym.trans (hB1.sym.trans hW))
                      | _ => exact ihRec ha h
                  | succ m => exact hfallback h
          | _ => exact hfallback h
      | _ => exact hfallback h
  | _, _, Φ, Γ, .var _, _, _, ha, h
  | _, _, Φ, Γ, .const _ _, _, _, ha, h
  | _, _, Φ, Γ, .emptyRec _ _, _, _, ha, h
  | _, _, Φ, Γ, .tt, _, _, ha, h
  | _, _, Φ, Γ, .true, _, _, ha, h
  | _, _, Φ, Γ, .false, _, _, ha, h
  | _, _, Φ, Γ, .boolRec _ _ _ _, _, _, ha, h
  | _, _, Φ, Γ, .zero, _, _, ha, h
  | _, _, Φ, Γ, .natLit _, _, _, ha, h
  | _, _, Φ, Γ, .succ _, _, _, ha, h
  | _, _, Φ, Γ, .natRec _ _ _ _, _, _, ha, h
  | _, _, Φ, Γ, .inl _, _, _, ha, h
  | _, _, Φ, Γ, .inr _, _, _, ha, h
  | _, _, Φ, Γ, .sumRec _ _ _ _, _, _, ha, h
  | _, _, Φ, Γ, .lam _ _, _, _, ha, h
  | _, _, Φ, Γ, .pair _ _, _, _, ha, h
  | _, _, Φ, Γ, .fst _, _, _, ha, h
  | _, _, Φ, Γ, .snd _, _, _, ha, h
  | _, _, Φ, Γ, .plam _, _, _, ha, h
  | _, _, Φ, Γ, .papp _ _, _, _, ha, h
  | _, _, Φ, Γ, .abort, _, _, ha, h
  | _, _, Φ, Γ, .split _ _ _ _, _, _, ha, h
  | _, _, Φ, Γ, .com _ _ _ _ _ _, _, _, ha, h
  | _, _, Φ, Γ, .fhcom _ _ _ _ _ _, _, _, ha, h
  | _, _, Φ, Γ, .ann _ _, _, _, ha, h
  | _, _, Φ, Γ, .glueTm _ _ _ _ _ _, _, _, ha, h
  | _, _, Φ, Γ, .unglue _ _ _ _, _, _, ha, h
  | _, _, Φ, Γ, .nil, _, _, ha, h
  | _, _, Φ, Γ, .cons _ _, _, _, ha, h
  | _, _, Φ, Γ, .listRec _ _ _ _, _, _, ha, h
  | _, _, Φ, Γ, .base, _, _, ha, h
  | _, _, Φ, Γ, .loop _, _, _, ha, h
  | _, _, Φ, Γ, .s1Rec _ _ _ _, _, _, ha, h
  | _, _, Φ, Γ, .north, _, _, ha, h
  | _, _, Φ, Γ, .south, _, _, ha, h
  | _, _, Φ, Γ, .merid _ _, _, _, ha, h
  | _, _, Φ, Γ, .suspRec _ _ _ _ _, _, _, ha, h
  | _, _, Φ, Γ, .coeSusp _ _ _ _, _, _, ha, h
  | _, _, Φ, Γ, .inTrunc _, _, _, ha, h
  | _, _, Φ, Γ, .squash _ _ _, _, _, ha, h
  | _, _, Φ, Γ, .truncRec _ _ _ _, _, _, ha, h
  | _, _, Φ, Γ, .coeTrunc _ _ _ _, _, _, ha, h
  | _, _, Φ, Γ, .idIn _ _, _, _, ha, h
  | _, _, Φ, Γ, .idRec _ _ _ _ _, _, _, ha, h
  | _, _, Φ, Γ, .coeId _ _ _ _ _ _, _, _, ha, h => by
      simp only [inferCodeLvlExactStep] at h
      obtain ⟨oT, hS_ok, h⟩ := CheckOutcome.bind_ok h
      cases oT with
      | none => exact ihRec ha h
      | some T =>
          obtain ⟨T', hW_ok, h⟩ := CheckOutcome.bind_ok h
          cases T' with
          | u k' =>
              simp only [CheckOutcome.ok.injEq, Option.some.injEq] at h
              subst h
              have hEq1 := synthNeutralTyWith_sound hSig (fun hA hw => whnfTy_sound hSig fuel hA hw) ha hS_ok
              have hEq2 := (whnfTy_sound hSig fuel (hEq1.tyWfs hSig).1 hW_ok).1
              exact hEq1.sym.trans hEq2
          | _ => exact ihRec ha h

private theorem inferCodeLvlExact_sound {S : Sig} (hSig : SigWf S) :
    ∀ (fuel : Nat) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {a : Tm d n} {l k : Lvl},
      HasType S Φ Γ a (.u l) →
      inferCodeLvlExact fuel S Φ Γ a = .ok (some k) →
      TyEq S Φ Γ (.u l) (.u k)
  | 0, _, _, _, _, _, _, _, ha, h =>
      inferCodeLvlExactStep_sound hSig 0 (fun _ h0 => by cases h0) ha h
  | fuel + 1, _, _, _, _, _, _, _, ha, h =>
      inferCodeLvlExactStep_sound hSig (fuel + 1) (fun ht hrec => by
        obtain ⟨t', hW_ok, hrec⟩ := CheckOutcome.bind_ok hrec
        split at hrec
        · cases hrec
        · have ht' := (whnfTm_sound hSig (fuel + 1) true ht hW_ok).2
          exact inferCodeLvlExact_sound hSig fuel ht' hrec) ha h

private theorem inferCodeLvl_sound {S : Sig} (hSig : SigWf S) (fuel : Nat) :
    ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {a : Tm d n} {l k : Lvl},
      HasType S Φ Γ a (.u l) →
      inferCodeLvl fuel S Φ Γ a = .ok (some k) →
      HasType S Φ Γ a (.u k)
  | _, _, _, _, .cEmpty l', _, _, ha, h => by
      simp only [inferCodeLvl, CheckOutcome.ok.injEq, Option.some.injEq] at h
      subst h; exact .cEmpty l' ha.ctxWf
  | _, _, _, _, .cUnit l', _, _, ha, h => by
      simp only [inferCodeLvl, CheckOutcome.ok.injEq, Option.some.injEq] at h
      subst h; exact .cUnit l' ha.ctxWf
  | _, _, _, _, .cBool l', _, _, ha, h => by
      simp only [inferCodeLvl, CheckOutcome.ok.injEq, Option.some.injEq] at h
      subst h; exact .cBool l' ha.ctxWf
  | _, _, _, _, .cNat l', _, _, ha, h => by
      simp only [inferCodeLvl, CheckOutcome.ok.injEq, Option.some.injEq] at h
      subst h; exact .cNat l' ha.ctxWf
  | _, _, _, _, .cU l' j, _, _, ha, h => by
      simp only [inferCodeLvl, CheckOutcome.ok.injEq, Option.some.injEq] at h
      subst h; exact .cU (ha.inv_cU hSig).1 ha.ctxWf
  | _, _, _, _, .cS1 l', _, _, ha, h => by
      simp only [inferCodeLvl, CheckOutcome.ok.injEq, Option.some.injEq] at h
      subst h; exact .cS1 l' ha.ctxWf
  | _, _, _, _, .cSum a b, _, _, ha, h => by
      simp only [inferCodeLvl] at h
      obtain ⟨oa, ha_ok, h⟩ := CheckOutcome.bind_ok h
      cases oa with
      | none => cases h
      | some k1 =>
          obtain ⟨ob, hb_ok, h⟩ := CheckOutcome.bind_ok h
          cases ob with
          | none => cases h
          | some k2 =>
              simp only [CheckOutcome.ok.injEq, Option.some.injEq] at h
              subst h
              obtain ⟨_, _, ha1, hb1, _⟩ := ha.inv_cSum hSig
              exact .cSum (inferCodeLvl_sound hSig fuel ha1 ha_ok) (inferCodeLvl_sound hSig fuel hb1 hb_ok)
  | _, _, _, _, .cPi a b, _, _, ha, h => by
      simp only [inferCodeLvl] at h
      obtain ⟨oa, ha_ok, h⟩ := CheckOutcome.bind_ok h
      cases oa with
      | none => cases h
      | some k1 =>
          obtain ⟨ob, hb_ok, h⟩ := CheckOutcome.bind_ok h
          cases ob with
          | none => cases h
          | some k2 =>
              simp only [CheckOutcome.ok.injEq, Option.some.injEq] at h
              subst h
              obtain ⟨_, _, ha1, hb1, _⟩ := ha.inv_cPi hSig
              exact .cPi (inferCodeLvl_sound hSig fuel ha1 ha_ok) (inferCodeLvl_sound hSig fuel hb1 hb_ok)
  | _, _, _, _, .cSigma a b, _, _, ha, h => by
      simp only [inferCodeLvl] at h
      obtain ⟨oa, ha_ok, h⟩ := CheckOutcome.bind_ok h
      cases oa with
      | none => cases h
      | some k1 =>
          obtain ⟨ob, hb_ok, h⟩ := CheckOutcome.bind_ok h
          cases ob with
          | none => cases h
          | some k2 =>
              simp only [CheckOutcome.ok.injEq, Option.some.injEq] at h
              subst h
              obtain ⟨_, _, ha1, hb1, _⟩ := ha.inv_cSigma hSig
              exact .cSigma (inferCodeLvl_sound hSig fuel ha1 ha_ok) (inferCodeLvl_sound hSig fuel hb1 hb_ok)
  | _, _, _, _, .cPathP a a0 a1, _, _, ha, h => by
      simp only [inferCodeLvl, Ctx.dshiftFast_eq] at h
      obtain ⟨_, ha1, h0, h1, _⟩ := ha.inv_cPathP hSig
      exact .cPathP (inferCodeLvl_sound hSig fuel ha1 h) h0 h1
  | _, _, _, _, .cGlue φ t e b, _, _, ha, h => by
      simp only [inferCodeLvl] at h
      obtain ⟨ot, ht_ok, h⟩ := CheckOutcome.bind_ok h
      cases ot with
      | none => cases h
      | some kt =>
          obtain ⟨ob, hb_ok, h⟩ := CheckOutcome.bind_ok h
          cases ob with
          | none => cases h
          | some kb =>
              cases heq : Lvl.eqDec kt kb with
              | false => simp only [heq, Bool.false_eq_true, ↓reduceIte] at h; cases h
              | true =>
                  simp only [heq, ↓reduceIte, CheckOutcome.ok.injEq, Option.some.injEq] at h
                  subst h
                  obtain ⟨_, ht1, hb1, he1, _⟩ := ha.inv_cGlue hSig
                  have ht_kt := inferCodeLvl_sound hSig fuel ht1 ht_ok
                  have hb_kb := inferCodeLvl_sound hSig fuel hb1 hb_ok
                  exact .cGlue (.conv ht_kt (.u_cong ht_kt.ctxWf ((Lvl.eqDec_iff _ _).mp heq))) hb_kb he1
  | _, _, _, _, .lift a, _, _, ha, h => by
      simp only [inferCodeLvl] at h
      obtain ⟨oa, ha_ok, hmap⟩ := CheckOutcome.map_ok h
      cases oa with
      | none => cases hmap
      | some k1 =>
          simp only [Option.map_some, Option.some.injEq] at hmap
          subst hmap
          obtain ⟨_, ha1, _⟩ := ha.inv_lift hSig
          exact .lift (inferCodeLvl_sound hSig fuel ha1 ha_ok)
  | _, _, _, _, .cList a, _, _, ha, h => by
      simp only [inferCodeLvl] at h
      obtain ⟨_, ha1, _⟩ := ha.inv_cList hSig
      exact .cList (inferCodeLvl_sound hSig fuel ha1 h)
  | _, _, _, _, .cSusp a, _, _, ha, h => by
      simp only [inferCodeLvl] at h
      obtain ⟨_, ha1, _⟩ := ha.inv_cSusp hSig
      exact .cSusp (inferCodeLvl_sound hSig fuel ha1 h)
  | _, _, _, _, .cTrunc a, _, _, ha, h => by
      simp only [inferCodeLvl] at h
      obtain ⟨_, ha1, _⟩ := ha.inv_cTrunc hSig
      exact .cTrunc (inferCodeLvl_sound hSig fuel ha1 h)
  | _, _, _, _, .cId a a0 a1, _, _, ha, h => by
      simp only [inferCodeLvl] at h
      obtain ⟨_, ha1, h0, h1, _⟩ := ha.inv_cId hSig
      exact .cId (inferCodeLvl_sound hSig fuel ha1 h) h0 h1
  | _, _, Φ, Γ, .var _, _, _, ha, h
  | _, _, Φ, Γ, .const _ _, _, _, ha, h
  | _, _, Φ, Γ, .emptyRec _ _, _, _, ha, h
  | _, _, Φ, Γ, .tt, _, _, ha, h
  | _, _, Φ, Γ, .true, _, _, ha, h
  | _, _, Φ, Γ, .false, _, _, ha, h
  | _, _, Φ, Γ, .boolRec _ _ _ _, _, _, ha, h
  | _, _, Φ, Γ, .zero, _, _, ha, h
  | _, _, Φ, Γ, .natLit _, _, _, ha, h
  | _, _, Φ, Γ, .succ _, _, _, ha, h
  | _, _, Φ, Γ, .natRec _ _ _ _, _, _, ha, h
  | _, _, Φ, Γ, .inl _, _, _, ha, h
  | _, _, Φ, Γ, .inr _, _, _, ha, h
  | _, _, Φ, Γ, .sumRec _ _ _ _, _, _, ha, h
  | _, _, Φ, Γ, .lam _ _, _, _, ha, h
  | _, _, Φ, Γ, .app _ _, _, _, ha, h
  | _, _, Φ, Γ, .pair _ _, _, _, ha, h
  | _, _, Φ, Γ, .fst _, _, _, ha, h
  | _, _, Φ, Γ, .snd _, _, _, ha, h
  | _, _, Φ, Γ, .plam _, _, _, ha, h
  | _, _, Φ, Γ, .papp _ _, _, _, ha, h
  | _, _, Φ, Γ, .abort, _, _, ha, h
  | _, _, Φ, Γ, .split _ _ _ _, _, _, ha, h
  | _, _, Φ, Γ, .com _ _ _ _ _ _, _, _, ha, h
  | _, _, Φ, Γ, .fhcom _ _ _ _ _ _, _, _, ha, h
  | _, _, Φ, Γ, .ann _ _, _, _, ha, h
  | _, _, Φ, Γ, .glueTm _ _ _ _ _ _, _, _, ha, h
  | _, _, Φ, Γ, .unglue _ _ _ _, _, _, ha, h
  | _, _, Φ, Γ, .nil, _, _, ha, h
  | _, _, Φ, Γ, .cons _ _, _, _, ha, h
  | _, _, Φ, Γ, .listRec _ _ _ _, _, _, ha, h
  | _, _, Φ, Γ, .base, _, _, ha, h
  | _, _, Φ, Γ, .loop _, _, _, ha, h
  | _, _, Φ, Γ, .s1Rec _ _ _ _, _, _, ha, h
  | _, _, Φ, Γ, .north, _, _, ha, h
  | _, _, Φ, Γ, .south, _, _, ha, h
  | _, _, Φ, Γ, .merid _ _, _, _, ha, h
  | _, _, Φ, Γ, .suspRec _ _ _ _ _, _, _, ha, h
  | _, _, Φ, Γ, .coeSusp _ _ _ _, _, _, ha, h
  | _, _, Φ, Γ, .inTrunc _, _, _, ha, h
  | _, _, Φ, Γ, .squash _ _ _, _, _, ha, h
  | _, _, Φ, Γ, .truncRec _ _ _ _, _, _, ha, h
  | _, _, Φ, Γ, .coeTrunc _ _ _ _, _, _, ha, h
  | _, _, Φ, Γ, .idIn _ _, _, _, ha, h
  | _, _, Φ, Γ, .idRec _ _ _ _ _, _, _, ha, h
  | _, _, Φ, Γ, .coeId _ _ _ _ _ _, _, _, ha, h => by
      simp only [inferCodeLvl] at h
      exact .conv ha (inferCodeLvlExact_sound hSig fuel ha h)

private theorem convTmCanonCore_sound {S : Sig} (hSig : SigWf S) (fuel : Nat)
    {ctm : ConvTmFn} {cneut : ConvNeutFn}
    (ihTm : ConvTmSound S ctm) (ihNeut : ConvNeutSound S cneut) :
    ConvTmSound S (convTmCanonCore fuel S ctm cneut) := by
  intro d n Φ Γ t u A ht hu h
  have hNeut : convNeutBool cneut Φ Γ t u = .ok true → TmEq S Φ Γ t u A :=
    convNeutBool_sound ihNeut ht hu
  cases A with
  | bool =>
      cases t with
      | true => cases u with | true => exact .refl ht | _ => exact hNeut h
      | false => cases u with | false => exact .refl ht | _ => exact hNeut h
      | _ => exact hNeut h
  | nat =>
      obtain ⟨htC, ht'⟩ := natCanon_sound ht
      obtain ⟨huC, hu'⟩ := natCanon_sound hu
      dsimp only [convTmCanonCore] at h
      generalize natCanon t = t' at h htC ht'
      generalize natCanon u = u' at h huC hu'
      cases t' with
      | zero =>
          cases u' with
          | zero => exact htC.trans huC.sym
          | _ => exact hNeut h
      | succ k1 =>
          cases u' with
          | succ k2 =>
              exact htC.trans ((TmEq.succ_cong (ihTm (ht'.inv_succ hSig).1 (hu'.inv_succ hSig).1 h)).trans
                huC.sym)
          | _ => exact hNeut h
      | _ => exact hNeut h
  | sum A1 A2 =>
      cases t with
      | inl a1 =>
          cases u with
          | inl a2 =>
              obtain ⟨_, _, _, _, ha1, hEq1⟩ := ht.inv_inl hSig
              obtain ⟨_, _, _, _, ha2, hEq2⟩ := hu.inv_inl hSig
              cases ht.tyWf hSig with
              | sum hA1 hA2 =>
                  exact .inl_cong hA1 hA2
                    (ihTm (.conv ha1 (hEq1.sum_inj hSig).1) (.conv ha2 (hEq2.sum_inj hSig).1) h)
          | _ => exact hNeut h
      | inr b1 =>
          cases u with
          | inr b2 =>
              obtain ⟨_, _, _, _, hb1, hEq1⟩ := ht.inv_inr hSig
              obtain ⟨_, _, _, _, hb2, hEq2⟩ := hu.inv_inr hSig
              cases ht.tyWf hSig with
              | sum hA1 hA2 =>
                  exact .inr_cong hA1 hA2
                    (ihTm (.conv hb1 (hEq1.sum_inj hSig).2) (.conv hb2 (hEq2.sum_inj hSig).2) h)
          | _ => exact hNeut h
      | _ => exact hNeut h
  | list A1 =>
      cases t with
      | nil => cases u with | nil => exact .refl ht | _ => exact hNeut h
      | cons h1 t1 =>
          cases u with
          | cons h2 t2 =>
              dsimp only [convTmCanonCore] at h
              obtain ⟨hh_ok, ht_ok⟩ := convAnd_true h
              obtain ⟨_, _, hh1, ht1, hEq1⟩ := ht.inv_cons hSig
              obtain ⟨_, _, hh2, ht2, hEq2⟩ := hu.inv_cons hSig
              exact .cons_cong
                (ihTm (.conv hh1 hEq1.list_inj) (.conv hh2 hEq2.list_inj) hh_ok)
                (ihTm (.conv ht1 hEq1) (.conv ht2 hEq2) ht_ok)
          | _ => exact hNeut h
      | _ => exact hNeut h
  | s1 =>
      cases t with
      | base => cases u with | base => exact .refl ht | _ => exact hNeut h
      | loop r1 =>
          cases u with
          | loop r2 =>
              dsimp only [convTmCanonCore] at h
              cases hr : entailsDec d Φ (.ceq r1 r2) with
              | false => simp only [hr, Bool.false_eq_true, ↓reduceIte] at h; cases h
              | true => exact .loop_cong ht.ctxWf (entailsDec_sound Φ (.ceq r1 r2) hr)
          | _ => exact hNeut h
      | _ => exact hNeut h
  | susp A1 =>
      cases t with
      | north => cases u with | north => exact .refl ht | _ => exact hNeut h
      | south => cases u with | south => exact .refl ht | _ => exact hNeut h
      | merid a1 r1 =>
          cases u with
          | merid a2 r2 =>
              dsimp only [convTmCanonCore] at h
              cases hr : entailsDec d Φ (.ceq r1 r2) with
              | false => simp only [hr, Bool.false_eq_true, ↓reduceIte] at h; cases h
              | true =>
                  simp only [hr, ↓reduceIte] at h
                  obtain ⟨A1', _, ha1, hEq1⟩ := ht.inv_merid hSig
                  obtain ⟨A2', _, ha2, hEq2⟩ := hu.inv_merid hSig
                  have ha1' := HasType.conv ha1 hEq1.susp_inj
                  have ha2' := HasType.conv ha2 hEq2.susp_inj
                  exact .merid_cong (ihTm ha1' ha2' h) (entailsDec_sound Φ (.ceq r1 r2) hr)
          | _ => exact hNeut h
      | _ => exact hNeut h
  | trunc A1 =>
      cases t with
      | inTrunc a1 =>
          cases u with
          | inTrunc a2 =>
              dsimp only [convTmCanonCore] at h
              obtain ⟨A1', _, ha1, hEq1⟩ := ht.inv_inTrunc hSig
              obtain ⟨A2', _, ha2, hEq2⟩ := hu.inv_inTrunc hSig
              have ha1' := HasType.conv ha1 hEq1.trunc_inj
              have ha2' := HasType.conv ha2 hEq2.trunc_inj
              exact .inTrunc_cong (ihTm ha1' ha2' h)
          | _ => exact hNeut h
      | squash x1 y1 r1 =>
          cases u with
          | squash x2 y2 r2 =>
              dsimp only [convTmCanonCore] at h
              cases hr : entailsDec d Φ (.ceq r1 r2) with
              | false => simp only [hr, Bool.false_eq_true, ↓reduceIte] at h; cases h
              | true =>
                  simp only [hr, ↓reduceIte] at h
                  obtain ⟨hx_ok, hy_ok⟩ := convAnd_true h
                  obtain ⟨A1', _, hx1, hy1, hEq1⟩ := ht.inv_squash hSig
                  obtain ⟨A2', _, hx2, hy2, hEq2⟩ := hu.inv_squash hSig
                  have hx1' := HasType.conv hx1 hEq1
                  have hx2' := HasType.conv hx2 hEq2
                  have hy1' := HasType.conv hy1 hEq1
                  have hy2' := HasType.conv hy2 hEq2
                  exact .squash_cong (ihTm hx1' hx2' hx_ok) (ihTm hy1' hy2' hy_ok)
                    (entailsDec_sound Φ (.ceq r1 r2) hr)
          | _ => exact hNeut h
      | _ => exact hNeut h
  | id A1 a0 a1 =>
      cases t with
      | idIn φ1 p1 =>
          cases u with
          | idIn φ2 p2 =>
              dsimp only [convTmCanonCore] at h
              cases hφ : cofEqDec d Φ φ1 φ2 with
              | false => simp only [hφ, Bool.false_eq_true, ↓reduceIte] at h; cases h
              | true =>
                  simp only [hφ, ↓reduceIte, Ty.dshiftFast_eq] at h
                  obtain ⟨A1', a0', a1', _, _, _, hp1, hc1, hId1⟩ := ht.inv_idIn hSig
                  obtain ⟨A2', b0', b1', _, _, _, hp2, _, hId2⟩ := hu.inv_idIn hSig
                  obtain ⟨hA1, ha0, ha1⟩ := (ht.tyWf hSig).inv_id
                  have hAA1 : TyEq S Φ Γ A1' A1 := .id_inj_ty hId1
                  have h001 : TmEq S Φ Γ a0' a0 A1' := .id_inj_left hId1
                  have h111 : TmEq S Φ Γ a1' a1 A1' := .id_inj_right hId1
                  have hAA2 : TyEq S Φ Γ A2' A1 := .id_inj_ty hId2
                  have h002 : TmEq S Φ Γ b0' a0 A2' := .id_inj_left hId2
                  have h112 : TmEq S Φ Γ b1' a1 A2' := .id_inj_right hId2
                  have hp1' : HasType S Φ Γ p1 (.pathP A1.dshift a0 a1) :=
                    .conv hp1 (.pathP hAA1.dshift (by rw [Ty.dsubst1_dshift]; exact h001)
                      (by rw [Ty.dsubst1_dshift]; exact h111))
                  have hp2' : HasType S Φ Γ p2 (.pathP A1.dshift a0 a1) :=
                    .conv hp2 (.pathP hAA2.dshift (by rw [Ty.dsubst1_dshift]; exact h002)
                      (by rw [Ty.dsubst1_dshift]; exact h112))
                  have hc1' : TmEq S (φ1.dshift :: Φ.dshift) Γ.dshift (.papp p1.dshift (.var 0)) a0.dshift A1.dshift :=
                    .conv (hc1.trans (h001.dshift.faceCons _)) (hAA1.dshift.faceCons _)
                  exact .idIn_cong hA1 ha0 ha1 (cofEqDec_sound Φ φ1 φ2 hφ) (ihTm hp1' hp2' h) hc1'
          | _ => exact hNeut h
      | _ => exact hNeut h
  | u l =>
      cases t with
      | cEmpty l1 =>
          cases u with
          | cEmpty l2 =>
              dsimp only [convTmCanonCore] at h
              simp only [CheckOutcome.ok.injEq] at h
              exact .conv (.cEmpty_cong ht.ctxWf ((Lvl.eqDec_iff _ _).mp h)) (ht.inv_cEmpty hSig)
          | _ => exact hNeut h
      | cUnit l1 =>
          cases u with
          | cUnit l2 =>
              dsimp only [convTmCanonCore] at h
              simp only [CheckOutcome.ok.injEq] at h
              exact .conv (.cUnit_cong ht.ctxWf ((Lvl.eqDec_iff _ _).mp h)) (ht.inv_cUnit hSig)
          | _ => exact hNeut h
      | cBool l1 =>
          cases u with
          | cBool l2 =>
              dsimp only [convTmCanonCore] at h
              simp only [CheckOutcome.ok.injEq] at h
              exact .conv (.cBool_cong ht.ctxWf ((Lvl.eqDec_iff _ _).mp h)) (ht.inv_cBool hSig)
          | _ => exact hNeut h
      | cNat l1 =>
          cases u with
          | cNat l2 =>
              dsimp only [convTmCanonCore] at h
              simp only [CheckOutcome.ok.injEq] at h
              exact .conv (.cNat_cong ht.ctxWf ((Lvl.eqDec_iff _ _).mp h)) (ht.inv_cNat hSig)
          | _ => exact hNeut h
      | cU l1 j1 =>
          cases u with
          | cU l2 j2 =>
              dsimp only [convTmCanonCore] at h
              simp only [CheckOutcome.ok.injEq, Bool.and_eq_true] at h
              obtain ⟨hlt1, hU1⟩ := ht.inv_cU hSig
              exact .conv (.cU_cong ht.ctxWf hlt1 ((Lvl.eqDec_iff _ _).mp h.1) ((Lvl.eqDec_iff _ _).mp h.2)) hU1
          | _ => exact hNeut h
      | cSum a1 b1 =>
          cases u with
          | cSum a2 b2 =>
              dsimp only [convTmCanonCore] at h
              obtain ⟨o1, h1_ok, h⟩ := CheckOutcome.bind_ok h
              cases o1 with
              | none => exact hNeut h
              | some k1 =>
                  obtain ⟨o1', h1'_ok, h⟩ := CheckOutcome.bind_ok h
                  cases o1' with
                  | none => exact hNeut h
                  | some k1' =>
                      obtain ⟨o2, h2_ok, h⟩ := CheckOutcome.bind_ok h
                      cases o2 with
                      | none => exact hNeut h
                      | some k2 =>
                          obtain ⟨o2', h2'_ok, h⟩ := CheckOutcome.bind_ok h
                          cases o2' with
                          | none => exact hNeut h
                          | some k2' =>
                              cases hcond : (Lvl.eqDec k1 k1' && Lvl.eqDec k2 k2' && Lvl.eqDec (.lmax k1 k2) l) with
                              | false => simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h; cases h
                              | true =>
                                  simp only [hcond, ↓reduceIte] at h
                                  simp only [Bool.and_eq_true] at hcond
                                  obtain ⟨⟨hk1, hk2⟩, hmax⟩ := hcond
                                  obtain ⟨h1, h2⟩ := convAnd_true h
                                  obtain ⟨_, _, ha1_0, hb1_0, _⟩ := ht.inv_cSum hSig
                                  obtain ⟨_, _, ha2_0, hb2_0, _⟩ := hu.inv_cSum hSig
                                  have ha1 := inferCodeLvl_sound hSig fuel ha1_0 h1_ok
                                  have ha2 := HasType.conv (inferCodeLvl_sound hSig fuel ha2_0 h1'_ok)
                                    (.u_cong ht.ctxWf ((Lvl.eqDec_iff _ _).mp hk1).symm)
                                  have hb1 := inferCodeLvl_sound hSig fuel hb1_0 h2_ok
                                  have hb2 := HasType.conv (inferCodeLvl_sound hSig fuel hb2_0 h2'_ok)
                                    (.u_cong ht.ctxWf ((Lvl.eqDec_iff _ _).mp hk2).symm)
                                  exact .conv (.cSum_cong (ihTm ha1 ha2 h1) (ihTm hb1 hb2 h2))
                                    (.u_cong ht.ctxWf ((Lvl.eqDec_iff _ _).mp hmax))
          | _ => exact hNeut h
      | cPi a1 b1 =>
          cases u with
          | cPi a2 b2 =>
              dsimp only [convTmCanonCore] at h
              obtain ⟨o1, h1_ok, h⟩ := CheckOutcome.bind_ok h
              cases o1 with
              | none => exact hNeut h
              | some k1 =>
                  obtain ⟨o1', h1'_ok, h⟩ := CheckOutcome.bind_ok h
                  cases o1' with
                  | none => exact hNeut h
                  | some k1' =>
                      obtain ⟨o2, h2_ok, h⟩ := CheckOutcome.bind_ok h
                      cases o2 with
                      | none => exact hNeut h
                      | some k2 =>
                          obtain ⟨o2', h2'_ok, h⟩ := CheckOutcome.bind_ok h
                          cases o2' with
                          | none => exact hNeut h
                          | some k2' =>
                              cases hcond : (Lvl.eqDec k1 k1' && Lvl.eqDec k2 k2' && Lvl.eqDec (.lmax k1 k2) l) with
                              | false => simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h; cases h
                              | true =>
                                  simp only [hcond, ↓reduceIte] at h
                                  simp only [Bool.and_eq_true] at hcond
                                  obtain ⟨⟨hk1, hk2⟩, hmax⟩ := hcond
                                  obtain ⟨h1, h2⟩ := convAnd_true h
                                  obtain ⟨_, _, ha1_0, hb1_0, _⟩ := ht.inv_cPi hSig
                                  obtain ⟨_, _, ha2_0, hb2_0, _⟩ := hu.inv_cPi hSig
                                  have ha1 := inferCodeLvl_sound hSig fuel ha1_0 h1_ok
                                  have ha2 := HasType.conv (inferCodeLvl_sound hSig fuel ha2_0 h1'_ok)
                                    (.u_cong ht.ctxWf ((Lvl.eqDec_iff _ _).mp hk1).symm)
                                  have haEq := ihTm ha1 ha2 h1
                                  have hb1 := inferCodeLvl_sound hSig fuel hb1_0 h2_ok
                                  have hb2_raw := inferCodeLvl_sound hSig fuel hb2_0 h2'_ok
                                  have hb2 : HasType S Φ (.snoc Γ (.el a1)) b2 (.u k2) :=
                                    (HasType.conv hb2_raw (.u_cong hb2_raw.ctxWf ((Lvl.eqDec_iff _ _).mp hk2).symm)).ctxConv1
                                      (.el ha1) (.el_cong haEq)
                                  exact .conv (.cPi_cong ha1 haEq (ihTm hb1 hb2 h2))
                                    (.u_cong ht.ctxWf ((Lvl.eqDec_iff _ _).mp hmax))
          | _ => exact hNeut h
      | cSigma a1 b1 =>
          cases u with
          | cSigma a2 b2 =>
              dsimp only [convTmCanonCore] at h
              obtain ⟨o1, h1_ok, h⟩ := CheckOutcome.bind_ok h
              cases o1 with
              | none => exact hNeut h
              | some k1 =>
                  obtain ⟨o1', h1'_ok, h⟩ := CheckOutcome.bind_ok h
                  cases o1' with
                  | none => exact hNeut h
                  | some k1' =>
                      obtain ⟨o2, h2_ok, h⟩ := CheckOutcome.bind_ok h
                      cases o2 with
                      | none => exact hNeut h
                      | some k2 =>
                          obtain ⟨o2', h2'_ok, h⟩ := CheckOutcome.bind_ok h
                          cases o2' with
                          | none => exact hNeut h
                          | some k2' =>
                              cases hcond : (Lvl.eqDec k1 k1' && Lvl.eqDec k2 k2' && Lvl.eqDec (.lmax k1 k2) l) with
                              | false => simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h; cases h
                              | true =>
                                  simp only [hcond, ↓reduceIte] at h
                                  simp only [Bool.and_eq_true] at hcond
                                  obtain ⟨⟨hk1, hk2⟩, hmax⟩ := hcond
                                  obtain ⟨h1, h2⟩ := convAnd_true h
                                  obtain ⟨_, _, ha1_0, hb1_0, _⟩ := ht.inv_cSigma hSig
                                  obtain ⟨_, _, ha2_0, hb2_0, _⟩ := hu.inv_cSigma hSig
                                  have ha1 := inferCodeLvl_sound hSig fuel ha1_0 h1_ok
                                  have ha2 := HasType.conv (inferCodeLvl_sound hSig fuel ha2_0 h1'_ok)
                                    (.u_cong ht.ctxWf ((Lvl.eqDec_iff _ _).mp hk1).symm)
                                  have haEq := ihTm ha1 ha2 h1
                                  have hb1 := inferCodeLvl_sound hSig fuel hb1_0 h2_ok
                                  have hb2_raw := inferCodeLvl_sound hSig fuel hb2_0 h2'_ok
                                  have hb2 : HasType S Φ (.snoc Γ (.el a1)) b2 (.u k2) :=
                                    (HasType.conv hb2_raw (.u_cong hb2_raw.ctxWf ((Lvl.eqDec_iff _ _).mp hk2).symm)).ctxConv1
                                      (.el ha1) (.el_cong haEq)
                                  exact .conv (.cSigma_cong ha1 haEq (ihTm hb1 hb2 h2))
                                    (.u_cong ht.ctxWf ((Lvl.eqDec_iff _ _).mp hmax))
          | _ => exact hNeut h
      | cPathP a1 u0 v0 =>
          cases u with
          | cPathP a2 u1 v1 =>
              dsimp only [convTmCanonCore] at h
              unfold_fast at h
              obtain ⟨h1, hrest⟩ := convAnd_true h
              obtain ⟨h2, h3⟩ := convAnd_true hrest
              obtain ⟨_, ha1, hu0, hv0, hEq1⟩ := ht.inv_cPathP hSig
              obtain ⟨_, ha2, hu1, hv1, hEq2⟩ := hu.inv_cPathP hSig
              have haEq := ihTm (.conv ha1 hEq1.dshift) (.conv ha2 hEq2.dshift) h1
              have hu1' := HasType.conv hu1 (TyEq.el_cong (haEq.dsubst1 .zero)).sym
              have hv1' := HasType.conv hv1 (TyEq.el_cong (haEq.dsubst1 .one)).sym
              exact .cPathP_cong haEq (ihTm hu0 hu1' h2) (ihTm hv0 hv1' h3)
          | _ => exact hNeut h
      | cGlue φ1 t1 e1 b1 =>
          cases u with
          | cGlue φ2 t2 e2 b2 =>
              dsimp only [convTmCanonCore] at h
              cases hφDec : cofEqDec d Φ φ1 φ2 with
              | false => simp only [hφDec, Bool.false_eq_true, ↓reduceIte] at h; cases h
              | true =>
                  simp only [hφDec, ↓reduceIte] at h
                  obtain ⟨h1, hrest⟩ := convAnd_true h
                  obtain ⟨h2, h3⟩ := convAnd_true hrest
                  obtain ⟨_, ht1, hb1, he1, hEq1⟩ := ht.inv_cGlue hSig
                  obtain ⟨_, ht2, hb2, he2, hEq2⟩ := hu.inv_cGlue hSig
                  have hφ := cofEqDec_sound Φ φ1 φ2 hφDec
                  have ht1' := HasType.conv ht1 (hEq1.faceCons φ1)
                  have ht2' := (HasType.conv ht2 (hEq2.faceCons φ2)).faceCut (faceEntails_cons_of_cofEq (CofEq.symm hφ))
                  have htEq := ihTm ht1' ht2' h1
                  have hb1' := HasType.conv hb1 hEq1
                  have hbEq := ihTm hb1' (.conv hb2 hEq2) h2
                  have he2_face := he2.faceCut (faceEntails_cons_of_cofEq (CofEq.symm hφ))
                  have hEqTy := equivTy_cong (TyWf.el ht1') ((TyWf.el hb1').faceCons φ1)
                    (.el_cong htEq) (.el_cong (hbEq.faceCons φ1))
                  have he2' := HasType.conv he2_face hEqTy.sym
                  exact .cGlue_cong hφ htEq hbEq (ihTm he1 he2' h3)
          | _ => exact hNeut h
      | cList a1 =>
          cases u with
          | cList a2 =>
              dsimp only [convTmCanonCore] at h
              obtain ⟨_, ha1, hEq1⟩ := ht.inv_cList hSig
              obtain ⟨_, ha2, hEq2⟩ := hu.inv_cList hSig
              exact .cList_cong (ihTm (.conv ha1 hEq1) (.conv ha2 hEq2) h)
          | _ => exact hNeut h
      | cS1 l1 =>
          cases u with
          | cS1 l2 =>
              dsimp only [convTmCanonCore] at h
              simp only [CheckOutcome.ok.injEq] at h
              exact .conv (.cS1_cong ht.ctxWf ((Lvl.eqDec_iff _ _).mp h)) (ht.inv_cS1 hSig)
          | _ => exact hNeut h
      | cSusp a1 =>
          cases u with
          | cSusp a2 =>
              dsimp only [convTmCanonCore] at h
              obtain ⟨_, ha1, hEq1⟩ := ht.inv_cSusp hSig
              obtain ⟨_, ha2, hEq2⟩ := hu.inv_cSusp hSig
              exact .cSusp_cong (ihTm (.conv ha1 hEq1) (.conv ha2 hEq2) h)
          | _ => exact hNeut h
      | cTrunc a1 =>
          cases u with
          | cTrunc a2 =>
              dsimp only [convTmCanonCore] at h
              obtain ⟨_, ha1, hEq1⟩ := ht.inv_cTrunc hSig
              obtain ⟨_, ha2, hEq2⟩ := hu.inv_cTrunc hSig
              exact .cTrunc_cong (ihTm (.conv ha1 hEq1) (.conv ha2 hEq2) h)
          | _ => exact hNeut h
      | cId a1 u0 v0 =>
          cases u with
          | cId a2 u1 v1 =>
              dsimp only [convTmCanonCore] at h
              obtain ⟨h1, hrest⟩ := convAnd_true h
              obtain ⟨h2, h3⟩ := convAnd_true hrest
              obtain ⟨_, ha1, hu0, hv0, hEq1⟩ := ht.inv_cId hSig
              obtain ⟨_, ha2, hu1, hv1, hEq2⟩ := hu.inv_cId hSig
              have haEq := ihTm (.conv ha1 hEq1) (.conv ha2 hEq2) h1
              have hu1' := HasType.conv hu1 (TyEq.el_cong haEq).sym
              have hv1' := HasType.conv hv1 (TyEq.el_cong haEq).sym
              exact .cId_cong haEq (ihTm hu0 hu1' h2) (ihTm hv0 hv1' h3)
          | _ => exact hNeut h
      | lift a1 =>
          cases u with
          | lift a2 =>
              dsimp only [convTmCanonCore] at h
              have hLiftFallback : ∀ (l' : Lvl),
                  HasType S Φ Γ (.lift a1) (.u l') →
                  HasType S Φ Γ (.lift a2) (.u l') →
                  (∀ (hc : convNeutBool cneut Φ Γ (.lift a1) (.lift a2) = .ok true),
                    TmEq S Φ Γ (.lift a1) (.lift a2) (.u l')) →
                  ((inferCodeLvl fuel S Φ Γ a1).bind fun
                    | none => convNeutBool cneut Φ Γ (.lift a1) (.lift a2)
                    | some k1 =>
                        (inferCodeLvl fuel S Φ Γ a2).bind fun
                          | none => convNeutBool cneut Φ Γ (.lift a1) (.lift a2)
                          | some k2 =>
                              if Lvl.eqDec k1 k2 && Lvl.eqDec (.succ k1) l' then
                                ctm Φ Γ a1 a2 (.u k1)
                              else .ok false) = .ok true →
                  TmEq S Φ Γ (.lift a1) (.lift a2) (.u l') := by
                intro l' ht' hu' hNeut' h'
                obtain ⟨o1, h1_ok, h'⟩ := CheckOutcome.bind_ok h'
                cases o1 with
                | none => exact hNeut' h'
                | some k1 =>
                    obtain ⟨o2, h2_ok, h'⟩ := CheckOutcome.bind_ok h'
                    cases o2 with
                    | none => exact hNeut' h'
                    | some k2 =>
                        cases hcond : (Lvl.eqDec k1 k2 && Lvl.eqDec (.succ k1) l') with
                        | false => simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h'; cases h'
                        | true =>
                            simp only [hcond, ↓reduceIte] at h'
                            simp only [Bool.and_eq_true] at hcond
                            obtain ⟨hk, hsucc⟩ := hcond
                            obtain ⟨_, ha1_0, _⟩ := ht'.inv_lift hSig
                            obtain ⟨_, ha2_0, _⟩ := hu'.inv_lift hSig
                            have ha1 := inferCodeLvl_sound hSig fuel ha1_0 h1_ok
                            have ha2 := HasType.conv (inferCodeLvl_sound hSig fuel ha2_0 h2_ok)
                              (.u_cong ht'.ctxWf ((Lvl.eqDec_iff _ _).mp hk).symm)
                            exact .conv (.lift_cong (ihTm ha1 ha2 h'))
                              (.u_cong ht'.ctxWf ((Lvl.eqDec_iff _ _).mp hsucc))
              cases l with
              | succ k =>
                  obtain ⟨_, ha1, hEq1⟩ := ht.inv_lift hSig
                  obtain ⟨_, ha2, hEq2⟩ := hu.inv_lift hSig
                  exact .lift_cong (ihTm (.conv ha1 (TyEq.u_pred_inj hEq1)) (.conv ha2 (TyEq.u_pred_inj hEq2)) h)
              | zero => exact hLiftFallback .zero ht hu hNeut h
              | lmax l1 l2 => exact hLiftFallback (.lmax l1 l2) ht hu hNeut h
              | lvar i => exact hLiftFallback (.lvar i) ht hu hNeut h
          | _ => exact hNeut h
      | _ => exact hNeut h
  | _ => exact hNeut h

private theorem convTmCanon_sound {S : Sig} (hSig : SigWf S) (fuel : Nat)
    {ctm : ConvTmFn} {cneut : ConvNeutFn}
    (ihTm : ConvTmSound S ctm) (ihNeut : ConvNeutSound S cneut) :
    ConvTmSound S (convTmCanon fuel S ctm cneut) := by
  intro d n Φ Γ t u A ht hu h
  unfold convTmCanon at h
  by_cases heq : t = u
  · subst heq; exact .refl ht
  · simp only [heq, ↓reduceIte] at h
    split at h
    · next φ1 t1 ψ1 u1 =>
        obtain ⟨h1, h2⟩ := convAnd_true h
        obtain ⟨hcov, hA, ht1, hu1, hov⟩ := ht.inv_split hSig
        have hL : TmEq S (φ1 :: Φ) Γ (.split φ1 t1 ψ1 u1) t1 A :=
          .split_l (.head Φ φ1) (hA.faceCons φ1)
            (ht1.faceWeaken fun _ hx => by cases hx with | head => exact .head _ | tail _ h' => exact .tail _ (.tail _ h'))
            (hu1.faceWeaken fun _ hx => by cases hx with | head => exact .head _ | tail _ h' => exact .tail _ (.tail _ h'))
            (hov.faceWeaken fun _ hx => by
              cases hx with | head => exact .head _ | tail _ hx2 => cases hx2 with | head => exact .tail _ (.head _) | tail _ h' => exact .tail _ (.tail _ (.tail _ h')))
        have hR : TmEq S (ψ1 :: Φ) Γ (.split φ1 t1 ψ1 u1) u1 A :=
          .split_r (.head Φ ψ1) (hA.faceCons ψ1)
            (ht1.faceWeaken fun _ hx => by cases hx with | head => exact .head _ | tail _ h' => exact .tail _ (.tail _ h'))
            (hu1.faceWeaken fun _ hx => by cases hx with | head => exact .head _ | tail _ h' => exact .tail _ (.tail _ h'))
            (hov.faceWeaken fun _ hx => by
              cases hx with | head => exact .head _ | tail _ hx2 => cases hx2 with | head => exact .tail _ (.head _) | tail _ h' => exact .tail _ (.tail _ (.tail _ h')))
        exact .split hcov ht hu (hL.trans (ihTm ht1 (hu.faceCons φ1) h1)) (hR.trans (ihTm hu1 (hu.faceCons ψ1) h2))
    · split at h
      · next φ2 t2 ψ2 u2 =>
          obtain ⟨h1, h2⟩ := convAnd_true h
          obtain ⟨hcov, hA, ht2, hu2, hov⟩ := hu.inv_split hSig
          have hL : TmEq S (φ2 :: Φ) Γ (.split φ2 t2 ψ2 u2) t2 A :=
            .split_l (.head Φ φ2) (hA.faceCons φ2)
              (ht2.faceWeaken fun _ hx => by cases hx with | head => exact .head _ | tail _ h' => exact .tail _ (.tail _ h'))
              (hu2.faceWeaken fun _ hx => by cases hx with | head => exact .head _ | tail _ h' => exact .tail _ (.tail _ h'))
              (hov.faceWeaken fun _ hx => by
                cases hx with | head => exact .head _ | tail _ hx2 => cases hx2 with | head => exact .tail _ (.head _) | tail _ h' => exact .tail _ (.tail _ (.tail _ h')))
          have hR : TmEq S (ψ2 :: Φ) Γ (.split φ2 t2 ψ2 u2) u2 A :=
            .split_r (.head Φ ψ2) (hA.faceCons ψ2)
              (ht2.faceWeaken fun _ hx => by cases hx with | head => exact .head _ | tail _ h' => exact .tail _ (.tail _ h'))
              (hu2.faceWeaken fun _ hx => by cases hx with | head => exact .head _ | tail _ h' => exact .tail _ (.tail _ h'))
              (hov.faceWeaken fun _ hx => by
                cases hx with | head => exact .head _ | tail _ hx2 => cases hx2 with | head => exact .tail _ (.head _) | tail _ h' => exact .tail _ (.tail _ (.tail _ h')))
          exact .split hcov ht hu ((ihTm (ht.faceCons φ2) ht2 h1).trans hL.sym) ((ihTm (ht.faceCons ψ2) hu2 h2).trans hR.sym)
      · exact convTmCanonCore_sound hSig fuel ihTm ihNeut ht hu h

private theorem convTmLazy_sound {S : Sig} (hSig : SigWf S) (fuel : Nat)
    {ctm : ConvTmFn} {cneut : ConvNeutFn}
    (ihTm : ConvTmSound S ctm) (ihNeut : ConvNeutSound S cneut) {d n : Nat} {Φ : FaceCtx d}
    {Γ : Ctx d n} {t u : Tm d n} {A' : Ty d n}
    (ht0 : HasType S Φ Γ t A') (hu0 : HasType S Φ Γ u A')
    (h : convTmLazy fuel S ctm cneut Φ Γ t u A' = .ok true) : TmEq S Φ Γ t u A' := by
  unfold convTmLazy at h
  obtain ⟨t1, ht1_ok, h⟩ := CheckOutcome.bind_ok h
  obtain ⟨u1, hu1_ok, h⟩ := CheckOutcome.bind_ok h
  obtain ⟨ht1Eq, ht1⟩ := whnfTm_sound hSig fuel false ht0 ht1_ok
  obtain ⟨hu1Eq, hu1⟩ := whnfTm_sound hSig fuel false hu0 hu1_ok
  by_cases h1 : t1 = u1
  · subst h1; exact ht1Eq.trans hu1Eq.sym
  · simp only [h1, ↓reduceIte] at h
    obtain ⟨t2, ht2_ok, h⟩ := CheckOutcome.bind_ok h
    obtain ⟨u2, hu2_ok, h⟩ := CheckOutcome.bind_ok h
    obtain ⟨ht2Eq, ht2⟩ := whnfTm_sound hSig fuel true ht1 ht2_ok
    obtain ⟨hu2Eq, hu2⟩ := whnfTm_sound hSig fuel true hu1 hu2_ok
    have hmid := convTmCanon_sound hSig fuel ihTm ihNeut ht2 hu2 h
    exact (ht1Eq.trans ht2Eq).trans (hmid.trans (hu1Eq.trans hu2Eq).sym)

/-- The literal hook is sound: equal values from `evalNatLit` give equal terms, and the fallback
    compares terms the kernel has reduced from them (`M10.0n`). -/
private theorem convNatLit_sound {S : Sig} (hSig : SigWf S) (fuel : Nat) {d n : Nat}
    {Φ : FaceCtx d} {Γ : Ctx d n} {t u : Tm d n} {k : Unit → CheckOutcome Bool}
    (ht : HasType S Φ Γ t .nat) (hu : HasType S Φ Γ u .nat)
    (hk : k () = .ok true → TmEq S Φ Γ t u .nat)
    (h : convNatLit fuel S Φ Γ t u k = .ok true) : TmEq S Φ Γ t u .nat := by
  unfold convNatLit at h
  split at h
  · obtain ⟨oa, ha, h⟩ := CheckOutcome.bind_ok h
    cases oa with
    | none => exact hk h
    | some a =>
        dsimp only at h
        obtain ⟨ob, hb, h⟩ := CheckOutcome.bind_ok h
        cases ob with
        | none => exact hk h
        | some b =>
            dsimp only at h
            simp only [CheckOutcome.ok.injEq, decide_eq_true_eq] at h
            subst h
            exact (evalNatLit_sound hSig ht ha).trans (evalNatLit_sound hSig hu hb).sym
  · exact hk h

private theorem convTmDirectCore_sound {S : Sig} (hSig : SigWf S) (fuel : Nat)
    {ctm : ConvTmFn} {cneut : ConvNeutFn}
    (ihTm : ConvTmSound S ctm) (ihNeut : ConvNeutSound S cneut) :
    ConvTmSound S (convTmDirectCore fuel S ctm cneut) := by
  intro d n Φ Γ t u A ht hu h
  unfold convTmDirectCore at h
  obtain ⟨A', hA_ok, h⟩ := CheckOutcome.bind_ok h
  obtain ⟨hAEq, hA'⟩ := whnfTy_sound hSig fuel (ht.tyWf hSig) hA_ok
  have ht0 : HasType S Φ Γ t A' := .conv ht hAEq
  have hu0 : HasType S Φ Γ u A' := .conv hu hAEq
  cases A' with
  | unit => exact .conv (.unit_eta ht0 hu0) hAEq.sym
  | pi Dom Cod =>
      unfold_fast at h
      cases hA' with
      | pi hDom _ =>
          have hΓ := ht0.ctxWf
          have ht' : HasType S Φ (.snoc Γ Dom) (.app t.tshift (.var 0)) Cod := by
            have happ := HasType.app (ht0.tshift hΓ hDom) (.var (.snoc hΓ hDom) 0)
            have hcod : (Cod.tren (TRen.lift TRen.shift)).tsubst1 (.var 0) = Cod := by
              rw [Ty.tsubst1, Ty.tsubst_tren]
              have hid : (fun x : Fin (n + 1) => TSub.single (Tm.var (d := d) 0) (TRen.lift TRen.shift x)) = TSub.id := by
                funext x; refine Fin.cases rfl (fun _ => rfl) x
              rw [hid, Ty.tsubst_id]
            rw [hcod] at happ; exact happ
          have hu' : HasType S Φ (.snoc Γ Dom) (.app u.tshift (.var 0)) Cod := by
            have happ := HasType.app (hu0.tshift hΓ hDom) (.var (.snoc hΓ hDom) 0)
            have hcod : (Cod.tren (TRen.lift TRen.shift)).tsubst1 (.var 0) = Cod := by
              rw [Ty.tsubst1, Ty.tsubst_tren]
              have hid : (fun x : Fin (n + 1) => TSub.single (Tm.var (d := d) 0) (TRen.lift TRen.shift x)) = TSub.id := by
                funext x; refine Fin.cases rfl (fun _ => rfl) x
              rw [hid, Ty.tsubst_id]
            rw [hcod] at happ; exact happ
          exact .conv (.pi_eta hDom ht0 hu0 (ihTm ht' hu' h)) hAEq.sym
  | sigma Dom Cod =>
      unfold_fast at h
      obtain ⟨h1, h2⟩ := convAnd_true h
      cases hA' with
      | sigma _ hCod =>
          have hfst := ihTm (.fst ht0) (.fst hu0) h1
          have hBeq := TyEq.tsubst1_cong ht0.ctxWf hCod (.fst ht0) hfst
          have hsndU : HasType S Φ Γ (.snd u) (Cod.tsubst1 (.fst t)) := .conv (.snd hu0) hBeq.sym
          exact .conv (.sigma_eta ht0 hu0 hfst (ihTm (.snd ht0) hsndU h2)) hAEq.sym
  | pathP Body a0 a1 =>
      unfold_fast at h
      have ht' : HasType S Φ.dshift Γ.dshift (.papp t.dshift (.var 0)) Body := by
        have hp := HasType.papp ht0.dshift (.var 0)
        have hb : (Body.dsubst (DSub.lift DSub.shift)).dsubst1 (.var 0) = Body := by
          rw [Ty.dsubst1, Ty.dsubst_comp]
          have hid : DSub.comp (DSub.single (Dim.var (d := d + 1) 0)) (DSub.lift DSub.shift) = DSub.id := by
            funext i; refine Fin.cases rfl (fun _ => rfl) i
          rw [hid, Ty.dsubst_id]
        rw [hb] at hp; exact hp
      have hu' : HasType S Φ.dshift Γ.dshift (.papp u.dshift (.var 0)) Body := by
        have hp := HasType.papp hu0.dshift (.var 0)
        have hb : (Body.dsubst (DSub.lift DSub.shift)).dsubst1 (.var 0) = Body := by
          rw [Ty.dsubst1, Ty.dsubst_comp]
          have hid : DSub.comp (DSub.single (Dim.var (d := d + 1) 0)) (DSub.lift DSub.shift) = DSub.id := by
            funext i; refine Fin.cases rfl (fun _ => rfl) i
          rw [hid, Ty.dsubst_id]
        rw [hb] at hp; exact hp
      exact .conv (.pathP_eta ht0 hu0 (ihTm ht' hu' h)) hAEq.sym
  | glue φ T e B =>
      obtain ⟨h1, h2⟩ := convAnd_true h
      cases hA' with
      | glue hT hB he =>
          have hFace : TyEq S (φ :: Φ) Γ (.glue φ T e B) T :=
            .glue_face (.head Φ φ)
              (hT.faceWeaken fun _ hx => by cases hx with | head => exact .head _ | tail _ h' => exact .tail _ (.tail _ h'))
              (hB.faceCons φ)
              (he.faceWeaken fun _ hx => by cases hx with | head => exact .head _ | tail _ h' => exact .tail _ (.tail _ h'))
          have htT : HasType S (φ :: Φ) Γ t T := .conv (ht0.faceCons φ) hFace
          have huT : HasType S (φ :: Φ) Γ u T := .conv (hu0.faceCons φ) hFace
          have hTeq := ihTm htT huT h1
          have hBeq := ihTm (.unglue hT hB he ht0) (.unglue hT hB he hu0) h2
          exact .conv (.glue_eta hT hB he ht0 hu0 hTeq hBeq) hAEq.sym
  | nat =>
      exact .conv (convNatLit_sound hSig fuel ht0 hu0
        (convTmLazy_sound hSig fuel ihTm ihNeut ht0 hu0) h) hAEq.sym
  | empty | bool | sum _ _ | list _ | s1 | susp _ | trunc _ | id _ _ _ | u _ | el _ =>
      exact .conv (convTmLazy_sound hSig fuel ihTm ihNeut ht0 hu0 h) hAEq.sym

private theorem convTmDirect_sound {S : Sig} (hSig : SigWf S) (tryFast : Bool) (fuel : Nat)
    {ctm ctmNoFast : ConvTmFn} {cneut cneutNoFast : ConvNeutFn}
    (ihTm : ConvTmSound S ctm) (ihTmNoFast : ConvTmSound S ctmNoFast)
    (ihNeut : ConvNeutSound S cneut) (ihNeutNoFast : ConvNeutSound S cneutNoFast) :
    ConvTmSound S (convTmDirect tryFast fuel S ctm ctmNoFast cneut cneutNoFast) := by
  intro d n Φ Γ t u A ht hu h
  unfold convTmDirect at h
  obtain ⟨ht0Eq, ht0⟩ := stripLazyHead_sound hSig ht
  obtain ⟨hu0Eq, hu0⟩ := stripLazyHead_sound hSig hu
  by_cases hEq : stripLazyHead Φ t = stripLazyHead Φ u
  · rw [hEq] at ht0Eq
    exact ht0Eq.trans hu0Eq.sym
  · simp only [hEq, ↓reduceIte] at h
    by_cases hsf : (tryFast && sameFastHead (stripLazyHead Φ t) (stripLazyHead Φ u)) = true
    · simp only [hsf, ↓reduceIte] at h
      obtain ⟨okFast, hFast, h⟩ := CheckOutcome.bind_ok h
      cases okFast with
      | true =>
          exact ht0Eq.trans ((convNeutBool_sound ihNeut ht0 hu0 hFast).trans hu0Eq.sym)
      | false =>
          have hcoreNF := convTmDirectCore_sound hSig fuel ihTmNoFast ihNeutNoFast ht0 hu0
          exact ht0Eq.trans ((hcoreNF h).trans hu0Eq.sym)
    · simp only [hsf] at h
      have hcore := convTmDirectCore_sound hSig fuel ihTm ihNeut ht0 hu0
      cases hU1 : unfoldConstHeadOnce S (stripLazyHead Φ t) with
      | none =>
          rw [hU1] at h
          exact ht0Eq.trans ((hcore h).trans hu0Eq.sym)
      | some p1 =>
          cases hU2 : unfoldConstHeadOnce S (stripLazyHead Φ u) with
          | none =>
              rw [hU1, hU2] at h
              exact ht0Eq.trans ((hcore h).trans hu0Eq.sym)
          | some p2 =>
              rw [hU1, hU2] at h
              by_cases hgt1 : p1.1 > p2.1
              · simp only [hgt1, ↓reduceIte] at h
                obtain ⟨ht1Eq, ht1⟩ := unfoldConstHeadOnce_sound hSig ht0 hU1
                exact ht0Eq.trans (ht1Eq.trans ((ihTm ht1 hu0 h).trans hu0Eq.sym))
              · simp only [hgt1, ↓reduceIte] at h
                by_cases hgt2 : p2.1 > p1.1
                · simp only [hgt2, ↓reduceIte] at h
                  obtain ⟨hu1Eq, hu1⟩ := unfoldConstHeadOnce_sound hSig hu0 hU2
                  exact ht0Eq.trans ((ihTm ht0 hu1 h).trans (hu0Eq.trans hu1Eq).sym)
                · simp only [hgt2, ↓reduceIte] at h
                  exact ht0Eq.trans ((hcore h).trans hu0Eq.sym)

theorem convTmStep_sound {S : Sig} (hSig : SigWf S) (tryFast : Bool) (fuel : Nat)
    {ctm ctmNoFast : ConvTmFn} {cneut cneutNoFast : ConvNeutFn}
    (ihTm : ConvTmSound S ctm) (ihTmNoFast : ConvTmSound S ctmNoFast)
    (ihNeut : ConvNeutSound S cneut) (ihNeutNoFast : ConvNeutSound S cneutNoFast) :
    ConvTmSound S (convTmStep tryFast fuel S ctm ctmNoFast cneut cneutNoFast) := by
  intro d n Φ Γ t u A ht hu h
  unfold convTmStep at h
  by_cases heq : t = u
  · subst heq; exact .refl ht
  · simp only [heq, ↓reduceIte] at h
    cases hempty : Φ.isEmpty with
    | true =>
        simp only [hempty, ↓reduceIte] at h
        exact convTmDirect_sound hSig tryFast fuel ihTm ihTmNoFast ihNeut ihNeutNoFast ht hu h
    | false =>
        simp only [hempty, Bool.false_eq_true, ↓reduceIte] at h
        have hAll := convBranches_true h
        refine tmEq_split_choices (Φ.map cofNf) Φ (fun D hD => ?_) ht hu (fun C hC => ?_)
        · rcases List.mem_map.mp hD with ⟨c, hc, rfl⟩
          exact (cofNf_equiv c Φ).1 (.hyp hc)
        · have hC_Φ := faceEntails_of_choices hC
          have htC : HasType S (C.map eqc) Γ t A := ht.faceCut hC_Φ
          have huC : HasType S (C.map eqc) Γ u A := hu.faceCut hC_Φ
          have hAC : TyWf S (C.map eqc) Γ A := htC.tyWf hSig
          have hC_self : ∀ e ∈ C, CofEntails (C.map eqc) (eqc e) :=
            fun e he => .hyp (List.mem_map_of_mem he)
          have hsolEnt := cofSolve_entails (C.map eqc) C DSub.id hC_self (fun k => .refl (.var k))
          have hbr := hAll C hC
          cases hsol : cofSolve DSub.id C with
          | none =>
              rw [hsol] at hsolEnt
              exact (TmEq.absurd hsolEnt htC huC).faceWeaken (fun _ hm => List.mem_append_left _ hm)
          | some θ =>
              rw [hsol] at hsolEnt hbr
              unfold_fast at hbr
              obtain ⟨_, _, hun⟩ := cofSolve_unifies C DSub.id θ (fun _ => rfl) hsol
              have hEmpty := faceEntails_empty_unifier hun
              have htθ : HasType S [] (Γ.dsubst θ) (t.dsubst θ) (A.dsubst θ) := (htC.dsubst θ).faceCut hEmpty
              have huθ : HasType S [] (Γ.dsubst θ) (u.dsubst θ) (A.dsubst θ) := (huC.dsubst θ).faceCut hEmpty
              have hEqθ := ihTm htθ huθ hbr
              have hθ : DSubEq (C.map eqc) DSub.id θ := fun k => hsolEnt k
              have hEqC := TmEq.of_unifier θ hθ hAC htC huC (hEqθ.faceCut (FaceEntails.empty _))
              exact hEqC.faceWeaken (fun _ hm => List.mem_append_left _ hm)


end Feijoa.Kernel
