import Feijoa.Kernel.Conv.Core
import Feijoa.Kernel.Eval.Lit

namespace Feijoa.Kernel

open Feijoa.Syntax
open Feijoa.Rules

theorem convAnd_true {a : CheckOutcome Bool} {b : Unit → CheckOutcome Bool}
    (h : convAnd a b = .ok true) : a = .ok true ∧ b () = .ok true := by
  obtain ⟨ok, ha, hb⟩ := CheckOutcome.bind_ok h
  cases ok with
  | true => exact ⟨ha, hb⟩
  | false => cases hb


theorem convBranches_true {α : Type} {xs : List α} {f : α → CheckOutcome Bool}
    (h : convBranches xs f = .ok true) : ∀ x ∈ xs, f x = .ok true := by
  induction xs with
  | nil => intro _ hx; cases hx
  | cons x xs ih =>
      obtain ⟨h1, h2⟩ := convAnd_true h
      intro y hy
      cases hy with
      | head => exact h1
      | tail _ ht => exact ih h2 y ht

/-! ## Face-Splitting & Unifier Lifting Helpers -/

private theorem faceCtx_dshift_eq {d : Nat} (Φ : FaceCtx d) :
    Φ.dshift = FaceCtx.dsubst DSub.shift Φ := by
  induction Φ with
  | nil => rfl
  | cons φ Φ ih => exact congrArg (φ.dshift :: ·) ih

theorem cofEq_dshift {d : Nat} {Φ : FaceCtx d} {φ ψ : Cof d}
    (h : CofEq Φ φ ψ) : CofEq Φ.dshift φ.dshift ψ.dshift := by
  rw [faceCtx_dshift_eq]; exact h.dsubst DSub.shift

theorem faceEntails_cons_of_cofEq {d : Nat} {Φ : FaceCtx d} {φ₁ φ₂ : Cof d}
    (h : CofEq Φ φ₁ φ₂) : FaceEntails (φ₂ :: Φ) (φ₁ :: Φ) := by
  intro χ hm
  cases hm with
  | head => exact h.2
  | tail _ h' => exact .hyp (List.mem_cons_of_mem _ h')

theorem faceEntails_of_choices {d : Nat} {Φ : FaceCtx d} {C : List (DimEqn d)}
    (hC : C ∈ choices (Φ.map cofNf)) : FaceEntails (C.map eqc) Φ := by
  intro c hc
  obtain ⟨C0, hC0, hsub⟩ := choices_pick (Φ.map cofNf) C (cofNf c) hC (List.mem_map_of_mem hc)
  refine (cofNf_equiv c (C.map eqc)).2 (in_dnf hC0 (conj_intro C0 fun e he => ?_))
  exact .hyp (List.mem_map_of_mem (hsub e he))

theorem faceEntails_empty_unifier {d : Nat} {C : List (DimEqn d)} {θ : DSub d d}
    (hun : ∀ e ∈ C, e.1.subst θ = e.2.subst θ) :
    FaceEntails [] (FaceCtx.dsubst θ (C.map eqc)) := by
  intro χ hχ
  induction C with
  | nil => cases hχ
  | cons e rest ih =>
      cases hχ with
      | head =>
          have heq := hun e List.mem_cons_self
          change CofEntails [] (.ceq (e.1.subst θ) (e.2.subst θ))
          rw [heq]; exact .refl _
      | tail _ ht =>
          exact ih (fun e' he' => hun e' (List.mem_cons_of_mem _ he')) ht

private theorem tyEq_dnf_elim {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B : Ty d n} {Ds : List (List (DimEqn d))}
    (h : CofEntails Φ (dnf Ds)) (hA : TyWf S Φ Γ A) (hB : TyWf S Φ Γ B)
    (hC : ∀ C ∈ Ds, TyEq S (conj C :: Φ) Γ A B) : TyEq S Φ Γ A B := by
  induction Ds generalizing Φ with
  | nil => exact .absurd h hA hB
  | cons C Ds ih =>
      refine .split h hA hB (hC C List.mem_cons_self) ?_
      refine ih (.head _ _) (hA.faceCons _) (hB.faceCons _) fun C' hC' => ?_
      exact (hC C' (List.mem_cons_of_mem _ hC')).faceWeaken fun _ hx => by
        cases hx with
        | head => exact List.mem_cons_self
        | tail _ ht => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)

theorem tyEq_split_choices {S : Sig} {d n : Nat} {Γ : Ctx d n} {A B : Ty d n}
    (Ds : List (List (List (DimEqn d)))) :
    ∀ (Φ : FaceCtx d),
      (∀ D ∈ Ds, CofEntails Φ (dnf D)) →
      TyWf S Φ Γ A → TyWf S Φ Γ B →
      (∀ C ∈ choices Ds, TyEq S (C.map eqc ++ Φ) Γ A B) →
      TyEq S Φ Γ A B := by
  induction Ds with
  | nil =>
      intro Φ _ _ _ hC
      exact hC [] List.mem_cons_self
  | cons D Ds ih =>
      intro Φ hD hA hB hC
      refine tyEq_dnf_elim (hD D List.mem_cons_self) hA hB fun C0 hC0 => ?_
      refine ih (conj C0 :: Φ) (fun D' hD' => ?_) (hA.faceCons _) (hB.faceCons _) fun C' hC' => ?_
      · exact (hD D' (List.mem_cons_of_mem _ hD')).weaken fun _ hx => List.mem_cons_of_mem _ hx
      · have hmem : C0 ++ C' ∈ choices (D :: Ds) :=
          List.mem_flatMap.mpr ⟨C0, hC0, List.mem_map_of_mem hC'⟩
        refine (hC (C0 ++ C') hmem).faceCut fun x hx => ?_
        rw [List.map_append, List.append_assoc] at hx
        rcases List.mem_append.mp hx with h1 | h2
        · rcases List.mem_map.mp h1 with ⟨e, he, rfl⟩
          exact conj_proj he (.hyp (List.mem_append_right _ List.mem_cons_self))
        · rcases List.mem_append.mp h2 with h21 | h22
          · exact .hyp (List.mem_append_left _ h21)
          · exact .hyp (List.mem_append_right _ (List.mem_cons_of_mem _ h22))

private theorem tmEq_dnf_elim {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t u : Tm d n} {A : Ty d n} {Ds : List (List (DimEqn d))}
    (h : CofEntails Φ (dnf Ds)) (ht : HasType S Φ Γ t A) (hu : HasType S Φ Γ u A)
    (hC : ∀ C ∈ Ds, TmEq S (conj C :: Φ) Γ t u A) : TmEq S Φ Γ t u A := by
  induction Ds generalizing Φ with
  | nil => exact .absurd h ht hu
  | cons C Ds ih =>
      refine .split h ht hu (hC C List.mem_cons_self) ?_
      refine ih (.head _ _) (ht.faceCons _) (hu.faceCons _) fun C' hC' => ?_
      exact (hC C' (List.mem_cons_of_mem _ hC')).faceWeaken fun _ hx => by
        cases hx with
        | head => exact List.mem_cons_self
        | tail _ ht => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)

theorem tmEq_split_choices {S : Sig} {d n : Nat} {Γ : Ctx d n} {t u : Tm d n} {A : Ty d n}
    (Ds : List (List (List (DimEqn d)))) :
    ∀ (Φ : FaceCtx d),
      (∀ D ∈ Ds, CofEntails Φ (dnf D)) →
      HasType S Φ Γ t A → HasType S Φ Γ u A →
      (∀ C ∈ choices Ds, TmEq S (C.map eqc ++ Φ) Γ t u A) →
      TmEq S Φ Γ t u A := by
  induction Ds with
  | nil =>
      intro Φ _ _ _ hC
      exact hC [] List.mem_cons_self
  | cons D Ds ih =>
      intro Φ hD ht hu hC
      refine tmEq_dnf_elim (hD D List.mem_cons_self) ht hu fun C0 hC0 => ?_
      refine ih (conj C0 :: Φ) (fun D' hD' => ?_) (ht.faceCons _) (hu.faceCons _) fun C' hC' => ?_
      · exact (hD D' (List.mem_cons_of_mem _ hD')).weaken fun _ hx => List.mem_cons_of_mem _ hx
      · have hmem : C0 ++ C' ∈ choices (D :: Ds) :=
          List.mem_flatMap.mpr ⟨C0, hC0, List.mem_map_of_mem hC'⟩
        refine (hC (C0 ++ C') hmem).faceCut fun x hx => ?_
        rw [List.map_append, List.append_assoc] at hx
        rcases List.mem_append.mp hx with h1 | h2
        · rcases List.mem_map.mp h1 with ⟨e, he, rfl⟩
          exact conj_proj he (.hyp (List.mem_append_right _ List.mem_cons_self))
        · rcases List.mem_append.mp h2 with h21 | h22
          · exact .hyp (List.mem_append_left _ h21)
          · exact .hyp (List.mem_append_right _ (List.mem_cons_of_mem _ h22))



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

private theorem applyBetaSpine_sound {S : Sig} (hSig : SigWf S) {d n : Nat}
    {Φ : FaceCtx d} {Γ : Ctx d n} {head : Tm d n} {args : List (Tm d n)} {T : Ty d n}
    (ht : HasType S Φ Γ (mkApps head args) T) :
    TmEq S Φ Γ (mkApps head args) (applyBetaSpine head args) T ∧
      HasType S Φ Γ (applyBetaSpine head args) T := by
  unfold applyBetaSpine
  cases hsp : betaSpineStep head #[] rfl args with
  | none => exact ⟨.refl ht, ht⟩
  | some p =>
      rcases p with ⟨red, rem⟩
      have ht' : HasType S Φ Γ (mkApps (head.tsubst (TSub.spine #[] rfl)) args) T := by
        rw [Tm.tsubst_spine_empty]; exact ht
      have hEq := betaSpineStep_sound hSig head #[] rfl args ht' hsp
      rw [Tm.tsubst_spine_empty] at hEq
      exact ⟨hEq, (hEq.hasTypes hSig).2⟩

mutual
private theorem stripLazyApp_sound {S : Sig} (hSig : SigWf S) {d n : Nat}
    {Φ : FaceCtx d} {Γ : Ctx d n} :
    ∀ {f : Tm d n} {args : List (Tm d n)} {T : Ty d n}, HasType S Φ Γ (mkApps f args) T →
      TmEq S Φ Γ (mkApps f args) (stripLazyApp Φ f args) T ∧ HasType S Φ Γ (stripLazyApp Φ f args) T
  | .app f u, args, T, ht => by
      simp only [stripLazyApp]
      exact stripLazyApp_sound hSig (f := f) (args := u :: args) ht
  | .ann e A, args, T, ht => by
      simp only [stripLazyApp]
      obtain ⟨Th, hhd, hLift⟩ := mkApps_hasType_inv hSig ht
      obtain ⟨hA, he, hTyEq⟩ := hhd.inv_ann hSig
      have hstep : TmEq S Φ Γ (mkApps (.ann e A) args) (mkApps e args) T :=
        hLift (.conv (.ann_beta hA he) hTyEq)
      obtain ⟨heq, he'⟩ := stripLazyApp_sound hSig (hstep.hasTypes hSig).2
      exact ⟨hstep.trans heq, he'⟩
  | .com A r r' φ u b, args, T, ht => by
      simp only [stripLazyApp]
      cases hrr' : entailsDec d Φ (.ceq r r') with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨.refl ht, ht⟩
      | true =>
          simp only [↓reduceIte]
          obtain ⟨Th, hhd, hLift⟩ := mkApps_hasType_inv hSig ht
          obtain ⟨hA, hu, hb, hcap, hTyEq⟩ := hhd.inv_com hSig
          have hstep : TmEq S Φ Γ (mkApps (.com A r r' φ u b) args) (mkApps b args) T :=
            hLift (.conv (.com_refl (entailsDec_sound Φ (.ceq r r') hrr') hA hu hb hcap) hTyEq)
          obtain ⟨heq, hb'⟩ := stripLazyApp_sound hSig (hstep.hasTypes hSig).2
          exact ⟨hstep.trans heq, hb'⟩
  | .fhcom A r r' φ u b, args, T, ht => by
      simp only [stripLazyApp]
      cases hrr' : entailsDec d Φ (.ceq r r') with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨.refl ht, ht⟩
      | true =>
          simp only [↓reduceIte]
          obtain ⟨Th, hhd, hLift⟩ := mkApps_hasType_inv hSig ht
          obtain ⟨hd, hA, hu, hb, hcap, hTyEq⟩ := hhd.inv_fhcom hSig
          have hstep : TmEq S Φ Γ (mkApps (.fhcom A r r' φ u b) args) (mkApps b args) T :=
            hLift (.conv (.fhcom_refl hd (entailsDec_sound Φ (.ceq r r') hrr') hA hu hb hcap) hTyEq)
          obtain ⟨heq, hb'⟩ := stripLazyApp_sound hSig (hstep.hasTypes hSig).2
          exact ⟨hstep.trans heq, hb'⟩
  | .fst p, args, T, ht => by
      simp only [stripLazyApp]
      obtain ⟨Th, hhd, hLift⟩ := mkApps_hasType_inv hSig ht
      obtain ⟨A, B, hp, hTyEq⟩ := hhd.inv_fst hSig
      obtain ⟨hpEq, hp'⟩ := stripLazyHead_sound hSig hp
      have hHeadEq : TmEq S Φ Γ (.fst p)
          (match stripLazyHead Φ p with | .pair a _ => a | p' => .fst p') Th := by
        have hCong : TmEq S Φ Γ (.fst p) (.fst (stripLazyHead Φ p)) Th :=
          .conv (.fst_cong hpEq) hTyEq
        split
        · next a b hsp =>
            rw [hsp] at hCong hp'
            obtain ⟨A', B', hA', hB', ha, hb, hSigEq⟩ := hp'.inv_pair hSig
            obtain ⟨hA'A, _⟩ := hSigEq.sigma_inj hSig
            exact hCong.trans (.conv (.sigma_fst_beta hA' hB' ha hb) (hA'A.trans hTyEq))
        · exact hCong
      have hStep1 := hLift hHeadEq
      obtain ⟨hStep2, hFinal⟩ := applyBetaSpine_sound hSig (hStep1.hasTypes hSig).2
      exact ⟨hStep1.trans hStep2, hFinal⟩
  | .snd p, args, T, ht => by
      simp only [stripLazyApp]
      obtain ⟨Th, hhd, hLift⟩ := mkApps_hasType_inv hSig ht
      obtain ⟨A, B, hp, hTyEq⟩ := hhd.inv_snd hSig
      obtain ⟨hpEq, hp'⟩ := stripLazyHead_sound hSig hp
      have hHeadEq : TmEq S Φ Γ (.snd p)
          (match stripLazyHead Φ p with | .pair _ b => b | p' => .snd p') Th := by
        have hCong : TmEq S Φ Γ (.snd p) (.snd (stripLazyHead Φ p)) Th :=
          .conv (.snd_cong hpEq) hTyEq
        split
        · next a b hsp =>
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
            exact hCong.trans (.conv hBeta (hBConv1.trans (hBConv2.sym.trans hTyEq)))
        · exact hCong
      have hStep1 := hLift hHeadEq
      obtain ⟨hStep2, hFinal⟩ := applyBetaSpine_sound hSig (hStep1.hasTypes hSig).2
      exact ⟨hStep1.trans hStep2, hFinal⟩
  | .papp p r, args, T, ht => by
      simp only [stripLazyApp]
      obtain ⟨Th, hhd, hLift⟩ := mkApps_hasType_inv hSig ht
      obtain ⟨A, a0, a1, hp, hTyEq⟩ := hhd.inv_papp hSig
      obtain ⟨hpEq, hp'⟩ := stripLazyHead_sound hSig hp
      have hHeadEq : TmEq S Φ Γ (.papp p r)
          (match stripLazyHead Φ p with | .plam body => body.dsubst1Fast r | p' => .papp p' r) Th := by
        have hCong : TmEq S Φ Γ (.papp p r) (.papp (stripLazyHead Φ p) r) Th :=
          .conv (.papp_cong hpEq (.refl r)) hTyEq
        cases hsp : stripLazyHead Φ p with
        | plam body =>
            rw [hsp] at hCong hp'
            dsimp only; unfold_fast
            obtain ⟨A', a0', a1', hA', hbody, h0', h1', hPathEq⟩ := hp'.inv_plam hSig
            have hA'A := hPathEq.pathP_inj hSig
            exact hCong.trans (.conv (.papp_plam r hA' hbody h0' h1') ((hA'A.dsubst1 r).trans hTyEq))
        | _ =>
            rw [hsp] at hCong
            exact hCong
      have hStep1 := hLift hHeadEq
      obtain ⟨hStep2, hFinal⟩ := applyBetaSpine_sound hSig (hStep1.hasTypes hSig).2
      exact ⟨hStep1.trans hStep2, hFinal⟩
  | .lam A body, args, T, ht => by
      simp only [stripLazyApp]
      exact applyBetaSpine_sound hSig ht
  | .leaf k, _, _, ht => by cases k <;> exact ⟨.refl ht, ht⟩
  | .cBinder op _ _, _, _, ht => by cases op <;> exact ⟨.refl ht, ht⟩
  | .coeHit _ _ _ _, _, _, ht => ⟨.refl ht, ht⟩
  | .triDim1 _ _ _ _ _, _, _, ht => ⟨.refl ht, ht⟩
  | .var _, _, _, ht | .const _ _, _, _, ht | .emptyRec _ _, _, _, ht
  | .boolRec _ _ _ _, _, _, ht | .natRec _ _ _ _, _, _, ht
  | .sumRec _ _ _ _, _, _, ht | .plam _, _, _, ht | .split _ _ _ _, _, _, ht
  | .succ _, _, _, ht | .inl _, _, _, ht | .inr _, _, _, ht | .lift _, _, _, ht | .cList _, _, _, ht
  | .inTrunc _, _, _, ht | .cTrunc _, _, _, ht | .quotIn _, _, _, ht
  | .inlP _, _, _, ht | .inrP _, _, _, ht
  | .pair _ _, _, _, ht | .cSum _ _, _, _, ht | .cons _ _, _, _, ht
  | .loop _, _, _, ht
  | .cPathP _ _ _, _, _, ht | .cGlue _ _ _ _, _, _, ht
  | .glueTm _ _ _ _ _ _, _, _, ht | .unglue _ _ _ _, _, _, ht | .listRec _ _ _ _, _, _, ht
  | .s1Rec _ _ _ _, _, _, ht | .squash _ _ _, _, _, ht | .truncRec _ _ _ _, _, _, ht | .idIn _ _, _, _, ht
  | .idRec _ _ _ _ _, _, _, ht | .cId _ _ _, _, _, ht
  | .quotTrunc _ _ _ _ _ _, _, _, ht | .quotRec _ _ _ _ _, _, _, ht
  | .cQuot _ _, _, _, ht
  | .pushoutRec _ _ _ _ _, _, _, ht | .cPushout _ _ _ _ _, _, _, ht =>
      ⟨.refl ht, ht⟩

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
      exact stripLazyApp_sound hSig (f := f) (args := [u]) ht
  | .fst p, T, ht => by
      simp only [stripLazyHead]
      obtain ⟨A, B, hp, hTyEq⟩ := ht.inv_fst hSig
      obtain ⟨hpEq, hp'⟩ := stripLazyHead_sound hSig hp
      have hCong : TmEq S Φ Γ (.fst p) (.fst (stripLazyHead Φ p)) T :=
        .conv (.fst_cong hpEq) hTyEq
      split
      · next a b hsp =>
          rw [hsp] at hCong hp'
          obtain ⟨A', B', hA', hB', ha, hb, hSigEq⟩ := hp'.inv_pair hSig
          obtain ⟨hA'A, _⟩ := hSigEq.sigma_inj hSig
          have hEq := hCong.trans (.conv (.sigma_fst_beta hA' hB' ha hb) (hA'A.trans hTyEq))
          exact ⟨hEq, (hEq.hasTypes hSig).2⟩
      · exact ⟨hCong, (hCong.hasTypes hSig).2⟩
  | .snd p, T, ht => by
      simp only [stripLazyHead]
      obtain ⟨A, B, hp, hTyEq⟩ := ht.inv_snd hSig
      obtain ⟨hpEq, hp'⟩ := stripLazyHead_sound hSig hp
      have hCong : TmEq S Φ Γ (.snd p) (.snd (stripLazyHead Φ p)) T :=
        .conv (.snd_cong hpEq) hTyEq
      split
      · next a b hsp =>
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
      · exact ⟨hCong, (hCong.hasTypes hSig).2⟩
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
  | .leaf k, _, ht => by cases k <;> exact ⟨.refl ht, ht⟩
  | .cBinder op _ _, _, ht => by cases op <;> exact ⟨.refl ht, ht⟩
  | .coeHit _ _ _ _, _, ht => ⟨.refl ht, ht⟩
  | .triDim1 _ _ _ _ _, _, ht => ⟨.refl ht, ht⟩
  | .var _, _, ht | .const _ _, _, ht | .emptyRec _ _, _, ht
  | .boolRec _ _ _ _, _, ht | .natRec _ _ _ _, _, ht
  | .sumRec _ _ _ _, _, ht | .lam _ _, _, ht | .plam _, _, ht | .split _ _ _ _, _, ht
  | .succ _, _, ht | .inl _, _, ht | .inr _, _, ht | .lift _, _, ht | .cList _, _, ht
  | .inTrunc _, _, ht | .cTrunc _, _, ht | .quotIn _, _, ht
  | .inlP _, _, ht | .inrP _, _, ht
  | .pair _ _, _, ht | .cSum _ _, _, ht | .cons _ _, _, ht
  | .loop _, _, ht
  | .cPathP _ _ _, _, ht | .cGlue _ _ _ _, _, ht
  | .glueTm _ _ _ _ _ _, _, ht | .unglue _ _ _ _, _, ht | .listRec _ _ _ _, _, ht
  | .s1Rec _ _ _ _, _, ht | .squash _ _ _, _, ht | .truncRec _ _ _ _, _, ht | .idIn _ _, _, ht
  | .idRec _ _ _ _ _, _, ht | .cId _ _ _, _, ht
  | .quotTrunc _ _ _ _ _ _, _, ht | .quotRec _ _ _ _ _, _, ht
  | .cQuot _ _, _, ht
  | .pushoutRec _ _ _ _ _, _, ht | .cPushout _ _ _ _ _, _, ht =>
      ⟨.refl ht, ht⟩
end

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
  | .leaf k, _, _, _, _, h => by cases k <;> cases h
  | .cBinder op _ _, _, _, _, _, h => by cases op <;> cases h
  | .triDim1 _ _ _ _ _, _, _, _, _, h => by cases h
  | .coeHit _ _ _ _, _, _, _, _, h => by cases h
  | .var _, _, _, _, _, h | .emptyRec _ _, _, _, _, _, h
  | .boolRec _ _ _ _, _, _, _, _, h | .natRec _ _ _ _, _, _, _, _, h
  | .sumRec _ _ _ _, _, _, _, _, h | .lam _ _, _, _, _, _, h | .plam _, _, _, _, _, h
  | .split _ _ _ _, _, _, _, _, h | .com _ _ _ _ _ _, _, _, _, _, h
  | .fhcom _ _ _ _ _ _, _, _, _, _, h | .ann _ _, _, _, _, _, h
  | .succ _, _, _, _, _, h | .inl _, _, _, _, _, h | .inr _, _, _, _, _, h
  | .lift _, _, _, _, _, h | .cList _, _, _, _, _, h | .inTrunc _, _, _, _, _, h | .cTrunc _, _, _, _, _, h | .quotIn _, _, _, _, _, h
  | .inlP _, _, _, _, _, h | .inrP _, _, _, _, _, h
  | .pair _ _, _, _, _, _, h | .cSum _ _, _, _, _, _, h | .cons _ _, _, _, _, _, h
  | .loop _, _, _, _, _, h
  | .cPathP _ _ _, _, _, _, _, h | .cGlue _ _ _ _, _, _, _, _, h | .glueTm _ _ _ _ _ _, _, _, _, _, h
  | .unglue _ _ _ _, _, _, _, _, h | .listRec _ _ _ _, _, _, _, _, h | .s1Rec _ _ _ _, _, _, _, _, h
  | .squash _ _ _, _, _, _, _, h
  | .truncRec _ _ _ _, _, _, _, _, h | .idIn _ _, _, _, _, _, h | .idRec _ _ _ _ _, _, _, _, _, h
  | .cId _ _ _, _, _, _, _, h
  | .quotTrunc _ _ _ _ _ _, _, _, _, _, h
  | .quotRec _ _ _ _ _, _, _, _, _, h
  | .cQuot _ _, _, _, _, _, h
  | .pushoutRec _ _ _ _ _, _, _, _, _, h | .cPushout _ _ _ _ _, _, _, _, _, h => by
      cases h

variable [cmp : GlueCmp]

private theorem convTyDirectCore_sound {S : Sig} (hSig : SigWf S) (fuel : Nat)
    {cty : ConvTyFn} {ctm : ConvTmFn} {cneut : ConvNeutFn}
    (ihTy : ConvTySound S cty) (ihTm : ConvTmSound S ctm) (ihNeut : ConvNeutSound S cneut) :
    ConvTySound S (convTyDirectCore fuel S cty ctm cneut) := by
  intro d n Φ Γ A B hA hB h
  unfold convTyDirectCore at h
  dsimp only [Steps.give_outcome, Steps.bind_outcome, Steps.after_outcome, Steps.done_outcome] at h
  obtain ⟨A', hA_ok, h1⟩ := CheckOutcome.bind_ok h
  clear h
  obtain ⟨B', hB_ok, h⟩ := CheckOutcome.bind_ok h1
  clear h1
  obtain ⟨hAEq, hA'⟩ := headTy_sound hSig fuel hA hA_ok
  obtain ⟨hBEq, hB'⟩ := headTy_sound hSig fuel hB hB_ok
  by_cases heq : A' = B'
  · subst heq; exact hAEq.trans hBEq.sym
  · simp only [heq, ↓reduceIte] at h
    split at h
    · -- sum
      next A1 B1 A2 B2 =>
      obtain ⟨h1, h2⟩ := convAnd_true h
      cases hA' with | sum hA1 hB1 => cases hB' with | sum hA2 hB2 =>
        exact hAEq.trans ((TyEq.sum (ihTy hA1 hA2 h1) (ihTy hB1 hB2 h2)).trans hBEq.sym)
    · -- list
      next A1 A2 =>
      cases hA' with | list hA1 => cases hB' with | list hA2 =>
        exact hAEq.trans ((TyEq.list (ihTy hA1 hA2 h)).trans hBEq.sym)
    · -- trunc
      next A1 A2 =>
      cases hA' with | trunc hA1 => cases hB' with | trunc hA2 =>
        exact hAEq.trans ((TyEq.trunc (ihTy hA1 hA2 h)).trans hBEq.sym)
    · -- id
      next A1 a0 b0 A2 a1 b1 =>
      obtain ⟨h1, hrest⟩ := convAnd_true h
      obtain ⟨h2, h3⟩ := convAnd_true hrest
      cases hA' with | id hA1 ha0 hb0 => cases hB' with | id hA2 ha1 hb1 =>
        have hAeq := ihTy hA1 hA2 h1
        have ha1' := HasType.conv ha1 hAeq.sym
        have hb1' := HasType.conv hb1 hAeq.sym
        exact hAEq.trans ((TyEq.id hAeq (ihTm ha0 ha1' h2) (ihTm hb0 hb1' h3)).trans hBEq.sym)
    · -- quot
      next A1 R1 A2 R2 =>
      unfold_fast at h
      obtain ⟨h1, h2⟩ := convAnd_true h
      cases hA' with | quot hA1 hR1 => cases hB' with | quot hA2 hR2 =>
        have hAeq := ihTy hA1 hA2 h1
        have hΓ := hA1.ctxWf
        have hA1s := hA1.tshift hΓ hA1
        have hCtx : CtxEq S Φ (.snoc (.snoc Γ A1) A1.tshift) (.snoc (.snoc Γ A2) A2.tshift) :=
          .snoc (.snoc (CtxEq.refl hΓ) hAeq) (hAeq.tshift hΓ hA1)
        have hR2' := hR2.ctxConv (.snoc (.snoc hΓ hA1) hA1s) hCtx
        exact hAEq.trans ((TyEq.quot hA1 hAeq (ihTy hR1 hR2' h2)).trans hBEq.sym)
    · -- pushout
      next A1 B1 C1 f1 g1 A2 B2 C2 f2 g2 =>
      unfold_fast at h
      obtain ⟨h1, hrest⟩ := convAnd_true h
      obtain ⟨h2, hrest⟩ := convAnd_true hrest
      obtain ⟨h3, hrest⟩ := convAnd_true hrest
      obtain ⟨h4, h5⟩ := convAnd_true hrest
      cases hA' with | pushout hA1 hB1 hC1 hf1 hg1 => cases hB' with | pushout hA2 hB2 hC2 hf2 hg2 =>
        have hAeq := ihTy hA1 hA2 h1
        have hBeq := ihTy hB1 hB2 h2
        have hCeq := ihTy hC1 hC2 h3
        have hΓ := hA1.ctxWf
        have hPiCA : TyEq S Φ Γ (.pi C1 A1.tshift) (.pi C2 A2.tshift) :=
          .pi hC1 hCeq (hAeq.tshift hΓ hC1)
        have hPiCB : TyEq S Φ Γ (.pi C1 B1.tshift) (.pi C2 B2.tshift) :=
          .pi hC1 hCeq (hBeq.tshift hΓ hC1)
        have hfeq := ihTm hf1 (.conv hf2 hPiCA.sym) h4
        have hgeq := ihTm hg1 (.conv hg2 hPiCB.sym) h5
        exact hAEq.trans ((TyEq.pushout hAeq hBeq hCeq hfeq hgeq).trans hBEq.sym)
    · -- pi
      next A1 B1 A2 B2 =>
      obtain ⟨h1, h2⟩ := convAnd_true h
      cases hA' with | pi hA1 hB1 => cases hB' with | pi hA2 hB2 =>
        have hAeq := ihTy hA1 hA2 h1
        exact hAEq.trans ((TyEq.pi hA1 hAeq (ihTy hB1 (hB2.ctxConv1 hA1 hAeq) h2)).trans hBEq.sym)
    · -- sigma
      next A1 B1 A2 B2 =>
      obtain ⟨h1, h2⟩ := convAnd_true h
      cases hA' with | sigma hA1 hB1 => cases hB' with | sigma hA2 hB2 =>
        have hAeq := ihTy hA1 hA2 h1
        exact hAEq.trans ((TyEq.sigma hA1 hAeq (ihTy hB1 (hB2.ctxConv1 hA1 hAeq) h2)).trans hBEq.sym)
    · -- pathP
      next A1 a0 b0 A2 a1 b1 =>
      unfold_fast at h
      obtain ⟨h1, hrest⟩ := convAnd_true h
      obtain ⟨h2, h3⟩ := convAnd_true hrest
      cases hA' with | pathP hA1 ha0 hb0 => cases hB' with | pathP hA2 ha1 hb1 =>
        have hAeq := ihTy hA1 hA2 h1
        have ha1' := HasType.conv ha1 (hAeq.dsubst1 .zero).sym
        have hb1' := HasType.conv hb1 (hAeq.dsubst1 .one).sym
        exact hAEq.trans ((TyEq.pathP hAeq (ihTm ha0 ha1' h2) (ihTm hb0 hb1' h3)).trans hBEq.sym)
    · -- u
      next l1 l2 =>
      simp only [CheckOutcome.ok.injEq] at h
      exact hAEq.trans ((TyEq.u_cong hA'.ctxWf ((Lvl.eqDec_iff _ _).mp h)).trans hBEq.sym)
    · -- glue
      next φ1 T1 e1 B1 φ2 T2 e2 B2 =>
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
            exact hAEq.trans ((TyEq.glue_cong hφ hTEq hBEq0 (ihTm he1 he2' (by unfold_reducts at h3; exact h3))).trans hBEq.sym)
    · -- el
      next a1 a2 =>
      cases hA' with | el ha1 => cases hB' with | el ha2 =>
        have hNeut : convNeutBool cneut Φ Γ a1 a2 = .ok true → TyEq S Φ Γ A B := fun hn => by
          obtain ⟨res, hr, hf⟩ := CheckOutcome.bind_ok hn
          cases res with
          | none => cases hf
          | some T0 =>
              obtain ⟨heq0, hT01, _⟩ := ihNeut ha1 ha2 hr
              exact hAEq.trans ((TyEq.el_cong (.conv heq0 hT01)).trans hBEq.sym)
        split at h
        · next φ1 t1 ψ1 u1 =>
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
        · split at h
          · next φ2 t2 ψ2 u2 =>
              obtain ⟨h21, h22⟩ := convAnd_true h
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
          · exact hNeut h
    · cases h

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
          simp only [convTyDirect, Steps.bind_outcome, Steps.done_outcome] at h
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
  dsimp only [Steps.give_outcome, Steps.bind_outcome, Steps.after_outcome, Steps.done_outcome] at h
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
          cases hsol : cofSolve DSub.id C with
          | none =>
              rw [hsol] at hsolEnt
              exact (TyEq.absurd hsolEnt hAC hBC).faceWeaken (fun _ hm => List.mem_append_left _ hm)
          | some θ =>
              rw [hsol] at hsolEnt
              have hbr := hAll θ (mem_faceSubsts hC hsol)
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
    (ihRec : ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {T : Ty d n} {k : Lvl},
      HasType S Φ Γ t T → rec Φ Γ t = .ok (some k) → TyEq S Φ Γ T (.u k)) :
    ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {a : Tm d n} {T : Ty d n} {k : Lvl},
      HasType S Φ Γ a T →
      inferCodeLvlExactStep fuel S rec Φ Γ a = .ok (some k) →
      TyEq S Φ Γ T (.u k)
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
  | _, _, _, _, .cQuot _ _, _, _, _, h => by simp only [inferCodeLvlExactStep] at h; cases h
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
      simp only [inferCodeLvlExactStep, Ctx.dshiftFast_eq, FaceCtx.dshiftFast_eq] at h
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
  | _, _, _, _, .cTrunc a, _, _, ha, h => by
      simp only [inferCodeLvlExactStep] at h
      obtain ⟨_, ha1, hEq⟩ := ha.inv_cTrunc hSig
      exact hEq.sym.trans (inferCodeLvlExactStep_sound hSig fuel ihRec ha1 h)
  | _, _, _, _, .cId a _ _, _, _, ha, h => by
      simp only [inferCodeLvlExactStep] at h
      obtain ⟨_, ha1, _, _, hEq⟩ := ha.inv_cId hSig
      exact hEq.sym.trans (inferCodeLvlExactStep_sound hSig fuel ihRec ha1 h)
  | _, _, _, _, .cPushout a b c _ _, _, _, ha, h => by
      simp only [inferCodeLvlExactStep] at h
      obtain ⟨oa, ha_ok, h⟩ := CheckOutcome.bind_ok h
      cases oa with
      | none => cases h
      | some k1 =>
          obtain ⟨ob, hb_ok, h⟩ := CheckOutcome.bind_ok h
          cases ob with
          | none => cases h
          | some k2 =>
              obtain ⟨oc, hc_ok, h⟩ := CheckOutcome.bind_ok h
              cases oc with
              | none => cases h
              | some k3 =>
                  simp only [CheckOutcome.ok.injEq, Option.some.injEq] at h
                  subst h
                  obtain ⟨_, _, _, ha1, hb1, hc1, _, _, hEq⟩ := ha.inv_cPushout hSig
                  exact hEq.sym.trans (.u_lmax_cong
                    (inferCodeLvlExactStep_sound hSig fuel ihRec ha1 ha_ok)
                    (.u_lmax_cong
                      (inferCodeLvlExactStep_sound hSig fuel ihRec hb1 hb_ok)
                      (inferCodeLvlExactStep_sound hSig fuel ihRec hc1 hc_ok)))
  | _, _, Φ, Γ, .app f u, T₀, k, ha, h => by
      have hfallback :
          ((synthNeutralTyWith (headTy fuel S Φ Γ) S Γ (.app f u)).bind fun
            | some T => (headTy fuel S Φ Γ T).bind fun
                | .u l' => .ok (some l')
                | _ => rec Φ Γ (.app f u)
            | none => rec Φ Γ (.app f u)) = .ok (some k) →
          TyEq S Φ Γ T₀ (.u k) := by
        intro hf_ok
        obtain ⟨oT, hS_ok, hf_ok⟩ := CheckOutcome.bind_ok hf_ok
        cases oT with
        | none => exact ihRec ha hf_ok
        | some T =>
            obtain ⟨T', hW_ok, hf_ok⟩ := CheckOutcome.bind_ok hf_ok
            split at hf_ok
            · simp only [CheckOutcome.ok.injEq, Option.some.injEq] at hf_ok
              subst hf_ok
              have hEq1 := synthNeutralTyWith_sound hSig (fun hA hw => headTy_sound hSig fuel hA hw) ha hS_ok
              have hEq2 := (headTy_sound hSig fuel (hEq1.tyWfs hSig).1 hW_ok).1
              exact hEq1.sym.trans hEq2
            · exact ihRec ha hf_ok
      simp only [inferCodeLvlExactStep] at h
      split at h
      · next A _ =>
          obtain ⟨A', hW_ok, h⟩ := CheckOutcome.bind_ok h
          split at h
          · simp only [CheckOutcome.ok.injEq, Option.some.injEq] at h
            subst h
            obtain ⟨A0, B0, hf, hu, hEq0⟩ := ha.inv_app hSig
            obtain ⟨B1, hAwf, hVar, hPiEq⟩ := hf.inv_lam hSig
            have hVarEq : TyEq S Φ (.snoc Γ A) A.tshift B1 := hVar.inv_var hSig
            have hu' : HasType S Φ Γ u A := .conv hu hPiEq.pi_inj_dom.sym
            have hB1 : TyEq S Φ Γ A (B1.tsubst1 u) := by
              simpa only [Ty.tsubst1_tshift] using hVarEq.tsubst1 ha.ctxWf hu'
            have hB10 : TyEq S Φ Γ (B1.tsubst1 u) (B0.tsubst1 u) := hPiEq.pi_inj_cod hu'
            have hW := (headTy_sound hSig fuel hAwf hW_ok).1
            exact hEq0.sym.trans (hB10.sym.trans (hB1.sym.trans hW))
          · exact ihRec ha h
      · exact hfallback h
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
  | _, _, Φ, Γ, .coeHit _ _ _ _, _, _, ha, h
  | _, _, Φ, Γ, .inTrunc _, _, _, ha, h
  | _, _, Φ, Γ, .squash _ _ _, _, _, ha, h
  | _, _, Φ, Γ, .truncRec _ _ _ _, _, _, ha, h
  | _, _, Φ, Γ, .idIn _ _, _, _, ha, h
  | _, _, Φ, Γ, .idRec _ _ _ _ _, _, _, ha, h
  | _, _, Φ, Γ, .quotIn _, _, _, ha, h
  | _, _, Φ, Γ, .quotEq _ _ _ _, _, _, ha, h
  | _, _, Φ, Γ, .quotTrunc _ _ _ _ _ _, _, _, ha, h
  | _, _, Φ, Γ, .quotRec _ _ _ _ _, _, _, ha, h
  | _, _, Φ, Γ, .inlP _, _, _, ha, h
  | _, _, Φ, Γ, .inrP _, _, _, ha, h
  | _, _, Φ, Γ, .glueP _ _ _ _, _, _, ha, h
  | _, _, Φ, Γ, .pushoutRec _ _ _ _ _, _, _, ha, h => by
      simp only [inferCodeLvlExactStep] at h
      obtain ⟨oT, hS_ok, h⟩ := CheckOutcome.bind_ok h
      cases oT with
      | none => exact ihRec ha h
      | some T =>
          obtain ⟨T', hW_ok, h⟩ := CheckOutcome.bind_ok h
          split at h
          · simp only [CheckOutcome.ok.injEq, Option.some.injEq] at h
            subst h
            have hEq1 := synthNeutralTyWith_sound hSig (fun hA hw => headTy_sound hSig fuel hA hw) ha hS_ok
            have hEq2 := (headTy_sound hSig fuel (hEq1.tyWfs hSig).1 hW_ok).1
            exact hEq1.sym.trans hEq2
          · exact ihRec ha h

private theorem inferCodeLvlExact_sound {S : Sig} (hSig : SigWf S) :
    ∀ (fuel : Nat) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {a : Tm d n} {T : Ty d n} {k : Lvl},
      HasType S Φ Γ a T →
      inferCodeLvlExact fuel S Φ Γ a = .ok (some k) →
      TyEq S Φ Γ T (.u k)
  | 0, _, _, _, _, _, _, _, ha, h =>
      inferCodeLvlExactStep_sound hSig 0 (fun _ h0 => by cases h0) ha h
  | fuel + 1, _, _, _, _, _, _, _, ha, h =>
      inferCodeLvlExactStep_sound hSig (fuel + 1) (fun ht hrec => by
        obtain ⟨t', hW_ok, hrec⟩ := CheckOutcome.bind_ok hrec
        split at hrec
        · cases hrec
        · have ht' := (headTm_sound hSig (fuel + 1) true ht hW_ok).2
          exact inferCodeLvlExact_sound hSig fuel ht' hrec) ha h

/-- `T'` is the type `T` of a function of `k` variables with the type of its values replaced by the
    universe of level `l`. -/
private def EndsInU (S : Sig) {d : Nat} (Φ : FaceCtx d) (l : Lvl) :
    (k : Nat) → {n : Nat} → Ctx d n → Ty d n → Ty d n → Prop
  | 0, _, _, _, T' => T' = .u l
  | k + 1, _, Γ, T, T' =>
      ∃ A B B', TyEq S Φ Γ T (.pi A B) ∧ T' = .pi A B' ∧ EndsInU S Φ l k (.snoc Γ A) B B'

omit cmp in
private theorem EndsInU.tsubst {S : Sig} (hSig : SigWf S) {d : Nat} {Φ : FaceCtx d} {l : Lvl} :
    ∀ (k : Nat) {n m : Nat} {Γ : Ctx d n} {Δ : Ctx d m} {T T' : Ty d n} {γ : TSub d m n},
      CtxWf S Φ Δ → SubValid S Φ Δ Γ γ → EndsInU S Φ l k Γ T T' →
      EndsInU S Φ l k Δ (T.tsubst γ) (T'.tsubst γ)
  | 0, _, _, _, _, _, _, _, _, _, h => by
      simp only [EndsInU] at h ⊢
      subst h; rfl
  | k + 1, _, _, _, _, _, _, _, hΔ, hγ, ⟨A, B, B', hT, hT', hB⟩ => by
      subst hT'
      have hT := hT.tsubst hΔ hγ
      have hA := (hT.tyWfs hSig).2.inv_pi.1
      exact ⟨_, _, _, hT, rfl, hB.tsubst hSig k (.snoc hΔ hA) (hγ.lift hΔ A hA)⟩

omit cmp in
private theorem EndsInU.congr {S : Sig} {d n : Nat} {Φ : FaceCtx d} {l : Lvl} {Γ : Ctx d n}
    {T₁ T T' : Ty d n} (hT : TyEq S Φ Γ T₁ T) :
    ∀ (k : Nat), EndsInU S Φ l k Γ T T' → EndsInU S Φ l k Γ T₁ T'
  | 0, h => h
  | _ + 1, ⟨A, B, B', h, hT', hB⟩ => ⟨A, B, B', hT.trans h, hT', hB⟩

omit cmp in
/-- An applied function whose values are in the universe of level `l` is there too. -/
private theorem EndsInU.app {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {l : Lvl}
    {Γ : Ctx d n} {f u : Tm d n} {A T : Ty d n} {B : Ty d (n + 1)} {T' : Ty d n} (k : Nat)
    (hu : HasType S Φ Γ u A) (hT : TyEq S Φ Γ (B.tsubst1 u) T)
    (hf : HasType S Φ Γ f T') (h : EndsInU S Φ l (k + 1) Γ (.pi A B) T') :
    ∃ T'', HasType S Φ Γ (.app f u) T'' ∧ EndsInU S Φ l k Γ T T'' := by
  obtain ⟨A₁, B₁, B', hPi, hT', hB⟩ := h
  subst hT'
  obtain ⟨hA, hBB⟩ := hPi.pi_inj hSig
  have hu₁ := hu.conv hA
  exact ⟨_, hf.app hu₁, (hB.tsubst hSig k hu.ctxWf (.single hu.ctxWf hu₁)).congr
    (hT.sym.trans (hBB.tsubst1 hu.ctxWf hu)) k⟩

omit cmp in
/-- Only the ways `bodyLevels` and `everyFace` read a level from a body. -/
private theorem of_bodyLevels {g : GlueWay} {o : CheckOutcome (Option Lvl)} {l : Lvl}
    (h : (match g with
      | .asWritten | .evaluated => CheckOutcome.ok none
      | .bodyLevels | .everyFace => o) = .ok (some l)) : o = .ok (some l) := by
  cases g with
  | bodyLevels | everyFace => exact h
  | asWritten | evaluated => cases h

mutual
private theorem inferCodeLvl_sound {S : Sig} (hSig : SigWf S) (fuel : Nat) :
    ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {a : Tm d n} {T : Ty d n} {k : Lvl},
      HasType S Φ Γ a T →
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
      simp only [inferCodeLvl, Ctx.dshiftFast_eq, FaceCtx.dshiftFast_eq] at h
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
  | _, _, _, _, .cTrunc a, _, _, ha, h => by
      simp only [inferCodeLvl] at h
      obtain ⟨_, ha1, _⟩ := ha.inv_cTrunc hSig
      exact .cTrunc (inferCodeLvl_sound hSig fuel ha1 h)
  | _, _, _, _, .cId a a0 a1, _, _, ha, h => by
      simp only [inferCodeLvl] at h
      obtain ⟨_, ha1, h0, h1, _⟩ := ha.inv_cId hSig
      exact .cId (inferCodeLvl_sound hSig fuel ha1 h) h0 h1
  | _, _, _, _, .cQuot a r, _, _, ha, h => by
      simp only [inferCodeLvl, Ty.tshiftFast_eq] at h
      obtain ⟨oa, ha_ok, h⟩ := CheckOutcome.bind_ok h
      cases oa with
      | none => cases h
      | some k1 =>
          obtain ⟨or_, hr_ok, h⟩ := CheckOutcome.bind_ok h
          cases or_ with
          | none => cases h
          | some k2 =>
              simp only [CheckOutcome.ok.injEq, Option.some.injEq] at h
              subst h
              obtain ⟨_, _, ha1, hr1, _⟩ := ha.inv_cQuot hSig
              exact .cQuot (inferCodeLvl_sound hSig fuel ha1 ha_ok) (inferCodeLvl_sound hSig fuel hr1 hr_ok)
  | _, _, _, _, .cPushout a b c f g, _, _, ha, h => by
      simp only [inferCodeLvl] at h
      obtain ⟨oa, ha_ok, h⟩ := CheckOutcome.bind_ok h
      cases oa with
      | none => cases h
      | some k1 =>
          obtain ⟨ob, hb_ok, h⟩ := CheckOutcome.bind_ok h
          cases ob with
          | none => cases h
          | some k2 =>
              obtain ⟨oc, hc_ok, h⟩ := CheckOutcome.bind_ok h
              cases oc with
              | none => cases h
              | some k3 =>
                  simp only [CheckOutcome.ok.injEq, Option.some.injEq] at h
                  subst h
                  obtain ⟨_, _, _, ha1, hb1, hc1, hf1, hg1, _⟩ := ha.inv_cPushout hSig
                  exact .cPushout (inferCodeLvl_sound hSig fuel ha1 ha_ok)
                    (inferCodeLvl_sound hSig fuel hb1 hb_ok) (inferCodeLvl_sound hSig fuel hc1 hc_ok) hf1 hg1
  | _, _, _, _, .app f u, _, _, ha, h => by
      simp only [inferCodeLvl] at h
      obtain ⟨o, h_ok, h⟩ := CheckOutcome.bind_ok h
      cases o with
      | some k1 =>
          cases h
          exact .conv ha (inferCodeLvlExact_sound hSig fuel ha h_ok)
      | none =>
          obtain ⟨A, B, hf, hu, hT⟩ := ha.inv_app hSig
          obtain ⟨T', hf', hE⟩ := inferBodyLvl_sound hSig fuel 0 hf (of_bodyLevels h)
          obtain ⟨_, happ, rfl⟩ := hE.app hSig 0 hu hT hf'
          exact happ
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
  | _, _, Φ, Γ, .coeHit _ _ _ _, _, _, ha, h
  | _, _, Φ, Γ, .inTrunc _, _, _, ha, h
  | _, _, Φ, Γ, .squash _ _ _, _, _, ha, h
  | _, _, Φ, Γ, .truncRec _ _ _ _, _, _, ha, h
  | _, _, Φ, Γ, .idIn _ _, _, _, ha, h
  | _, _, Φ, Γ, .idRec _ _ _ _ _, _, _, ha, h
  | _, _, Φ, Γ, .quotIn _, _, _, ha, h
  | _, _, Φ, Γ, .quotEq _ _ _ _, _, _, ha, h
  | _, _, Φ, Γ, .quotTrunc _ _ _ _ _ _, _, _, ha, h
  | _, _, Φ, Γ, .quotRec _ _ _ _ _, _, _, ha, h
  | _, _, Φ, Γ, .inlP _, _, _, ha, h
  | _, _, Φ, Γ, .inrP _, _, _, ha, h
  | _, _, Φ, Γ, .glueP _ _ _ _, _, _, ha, h
  | _, _, Φ, Γ, .pushoutRec _ _ _ _ _, _, _, ha, h => by
      simp only [inferCodeLvl] at h
      exact .conv ha (inferCodeLvlExact_sound hSig fuel ha h)
termination_by _ _ _ _ a => sizeOf a

private theorem inferBodyLvl_sound {S : Sig} (hSig : SigWf S) (fuel : Nat) :
    ∀ (k : Nat) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {T : Ty d n} {l : Lvl},
      HasType S Φ Γ t T →
      inferBodyLvl fuel S k Φ Γ t = .ok (some l) →
      ∃ T', HasType S Φ Γ t T' ∧ EndsInU S Φ l (k + 1) Γ T T'
  | k, _, _, Φ, Γ, t, T, l, ht, h => by
      cases t with
      | binOp op f u =>
          cases op with
          | app =>
              simp only [inferBodyLvl] at h
              obtain ⟨A, B, hf, hu, hT⟩ := ht.inv_app hSig
              obtain ⟨T', hf', hE⟩ := inferBodyLvl_sound hSig fuel (k + 1) hf h
              exact hE.app hSig (k + 1) hu hT hf'
          | _ => simp [inferBodyLvl] at h
      | lam A b =>
          obtain ⟨B, hA, hb, hT⟩ := ht.inv_lam hSig
          cases k with
          | succ k =>
              simp only [inferBodyLvl] at h
              obtain ⟨B', hb', hE⟩ := inferBodyLvl_sound hSig fuel k hb h
              exact ⟨_, .lam hA hb', A, B, B', hT.sym, rfl, hE⟩
          | zero =>
              simp only [inferBodyLvl] at h
              exact ⟨_, .lam hA (inferCodeLvl_sound hSig fuel hb h), A, B, _, hT.sym, rfl, rfl⟩
      | _ => simp [inferBodyLvl] at h
termination_by _ _ _ _ _ t => sizeOf t
end

private theorem convTmCanonCore_sound {S : Sig} (hSig : SigWf S) (fuel : Nat)
    {ctm : ConvTmFn} {cneut : ConvNeutFn}
    (ihTm : ConvTmSound S ctm) (ihNeut : ConvNeutSound S cneut) :
    ConvTmSound S (convTmCanonCore fuel S ctm cneut) := by
  intro d n Φ Γ t u A ht hu h
  have hNeut : convNeutBool cneut Φ Γ t u = .ok true → TmEq S Φ Γ t u A :=
    convNeutBool_sound ihNeut ht hu
  dsimp only [convTmCanonCore, Steps.give_outcome, Steps.bind_outcome, Steps.after_outcome, Steps.done_outcome] at h
  split at h
  · -- bool
    split at h
    · split at h
      · exact .refl ht
      · exact hNeut h
    · split at h
      · exact .refl ht
      · exact hNeut h
    · exact hNeut h
  · -- nat
    obtain ⟨htC, ht'⟩ := natCanon_sound ht
    obtain ⟨huC, hu'⟩ := natCanon_sound hu
    split at h
    · next htz =>
        rw [htz] at htC
        split at h
        · next huz => rw [huz] at huC; exact htC.trans huC.sym
        · exact hNeut h
    · next k1 hts =>
        rw [hts] at htC ht'
        split at h
        · next k2 hus =>
            rw [hus] at huC hu'
            exact htC.trans ((TmEq.succ_cong (ihTm (ht'.inv_succ hSig).1 (hu'.inv_succ hSig).1 h)).trans huC.sym)
        · exact hNeut h
    · exact hNeut h
  · -- sum
    next A1 A2 =>
    split at h
    · next a1 =>
        split at h
        · next a2 =>
            obtain ⟨_, _, _, _, ha1, hEq1⟩ := ht.inv_inl hSig
            obtain ⟨_, _, _, _, ha2, hEq2⟩ := hu.inv_inl hSig
            cases ht.tyWf hSig with
            | sum hA1 hA2 =>
                exact .inl_cong hA1 hA2
                  (ihTm (.conv ha1 (hEq1.sum_inj hSig).1) (.conv ha2 (hEq2.sum_inj hSig).1) h)
        · exact hNeut h
    · next b1 =>
        split at h
        · next b2 =>
            obtain ⟨_, _, _, _, hb1, hEq1⟩ := ht.inv_inr hSig
            obtain ⟨_, _, _, _, hb2, hEq2⟩ := hu.inv_inr hSig
            cases ht.tyWf hSig with
            | sum hA1 hA2 =>
                exact .inr_cong hA1 hA2
                  (ihTm (.conv hb1 (hEq1.sum_inj hSig).2) (.conv hb2 (hEq2.sum_inj hSig).2) h)
        · exact hNeut h
    · exact hNeut h
  · -- list
    next A1 =>
    split at h
    · split at h
      · exact .refl ht
      · exact hNeut h
    · next h1 t1 =>
        split at h
        · next h2 t2 =>
            obtain ⟨hh_ok, ht_ok⟩ := convAnd_true h
            obtain ⟨_, _, hh1, ht1, hEq1⟩ := ht.inv_cons hSig
            obtain ⟨_, _, hh2, ht2, hEq2⟩ := hu.inv_cons hSig
            exact .cons_cong
              (ihTm (.conv hh1 hEq1.list_inj) (.conv hh2 hEq2.list_inj) hh_ok)
              (ihTm (.conv ht1 hEq1) (.conv ht2 hEq2) ht_ok)
        · exact hNeut h
    · exact hNeut h
  · -- s1
    split at h
    · split at h
      · exact .refl ht
      · exact hNeut h
    · next r1 =>
        split at h
        · next r2 =>
            cases hr : entailsDec d Φ (.ceq r1 r2) with
            | false => simp only [hr, Bool.false_eq_true, ↓reduceIte] at h; cases h
            | true => exact .loop_cong ht.ctxWf (entailsDec_sound Φ (.ceq r1 r2) hr)
        · exact hNeut h
    · exact hNeut h
  · -- trunc
    next A1 =>
    split at h
    · next a1 =>
        split at h
        · next a2 =>
            obtain ⟨A1', _, ha1, hEq1⟩ := ht.inv_inTrunc hSig
            obtain ⟨A2', _, ha2, hEq2⟩ := hu.inv_inTrunc hSig
            have ha1' := HasType.conv ha1 hEq1.trunc_inj
            have ha2' := HasType.conv ha2 hEq2.trunc_inj
            exact .inTrunc_cong (ihTm ha1' ha2' h)
        · exact hNeut h
    · next x1 y1 r1 =>
        split at h
        · next x2 y2 r2 =>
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
        · exact hNeut h
    · exact hNeut h
  · -- id
    next A1 a0 a1 =>
    split at h
    · next φ1 p1 =>
        split at h
        · next φ2 p2 =>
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
        · exact hNeut h
    · exact hNeut h
  · -- quot
    next A1 R1 =>
    split at h
    · next a1 =>
        split at h
        · next a2 =>
            obtain ⟨hA1, hR1⟩ := (ht.tyWf hSig).inv_quot
            obtain ⟨A1', R1', _, _, ha1, hEq1⟩ := ht.inv_quotIn hSig
            obtain ⟨A2', R2', _, _, ha2, hEq2⟩ := hu.inv_quotIn hSig
            have ha1' := HasType.conv ha1 (hEq1.quot_inj hSig).1
            have ha2' := HasType.conv ha2 (hEq2.quot_inj hSig).1
            exact .quotIn_cong hA1 hR1 (ihTm ha1' ha2' h)
        · exact hNeut h
    · next a01 a11 rel1 r1 =>
        split at h
        · next a02 a12 rel2 r2 =>
            cases hr : entailsDec d Φ (.ceq r1 r2) with
            | false => simp only [hr, Bool.false_eq_true, ↓reduceIte] at h; cases h
            | true =>
                simp only [hr, ↓reduceIte, Ty.tsubst2Fast_eq] at h
                obtain ⟨h0_ok, hrest⟩ := convAnd_true h
                obtain ⟨h1_ok, hrel_ok⟩ := convAnd_true hrest
                obtain ⟨hA1, hR1⟩ := (ht.tyWf hSig).inv_quot
                obtain ⟨A1', R1', hA1', _, ha01, ha11, hrel1, hEq1⟩ := ht.inv_quotEq hSig
                obtain ⟨A2', R2', hA2', _, ha02, ha12, hrel2, hEq2⟩ := hu.inv_quotEq hSig
                obtain ⟨hAA1, hRR1⟩ := hEq1.quot_inj hSig
                obtain ⟨hAA2, hRR2⟩ := hEq2.quot_inj hSig
                have ha01' : HasType S Φ Γ a01 A1 := .conv ha01 hAA1
                have ha11' : HasType S Φ Γ a11 A1 := .conv ha11 hAA1
                have ha02' : HasType S Φ Γ a02 A1 := .conv ha02 hAA2
                have ha12' : HasType S Φ Γ a12 A1 := .conv ha12 hAA2
                have ha0Eq := ihTm ha01' ha02' h0_ok
                have ha1Eq := ihTm ha11' ha12' h1_ok
                have hrel1' : HasType S Φ Γ rel1 (R1.tsubst2 a01 a11) :=
                  .conv hrel1 (hRR1.tsubst hA1'.ctxWf (SubValid.pair2 hA1'.ctxWf ha01 (by rw [Ty.tsubst1_tshift]; exact ha11)))
                have hrel2_at2 : HasType S Φ Γ rel2 (R1.tsubst2 a02 a12) :=
                  .conv hrel2 (hRR2.tsubst hA2'.ctxWf (SubValid.pair2 hA2'.ctxWf ha02 (by rw [Ty.tsubst1_tshift]; exact ha12)))
                have hR12 : TyEq S Φ Γ (R1.tsubst2 a01 a11) (R1.tsubst2 a02 a12) :=
                  TyEq.tsubst2_cong hA1.ctxWf hR1 ha01' (by rw [Ty.tsubst1_tshift]; exact ha11')
                    ha0Eq (by rw [Ty.tsubst1_tshift]; exact ha1Eq)
                have hrel2' : HasType S Φ Γ rel2 (R1.tsubst2 a01 a11) := .conv hrel2_at2 hR12.sym
                exact .quotEq_cong hA1 hR1 ha0Eq ha1Eq (ihTm hrel1' hrel2' hrel_ok)
                  (entailsDec_sound Φ (.ceq r1 r2) hr)
        · exact hNeut h
    · next x1 y1 p1 q1 r1 s1 =>
        split at h
        · next x2 y2 p2 q2 r2 s2 =>
            cases hcond : (entailsDec d Φ (.ceq r1 r2) && entailsDec d Φ (.ceq s1 s2)) with
            | false => simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h; cases h
            | true =>
                simp only [hcond, ↓reduceIte, Ty.dshiftFast_eq] at h
                simp only [Bool.and_eq_true] at hcond
                obtain ⟨hr, hs⟩ := hcond
                obtain ⟨hx_ok, hrest⟩ := convAnd_true h
                obtain ⟨hy_ok, hrest⟩ := convAnd_true hrest
                obtain ⟨hp_ok, hq_ok⟩ := convAnd_true hrest
                obtain ⟨A1', R1', _, _, hx1, hy1, hp1, hq1, hEq1⟩ := ht.inv_quotTrunc hSig
                obtain ⟨A2', R2', _, _, hx2, hy2, hp2, hq2, hEq2⟩ := hu.inv_quotTrunc hSig
                have hx1' : HasType S Φ Γ x1 (.quot A1 R1) := .conv hx1 hEq1
                have hy1' : HasType S Φ Γ y1 (.quot A1 R1) := .conv hy1 hEq1
                have hx2' : HasType S Φ Γ x2 (.quot A1 R1) := .conv hx2 hEq2
                have hy2' : HasType S Φ Γ y2 (.quot A1 R1) := .conv hy2 hEq2
                have hxEq := ihTm hx1' hx2' hx_ok
                have hyEq := ihTm hy1' hy2' hy_ok
                have hP1 : TyEq S Φ Γ (.pathP (Ty.quot A1' R1').dshift x1 y1) (.pathP (Ty.quot A1 R1).dshift x1 y1) :=
                  .pathP hEq1.dshift (by rw [Ty.dsubst1_dshift]; exact .refl hx1)
                    (by rw [Ty.dsubst1_dshift]; exact .refl hy1)
                have hP2 : TyEq S Φ Γ (.pathP (Ty.quot A2' R2').dshift x2 y2) (.pathP (Ty.quot A1 R1).dshift x1 y1) :=
                  .pathP hEq2.dshift (by rw [Ty.dsubst1_dshift]; exact .conv hxEq.sym hEq2.sym)
                    (by rw [Ty.dsubst1_dshift]; exact .conv hyEq.sym hEq2.sym)
                exact .quotTrunc_cong hxEq hyEq (ihTm (.conv hp1 hP1) (.conv hp2 hP2) hp_ok)
                  (ihTm (.conv hq1 hP1) (.conv hq2 hP2) hq_ok)
                  (entailsDec_sound Φ (.ceq r1 r2) hr) (entailsDec_sound Φ (.ceq s1 s2) hs)
        · exact hNeut h
    · exact hNeut h
  · -- pushout
    next A1 B1 C1 f1 g1 =>
    split at h
    · next a1 =>
        split at h
        · next a2 =>
            obtain ⟨hA1, hB1, hC1, hf1, hg1⟩ := (ht.tyWf hSig).inv_pushout
            obtain ⟨_, _, _, _, _, _, _, _, _, _, ha1, hEq1⟩ := ht.inv_inlP hSig
            obtain ⟨_, _, _, _, _, _, _, _, _, _, ha2, hEq2⟩ := hu.inv_inlP hSig
            have ha1' := HasType.conv ha1 (.pushout_inj_A hEq1)
            have ha2' := HasType.conv ha2 (.pushout_inj_A hEq2)
            exact .inlP_cong hA1 hB1 hC1 hf1 hg1 (ihTm ha1' ha2' h)
        · exact hNeut h
    · next b1 =>
        split at h
        · next b2 =>
            obtain ⟨hA1, hB1, hC1, hf1, hg1⟩ := (ht.tyWf hSig).inv_pushout
            obtain ⟨_, _, _, _, _, _, _, _, _, _, hb1, hEq1⟩ := ht.inv_inrP hSig
            obtain ⟨_, _, _, _, _, _, _, _, _, _, hb2, hEq2⟩ := hu.inv_inrP hSig
            have hb1' := HasType.conv hb1 (.pushout_inj_B hEq1)
            have hb2' := HasType.conv hb2 (.pushout_inj_B hEq2)
            exact .inrP_cong hA1 hB1 hC1 hf1 hg1 (ihTm hb1' hb2' h)
        · exact hNeut h
    · next f01 g01 c1 r1 =>
        split at h
        · next f02 g02 c2 r2 =>
            cases hr : entailsDec d Φ (.ceq r1 r2) with
            | false => simp only [hr, Bool.false_eq_true, ↓reduceIte] at h; cases h
            | true =>
                simp only [hr, ↓reduceIte] at h
                obtain ⟨hA1, hB1, hC1, _, _⟩ := (ht.tyWf hSig).inv_pushout
                obtain ⟨A1', B1', C1', _, _, hC1', _, _, hc1, hEq1⟩ := ht.inv_glueP hSig
                obtain ⟨A2', B2', C2', _, _, hC2', _, _, hc2, hEq2⟩ := hu.inv_glueP hSig
                have hAA1 : TyEq S Φ Γ A1' A1 := .pushout_inj_A hEq1
                have hBB1 : TyEq S Φ Γ B1' B1 := .pushout_inj_B hEq1
                have hCC1 : TyEq S Φ Γ C1' C1 := .pushout_inj_C hEq1
                have hff1 : TmEq S Φ Γ f01 f1 (.pi C1 A1.tshift) :=
                  .conv (.pushout_inj_f hEq1) (.pi hC1' hCC1 (hAA1.tshift hC1'.ctxWf hC1'))
                have hgg1 : TmEq S Φ Γ g01 g1 (.pi C1 B1.tshift) :=
                  .conv (.pushout_inj_g hEq1) (.pi hC1' hCC1 (hBB1.tshift hC1'.ctxWf hC1'))
                have hAA2 : TyEq S Φ Γ A2' A1 := .pushout_inj_A hEq2
                have hBB2 : TyEq S Φ Γ B2' B1 := .pushout_inj_B hEq2
                have hCC2 : TyEq S Φ Γ C2' C1 := .pushout_inj_C hEq2
                have hff2 : TmEq S Φ Γ f02 f1 (.pi C1 A1.tshift) :=
                  .conv (.pushout_inj_f hEq2) (.pi hC2' hCC2 (hAA2.tshift hC2'.ctxWf hC2'))
                have hgg2 : TmEq S Φ Γ g02 g1 (.pi C1 B1.tshift) :=
                  .conv (.pushout_inj_g hEq2) (.pi hC2' hCC2 (hBB2.tshift hC2'.ctxWf hC2'))
                have hcEq := ihTm (.conv hc1 hCC1) (.conv hc2 hCC2) h
                exact .conv (.glueP_cong hA1 hB1 hC1 (hff1.trans hff2.sym) (hgg1.trans hgg2.sym)
                  hcEq (entailsDec_sound Φ (.ceq r1 r2) hr))
                  (.pushout (.refl hA1) (.refl hB1) (.refl hC1) hff1 hgg1)
        · exact hNeut h
    · exact hNeut h
  · -- u
    next l =>
    split at h
    · next l1 =>
        split at h
        · next l2 =>
            simp only [CheckOutcome.ok.injEq] at h
            exact .conv (.cEmpty_cong ht.ctxWf ((Lvl.eqDec_iff _ _).mp h)) (ht.inv_cEmpty hSig)
        · exact hNeut h
    · next l1 =>
        split at h
        · next l2 =>
            simp only [CheckOutcome.ok.injEq] at h
            exact .conv (.cUnit_cong ht.ctxWf ((Lvl.eqDec_iff _ _).mp h)) (ht.inv_cUnit hSig)
        · exact hNeut h
    · next l1 =>
        split at h
        · next l2 =>
            simp only [CheckOutcome.ok.injEq] at h
            exact .conv (.cBool_cong ht.ctxWf ((Lvl.eqDec_iff _ _).mp h)) (ht.inv_cBool hSig)
        · exact hNeut h
    · next l1 =>
        split at h
        · next l2 =>
            simp only [CheckOutcome.ok.injEq] at h
            exact .conv (.cNat_cong ht.ctxWf ((Lvl.eqDec_iff _ _).mp h)) (ht.inv_cNat hSig)
        · exact hNeut h
    · next l1 j1 =>
        split at h
        · next l2 j2 =>
            simp only [CheckOutcome.ok.injEq, Bool.and_eq_true] at h
            obtain ⟨hlt1, hU1⟩ := ht.inv_cU hSig
            exact .conv (.cU_cong ht.ctxWf hlt1 ((Lvl.eqDec_iff _ _).mp h.1) ((Lvl.eqDec_iff _ _).mp h.2)) hU1
        · exact hNeut h
    · next a1 b1 =>
        split at h
        · next a2 b2 =>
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
        · exact hNeut h
    · next a1 b1 =>
        split at h
        · next a2 b2 =>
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
        · exact hNeut h
    · next a1 b1 =>
        split at h
        · next a2 b2 =>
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
        · exact hNeut h
    · next a1 u0 v0 =>
        split at h
        · next a2 u1 v1 =>
            unfold_fast at h
            obtain ⟨h1, hrest⟩ := convAnd_true h
            obtain ⟨h2, h3⟩ := convAnd_true hrest
            obtain ⟨_, ha1, hu0, hv0, hEq1⟩ := ht.inv_cPathP hSig
            obtain ⟨_, ha2, hu1, hv1, hEq2⟩ := hu.inv_cPathP hSig
            have haEq := ihTm (.conv ha1 hEq1.dshift) (.conv ha2 hEq2.dshift) h1
            have hu1' := HasType.conv hu1 (TyEq.el_cong (haEq.dsubst1 .zero)).sym
            have hv1' := HasType.conv hv1 (TyEq.el_cong (haEq.dsubst1 .one)).sym
            exact .cPathP_cong haEq (ihTm hu0 hu1' h2) (ihTm hv0 hv1' h3)
        · exact hNeut h
    · next φ1 t1 e1 b1 =>
        split at h
        · next φ2 t2 e2 b2 =>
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
                exact .cGlue_cong hφ htEq hbEq (ihTm he1 he2' (by unfold_reducts at h3; exact h3))
        · exact hNeut h
    · next a1 =>
        split at h
        · next a2 =>
            obtain ⟨_, ha1, hEq1⟩ := ht.inv_cList hSig
            obtain ⟨_, ha2, hEq2⟩ := hu.inv_cList hSig
            exact .cList_cong (ihTm (.conv ha1 hEq1) (.conv ha2 hEq2) h)
        · exact hNeut h
    · next l1 =>
        split at h
        · next l2 =>
            simp only [CheckOutcome.ok.injEq] at h
            exact .conv (.cS1_cong ht.ctxWf ((Lvl.eqDec_iff _ _).mp h)) (ht.inv_cS1 hSig)
        · exact hNeut h
    · next a1 =>
        split at h
        · next a2 =>
            obtain ⟨_, ha1, hEq1⟩ := ht.inv_cTrunc hSig
            obtain ⟨_, ha2, hEq2⟩ := hu.inv_cTrunc hSig
            exact .cTrunc_cong (ihTm (.conv ha1 hEq1) (.conv ha2 hEq2) h)
        · exact hNeut h
    · next a1 u0 v0 =>
        split at h
        · next a2 u1 v1 =>
            obtain ⟨h1, hrest⟩ := convAnd_true h
            obtain ⟨h2, h3⟩ := convAnd_true hrest
            obtain ⟨_, ha1, hu0, hv0, hEq1⟩ := ht.inv_cId hSig
            obtain ⟨_, ha2, hu1, hv1, hEq2⟩ := hu.inv_cId hSig
            have haEq := ihTm (.conv ha1 hEq1) (.conv ha2 hEq2) h1
            have hu1' := HasType.conv hu1 (TyEq.el_cong haEq).sym
            have hv1' := HasType.conv hv1 (TyEq.el_cong haEq).sym
            exact .cId_cong haEq (ihTm hu0 hu1' h2) (ihTm hv0 hv1' h3)
        · exact hNeut h
    · next a1 r1 =>
        split at h
        · next a2 r2 =>
            unfold_fast at h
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
                                obtain ⟨_, _, ha1_0, hr1_0, _⟩ := ht.inv_cQuot hSig
                                obtain ⟨_, _, ha2_0, hr2_0, _⟩ := hu.inv_cQuot hSig
                                have ha1 := inferCodeLvl_sound hSig fuel ha1_0 h1_ok
                                have ha2 := HasType.conv (inferCodeLvl_sound hSig fuel ha2_0 h1'_ok)
                                  (.u_cong ht.ctxWf ((Lvl.eqDec_iff _ _).mp hk1).symm)
                                have haEq := ihTm ha1 ha2 h1
                                have hr1 := inferCodeLvl_sound hSig fuel hr1_0 h2_ok
                                have hr2_raw := inferCodeLvl_sound hSig fuel hr2_0 h2'_ok
                                have hΓ := ht.ctxWf
                                have hEl1 : TyWf S Φ Γ (.el a1) := .el ha1
                                have hEl1s := hEl1.tshift hΓ hEl1
                                have hCtx : CtxEq S Φ (.snoc (.snoc Γ (.el a1)) (Ty.el a1).tshift)
                                    (.snoc (.snoc Γ (.el a2)) (Ty.el a2).tshift) :=
                                  .snoc (.snoc (CtxEq.refl hΓ) (.el_cong haEq)) ((TyEq.el_cong haEq).tshift hΓ hEl1)
                                have hr2 : HasType S Φ (.snoc (.snoc Γ (.el a1)) (Ty.el a1).tshift) r2 (.u k2) :=
                                  (HasType.conv hr2_raw (.u_cong hr2_raw.ctxWf ((Lvl.eqDec_iff _ _).mp hk2).symm)).ctxConv
                                    (.snoc (.snoc hΓ hEl1) hEl1s) hCtx
                                exact .conv (.cQuot_cong ha1 haEq (ihTm hr1 hr2 h2))
                                  (.u_cong ht.ctxWf ((Lvl.eqDec_iff _ _).mp hmax))
        · exact hNeut h
    · next a1 b1 c1 f1 g1 =>
        split at h
        · next a2 b2 c2 f2 g2 =>
            unfold_fast at h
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
                            obtain ⟨o3, h3_ok, h⟩ := CheckOutcome.bind_ok h
                            cases o3 with
                            | none => exact hNeut h
                            | some k3 =>
                                obtain ⟨o3', h3'_ok, h⟩ := CheckOutcome.bind_ok h
                                cases o3' with
                                | none => exact hNeut h
                                | some k3' =>
                                    cases hcond : (Lvl.eqDec k1 k1' && Lvl.eqDec k2 k2' && Lvl.eqDec k3 k3' &&
                                        Lvl.eqDec (.lmax k1 (.lmax k2 k3)) l) with
                                    | false => simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h; cases h
                                    | true =>
                                        simp only [hcond, ↓reduceIte] at h
                                        simp only [Bool.and_eq_true] at hcond
                                        obtain ⟨⟨⟨hk1, hk2⟩, hk3⟩, hmax⟩ := hcond
                                        obtain ⟨h1, hrest⟩ := convAnd_true h
                                        obtain ⟨h2, hrest⟩ := convAnd_true hrest
                                        obtain ⟨h3, hrest⟩ := convAnd_true hrest
                                        obtain ⟨h4, h5⟩ := convAnd_true hrest
                                        obtain ⟨_, _, _, ha1_0, hb1_0, hc1_0, hf1, hg1, _⟩ := ht.inv_cPushout hSig
                                        obtain ⟨_, _, _, ha2_0, hb2_0, hc2_0, hf2, hg2, _⟩ := hu.inv_cPushout hSig
                                        have ha1 := inferCodeLvl_sound hSig fuel ha1_0 h1_ok
                                        have ha2 := HasType.conv (inferCodeLvl_sound hSig fuel ha2_0 h1'_ok)
                                          (.u_cong ht.ctxWf ((Lvl.eqDec_iff _ _).mp hk1).symm)
                                        have hb1 := inferCodeLvl_sound hSig fuel hb1_0 h2_ok
                                        have hb2 := HasType.conv (inferCodeLvl_sound hSig fuel hb2_0 h2'_ok)
                                          (.u_cong ht.ctxWf ((Lvl.eqDec_iff _ _).mp hk2).symm)
                                        have hc1 := inferCodeLvl_sound hSig fuel hc1_0 h3_ok
                                        have hc2 := HasType.conv (inferCodeLvl_sound hSig fuel hc2_0 h3'_ok)
                                          (.u_cong ht.ctxWf ((Lvl.eqDec_iff _ _).mp hk3).symm)
                                        have haEq := ihTm ha1 ha2 h1
                                        have hbEq := ihTm hb1 hb2 h2
                                        have hcEq := ihTm hc1 hc2 h3
                                        have hΓ := ht.ctxWf
                                        have hElC1 : TyWf S Φ Γ (.el c1) := .el hc1
                                        have hPiCA : TyEq S Φ Γ (.pi (.el c1) (Ty.el a1).tshift) (.pi (.el c2) (Ty.el a2).tshift) :=
                                          .pi hElC1 (.el_cong hcEq) ((TyEq.el_cong haEq).tshift hΓ hElC1)
                                        have hPiCB : TyEq S Φ Γ (.pi (.el c1) (Ty.el b1).tshift) (.pi (.el c2) (Ty.el b2).tshift) :=
                                          .pi hElC1 (.el_cong hcEq) ((TyEq.el_cong hbEq).tshift hΓ hElC1)
                                        have hfEq := ihTm hf1 (.conv hf2 hPiCA.sym) h4
                                        have hgEq := ihTm hg1 (.conv hg2 hPiCB.sym) h5
                                        exact .conv (.cPushout_cong haEq hbEq hcEq hfEq hgEq)
                                          (.u_cong ht.ctxWf ((Lvl.eqDec_iff _ _).mp hmax))
        · exact hNeut h
    · next a1 =>
        split at h
        · next a2 =>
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
        · exact hNeut h
    · exact hNeut h
  · exact hNeut h

private theorem convTmCanon_sound {S : Sig} (hSig : SigWf S) (fuel : Nat)
    {ctm : ConvTmFn} {cneut : ConvNeutFn}
    (ihTm : ConvTmSound S ctm) (ihNeut : ConvNeutSound S cneut) :
    ConvTmSound S (convTmCanon fuel S ctm cneut) := by
  intro d n Φ Γ t u A ht hu h
  unfold convTmCanon at h
  dsimp only [Steps.give_outcome, Steps.bind_outcome, Steps.after_outcome, Steps.done_outcome] at h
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
  dsimp only [Steps.give_outcome, Steps.bind_outcome, Steps.after_outcome, Steps.done_outcome] at h
  obtain ⟨t1, ht1_ok, h⟩ := CheckOutcome.bind_ok h
  obtain ⟨u1, hu1_ok, h⟩ := CheckOutcome.bind_ok h
  obtain ⟨ht1Eq, ht1⟩ := headTm_sound hSig fuel false ht0 ht1_ok
  obtain ⟨hu1Eq, hu1⟩ := headTm_sound hSig fuel false hu0 hu1_ok
  by_cases h1 : t1 = u1
  · subst h1; exact ht1Eq.trans hu1Eq.sym
  · simp only [h1, ↓reduceIte] at h
    obtain ⟨t2, ht2_ok, h⟩ := CheckOutcome.bind_ok h
    obtain ⟨u2, hu2_ok, h⟩ := CheckOutcome.bind_ok h
    obtain ⟨ht2Eq, ht2⟩ := headTm_sound hSig fuel true ht1 ht2_ok
    obtain ⟨hu2Eq, hu2⟩ := headTm_sound hSig fuel true hu1 hu2_ok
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
  dsimp only [Steps.give_outcome, Steps.bind_outcome, Steps.after_outcome, Steps.done_outcome] at h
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
            simp only [CheckOutcome.ok.injEq, Nat.beq_eq] at h
            subst h
            exact (evalNatLit_sound hSig ht ha).trans (evalNatLit_sound hSig hu hb).sym
  · exact hk h

private theorem convTmDirectCore_sound {S : Sig} (hSig : SigWf S) (fuel : Nat)
    {ctm : ConvTmFn} {cneut : ConvNeutFn}
    (ihTm : ConvTmSound S ctm) (ihNeut : ConvNeutSound S cneut) :
    ConvTmSound S (convTmDirectCore fuel S ctm cneut) := by
  intro d n Φ Γ t u A ht hu h
  unfold convTmDirectCore at h
  dsimp only [Steps.give_outcome, Steps.bind_outcome, Steps.after_outcome, Steps.done_outcome] at h
  obtain ⟨A', hA_ok, h⟩ := CheckOutcome.bind_ok h
  obtain ⟨hAEq, hA'⟩ := headTy_sound hSig fuel (ht.tyWf hSig) hA_ok
  have ht0 : HasType S Φ Γ t A' := .conv ht hAEq
  have hu0 : HasType S Φ Γ u A' := .conv hu hAEq
  split at h
  · exact .conv (.unit_eta ht0 hu0) hAEq.sym
  · next Dom Cod =>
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
  · next Dom Cod =>
      unfold_fast at h
      obtain ⟨h1, h2⟩ := convAnd_true h
      cases hA' with
      | sigma _ hCod =>
          have hfst := ihTm (.fst ht0) (.fst hu0) h1
          have hBeq := TyEq.tsubst1_cong ht0.ctxWf hCod (.fst ht0) hfst
          have hsndU : HasType S Φ Γ (.snd u) (Cod.tsubst1 (.fst t)) := .conv (.snd hu0) hBeq.sym
          exact .conv (.sigma_eta ht0 hu0 hfst (ihTm (.snd ht0) hsndU h2)) hAEq.sym
  · next Body a0 a1 =>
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
  · next φ T e B =>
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
  · exact .conv (convNatLit_sound hSig fuel ht0 hu0
      (convTmLazy_sound hSig fuel ihTm ihNeut ht0 hu0) h) hAEq.sym
  all_goals exact .conv (convTmLazy_sound hSig fuel ihTm ihNeut ht0 hu0 h) hAEq.sym

private theorem convTmDirect_sound {S : Sig} (hSig : SigWf S) (tryFast : Bool) (fuel : Nat)
    {ctm ctmNoFast : ConvTmFn} {cneut cneutNoFast : ConvNeutFn}
    (ihTm : ConvTmSound S ctm) (ihTmNoFast : ConvTmSound S ctmNoFast)
    (ihNeut : ConvNeutSound S cneut) (ihNeutNoFast : ConvNeutSound S cneutNoFast) :
    ConvTmSound S (convTmDirect tryFast fuel S ctm ctmNoFast cneut cneutNoFast) := by
  intro d n Φ Γ t u A ht hu h
  unfold convTmDirect at h
  dsimp only [Steps.give_outcome, Steps.bind_outcome, Steps.after_outcome, Steps.done_outcome] at h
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
  dsimp only [Steps.give_outcome, Steps.bind_outcome, Steps.after_outcome, Steps.done_outcome] at h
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
          cases hsol : cofSolve DSub.id C with
          | none =>
              rw [hsol] at hsolEnt
              exact (TmEq.absurd hsolEnt htC huC).faceWeaken (fun _ hm => List.mem_append_left _ hm)
          | some θ =>
              rw [hsol] at hsolEnt
              have hbr := hAll θ (mem_faceSubsts hC hsol)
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
