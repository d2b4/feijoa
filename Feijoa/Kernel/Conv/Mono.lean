import Feijoa.Kernel.Conv.Core

namespace Feijoa.Kernel

open Feijoa.Syntax
open Feijoa.Rules

/-! ## Fuel Monotonicity & Fast Syntactic Reflexivity -/

theorem convTy_refl (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (A : Ty d n) : convTy (fuel + 1) S Φ Γ A A = .ok true := by
  simp [convTy, convTyWith, convTyStep]

theorem convTm_refl (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (t : Tm d n) (A : Ty d n) : convTm (fuel + 1) S Φ Γ t t A = .ok true := by
  simp [convTm, convTmWith, convTmStep]

/-- Predicate characterizing terms whose head is unaffected by `stripLazyHead`. -/
def noLazyHead {d n : Nat} : Tm d n → Bool
  | .ann _ _ | .com _ _ _ _ _ _ | .fhcom _ _ _ _ _ _ | .app _ _ | .fst _ | .snd _ | .papp _ _ => false
  | _ => true

private theorem noLazyHead_dsubst {d' d n : Nat} (θ : DSub d' d) :
    ∀ {t : Tm d n}, noLazyHead t = true → noLazyHead (t.dsubst θ) = true
  | .ann _ _, h | .com _ _ _ _ _ _, h | .fhcom _ _ _ _ _ _, h
  | .app _ _, h | .fst _, h | .snd _, h | .papp _ _, h => by cases h
  | .var _, _ | .const _ _, _ | .emptyRec _ _, _ | .tt, _ | .true, _ | .false, _
  | .boolRec _ _ _ _, _ | .zero, _ | .natLit _, _ | .succ _, _ | .natRec _ _ _ _, _
  | .inl _, _ | .inr _, _ | .sumRec _ _ _ _, _ | .lam _ _, _ | .pair _ _, _
  | .plam _, _ | .abort, _ | .split _ _ _ _, _
  | .cEmpty _, _ | .cUnit _, _ | .cBool _, _ | .cNat _, _ | .cU _ _, _
  | .cSum _ _, _ | .cPi _ _, _ | .cSigma _ _, _ | .cPathP _ _ _, _ | .cGlue _ _ _ _, _
  | .lift _, _ | .glueTm _ _ _ _ _ _, _ | .unglue _ _ _ _, _
  | .nil, _ | .cons _ _, _ | .listRec _ _ _ _, _ | .cList _, _
  | .base, _ | .loop _, _ | .s1Rec _ _ _ _, _ | .cS1 _, _
  | .north, _ | .south, _ | .merid _ _, _ | .suspRec _ _ _ _ _, _ | .coeSusp _ _ _ _, _ | .cSusp _, _
  | .inTrunc _, _ | .squash _ _ _, _ | .truncRec _ _ _ _, _ | .coeTrunc _ _ _ _, _ | .cTrunc _, _
  | .idIn _ _, _ | .idRec _ _ _ _ _, _ | .coeId _ _ _ _ _ _, _ | .cId _ _ _, _ => rfl

private theorem stripLazyHead_eq_self {d n : Nat} (Φ : FaceCtx d) :
    ∀ {t : Tm d n}, noLazyHead t = true → stripLazyHead Φ t = t
  | .ann _ _, h | .com _ _ _ _ _ _, h | .fhcom _ _ _ _ _ _, h
  | .app _ _, h | .fst _, h | .snd _, h | .papp _ _, h => by cases h
  | .var _, _ | .const _ _, _ | .emptyRec _ _, _ | .tt, _ | .true, _ | .false, _
  | .boolRec _ _ _ _, _ | .zero, _ | .natLit _, _ | .succ _, _ | .natRec _ _ _ _, _
  | .inl _, _ | .inr _, _ | .sumRec _ _ _ _, _ | .lam _ _, _ | .pair _ _, _
  | .plam _, _ | .abort, _ | .split _ _ _ _, _
  | .cEmpty _, _ | .cUnit _, _ | .cBool _, _ | .cNat _, _ | .cU _ _, _
  | .cSum _ _, _ | .cPi _ _, _ | .cSigma _ _, _ | .cPathP _ _ _, _ | .cGlue _ _ _ _, _
  | .lift _, _ | .glueTm _ _ _ _ _ _, _ | .unglue _ _ _ _, _
  | .nil, _ | .cons _ _, _ | .listRec _ _ _ _, _ | .cList _, _
  | .base, _ | .loop _, _ | .s1Rec _ _ _ _, _ | .cS1 _, _
  | .north, _ | .south, _ | .merid _ _, _ | .suspRec _ _ _ _ _, _ | .coeSusp _ _ _ _, _ | .cSusp _, _
  | .inTrunc _, _ | .squash _ _ _, _ | .truncRec _ _ _ _, _ | .coeTrunc _ _ _ _, _ | .cTrunc _, _
  | .idIn _ _, _ | .idRec _ _ _ _ _, _ | .coeId _ _ _ _ _ _, _ | .cId _ _ _, _ => rfl

private theorem convBranches_ok_true {α : Type} {f : α → CheckOutcome Bool}
    (hf : ∀ x, f x = .ok true) : ∀ xs : List α, convBranches xs f = .ok true
  | [] => rfl
  | x :: xs => by
      simp only [convBranches, hf x]
      exact convBranches_ok_true hf xs

theorem convTm_cbot (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (t u : Tm d n) (A : Ty d n) : convTm (fuel + 1) S (.cbot :: Φ) Γ t u A = .ok true := by
  simp only [convTm, convTmWith, convTmStep]
  split
  · rfl
  · simp only [List.isEmpty, List.map_cons, cofNf, choices, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
    induction choices (List.map cofNf Φ) with
    | nil => rfl
    | cons _ _ ih =>
        simp only [List.map_cons, convBranches]
        exact ih

private theorem dsubst_const_path_app {d' d n : Nat} (a0 : Tm d n) (θ : DSub d' (d + 1)) :
    ((a0.dshift.dsubst (DSub.lift DSub.shift)).dsubst (DSub.lift θ)).dsubst1 (θ 0) =
      a0.dshift.dsubst θ := by
  simp only [Tm.dshift, Tm.dsubst1, Tm.dsubst_comp]
  congr 1; funext j
  simp only [DSub.comp, DSub.shift, DSub.lift, DSub.single, Dim.subst, Fin.cases_succ]
  cases θ j.succ <;> rfl

theorem convTm_papp_plam_const (S : Sig) {d n : Nat} (Φ : FaceCtx (d + 1)) (Γ : Ctx (d + 1) n)
    {a0 : Tm d n} (hn : noLazyHead a0 = true) (A : Ty (d + 1) n) :
    convTm 2 S Φ Γ (.papp (Tm.plam a0.dshift).dshift (.var 0)) a0.dshift A = .ok true := by
  have hdirect : ∀ {d' : Nat} (Γ' : Ctx d' n) (θ : DSub d' (d + 1)) (A' : Ty d' n),
      convTmDirect true 0 S (convTmWith true 0 S) (convTmWith false 0 S) (convNeutWith true 0 S) (convNeutWith false 0 S) [] Γ'
        ((Tm.papp (Tm.plam a0.dshift).dshift (.var 0)).dsubst θ)
        (a0.dshift.dsubst θ) A' = .ok true := by
    intro d' Γ' θ A'
    have h1 : stripLazyHead [] ((Tm.papp (Tm.plam a0.dshift).dshift (.var 0)).dsubst θ) =
        a0.dshift.dsubst θ := by
      change (((a0.dshift.dsubst (DSub.lift DSub.shift)).dsubst (DSub.lift θ)).dsubst1Fast (θ 0)) = _
      unfold_fast
      exact dsubst_const_path_app a0 θ
    have h2 : stripLazyHead [] (a0.dshift.dsubst θ) = a0.dshift.dsubst θ :=
      stripLazyHead_eq_self [] (noLazyHead_dsubst θ (noLazyHead_dsubst DSub.shift hn))
    simp only [convTmDirect, h1, h2, ite_true]
  simp only [convTm, convTmWith, convTmStep]
  split
  · rfl
  · split
    · next hemp =>
        cases Φ with
        | nil =>
            have h1 : stripLazyHead [] (.papp (Tm.plam a0.dshift).dshift (.var 0)) = a0.dshift := by
              change ((a0.dshift.dsubst (DSub.lift DSub.shift)).dsubst1Fast (.var 0)) = _
              unfold_fast
              have h := dsubst_const_path_app a0 DSub.id
              simp only [DSub.lift_id, Tm.dsubst_id] at h
              exact h
            have h2 : stripLazyHead [] a0.dshift = a0.dshift :=
              stripLazyHead_eq_self [] (noLazyHead_dsubst DSub.shift hn)
            simp only [convTmDirect, h1, h2, ite_true]
        | cons _ _ => cases hemp
    · refine convBranches_ok_true (fun C => ?_) _
      cases hsol : cofSolve DSub.id C with
      | none => rfl
      | some θ =>
          unfold_fast
          split
          · rfl
          · simp only [List.isEmpty_nil, ↓reduceIte]
            exact hdirect (Γ.dsubst θ) θ (A.dsubst θ)

private theorem convAnd_mono {a₁ a₂ b₁ b₂ : CheckOutcome Bool}
    (ha : OutcomeLe a₁ a₂) (hb : OutcomeLe b₁ b₂) :
    OutcomeLe (convAnd a₁ fun _ => b₁) (convAnd a₂ fun _ => b₂) := by
  refine ha.bind fun ok => ?_
  cases ok
  · exact .refl _
  · exact hb

private theorem convBranches_mono {α : Type} {f₁ f₂ : α → CheckOutcome Bool}
    (hf : ∀ x, OutcomeLe (f₁ x) (f₂ x)) :
    ∀ xs : List α, OutcomeLe (convBranches xs f₁) (convBranches xs f₂)
  | [] => .refl _
  | x :: xs => convAnd_mono (hf x) (convBranches_mono hf xs)

private theorem convNeutBool_mono {c₁ c₂ : ConvNeutFn}
    (hc : ∀ {d n} Φ Γ (t u : Tm d n), OutcomeLe (c₁ Φ Γ t u) (c₂ Φ Γ t u))
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) :
    OutcomeLe (convNeutBool c₁ Φ Γ t u) (convNeutBool c₂ Φ Γ t u) := by
  refine (hc Φ Γ t u).bind fun res => ?_
  cases res <;> exact .refl _

private theorem inferCodeLvlExactStep_mono {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig)
    {rec₁ rec₂ : {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → CheckOutcome (Option Lvl)}
    (hrec : ∀ {d n} Φ Γ (t : Tm d n), OutcomeLe (rec₁ Φ Γ t) (rec₂ Φ Γ t)) :
    ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n),
      OutcomeLe (inferCodeLvlExactStep f₁ S rec₁ Φ Γ t) (inferCodeLvlExactStep f₂ S rec₂ Φ Γ t)
  | _, _, _, _, .cEmpty _ | _, _, _, _, .cUnit _ | _, _, _, _, .cBool _
  | _, _, _, _, .cNat _ | _, _, _, _, .cU _ _ | _, _, _, _, .cS1 _
  | _, _, _, _, .cPi _ _ | _, _, _, _, .cSigma _ _ => .refl _
  | _, _, Φ, Γ, .cSum a b =>
      (inferCodeLvlExactStep_mono hle S hrec Φ Γ a).bind fun
        | none => .refl _
        | some _ => (inferCodeLvlExactStep_mono hle S hrec Φ Γ b).bind fun _ => .refl _
  | _, _, Φ, Γ, .cPathP a _ _ => inferCodeLvlExactStep_mono hle S hrec Φ.dshift Γ.dshiftFast a
  | _, _, Φ, Γ, .cGlue _ _ _ b => inferCodeLvlExactStep_mono hle S hrec Φ Γ b
  | _, _, Φ, Γ, .lift a => (inferCodeLvlExactStep_mono hle S hrec Φ Γ a).map _
  | _, _, Φ, Γ, .cList a | _, _, Φ, Γ, .cSusp a | _, _, Φ, Γ, .cTrunc a
  | _, _, Φ, Γ, .cId a _ _ =>
      inferCodeLvlExactStep_mono hle S hrec Φ Γ a
  | _, _, Φ, Γ, .app f u => by
      have hfallback :
          OutcomeLe
            ((synthNeutralTyWith (whnfTy f₁ S Φ Γ) S Γ (.app f u)).bind fun
              | some T => (whnfTy f₁ S Φ Γ T).bind fun
                  | .u l => .ok (some l)
                  | _ => rec₁ Φ Γ (.app f u)
              | none => rec₁ Φ Γ (.app f u))
            ((synthNeutralTyWith (whnfTy f₂ S Φ Γ) S Γ (.app f u)).bind fun
              | some T => (whnfTy f₂ S Φ Γ T).bind fun
                  | .u l => .ok (some l)
                  | _ => rec₂ Φ Γ (.app f u)
              | none => rec₂ Φ Γ (.app f u)) :=
        (synthNeutralTyWith_mono (fun A => whnfTy_mono hle S Φ Γ A) S Γ _).bind fun
          | none => hrec Φ Γ _
          | some T => (whnfTy_mono hle S Φ Γ T).bind fun T' => by
              cases T' <;> first | exact .refl _ | exact hrec Φ Γ _
      simp only [inferCodeLvlExactStep]
      cases f with
      | lam A body =>
          cases body with
          | var i =>
              cases i with
              | mk val isLt =>
                  cases val with
                  | zero =>
                      exact (whnfTy_mono hle S Φ Γ A).bind fun A' => by
                        cases A' <;> first | exact .refl _ | exact hrec Φ Γ _
                  | succ k => exact hfallback
          | _ => exact hfallback
      | _ => exact hfallback
  | _, _, Φ, Γ, .var _ | _, _, Φ, Γ, .const _ _ | _, _, Φ, Γ, .emptyRec _ _
  | _, _, Φ, Γ, .tt | _, _, Φ, Γ, .true | _, _, Φ, Γ, .false | _, _, Φ, Γ, .boolRec _ _ _ _
  | _, _, Φ, Γ, .zero | _, _, Φ, Γ, .natLit _ | _, _, Φ, Γ, .succ _ | _, _, Φ, Γ, .natRec _ _ _ _
  | _, _, Φ, Γ, .inl _ | _, _, Φ, Γ, .inr _ | _, _, Φ, Γ, .sumRec _ _ _ _
  | _, _, Φ, Γ, .lam _ _ | _, _, Φ, Γ, .pair _ _
  | _, _, Φ, Γ, .fst _ | _, _, Φ, Γ, .snd _ | _, _, Φ, Γ, .plam _ | _, _, Φ, Γ, .papp _ _
  | _, _, Φ, Γ, .abort | _, _, Φ, Γ, .split _ _ _ _ | _, _, Φ, Γ, .com _ _ _ _ _ _
  | _, _, Φ, Γ, .fhcom _ _ _ _ _ _ | _, _, Φ, Γ, .ann _ _ | _, _, Φ, Γ, .glueTm _ _ _ _ _ _
  | _, _, Φ, Γ, .unglue _ _ _ _ | _, _, Φ, Γ, .nil | _, _, Φ, Γ, .cons _ _
  | _, _, Φ, Γ, .listRec _ _ _ _ | _, _, Φ, Γ, .base | _, _, Φ, Γ, .loop _
  | _, _, Φ, Γ, .s1Rec _ _ _ _ | _, _, Φ, Γ, .north | _, _, Φ, Γ, .south
  | _, _, Φ, Γ, .merid _ _ | _, _, Φ, Γ, .suspRec _ _ _ _ _ | _, _, Φ, Γ, .coeSusp _ _ _ _
  | _, _, Φ, Γ, .inTrunc _ | _, _, Φ, Γ, .squash _ _ _ | _, _, Φ, Γ, .truncRec _ _ _ _
  | _, _, Φ, Γ, .coeTrunc _ _ _ _
  | _, _, Φ, Γ, .idIn _ _ | _, _, Φ, Γ, .idRec _ _ _ _ _ | _, _, Φ, Γ, .coeId _ _ _ _ _ _ =>
      (synthNeutralTyWith_mono (fun A => whnfTy_mono hle S Φ Γ A) S Γ _).bind fun
        | none => hrec Φ Γ _
        | some T => (whnfTy_mono hle S Φ Γ T).bind fun T' => by
            cases T' <;> first | exact .refl _ | exact hrec Φ Γ _

private theorem inferCodeLvlExact_mono (S : Sig) :
    ∀ (f₁ : Nat) {f₂ : Nat}, f₁ ≤ f₂ →
      ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n),
        OutcomeLe (inferCodeLvlExact f₁ S Φ Γ t) (inferCodeLvlExact f₂ S Φ Γ t)
  | 0, f₂, hle, _, _, Φ, Γ, t => by
      cases f₂ with
      | zero => exact .refl _
      | succ f₂ =>
          exact inferCodeLvlExactStep_mono hle S (fun _ _ _ => by simp only [OutcomeLe]) Φ Γ t
  | f₁ + 1, 0, hle, _, _, _, _, _ => absurd hle (Nat.not_succ_le_zero _)
  | f₁ + 1, f₂ + 1, hle, _, _, Φ, Γ, t => by
      have hle' : f₁ ≤ f₂ := Nat.le_of_succ_le_succ hle
      refine inferCodeLvlExactStep_mono hle S (fun Φ' Γ' t' => ?_) Φ Γ t
      refine (whnfTm_mono hle true S Φ' Γ' t').bind fun t'' => ?_
      exact .ite (.refl _) (inferCodeLvlExact_mono S f₁ hle' Φ' Γ' t'')

private theorem inferCodeLvl_mono {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig) :
    ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n),
      OutcomeLe (inferCodeLvl f₁ S Φ Γ t) (inferCodeLvl f₂ S Φ Γ t)
  | _, _, _, _, .cEmpty _ | _, _, _, _, .cUnit _ | _, _, _, _, .cBool _
  | _, _, _, _, .cNat _ | _, _, _, _, .cU _ _ | _, _, _, _, .cS1 _ => .refl _
  | _, _, Φ, Γ, .cSum a b =>
      (inferCodeLvl_mono hle S Φ Γ a).bind fun
        | none => .refl _
        | some _ => (inferCodeLvl_mono hle S Φ Γ b).bind fun _ => .refl _
  | _, _, Φ, Γ, .cPi a b =>
      (inferCodeLvl_mono hle S Φ Γ a).bind fun
        | none => .refl _
        | some _ => (inferCodeLvl_mono hle S Φ (.snoc Γ (.el a)) b).bind fun _ => .refl _
  | _, _, Φ, Γ, .cSigma a b =>
      (inferCodeLvl_mono hle S Φ Γ a).bind fun
        | none => .refl _
        | some _ => (inferCodeLvl_mono hle S Φ (.snoc Γ (.el a)) b).bind fun _ => .refl _
  | _, _, Φ, Γ, .cPathP a _ _ => inferCodeLvl_mono hle S Φ.dshift Γ.dshiftFast a
  | _, _, Φ, Γ, .cGlue φ t _ b =>
      (inferCodeLvl_mono hle S (φ :: Φ) Γ t).bind fun
        | none => .refl _
        | some _ => (inferCodeLvl_mono hle S Φ Γ b).bind fun _ => .refl _
  | _, _, Φ, Γ, .lift a => (inferCodeLvl_mono hle S Φ Γ a).map _
  | _, _, Φ, Γ, .cList a | _, _, Φ, Γ, .cSusp a | _, _, Φ, Γ, .cTrunc a
  | _, _, Φ, Γ, .cId a _ _ =>
      inferCodeLvl_mono hle S Φ Γ a
  | _, _, Φ, Γ, .var _ | _, _, Φ, Γ, .const _ _ | _, _, Φ, Γ, .emptyRec _ _
  | _, _, Φ, Γ, .tt | _, _, Φ, Γ, .true | _, _, Φ, Γ, .false | _, _, Φ, Γ, .boolRec _ _ _ _
  | _, _, Φ, Γ, .zero | _, _, Φ, Γ, .natLit _ | _, _, Φ, Γ, .succ _ | _, _, Φ, Γ, .natRec _ _ _ _
  | _, _, Φ, Γ, .inl _ | _, _, Φ, Γ, .inr _ | _, _, Φ, Γ, .sumRec _ _ _ _
  | _, _, Φ, Γ, .lam _ _ | _, _, Φ, Γ, .app _ _ | _, _, Φ, Γ, .pair _ _
  | _, _, Φ, Γ, .fst _ | _, _, Φ, Γ, .snd _ | _, _, Φ, Γ, .plam _ | _, _, Φ, Γ, .papp _ _
  | _, _, Φ, Γ, .abort | _, _, Φ, Γ, .split _ _ _ _ | _, _, Φ, Γ, .com _ _ _ _ _ _
  | _, _, Φ, Γ, .fhcom _ _ _ _ _ _ | _, _, Φ, Γ, .ann _ _ | _, _, Φ, Γ, .glueTm _ _ _ _ _ _
  | _, _, Φ, Γ, .unglue _ _ _ _ | _, _, Φ, Γ, .nil | _, _, Φ, Γ, .cons _ _
  | _, _, Φ, Γ, .listRec _ _ _ _ | _, _, Φ, Γ, .base | _, _, Φ, Γ, .loop _
  | _, _, Φ, Γ, .s1Rec _ _ _ _ | _, _, Φ, Γ, .north | _, _, Φ, Γ, .south
  | _, _, Φ, Γ, .merid _ _ | _, _, Φ, Γ, .suspRec _ _ _ _ _ | _, _, Φ, Γ, .coeSusp _ _ _ _
  | _, _, Φ, Γ, .inTrunc _ | _, _, Φ, Γ, .squash _ _ _ | _, _, Φ, Γ, .truncRec _ _ _ _
  | _, _, Φ, Γ, .coeTrunc _ _ _ _
  | _, _, Φ, Γ, .idIn _ _ | _, _, Φ, Γ, .idRec _ _ _ _ _ | _, _, Φ, Γ, .coeId _ _ _ _ _ _ =>
      inferCodeLvlExact_mono S f₁ hle Φ Γ _

private theorem convTmCanonCore_u_mono {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig)
    {ctm₁ ctm₂ : ConvTmFn} {cneut₁ cneut₂ : ConvNeutFn}
    (hTm : ∀ {d n} Φ Γ (t u : Tm d n) (A : Ty d n), OutcomeLe (ctm₁ Φ Γ t u A) (ctm₂ Φ Γ t u A))
    (hNeut : ∀ {d n} Φ Γ (t u : Tm d n), OutcomeLe (cneut₁ Φ Γ t u) (cneut₂ Φ Γ t u))
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (l : Lvl) :
    OutcomeLe (convTmCanonCore f₁ S ctm₁ cneut₁ Φ Γ t u (.u l))
      (convTmCanonCore f₂ S ctm₂ cneut₂ Φ Γ t u (.u l)) := by
  have hnb : ∀ {t' u' : Tm d n},
      OutcomeLe (convNeutBool cneut₁ Φ Γ t' u') (convNeutBool cneut₂ Φ Γ t' u') :=
    fun {_ _} => convNeutBool_mono hNeut Φ Γ _ _
  dsimp only [convTmCanonCore]
  split
  · split <;> first | exact .refl _ | exact hnb
  · split <;> first | exact .refl _ | exact hnb
  · split <;> first | exact .refl _ | exact hnb
  · split <;> first | exact .refl _ | exact hnb
  · split <;> first | exact .refl _ | exact hnb
  · next a1 b1 =>
      split
      · next a2 b2 =>
          refine (inferCodeLvl_mono hle S Φ Γ a1).bind fun
            | none => hnb
            | some k1 => (inferCodeLvl_mono hle S Φ Γ a2).bind fun
                | none => hnb
                | some k1' => (inferCodeLvl_mono hle S Φ Γ b1).bind fun
                    | none => hnb
                    | some k2 => (inferCodeLvl_mono hle S Φ Γ b2).bind fun
                        | none => hnb
                        | some k2' =>
                            .ite (convAnd_mono (hTm Φ Γ a1 a2 (.u k1)) (hTm Φ Γ b1 b2 (.u k2))) (.refl _)
      · exact hnb
  · next a1 b1 =>
      split
      · next a2 b2 =>
          refine (inferCodeLvl_mono hle S Φ Γ a1).bind fun
            | none => hnb
            | some k1 => (inferCodeLvl_mono hle S Φ Γ a2).bind fun
                | none => hnb
                | some k1' => (inferCodeLvl_mono hle S Φ (.snoc Γ (.el a1)) b1).bind fun
                    | none => hnb
                    | some k2 => (inferCodeLvl_mono hle S Φ (.snoc Γ (.el a2)) b2).bind fun
                        | none => hnb
                        | some k2' =>
                            .ite (convAnd_mono (hTm Φ Γ a1 a2 (.u k1)) (hTm Φ (.snoc Γ (.el a1)) b1 b2 (.u k2))) (.refl _)
      · exact hnb
  · next a1 b1 =>
      split
      · next a2 b2 =>
          refine (inferCodeLvl_mono hle S Φ Γ a1).bind fun
            | none => hnb
            | some k1 => (inferCodeLvl_mono hle S Φ Γ a2).bind fun
                | none => hnb
                | some k1' => (inferCodeLvl_mono hle S Φ (.snoc Γ (.el a1)) b1).bind fun
                    | none => hnb
                    | some k2 => (inferCodeLvl_mono hle S Φ (.snoc Γ (.el a2)) b2).bind fun
                        | none => hnb
                        | some k2' =>
                            .ite (convAnd_mono (hTm Φ Γ a1 a2 (.u k1)) (hTm Φ (.snoc Γ (.el a1)) b1 b2 (.u k2))) (.refl _)
      · exact hnb
  · next a1 u0 v0 =>
      split
      · next a2 u1 v1 =>
          exact convAnd_mono (hTm Φ.dshift Γ.dshiftFast a1 a2 (.u l))
            (convAnd_mono (hTm Φ Γ u0 u1 (.el (a1.dsubst1Fast .zero)))
              (hTm Φ Γ v0 v1 (.el (a1.dsubst1Fast .one))))
      · exact hnb
  · next φ1 t1 e1 b1 =>
      split
      · next φ2 t2 e2 b2 =>
          exact .ite
            (convAnd_mono (hTm (φ1 :: Φ) Γ t1 t2 (.u l))
              (convAnd_mono (hTm Φ Γ b1 b2 (.u l))
                (hTm (φ1 :: Φ) Γ e1 e2 (equivTy (.el t1) (.el b1)))))
            (.refl _)
      · exact hnb
  · next a1 =>
      split
      · next a2 => exact hTm Φ Γ a1 a2 (.u l)
      · exact hnb
  · split <;> first | exact .refl _ | exact hnb
  · next a1 =>
      split
      · next a2 => exact hTm Φ Γ a1 a2 (.u l)
      · exact hnb
  · next a1 =>
      split
      · next a2 => exact hTm Φ Γ a1 a2 (.u l)
      · exact hnb
  · next a1 u0 v0 =>
      split
      · next a2 u1 v1 =>
          exact convAnd_mono (hTm Φ Γ a1 a2 (.u l))
            (convAnd_mono (hTm Φ Γ u0 u1 (.el a1)) (hTm Φ Γ v0 v1 (.el a1)))
      · exact hnb
  · next a1 =>
      split
      · next a2 =>
          cases l with
          | succ k => exact hTm Φ Γ a1 a2 (.u k)
          | zero | lmax _ _ | lvar _ =>
              refine (inferCodeLvl_mono hle S Φ Γ a1).bind fun
                | none => hnb
                | some k1 => (inferCodeLvl_mono hle S Φ Γ a2).bind fun
                    | none => hnb
                    | some k2 => .ite (hTm Φ Γ a1 a2 (.u k1)) (.refl _)
      · exact hnb
  · exact hnb

private theorem convTmCanonCore_mono {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig)
    {ctm₁ ctm₂ : ConvTmFn} {cneut₁ cneut₂ : ConvNeutFn}
    (hTm : ∀ {d n} Φ Γ (t u : Tm d n) (A : Ty d n), OutcomeLe (ctm₁ Φ Γ t u A) (ctm₂ Φ Γ t u A))
    (hNeut : ∀ {d n} Φ Γ (t u : Tm d n), OutcomeLe (cneut₁ Φ Γ t u) (cneut₂ Φ Γ t u))
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) :
    OutcomeLe (convTmCanonCore f₁ S ctm₁ cneut₁ Φ Γ t u A) (convTmCanonCore f₂ S ctm₂ cneut₂ Φ Γ t u A) := by
  have hnb : ∀ {t' u' : Tm d n},
      OutcomeLe (convNeutBool cneut₁ Φ Γ t' u') (convNeutBool cneut₂ Φ Γ t' u') :=
    fun {_ _} => convNeutBool_mono hNeut Φ Γ _ _
  cases A with
  | bool =>
      cases t with
      | true | false => cases u <;> first | exact .refl _ | exact hnb
      | _ => exact hnb
  | nat =>
      dsimp only [convTmCanonCore]
      generalize natCanon t = t'
      generalize natCanon u = u'
      cases t' with
      | zero => cases u' <;> first | exact .refl _ | exact hnb
      | succ k1 =>
          cases u' with
          | succ k2 => exact hTm Φ Γ k1 k2 .nat
          | _ => exact hnb
      | _ => exact hnb
  | sum A1 A2 =>
      cases t with
      | inl a1 =>
          cases u with
          | inl a2 => exact hTm Φ Γ a1 a2 A1
          | _ => exact hnb
      | inr b1 =>
          cases u with
          | inr b2 => exact hTm Φ Γ b1 b2 A2
          | _ => exact hnb
      | _ => exact hnb
  | list A1 =>
      cases t with
      | nil => cases u <;> first | exact .refl _ | exact hnb
      | cons h1 t1 =>
          cases u with
          | cons h2 t2 => exact convAnd_mono (hTm Φ Γ h1 h2 A1) (hTm Φ Γ t1 t2 (.list A1))
          | _ => exact hnb
      | _ => exact hnb
  | s1 =>
      cases t with
      | base | loop _ => cases u <;> first | exact .refl _ | exact hnb
      | _ => exact hnb
  | susp A1 =>
      cases t with
      | north | south => cases u <;> first | exact .refl _ | exact hnb
      | merid a1 r1 =>
          cases u with
          | merid a2 r2 =>
              dsimp only [convTmCanonCore]
              exact .ite (hTm Φ Γ a1 a2 A1) (.refl _)
          | _ => exact hnb
      | _ => exact hnb
  | trunc A1 =>
      cases t with
      | inTrunc a1 =>
          cases u with
          | inTrunc a2 => exact hTm Φ Γ a1 a2 A1
          | _ => exact hnb
      | squash x1 y1 r1 =>
          cases u with
          | squash x2 y2 r2 =>
              dsimp only [convTmCanonCore]
              exact .ite (convAnd_mono (hTm Φ Γ x1 x2 (.trunc A1)) (hTm Φ Γ y1 y2 (.trunc A1))) (.refl _)
          | _ => exact hnb
      | _ => exact hnb
  | id A1 a0 a1 =>
      cases t with
      | idIn φ1 p1 =>
          cases u with
          | idIn φ2 p2 =>
              dsimp only [convTmCanonCore]
              exact .ite (hTm Φ Γ p1 p2 (.pathP A1.dshiftFast a0 a1)) (.refl _)
          | _ => exact hnb
      | _ => exact hnb
  | u l => exact convTmCanonCore_u_mono hle S hTm hNeut Φ Γ t u l
  | _ => exact hnb

private theorem convTmCanon_mono {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig)
    {ctm₁ ctm₂ : ConvTmFn} {cneut₁ cneut₂ : ConvNeutFn}
    (hTm : ∀ {d n} Φ Γ (t u : Tm d n) (A : Ty d n), OutcomeLe (ctm₁ Φ Γ t u A) (ctm₂ Φ Γ t u A))
    (hNeut : ∀ {d n} Φ Γ (t u : Tm d n), OutcomeLe (cneut₁ Φ Γ t u) (cneut₂ Φ Γ t u))
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) :
    OutcomeLe (convTmCanon f₁ S ctm₁ cneut₁ Φ Γ t u A) (convTmCanon f₂ S ctm₂ cneut₂ Φ Γ t u A) := by
  simp only [convTmCanon]
  refine .ite (.refl _) ?_
  have hRhs : ∀ x : Tm d n,
      OutcomeLe
        (match u with
         | .split φ2 t2 ψ2 u2 =>
             convAnd (ctm₁ (φ2 :: Φ) Γ x t2 A) fun _ => ctm₁ (ψ2 :: Φ) Γ x u2 A
         | _ => convTmCanonCore f₁ S ctm₁ cneut₁ Φ Γ x u A)
        (match u with
         | .split φ2 t2 ψ2 u2 =>
             convAnd (ctm₂ (φ2 :: Φ) Γ x t2 A) fun _ => ctm₂ (ψ2 :: Φ) Γ x u2 A
         | _ => convTmCanonCore f₂ S ctm₂ cneut₂ Φ Γ x u A) := fun x => by
    cases u with
    | split φ2 t2 ψ2 u2 =>
        exact convAnd_mono (hTm (φ2 :: Φ) Γ x t2 A) (hTm (ψ2 :: Φ) Γ x u2 A)
    | _ => exact convTmCanonCore_mono hle S hTm hNeut Φ Γ x _ A
  cases t with
  | split φ1 t1 ψ1 u1 =>
      exact convAnd_mono (hTm (φ1 :: Φ) Γ t1 u A) (hTm (ψ1 :: Φ) Γ u1 u A)
  | _ => exact hRhs _

private theorem convTyDirectCore_mono {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig)
    {cty₁ cty₂ : ConvTyFn} {ctm₁ ctm₂ : ConvTmFn} {cneut₁ cneut₂ : ConvNeutFn}
    (hTy : ∀ {d n} Φ Γ (A B : Ty d n), OutcomeLe (cty₁ Φ Γ A B) (cty₂ Φ Γ A B))
    (hTm : ∀ {d n} Φ Γ (t u : Tm d n) (A : Ty d n), OutcomeLe (ctm₁ Φ Γ t u A) (ctm₂ Φ Γ t u A))
    (hNeut : ∀ {d n} Φ Γ (t u : Tm d n), OutcomeLe (cneut₁ Φ Γ t u) (cneut₂ Φ Γ t u))
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n) :
    OutcomeLe (convTyDirectCore f₁ S cty₁ ctm₁ cneut₁ Φ Γ A B)
      (convTyDirectCore f₂ S cty₂ ctm₂ cneut₂ Φ Γ A B) := by
  simp only [convTyDirectCore]
  refine (whnfTy_mono hle S Φ Γ A).bind fun A' => ?_
  refine (whnfTy_mono hle S Φ Γ B).bind fun B' => ?_
  refine .ite (.refl _) ?_
  cases A' with
  | sum A1 B1 =>
      cases B' with
      | sum A2 B2 => exact convAnd_mono (hTy Φ Γ A1 A2) (hTy Φ Γ B1 B2)
      | _ => exact .refl _
  | list A1 =>
      cases B' with
      | list A2 => exact hTy Φ Γ A1 A2
      | _ => exact .refl _
  | susp A1 =>
      cases B' with
      | susp A2 => exact hTy Φ Γ A1 A2
      | _ => exact .refl _
  | trunc A1 =>
      cases B' with
      | trunc A2 => exact hTy Φ Γ A1 A2
      | _ => exact .refl _
  | id A1 a0 b0 =>
      cases B' with
      | id A2 a1 b1 =>
          exact convAnd_mono (hTy Φ Γ A1 A2)
            (convAnd_mono (hTm Φ Γ a0 a1 A1) (hTm Φ Γ b0 b1 A1))
      | _ => exact .refl _
  | pi A1 B1 =>
      cases B' with
      | pi A2 B2 => exact convAnd_mono (hTy Φ Γ A1 A2) (hTy Φ (.snoc Γ A1) B1 B2)
      | _ => exact .refl _
  | sigma A1 B1 =>
      cases B' with
      | sigma A2 B2 => exact convAnd_mono (hTy Φ Γ A1 A2) (hTy Φ (.snoc Γ A1) B1 B2)
      | _ => exact .refl _
  | pathP A1 a0 b0 =>
      cases B' with
      | pathP A2 a1 b1 =>
          exact convAnd_mono (hTy Φ.dshift Γ.dshiftFast A1 A2)
            (convAnd_mono (hTm Φ Γ a0 a1 (A1.dsubst1Fast .zero)) (hTm Φ Γ b0 b1 (A1.dsubst1Fast .one)))
      | _ => exact .refl _
  | glue φ1 T1 e1 B1 =>
      cases B' with
      | glue φ2 T2 e2 B2 =>
          exact .ite
            (convAnd_mono (hTy (φ1 :: Φ) Γ T1 T2)
              (convAnd_mono (hTy Φ Γ B1 B2) (hTm (φ1 :: Φ) Γ e1 e2 (equivTy T1 B1))))
            (.refl _)
      | _ => exact .refl _
  | el a1 =>
      cases B' with
      | el a2 =>
          have hRhs : ∀ x : Tm d n,
              OutcomeLe
                (match a2 with
                 | .split φ2 t2 ψ2 u2 =>
                     convAnd (cty₁ (φ2 :: Φ) Γ (.el x) (.el t2)) fun _ =>
                       cty₁ (ψ2 :: Φ) Γ (.el x) (.el u2)
                 | _ => convNeutBool cneut₁ Φ Γ x a2)
                (match a2 with
                 | .split φ2 t2 ψ2 u2 =>
                     convAnd (cty₂ (φ2 :: Φ) Γ (.el x) (.el t2)) fun _ =>
                       cty₂ (ψ2 :: Φ) Γ (.el x) (.el u2)
                 | _ => convNeutBool cneut₂ Φ Γ x a2) := fun x => by
            cases a2 with
            | split φ2 t2 ψ2 u2 =>
                exact convAnd_mono (hTy (φ2 :: Φ) Γ (.el x) (.el t2)) (hTy (ψ2 :: Φ) Γ (.el x) (.el u2))
            | _ => exact convNeutBool_mono hNeut Φ Γ x _
          cases a1 with
          | split φ1 t1 ψ1 u1 =>
              exact convAnd_mono (hTy (φ1 :: Φ) Γ (.el t1) (.el a2)) (hTy (ψ1 :: Φ) Γ (.el u1) (.el a2))
          | _ => exact hRhs _
      | _ => exact .refl _
  | u l1 =>
      cases B' with
      | u _ => exact .refl _
      | _ => exact .refl _
  | empty | unit | bool | nat | s1 => exact .refl _

private theorem convTyDirect_mono (tryFast : Bool) {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig)
    {cty₁ cty₂ ctyNF₁ ctyNF₂ : ConvTyFn} {ctm₁ ctm₂ ctmNF₁ ctmNF₂ : ConvTmFn}
    {cneut₁ cneut₂ cneutNF₁ cneutNF₂ : ConvNeutFn}
    (hTy : ∀ {d n} Φ Γ (A B : Ty d n), OutcomeLe (cty₁ Φ Γ A B) (cty₂ Φ Γ A B))
    (hTyNF : ∀ {d n} Φ Γ (A B : Ty d n), OutcomeLe (ctyNF₁ Φ Γ A B) (ctyNF₂ Φ Γ A B))
    (hTm : ∀ {d n} Φ Γ (t u : Tm d n) (A : Ty d n), OutcomeLe (ctm₁ Φ Γ t u A) (ctm₂ Φ Γ t u A))
    (hTmNF : ∀ {d n} Φ Γ (t u : Tm d n) (A : Ty d n), OutcomeLe (ctmNF₁ Φ Γ t u A) (ctmNF₂ Φ Γ t u A))
    (hNeut : ∀ {d n} Φ Γ (t u : Tm d n), OutcomeLe (cneut₁ Φ Γ t u) (cneut₂ Φ Γ t u))
    (hNeutNF : ∀ {d n} Φ Γ (t u : Tm d n), OutcomeLe (cneutNF₁ Φ Γ t u) (cneutNF₂ Φ Γ t u))
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n) :
    OutcomeLe (convTyDirect tryFast f₁ S cty₁ ctyNF₁ ctm₁ ctmNF₁ cneut₁ cneutNF₁ Φ Γ A B)
      (convTyDirect tryFast f₂ S cty₂ ctyNF₂ ctm₂ ctmNF₂ cneut₂ cneutNF₂ Φ Γ A B) := by
  have hCore := convTyDirectCore_mono hle S hTy hTm hNeut Φ Γ A B
  have hCoreNF := convTyDirectCore_mono hle S hTyNF hTmNF hNeutNF Φ Γ A B
  cases A with
  | el a1 =>
      cases B with
      | el a2 =>
          simp only [convTyDirect]
          refine .ite (.refl _) (.ite ?_ hCore)
          refine (convNeutBool_mono hNeut Φ Γ _ _).bind fun okFast => ?_
          exact .ite (.refl _) hCoreNF
      | _ => exact hCore
  | _ => exact hCore

private theorem convNeutStep_mono {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig)
    {cty₁ cty₂ : ConvTyFn} {ctm₁ ctm₂ : ConvTmFn} {cneut₁ cneut₂ : ConvNeutFn}
    (hTy : ∀ {d n} Φ Γ (A B : Ty d n), OutcomeLe (cty₁ Φ Γ A B) (cty₂ Φ Γ A B))
    (hTm : ∀ {d n} Φ Γ (t u : Tm d n) (A : Ty d n), OutcomeLe (ctm₁ Φ Γ t u A) (ctm₂ Φ Γ t u A))
    (hNeut : ∀ {d n} Φ Γ (t u : Tm d n), OutcomeLe (cneut₁ Φ Γ t u) (cneut₂ Φ Γ t u))
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) :
    OutcomeLe (convNeutStep f₁ S cty₁ ctm₁ cneut₁ Φ Γ t u)
      (convNeutStep f₂ S cty₂ ctm₂ cneut₂ Φ Γ t u) := by
  dsimp only [convNeutStep]
  cases t with
  | var _ | const _ _ => cases u <;> exact .refl _
  | app f1 u1 =>
      cases u with
      | app f2 u2 =>
          refine (hNeut Φ Γ f1 f2).bind fun o => ?_
          cases o with
          | none => exact .refl _
          | some Tf =>
              refine (whnfTy_mono hle S Φ Γ Tf).bind fun Tf' => ?_
              cases Tf' with
              | pi Dom Cod => exact (hTm Φ Γ u1 u2 Dom).bind fun _ => .refl _
              | _ => exact .refl _
      | _ => exact .refl _
  | fst p1 =>
      cases u with
      | fst p2 =>
          refine (hNeut Φ Γ p1 p2).bind fun o => ?_
          cases o with
          | none => exact .refl _
          | some Tp => exact (whnfTy_mono hle S Φ Γ Tp).bind fun _ => .refl _
      | _ => exact .refl _
  | snd p1 =>
      cases u with
      | snd p2 =>
          refine (hNeut Φ Γ p1 p2).bind fun o => ?_
          cases o with
          | none => exact .refl _
          | some Tp => exact (whnfTy_mono hle S Φ Γ Tp).bind fun _ => .refl _
      | _ => exact .refl _
  | papp p1 r1 =>
      cases u with
      | papp p2 r2 =>
          refine .ite ?_ (.refl _)
          refine (hNeut Φ Γ p1 p2).bind fun o => ?_
          cases o with
          | none => exact .refl _
          | some Tp => exact (whnfTy_mono hle S Φ Γ Tp).bind fun _ => .refl _
      | _ => exact .refl _
  | emptyRec C1 t1 =>
      cases u with
      | emptyRec C2 t2 =>
          exact (convAnd_mono (hTy Φ (.snoc Γ .empty) C1 C2) (hTm Φ Γ t1 t2 .empty)).bind fun _ => .refl _
      | _ => exact .refl _
  | boolRec C1 t1 u0 v0 =>
      cases u with
      | boolRec C2 t2 u1 v1 =>
          exact (convAnd_mono (hTy Φ (.snoc Γ .bool) C1 C2)
            (convAnd_mono (hTm Φ Γ t1 t2 .bool)
              (convAnd_mono (hTm Φ Γ u0 u1 (C1.tsubst1Fast .true))
                (hTm Φ Γ v0 v1 (C1.tsubst1Fast .false))))).bind fun _ => .refl _
      | _ => exact .refl _
  | natRec C1 z1 s1 t1 =>
      cases u with
      | natRec C2 z2 s2 t2 =>
          exact (convAnd_mono (hTy Φ (.snoc Γ .nat) C1 C2)
            (convAnd_mono (hTm Φ Γ z1 z2 (C1.tsubst1Fast .zero))
              (convAnd_mono (hTm Φ (.snoc (.snoc Γ .nat) C1) s1 s2 (C1.tsubstFast .natStep))
                (hTm Φ Γ t1 t2 .nat)))).bind fun _ => .refl _
      | _ => exact .refl _
  | sumRec C1 u1 v1 t1 =>
      cases u with
      | sumRec C2 u2 v2 t2 =>
          refine (hNeut Φ Γ t1 t2).bind fun o => ?_
          cases o with
          | none => exact .refl _
          | some Ts =>
              refine (whnfTy_mono hle S Φ Γ Ts).bind fun Ts' => ?_
              cases Ts' with
              | sum A1 B1 =>
                  exact (convAnd_mono (hTy Φ (.snoc Γ (.sum A1 B1)) C1 C2)
                    (convAnd_mono (hTm Φ (.snoc Γ A1) u1 u2 (C1.tsubstFast .inlSub))
                      (hTm Φ (.snoc Γ B1) v1 v2 (C1.tsubstFast .inrSub)))).bind fun _ => .refl _
              | _ => exact .refl _
      | _ => exact .refl _
  | listRec C1 z1 c1 xs1 =>
      cases u with
      | listRec C2 z2 c2 xs2 =>
          refine (hNeut Φ Γ xs1 xs2).bind fun o => ?_
          cases o with
          | none => exact .refl _
          | some Ts =>
              refine (whnfTy_mono hle S Φ Γ Ts).bind fun Ts' => ?_
              cases Ts' with
              | list A0 =>
                  exact (convAnd_mono (hTy Φ (.snoc Γ (.list A0)) C1 C2)
                    (convAnd_mono (hTm Φ Γ z1 z2 (C1.tsubst1Fast .nil))
                      (hTm Φ (.snoc (.snoc (.snoc Γ A0) (.list A0.tshiftFast)) C1.listMotiveFast)
                        c1 c2 (C1.tsubstFast .listStep)))).bind fun _ => .refl _
              | _ => exact .refl _
      | _ => exact .refl _
  | s1Rec C1 b1 l1 x1 =>
      cases u with
      | s1Rec C2 b2 l2 x2 =>
          exact (convAnd_mono (hTy Φ (.snoc Γ .s1) C1 C2)
            (convAnd_mono (hTm Φ Γ b1 b2 (C1.tsubst1Fast .base))
              (convAnd_mono (hTm Φ.dshift Γ.dshiftFast l1 l2 (C1.dshiftFast.tsubst1Fast (.loop (.var 0))))
                (hTm Φ Γ x1 x2 .s1)))).bind fun _ => .refl _
      | _ => exact .refl _
  | suspRec C1 n1 s1 m1 x1 =>
      cases u with
      | suspRec C2 n2 s2 m2 x2 =>
          refine (hNeut Φ Γ x1 x2).bind fun o => ?_
          cases o with
          | none => exact .refl _
          | some Ts =>
              refine (whnfTy_mono hle S Φ Γ Ts).bind fun Ts' => ?_
              cases Ts' with
              | susp A0 =>
                  exact (convAnd_mono (hTy Φ (.snoc Γ (.susp A0)) C1 C2)
                    (convAnd_mono (hTm Φ Γ n1 n2 (C1.tsubst1Fast .north))
                      (convAnd_mono (hTm Φ Γ s1 s2 (C1.tsubst1Fast .south))
                        (hTm Φ.dshift (.snoc Γ.dshiftFast A0.dshiftFast) m1 m2 (C1.dshiftFast.tsubstFast .suspMerid))))).bind fun _ => .refl _
              | _ => exact .refl _
      | _ => exact .refl _
  | coeSusp A1 r1 _ b1 =>
      cases u with
      | coeSusp A2 _ _ b2 =>
          exact .ite ((convAnd_mono (hTy Φ.dshift Γ.dshiftFast A1 A2)
            (hTm Φ Γ b1 b2 (.susp (A1.dsubst1Fast r1)))).bind fun _ => .refl _) (.refl _)
      | _ => exact .refl _
  | truncRec C1 f1 sq1 x1 =>
      cases u with
      | truncRec C2 f2 sq2 x2 =>
          refine (hNeut Φ Γ x1 x2).bind fun o => ?_
          cases o with
          | none => exact .refl _
          | some Ts =>
              refine (whnfTy_mono hle S Φ Γ Ts).bind fun Ts' => ?_
              cases Ts' with
              | trunc A0 =>
                  exact (convAnd_mono (hTy Φ (.snoc Γ (.trunc A0)) C1 C2)
                    (convAnd_mono (hTm Φ (.snoc Γ A0) f1 f2 (C1.tsubstFast .inTruncSub))
                      (hTm Φ Γ sq1 sq2 (truncSqTy A0 C1)))).bind fun _ => .refl _
              | _ => exact .refl _
      | _ => exact .refl _
  | coeTrunc A1 r1 _ b1 =>
      cases u with
      | coeTrunc A2 _ _ b2 =>
          exact .ite ((convAnd_mono (hTy Φ.dshift Γ.dshiftFast A1 A2)
            (hTm Φ Γ b1 b2 (.trunc (A1.dsubst1Fast r1)))).bind fun _ => .refl _) (.refl _)
      | _ => exact .refl _
  | idRec A1 a01 C1 d1 e1 =>
      cases u with
      | idRec A2 a02 C2 d2 e2 =>
          refine (hNeut Φ Γ e1 e2).bind fun o => ?_
          cases o with
          | none => exact .refl _
          | some Te =>
              refine (whnfTy_mono hle S Φ Γ Te).bind fun Te' => ?_
              cases Te' with
              | id _ _ _ =>
                  exact (convAnd_mono (hTy Φ Γ A1 A2)
                    (convAnd_mono (hTm Φ Γ a01 a02 A1)
                      (convAnd_mono (hTy Φ (.snoc (.snoc Γ A1) (.id A1.tshiftFast a01.tshiftFast (.var 0))) C1 C2)
                        (hTm Φ Γ d1 d2 (C1.tsubst2Fast a01 (.reflId a01)))))).bind fun _ => .refl _
              | _ => exact .refl _
      | _ => exact .refl _
  | coeId A1 a01 a11 r1 _ b1 =>
      cases u with
      | coeId A2 a02 a12 _ _ b2 =>
          exact .ite ((convAnd_mono (hTy Φ.dshift Γ.dshiftFast A1 A2)
            (convAnd_mono (hTm Φ.dshift Γ.dshiftFast a01 a02 A1)
              (convAnd_mono (hTm Φ.dshift Γ.dshiftFast a11 a12 A1)
                (hTm Φ Γ b1 b2 (.id (A1.dsubst1Fast r1) (a01.dsubst1Fast r1) (a11.dsubst1Fast r1)))))).bind fun _ => .refl _) (.refl _)
      | _ => exact .refl _
  | com A1 r1 _ φ1 t1 b1 =>
      cases u with
      | com A2 _ _ _ t2 b2 =>
          exact .ite ((convAnd_mono (hTy Φ.dshift Γ.dshiftFast A1 A2)
            (convAnd_mono (hTm (φ1.dshift :: Φ.dshift) Γ.dshiftFast t1 t2 A1)
              (hTm Φ Γ b1 b2 (A1.dsubst1Fast r1)))).bind fun _ => .refl _) (.refl _)
      | _ => exact .refl _
  | fhcom A1 _ _ φ1 t1 b1 =>
      cases u with
      | fhcom A2 _ _ _ t2 b2 =>
          exact .ite ((convAnd_mono (hTy Φ Γ A1 A2)
            (convAnd_mono (hTm (φ1.dshift :: Φ.dshift) Γ.dshiftFast t1 t2 A1.dshiftFast)
              (hTm Φ Γ b1 b2 A1))).bind fun _ => .refl _) (.refl _)
      | _ => exact .refl _
  | unglue _ _ _ g1 =>
      cases u with
      | unglue _ _ _ g2 =>
          exact .ite ((hNeut Φ Γ g1 g2).bind fun _ => .refl _) (.refl _)
      | _ => exact .refl _
  | tt | true | false | zero | natLit _ | succ _ | inl _ | inr _ | lam _ _ | pair _ _ | plam _
  | abort | split _ _ _ _ | ann _ _
  | cEmpty _ | cUnit _ | cBool _ | cNat _ | cU _ _
  | cSum _ _ | cPi _ _ | cSigma _ _ | cPathP _ _ _ | cGlue _ _ _ _ | lift _ | glueTm _ _ _ _ _ _
  | nil | cons _ _ | cList _ | base | loop _ | cS1 _
  | north | south | merid _ _ | cSusp _ | inTrunc _ | squash _ _ _ | cTrunc _
  | idIn _ _ | cId _ _ _ => exact .refl _

private theorem convTmLazy_mono {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig)
    {ctm₁ ctm₂ : ConvTmFn} {cneut₁ cneut₂ : ConvNeutFn}
    (hTm : ∀ {d n} Φ Γ (t u : Tm d n) (A : Ty d n), OutcomeLe (ctm₁ Φ Γ t u A) (ctm₂ Φ Γ t u A))
    (hNeut : ∀ {d n} Φ Γ (t u : Tm d n), OutcomeLe (cneut₁ Φ Γ t u) (cneut₂ Φ Γ t u))
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) :
    OutcomeLe (convTmLazy f₁ S ctm₁ cneut₁ Φ Γ t u A) (convTmLazy f₂ S ctm₂ cneut₂ Φ Γ t u A) := by
  simp only [convTmLazy]
  refine (whnfTm_mono hle false S Φ Γ t).bind fun t1 => ?_
  refine (whnfTm_mono hle false S Φ Γ u).bind fun u1 => ?_
  refine .ite (.refl _) ?_
  refine (whnfTm_mono hle true S Φ Γ t1).bind fun t2 => ?_
  refine (whnfTm_mono hle true S Φ Γ u1).bind fun u2 => ?_
  exact convTmCanon_mono hle S hTm hNeut Φ Γ t2 u2 _

/-- The literal hook is fuel-monotone: `evalNatLit` is (`evalNatLit_mono`), so is the lazy path,
    and the guard is syntactic (`M10.0n`). -/
private theorem convNatLit_mono {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) {k₁ k₂ : Unit → CheckOutcome Bool}
    (hk : OutcomeLe (k₁ ()) (k₂ ())) :
    OutcomeLe (convNatLit f₁ S Φ Γ t u k₁) (convNatLit f₂ S Φ Γ t u k₂) := by
  simp only [convNatLit]
  refine .ite ?_ hk
  refine (evalNatLit_mono hle S Φ Γ t).bind fun
    | some _ => ?_
    | none => hk
  refine (evalNatLit_mono hle S Φ Γ u).bind fun
    | some _ => .refl _
    | none => hk

private theorem convAll_mono (S : Sig) :
    ∀ (f₁ : Nat) {f₂ : Nat}, f₁ ≤ f₂ →
      (∀ (tryFast : Bool) {d n} Φ Γ (A B : Ty d n),
        OutcomeLe (convTyWith tryFast f₁ S Φ Γ A B) (convTyWith tryFast f₂ S Φ Γ A B)) ∧
      (∀ (tryFast : Bool) {d n} Φ Γ (t u : Tm d n) (A : Ty d n),
        OutcomeLe (convTmWith tryFast f₁ S Φ Γ t u A) (convTmWith tryFast f₂ S Φ Γ t u A)) ∧
      (∀ (tryFast : Bool) {d n} Φ Γ (t u : Tm d n),
        OutcomeLe (convNeutWith tryFast f₁ S Φ Γ t u) (convNeutWith tryFast f₂ S Φ Γ t u))
  | 0, _, _ =>
      ⟨fun _ {_ _} _ _ _ _ => by simp only [convTyWith, OutcomeLe],
       fun _ {_ _} _ _ _ _ _ => by simp only [convTmWith, OutcomeLe],
       fun _ {_ _} _ _ _ _ => by simp only [convNeutWith, OutcomeLe]⟩
  | f₁ + 1, 0, hle => absurd hle (Nat.not_succ_le_zero _)
  | f₁ + 1, f₂ + 1, hle => by
      have hle' : f₁ ≤ f₂ := Nat.le_of_succ_le_succ hle
      have ⟨ihTy, ihTm, ihNeut⟩ := convAll_mono S f₁ hle'
      refine ⟨?_, ?_, ?_⟩
      · intro tryFast d n Φ Γ A B
        simp only [convTyWith, convTyStep]
        refine .ite (.refl _) (.ite (convTyDirect_mono tryFast hle' S (ihTy tryFast) (ihTy false) (ihTm tryFast) (ihTm false) (ihNeut tryFast) (ihNeut false) Φ Γ A B) ?_)
        refine convBranches_mono (fun C => ?_) _
        cases cofSolve DSub.id C with
        | none => exact .refl _
        | some θ =>
            exact ihTy tryFast [] (Γ.dsubstFast (.fn θ)) (A.dsubstFast (.fn θ)) (B.dsubstFast (.fn θ))
      · intro tryFast d n Φ Γ t u A
        simp only [convTmWith, convTmStep]
        refine .ite (.refl _) (.ite ?_ ?_)
        · have hCore : ∀ (tf : Bool) (t0 u0 : Tm d n),
              OutcomeLe (convTmDirectCore f₁ S (convTmWith tf f₁ S) (convNeutWith tf f₁ S) Φ Γ t0 u0 A)
                (convTmDirectCore f₂ S (convTmWith tf f₂ S) (convNeutWith tf f₂ S) Φ Γ t0 u0 A) := by
            intro tf t0 u0
            simp only [convTmDirectCore]
            refine (whnfTy_mono hle' S Φ Γ A).bind fun A' => ?_
            cases A' with
            | unit => exact .refl _
            | pi Dom Cod =>
                exact ihTm tf Φ (.snoc Γ Dom) (.app t0.tshiftFast (.var 0)) (.app u0.tshiftFast (.var 0)) Cod
            | sigma Dom Cod =>
                exact convAnd_mono (ihTm tf Φ Γ (.fst t0) (.fst u0) Dom)
                  (ihTm tf Φ Γ (.snd t0) (.snd u0) (Cod.tsubst1Fast (.fst t0)))
            | pathP Body _ _ =>
                exact ihTm tf Φ.dshift Γ.dshiftFast (.papp t0.dshiftFast (.var 0)) (.papp u0.dshiftFast (.var 0)) Body
            | glue φ T e B =>
                exact convAnd_mono (ihTm tf (φ :: Φ) Γ t0 u0 T)
                  (ihTm tf Φ Γ (.unglue φ e B t0) (.unglue φ e B u0) B)
            | nat =>
                exact convNatLit_mono hle' S Φ Γ t0 u0
                  (convTmLazy_mono hle' S (ihTm tf) (ihNeut tf) Φ Γ t0 u0 _)
            | empty | bool | sum _ _ | list _ | s1 | susp _ | trunc _ | id _ _ _ | u _ | el _ =>
                exact convTmLazy_mono hle' S (ihTm tf) (ihNeut tf) Φ Γ t0 u0 _
          simp only [convTmDirect]
          refine .ite (.refl _) (.ite ?_ ?_)
          · refine (convNeutBool_mono (ihNeut tryFast) Φ Γ _ _).bind fun okFast => ?_
            exact .ite (.refl _) (hCore false _ _)
          · cases unfoldConstHeadOnce S (stripLazyHead Φ t) with
            | none => exact hCore tryFast _ _
            | some p1 =>
                cases unfoldConstHeadOnce S (stripLazyHead Φ u) with
                | none => exact hCore tryFast _ _
                | some p2 =>
                    exact .ite (ihTm tryFast Φ Γ p1.2 _ A) (.ite (ihTm tryFast Φ Γ _ p2.2 A) (hCore tryFast _ _))
        · refine convBranches_mono (fun C => ?_) _
          cases cofSolve DSub.id C with
          | none => exact .refl _
          | some θ =>
              exact ihTm tryFast [] (Γ.dsubstFast (.fn θ)) (t.dsubstFast (.fn θ)) (u.dsubstFast (.fn θ)) (A.dsubstFast (.fn θ))
      · intro tryFast d n Φ Γ t u
        simp only [convNeutWith]
        exact convNeutStep_mono hle' S (ihTy tryFast) (ihTm tryFast) (ihNeut tryFast) Φ Γ t u

theorem convTy_mono {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n) :
    OutcomeLe (convTy f₁ S Φ Γ A B) (convTy f₂ S Φ Γ A B) :=
  (convAll_mono S f₁ hle).1 true Φ Γ A B

theorem convTm_mono {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) :
    OutcomeLe (convTm f₁ S Φ Γ t u A) (convTm f₂ S Φ Γ t u A) :=
  (convAll_mono S f₁ hle).2.1 true Φ Γ t u A

theorem convNeut_mono {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) :
    OutcomeLe (convNeut f₁ S Φ Γ t u) (convNeut f₂ S Φ Γ t u) :=
  (convAll_mono S f₁ hle).2.2 true Φ Γ t u

theorem convTy_mono_ok {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) {S : Sig} {d n : Nat}
    {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n} {b : Bool}
    (h : convTy f₁ S Φ Γ A B = .ok b) : convTy f₂ S Φ Γ A B = .ok b :=
  (convTy_mono hle S Φ Γ A B).ok_eq h

theorem convTm_mono_ok {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) {S : Sig} {d n : Nat}
    {Φ : FaceCtx d} {Γ : Ctx d n} {t u : Tm d n} {A : Ty d n} {b : Bool}
    (h : convTm f₁ S Φ Γ t u A = .ok b) : convTm f₂ S Φ Γ t u A = .ok b :=
  (convTm_mono hle S Φ Γ t u A).ok_eq h

theorem convNeut_mono_ok {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) {S : Sig} {d n : Nat}
    {Φ : FaceCtx d} {Γ : Ctx d n} {t u : Tm d n} {res : Option (Ty d n)}
    (h : convNeut f₁ S Φ Γ t u = .ok res) : convNeut f₂ S Φ Γ t u = .ok res :=
  (convNeut_mono hle S Φ Γ t u).ok_eq h

end Feijoa.Kernel
