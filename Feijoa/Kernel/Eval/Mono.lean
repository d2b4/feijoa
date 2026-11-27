import Feijoa.Kernel.Eval.Base

namespace Feijoa.Kernel

open Feijoa.Syntax
open Feijoa.Rules

/-! ## 4. Fuel Monotonicity (`whnfTy_mono`, `whnfTm_mono`) -/

private theorem decodeIfF3Ty_mono {d n : Nat} {w₁ w₂ : Ty d n → CheckOutcome (Ty d n)}
    (hw : ∀ A, OutcomeLe (w₁ A) (w₂ A)) (A : Ty d n) :
    OutcomeLe (decodeIfF3Ty w₁ A) (decodeIfF3Ty w₂ A) := by
  cases A with
  | el a => exact hw (.el a)
  | glue φ T e B => exact hw (.glue φ T e B)
  | _ => exact .refl _

theorem synthNeutralTyWith_mono {d n : Nat} {w₁ w₂ : Ty d n → CheckOutcome (Ty d n)}
    (hw : ∀ A, OutcomeLe (w₁ A) (w₂ A)) (S : Sig) (Γ : Ctx d n) :
    ∀ (t : Tm d n), OutcomeLe (synthNeutralTyWith w₁ S Γ t) (synthNeutralTyWith w₂ S Γ t)
  | .app f _ =>
      (synthNeutralTyWith_mono hw S Γ f).bind fun
        | none => .refl _
        | some Tf => (decodeIfF3Ty_mono hw Tf).bind fun _ => .refl _
  | .fst p =>
      (synthNeutralTyWith_mono hw S Γ p).bind fun
        | none => .refl _
        | some Tp => (decodeIfF3Ty_mono hw Tp).bind fun _ => .refl _
  | .snd p =>
      (synthNeutralTyWith_mono hw S Γ p).bind fun
        | none => .refl _
        | some Tp => (decodeIfF3Ty_mono hw Tp).bind fun _ => .refl _
  | .papp p _ =>
      (synthNeutralTyWith_mono hw S Γ p).bind fun
        | none => .refl _
        | some Tp => (decodeIfF3Ty_mono hw Tp).bind fun _ => .refl _
  | .idRec _ _ _ _ e =>
      (synthNeutralTyWith_mono hw S Γ e).bind fun
        | none => .refl _
        | some Te => (decodeIfF3Ty_mono hw Te).bind fun _ => .refl _
  | .var _ | .const _ _ | .emptyRec _ _ | .boolRec _ _ _ _ | .natRec _ _ _ _
  | .sumRec _ _ _ _ | .listRec _ _ _ _ | .s1Rec _ _ _ _ | .suspRec _ _ _ _ _ | .coeSusp _ _ _ _
  | .truncRec _ _ _ _ | .coeTrunc _ _ _ _ | .coeId _ _ _ _ _ _
  | .com _ _ _ _ _ _ | .fhcom _ _ _ _ _ _ | .ann _ _
  | .cEmpty _ | .cUnit _ | .cBool _ | .cNat _ | .cS1 _ | .cU _ _
  | .glueTm _ _ _ _ _ _ | .unglue _ _ _ _
  | .tt | .true | .false | .zero | .natLit _ | .succ _ | .inl _ | .inr _
  | .lam _ _ | .pair _ _ | .plam _ | .abort | .split _ _ _ _
  | .cSum _ _ | .cPi _ _ | .cSigma _ _ | .cPathP _ _ _ | .cGlue _ _ _ _ | .lift _
  | .nil | .cons _ _ | .cList _ | .base | .loop _
  | .north | .south | .merid _ _ | .cSusp _
  | .inTrunc _ | .squash _ _ _ | .cTrunc _ | .idIn _ _ | .cId _ _ _ => .refl _

theorem whnf_mono (S : Sig) :
    ∀ (f₁ : Nat) {f₂ : Nat}, f₁ ≤ f₂ →
      (∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A : Ty d n),
        OutcomeLe (whnfTy f₁ S Φ Γ A) (whnfTy f₂ S Φ Γ A)) ∧
      (∀ (u : Bool) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n),
        OutcomeLe (whnfTm f₁ u S Φ Γ t) (whnfTm f₂ u S Φ Γ t))
  | 0, _, _ => ⟨fun {_ _} _ _ _ => trivial, fun _ {_ _} _ _ _ => trivial⟩
  | f₁ + 1, 0, hle => absurd hle (Nat.not_succ_le_zero _)
  | f₁ + 1, f₂ + 1, hle => by
      have ⟨ihTy, ihTm⟩ := whnf_mono S f₁ (Nat.le_of_succ_le_succ hle)
      refine ⟨?_, ?_⟩
      · intro d n Φ Γ A
        cases A with
        | el a =>
            simp only [whnfTy]
            refine (ihTm true Φ Γ a).bind fun a' => ?_
            cases a' <;> first | exact .refl _ | exact ihTy Φ Γ _
        | glue φ T e B =>
            simp only [whnfTy]
            exact .ite (ihTy Φ Γ T) (.refl _)
        | empty | unit | bool | nat | sum _ _ | pi _ _ | sigma _ _
        | pathP _ _ _ | u _ | list _ | s1 | susp _ | trunc _ | id _ _ _ => exact .refl _
      · intro u d n Φ Γ t
        cases t with
        | const c ls =>
            simp only [whnfTm]
            refine .ite ?_ (.refl _)
            cases S.lookup c with
            | none => exact .refl _
            | some dcl =>
                cases dcl with
                | mk ty kind up =>
                    cases kind with
                    | defDecl body => exact .ite (ihTm true Φ Γ _) (.refl _)
                    | opaqueDecl _ => exact .refl _
                    | axiomDecl => exact .refl _
        | ann e _ =>
            simp only [whnfTm]; exact ihTm u Φ Γ e
        | app f arg =>
            simp only [whnfTm]
            refine (ihTm true Φ Γ f).bind fun f' => ?_
            cases f' <;> first | exact .refl _ | exact ihTm u Φ Γ _
        | fst p =>
            simp only [whnfTm]
            refine (ihTm true Φ Γ p).bind fun p' => ?_
            cases p' <;> first | exact .refl _ | exact ihTm u Φ Γ _
        | snd p =>
            simp only [whnfTm]
            refine (ihTm true Φ Γ p).bind fun p' => ?_
            cases p' <;> first | exact .refl _ | exact ihTm u Φ Γ _
        | papp p r =>
            simp only [whnfTm]
            refine (ihTm true Φ Γ p).bind fun p' => ?_
            have hfb : ∀ q : Tm d n,
                OutcomeLe
                  (if entailsDec d Φ (.ceq r .zero) then
                    (synthNeutralTyWith (whnfTy f₁ S Φ Γ) S Γ q).bind fun
                      | some Tp =>
                          (decodeIfF3Ty (whnfTy f₁ S Φ Γ) Tp).bind fun
                            | .pathP _ a0 _ => whnfTm f₁ u S Φ Γ a0
                            | _ => .ok (.papp q r)
                      | none => .ok (.papp q r)
                   else if entailsDec d Φ (.ceq r .one) then
                    (synthNeutralTyWith (whnfTy f₁ S Φ Γ) S Γ q).bind fun
                      | some Tp =>
                          (decodeIfF3Ty (whnfTy f₁ S Φ Γ) Tp).bind fun
                            | .pathP _ _ a1 => whnfTm f₁ u S Φ Γ a1
                            | _ => .ok (.papp q r)
                      | none => .ok (.papp q r)
                   else .ok (.papp q r))
                  (if entailsDec d Φ (.ceq r .zero) then
                    (synthNeutralTyWith (whnfTy f₂ S Φ Γ) S Γ q).bind fun
                      | some Tp =>
                          (decodeIfF3Ty (whnfTy f₂ S Φ Γ) Tp).bind fun
                            | .pathP _ a0 _ => whnfTm f₂ u S Φ Γ a0
                            | _ => .ok (.papp q r)
                      | none => .ok (.papp q r)
                   else if entailsDec d Φ (.ceq r .one) then
                    (synthNeutralTyWith (whnfTy f₂ S Φ Γ) S Γ q).bind fun
                      | some Tp =>
                          (decodeIfF3Ty (whnfTy f₂ S Φ Γ) Tp).bind fun
                            | .pathP _ _ a1 => whnfTm f₂ u S Φ Γ a1
                            | _ => .ok (.papp q r)
                      | none => .ok (.papp q r)
                   else .ok (.papp q r)) := by
              intro q
              refine .ite ?_ (.ite ?_ (.refl _))
              · refine (synthNeutralTyWith_mono (ihTy Φ Γ) S Γ q).bind fun o => ?_
                cases o with
                | none => exact .refl _
                | some Tp =>
                    refine (decodeIfF3Ty_mono (ihTy Φ Γ) Tp).bind fun Tp' => ?_
                    cases Tp' <;> first | exact .refl _ | exact ihTm u Φ Γ _
              · refine (synthNeutralTyWith_mono (ihTy Φ Γ) S Γ q).bind fun o => ?_
                cases o with
                | none => exact .refl _
                | some Tp =>
                    refine (decodeIfF3Ty_mono (ihTy Φ Γ) Tp).bind fun Tp' => ?_
                    cases Tp' <;> first | exact .refl _ | exact ihTm u Φ Γ _
            cases p' with
            | plam body => exact ihTm u Φ Γ _
            | _ => exact hfb _
        | emptyRec C s =>
            simp only [whnfTm]
            exact (ihTm true Φ Γ s).bind fun _ => .refl _
        | boolRec C s u0 u1 =>
            simp only [whnfTm]
            refine (ihTm true Φ Γ s).bind fun s' => ?_
            cases s' <;> first | exact .refl _ | exact ihTm u Φ Γ _
        | natRec C z step s =>
            simp only [whnfTm]
            refine (ihTm true Φ Γ s).bind fun s' => ?_
            generalize natCanon s' = s''
            cases s'' <;> first | exact .refl _ | exact ihTm u Φ Γ _
        | sumRec C u0 v0 s =>
            simp only [whnfTm]
            refine (ihTm true Φ Γ s).bind fun s' => ?_
            cases s' <;> first | exact .refl _ | exact ihTm u Φ Γ _
        | listRec C z c xs =>
            simp only [whnfTm]
            refine (ihTm true Φ Γ xs).bind fun xs' => ?_
            cases xs' <;> first | exact .refl _ | exact ihTm u Φ Γ _
        | loop r =>
            simp only [whnfTm]; exact .refl _
        | s1Rec C b l x =>
            simp only [whnfTm]
            refine (ihTm true Φ Γ x).bind fun x' => ?_
            cases x' with
            | base => exact ihTm u Φ Γ b
            | loop r => exact ihTm u Φ Γ (l.dsubst1Fast r)
            | fhcom A r r' φ u0 a =>
                cases A <;> first | exact .refl _ | exact ihTm u Φ Γ _
            | _ => exact .refl _
        | merid a r =>
            simp only [whnfTm]; exact .refl _
        | suspRec C nTerm sTerm m x =>
            simp only [whnfTm]
            refine (ihTm true Φ Γ x).bind fun x' => ?_
            cases x' with
            | north => exact ihTm u Φ Γ nTerm
            | south => exact ihTm u Φ Γ sTerm
            | merid a r => exact ihTm u Φ Γ ((m.dsubst1Fast r).tsubst1Fast a)
            | fhcom A r r' φ u0 a =>
                cases A <;> first | exact .refl _ | exact ihTm u Φ Γ _
            | _ => exact .refl _
        | coeSusp A r r' b =>
            simp only [whnfTm]
            refine .ite (ihTm u Φ Γ b) ?_
            refine (ihTm true Φ Γ b).bind fun b' => ?_
            cases b' with
            | merid a s => exact ihTm u Φ Γ _
            | fhcom A0 s s' ψ v c =>
                cases A0 <;> first | exact .refl _ | exact ihTm u Φ Γ _
            | _ => exact .refl _
        | squash x y r =>
            simp only [whnfTm]
            exact .ite (ihTm u Φ Γ x) (.ite (ihTm u Φ Γ y) (.refl _))
        | truncRec C f sq x =>
            simp only [whnfTm]
            refine (ihTm true Φ Γ x).bind fun x' => ?_
            cases x' with
            | inTrunc a => exact ihTm u Φ Γ (f.tsubst1Fast a)
            | squash x0 y0 r => exact ihTm u Φ Γ (truncRecSquashReduct C f sq x0 y0 r)
            | fhcom A r r' φ u0 a =>
                cases A <;> first | exact .refl _ | exact ihTm u Φ Γ _
            | _ => exact .refl _
        | coeTrunc A r r' b =>
            simp only [whnfTm]
            refine .ite (ihTm u Φ Γ b) ?_
            refine (ihTm true Φ Γ b).bind fun b' => ?_
            cases b' with
            | squash x y s => exact ihTm u Φ Γ _
            | fhcom A0 s s' ψ v c =>
                cases A0 <;> first | exact .refl _ | exact ihTm u Φ Γ _
            | _ => exact .refl _
        | idRec A a0 C dTerm e =>
            simp only [whnfTm]
            refine (ihTm true Φ Γ e).bind fun e' => ?_
            cases e' with
            | idIn φ p => exact .ite (ihTm u Φ Γ dTerm) (ihTm u Φ Γ _)
            | fhcom A0 r r' φ u0 a =>
                cases A0 <;> first | exact .refl _ | exact ihTm u Φ Γ _
            | _ => exact .refl _
        | coeId A a0 a1 r r' b =>
            simp only [whnfTm]
            refine .ite (ihTm u Φ Γ b) ?_
            refine (ihTm true Φ Γ b).bind fun b' => ?_
            cases b' with
            | idIn φ p => exact ihTm u Φ Γ _
            | fhcom A0 s s' ψ v c =>
                cases A0 <;> first | exact .refl _ | exact ihTm u Φ Γ _
            | _ => exact .refl _
        | split φ t1 ψ t2 =>
            simp only [whnfTm]
            exact .ite (ihTm u Φ Γ t1) (.ite (ihTm u Φ Γ t2) (.refl _))
        | com A r r' φ t1 b =>
            simp only [whnfTm]
            refine .ite (ihTm u Φ Γ b) (.ite (ihTm u Φ Γ (t1.dsubst1Fast r')) ?_)
            refine (ihTy Φ.dshift Γ.dshiftFast A).bind fun A' => ?_
            cases A' with
            | unit | el _ => exact .refl _
            | empty | bool | nat | s1 | susp _ | trunc _ | id _ _ _ | pi _ _ | sigma _ _ | pathP _ _ _
            | u _ | glue _ _ _ _ => exact ihTm u Φ Γ _
            | sum A0 B0 =>
                have hfb : OutcomeLe
                    (match tyDown0 (.sum A0 B0) with
                     | some (.sum A1 B1) => whnfTm f₁ u S Φ Γ (.fhcom (.sum A1 B1) r r' φ t1 b)
                     | _ => .ok (.com (.sum A0 B0) r r' φ t1 b))
                    (match tyDown0 (.sum A0 B0) with
                     | some (.sum A1 B1) => whnfTm f₂ u S Φ Γ (.fhcom (.sum A1 B1) r r' φ t1 b)
                     | _ => .ok (.com (.sum A0 B0) r r' φ t1 b)) := by
                  cases tyDown0 (.sum A0 B0) with
                  | none => exact .refl _
                  | some T' => cases T' <;> first | exact .refl _ | exact ihTm u Φ Γ _
                refine (ihTm true Φ Γ b).bind fun b' => ?_
                cases b' with
                | inl b0 =>
                    refine .ite (ihTm u Φ Γ _) ?_
                    refine (ihTm true (φ.dshift :: Φ.dshift) Γ.dshiftFast t1).bind fun u' => ?_
                    cases u' with
                    | inl u0 => exact ihTm u Φ Γ _
                    | _ => exact hfb
                | inr b0 =>
                    refine .ite (ihTm u Φ Γ _) ?_
                    refine (ihTm true (φ.dshift :: Φ.dshift) Γ.dshiftFast t1).bind fun u' => ?_
                    cases u' with
                    | inr u0 => exact ihTm u Φ Γ _
                    | _ => exact hfb
                | _ => exact hfb
            | list A0 =>
                have hfb : OutcomeLe
                    (match tyDown0 (.list A0) with
                     | some (.list A1) => whnfTm f₁ u S Φ Γ (.fhcom (.list A1) r r' φ t1 b)
                     | _ => .ok (.com (.list A0) r r' φ t1 b))
                    (match tyDown0 (.list A0) with
                     | some (.list A1) => whnfTm f₂ u S Φ Γ (.fhcom (.list A1) r r' φ t1 b)
                     | _ => .ok (.com (.list A0) r r' φ t1 b)) := by
                  cases tyDown0 (.list A0) with
                  | none => exact .refl _
                  | some T' => cases T' <;> first | exact .refl _ | exact ihTm u Φ Γ _
                refine (ihTm true Φ Γ b).bind fun b' => ?_
                cases b' with
                | nil =>
                    refine .ite (.refl _) ?_
                    refine (ihTm true (φ.dshift :: Φ.dshift) Γ.dshiftFast t1).bind fun u' => ?_
                    cases u' with
                    | nil => exact .refl _
                    | _ => exact hfb
                | cons bh bt =>
                    refine .ite (ihTm u Φ Γ _) ?_
                    refine (ihTm true (φ.dshift :: Φ.dshift) Γ.dshiftFast t1).bind fun u' => ?_
                    cases u' with
                    | cons uh ut => exact ihTm u Φ Γ _
                    | _ => exact hfb
                | _ => exact hfb
        | fhcom A r r' φ t1 b =>
            simp only [whnfTm]
            refine .ite (ihTm u Φ Γ b) (.ite (ihTm u Φ Γ (t1.dsubst1Fast r')) ?_)
            cases A with
            | bool =>
                refine (ihTm true Φ Γ b).bind fun b' => ?_
                cases b' with
                | true | false =>
                    refine .ite (.refl _) ?_
                    refine (ihTm true (φ.dshift :: Φ.dshift) Γ.dshiftFast t1).bind fun u' => ?_
                    cases u' <;> exact .refl _
                | _ => exact .refl _
            | nat =>
                refine (ihTm true Φ Γ b).bind fun b' => ?_
                refine .ite (.refl _) ?_
                generalize natCanon b' = b''
                cases b'' with
                | zero =>
                    refine .ite (.refl _) ?_
                    refine (ihTm true (φ.dshift :: Φ.dshift) Γ.dshiftFast t1).bind fun u' => ?_
                    generalize natCanon u' = u''
                    cases u'' <;> exact .refl _
                | succ b0 =>
                    refine .ite (ihTm u Φ Γ _) ?_
                    refine (ihTm true (φ.dshift :: Φ.dshift) Γ.dshiftFast t1).bind fun u' => ?_
                    generalize natCanon u' = u''
                    cases u'' <;> first | exact .refl _ | exact ihTm u Φ Γ _
                | _ => exact .refl _
            | sum A0 B0 =>
                refine (ihTm true Φ Γ b).bind fun b' => ?_
                cases b' with
                | inl b0 =>
                    refine .ite (ihTm u Φ Γ _) ?_
                    refine (ihTm true (φ.dshift :: Φ.dshift) Γ.dshiftFast t1).bind fun u' => ?_
                    cases u' <;> first | exact .refl _ | exact ihTm u Φ Γ _
                | inr b0 =>
                    refine .ite (ihTm u Φ Γ _) ?_
                    refine (ihTm true (φ.dshift :: Φ.dshift) Γ.dshiftFast t1).bind fun u' => ?_
                    cases u' <;> first | exact .refl _ | exact ihTm u Φ Γ _
                | _ => exact .refl _
            | list A0 =>
                refine (ihTm true Φ Γ b).bind fun b' => ?_
                cases b' with
                | nil =>
                    refine .ite (.refl _) ?_
                    refine (ihTm true (φ.dshift :: Φ.dshift) Γ.dshiftFast t1).bind fun u' => ?_
                    cases u' <;> exact .refl _
                | cons bh bt =>
                    refine .ite (ihTm u Φ Γ _) ?_
                    refine (ihTm true (φ.dshift :: Φ.dshift) Γ.dshiftFast t1).bind fun u' => ?_
                    cases u' <;> first | exact .refl _ | exact ihTm u Φ Γ _
                | _ => exact .refl _
            | _ => exact .refl _
        | cGlue φ t1 e b =>
            simp only [whnfTm]
            exact .ite (ihTm u Φ Γ t1) (.refl _)
        | glueTm φ U e B t1 a =>
            simp only [whnfTm]
            exact .ite (ihTm u Φ Γ t1) (.refl _)
        | unglue φ e B g =>
            simp only [whnfTm]
            refine .ite (ihTm u Φ Γ _) ?_
            refine (ihTm true Φ Γ g).bind fun g' => ?_
            cases g' with
            | glueTm _ _ _ _ _ a' => exact .ite (ihTm u Φ Γ a') (.refl _)
            | _ => exact .refl _
        | lift a =>
            simp only [whnfTm]
            refine (ihTm true Φ Γ a).bind fun a' => ?_
            cases a' with
            | cGlue _ _ _ _ => exact ihTm u Φ Γ _
            | _ => exact .refl _
        | var _ | tt | true | false | zero | natLit _ | succ _ | inl _ | inr _
        | lam _ _ | pair _ _ | plam _ | abort
        | cEmpty _ | cUnit _ | cBool _ | cNat _ | cU _ _
        | cSum _ _ | cPi _ _ | cSigma _ _ | cPathP _ _ _
        | nil | cons _ _ | cList _ | base | cS1 _
        | north | south | cSusp _ | inTrunc _ | cTrunc _ | idIn _ _ | cId _ _ _ => exact .refl _

theorem whnfTy_mono {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (A : Ty d n) :
    OutcomeLe (whnfTy f₁ S Φ Γ A) (whnfTy f₂ S Φ Γ A) :=
  (whnf_mono S f₁ hle).1 Φ Γ A

theorem whnfTm_mono {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (u : Bool) (S : Sig) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n) :
    OutcomeLe (whnfTm f₁ u S Φ Γ t) (whnfTm f₂ u S Φ Γ t) :=
  (whnf_mono S f₁ hle).2 u Φ Γ t

theorem whnfTy_mono_ok {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) {S : Sig} {d n : Nat}
    {Φ : FaceCtx d} {Γ : Ctx d n} {A A' : Ty d n}
    (h : whnfTy f₁ S Φ Γ A = .ok A') : whnfTy f₂ S Φ Γ A = .ok A' :=
  (whnfTy_mono hle S Φ Γ A).ok_eq h

theorem whnfTm_mono_ok {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) {u : Bool} {S : Sig} {d n : Nat}
    {Φ : FaceCtx d} {Γ : Ctx d n} {t t' : Tm d n}
    (h : whnfTm f₁ u S Φ Γ t = .ok t') : whnfTm f₂ u S Φ Γ t = .ok t' :=
  (whnfTm_mono hle u S Φ Γ t).ok_eq h

end Feijoa.Kernel
