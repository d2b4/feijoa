import Feijoa.Kernel.Conv.Core
import Feijoa.Kernel.Eval.LitWay

namespace Feijoa.Kernel

open Feijoa.Syntax
open Feijoa.Rules


/-! ## Fuel Monotonicity & Fast Syntactic Reflexivity -/

theorem convTy_refl [GlueCmp] (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (A : Ty d n) : convTy (fuel + 1) S Φ Γ A A = .ok true := by
  simp [convTy, convTyWith, convTyStep]

theorem convTm_refl [GlueCmp] (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (t : Tm d n) (A : Ty d n) : convTm (fuel + 1) S Φ Γ t t A = .ok true := by
  simp [convTm, convTmWith, convTmStep]

-- The ways of evaluating on the two sides.
variable {w₁ w₂ : GlueCmp} [hw : GlueCmp.Le w₁ w₂]

/-- Predicate characterizing terms whose head is unaffected by `stripLazyHead`. -/
def noLazyHead {d n : Nat} : Tm d n → Bool
  | .ann _ _ | .com _ _ _ _ _ _ | .fhcom _ _ _ _ _ _ | .app _ _ | .fst _ | .snd _ | .papp _ _ => false
  | _ => true

private theorem noLazyHead_dsubst {d' d n : Nat} (θ : DSub d' d) :
    ∀ {t : Tm d n}, noLazyHead t = true → noLazyHead (t.dsubst θ) = true
  | .ann _ _, h | .com _ _ _ _ _ _, h | .fhcom _ _ _ _ _ _, h => by cases h
  | .unOp op _, h => by cases op <;> first | rfl | cases h
  | .binOp op _ _, h => by cases op <;> first | rfl | cases h
  | .dim1 op _ _, h => by cases op <;> first | rfl | cases h
  | .leaf _, _ | .var _, _ | .const _ _, _ | .emptyRec _ _, _ | .boolRec _ _ _ _, _
  | .natRec _ _ _ _, _ | .sumRec _ _ _ _, _ | .lam _ _, _ | .plam _, _
  | .split _ _ _ _, _ | .cBinder _ _ _, _ | .triDim1 _ _ _ _ _, _ | .coeHit _ _ _ _, _
  | .cPathP _ _ _, _ | .cGlue _ _ _ _, _ | .glueTm _ _ _ _ _ _, _ | .unglue _ _ _ _, _
  | .listRec _ _ _ _, _ | .loop _, _ | .s1Rec _ _ _ _, _ | .squash _ _ _, _ | .truncRec _ _ _ _, _ | .idIn _ _, _ | .idRec _ _ _ _ _, _
  | .cId _ _ _, _ | .quotTrunc _ _ _ _ _ _, _
  | .quotRec _ _ _ _ _, _ | .cQuot _ _, _
  | .pushoutRec _ _ _ _ _, _ | .cPushout _ _ _ _ _, _ => rfl

private theorem stripLazyHead_eq_self {d n : Nat} (Φ : FaceCtx d) :
    ∀ {t : Tm d n}, noLazyHead t = true → stripLazyHead Φ t = t
  | .ann _ _, h | .com _ _ _ _ _ _, h | .fhcom _ _ _ _ _ _, h => by cases h
  | .unOp op _, h => by cases op <;> first | rfl | cases h
  | .binOp op _ _, h => by cases op <;> first | rfl | cases h
  | .dim1 op _ _, h => by cases op <;> first | rfl | cases h
  | .leaf _, _ | .var _, _ | .const _ _, _ | .emptyRec _ _, _ | .boolRec _ _ _ _, _
  | .natRec _ _ _ _, _ | .sumRec _ _ _ _, _ | .lam _ _, _ | .plam _, _
  | .split _ _ _ _, _ | .cBinder _ _ _, _ | .triDim1 _ _ _ _ _, _ | .coeHit _ _ _ _, _
  | .cPathP _ _ _, _ | .cGlue _ _ _ _, _ | .glueTm _ _ _ _ _ _, _ | .unglue _ _ _ _, _
  | .listRec _ _ _ _, _ | .loop _, _ | .s1Rec _ _ _ _, _ | .squash _ _ _, _ | .truncRec _ _ _ _, _ | .idIn _ _, _ | .idRec _ _ _ _ _, _
  | .cId _ _ _, _ | .quotTrunc _ _ _ _ _ _, _
  | .quotRec _ _ _ _ _, _ | .cQuot _ _, _
  | .pushoutRec _ _ _ _ _, _ | .cPushout _ _ _ _ _, _ => rfl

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
  · simp only [List.isEmpty, Bool.false_eq_true, ↓reduceIte]
    rfl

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
    · refine convBranches_ok_true (fun θ => ?_) _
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

private theorem inferCodeLvlExactStep_le {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig)
    {rec₁ rec₂ : {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → CheckOutcome (Option Lvl)}
    (hrec : ∀ {d n} Φ Γ (t : Tm d n), OutcomeLe (rec₁ Φ Γ t) (rec₂ Φ Γ t)) :
    ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n),
      OutcomeLe (inferCodeLvlExactStep (cmp := w₁) f₁ S rec₁ Φ Γ t) (inferCodeLvlExactStep (cmp := w₂) f₂ S rec₂ Φ Γ t)
  | _, _, _, _, .cEmpty _ | _, _, _, _, .cUnit _ | _, _, _, _, .cBool _
  | _, _, _, _, .cNat _ | _, _, _, _, .cU _ _ | _, _, _, _, .cS1 _
  | _, _, _, _, .cPi _ _ | _, _, _, _, .cSigma _ _ | _, _, _, _, .cQuot _ _ => .refl _
  | _, _, Φ, Γ, .cSum a b =>
      (inferCodeLvlExactStep_le hle S hrec Φ Γ a).bind fun
        | none => .refl _
        | some _ => (inferCodeLvlExactStep_le hle S hrec Φ Γ b).bind fun _ => .refl _
  | _, _, Φ, Γ, .cPathP a _ _ => inferCodeLvlExactStep_le hle S hrec Φ.dshiftFast Γ.dshiftFast a
  | _, _, Φ, Γ, .cGlue _ _ _ b => inferCodeLvlExactStep_le hle S hrec Φ Γ b
  | _, _, Φ, Γ, .lift a => (inferCodeLvlExactStep_le hle S hrec Φ Γ a).map _
  | _, _, Φ, Γ, .cList a | _, _, Φ, Γ, .cTrunc a
  | _, _, Φ, Γ, .cId a _ _ =>
      inferCodeLvlExactStep_le hle S hrec Φ Γ a
  | _, _, Φ, Γ, .cPushout a b c _ _ =>
      (inferCodeLvlExactStep_le hle S hrec Φ Γ a).bind fun
        | none => .refl _
        | some _ => (inferCodeLvlExactStep_le hle S hrec Φ Γ b).bind fun
            | none => .refl _
            | some _ => (inferCodeLvlExactStep_le hle S hrec Φ Γ c).bind fun _ => .refl _
  | _, _, Φ, Γ, .app f u => by
      have hfallback :
          OutcomeLe
            ((synthNeutralTyWith (whnfTy (cmp := w₁) f₁ S Φ Γ) S Γ (.app f u)).bind fun
              | some T => (whnfTy (cmp := w₁) f₁ S Φ Γ T).bind fun
                  | .u l => .ok (some l)
                  | _ => rec₁ Φ Γ (.app f u)
              | none => rec₁ Φ Γ (.app f u))
            ((synthNeutralTyWith (whnfTy (cmp := w₂) f₂ S Φ Γ) S Γ (.app f u)).bind fun
              | some T => (whnfTy (cmp := w₂) f₂ S Φ Γ T).bind fun
                  | .u l => .ok (some l)
                  | _ => rec₂ Φ Γ (.app f u)
              | none => rec₂ Φ Γ (.app f u)) :=
        (synthNeutralTyWith_mono (fun A => whnfTy_le (c₁ := w₁) (c₂ := w₂) hle S Φ Γ A) S Γ _).bind fun
          | none => hrec Φ Γ _
          | some T => (whnfTy_le hle S Φ Γ T).bind fun T' => by
              split
              · exact .refl _
              · exact hrec Φ Γ _
      simp only [inferCodeLvlExactStep]
      split
      · exact (whnfTy_le hle S Φ Γ _).bind fun A' => by
          split
          · exact .refl _
          · exact hrec Φ Γ _
      · exact hfallback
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
  | _, _, Φ, Γ, .s1Rec _ _ _ _ | _, _, Φ, Γ, .coeHit _ _ _ _
  | _, _, Φ, Γ, .inTrunc _ | _, _, Φ, Γ, .squash _ _ _ | _, _, Φ, Γ, .truncRec _ _ _ _
  | _, _, Φ, Γ, .idIn _ _ | _, _, Φ, Γ, .idRec _ _ _ _ _
  | _, _, Φ, Γ, .quotIn _ | _, _, Φ, Γ, .quotEq _ _ _ _ | _, _, Φ, Γ, .quotTrunc _ _ _ _ _ _
  | _, _, Φ, Γ, .quotRec _ _ _ _ _
  | _, _, Φ, Γ, .inlP _ | _, _, Φ, Γ, .inrP _ | _, _, Φ, Γ, .glueP _ _ _ _
  | _, _, Φ, Γ, .pushoutRec _ _ _ _ _ =>
      (synthNeutralTyWith_mono (fun A => whnfTy_le (c₁ := w₁) (c₂ := w₂) hle S Φ Γ A) S Γ _).bind fun
        | none => hrec Φ Γ _
        | some T => (whnfTy_le hle S Φ Γ T).bind fun T' => by
            split
            · exact .refl _
            · exact hrec Φ Γ _

private theorem inferCodeLvlExact_le (S : Sig) :
    ∀ (f₁ : Nat) {f₂ : Nat}, f₁ ≤ f₂ →
      ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n),
        OutcomeLe (inferCodeLvlExact (cmp := w₁) f₁ S Φ Γ t) (inferCodeLvlExact (cmp := w₂) f₂ S Φ Γ t)
  | 0, f₂, hle, _, _, Φ, Γ, t => by
      cases f₂ with
      | zero | succ f₂ =>
          exact inferCodeLvlExactStep_le hle S (fun _ _ _ => by simp only [OutcomeLe]) Φ Γ t
  | f₁ + 1, 0, hle, _, _, _, _, _ => absurd hle (Nat.not_succ_le_zero _)
  | f₁ + 1, f₂ + 1, hle, _, _, Φ, Γ, t => by
      have hle' : f₁ ≤ f₂ := Nat.le_of_succ_le_succ hle
      refine inferCodeLvlExactStep_le hle S (fun Φ' Γ' t' => ?_) Φ Γ t
      refine (whnfTm_le hle true S Φ' Γ' t').bind fun t'' => ?_
      exact .ite (.refl _) (inferCodeLvlExact_le S f₁ hle' Φ' Γ' t'')

mutual
private theorem inferCodeLvl_le {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig) :
    ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n),
      OutcomeLe (inferCodeLvl (cmp := w₁) f₁ S Φ Γ t) (inferCodeLvl (cmp := w₂) f₂ S Φ Γ t)
  | _, _, _, _, .cEmpty _ | _, _, _, _, .cUnit _ | _, _, _, _, .cBool _
  | _, _, _, _, .cNat _ | _, _, _, _, .cU _ _ | _, _, _, _, .cS1 _ => .refl _
  | _, _, Φ, Γ, .cSum a b =>
      (inferCodeLvl_le hle S Φ Γ a).bind fun
        | none => .refl _
        | some _ => (inferCodeLvl_le hle S Φ Γ b).bind fun _ => .refl _
  | _, _, Φ, Γ, .cPi a b =>
      (inferCodeLvl_le hle S Φ Γ a).bind fun
        | none => .refl _
        | some _ => (inferCodeLvl_le hle S Φ (.snoc Γ (.el a)) b).bind fun _ => .refl _
  | _, _, Φ, Γ, .cSigma a b =>
      (inferCodeLvl_le hle S Φ Γ a).bind fun
        | none => .refl _
        | some _ => (inferCodeLvl_le hle S Φ (.snoc Γ (.el a)) b).bind fun _ => .refl _
  | _, _, Φ, Γ, .cPathP a _ _ => inferCodeLvl_le hle S Φ.dshiftFast Γ.dshiftFast a
  | _, _, Φ, Γ, .cGlue φ t _ b =>
      (inferCodeLvl_le hle S (φ :: Φ) Γ t).bind fun
        | none => .refl _
        | some _ => (inferCodeLvl_le hle S Φ Γ b).bind fun _ => .refl _
  | _, _, Φ, Γ, .lift a => (inferCodeLvl_le hle S Φ Γ a).map _
  | _, _, Φ, Γ, .cList a | _, _, Φ, Γ, .cTrunc a
  | _, _, Φ, Γ, .cId a _ _ =>
      inferCodeLvl_le hle S Φ Γ a
  | _, _, Φ, Γ, .cQuot a r =>
      (inferCodeLvl_le hle S Φ Γ a).bind fun
        | none => .refl _
        | some _ => (inferCodeLvl_le hle S Φ (.snoc (.snoc Γ (.el a)) (Ty.el a).tshiftFast) r).bind fun _ => .refl _
  | _, _, Φ, Γ, .cPushout a b c _ _ =>
      (inferCodeLvl_le hle S Φ Γ a).bind fun
        | none => .refl _
        | some _ => (inferCodeLvl_le hle S Φ Γ b).bind fun
            | none => .refl _
            | some _ => (inferCodeLvl_le hle S Φ Γ c).bind fun _ => .refl _
  | _, _, Φ, Γ, .app f _ =>
      (inferCodeLvlExact_le S f₁ hle Φ Γ _).bind fun
        | some _ => .refl _
        | none => inferBodyLvl_le hle S 0 Φ Γ f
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
  | _, _, Φ, Γ, .s1Rec _ _ _ _ | _, _, Φ, Γ, .coeHit _ _ _ _
  | _, _, Φ, Γ, .inTrunc _ | _, _, Φ, Γ, .squash _ _ _ | _, _, Φ, Γ, .truncRec _ _ _ _
  | _, _, Φ, Γ, .idIn _ _ | _, _, Φ, Γ, .idRec _ _ _ _ _
  | _, _, Φ, Γ, .quotIn _ | _, _, Φ, Γ, .quotEq _ _ _ _ | _, _, Φ, Γ, .quotTrunc _ _ _ _ _ _
  | _, _, Φ, Γ, .quotRec _ _ _ _ _
  | _, _, Φ, Γ, .inlP _ | _, _, Φ, Γ, .inrP _ | _, _, Φ, Γ, .glueP _ _ _ _
  | _, _, Φ, Γ, .pushoutRec _ _ _ _ _ =>
      inferCodeLvlExact_le S f₁ hle Φ Γ _
termination_by _ _ _ _ t => sizeOf t

private theorem inferBodyLvl_le {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig)
    (k : Nat) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n) :
      OutcomeLe (inferBodyLvl (cmp := w₁) f₁ S k Φ Γ t) (inferBodyLvl (cmp := w₂) f₂ S k Φ Γ t) := by
  have _ := hw   -- used through `inferCodeLvl_le`, which the check for unused variables doesn't see
  cases t with
  | binOp op f u =>
      cases op with
      | app => simp only [inferBodyLvl]; exact inferBodyLvl_le hle S (k + 1) Φ Γ f
      | _ => simp only [inferBodyLvl]; exact OutcomeLe.refl _
  | lam A b =>
      cases k with
      | succ k => simp only [inferBodyLvl]; exact inferBodyLvl_le hle S k Φ (.snoc Γ A) b
      | zero =>
          cases b with
          | cBinder op a b =>
              cases op with
              | pi => simp only [inferBodyLvl]; exact inferCodeLvl_le hle S Φ (.snoc Γ A) (.cPi a b)
              | sigma => simp only [inferBodyLvl]; exact inferCodeLvl_le hle S Φ (.snoc Γ A) (.cSigma a b)
          | cQuot a r => simp only [inferBodyLvl]; exact inferCodeLvl_le hle S Φ (.snoc Γ A) (.cQuot a r)
          | binOp op f u =>
              cases op with
              | app => simp only [inferBodyLvl]; exact inferBodyLvl_le hle S 0 Φ (.snoc Γ A) f
              | _ => simp only [inferBodyLvl]; exact OutcomeLe.refl _
          | _ => simp only [inferBodyLvl]; exact OutcomeLe.refl _
  | _ => simp only [inferBodyLvl]; exact OutcomeLe.refl _
termination_by sizeOf t
end

private theorem convTmCanonCore_u_le {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig)
    {ctm₁ ctm₂ : ConvTmFn} {cneut₁ cneut₂ : ConvNeutFn}
    (hTm : ∀ {d n} Φ Γ (t u : Tm d n) (A : Ty d n), OutcomeLe (ctm₁ Φ Γ t u A) (ctm₂ Φ Γ t u A))
    (hNeut : ∀ {d n} Φ Γ (t u : Tm d n), OutcomeLe (cneut₁ Φ Γ t u) (cneut₂ Φ Γ t u))
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (l : Lvl) :
    OutcomeLe (convTmCanonCore (cmp := w₁) f₁ S ctm₁ cneut₁ Φ Γ t u (.u l))
      (convTmCanonCore (cmp := w₂) f₂ S ctm₂ cneut₂ Φ Γ t u (.u l)) := by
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
          refine (inferCodeLvl_le hle S Φ Γ a1).bind fun
            | none => hnb
            | some k1 => (inferCodeLvl_le hle S Φ Γ a2).bind fun
                | none => hnb
                | some k1' => (inferCodeLvl_le hle S Φ Γ b1).bind fun
                    | none => hnb
                    | some k2 => (inferCodeLvl_le hle S Φ Γ b2).bind fun
                        | none => hnb
                        | some k2' =>
                            .ite (convAnd_mono (hTm Φ Γ a1 a2 (.u k1)) (hTm Φ Γ b1 b2 (.u k2))) (.refl _)
      · exact hnb
  · next a1 b1 =>
      split
      · next a2 b2 =>
          refine (inferCodeLvl_le hle S Φ Γ a1).bind fun
            | none => hnb
            | some k1 => (inferCodeLvl_le hle S Φ Γ a2).bind fun
                | none => hnb
                | some k1' => (inferCodeLvl_le hle S Φ (.snoc Γ (.el a1)) b1).bind fun
                    | none => hnb
                    | some k2 => (inferCodeLvl_le hle S Φ (.snoc Γ (.el a2)) b2).bind fun
                        | none => hnb
                        | some k2' =>
                            .ite (convAnd_mono (hTm Φ Γ a1 a2 (.u k1)) (hTm Φ (.snoc Γ (.el a1)) b1 b2 (.u k2))) (.refl _)
      · exact hnb
  · next a1 b1 =>
      split
      · next a2 b2 =>
          refine (inferCodeLvl_le hle S Φ Γ a1).bind fun
            | none => hnb
            | some k1 => (inferCodeLvl_le hle S Φ Γ a2).bind fun
                | none => hnb
                | some k1' => (inferCodeLvl_le hle S Φ (.snoc Γ (.el a1)) b1).bind fun
                    | none => hnb
                    | some k2 => (inferCodeLvl_le hle S Φ (.snoc Γ (.el a2)) b2).bind fun
                        | none => hnb
                        | some k2' =>
                            .ite (convAnd_mono (hTm Φ Γ a1 a2 (.u k1)) (hTm Φ (.snoc Γ (.el a1)) b1 b2 (.u k2))) (.refl _)
      · exact hnb
  · next a1 u0 v0 =>
      split
      · next a2 u1 v1 =>
          exact convAnd_mono (hTm Φ.dshiftFast Γ.dshiftFast a1 a2 (.u l))
            (convAnd_mono (hTm Φ Γ u0 u1 (.el (a1.dsubst1Fast .zero)))
              (hTm Φ Γ v0 v1 (.el (a1.dsubst1Fast .one))))
      · exact hnb
  · next φ1 t1 e1 b1 =>
      split
      · next φ2 t2 e2 b2 =>
          exact .ite
            (convAnd_mono (hTm (φ1 :: Φ) Γ t1 t2 (.u l))
              (convAnd_mono (hTm Φ Γ b1 b2 (.u l))
                (hTm (φ1 :: Φ) Γ e1 e2 (equivTyFast (.el t1) (.el b1)))))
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
  · next a1 u0 v0 =>
      split
      · next a2 u1 v1 =>
          exact convAnd_mono (hTm Φ Γ a1 a2 (.u l))
            (convAnd_mono (hTm Φ Γ u0 u1 (.el a1)) (hTm Φ Γ v0 v1 (.el a1)))
      · exact hnb
  · next a1 r1 =>
      split
      · next a2 r2 =>
          refine (inferCodeLvl_le hle S Φ Γ a1).bind fun
            | none => hnb
            | some k1 => (inferCodeLvl_le hle S Φ Γ a2).bind fun
                | none => hnb
                | some k1' => (inferCodeLvl_le hle S Φ (.snoc (.snoc Γ (.el a1)) (Ty.el a1).tshiftFast) r1).bind fun
                    | none => hnb
                    | some k2 => (inferCodeLvl_le hle S Φ (.snoc (.snoc Γ (.el a2)) (Ty.el a2).tshiftFast) r2).bind fun
                        | none => hnb
                        | some k2' =>
                            .ite (convAnd_mono (hTm Φ Γ a1 a2 (.u k1))
                              (hTm Φ (.snoc (.snoc Γ (.el a1)) (Ty.el a1).tshiftFast) r1 r2 (.u k2))) (.refl _)
      · exact hnb
  · next a1 b1 c1 f1 g1 =>
      split
      · next a2 b2 c2 f2 g2 =>
          refine (inferCodeLvl_le hle S Φ Γ a1).bind fun
            | none => hnb
            | some k1 => (inferCodeLvl_le hle S Φ Γ a2).bind fun
                | none => hnb
                | some k1' => (inferCodeLvl_le hle S Φ Γ b1).bind fun
                    | none => hnb
                    | some k2 => (inferCodeLvl_le hle S Φ Γ b2).bind fun
                        | none => hnb
                        | some k2' => (inferCodeLvl_le hle S Φ Γ c1).bind fun
                            | none => hnb
                            | some k3 => (inferCodeLvl_le hle S Φ Γ c2).bind fun
                                | none => hnb
                                | some k3' =>
                                    .ite (convAnd_mono (hTm Φ Γ a1 a2 (.u k1))
                                      (convAnd_mono (hTm Φ Γ b1 b2 (.u k2))
                                        (convAnd_mono (hTm Φ Γ c1 c2 (.u k3))
                                          (convAnd_mono (hTm Φ Γ f1 f2 (.pi (.el c1) (Ty.el a1).tshiftFast))
                                            (hTm Φ Γ g1 g2 (.pi (.el c1) (Ty.el b1).tshiftFast)))))) (.refl _)
      · exact hnb
  · next a1 =>
      split
      · next a2 =>
          cases l with
          | succ k => exact hTm Φ Γ a1 a2 (.u k)
          | zero | lmax _ _ | lvar _ =>
              refine (inferCodeLvl_le hle S Φ Γ a1).bind fun
                | none => hnb
                | some k1 => (inferCodeLvl_le hle S Φ Γ a2).bind fun
                    | none => hnb
                    | some k2 => .ite (hTm Φ Γ a1 a2 (.u k1)) (.refl _)
      · exact hnb
  · exact hnb

private theorem convTmCanonCore_le {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig)
    {ctm₁ ctm₂ : ConvTmFn} {cneut₁ cneut₂ : ConvNeutFn}
    (hTm : ∀ {d n} Φ Γ (t u : Tm d n) (A : Ty d n), OutcomeLe (ctm₁ Φ Γ t u A) (ctm₂ Φ Γ t u A))
    (hNeut : ∀ {d n} Φ Γ (t u : Tm d n), OutcomeLe (cneut₁ Φ Γ t u) (cneut₂ Φ Γ t u))
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) :
    OutcomeLe (convTmCanonCore (cmp := w₁) f₁ S ctm₁ cneut₁ Φ Γ t u A) (convTmCanonCore (cmp := w₂) f₂ S ctm₂ cneut₂ Φ Γ t u A) := by
  have hnb : ∀ {t' u' : Tm d n},
      OutcomeLe (convNeutBool cneut₁ Φ Γ t' u') (convNeutBool cneut₂ Φ Γ t' u') :=
    fun {_ _} => convNeutBool_mono hNeut Φ Γ _ _
  dsimp only [convTmCanonCore]
  split
  · -- bool
    split
    · split <;> first | exact .refl _ | exact hnb
    · split <;> first | exact .refl _ | exact hnb
    · exact hnb
  · -- nat
    split
    · split <;> first | exact .refl _ | exact hnb
    · split
      · exact hTm Φ Γ _ _ .nat
      · exact hnb
    · exact hnb
  · -- sum
    next A1 A2 =>
    split
    · split
      · exact hTm Φ Γ _ _ A1
      · exact hnb
    · split
      · exact hTm Φ Γ _ _ A2
      · exact hnb
    · exact hnb
  · -- list
    next A1 =>
    split
    · split <;> first | exact .refl _ | exact hnb
    · split
      · exact convAnd_mono (hTm Φ Γ _ _ A1) (hTm Φ Γ _ _ (.list A1))
      · exact hnb
    · exact hnb
  · -- s1
    split
    · split <;> first | exact .refl _ | exact hnb
    · split <;> first | exact .refl _ | exact hnb
    · exact hnb
  · -- trunc
    next A1 =>
    split
    · split
      · exact hTm Φ Γ _ _ A1
      · exact hnb
    · split
      · exact .ite (convAnd_mono (hTm Φ Γ _ _ (.trunc A1)) (hTm Φ Γ _ _ (.trunc A1))) (.refl _)
      · exact hnb
    · exact hnb
  · -- id
    next A1 a0 a1 =>
    split
    · split
      · exact .ite (hTm Φ Γ _ _ (.pathP A1.dshiftFast a0 a1)) (.refl _)
      · exact hnb
    · exact hnb
  · -- quot
    next A1 R1 =>
    split
    · split
      · exact hTm Φ Γ _ _ A1
      · exact hnb
    · split
      · exact .ite (convAnd_mono (hTm Φ Γ _ _ A1)
          (convAnd_mono (hTm Φ Γ _ _ A1) (hTm Φ Γ _ _ (R1.tsubst2Fast _ _)))) (.refl _)
      · exact hnb
    · split
      · exact .ite (convAnd_mono (hTm Φ Γ _ _ (.quot A1 R1))
          (convAnd_mono (hTm Φ Γ _ _ (.quot A1 R1))
            (convAnd_mono (hTm Φ Γ _ _ (.pathP (Ty.quot A1 R1).dshiftFast _ _))
              (hTm Φ Γ _ _ (.pathP (Ty.quot A1 R1).dshiftFast _ _))))) (.refl _)
      · exact hnb
    · exact hnb
  · -- pushout
    next A1 B1 C1 _ _ =>
    split
    · split
      · exact hTm Φ Γ _ _ A1
      · exact hnb
    · split
      · exact hTm Φ Γ _ _ B1
      · exact hnb
    · split
      · exact .ite (hTm Φ Γ _ _ C1) (.refl _)
      · exact hnb
    · exact hnb
  · -- u
    next l => exact convTmCanonCore_u_le hle S hTm hNeut Φ Γ t u l
  · exact hnb

private theorem convTmCanon_le {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig)
    {ctm₁ ctm₂ : ConvTmFn} {cneut₁ cneut₂ : ConvNeutFn}
    (hTm : ∀ {d n} Φ Γ (t u : Tm d n) (A : Ty d n), OutcomeLe (ctm₁ Φ Γ t u A) (ctm₂ Φ Γ t u A))
    (hNeut : ∀ {d n} Φ Γ (t u : Tm d n), OutcomeLe (cneut₁ Φ Γ t u) (cneut₂ Φ Γ t u))
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) :
    OutcomeLe (convTmCanon (cmp := w₁) f₁ S ctm₁ cneut₁ Φ Γ t u A) (convTmCanon (cmp := w₂) f₂ S ctm₂ cneut₂ Φ Γ t u A) := by
  simp only [convTmCanon]
  refine .ite (.refl _) ?_
  split
  · exact convAnd_mono (hTm (_ :: Φ) Γ _ u A) (hTm (_ :: Φ) Γ _ u A)
  · split
    · exact convAnd_mono (hTm (_ :: Φ) Γ t _ A) (hTm (_ :: Φ) Γ t _ A)
    · exact convTmCanonCore_le hle S hTm hNeut Φ Γ t u A

private theorem convTyDirectCore_le {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig)
    {cty₁ cty₂ : ConvTyFn} {ctm₁ ctm₂ : ConvTmFn} {cneut₁ cneut₂ : ConvNeutFn}
    (hTy : ∀ {d n} Φ Γ (A B : Ty d n), OutcomeLe (cty₁ Φ Γ A B) (cty₂ Φ Γ A B))
    (hTm : ∀ {d n} Φ Γ (t u : Tm d n) (A : Ty d n), OutcomeLe (ctm₁ Φ Γ t u A) (ctm₂ Φ Γ t u A))
    (hNeut : ∀ {d n} Φ Γ (t u : Tm d n), OutcomeLe (cneut₁ Φ Γ t u) (cneut₂ Φ Γ t u))
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n) :
    OutcomeLe (convTyDirectCore (cmp := w₁) f₁ S cty₁ ctm₁ cneut₁ Φ Γ A B)
      (convTyDirectCore (cmp := w₂) f₂ S cty₂ ctm₂ cneut₂ Φ Γ A B) := by
  simp only [convTyDirectCore]
  refine (whnfTy_le hle S Φ Γ A).bind fun A' => ?_
  refine (whnfTy_le hle S Φ Γ B).bind fun B' => ?_
  refine .ite (.refl _) ?_
  split
  · exact convAnd_mono (hTy Φ Γ _ _) (hTy Φ Γ _ _)
  · exact hTy Φ Γ _ _
  · exact hTy Φ Γ _ _
  · exact convAnd_mono (hTy Φ Γ _ _) (convAnd_mono (hTm Φ Γ _ _ _) (hTm Φ Γ _ _ _))
  · exact convAnd_mono (hTy Φ Γ _ _) (hTy Φ (.snoc (.snoc Γ _) _) _ _)
  · exact convAnd_mono (hTy Φ Γ _ _) (convAnd_mono (hTy Φ Γ _ _)
      (convAnd_mono (hTy Φ Γ _ _) (convAnd_mono (hTm Φ Γ _ _ _) (hTm Φ Γ _ _ _))))
  · exact convAnd_mono (hTy Φ Γ _ _) (hTy Φ (.snoc Γ _) _ _)
  · exact convAnd_mono (hTy Φ Γ _ _) (hTy Φ (.snoc Γ _) _ _)
  · exact convAnd_mono (hTy Φ.dshiftFast Γ.dshiftFast _ _)
      (convAnd_mono (hTm Φ Γ _ _ _) (hTm Φ Γ _ _ _))
  · exact .refl _
  · exact .ite (convAnd_mono (hTy (_ :: Φ) Γ _ _) (convAnd_mono (hTy Φ Γ _ _) (hTm (_ :: Φ) Γ _ _ _))) (.refl _)
  · split
    · exact convAnd_mono (hTy (_ :: Φ) Γ _ _) (hTy (_ :: Φ) Γ _ _)
    · split
      · exact convAnd_mono (hTy (_ :: Φ) Γ _ _) (hTy (_ :: Φ) Γ _ _)
      · exact convNeutBool_mono hNeut Φ Γ _ _
  · exact .refl _

private theorem convTyDirect_le (tryFast : Bool) {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig)
    {cty₁ cty₂ ctyNF₁ ctyNF₂ : ConvTyFn} {ctm₁ ctm₂ ctmNF₁ ctmNF₂ : ConvTmFn}
    {cneut₁ cneut₂ cneutNF₁ cneutNF₂ : ConvNeutFn}
    (hTy : ∀ {d n} Φ Γ (A B : Ty d n), OutcomeLe (cty₁ Φ Γ A B) (cty₂ Φ Γ A B))
    (hTyNF : ∀ {d n} Φ Γ (A B : Ty d n), OutcomeLe (ctyNF₁ Φ Γ A B) (ctyNF₂ Φ Γ A B))
    (hTm : ∀ {d n} Φ Γ (t u : Tm d n) (A : Ty d n), OutcomeLe (ctm₁ Φ Γ t u A) (ctm₂ Φ Γ t u A))
    (hTmNF : ∀ {d n} Φ Γ (t u : Tm d n) (A : Ty d n), OutcomeLe (ctmNF₁ Φ Γ t u A) (ctmNF₂ Φ Γ t u A))
    (hNeut : ∀ {d n} Φ Γ (t u : Tm d n), OutcomeLe (cneut₁ Φ Γ t u) (cneut₂ Φ Γ t u))
    (hNeutNF : ∀ {d n} Φ Γ (t u : Tm d n), OutcomeLe (cneutNF₁ Φ Γ t u) (cneutNF₂ Φ Γ t u))
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n) :
    OutcomeLe (convTyDirect (cmp := w₁) tryFast f₁ S cty₁ ctyNF₁ ctm₁ ctmNF₁ cneut₁ cneutNF₁ Φ Γ A B)
      (convTyDirect (cmp := w₂) tryFast f₂ S cty₂ ctyNF₂ ctm₂ ctmNF₂ cneut₂ cneutNF₂ Φ Γ A B) := by
  have hCore := convTyDirectCore_le (w₁ := w₁) (w₂ := w₂) hle S hTy hTm hNeut Φ Γ A B
  have hCoreNF := convTyDirectCore_le (w₁ := w₁) (w₂ := w₂) hle S hTyNF hTmNF hNeutNF Φ Γ A B
  dsimp only [convTyDirect]
  split
  · refine .ite (.refl _) (.ite ?_ hCore)
    refine (convNeutBool_mono hNeut Φ Γ _ _).bind fun okFast => ?_
    exact .ite (.refl _) hCoreNF
  · exact hCore

private theorem convNeutCoeHitStep_mono
    {cty₁ cty₂ : ConvTyFn} {ctm₁ ctm₂ : ConvTmFn}
    (hTy : ∀ {d n} Φ Γ (A B : Ty d n), OutcomeLe (cty₁ Φ Γ A B) (cty₂ Φ Γ A B))
    (hTm : ∀ {d n} Φ Γ (t u : Tm d n) (A : Ty d n), OutcomeLe (ctm₁ Φ Γ t u A) (ctm₂ Φ Γ t u A))
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (H1 H2 : Ty (d + 1) n)
    (r1 r1' : Dim d) (b1 : Tm d n) (r2 r2' : Dim d) (b2 : Tm d n) :
    OutcomeLe (convNeutCoeHitStep cty₁ ctm₁ Φ Γ H1 H2 r1 r1' b1 r2 r2' b2)
      (convNeutCoeHitStep cty₂ ctm₂ Φ Γ H1 H2 r1 r1' b1 r2 r2' b2) := by
  dsimp only [convNeutCoeHitStep]
  refine .ite ?_ (.refl _)
  split
  · exact (convAnd_mono (hTy Φ.dshiftFast Γ.dshiftFast _ _) (hTm Φ Γ _ _ _)).bind fun _ => .refl _
  · exact (convAnd_mono (hTy Φ.dshiftFast Γ.dshiftFast _ _)
      (convAnd_mono (hTm Φ.dshiftFast Γ.dshiftFast _ _ _)
        (convAnd_mono (hTm Φ.dshiftFast Γ.dshiftFast _ _ _)
          (hTm Φ Γ _ _ _)))).bind fun _ => .refl _
  · exact (convAnd_mono (hTy Φ.dshiftFast Γ.dshiftFast _ _)
      (convAnd_mono (hTy Φ.dshiftFast (.snoc (.snoc Γ.dshiftFast _) _) _ _)
        (hTm Φ Γ _ _ _))).bind fun _ => .refl _
  · exact (convAnd_mono (hTy Φ.dshiftFast Γ.dshiftFast _ _)
      (convAnd_mono (hTy Φ.dshiftFast Γ.dshiftFast _ _)
        (convAnd_mono (hTy Φ.dshiftFast Γ.dshiftFast _ _)
          (convAnd_mono (hTm Φ.dshiftFast Γ.dshiftFast _ _ _)
            (convAnd_mono (hTm Φ.dshiftFast Γ.dshiftFast _ _ _)
              (hTm Φ Γ _ _ _)))))).bind fun _ => .refl _
  · exact .refl _

private theorem convNeutStep_le {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig)
    {cty₁ cty₂ : ConvTyFn} {ctm₁ ctm₂ : ConvTmFn} {cneut₁ cneut₂ : ConvNeutFn}
    (hTy : ∀ {d n} Φ Γ (A B : Ty d n), OutcomeLe (cty₁ Φ Γ A B) (cty₂ Φ Γ A B))
    (hTm : ∀ {d n} Φ Γ (t u : Tm d n) (A : Ty d n), OutcomeLe (ctm₁ Φ Γ t u A) (ctm₂ Φ Γ t u A))
    (hNeut : ∀ {d n} Φ Γ (t u : Tm d n), OutcomeLe (cneut₁ Φ Γ t u) (cneut₂ Φ Γ t u))
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) :
    OutcomeLe (convNeutStep (cmp := w₁) f₁ S cty₁ ctm₁ cneut₁ Φ Γ t u)
      (convNeutStep (cmp := w₂) f₂ S cty₂ ctm₂ cneut₂ Φ Γ t u) := by
  dsimp only [convNeutStep]
  split
  · -- var
    split <;> exact .refl _
  · -- const
    split <;> exact .refl _
  · -- app
    split
    · refine (hNeut Φ Γ _ _).bind fun o => ?_
      cases o with
      | none => exact .refl _
      | some Tf =>
          refine (whnfTy_le hle S Φ Γ Tf).bind fun Tf' => ?_
          split
          · exact (hTm Φ Γ _ _ _).bind fun _ => .refl _
          · exact .refl _
    · exact .refl _
  · -- fst
    split
    · refine (hNeut Φ Γ _ _).bind fun o => ?_
      cases o with
      | none => exact .refl _
      | some Tp => exact (whnfTy_le hle S Φ Γ Tp).bind fun _ => .refl _
    · exact .refl _
  · -- snd
    split
    · refine (hNeut Φ Γ _ _).bind fun o => ?_
      cases o with
      | none => exact .refl _
      | some Tp => exact (whnfTy_le hle S Φ Γ Tp).bind fun _ => .refl _
    · exact .refl _
  · -- papp
    split
    · refine .ite ?_ (.refl _)
      refine (hNeut Φ Γ _ _).bind fun o => ?_
      cases o with
      | none => exact .refl _
      | some Tp => exact (whnfTy_le hle S Φ Γ Tp).bind fun _ => .refl _
    · exact .refl _
  · -- emptyRec
    split
    · exact (convAnd_mono (hTy Φ (.snoc Γ .empty) _ _) (hTm Φ Γ _ _ .empty)).bind fun _ => .refl _
    · exact .refl _
  · -- boolRec
    split
    · exact (convAnd_mono (hTy Φ (.snoc Γ .bool) _ _)
        (convAnd_mono (hTm Φ Γ _ _ .bool)
          (convAnd_mono (hTm Φ Γ _ _ _) (hTm Φ Γ _ _ _)))).bind fun _ => .refl _
    · exact .refl _
  · -- natRec
    split
    · exact (convAnd_mono (hTy Φ (.snoc Γ .nat) _ _)
        (convAnd_mono (hTm Φ Γ _ _ _)
          (convAnd_mono (hTm Φ (.snoc (.snoc Γ .nat) _) _ _ _)
            (hTm Φ Γ _ _ .nat)))).bind fun _ => .refl _
    · exact .refl _
  · -- sumRec
    split
    · refine (hNeut Φ Γ _ _).bind fun o => ?_
      cases o with
      | none => exact .refl _
      | some Ts =>
          refine (whnfTy_le hle S Φ Γ Ts).bind fun Ts' => ?_
          split
          · exact (convAnd_mono (hTy Φ (.snoc Γ _) _ _)
              (convAnd_mono (hTm Φ (.snoc Γ _) _ _ _)
                (hTm Φ (.snoc Γ _) _ _ _))).bind fun _ => .refl _
          · exact .refl _
    · exact .refl _
  · -- listRec
    split
    · refine (hNeut Φ Γ _ _).bind fun o => ?_
      cases o with
      | none => exact .refl _
      | some Ts =>
          refine (whnfTy_le hle S Φ Γ Ts).bind fun Ts' => ?_
          split
          · exact (convAnd_mono (hTy Φ (.snoc Γ _) _ _)
              (convAnd_mono (hTm Φ Γ _ _ _)
                (hTm Φ (.snoc (.snoc (.snoc Γ _) _) _) _ _ _))).bind fun _ => .refl _
          · exact .refl _
    · exact .refl _
  · -- s1Rec
    split
    · exact (convAnd_mono (hTy Φ (.snoc Γ .s1) _ _)
        (convAnd_mono (hTm Φ Γ _ _ _)
          (convAnd_mono (hTm Φ.dshiftFast Γ.dshiftFast _ _ _)
            (hTm Φ Γ _ _ .s1)))).bind fun _ => .refl _
    · exact .refl _
  · -- truncRec
    split
    · refine (hNeut Φ Γ _ _).bind fun o => ?_
      cases o with
      | none => exact .refl _
      | some Ts =>
          refine (whnfTy_le hle S Φ Γ Ts).bind fun Ts' => ?_
          split
          · exact (convAnd_mono (hTy Φ (.snoc Γ _) _ _)
              (convAnd_mono (hTm Φ (.snoc Γ _) _ _ _)
                (hTm Φ Γ _ _ _))).bind fun _ => .refl _
          · exact .refl _
    · exact .refl _
  · -- idRec
    split
    · refine (hNeut Φ Γ _ _).bind fun o => ?_
      cases o with
      | none => exact .refl _
      | some Te =>
          refine (whnfTy_le hle S Φ Γ Te).bind fun Te' => ?_
          split
          · exact (convAnd_mono (hTy Φ Γ _ _)
              (convAnd_mono (hTm Φ Γ _ _ _)
                (convAnd_mono (hTy Φ (.snoc (.snoc Γ _) _) _ _)
                  (hTm Φ Γ _ _ _)))).bind fun _ => .refl _
          · exact .refl _
    · exact .refl _
  · -- quotRec
    split
    · refine (hNeut Φ Γ _ _).bind fun o => ?_
      cases o with
      | none => exact .refl _
      | some Tx =>
          refine (whnfTy_le hle S Φ Γ Tx).bind fun Tx' => ?_
          split
          · exact (convAnd_mono (hTy Φ (.snoc Γ _) _ _)
              (convAnd_mono (hTm Φ (.snoc Γ _) _ _ _)
                (convAnd_mono (hTm Φ Γ _ _ _)
                  (hTm Φ Γ _ _ _)))).bind fun _ => .refl _
          · exact .refl _
    · exact .refl _
  · -- pushoutRec
    split
    · refine (hNeut Φ Γ _ _).bind fun o => ?_
      cases o with
      | none => exact .refl _
      | some Tx =>
          refine (whnfTy_le hle S Φ Γ Tx).bind fun Tx' => ?_
          split
          · exact (convAnd_mono (hTy Φ (.snoc Γ _) _ _)
              (convAnd_mono (hTm Φ (.snoc Γ _) _ _ _)
                (convAnd_mono (hTm Φ (.snoc Γ _) _ _ _)
                  (hTm Φ.dshiftFast (.snoc Γ.dshiftFast _) _ _ _)))).bind fun _ => .refl _
          · exact .refl _
    · exact .refl _
  · -- coeHit
    split
    · exact convNeutCoeHitStep_mono hTy hTm Φ Γ _ _ _ _ _ _ _ _
    · exact .refl _
  · -- com
    split
    · exact .ite ((convAnd_mono (hTy Φ.dshiftFast Γ.dshiftFast _ _)
        (convAnd_mono (hTm (_ :: Φ.dshiftFast) Γ.dshiftFast _ _ _)
          (hTm Φ Γ _ _ _))).bind fun _ => .refl _) (.refl _)
    · exact .refl _
  · -- fhcom
    split
    · exact .ite ((convAnd_mono (hTy Φ Γ _ _)
        (convAnd_mono (hTm (_ :: Φ.dshiftFast) Γ.dshiftFast _ _ _)
          (hTm Φ Γ _ _ _))).bind fun _ => .refl _) (.refl _)
    · exact .refl _
  · -- unglue
    split
    · rw [hw.glue]
      cases w₂.glue with
      | asWritten => exact .ite ((hNeut Φ Γ _ _).bind fun _ => .refl _) (.refl _)
      | evaluated =>
        refine (convAnd_mono
          (sameEquivWith_mono (fun Φ t => whnfTm_le (c₁ := w₁) (c₂ := w₂) hle true S Φ Γ t) Φ _ _ _ _)
          (.ite (.refl _) (hTy Φ Γ _ _))).bind fun _ => ?_
        exact .ite ((hNeut Φ Γ _ _).bind fun _ => .refl _) (.refl _)
    · exact .refl _
  · -- non-neutral
    exact .refl _

private theorem convTmLazy_le {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig)
    {ctm₁ ctm₂ : ConvTmFn} {cneut₁ cneut₂ : ConvNeutFn}
    (hTm : ∀ {d n} Φ Γ (t u : Tm d n) (A : Ty d n), OutcomeLe (ctm₁ Φ Γ t u A) (ctm₂ Φ Γ t u A))
    (hNeut : ∀ {d n} Φ Γ (t u : Tm d n), OutcomeLe (cneut₁ Φ Γ t u) (cneut₂ Φ Γ t u))
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) :
    OutcomeLe (convTmLazy (cmp := w₁) f₁ S ctm₁ cneut₁ Φ Γ t u A) (convTmLazy (cmp := w₂) f₂ S ctm₂ cneut₂ Φ Γ t u A) := by
  simp only [convTmLazy]
  refine (whnfTm_le hle false S Φ Γ t).bind fun t1 => ?_
  refine (whnfTm_le hle false S Φ Γ u).bind fun u1 => ?_
  refine .ite (.refl _) ?_
  refine (whnfTm_le hle true S Φ Γ t1).bind fun t2 => ?_
  refine (whnfTm_le hle true S Φ Γ u1).bind fun u2 => ?_
  exact convTmCanon_le hle S hTm hNeut Φ Γ t2 u2 _

/-- The literal hook is fuel-monotone: `evalNatLit` is (`evalNatLit_le`), so is the lazy path,
    and the guard is syntactic (`M10.0n`). -/
private theorem convNatLit_le {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) {k₁ k₂ : Unit → CheckOutcome Bool}
    (hk : OutcomeLe (k₁ ()) (k₂ ())) :
    OutcomeLe (convNatLit (cmp := w₁) f₁ S Φ Γ t u k₁) (convNatLit (cmp := w₂) f₂ S Φ Γ t u k₂) := by
  simp only [convNatLit]
  refine .ite ?_ hk
  refine (evalNatLit_le hle S Φ Γ t).bind fun
    | some _ => ?_
    | none => hk
  refine (evalNatLit_le hle S Φ Γ u).bind fun
    | some _ => .refl _
    | none => hk

private theorem convAll_le (S : Sig) :
    ∀ (f₁ : Nat) {f₂ : Nat}, f₁ ≤ f₂ →
      (∀ (tryFast : Bool) {d n} Φ Γ (A B : Ty d n),
        OutcomeLe (convTyWith (cmp := w₁) tryFast f₁ S Φ Γ A B) (convTyWith (cmp := w₂) tryFast f₂ S Φ Γ A B)) ∧
      (∀ (tryFast : Bool) {d n} Φ Γ (t u : Tm d n) (A : Ty d n),
        OutcomeLe (convTmWith (cmp := w₁) tryFast f₁ S Φ Γ t u A) (convTmWith (cmp := w₂) tryFast f₂ S Φ Γ t u A)) ∧
      (∀ (tryFast : Bool) {d n} Φ Γ (t u : Tm d n),
        OutcomeLe (convNeutWith (cmp := w₁) tryFast f₁ S Φ Γ t u) (convNeutWith (cmp := w₂) tryFast f₂ S Φ Γ t u))
  | 0, _, _ =>
      ⟨fun _ {_ _} _ _ _ _ => by simp only [convTyWith, OutcomeLe],
       fun _ {_ _} _ _ _ _ _ => by simp only [convTmWith, OutcomeLe],
       fun _ {_ _} _ _ _ _ => by simp only [convNeutWith, OutcomeLe]⟩
  | f₁ + 1, 0, hle => absurd hle (Nat.not_succ_le_zero _)
  | f₁ + 1, f₂ + 1, hle => by
      have hle' : f₁ ≤ f₂ := Nat.le_of_succ_le_succ hle
      have ⟨ihTy, ihTm, ihNeut⟩ := convAll_le S f₁ hle'
      refine ⟨?_, ?_, ?_⟩
      · intro tryFast d n Φ Γ A B
        simp only [convTyWith, convTyStep]
        refine .ite (.refl _) (.ite (convTyDirect_le tryFast hle' S (ihTy tryFast) (ihTy false) (ihTm tryFast) (ihTm false) (ihNeut tryFast) (ihNeut false) Φ Γ A B) ?_)
        refine convBranches_mono (fun θ => ?_) _
        exact ihTy tryFast [] (Γ.dsubstFast (.fn θ)) (A.dsubstFast (.fn θ)) (B.dsubstFast (.fn θ))
      · intro tryFast d n Φ Γ t u A
        simp only [convTmWith, convTmStep]
        refine .ite (.refl _) (.ite ?_ ?_)
        · have hCore : ∀ (tf : Bool) (t0 u0 : Tm d n),
              OutcomeLe (convTmDirectCore (cmp := w₁) f₁ S (convTmWith (cmp := w₁) tf f₁ S) (convNeutWith (cmp := w₁) tf f₁ S) Φ Γ t0 u0 A)
                (convTmDirectCore (cmp := w₂) f₂ S (convTmWith (cmp := w₂) tf f₂ S) (convNeutWith (cmp := w₂) tf f₂ S) Φ Γ t0 u0 A) := by
            intro tf t0 u0
            simp only [convTmDirectCore]
            refine (whnfTy_le hle' S Φ Γ A).bind fun A' => ?_
            split
            · exact .refl _
            · exact ihTm tf Φ (.snoc Γ _) (.app t0.tshiftFast (.var 0)) (.app u0.tshiftFast (.var 0)) _
            · exact convAnd_mono (ihTm tf Φ Γ (.fst t0) (.fst u0) _)
                (ihTm tf Φ Γ (.snd t0) (.snd u0) _)
            · exact ihTm tf Φ.dshiftFast Γ.dshiftFast (.papp t0.dshiftFast (.var 0)) (.papp u0.dshiftFast (.var 0)) _
            · exact convAnd_mono (ihTm tf (_ :: Φ) Γ t0 u0 _)
                (ihTm tf Φ Γ (.unglue _ _ _ t0) (.unglue _ _ _ u0) _)
            · exact convNatLit_le hle' S Φ Γ t0 u0
                (convTmLazy_le hle' S (ihTm tf) (ihNeut tf) Φ Γ t0 u0 _)
            all_goals exact convTmLazy_le hle' S (ihTm tf) (ihNeut tf) Φ Γ t0 u0 _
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
        · refine convBranches_mono (fun θ => ?_) _
          exact ihTm tryFast [] (Γ.dsubstFast (.fn θ)) (t.dsubstFast (.fn θ)) (u.dsubstFast (.fn θ)) (A.dsubstFast (.fn θ))
      · intro tryFast d n Φ Γ t u
        simp only [convNeutWith]
        exact convNeutStep_le hle' S (ihTy tryFast) (ihTm tryFast) (ihNeut tryFast) Φ Γ t u

theorem convTy_le {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n) :
    OutcomeLe (convTy (cmp := w₁) f₁ S Φ Γ A B) (convTy (cmp := w₂) f₂ S Φ Γ A B) :=
  (convAll_le S f₁ hle).1 true Φ Γ A B

/-- **Nothing is lost:** more fuel does not change an answer of the comparison, and neither does the
    way of computing with numbers. What is accepted by unrolling every operation (`LitWay.unrolled`)
    is accepted with closed forms, with the same fuel. -/
theorem convTm_le {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) :
    OutcomeLe (convTm (cmp := w₁) f₁ S Φ Γ t u A) (convTm (cmp := w₂) f₂ S Φ Γ t u A) :=
  (convAll_le S f₁ hle).2.1 true Φ Γ t u A

/-- `convTy_le` for the two ways of computing with numbers. -/
theorem convTy_closed (g : GlueWay) {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n) :
    OutcomeLe (convTy (cmp := ⟨g, .unrolled⟩) f₁ S Φ Γ A B)
      (convTy (cmp := ⟨g, .closed⟩) f₂ S Φ Γ A B) :=
  convTy_le hle S Φ Γ A B

/-- `convTm_le` for the two ways of computing with numbers. -/
theorem convTm_closed (g : GlueWay) {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) :
    OutcomeLe (convTm (cmp := ⟨g, .unrolled⟩) f₁ S Φ Γ t u A)
      (convTm (cmp := ⟨g, .closed⟩) f₂ S Φ Γ t u A) :=
  convTm_le hle S Φ Γ t u A

theorem convNeut_le {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) :
    OutcomeLe (convNeut (cmp := w₁) f₁ S Φ Γ t u) (convNeut (cmp := w₂) f₂ S Φ Γ t u) :=
  (convAll_le S f₁ hle).2.2 true Φ Γ t u

variable [cmp : GlueCmp]

theorem convTy_mono {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n) :
    OutcomeLe (convTy f₁ S Φ Γ A B) (convTy f₂ S Φ Γ A B) :=
  convTy_le hle S Φ Γ A B

theorem convTm_mono {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) :
    OutcomeLe (convTm f₁ S Φ Γ t u A) (convTm f₂ S Φ Γ t u A) :=
  convTm_le hle S Φ Γ t u A

theorem convNeut_mono {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) :
    OutcomeLe (convNeut f₁ S Φ Γ t u) (convNeut f₂ S Φ Γ t u) :=
  convNeut_le hle S Φ Γ t u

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
