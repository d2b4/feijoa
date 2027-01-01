import Feijoa.Kernel.Conv.Core
import Feijoa.Kernel.Eval.RenameLit

/-!
# Comparison and the names of variables (`Feijoa.Kernel.Conv.Rename`)

Renaming the variables of a comparison one to one, together with their types, doesn't change its answer
(`convTyWith_tren`, `convTmWith_tren`, `convNeutWith_tren`). So an answer holds in every context that
agrees on the variables that the question reads (ADR-44).
-/

namespace Feijoa.Kernel

open Feijoa.Syntax

/-! ## Renaming what the steps build -/

private theorem natStep_ren {d m n : Nat} (ρ : TRen m n) (C : Ty d (n + 1)) :
    (C.tsubst TSub.natStep).tren (TRen.lift (TRen.lift ρ)) = (C.tren (TRen.lift ρ)).tsubst TSub.natStep := Ty.natStep_tren ρ C

private theorem listStep_ren {d m n : Nat} (ρ : TRen m n) (C : Ty d (n + 1)) :
    (C.tsubst TSub.listStep).tren (TRen.lift (TRen.lift (TRen.lift ρ))) = (C.tren (TRen.lift ρ)).tsubst TSub.listStep :=
  Ty.listStep_tren ρ C

private theorem listMotive_ren {d m n : Nat} (ρ : TRen m n) (C : Ty d (n + 1)) :
    (C.tren TRen.listMotive).tren (TRen.lift (TRen.lift ρ)) = (C.tren (TRen.lift ρ)).tren TRen.listMotive := Ty.listMotive_tren ρ C

private theorem replace0_ren {d m n : Nat} (ρ : TRen m n) (C : Ty d (n + 1)) (u : Tm d (n + 1)) :
    (C.tsubst (TSub.replace0 u)).tren (TRen.lift ρ) = (C.tren (TRen.lift ρ)).tsubst (TSub.replace0 (u.tren (TRen.lift ρ))) := by
  rw [Ty.tren_tsubst, Ty.tsubst_tren]
  congr 1; funext x; exact Fin.cases rfl (fun _ => rfl) x

private theorem inlP_ren {d m n : Nat} (ρ : TRen m n) (C : Ty d (n + 1)) :
    (C.tsubst TSub.inlPSub).tren (TRen.lift ρ) = (C.tren (TRen.lift ρ)).tsubst TSub.inlPSub := by
  rw [Ty.tren_tsubst, TSub.inlPSub_ren, ← Ty.tsubst_tren]

private theorem inrP_ren {d m n : Nat} (ρ : TRen m n) (C : Ty d (n + 1)) :
    (C.tsubst TSub.inrPSub).tren (TRen.lift ρ) = (C.tren (TRen.lift ρ)).tsubst TSub.inrPSub := by
  rw [Ty.tren_tsubst, TSub.inrPSub_ren, ← Ty.tsubst_tren]

private theorem glueP_ren {d m n : Nat} (ρ : TRen m n) (C : Ty (d + 1) (n + 1)) (f g : Tm d n) :
    (C.tsubst (TSub.gluePSub f g)).tren (TRen.lift ρ) = (C.tren (TRen.lift ρ)).tsubst (TSub.gluePSub (f.tren ρ) (g.tren ρ)) := by
  rw [Ty.tren_tsubst, TSub.gluePSub_ren, ← Ty.tsubst_tren]

private theorem var0_ren {d m n : Nat} (ρ : TRen m n) : (Tm.var 0 : Tm d (n + 1)).tren (TRen.lift ρ) = .var 0 := rfl

private theorem quot_dsubst {d d' n : Nat} (δ : DSub d' d) (A : Ty d n) (R : Ty d (n + 2)) :
    (Ty.quot A R).dsubst δ = .quot (A.dsubst δ) (R.dsubst δ) := rfl

private theorem lift_zero {m n : Nat} (ρ : TRen m n) : TRen.lift ρ 0 = 0 := rfl

/-- Move a renaming into what a step builds. -/
scoped macro "rename_in" : tactic => `(tactic| first | rfl | (simp only [Tm.tren, Ty.tren, var0_ren, lift_zero, quot_dsubst, FastTSub.toTSub, Ty.tsubstFast_eq,
  Ty.tsubst1Fast_eq, Tm.tsubst1Fast_eq, Ty.tsubst2Fast_eq, Tm.tsubst2Fast_eq, Ty.dsubst1Fast_eq, Tm.dsubst1Fast_eq, Ty.dsubstFast_eq, Tm.dsubstFast_eq,
  Ty.dshiftFast_eq, Tm.dshiftFast_eq, Ty.dshift, Tm.dshift, Ty.tshiftFast_eq, Tm.tshiftFast_eq, Ty.listMotiveFast_eq,
  Ty.closedShiftFast_eq, Tm.closedShiftFast_eq, Tm.reflIdFast_eq,
  truncSqTyFast_eq, quotEqTyFast_eq, quotSetTyFast_eq, equivTyFast_eq, truncSqTy_tren, quotEqTy_tren, quotSetTy_tren, equivTy_tren, Tm.reflId,
  natStep_ren, listStep_ren, listMotive_ren, replace0_ren, inlP_ren, inrP_ren, glueP_ren, Ty.inlSub_tren, Ty.inrSub_tren, Ty.inTruncSub_tren, Ty.quotInSub_tren,
  Ty.dsubst_tren_comm, Tm.dsubst_tren_comm,
  Ty.tsubst1_tren, Tm.tsubst1_tren, Ty.tsubst2_tren, Tm.tsubst2_tren, Ty.dsubst1_tren, Tm.dsubst1_tren,
  ← Ty.tshift_tren, ← Tm.tshift_tren, Ty.closedShift_tren, Tm.closedShift_tren, TRen.lift2, TRen.lift3]))

theorem Renames.snoc_eq {d m n : Nat} {ρ : TRen m n} {Δ : Ctx d m} {Γ : Ctx d n} (h : Renames ρ Δ Γ) {A : Ty d n} {A' : Ty d m}
    (e : A' = A.tren ρ) : Renames (TRen.lift ρ) (Δ.snoc A') (Γ.snoc A) := e ▸ h.snoc A

theorem Renames.dshiftFast {d m n : Nat} {ρ : TRen m n} {Δ : Ctx d m} {Γ : Ctx d n} (h : Renames ρ Δ Γ) :
    Renames ρ Δ.dshiftFast Γ.dshiftFast := by rw [Ctx.dshiftFast_eq, Ctx.dshiftFast_eq]; exact h.dshift

/-- Comparisons that answer a renamed question like the question itself. -/
structure CallsOk (cty : ConvTyFn) (ctm : ConvTmFn) (cneut : ConvNeutFn) : Prop where
  ty : ∀ {d m n : Nat} {ρ : TRen m n} {Δ : Ctx d m} {Γ : Ctx d n}, Renames ρ Δ Γ → ∀ (Φ : FaceCtx d) {A B : Ty d n} {A' B' : Ty d m},
    A' = A.tren ρ → B' = B.tren ρ → cty Φ Δ A' B' = cty Φ Γ A B
  tm : ∀ {d m n : Nat} {ρ : TRen m n} {Δ : Ctx d m} {Γ : Ctx d n}, Renames ρ Δ Γ → ∀ (Φ : FaceCtx d) {t u : Tm d n} {A : Ty d n}
    {t' u' : Tm d m} {A' : Ty d m}, t' = t.tren ρ → u' = u.tren ρ → A' = A.tren ρ → ctm Φ Δ t' u' A' = ctm Φ Γ t u A
  neut : ∀ {d m n : Nat} {ρ : TRen m n} {Δ : Ctx d m} {Γ : Ctx d n}, Renames ρ Δ Γ → ∀ (Φ : FaceCtx d) {t u : Tm d n} {t' u' : Tm d m},
    t' = t.tren ρ → u' = u.tren ρ → cneut Φ Δ t' u' = (cneut Φ Γ t u).map (Option.map (Ty.tren ρ))

section
variable {cty : ConvTyFn} {ctm : ConvTmFn} {cneut : ConvNeutFn}
variable {d m n : Nat} {ρ : TRen m n} {Δ : Ctx d m} {Γ : Ctx d n}

theorem and_same {a a' : CheckOutcome Bool} {b b' : Unit → CheckOutcome Bool} (ha : a' = a) (hb : b' () = b ()) :
    convAnd a' b' = convAnd a b := by
  subst ha
  cases a' with
  | ok x => cases x with
    | true => exact hb
    | false => rfl
  | _ => rfl

/-- The comparisons that a step makes are the renamed ones. -/
scoped macro "same_calls" hC:ident h:ident : tactic => `(tactic| repeat first
  | rfl
  | refine and_same ?_ ?_
  | refine CallsOk.ty $hC $h _ (by rename_in) (by rename_in)
  | refine CallsOk.tm $hC $h _ (by rename_in) (by rename_in) (by rename_in)
  | refine CallsOk.ty $hC (Renames.dshiftFast $h) _ (by rename_in) (by rename_in)
  | refine CallsOk.tm $hC (Renames.dshiftFast $h) _ (by rename_in) (by rename_in) (by rename_in)
  | refine CallsOk.ty $hC (Renames.snoc_eq $h (by rename_in)) _ (by rename_in) (by rename_in)
  | refine CallsOk.tm $hC (Renames.snoc_eq $h (by rename_in)) _ (by rename_in) (by rename_in) (by rename_in)
  | refine CallsOk.ty $hC (Renames.snoc_eq (Renames.snoc_eq $h (by rename_in)) (by rename_in)) _ (by rename_in) (by rename_in)
  | refine CallsOk.tm $hC (Renames.snoc_eq (Renames.snoc_eq $h (by rename_in)) (by rename_in)) _ (by rename_in) (by rename_in) (by rename_in)
  | refine CallsOk.ty $hC (Renames.snoc_eq (Renames.snoc_eq (Renames.dshiftFast $h) (by rename_in)) (by rename_in)) _ (by rename_in) (by rename_in)
  | refine CallsOk.tm $hC (Renames.snoc_eq (Renames.dshiftFast $h) (by rename_in)) _ (by rename_in) (by rename_in) (by rename_in)
  | refine CallsOk.tm $hC (Renames.snoc_eq (Renames.snoc_eq (Renames.snoc_eq $h (by rename_in)) (by rename_in)) (by rename_in)) _ (by rename_in) (by rename_in) (by rename_in))

theorem neutBool_tren (hC : CallsOk cty ctm cneut) (h : Renames ρ Δ Γ) (Φ : FaceCtx d) (t u : Tm d n) :
    convNeutBool cneut Φ Δ (t.tren ρ) (u.tren ρ) = convNeutBool cneut Φ Γ t u :=
  CheckOutcome.bind_same (hC.neut h Φ rfl rfl) fun T => by cases T <;> rfl

/-! ## Heads that are found without evaluating -/

private theorem applyBetaSpine_tren (ρ : TRen m n) (t : Tm d n) (us : List (Tm d n)) :
    applyBetaSpine (t.tren ρ) (us.map (Tm.tren ρ)) = (applyBetaSpine t us).tren ρ := by
  simp only [applyBetaSpine, betaSpineStep_tren]
  cases betaSpineStep (k := 0) t #[] rfl us with
  | none => exact (mkApps_tren ρ _ _).symm
  | some p => exact (mkApps_tren ρ _ _).symm

mutual
  private theorem stripLazyApp_tren (ρ : TRen m n) (Φ : FaceCtx d) : ∀ (t : Tm d n) (us : List (Tm d n)),
      stripLazyApp Φ (t.tren ρ) (us.map (Tm.tren ρ)) = (stripLazyApp Φ t us).tren ρ
    | .app f u, us => stripLazyApp_tren ρ Φ f (u :: us)
    | .ann e _, us => stripLazyApp_tren ρ Φ e us
    | .com A r r' φ u b, us => by
        simp only [Tm.tren, stripLazyApp]
        split
        · exact stripLazyApp_tren ρ Φ b us
        · exact (mkApps_tren ρ (.com A r r' φ u b) us).symm
    | .fhcom A r r' φ u b, us => by
        simp only [Tm.tren, stripLazyApp]
        split
        · exact stripLazyApp_tren ρ Φ b us
        · exact (mkApps_tren ρ (.fhcom A r r' φ u b) us).symm
    | .fst p, us => by
        simp only [Tm.tren, stripLazyApp, stripLazyHead_tren ρ Φ p, ← applyBetaSpine_tren]
        congr 1
        cases stripLazyHead Φ p with
        | binOp op _ _ => cases op <;> rfl
        | _ => rfl
    | .snd p, us => by
        simp only [Tm.tren, stripLazyApp, stripLazyHead_tren ρ Φ p, ← applyBetaSpine_tren]
        congr 1
        cases stripLazyHead Φ p with
        | binOp op _ _ => cases op <;> rfl
        | _ => rfl
    | .papp p r, us => by
        simp only [Tm.tren, stripLazyApp, stripLazyHead_tren ρ Φ p, ← applyBetaSpine_tren]
        congr 1
        cases stripLazyHead Φ p <;> first | rfl | rename_in
    | .lam A b, us => applyBetaSpine_tren ρ (.lam A b) us
    | .var _, us | .const _ _, us | .tt, us | .true, us | .false, us | .zero, us | .natLit _, us | .nil, us
    | .base, us | .abort, us | .cEmpty _, us | .cUnit _, us | .cBool _, us | .cNat _, us | .cS1 _, us | .cU _ _, us
    | .succ _, us | .inl _, us | .inr _, us | .inTrunc _, us | .cTrunc _, us | .cList _, us | .lift _, us
    | .quotIn _, us | .inlP _, us | .inrP _, us | .pair _ _, us | .cons _ _, us | .cSum _ _, us | .cPi _ _, us
    | .cSigma _ _, us | .quotEq _ _ _ _, us | .glueP _ _ _ _, us | .coeHit _ _ _ _, us | .emptyRec _ _, us
    | .boolRec _ _ _ _, us | .natRec _ _ _ _, us | .sumRec _ _ _ _, us | .plam _, us | .split _ _ _ _, us
    | .cPathP _ _ _, us | .cGlue _ _ _ _, us | .glueTm _ _ _ _ _ _, us | .unglue _ _ _ _, us | .listRec _ _ _ _, us
    | .loop _, us | .s1Rec _ _ _ _, us | .squash _ _ _, us | .truncRec _ _ _ _, us | .idIn _ _, us
    | .idRec _ _ _ _ _, us | .cId _ _ _, us | .quotTrunc _ _ _ _ _ _, us | .quotRec _ _ _ _ _, us | .cQuot _ _, us
    | .pushoutRec _ _ _ _ _, us | .cPushout _ _ _ _ _, us => by
        simp only [Tm.tren, stripLazyApp, mkApps_tren]

  theorem stripLazyHead_tren (ρ : TRen m n) (Φ : FaceCtx d) : ∀ (t : Tm d n),
      stripLazyHead Φ (t.tren ρ) = (stripLazyHead Φ t).tren ρ
    | .ann e _ => stripLazyHead_tren ρ Φ e
    | .com A r r' φ u b => by
        simp only [Tm.tren, stripLazyHead]
        split
        · exact stripLazyHead_tren ρ Φ b
        · rfl
    | .fhcom A r r' φ u b => by
        simp only [Tm.tren, stripLazyHead]
        split
        · exact stripLazyHead_tren ρ Φ b
        · rfl
    | .app f u => stripLazyApp_tren ρ Φ f [u]
    | .fst p => by
        simp only [Tm.tren, stripLazyHead, stripLazyHead_tren ρ Φ p]
        cases stripLazyHead Φ p with
        | binOp op _ _ => cases op <;> rfl
        | _ => rfl
    | .snd p => by
        simp only [Tm.tren, stripLazyHead, stripLazyHead_tren ρ Φ p]
        cases stripLazyHead Φ p with
        | binOp op _ _ => cases op <;> rfl
        | _ => rfl
    | .papp p r => by
        simp only [Tm.tren, stripLazyHead, stripLazyHead_tren ρ Φ p]
        cases stripLazyHead Φ p <;> first | rfl | rename_in
    | .var _ | .const _ _ | .tt | .true | .false | .zero | .natLit _ | .nil | .base | .abort | .cEmpty _ | .cUnit _
    | .cBool _ | .cNat _ | .cS1 _ | .cU _ _ | .succ _ | .inl _ | .inr _ | .inTrunc _ | .cTrunc _ | .cList _
    | .lift _ | .quotIn _ | .inlP _ | .inrP _ | .pair _ _ | .cons _ _ | .cSum _ _ | .cPi _ _ | .cSigma _ _
    | .quotEq _ _ _ _ | .glueP _ _ _ _ | .coeHit _ _ _ _ | .emptyRec _ _ | .boolRec _ _ _ _ | .natRec _ _ _ _
    | .sumRec _ _ _ _ | .lam _ _ | .plam _ | .split _ _ _ _ | .cPathP _ _ _ | .cGlue _ _ _ _ | .glueTm _ _ _ _ _ _
    | .unglue _ _ _ _ | .listRec _ _ _ _ | .loop _ | .s1Rec _ _ _ _ | .squash _ _ _ | .truncRec _ _ _ _ | .idIn _ _
    | .idRec _ _ _ _ _ | .cId _ _ _ | .quotTrunc _ _ _ _ _ _ | .quotRec _ _ _ _ _ | .cQuot _ _
    | .pushoutRec _ _ _ _ _ | .cPushout _ _ _ _ _ => rfl
end

theorem unfoldConstHeadOnce_tren (ρ : TRen m n) (S : Sig) : ∀ t : Tm d n,
    unfoldConstHeadOnce S (t.tren ρ) = (unfoldConstHeadOnce S t).map fun p => (p.1, p.2.tren ρ)
  | .const c ls => by
      simp only [Tm.tren, unfoldConstHeadOnce]
      split
      · split
        · simp only [Option.map, Tm.closedShiftFast_eq, Tm.closedShift_tren]
        · rfl
      · rfl
  | .app f u => by
      simp only [Tm.tren, unfoldConstHeadOnce, unfoldConstHeadOnce_tren ρ S f]; cases unfoldConstHeadOnce S f <;> rfl
  | .fst p => by
      simp only [Tm.tren, unfoldConstHeadOnce, unfoldConstHeadOnce_tren ρ S p]; cases unfoldConstHeadOnce S p <;> rfl
  | .snd p => by
      simp only [Tm.tren, unfoldConstHeadOnce, unfoldConstHeadOnce_tren ρ S p]; cases unfoldConstHeadOnce S p <;> rfl
  | .papp p r => by
      simp only [Tm.tren, unfoldConstHeadOnce, unfoldConstHeadOnce_tren ρ S p]; cases unfoldConstHeadOnce S p <;> rfl
  | .var _ | .tt | .true | .false | .zero | .natLit _ | .nil | .base | .abort | .cEmpty _ | .cUnit _ | .cBool _
  | .cNat _ | .cS1 _ | .cU _ _ | .succ _ | .inl _ | .inr _ | .inTrunc _ | .cTrunc _ | .cList _ | .lift _
  | .quotIn _ | .inlP _ | .inrP _ | .pair _ _ | .cons _ _ | .cSum _ _ | .cPi _ _ | .cSigma _ _ | .quotEq _ _ _ _
  | .glueP _ _ _ _ | .coeHit _ _ _ _ | .emptyRec _ _ | .boolRec _ _ _ _ | .natRec _ _ _ _ | .sumRec _ _ _ _
  | .lam _ _ | .plam _ | .split _ _ _ _ | .com _ _ _ _ _ _ | .fhcom _ _ _ _ _ _ | .ann _ _ | .cPathP _ _ _
  | .cGlue _ _ _ _ | .glueTm _ _ _ _ _ _ | .unglue _ _ _ _ | .listRec _ _ _ _ | .loop _ | .s1Rec _ _ _ _
  | .squash _ _ _ | .truncRec _ _ _ _ | .idIn _ _ | .idRec _ _ _ _ _ | .cId _ _ _ | .quotTrunc _ _ _ _ _ _
  | .quotRec _ _ _ _ _ | .cQuot _ _ | .pushoutRec _ _ _ _ _ | .cPushout _ _ _ _ _ => rfl

private theorem if_same {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    (if P then true else false) = (if Q then true else false) := by
  by_cases q : Q
  · rw [ite_eq_left q, ite_eq_left (h.2 q)]
  · rw [ite_eq_right q, ite_eq_right fun p => q (h.1 p)]

theorem sameFastHead_tren (h : Undoable ρ) : ∀ t u : Tm d n, sameFastHead (t.tren ρ) (u.tren ρ) = sameFastHead t u
  | .const _ _, u => by cases u <;> rfl
  | .var x, u => by
      cases u with
      | var y => exact if_same (h.inj _ _)
      | _ => rfl
  | .app f _, u => by
      cases u with
      | binOp op g _ => cases op <;> first | rfl | exact sameFastHead_tren h f g
      | _ => rfl
  | .fst p, u => by
      cases u with
      | unOp op q => cases op <;> first | rfl | exact sameFastHead_tren h p q
      | _ => rfl
  | .snd p, u => by
      cases u with
      | unOp op q => cases op <;> first | rfl | exact sameFastHead_tren h p q
      | _ => rfl
  | .papp p _, u => by
      cases u with
      | dim1 op q _ => cases op; exact sameFastHead_tren h p q
      | _ => rfl
  | .com _ _ _ _ _ _, u | .fhcom _ _ _ _ _ _, u | .s1Rec _ _ _ _, u => by
      cases u <;> first | rfl | (exact if_same (by simp only [h.tm_inj, h.ty_inj, h.lift.ty_inj]))
  | .natRec _ _ _ _, u | .listRec _ _ _ _, u | .truncRec _ _ _ _, u | .idRec _ _ _ _ _, u | .quotRec _ _ _ _ _, u
  | .pushoutRec _ _ _ _ _, u => by
      cases u <;> first
        | rfl
        | (exact if_same (by
            simp only [TRen.lift2, TRen.lift3, h.tm_inj, h.ty_inj, h.lift.ty_inj, h.lift.tm_inj, h.lift.lift.tm_inj,
            h.lift.lift.ty_inj, h.lift.lift.lift.tm_inj]))
  | .coeHit A _ _ _, u => by
      cases u with
      | coeHit B _ _ _ =>
          cases A with
          | unOp op _ =>
              cases B with
              | unOp op' _ => cases op <;> cases op' <;> first | rfl | exact if_same (by simp only [h.ty_inj])
              | _ => cases op <;> rfl
          | _ =>
              cases B with
              | unOp op' _ => cases op' <;> rfl
              | _ => first | rfl | exact if_same (by simp only [TRen.lift2, h.tm_inj, h.ty_inj, h.lift.lift.ty_inj])
      | _ =>
          cases A with
          | unOp op _ => cases op <;> rfl
          | _ => rfl
  | .tt, u | .true, u | .false, u | .zero, u | .natLit _, u | .nil, u | .base, u | .abort, u | .cEmpty _, u
  | .cUnit _, u | .cBool _, u | .cNat _, u | .cS1 _, u | .cU _ _, u | .succ _, u | .inl _, u | .inr _, u
  | .inTrunc _, u | .cTrunc _, u | .cList _, u | .lift _, u | .quotIn _, u | .inlP _, u | .inrP _, u | .pair _ _, u
  | .cons _ _, u | .cSum _ _, u | .cPi _ _, u | .cSigma _ _, u | .quotEq _ _ _ _, u | .glueP _ _ _ _, u
  | .emptyRec _ _, u | .boolRec _ _ _ _, u | .sumRec _ _ _ _, u | .lam _ _, u | .plam _, u | .split _ _ _ _, u
  | .ann _ _, u | .cPathP _ _ _, u | .cGlue _ _ _ _, u | .glueTm _ _ _ _ _ _, u | .unglue _ _ _ _, u | .loop _, u
  | .squash _ _ _, u | .idIn _ _, u | .cId _ _ _, u | .quotTrunc _ _ _ _ _ _, u | .cQuot _ _, u
  | .cPushout _ _ _ _ _, _ => rfl

variable [cmp : GlueCmp]

theorem headTy_tren (hc : cmp.head = .terms) (h : Renames ρ Δ Γ) (fuel : Nat) (S : Sig) (Φ : FaceCtx d) (A : Ty d n) :
    headTy fuel S Φ Δ (A.tren ρ) = (headTy fuel S Φ Γ A).map (Ty.tren ρ) := by
  simp only [headTy, hc]; exact (whnfTy_tren S fuel).map h Φ rfl

theorem headTm_tren (hc : cmp.head = .terms) (h : Renames ρ Δ Γ) (fuel : Nat) (u : Bool) (S : Sig) (Φ : FaceCtx d) (t : Tm d n) :
    headTm fuel u S Φ Δ (t.tren ρ) = (headTm fuel u S Φ Γ t).map (Tm.tren ρ) := by
  simp only [headTm, hc]; exact (whnfTm_tren S fuel u).map h Φ rfl

theorem headTm_tren_ok (hc : cmp.head = .terms) (fuel : Nat) (S : Sig) (u : Bool) :
    TmOk (fun {_ _} Φ Γ t => headTm fuel u S Φ Γ t) :=
  ⟨fun h Φ _ _ e => by subst e; exact headTm_tren hc h fuel u S Φ _⟩

private theorem convTyDirectCore_tren (hc : cmp.head = .terms) (hC : CallsOk cty ctm cneut) (h : Renames ρ Δ Γ) (fuel : Nat) (S : Sig)
    (Φ : FaceCtx d) (A B : Ty d n) :
    convTyDirectCore fuel S cty ctm cneut Φ Δ (A.tren ρ) (B.tren ρ) = convTyDirectCore fuel S cty ctm cneut Φ Γ A B := by
  refine CheckOutcome.bind_same (headTy_tren hc h fuel S Φ A) fun A => CheckOutcome.bind_same (headTy_tren hc h fuel S Φ B) fun B => ?_
  simp only [h.ty_inj]
  split
  · rfl
  · cases A with
    | sum A1 A2 => cases B <;> first | rfl | (same_calls hC h; done)
    | unOp op A => cases B with
      | unOp op' B => cases op <;> cases op' <;> first | rfl | (same_calls hC h; done)
      | _ => cases op <;> rfl
    | id A a b => cases B <;> first | rfl | (same_calls hC h; done)
    | quot A R => cases B <;> first | rfl | (same_calls hC h; done)
    | pushout _ _ _ _ _ => cases B <;> first | rfl | (same_calls hC h; done)
    | binder op A1 A2 => cases B with
      | binder op' B1 B2 => cases op <;> cases op' <;> first | rfl | (same_calls hC h; done)
      | _ => cases op <;> rfl
    | pathP A a b => cases B <;> first | rfl | (same_calls hC h; done)
    | leaf a => cases B with
      | leaf b => cases a <;> cases b <;> rfl
      | _ => cases a <;> rfl
    | glue φ T e A => cases B with
      | glue φ' T' e' A' => simp only [Ty.tren]; split <;> first | rfl | (same_calls hC h; done)
      | _ => rfl
    | el a => cases B with
      | el b =>
          have hn := neutBool_tren hC h Φ a b
          cases a with
          | split φ1 a1 φ2 a2 => same_calls hC h
          | _ =>
              cases b with
              | split _ _ _ _ => same_calls hC h
              | _ => exact hn
      | _ => rfl

/-! ## The steps -/

private theorem convTyDirect_tren (hc : cmp.head = .terms) (hC : CallsOk cty ctm cneut) {cty' : ConvTyFn} {ctm' : ConvTmFn}
    {cneut' : ConvNeutFn} (hC' : CallsOk cty' ctm' cneut') (h : Renames ρ Δ Γ) (fast : Bool) (fuel : Nat) (S : Sig) (Φ : FaceCtx d)
    (A B : Ty d n) :
    convTyDirect fast fuel S cty cty' ctm ctm' cneut cneut' Φ Δ (A.tren ρ) (B.tren ρ) =
      convTyDirect fast fuel S cty cty' ctm ctm' cneut cneut' Φ Γ A B := by
  have core := convTyDirectCore_tren hc hC h fuel S Φ A B
  cases A with
  | el a =>
      cases B with
      | el b =>
          have core' := convTyDirectCore_tren hc hC' h fuel S Φ (.el a) (.el b)
          simp only [Ty.tren] at core core'
          simp only [Ty.tren, convTyDirect, stripLazyHead_tren, h.tm_inj, sameFastHead_tren h.back, core, core', neutBool_tren hC h]
      | _ => exact core
  | _ => exact core

omit cmp in
theorem branches_same {α : Type} {f f' : α → CheckOutcome Bool} (h : ∀ x, f' x = f x) (xs : List α) :
    convBranches xs f' = convBranches xs f := congrArg _ (funext h)

theorem convTyStep_tren (hc : cmp.head = .terms) (hC : CallsOk cty ctm cneut) {cty' : ConvTyFn} {ctm' : ConvTmFn}
    {cneut' : ConvNeutFn} (hC' : CallsOk cty' ctm' cneut') (h : Renames ρ Δ Γ) (fast : Bool) (fuel : Nat) (S : Sig) (Φ : FaceCtx d)
    (A B : Ty d n) :
    convTyStep fast fuel S cty cty' ctm ctm' cneut cneut' Φ Δ (A.tren ρ) (B.tren ρ) =
      convTyStep fast fuel S cty cty' ctm ctm' cneut cneut' Φ Γ A B := by
  simp only [convTyStep, h.ty_inj, convTyDirect_tren hc hC hC' h]
  split
  · rfl
  · split
    · rfl
    · refine branches_same (fun θ => ?_) _
      refine hC.ty (ρ := ρ) ?_ _ (by rename_in) (by rename_in)
      rw [Ctx.dsubstFast_eq, Ctx.dsubstFast_eq]
      exact h.dsubst _

end
end Feijoa.Kernel
