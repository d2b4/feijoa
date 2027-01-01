import Feijoa.Kernel.Eval.Base

/-! # The normalizers never report an error

`Kernel.whnfTy` and `Kernel.whnfTm` give a normal form or run out of fuel. The proof goes through the
rules once for all evaluators that they can be given. -/

namespace Feijoa.Kernel

open Feijoa.Syntax

/-- The outcome is a value, or the fuel ran out. -/
def CheckOutcome.NoError {α : Type} (o : CheckOutcome α) : Prop := ∀ e, o ≠ .error e

namespace CheckOutcome.NoError

theorem ok {α : Type} (a : α) : (CheckOutcome.ok a).NoError := fun _ h => nomatch h
theorem outOfFuel {α : Type} (s : FuelStage) : (.outOfFuel s : CheckOutcome α).NoError :=
  fun _ h => nomatch h

theorem bind {α β : Type} {o : CheckOutcome α} {f : α → CheckOutcome β} (ho : o.NoError)
    (hf : ∀ a, (f a).NoError) : (o.bind f).NoError := by
  cases o with
  | ok a => exact hf a
  | error e => exact absurd rfl (ho e)
  | outOfFuel s => exact .outOfFuel s

theorem ite {α : Type} {c : Prop} [Decidable c] {a b : CheckOutcome α} (ha : a.NoError)
    (hb : b.NoError) : (if c then a else b).NoError := by split <;> assumption

end CheckOutcome.NoError

open CheckOutcome (NoError)

section
variable {d n : Nat} {w : Ty d n → CheckOutcome (Ty d n)}

theorem decodeIfF3Ty_noError (hw : ∀ A, (w A).NoError) (A : Ty d n) : (decodeIfF3Ty w A).NoError := by
  cases A <;> first | exact .ok _ | exact hw _

theorem synthNeutralTyWith_noError (hw : ∀ A, (w A).NoError) (S : Sig) (Γ : Ctx d n) (t : Tm d n) :
    (synthNeutralTyWith w S Γ t).NoError := by
  fun_induction synthNeutralTyWith w S Γ t <;> first
    | exact .ok _
    | (rename_i ih
       refine .bind (ih hw) fun o => ?_
       cases o with
       | none => exact .ok _
       | some T => refine .bind (decodeIfF3Ty_noError hw T) fun A => ?_; split <;> exact .ok _)

variable {v : FaceCtx d → Tm d n → CheckOutcome (Tm d n)}

theorem whnfFacesWith_noError (hv : ∀ Φ t, (v Φ t).NoError) (all : Bool) (k : DataKind) (Φ₀ Φ : FaceCtx d)
    (u u' : Tm d n) : ∀ φ, (whnfFacesWith v all k Φ₀ Φ u u' φ).NoError
  | .cor φ1 φ2 =>
      .ite (whnfFacesWith_noError hv all k Φ₀ Φ u u' φ2) <| .ite (whnfFacesWith_noError hv all k Φ₀ Φ u u' φ1) <|
        (whnfFacesWith_noError hv all k Φ₀ Φ u u' φ1).bind fun
          | none => .ok _
          | some _ => (whnfFacesWith_noError hv all k Φ₀ Φ u u' φ2).bind fun _ => by
              split <;> exact .ok _
  | .ceq _ _ | .cand _ _ | .call _ => .ite ((hv _ _).bind fun _ => .ok _) (.ok _)

theorem whnfSideWith_noError [cmp : GlueCmp] (hv : ∀ Φ t, (v Φ t).NoError) (k : DataKind) (Φ : FaceCtx d)
    (u : Tm d n) (φ : Cof d) : (whnfSideWith v k Φ u φ).NoError :=
  (hv _ _).bind fun _ => by
    split
    · exact .ite (.ok _) ((whnfFacesWith_noError hv _ k _ Φ u _ _).bind fun _ => .ok _)
    · exact .ok _

theorem sameOnFace_noError (hv : ∀ Φ t, (v Φ t).NoError) (Φ : FaceCtx d) (e e' : Tm d n) :
    ∀ φ, (sameOnFace v Φ e e' φ).NoError
  | .cor φ1 φ2 =>
      (sameOnFace_noError hv Φ e e' φ1).bind fun _ => .ite (sameOnFace_noError hv Φ e e' φ2) (.ok _)
  | .ceq _ _ | .cand _ _ | .call _ =>
      .ite (.ok _) ((hv _ _).bind fun _ => (hv _ _).bind fun _ => .ok _)

end

section
variable {wTy : {d n : Nat} → FaceCtx d → Ctx d n → Ty d n → CheckOutcome (Ty d n)}
  {wTm : {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → CheckOutcome (Tm d n)}

theorem normTyWith_noError (hTy : ∀ {d n} (Φ : FaceCtx d) (Γ : Ctx d n) A, (wTy Φ Γ A).NoError)
    (hTm : ∀ {d n} (Φ : FaceCtx d) (Γ : Ctx d n) t, (wTm Φ Γ t).NoError) :
    ∀ (f : Nat) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A : Ty d n),
      (normTyWith wTy wTm f Φ Γ A).NoError
  | 0, _, _, _, _, _ => .outOfFuel _
  | f + 1, _, _, Φ, Γ, A => by
      have ih := @normTyWith_noError hTy hTm f
      refine (hTy Φ Γ A).bind fun A' => ?_
      split <;> repeat' first
        | exact .ok _
        | refine .bind (ih _ _ _) fun _ => ?_
        | refine .bind (hTm _ _ _) fun _ => ?_

theorem ifSameGlue_noError [cmp : GlueCmp]
    (hTy : ∀ {d n} (Φ : FaceCtx d) (Γ : Ctx d n) A, (wTy Φ Γ A).NoError)
    (hTm : ∀ {d n} (Φ : FaceCtx d) (Γ : Ctx d n) t, (wTm Φ Γ t).NoError) (f : Nat) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (φ : Cof d) (e : Tm d n) (B : Ty d n) (φ' : Cof d) (e' : Tm d n)
    (B' : Ty d n) {α : Type} {yes no : Unit → CheckOutcome α} (hy : (yes ()).NoError)
    (hn : (no ()).NoError) : (ifSameGlue wTy wTm f Φ Γ φ e B φ' e' B' yes no).NoError := by
  unfold ifSameGlue
  split
  · exact .ite hy hn
  all_goals
    refine .bind ?_ fun _ => .ite hy hn
    unfold sameGlueWith sameEquivWith
    exact .ite (.ok _) (.bind (.ite (.ite (.ok _) (sameOnFace_noError (hTm · Γ ·) _ _ _ _)) (.ok _))
      fun _ => .ite (.ite (.ok _) ((normTyWith_noError hTy hTm _ _ _ _).bind fun _ =>
        (normTyWith_noError hTy hTm _ _ _ _).bind fun _ => .ok _)) (.ok _))

end

section
variable [cmp : GlueCmp]
  {wTy : {d n : Nat} → FaceCtx d → Ctx d n → Ty d n → CheckOutcome (Ty d n)}
  {wTm : Bool → {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → CheckOutcome (Tm d n)}
  (hTy : ∀ {d n} (Φ : FaceCtx d) (Γ : Ctx d n) A, (wTy Φ Γ A).NoError)
  (hTm : ∀ u {d n} (Φ : FaceCtx d) (Γ : Ctx d n) t, (wTm u Φ Γ t).NoError)
  {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)

local macro "no_error" hTy:ident hTm:ident : tactic => `(tactic| repeat' first
  | exact .ok _
  | exact $hTm _ _ _ _
  | exact $hTy _ _ _
  | refine .ite ?_ ?_
  | refine .bind ($hTm _ _ _ _) fun _ => ?_
  | refine .bind ($hTy _ _ _) fun _ => ?_
  | refine .bind (synthNeutralTyWith_noError ($hTy _ _) _ _ _) fun _ => ?_
  | refine .bind (decodeIfF3Ty_noError ($hTy _ _) _) fun _ => ?_
  | refine .bind (whnfSideWith_noError (fun Φ t => $hTm _ Φ _ t) _ _ _ _) fun _ => ?_
  | refine ifSameGlue_noError $hTy ($hTm _) _ _ _ _ _ _ _ _ _ ?_ ?_
  | split)

include hTy hTm

omit cmp in
theorem stepTy_noError (A : Ty d n) : (stepTy wTy wTm Φ Γ A).NoError := by
  unfold stepTy
  no_error hTy hTm

omit cmp in
theorem elimTm_noError (u : Bool) (S : Sig) (t x : Tm d n) : (elimTm wTy wTm u S Φ Γ t x).NoError := by
  unfold elimTm
  no_error hTy hTm

theorem stepTm_noError (f : Nat) (u : Bool) (S : Sig) (t : Tm d n) :
    (stepTm f wTy wTm u S Φ Γ t).NoError := by
  unfold stepTm
  split <;> first
    | exact .bind (hTm _ _ _ _) fun _ => elimTm_noError hTy hTm _ _ _ _ _ _
    | ((try dsimp only); no_error hTy hTm)

end

mutual
  theorem whnfTy_noError [cmp : GlueCmp] : ∀ (f : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d)
      (Γ : Ctx d n) (A : Ty d n), (whnfTy f S Φ Γ A).NoError
    | 0, _, _, _, _, _, _ => .outOfFuel _
    | f + 1, S, _, _, Φ, Γ, A => by
        rw [whnfTy]
        exact stepTy_noError (fun Φ Γ A => whnfTy_noError f S Φ Γ A)
          (fun u _ _ Φ Γ t => whnfTm_noError f u S Φ Γ t) Φ Γ A

  theorem whnfTm_noError [cmp : GlueCmp] : ∀ (f : Nat) (u : Bool) (S : Sig) {d n : Nat} (Φ : FaceCtx d)
      (Γ : Ctx d n) (t : Tm d n), (whnfTm f u S Φ Γ t).NoError
    | 0, _, _, _, _, _, _, _ => .outOfFuel _
    | f + 1, u, S, _, _, Φ, Γ, t => by
        rw [whnfTm]
        exact stepTm_noError (fun Φ Γ A => whnfTy_noError f S Φ Γ A)
          (fun u _ _ Φ Γ t => whnfTm_noError f u S Φ Γ t) Φ Γ f u S t
end

end Feijoa.Kernel
