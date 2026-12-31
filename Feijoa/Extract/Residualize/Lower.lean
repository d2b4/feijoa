import Feijoa.Extract.Residualize.Reshape
import Feijoa.Extract.Residualize.LowerDefs

namespace Feijoa.Extract

open Feijoa.Syntax
open Feijoa.Rules

theorem expectIR_ok {n : Nat} {irΓ : List IRTy} {T : IRTy} {res : LowerRes n irΓ}
    {e : IRExpr irΓ T} (h : expectIR T res = .ok e) :
    res = { ty := res.ty, irTy := some T, expr := .kept e } := by
  cases res with
  | mk rty rir rex =>
      cases rex with
      | erased => simp [expectIR] at h
      | kept e' =>
          rename_i T'
          simp only [expectIR] at h
          by_cases hT : T' = T
          · subst hT
            simp only [↓reduceDIte, Except.ok.injEq] at h
            subst h; rfl
          · simp [hT] at h

/-- Soundness predicate for a lowered result `res` of term `t : T_true` in context `ec`. -/
def LowerSound (S : Sig) {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy}
    (ec : ECtx n Γ irΓ) (t : Tm 0 n) (T_true : Ty 0 n)
    (expected : Option (Ty 0 n)) (res : LowerRes n irΓ) : Prop :=
  res.irTy = eraseTyOpt res.ty ∧
  TyEq S [] Γ res.ty T_true ∧
  (∀ E, expected = some E → res.ty = E) ∧
  (∀ γ ρ, SubExtRel S ec γ ρ →
    ExtRelSh S (res.ty.tsubst γ) (t.tsubst γ) (eraseShape res.ty) res.irTy (res.expr.eval ρ))

theorem LowerRes.retype_sound {S : Sig} (hSig : SigWf S)
    {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy} {ec : ECtx n Γ irΓ}
    {t : Tm 0 n} {T_true D : Ty 0 n} {exp expected : Option (Ty 0 n)} {res out : LowerRes n irΓ}
    (hRes : LowerSound S ec t T_true exp res) (hD : TyEq S [] Γ T_true D)
    (hExp : ∀ E, expected = some E → D = E) (h : res.retype D = .ok out) :
    LowerSound S ec t T_true expected out := by
  obtain ⟨hIr, hTyEq, _, hRel⟩ := hRes
  have hrD : TyEq S [] Γ res.ty D := hTyEq.trans hD
  -- the relation at the type `D`, with the shape of the result's own type
  have hRelD : ∀ γ ρ, SubExtRel S ec γ ρ →
      ExtRelSh S (D.tsubst γ) (t.tsubst γ) (eraseShape res.ty) res.irTy (res.expr.eval ρ) := fun γ ρ hρ =>
    ExtRelSh.conv (hrD.tsubst .nil hρ.subValid) (hRel γ ρ hρ)
  have hShapes : ∀ γ ρ, SubExtRel S ec γ ρ →
      HasShape S (D.tsubst γ) (eraseShape res.ty) ∧ HasShape S (D.tsubst γ) (eraseShape D) := fun γ ρ hρ => by
    have hEq := hrD.tsubst .nil hρ.subValid
    have hwf := hEq.tyWfs hSig
    exact ⟨(hasShape_eraseShape hSig res.ty γ hwf.1).conv hEq, hasShape_eraseShape hSig D γ hwf.2⟩
  unfold LowerRes.retype at h
  split at h
  · next hEr =>
      cases h
      refine ⟨by simp only [eraseTyOpt, hEr, EShape.toIR], hD.sym, hExp, fun γ ρ hρ => ?_⟩
      dsimp only
      rw [hEr]
      exact (hRelD γ ρ hρ).hasType
  · split at h
    · next hAg =>
        split at h
        · next hT =>
            cases h
            refine ⟨rfl, hD.sym, hExp, fun γ ρ hρ => ?_⟩
            obtain ⟨h1, h2⟩ := hShapes γ ρ hρ
            have hR := (ExtRelSh.agrees hSig hAg h1 h2 _ _ _).mp (hRelD γ ρ hρ)
            cases res with
            | mk rty rir rex =>
                dsimp only at hT hR ⊢
                cases hT
                exact hR
        · cases h
    · split at h
      · cases h
      · next T e he =>
          split at h
          · next hT =>
              cases h
              refine ⟨hT.symm, hD.sym, hExp, fun γ ρ hρ => ?_⟩
              obtain ⟨h1, h2⟩ := hShapes γ ρ hρ
              have hR := hRelD γ ρ hρ
              refine Recast.part_sound hSig (EShape.recast_sound hSig _) he ρ h1 h2 hR.hasType fun T0 e0 h0 => ?_
              obtain ⟨rty, rir, rex⟩ := res
              cases rex with
              | erased => cases h0
              | kept e1 => cases h0; exact hR
          · cases h

theorem finishLower_sound {S : Sig} (hSig : SigWf S) {fuel : Nat}
    {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy} {ec : ECtx n Γ irΓ}
    {t : Tm 0 n} {T_true : Ty 0 n} (expected : Option (Ty 0 n))
    (hExp : ∀ E, expected = some E → T_true = E)
    {res out : LowerRes n irΓ}
    (hRes : LowerSound S ec t T_true none res)
    (hFin : finishLower fuel S Γ expected res = .ok out) :
    LowerSound S ec t T_true expected out := by
  unfold finishLower at hFin
  cases expected with
  | none =>
      dsimp only at hFin
      split at hFin
      · cases hFin
      · next D hN =>
          have hEq := (extNormTy_sound hSig hN (hRes.2.1.tyWfs hSig).1).1
          exact LowerRes.retype_sound hSig hRes (hRes.2.1.sym.trans hEq) (fun _ h => nomatch h) hFin
  | some E =>
      cases hExp E rfl
      exact LowerRes.retype_sound hSig hRes (.refl (hRes.2.1.tyWfs hSig).2) (fun _ h => by cases h; rfl) hFin

/-- It is enough to lower a term that `t` equals. -/
theorem lowerSound_of_tmEq {S : Sig} (hSig : SigWf S)
    {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy} {ec : ECtx n Γ irΓ}
    {t t' : Tm 0 n} {T_true : Ty 0 n} {exp : Option (Ty 0 n)} {res : LowerRes n irΓ}
    (heq : TmEq S [] Γ t t' T_true) (hS : LowerSound S ec t' T_true exp res) :
    LowerSound S ec t T_true exp res := by
  obtain ⟨hIr, hRTy, hRExp, hRRel⟩ := hS
  refine ⟨hIr, hRTy, hRExp, fun γ ρ hρ => ?_⟩
  have h := (heq.conv hRTy.sym).tsubst .nil hρ.subValid
  exact ExtRelSh.expand hSig (h.hasTypes hSig).1 h (hRRel γ ρ hρ)

theorem tyEq_closedShift {S : Sig} {d n : Nat} {Γ : Ctx d n}
    {A B : Ty 0 0} (hΓ : CtxWf S [] Γ) (h : TyEq S [] .nil A B) :
    TyEq S [] Γ (A.closedShift (d := d) (n := n)) (B.closedShift (d := d) (n := n)) := by
  unfold Ty.closedShift
  exact (h.dsubst DSub.closed).tren hΓ (fun x => Fin.elim0 x)

theorem lowerRes_ir_extRelSh {S : Sig}
    {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy} {ec : ECtx n Γ irΓ}
    {t : Tm 0 n} {T_true : Ty 0 n} {exp : Option (Ty 0 n)} {res : LowerRes n irΓ}
    {T : IRTy} {e : IRExpr irΓ T}
    (hS : LowerSound S ec t T_true exp res) (hEx : expectIR T res = .ok e)
    {γ : TSub 0 0 n} {ρ : EnvIR irΓ} (hρ : SubExtRel S ec γ ρ) :
    ExtRelSh S (T_true.tsubst γ) (t.tsubst γ) (eraseShape res.ty) (some T) (e.eval ρ) := by
  obtain ⟨_, hTyEq, _, hRel⟩ := hS
  have hEq := expectIR_ok hEx
  have hConv := ExtRelSh.conv (hTyEq.tsubst .nil hρ.subValid) (hRel γ ρ hρ)
  rw [hEq] at hConv
  exact hConv

theorem extRelSh_erased {S : Sig} {n : Nat} {A : Ty 0 0} {B : Ty 0 n} {t : Tm 0 0}
    (hEr : eraseTyOpt B = none) (ht : HasType S [] .nil t A) :
    ExtRelSh S A t (eraseShape B) none () := by
  rw [eraseShape_eq_erased_of_toIR_none hEr]; exact ht

end Feijoa.Extract
