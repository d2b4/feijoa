import Feijoa.Extract.Residualize.ExtRel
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
  (∀ E, expected = some E → E.isF2Skeleton = true → res.ty = E) ∧
  (∀ γ ρ, SubExtRel S ec γ ρ →
    ExtRelSh S (res.ty.tsubst γ) (t.tsubst γ) (eraseShape res.ty) res.irTy (res.expr.eval ρ))

theorem finishLower_sound {S : Sig} (hSig : SigWf S)
    {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy} {ec : ECtx n Γ irΓ}
    {t : Tm 0 n} {T_true : Ty 0 n} (expected : Option (Ty 0 n))
    (hExp : ∀ E, expected = some E → T_true = E)
    {res out : LowerRes n irΓ}
    (hRes : LowerSound S ec t T_true none res)
    (hFin : finishLower expected res = .ok out) :
    LowerSound S ec t T_true expected out := by
  obtain ⟨hIr, hTyEq, _, hRel⟩ := hRes
  cases expected with
  | none =>
      simp only [finishLower, Except.ok.injEq] at hFin
      subst hFin
      exact ⟨hIr, hTyEq, (fun _ h _ => by cases h), hRel⟩
  | some E =>
      simp only [finishLower] at hFin
      obtain ⟨shE, hEraseE, h1⟩ := except_ok_bind hFin
      by_cases hSh : eraseShape res.ty = shE
      · simp only [hSh, ↓reduceIte] at h1
        by_cases heq : res.irTy = shE.toIR
        · simp only [heq, ↓reduceDIte, Except.ok.injEq] at h1
          subst h1
          have hTE : T_true = E := hExp E rfl
          subst T_true
          have hShE : shE = eraseShape E := (eraseCoreShape_ok_eq hEraseE).1
          refine ⟨by dsimp only; rw [hShE]; rfl, .refl (hTyEq.tyWfs hSig).2, fun _ hE _ => by cases hE; rfl, ?_⟩
          intro γ ρ hρ
          have hRel0 := hRel γ ρ hρ
          have hTySub : TyEq S [] .nil (res.ty.tsubst γ) (E.tsubst γ) := hTyEq.tsubst .nil hρ.subValid
          have hConv := ExtRelSh.conv hTySub hRel0
          rw [hSh, hShE] at hConv
          cases res with
          | mk rty rir rex =>
              dsimp only at heq hConv ⊢
              cases heq
              exact hConv
        · simp [heq] at h1
      · simp [hSh] at h1

theorem _root_.Feijoa.Rules.TyEq.dsubst1_closed {S : Sig} {n : Nat} {Γ : Ctx 0 n} {A B : Ty 1 n}
    (h : TyEq S [] Γ.dshift A B) (q : Dim 0) : TyEq S [] Γ (A.dsubst1 q) (B.dsubst1 q) := by
  have h0 := h.dsubst (DSub.single q)
  simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id] at h0
  exact h0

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
