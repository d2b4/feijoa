import Feijoa.Kernel.Eval.Head
import Feijoa.Kernel.Eval.Sound
import Feijoa.Kernel.Eval.Shared.EvalSound
import Feijoa.Kernel.Eval.Shared.EvalMono

/-!
# What the callers of `headTm` and `headTy` need

Each theorem holds for both evaluators. Those about the one that shares follow from its agreement with
`Kernel.whnfTm` (`Shared.whnfTm_ok`, `Shared.whnfTm_of_ok`), so nothing about typing is proved twice.
-/

namespace Feijoa.Kernel

open Feijoa.Syntax
open Feijoa.Rules

section
variable [cmp : GlueCmp] {S : Sig} {d n f : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {u : Bool}

/-- Every answer is an answer of `whnfTm`. -/
theorem headTm_ok {t r : Tm d n} (h : headTm f u S Φ Γ t = .ok r) : ∃ F, whnfTm F u S Φ Γ t = .ok r := by
  unfold headTm at h
  split at h
  · exact Shared.whnfTm_ok h
  · exact ⟨f, h⟩

/-- Every answer is an answer of `whnfTy`. -/
theorem headTy_ok {A B : Ty d n} (h : headTy f S Φ Γ A = .ok B) : ∃ F, whnfTy F S Φ Γ A = .ok B := by
  unfold headTy at h
  split at h
  · exact Shared.whnfTy_ok h
  · exact ⟨f, h⟩

/-- What `whnfTm` decides, `headTm` decides in the same way, with the same fuel. -/
theorem whnfTm_le_headTm (t : Tm d n) : OutcomeLe (whnfTm f u S Φ Γ t) (headTm f u S Φ Γ t) := by
  unfold headTm
  split
  · exact (Shared.whnfTm_right t).le
  · exact .refl _

/-- What `whnfTy` decides, `headTy` decides in the same way, with the same fuel. -/
theorem whnfTy_le_headTy (A : Ty d n) : OutcomeLe (whnfTy f S Φ Γ A) (headTy f S Φ Γ A) := by
  unfold headTy
  split
  · exact ((Shared.agree f).ty 3 S Φ Γ A).2
  · exact .refl _

/-- What `headTy` decides, `whnfTy` decides in the same way with enough fuel. -/
theorem headTy_ev_whnfTy (A : Ty d n) : OutcomeEv (headTy f S Φ Γ A) fun F => whnfTy F S Φ Γ A := by
  unfold headTy
  split
  · exact ((Shared.agree f).ty 3 S Φ Γ A).1
  · exact ⟨f, fun _ hle => whnfTy_mono hle S Φ Γ A⟩

theorem headTm_of_ok {t r : Tm d n} (h : whnfTm f u S Φ Γ t = .ok r) : headTm f u S Φ Γ t = .ok r :=
  (whnfTm_le_headTm t).ok_eq h

theorem headTy_of_ok {A B : Ty d n} (h : whnfTy f S Φ Γ A = .ok B) : headTy f S Φ Γ A = .ok B :=
  (whnfTy_le_headTy A).ok_eq h

theorem headTm_noError (t : Tm d n) : (headTm f u S Φ Γ t).NoError := by
  unfold headTm
  split
  · exact (Shared.whnfTm_right t).noError
  · exact whnfTm_noError f u S Φ Γ t

theorem headTy_sound (hSig : SigWf S) (fuel : Nat) {A A' : Ty d n} (hA : TyWf S Φ Γ A)
    (h : headTy fuel S Φ Γ A = .ok A') : TyEq S Φ Γ A A' ∧ TyWf S Φ Γ A' :=
  have ⟨F, h⟩ := headTy_ok h
  whnfTy_sound hSig F hA h

theorem headTm_sound (hSig : SigWf S) (fuel : Nat) (unfoldConst : Bool) {t t' : Tm d n} {T : Ty d n}
    (ht : HasType S Φ Γ t T) (h : headTm fuel unfoldConst S Φ Γ t = .ok t') :
    TmEq S Φ Γ t t' T ∧ HasType S Φ Γ t' T :=
  have ⟨F, h⟩ := headTm_ok h
  whnfTm_sound hSig F unfoldConst ht h

end

/-! ## Two ways of evaluating -/

section
variable {c₁ c₂ : GlueCmp}

/-- What `c₁` decides, `c₂` decides in the same way with the same fuel or more. -/
theorem headTm_le [hc : GlueCmp.HeadLe c₁ c₂] {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (u : Bool) (S : Sig)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n) :
    OutcomeLe (headTm (cmp := c₁) f₁ u S Φ Γ t) (headTm (cmp := c₂) f₂ u S Φ Γ t) := by
  cases h₁ : c₁.head with
  | terms =>
      simp only [headTm, h₁]
      exact (whnfTm_le hle u S Φ Γ t).trans (whnfTm_le_headTm (cmp := c₂) t)
  | shared =>
      simp only [headTm, h₁, hc.head h₁]
      exact Shared.whnfTm_le hle t

theorem headTy_le [hc : GlueCmp.HeadLe c₁ c₂] {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A : Ty d n) :
    OutcomeLe (headTy (cmp := c₁) f₁ S Φ Γ A) (headTy (cmp := c₂) f₂ S Φ Γ A) := by
  cases h₁ : c₁.head with
  | terms =>
      simp only [headTy, h₁]
      exact (whnfTy_le hle S Φ Γ A).trans (whnfTy_le_headTy (cmp := c₂) A)
  | shared =>
      simp only [headTy, h₁, hc.head h₁]
      exact Shared.whnfTy_le hle A

/-- What `c₁` decides, `c₂` decides in the same way with enough fuel, whichever evaluators they use. -/
theorem headTm_ev [GlueCmp.SameGlue c₁ c₂] (f : Nat) (u : Bool) (S : Sig) {d n : Nat} (Φ : FaceCtx d)
    (Γ : Ctx d n) (t : Tm d n) :
    OutcomeEv (headTm (cmp := c₁) f u S Φ Γ t) fun F => headTm (cmp := c₂) F u S Φ Γ t := by
  cases h : headTm (cmp := c₁) f u S Φ Γ t with
  | ok r =>
      have ⟨F, hF⟩ := headTm_ok (cmp := c₁) h
      exact ⟨F, fun _ hle => headTm_of_ok (cmp := c₂) ((whnfTm_le hle u S Φ Γ t).ok_eq hF)⟩
  | error e => exact absurd h (headTm_noError (cmp := c₁) t e)
  | outOfFuel s => exact .outOfFuel _ _

theorem headTy_ev [GlueCmp.SameGlue c₁ c₂] (f : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d)
    (Γ : Ctx d n) (A : Ty d n) :
    OutcomeEv (headTy (cmp := c₁) f S Φ Γ A) fun F => headTy (cmp := c₂) F S Φ Γ A := by
  have ⟨F, h⟩ := headTy_ev_whnfTy (cmp := c₁) (f := f) (S := S) (Φ := Φ) (Γ := Γ) A
  exact ⟨F, fun F' hF => (h F' hF).trans
    ((whnfTy_le (Nat.le_refl F') S Φ Γ A).trans (whnfTy_le_headTy (cmp := c₂) A))⟩

end

section
variable [cmp : GlueCmp]

theorem headTy_mono {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (A : Ty d n) : OutcomeLe (headTy f₁ S Φ Γ A) (headTy f₂ S Φ Γ A) := headTy_le hle S Φ Γ A

theorem headTm_mono {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (u : Bool) (S : Sig) {d n : Nat} (Φ : FaceCtx d)
    (Γ : Ctx d n) (t : Tm d n) : OutcomeLe (headTm f₁ u S Φ Γ t) (headTm f₂ u S Φ Γ t) :=
  headTm_le hle u S Φ Γ t

theorem headTy_mono_ok {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A A' : Ty d n} (h : headTy f₁ S Φ Γ A = .ok A') : headTy f₂ S Φ Γ A = .ok A' :=
  (headTy_mono hle S Φ Γ A).ok_eq h

theorem headTm_mono_ok {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) {u : Bool} {S : Sig} {d n : Nat} {Φ : FaceCtx d}
    {Γ : Ctx d n} {t t' : Tm d n} (h : headTm f₁ u S Φ Γ t = .ok t') : headTm f₂ u S Φ Γ t = .ok t' :=
  (headTm_mono hle u S Φ Γ t).ok_eq h

end

end Feijoa.Kernel
