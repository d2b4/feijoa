import Feijoa.Kernel.Eval.Sound
import Feijoa.Kernel.Eval.Mono
import Feijoa.Kernel.Eval.Run

/-!
# Subject reduction and fuel monotonicity of what production runs (`Feijoa.Kernel.Eval.Fast`, issue #327)

The checker, conversion and the literal evaluator call `whnfTyFast`/`whnfTmFast`, the `Id` runs of
the counted sources. `whnfTyFast_eq`/`whnfTmFast_eq` (`Eval/Run.lean`) carry the theorems about
the definitions `whnfTy`/`whnfTm` over to them; the proofs about those callers cite the versions
below.
-/

namespace Feijoa.Kernel

open Feijoa.Syntax
open Feijoa.Rules

theorem whnfTyFast_sound {S : Sig} (hSig : SigWf S) :
    ∀ (fuel : Nat) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A A' : Ty d n},
      TyWf S Φ Γ A → whnfTyFast fuel S Φ Γ A = .ok A' → TyEq S Φ Γ A A' ∧ TyWf S Φ Γ A' :=
  fun fuel _ _ _ _ _ _ hA h => whnfTy_sound hSig fuel hA (whnfTyFast_eq .. ▸ h)

theorem whnfTmFast_sound {S : Sig} (hSig : SigWf S) :
    ∀ (fuel : Nat) (unfoldConst : Bool) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
      {t t' : Tm d n} {T : Ty d n},
      HasType S Φ Γ t T → whnfTmFast fuel unfoldConst S Φ Γ t = .ok t' →
      TmEq S Φ Γ t t' T ∧ HasType S Φ Γ t' T :=
  fun fuel u _ _ _ _ _ _ _ ht h => whnfTm_sound hSig fuel u ht (whnfTmFast_eq .. ▸ h)

theorem whnfTyFast_mono {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (A : Ty d n) :
    OutcomeLe (whnfTyFast f₁ S Φ Γ A) (whnfTyFast f₂ S Φ Γ A) := by
  rw [whnfTyFast_eq, whnfTyFast_eq]; exact whnfTy_mono hle S Φ Γ A

theorem whnfTmFast_mono {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (u : Bool) (S : Sig) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n) :
    OutcomeLe (whnfTmFast f₁ u S Φ Γ t) (whnfTmFast f₂ u S Φ Γ t) := by
  rw [whnfTmFast_eq, whnfTmFast_eq]; exact whnfTm_mono hle u S Φ Γ t

theorem whnfTyFast_mono_ok {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) {S : Sig} {d n : Nat}
    {Φ : FaceCtx d} {Γ : Ctx d n} {A A' : Ty d n}
    (h : whnfTyFast f₁ S Φ Γ A = .ok A') : whnfTyFast f₂ S Φ Γ A = .ok A' :=
  (whnfTyFast_mono hle S Φ Γ A).ok_eq h

theorem whnfTmFast_mono_ok {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) {u : Bool} {S : Sig} {d n : Nat}
    {Φ : FaceCtx d} {Γ : Ctx d n} {t t' : Tm d n}
    (h : whnfTmFast f₁ u S Φ Γ t = .ok t') : whnfTmFast f₂ u S Φ Γ t = .ok t' :=
  (whnfTmFast_mono hle u S Φ Γ t).ok_eq h

end Feijoa.Kernel
