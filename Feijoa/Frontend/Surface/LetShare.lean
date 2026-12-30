import Feijoa.Rules.Inversion.CtxCong

/-!
# A Shared `let` Equals Its Expansion (`Feijoa.Frontend.Surface.LetShare`, issue #98)

The elaborator keeps the value of a `let` that is used more than once in a β-redex,
`((fun (x : A) => b) : Pi (_ : A), B) v`. `letBetaAnn_tmEq_zeta` says that for the kernel this is the body
with the value put in: both have type `B`, and they are judgmentally equal.
-/

namespace Feijoa.Frontend.Surface

open Feijoa.Syntax
open Feijoa.Rules
open Feijoa.Frontend

/-- Core cubical typing and judgmental equality between the non-dependent shared `let` β-redex
    `((fun (x : A) => b) : Pi (_ : A), B.tshift) v` emitted by `finishLetIn` and the zeta-expanded
    term `b.tsubst1 v` (issue #98). -/
theorem letBetaAnn_tmEq_zeta {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B : Ty d n} {b : Tm d (n + 1)} {v : Tm d n}
    (hA : TyWf S Φ Γ A) (hB : TyWf S Φ Γ B)
    (hb : HasType S Φ (.snoc Γ A) b B.tshift) (hv : HasType S Φ Γ v A) :
    HasType S Φ Γ (.app (.ann (.lam A b) (.pi A B.tshift)) v) B ∧
      TmEq S Φ Γ (.app (.ann (.lam A b) (.pi A B.tshift)) v) (b.tsubst1 v) B := by
  have hBsh : TyWf S Φ (.snoc Γ A) B.tshift := TyWf.tshift hA.ctxWf hA hB
  have hPi : TyWf S Φ Γ (.pi A B.tshift) := .pi hA hBsh
  have hLam : HasType S Φ Γ (.lam A b) (.pi A B.tshift) := .lam hA hb
  have hTy0 : HasType S Φ Γ (.app (.ann (.lam A b) (.pi A B.tshift)) v) (B.tshift.tsubst1 v) :=
    .app (.ann hPi hLam) hv
  have hEq0 : TmEq S Φ Γ (.app (.ann (.lam A b) (.pi A B.tshift)) v) (b.tsubst1 v)
      (B.tshift.tsubst1 v) :=
    .trans (.app_cong (.ann_beta hPi hLam) (.refl hv)) (.pi_beta hA hb hv)
  rw [Ty.tsubst1_tshift B v] at hTy0 hEq0
  exact ⟨hTy0, hEq0⟩

end Feijoa.Frontend.Surface
