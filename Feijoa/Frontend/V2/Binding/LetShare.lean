import Feijoa.Rules.Inversion.CtxCong
import Feijoa.Frontend.V2.Binding

/-!
# Shared `let` β-Redex Equivalence & Binding Preservation (`Feijoa.Frontend.V2.Binding.LetShare`, issue #98)

Proves the two formal correspondence guarantees for `V2` `.letIn` value sharing:
1. `letBetaAnn_tmEq_zeta`: in the core cubical calculus (`Feijoa.Rules`), whenever the non-dependent
   shared `let` β-redex `((fun (x : A) => b) : Pi (_ : A), B.tshift) v` has well-formed domain `A`,
   codomain `B`, body `b : B.tshift`, and value `v : A`, it is well-typed at `B` and judgmentally
   equal (`TmEq`) at `B` to the zeta-expanded term `b.tsubst1 v`.
2. `checkV2Matches_letBetaAnn_preserves_binding`: whenever the certifying `V2` validator accepts the
   optional type annotation `ty?` against `A'`, the value `e` against `e'`, and the body `body`
   under `ctx.bindVar x` against `body'`, `checkV2Matches (fuel + 1)` accepts the annotated shared
   `let` β-redex `((fun (x : A') => body') : B') e'` for `.letIn x ty? e body` and preserves the
   author's binding structure (`BindingPreserved`).

All proofs in this module stay strictly within `[propext]` (zero `Classical.choice`, zero `sorry`).
-/

namespace Feijoa.Frontend.V2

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

/-- Certifying validator acceptance and binding-structure preservation (`PLAN.md` item 3, issue #98)
    for the annotated shared `let` β-redex `((fun (x : A') => body') : B') e'`. -/
theorem checkV2Matches_letBetaAnn_preserves_binding
    {fuel : Nat} {ctx : ValCtx} {x : Name} {ty? : Option V2Expr} {e body : V2Expr}
    {A' body' B' e' : SExpr}
    {rec? : Option RecBindInfo} {d2 : List (Name × Nat)} {d1 : List (Name × V1Tag)}
    {t2 : List (Name × V2Slot)} {t1 : List (Name × V1Tag)}
    (hTy : checkOpt (checkV2Matches fuel) ctx ty? A' = true)
    (hE : checkV2Matches fuel ctx e e' = true)
    (hB : checkV2Matches fuel (ctx.bindVar x) body body' = true)
    (hTctx : ctx.tctx = t1.map Prod.fst)
    (hDim : ∀ i, v2DimOccurs i (.letIn x ty? e body) = true →
      resolveV1 d1 i = some (resolveV2Dim d2 i))
    (hName : ∀ y, v2VarFree y (.letIn x ty? e body) = true → NameOk d1 t1 ctx.letEnv t2 y)
    (hRec : RecOptAligned ctx.recCtx rec? t2 t1) :
    checkV2Matches (fuel + 1) ctx (.letIn x ty? e body)
        (.app (.ann (.lam x A' body') B') e') = true ∧
      BindingPreserved rec? d2 d1 t2 t1 (.letIn x ty? e body)
        (.app (.ann (.lam x A' body') B') e') := by
  have hChk : checkV2Matches (fuel + 1) ctx (.letIn x ty? e body)
      (.app (.ann (.lam x A' body') B') e') = true := by
    simp [checkV2Matches, checkV2Direct, nameEq_refl, hTy, hE, hB]
  exact ⟨hChk, v2Matches_preserves_binding hTctx hDim hName hRec (checkV2Matches_sound hChk)⟩

end Feijoa.Frontend.V2
