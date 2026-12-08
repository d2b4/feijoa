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
3. `v2DimOccurs_bound_self` and `checkV2Matches_letZeta_boundDim_preserves_binding` (issue #252):
   `v2DimOccurs` prunes α-bound dimension binders (`<i>`, `(i. A)`, `coe`, `s1` `match` `loop i`)
   so `letEnvBindDim i` keeps capture-free zeta-`let`s active under a later `<i>` binder while still
   blocking free `i` occurrences.

All proofs in this module stay within `[propext, Quot.sound]` (zero `Classical.choice`, zero `sorry`).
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

/-- Bound-dimension pruning and zeta-`let` environment hygiene (issue #252):
    `v2DimOccurs i` is `false` under an α-bound dimension binder `i` (`<i>`, `(i. A)`, `coe`,
    `s1` `match` `loop i`), and `letEnvBindDim i` preserves an active `.zeta rhs rc?` iff
    `v2DimOccurs i rhs = false` (blocking it when `v2DimOccurs i rhs = true`). -/
theorem v2DimOccurs_bound_self (i x : Name) (u A a0 a1 b l sc : V2Expr)
    (m? : Option (Name × V2Expr)) (r r' : SDim) (rhs : V2Expr) (rc? : Option RecCtx)
    (env : List (Name × LetSlot)) :
    v2DimOccurs i (.plam i u) = false ∧
    (v2DimOccurs i a0 = false → v2DimOccurs i a1 = false →
      v2DimOccurs i (.pathP i A a0 a1) = false) ∧
    (sDimHasVar i r = false → sDimHasVar i r' = false → v2DimOccurs i b = false →
      v2DimOccurs i (.coe i A r r' b) = false) ∧
    (v2DimOccurs i sc = false → v2MotiveDimOccurs i m? = false → v2DimOccurs i b = false →
      v2DimOccurs i (.matchExpr sc m? [(.pBase, b), (.pLoop i, l)]) = false) ∧
    (v2DimOccurs i rhs = false →
      letEnvBindDim i ((x, .zeta rhs rc?) :: env) = (x, .zeta rhs rc?) :: letEnvBindDim i env) ∧
    (v2DimOccurs i rhs = true →
      letEnvBindDim i ((x, .zeta rhs rc?) :: env) = (x, .blocked) :: letEnvBindDim i env) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [v2DimOccurs, V2Expr.anyScoped, nameEq_refl]
  · intro h0 h1
    simp [v2DimOccurs, V2Expr.anyScoped, nameEq_refl, h0, h1]
  · intro hr hr' hb
    simp [v2DimOccurs, V2Expr.anyScoped, nameEq_refl, hr, hr', hb]
  · intro hsc hm hb
    simp [v2DimOccurs, V2Expr.anyScoped, V2Branches.anyScoped,
      v2PatBindsDim, nameEq_refl, hsc, hm, hb]
  · intro hOcc
    simp [letEnvBindDim, hOcc]
  · intro hOcc
    simp [letEnvBindDim, hOcc]

/-- Certifying validator acceptance and binding-structure preservation for a zeta-expanded `let`
    whose right-hand side binds dimension `i` (`let x : ty? := <i> u in <i> body`, issue #252):
    entering the outer body's `<i>` keeps `(x, .zeta (letRhsExpr ty? (.plam i u)) ctx.recCtx)`
    active in `letEnv` whenever `ty?` has no free `i`. -/
theorem checkV2Matches_letZeta_boundDim_preserves_binding
    {fuel : Nat} {ctx : ValCtx} {x i : Name} {ty? : Option V2Expr} {u body : V2Expr}
    {body' : SExpr}
    {rec? : Option RecBindInfo} {d2 : List (Name × Nat)} {d1 : List (Name × V1Tag)}
    {t2 : List (Name × V2Slot)} {t1 : List (Name × V1Tag)}
    (hTyNoI : v2OptDimOccurs i ty? = false)
    (hFree : v2VarFree x body = true)
    (hBody : checkV2Matches fuel
      { ctx with
        letEnv := (x, .zeta (letRhsExpr ty? (.plam i u)) ctx.recCtx) :: letEnvBindDim i ctx.letEnv
        recCtx := clearRecOn x ctx.recCtx }
      body body' = true)
    (hTctx : ctx.tctx = t1.map Prod.fst)
    (hDim : ∀ j, v2DimOccurs j (.letIn x ty? (.plam i u) (.plam i body)) = true →
      resolveV1 d1 j = some (resolveV2Dim d2 j))
    (hName : ∀ y, v2VarFree y (.letIn x ty? (.plam i u) (.plam i body)) = true →
      NameOk d1 t1 ctx.letEnv t2 y)
    (hRec : RecOptAligned ctx.recCtx rec? t2 t1) :
    checkV2Matches (fuel + 2) ctx (.letIn x ty? (.plam i u) (.plam i body)) (.plam i body') = true ∧
      BindingPreserved rec? d2 d1 t2 t1 (.letIn x ty? (.plam i u) (.plam i body)) (.plam i body') := by
  have hRhsNoI : v2DimOccurs i (letRhsExpr ty? (.plam i u)) = false := by
    cases ty? with
    | none => simp [letRhsExpr, v2DimOccurs, V2Expr.anyScoped, nameEq_refl]
    | some T =>
        simp only [v2OptDimOccurs, V2OptExpr.anyScoped] at hTyNoI
        simp [letRhsExpr, v2DimOccurs, V2Expr.anyScoped, v2BinOpDimOccurs, nameEq_refl, hTyNoI]
  have hBindEq : ((ctx.bindLet x (letRhsExpr ty? (.plam i u))).bindDim i) =
      { ctx with
        letEnv := (x, .zeta (letRhsExpr ty? (.plam i u)) ctx.recCtx) :: letEnvBindDim i ctx.letEnv
        recCtx := clearRecOn x ctx.recCtx } := by
    simp [ValCtx.bindLet, ValCtx.bindDim, letEnvBindDim, hRhsNoI]
  have hPlam : checkV2Matches (fuel + 1)
      (ctx.bindLet x (letRhsExpr ty? (.plam i u))) (.plam i body) (.plam i body') = true := by
    rw [← hBindEq] at hBody
    simp [checkV2Matches, checkV2Direct, nameEq_refl, hBody]
  have hFreePlam : v2VarFree x (.plam i body) = true := by
    simpa [v2VarFree, V2Expr.anyScoped] using hFree
  have hLet : checkV2LetZeta (checkV2Matches (fuel + 1)) ctx
      (.letIn x ty? (.plam i u) (.plam i body)) (.plam i body') = true := by
    cases ty? <;> simp only [letRhsExpr] at hPlam <;> simp [checkV2LetZeta, hFreePlam, hPlam]
  have hChk : checkV2Matches (fuel + 2) ctx
      (.letIn x ty? (.plam i u) (.plam i body)) (.plam i body') = true := by
    rw [checkV2Matches]
    simp [hLet]
  exact ⟨hChk, v2Matches_preserves_binding hTctx hDim hName hRec (checkV2Matches_sound hChk)⟩

end Feijoa.Frontend.V2
