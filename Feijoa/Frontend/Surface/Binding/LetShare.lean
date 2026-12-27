import Feijoa.Rules.Inversion.CtxCong
import Feijoa.Frontend.Surface.Binding

/-!
# Shared `let` β-Redex Equivalence & Binding Preservation (`Feijoa.Frontend.Surface.Binding.LetShare`, issue #98)

Proves the two formal correspondence guarantees for surface `.letIn` value sharing:
1. `letBetaAnn_tmEq_zeta`: in the core cubical calculus (`Feijoa.Rules`), whenever the non-dependent
   shared `let` β-redex `((fun (x : A) => b) : Pi (_ : A), B.tshift) v` has well-formed domain `A`,
   codomain `B`, body `b : B.tshift`, and value `v : A`, it is well-typed at `B` and judgmentally
   equal (`TmEq`) at `B` to the zeta-expanded term `b.tsubst1 v`.
2. `checkSurfaceMatches_letBetaAnn_preserves_binding`: whenever the verified surface validator accepts the
   optional type annotation `ty?` against `A'`, the value `e` against `e'`, and the body `body`
   under `ctx.bindVar x` against `body'`, `checkSurfaceMatches (fuel + 1)` accepts the annotated shared
   `let` β-redex `((fun (x : A') => body') : B') e'` for `.letIn x ty? e body` and preserves the
   author's binding structure (`BindingPreserved`).
3. `surfaceDimOccurs_bound_self` and `checkSurfaceMatches_letZeta_boundDim_preserves_binding` (issue #252):
   `surfaceDimOccurs` prunes α-bound dimension binders (`<i>`, `(i. A)`, `coe`, `s1` `match` `loop i`)
   so `letEnvBindDim i` keeps capture-free zeta-`let`s active under a later `<i>` binder while still
   blocking free `i` occurrences.

All proofs in this module stay within `[propext, Quot.sound]` (zero `Classical.choice`, zero `sorry`).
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

/-- Verified validator acceptance and binding-structure preservation (`PLAN.md` item 3, issue #98)
    for the annotated shared `let` β-redex `((fun (x : A') => body') : B') e'`. -/
theorem checkSurfaceMatches_letBetaAnn_preserves_binding
    {fuel : Nat} {ctx : ValCtx} {x : Name} {ty? : Option SurfaceExpr} {e body : SurfaceExpr}
    {A' body' B' e' : CoreExpr}
    {rec? : Option RecBindInfo} {d2 : List (Name × Nat)} {d1 : List (Name × CoreTag)}
    {t2 : List (Name × SurfaceSlot)} {t1 : List (Name × CoreTag)}
    (hTy : checkOpt (checkSurfaceMatches fuel) ctx ty? A' = true)
    (hE : checkSurfaceMatches fuel ctx e e' = true)
    (hB : checkSurfaceMatches fuel (ctx.bindVar x) body body' = true)
    (hTctx : ctx.tctx = t1.map Prod.fst)
    (hDim : ∀ i, surfaceDimOccurs i (.letIn x ty? e body) = true →
      resolveCore d1 i = some (resolveSurfaceDim d2 i))
    (hName : ∀ y, surfaceVarFree y (.letIn x ty? e body) = true → NameOk d1 t1 ctx.letEnv t2 y)
    (hRec : RecOptAligned ctx.recCtx rec? t2 t1) :
    checkSurfaceMatches (fuel + 1) ctx (.letIn x ty? e body)
        (.app (.ann (.lam x A' body') B') e') = true ∧
      BindingPreserved rec? d2 d1 t2 t1 (.letIn x ty? e body)
        (.app (.ann (.lam x A' body') B') e') := by
  have hChk : checkSurfaceMatches (fuel + 1) ctx (.letIn x ty? e body)
      (.app (.ann (.lam x A' body') B') e') = true := by
    simp [checkSurfaceMatches, checkSurfaceDirect, nameEq_refl, hTy, hE, hB]
  exact ⟨hChk, surfaceMatches_preserves_binding hTctx hDim hName hRec (checkSurfaceMatches_sound hChk)⟩

/-- Bound-dimension pruning and zeta-`let` environment hygiene (issue #252):
    `surfaceDimOccurs i` is `false` under an α-bound dimension binder `i` (`<i>`, `(i. A)`, `coe`,
    `s1` `match` `loop i`), and `letEnvBindDim i` preserves an active `.zeta rhs rc?` iff
    `surfaceDimOccurs i rhs = false` (blocking it when `surfaceDimOccurs i rhs = true`). -/
theorem surfaceDimOccurs_bound_self (i x : Name) (u A a0 a1 b l sc : SurfaceExpr)
    (m? : Option (Name × SurfaceExpr)) (r r' : SDim) (rhs : SurfaceExpr) (rc? : Option RecCtx)
    (env : List (Name × LetSlot)) :
    surfaceDimOccurs i (.plam i u) = false ∧
    (surfaceDimOccurs i a0 = false → surfaceDimOccurs i a1 = false →
      surfaceDimOccurs i (.pathP i A a0 a1) = false) ∧
    (sDimHasVar i r = false → sDimHasVar i r' = false → surfaceDimOccurs i b = false →
      surfaceDimOccurs i (.coe i A r r' b) = false) ∧
    (surfaceDimOccurs i sc = false → surfaceMotiveDimOccurs i m? = false → surfaceDimOccurs i b = false →
      surfaceDimOccurs i (.matchExpr sc m? [(.pBase, b), (.pLoop i, l)]) = false) ∧
    (surfaceDimOccurs i rhs = false →
      letEnvBindDim i ((x, .zeta rhs rc?) :: env) = (x, .zeta rhs rc?) :: letEnvBindDim i env) ∧
    (surfaceDimOccurs i rhs = true →
      letEnvBindDim i ((x, .zeta rhs rc?) :: env) = (x, .blocked) :: letEnvBindDim i env) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [surfaceDimOccurs, SurfaceExpr.anyScoped, nameEq_refl]
  · intro h0 h1
    simp [surfaceDimOccurs, SurfaceExpr.anyScoped, nameEq_refl, h0, h1]
  · intro hr hr' hb
    simp [surfaceDimOccurs, SurfaceExpr.anyScoped, nameEq_refl, hr, hr', hb]
  · intro hsc hm hb
    simp [surfaceDimOccurs, SurfaceExpr.anyScoped, SurfaceBranches.anyScoped,
      surfacePatBindsDim, nameEq_refl, hsc, hm, hb]
  · intro hOcc
    simp [letEnvBindDim, hOcc]
  · intro hOcc
    simp [letEnvBindDim, hOcc]

/-- Verified validator acceptance and binding-structure preservation for a zeta-expanded `let`
    whose right-hand side binds dimension `i` (`let x : ty? := <i> u in <i> body`, issue #252):
    entering the outer body's `<i>` keeps `(x, .zeta (letRhsExpr ty? (.plam i u)) ctx.recCtx)`
    active in `letEnv` whenever `ty?` has no free `i`. -/
theorem checkSurfaceMatches_letZeta_boundDim_preserves_binding
    {fuel : Nat} {ctx : ValCtx} {x i : Name} {ty? : Option SurfaceExpr} {u body : SurfaceExpr}
    {body' : CoreExpr}
    {rec? : Option RecBindInfo} {d2 : List (Name × Nat)} {d1 : List (Name × CoreTag)}
    {t2 : List (Name × SurfaceSlot)} {t1 : List (Name × CoreTag)}
    (hTyNoI : surfaceOptDimOccurs i ty? = false)
    (hFree : surfaceVarFree x body = true)
    (hBody : checkSurfaceMatches fuel
      { ctx with
        letEnv := (x, .zeta (letRhsExpr ty? (.plam i u)) ctx.recCtx) :: letEnvBindDim i ctx.letEnv
        recCtx := clearRecOn x ctx.recCtx }
      body body' = true)
    (hTctx : ctx.tctx = t1.map Prod.fst)
    (hDim : ∀ j, surfaceDimOccurs j (.letIn x ty? (.plam i u) (.plam i body)) = true →
      resolveCore d1 j = some (resolveSurfaceDim d2 j))
    (hName : ∀ y, surfaceVarFree y (.letIn x ty? (.plam i u) (.plam i body)) = true →
      NameOk d1 t1 ctx.letEnv t2 y)
    (hRec : RecOptAligned ctx.recCtx rec? t2 t1) :
    checkSurfaceMatches (fuel + 2) ctx (.letIn x ty? (.plam i u) (.plam i body)) (.plam i body') = true ∧
      BindingPreserved rec? d2 d1 t2 t1 (.letIn x ty? (.plam i u) (.plam i body)) (.plam i body') := by
  have hRhsNoI : surfaceDimOccurs i (letRhsExpr ty? (.plam i u)) = false := by
    cases ty? with
    | none => simp [letRhsExpr, surfaceDimOccurs, SurfaceExpr.anyScoped, nameEq_refl]
    | some T =>
        simp only [surfaceOptDimOccurs, SurfaceOptExpr.anyScoped] at hTyNoI
        simp [letRhsExpr, surfaceDimOccurs, SurfaceExpr.anyScoped, surfaceBinOpDimOccurs, nameEq_refl, hTyNoI]
  have hBindEq : ((ctx.bindLet x (letRhsExpr ty? (.plam i u))).bindDim i) =
      { ctx with
        letEnv := (x, .zeta (letRhsExpr ty? (.plam i u)) ctx.recCtx) :: letEnvBindDim i ctx.letEnv
        recCtx := clearRecOn x ctx.recCtx } := by
    simp [ValCtx.bindLet, ValCtx.bindDim, letEnvBindDim, hRhsNoI]
  have hPlam : checkSurfaceMatches (fuel + 1)
      (ctx.bindLet x (letRhsExpr ty? (.plam i u))) (.plam i body) (.plam i body') = true := by
    rw [← hBindEq] at hBody
    simp [checkSurfaceMatches, checkSurfaceDirect, nameEq_refl, hBody]
  have hFreePlam : surfaceVarFree x (.plam i body) = true := by
    simpa [surfaceVarFree, SurfaceExpr.anyScoped] using hFree
  have hLet : checkSurfaceLetZeta (checkSurfaceMatches (fuel + 1)) ctx
      (.letIn x ty? (.plam i u) (.plam i body)) (.plam i body') = true := by
    cases ty? <;> simp only [letRhsExpr] at hPlam <;> simp [checkSurfaceLetZeta, hFreePlam, hPlam]
  have hChk : checkSurfaceMatches (fuel + 2) ctx
      (.letIn x ty? (.plam i u) (.plam i body)) (.plam i body') = true := by
    rw [checkSurfaceMatches]
    simp [hLet]
  exact ⟨hChk, surfaceMatches_preserves_binding hTctx hDim hName hRec (checkSurfaceMatches_sound hChk)⟩

end Feijoa.Frontend.Surface
