import Feijoa.Frontend.Surface.Binding.Defs
import Feijoa.Frontend.Surface.Binding.Congr

/-!
# Surface Binding-Structure Preservation Theorem (Issue #16)

Proves that whenever the verified surface validator accepts `(surfaceMods, coreMods)`
(`checkSurfaceModsMatches surfaceMods coreMods = true`), every variable, dimension,
recursive self-call, and zeta-`let` reference in the elaborated core AST
resolves—via `Feijoa.Frontend.lookupLocal`—to the exact binding site
corresponding to the surface source (`SurfaceModsBindingPreserved`).

All proofs in this module and its submodules (`Binding/Defs.lean`,
`Binding/Congr.lean`) stay within `[propext]`—no `Quot.sound`, no
`Classical.choice`, and no `sorry`.
-/

namespace Feijoa.Frontend.Surface

attribute [local simp]
  SurfaceExpr.anyScoped SurfaceOptExpr.anyScoped SurfaceOptMotive.anyScoped SurfaceBranches.anyScoped surfacePatBindsDim

/-! ## 4. Scoped `ValCtx` Alignment Invariant (`RecAligned`, `NameOk`) -/

def RecAligned (rc : RecCtx) (rb : RecBindInfo)
    (t2 : List (Name × SurfaceSlot)) (t1 : List (Name × CoreTag)) : Prop :=
  rc.selfFn = rb.selfFn ∧
  rc.expParams = rb.expParams ∧
  rc.allParams = rb.allParams ∧
  rc.scrutName = rb.scrutName ∧
  rc.recVar = rb.recVar ∧
  rc.ihVar = rb.ihVar ∧
  resolveSurfaceVar t2 rb.selfFn = .target (.global rb.selfFn) ∧
  (nameEq rb.recVar wildcardName = false → resolveSurfaceVar t2 rb.recVar = .target (.local rb.recVarId)) ∧
  resolveCoreRecIH t1 rb.ihVar = some rb.ihId ∧
  (∀ p, memName p rb.allParams = true → p ≠ rb.scrutName → nameEq p wildcardName = false →
    ∃ pid, lookupParamId p rb.paramIds = some pid ∧ resolveSurfaceVar t2 p = .target (.local pid)) ∧
  (∀ p, memName p rb.expParams = true → memName p rb.allParams = true)

/-- Optional `recCtx` alignment with `rec? : Option RecBindInfo`. -/
def RecOptAligned (rc? : Option RecCtx) (rec? : Option RecBindInfo)
    (t2 : List (Name × SurfaceSlot)) (t1 : List (Name × CoreTag)) : Prop :=
  match rc?, rec? with
  | none, _ => True
  | some rc, some rb => RecAligned rc rb t2 t1
  | some _, none => False

private theorem recOpt_bindVar_shared {rc? rec? t2 t1 x id}
    (h : RecOptAligned rc? rec? t2 t1) :
    RecOptAligned (clearRecOn x rc?) rec? ((x, .binder id) :: t2) ((x, .shared id) :: t1) := by
  cases rc? with
  | none => trivial
  | some rc =>
      cases rec? with
      | none => exact False.elim h
      | some rb =>
          simp only [clearRecOn, Option.bind_some]
          cases hSh : (nameEq x rc.selfFn || nameEq x rc.recVar || nameEq x rc.ihVar ||
              (memName x rc.allParams && !nameEq x rc.scrutName)) with
          | true => trivial
          | false =>
              simp only [Bool.or_eq_false_iff] at hSh
              rcases h with ⟨hFnEq, hExpEq, hAllEq, hScrEq, hRecEq, hIhEq, hFn, hRec, hIh, hParams, hExp⟩
              have hneFn : rb.selfFn ≠ x := by rw [← hFnEq]; exact Ne.symm (nameEq_false_iff.mp hSh.1.1.1)
              have hneRec : rb.recVar ≠ x := by rw [← hRecEq]; exact Ne.symm (nameEq_false_iff.mp hSh.1.1.2)
              have hneIh : rb.ihVar ≠ x := by rw [← hIhEq]; exact Ne.symm (nameEq_false_iff.mp hSh.1.2)
              refine ⟨hFnEq, hExpEq, hAllEq, hScrEq, hRecEq, hIhEq, ?_, ?_, ?_, ?_, hExp⟩
              · rw [resolveSurfaceVar_cons_binder_ne hneFn]; exact hFn
              · intro hw; rw [resolveSurfaceVar_cons_binder_ne hneRec]; exact hRec hw
              · rw [resolveCoreRecIH_cons_ne hneIh]; exact hIh
              · intro p hp hpne hpw
                have hneP : p ≠ x := by
                  intro heq
                  have hp' : memName x rc.allParams = true := by rw [hAllEq, ← heq]; exact hp
                  have hns : nameEq x rc.scrutName = false := by
                    rw [hScrEq, ← heq]; exact nameEq_false_iff.mpr hpne
                  have ht : (memName x rc.allParams && !nameEq x rc.scrutName) = true := by
                    rw [hp', hns]; rfl
                  rw [hSh.2] at ht; cases ht
                rcases hParams p hp hpne hpw with ⟨pid, hpid, hres⟩
                exact ⟨pid, hpid, by rw [resolveSurfaceVar_cons_binder_ne hneP]; exact hres⟩

private theorem recOpt_bindVar_coreOnly {rc? rec? t2 t1 r tag}
    (h : RecOptAligned rc? rec? t2 t1) :
    RecOptAligned (clearRecOn r rc?) rec? t2 ((r, tag) :: t1) := by
  cases rc? with
  | none => trivial
  | some rc =>
      cases rec? with
      | none => exact False.elim h
      | some rb =>
          simp only [clearRecOn, Option.bind_some]
          cases hSh : (nameEq r rc.selfFn || nameEq r rc.recVar || nameEq r rc.ihVar ||
              (memName r rc.allParams && !nameEq r rc.scrutName)) with
          | true => trivial
          | false =>
              simp only [Bool.or_eq_false_iff] at hSh
              rcases h with ⟨hFnEq, hExpEq, hAllEq, hScrEq, hRecEq, hIhEq, hFn, hRec, hIh, hParams, hExp⟩
              have hneIh : rb.ihVar ≠ r := by rw [← hIhEq]; exact Ne.symm (nameEq_false_iff.mp hSh.1.2)
              refine ⟨hFnEq, hExpEq, hAllEq, hScrEq, hRecEq, hIhEq, hFn, hRec, ?_, hParams, hExp⟩
              rw [resolveCoreRecIH_cons_ne hneIh]; exact hIh

private theorem recOpt_t1_push {rc? rec? t2 t1 x tag}
    (h : RecOptAligned rc? rec? t2 t1) :
    RecOptAligned
      (rc?.bind fun rc => if nameEq x rc.ihVar then none else some rc)
      rec? t2 ((x, tag) :: t1) := by
  cases rc? with
  | none => trivial
  | some rc =>
      cases rec? with
      | none => exact False.elim h
      | some rb =>
          simp only [Option.bind_some]
          cases hSh : nameEq x rc.ihVar with
          | true => trivial
          | false =>
              rcases h with ⟨hFnEq, hExpEq, hAllEq, hScrEq, hRecEq, hIhEq, hFn, hRec, hIh, hParams, hExp⟩
              have hneIh : rb.ihVar ≠ x := by rw [← hIhEq]; exact Ne.symm (nameEq_false_iff.mp hSh)
              refine ⟨hFnEq, hExpEq, hAllEq, hScrEq, hRecEq, hIhEq, hFn, hRec, ?_, hParams, hExp⟩
              rw [resolveCoreRecIH_cons_ne hneIh]; exact hIh

private theorem recOpt_bindLet {rc? rec? d2 rec?' t2 t1 x rhs}
    (h : RecOptAligned rc? rec? t2 t1) :
    RecOptAligned (clearRecOn x rc?) rec? ((x, .zeta d2 rec?' rhs) :: t2) t1 := by
  cases rc? with
  | none => trivial
  | some rc =>
      cases rec? with
      | none => exact False.elim h
      | some rb =>
          simp only [clearRecOn, Option.bind_some]
          cases hSh : (nameEq x rc.selfFn || nameEq x rc.recVar || nameEq x rc.ihVar ||
              (memName x rc.allParams && !nameEq x rc.scrutName)) with
          | true => trivial
          | false =>
              simp only [Bool.or_eq_false_iff] at hSh
              rcases h with ⟨hFnEq, hExpEq, hAllEq, hScrEq, hRecEq, hIhEq, hFn, hRec, hIh, hParams, hExp⟩
              have hneFn : rb.selfFn ≠ x := by rw [← hFnEq]; exact Ne.symm (nameEq_false_iff.mp hSh.1.1.1)
              have hneRec : rb.recVar ≠ x := by rw [← hRecEq]; exact Ne.symm (nameEq_false_iff.mp hSh.1.1.2)
              refine ⟨hFnEq, hExpEq, hAllEq, hScrEq, hRecEq, hIhEq, ?_, ?_, hIh, ?_, hExp⟩
              · rw [resolveSurfaceVar_cons_zeta_ne hneFn]; exact hFn
              · intro hw; rw [resolveSurfaceVar_cons_zeta_ne hneRec]; exact hRec hw
              · intro p hp hpne hpw
                have hneP : p ≠ x := by
                  intro heq
                  have hp' : memName x rc.allParams = true := by rw [hAllEq, ← heq]; exact hp
                  have hns : nameEq x rc.scrutName = false := by
                    rw [hScrEq, ← heq]; exact nameEq_false_iff.mpr hpne
                  have ht : (memName x rc.allParams && !nameEq x rc.scrutName) = true := by
                    rw [hp', hns]; rfl
                  rw [hSh.2] at ht; cases ht
                rcases hParams p hp hpne hpw with ⟨pid, hpid, hres⟩
                exact ⟨pid, hpid, by rw [resolveSurfaceVar_cons_zeta_ne hneP]; exact hres⟩

private theorem matchRecArgs_aligned {rb t2 params args}
    (hSub : ∀ p, memName p params = true → memName p rb.allParams = true)
    (hRec : nameEq rb.recVar wildcardName = false → resolveSurfaceVar t2 rb.recVar = .target (.local rb.recVarId))
    (hParams : ∀ p, memName p rb.allParams = true → p ≠ rb.scrutName → nameEq p wildcardName = false →
      ∃ pid, lookupParamId p rb.paramIds = some pid ∧ resolveSurfaceVar t2 p = .target (.local pid))
    (hM : matchRecArgs rb.scrutName rb.recVar params args = true) :
    RecArgsAligned rb t2 params args := by
  induction params generalizing args with
  | nil =>
      cases args with
      | nil => exact .nil
      | cons _ _ => cases hM
  | cons p ps ih =>
      cases args with
      | nil => cases hM
      | cons a as =>
          cases a with
          | var an lvls? =>
              cases lvls? with
              | some _ => cases hM
              | none =>
                  simp only [matchRecArgs_consVar, Bool.and_eq_true, Bool.not_eq_true'] at hM
                  have hSubTail : ∀ q, memName q ps = true → memName q rb.allParams = true := by
                    intro q hq
                    apply hSub q
                    simp only [memName_cons]
                    cases nameEq q p <;> simp [hq]
                  have hRest := ih hSubTail hM.2
                  cases hps : nameEq p rb.scrutName with
                  | true =>
                      rw [hps] at hM; simp only [↓reduceIte] at hM
                      have hpeq := nameEq_true_iff.mp hps
                      have haeq := nameEq_true_iff.mp hM.1.2
                      subst haeq
                      exact .consScrut hpeq (hRec hM.1.1) hRest
                  | false =>
                      rw [hps] at hM; simp only [Bool.false_eq_true, ↓reduceIte] at hM
                      have hpne := nameEq_false_iff.mp hps
                      have haeq := nameEq_true_iff.mp hM.1.2
                      have hpw : nameEq p wildcardName = false := by rw [← haeq]; exact hM.1.1
                      have hpAll : memName p rb.allParams = true :=
                        hSub p (by simp [nameEq_refl])
                      rcases hParams p hpAll hpne hpw with ⟨pid, hpid, hres⟩
                      rw [haeq]
                      exact .consParam hpne hpid hres hRest
          | _ => cases hM

/-- Structural invariant relating `letEnv` to `(d1, t1, t2)` at a single variable name `x`.
    Structurally recursive on `letEnv` so zero well-foundedness or extra axioms are needed. -/
def NameOk (d1 t1 : List (Name × CoreTag)) :
    List (Name × LetSlot) → List (Name × SurfaceSlot) → Name → Prop
  | [], t2, x =>
      ∃ tgt, resolveSurfaceVar t2 x = .target tgt ∧ resolveCore t1 x = some tgt
  | (y, s) :: rest, t2, x =>
      if nameEq x y then
        match s with
        | .bound => ∃ tgt, resolveSurfaceVar t2 x = .target tgt ∧ resolveCore t1 x = some tgt
        | .blocked => True
        | .zeta rhs rc? =>
            ∃ d2' rec?' t2', resolveSurfaceVar t2 x = .zeta d2' rec?' rhs t2' ∧
              (∀ i, surfaceDimOccurs i rhs = true → resolveCore d1 i = some (resolveSurfaceDim d2' i)) ∧
              (∀ z, surfaceVarFree z rhs = true → NameOk d1 t1 rest t2' z) ∧
              RecOptAligned rc? rec?' t2' t1
      else NameOk d1 t1 rest t2 x

/-- Helper for marking captured zeta entries under a term binder `x` (without pushing `(x, .bound)`). -/
private def markVarLetEnv (x : Name) (env : List (Name × LetSlot)) : List (Name × LetSlot) :=
  env.map fun p =>
    match p.2 with
    | .zeta e rc? =>
        if surfaceVarFree x e then (p.1, .blocked)
        else (p.1, .zeta e (rc?.bind fun rc => if nameEq x rc.ihVar then none else some rc))
    | s => (p.1, s)

private theorem letEnvBindVar_eq (x : Name) (env : List (Name × LetSlot)) :
    letEnvBindVar x env = (x, .bound) :: markVarLetEnv x env := rfl

private theorem nameOk_of_nameMatchable {d1 t1 letEnv t2 x}
    (hOk : NameOk d1 t1 letEnv t2 x)
    (hM : (match lookupLet x letEnv with
           | none | some (.bound, _) => true
           | some (.zeta _ _, _) | some (.blocked, _) => false) = true) :
    ∃ tgt, resolveSurfaceVar t2 x = .target tgt ∧ resolveCore t1 x = some tgt := by
  induction letEnv with
  | nil => exact hOk
  | cons p rest ih =>
      rcases p with ⟨y, s⟩
      simp only [NameOk] at hOk
      simp only [lookupLet_cons] at hM
      cases hxy : nameEq x y with
      | true =>
          rw [hxy] at hOk hM
          simp only [↓reduceIte] at hOk hM
          cases s with
          | bound => exact hOk
          | zeta _ _ => cases hM
          | blocked => cases hM
      | false =>
          rw [hxy] at hOk hM
          simp only [Bool.false_eq_true, ↓reduceIte] at hOk hM
          exact ih hOk hM

private theorem nameOk_of_lookupZeta {d1 t1 letEnv t2 x rhs rc? outerEnv}
    (hOk : NameOk d1 t1 letEnv t2 x)
    (hL : lookupLet x letEnv = some (.zeta rhs rc?, outerEnv)) :
    ∃ d2' rec?' t2', resolveSurfaceVar t2 x = .zeta d2' rec?' rhs t2' ∧
      (∀ i, surfaceDimOccurs i rhs = true → resolveCore d1 i = some (resolveSurfaceDim d2' i)) ∧
      (∀ z, surfaceVarFree z rhs = true → NameOk d1 t1 outerEnv t2' z) ∧
      RecOptAligned rc? rec?' t2' t1 := by
  induction letEnv with
  | nil => cases hL
  | cons p rest ih =>
      rcases p with ⟨y, s⟩
      simp only [NameOk] at hOk
      simp only [lookupLet_cons] at hL
      cases hxy : nameEq x y with
      | true =>
          rw [hxy] at hOk hL
          simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hOk hL
          rcases hL with ⟨rfl, rfl⟩
          exact hOk
      | false =>
          rw [hxy] at hOk hL
          simp only [Bool.false_eq_true, ↓reduceIte] at hOk hL
          exact ih hOk hL

/-- `boundSinceLet` puts a `.blocked` entry in front of each `.bound` one it adds, so every name
    is `NameOk` at the pair. -/
private theorem nameOk_boundSinceLet_append {d1 t1 t2 z} (x : Name) :
    ∀ (pre outerEnv : List (Name × LetSlot)),
      NameOk d1 t1 outerEnv t2 z → NameOk d1 t1 (boundSinceLet x pre ++ outerEnv) t2 z
  | [], _, h => h
  | (y, s) :: rest, outerEnv, h => by
      simp only [boundSinceLet]
      cases nameEq x y with
      | true => exact h
      | false =>
          cases s with
          | bound =>
              simp only [List.cons_append, NameOk]
              cases hzy : nameEq z y with
              | true => trivial
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  exact nameOk_boundSinceLet_append x rest outerEnv h
          | zeta _ _ => exact nameOk_boundSinceLet_append x rest outerEnv h
          | blocked => exact nameOk_boundSinceLet_append x rest outerEnv h

private theorem markVarLetEnv_cons_bound (x z : Name) (rest : List (Name × LetSlot)) :
    markVarLetEnv x ((z, .bound) :: rest) = (z, .bound) :: markVarLetEnv x rest := rfl

private theorem markVarLetEnv_cons_blocked (x z : Name) (rest : List (Name × LetSlot)) :
    markVarLetEnv x ((z, .blocked) :: rest) = (z, .blocked) :: markVarLetEnv x rest := rfl

private theorem markVarLetEnv_cons_zeta_true {x z : Name} {rhs : SurfaceExpr} {rc? rest}
    (h : surfaceVarFree x rhs = true) :
    markVarLetEnv x ((z, .zeta rhs rc?) :: rest) = (z, .blocked) :: markVarLetEnv x rest := by
  dsimp only [markVarLetEnv, List.map]; rw [h]; rfl

private theorem markVarLetEnv_cons_zeta_false {x z : Name} {rhs : SurfaceExpr} {rc? rest}
    (h : surfaceVarFree x rhs = false) :
    markVarLetEnv x ((z, .zeta rhs rc?) :: rest) =
      (z, .zeta rhs (rc?.bind fun rc => if nameEq x rc.ihVar then none else some rc)) :: markVarLetEnv x rest := by
  dsimp only [markVarLetEnv, List.map]; rw [h]; rfl

private theorem letEnvBindDim_cons_bound (i z : Name) (rest : List (Name × LetSlot)) :
    letEnvBindDim i ((z, .bound) :: rest) = (z, .bound) :: letEnvBindDim i rest := rfl

private theorem letEnvBindDim_cons_blocked (i z : Name) (rest : List (Name × LetSlot)) :
    letEnvBindDim i ((z, .blocked) :: rest) = (z, .blocked) :: letEnvBindDim i rest := rfl

private theorem letEnvBindDim_cons_zeta_true {i z : Name} {rhs : SurfaceExpr} {rc? rest}
    (h : surfaceDimOccurs i rhs = true) :
    letEnvBindDim i ((z, .zeta rhs rc?) :: rest) = (z, .blocked) :: letEnvBindDim i rest := by
  dsimp only [letEnvBindDim, List.map]; rw [h]; rfl

private theorem letEnvBindDim_cons_zeta_false {i z : Name} {rhs : SurfaceExpr} {rc? rest}
    (h : surfaceDimOccurs i rhs = false) :
    letEnvBindDim i ((z, .zeta rhs rc?) :: rest) = (z, .zeta rhs rc?) :: letEnvBindDim i rest := by
  dsimp only [letEnvBindDim, List.map]; rw [h]; rfl

private theorem nameOk_cons_eq {d1 t1 z s rest t2 y} (h : nameEq y z = true) :
    NameOk d1 t1 ((z, s) :: rest) t2 y =
      match s with
      | .bound => ∃ tgt, resolveSurfaceVar t2 y = .target tgt ∧ resolveCore t1 y = some tgt
      | .blocked => True
      | .zeta rhs rc? =>
          ∃ d2' rec?' t2', resolveSurfaceVar t2 y = .zeta d2' rec?' rhs t2' ∧
            (∀ i, surfaceDimOccurs i rhs = true → resolveCore d1 i = some (resolveSurfaceDim d2' i)) ∧
            (∀ w, surfaceVarFree w rhs = true → NameOk d1 t1 rest t2' w) ∧
            RecOptAligned rc? rec?' t2' t1 := by
  dsimp only [NameOk]; rw [h]; rfl

private theorem nameOk_cons_ne {d1 t1 z s rest t2 y} (h : nameEq y z = false) :
    NameOk d1 t1 ((z, s) :: rest) t2 y = NameOk d1 t1 rest t2 y := by
  dsimp only [NameOk]; rw [h]; rfl

private theorem nameOk_markVar_ne {d1 t1 letEnv t2 x tag y}
    (hne : y ≠ x)
    (hOk : NameOk d1 t1 letEnv t2 y) :
    NameOk d1 ((x, tag) :: t1) (markVarLetEnv x letEnv) t2 y := by
  induction letEnv generalizing t2 y with
  | nil =>
      rcases hOk with ⟨tgt, h2, h1⟩
      exact ⟨tgt, h2, by rw [resolveCore_cons_ne hne]; exact h1⟩
  | cons p rest ih =>
      rcases p with ⟨z, s⟩
      cases hyz : nameEq y z with
      | true =>
          rw [nameOk_cons_eq hyz] at hOk
          cases s with
          | bound =>
              rw [markVarLetEnv_cons_bound, nameOk_cons_eq hyz]
              rcases hOk with ⟨tgt, h2, h1⟩
              exact ⟨tgt, h2, by rw [resolveCore_cons_ne hne]; exact h1⟩
          | blocked =>
              rw [markVarLetEnv_cons_blocked, nameOk_cons_eq hyz]; trivial
          | zeta rhs rc? =>
              cases hfv : surfaceVarFree x rhs with
              | true =>
                  rw [markVarLetEnv_cons_zeta_true hfv, nameOk_cons_eq hyz]; trivial
              | false =>
                  rw [markVarLetEnv_cons_zeta_false hfv, nameOk_cons_eq hyz]
                  rcases hOk with ⟨d2', rec?', t2', h2, hD, hZ, hR'⟩
                  refine ⟨d2', rec?', t2', h2, hD, fun w hw => ?_, recOpt_t1_push hR'⟩
                  have hne_w : w ≠ x := by
                    intro heq; subst heq; rw [hfv] at hw; cases hw
                  exact ih hne_w (hZ w hw)
      | false =>
          rw [nameOk_cons_ne hyz] at hOk
          cases s with
          | bound => rw [markVarLetEnv_cons_bound, nameOk_cons_ne hyz]; exact ih hne hOk
          | blocked => rw [markVarLetEnv_cons_blocked, nameOk_cons_ne hyz]; exact ih hne hOk
          | zeta rhs rc? =>
              cases hfv : surfaceVarFree x rhs with
              | true => rw [markVarLetEnv_cons_zeta_true hfv, nameOk_cons_ne hyz]; exact ih hne hOk
              | false => rw [markVarLetEnv_cons_zeta_false hfv, nameOk_cons_ne hyz]; exact ih hne hOk

private theorem nameOk_bindVar_shared {d1 t1 letEnv t2 x id y}
    (hPrev : y ≠ x → NameOk d1 t1 letEnv t2 y) :
    NameOk d1 ((x, .shared id) :: t1) (letEnvBindVar x letEnv) ((x, .binder id) :: t2) y := by
  rw [letEnvBindVar_eq]
  cases hyx : nameEq y x with
  | true =>
      rw [nameOk_cons_eq hyx]
      have hy := nameEq_true_iff.mp hyx; subst hy
      cases hw : nameEq y wildcardName with
      | true =>
          have hyw := nameEq_true_iff.mp hw; subst hyw
          exact ⟨.global wildcardName, by simp [resolveSurfaceVar_cons_binder_eq, nameEq_refl], resolveCore_wildcard _⟩
      | false =>
          exact ⟨.local id, by simp [resolveSurfaceVar_cons_binder_eq, hw], resolveCore_cons_eq hw⟩
  | false =>
      rw [nameOk_cons_ne hyx]
      have hne := nameEq_false_iff.mp hyx
      have hM := nameOk_markVar_ne (tag := .shared id) hne (hPrev hne)
      clear hPrev
      induction letEnv with
      | nil =>
          rcases hM with ⟨tgt, h2, h1⟩
          exact ⟨tgt, by rw [resolveSurfaceVar_cons_binder_ne hne]; exact h2, h1⟩
      | cons p rest ih =>
          rcases p with ⟨z, s⟩
          cases hyz : nameEq y z with
          | true =>
              cases s with
              | bound =>
                  rw [markVarLetEnv_cons_bound, nameOk_cons_eq hyz] at hM ⊢
                  rcases hM with ⟨tgt, h2, h1⟩
                  exact ⟨tgt, by rw [resolveSurfaceVar_cons_binder_ne hne]; exact h2, h1⟩
              | blocked =>
                  rw [markVarLetEnv_cons_blocked, nameOk_cons_eq hyz]; trivial
              | zeta rhs rc? =>
                  cases hfv : surfaceVarFree x rhs with
                  | true =>
                      rw [markVarLetEnv_cons_zeta_true hfv, nameOk_cons_eq hyz]; trivial
                  | false =>
                      rw [markVarLetEnv_cons_zeta_false hfv, nameOk_cons_eq hyz] at hM ⊢
                      rcases hM with ⟨d2', rec?', t2', h2, hD, hZ, hR'⟩
                      exact ⟨d2', rec?', t2', by rw [resolveSurfaceVar_cons_binder_ne hne]; exact h2, hD, hZ, hR'⟩
          | false =>
              cases s with
              | bound => rw [markVarLetEnv_cons_bound, nameOk_cons_ne hyz] at hM ⊢; exact ih hM
              | blocked => rw [markVarLetEnv_cons_blocked, nameOk_cons_ne hyz] at hM ⊢; exact ih hM
              | zeta rhs rc? =>
                  cases hfv : surfaceVarFree x rhs with
                  | true => rw [markVarLetEnv_cons_zeta_true hfv, nameOk_cons_ne hyz] at hM ⊢; exact ih hM
                  | false => rw [markVarLetEnv_cons_zeta_false hfv, nameOk_cons_ne hyz] at hM ⊢; exact ih hM

private theorem nameOk_bindVar_coreOnly {d1 t1 letEnv t2 r tag y}
    (hne : y ≠ r)
    (hOk : NameOk d1 t1 letEnv t2 y) :
    NameOk d1 ((r, tag) :: t1) (letEnvBindVar r letEnv) t2 y := by
  rw [letEnvBindVar_eq, nameOk_cons_ne (nameEq_false_iff.mpr hne)]
  exact nameOk_markVar_ne hne hOk

/-- `ValCtx.bindRecHyp` puts a `.blocked` entry for the recursion hypothesis `r` over `letEnv`:
    every other name resolves as before. -/
private theorem nameOk_hide {d1 t1 letEnv t2 r y} (hne : y ≠ r)
    (hOk : NameOk d1 t1 letEnv t2 y) :
    NameOk d1 t1 ((r, .blocked) :: letEnv) t2 y := by
  rw [nameOk_cons_ne (nameEq_false_iff.mpr hne)]; exact hOk

private theorem nameOk_bindDim {d1 t1 letEnv t2 i id y}
    (hOk : NameOk d1 t1 letEnv t2 y) :
    NameOk ((i, .shared id) :: d1) t1 (letEnvBindDim i letEnv) t2 y := by
  induction letEnv generalizing t2 y with
  | nil => exact hOk
  | cons p rest ih =>
      rcases p with ⟨z, s⟩
      cases hyz : nameEq y z with
      | true =>
          rw [nameOk_cons_eq hyz] at hOk
          cases s with
          | bound =>
              rw [letEnvBindDim_cons_bound, nameOk_cons_eq hyz]
              exact hOk
          | blocked =>
              rw [letEnvBindDim_cons_blocked, nameOk_cons_eq hyz]; trivial
          | zeta rhs rc? =>
              cases hdi : surfaceDimOccurs i rhs with
              | true =>
                  rw [letEnvBindDim_cons_zeta_true hdi, nameOk_cons_eq hyz]; trivial
              | false =>
                  rw [letEnvBindDim_cons_zeta_false hdi, nameOk_cons_eq hyz]
                  rcases hOk with ⟨d2', rec?', t2', h2, hD, hZ, hR'⟩
                  refine ⟨d2', rec?', t2', h2, fun j hj => ?_, fun w hw => ih (hZ w hw), hR'⟩
                  have hne_j : j ≠ i := by
                    intro heq; subst heq; rw [hdi] at hj; cases hj
                  rw [resolveCore_cons_ne hne_j]
                  exact hD j hj
      | false =>
          rw [nameOk_cons_ne hyz] at hOk
          cases s with
          | bound => rw [letEnvBindDim_cons_bound, nameOk_cons_ne hyz]; exact ih hOk
          | blocked => rw [letEnvBindDim_cons_blocked, nameOk_cons_ne hyz]; exact ih hOk
          | zeta rhs rc? =>
              cases hdi : surfaceDimOccurs i rhs with
              | true => rw [letEnvBindDim_cons_zeta_true hdi, nameOk_cons_ne hyz]; exact ih hOk
              | false => rw [letEnvBindDim_cons_zeta_false hdi, nameOk_cons_ne hyz]; exact ih hOk

private theorem nameOk_bindLet {d2 rec? d1 t1 letEnv t2 x rhs rc? y}
    (hDim : ∀ i, surfaceDimOccurs i rhs = true → resolveCore d1 i = some (resolveSurfaceDim d2 i))
    (hRhs : ∀ z, surfaceVarFree z rhs = true → NameOk d1 t1 letEnv t2 z)
    (hRec : RecOptAligned rc? rec? t2 t1)
    (hPrev : y ≠ x → NameOk d1 t1 letEnv t2 y) :
    NameOk d1 t1 ((x, .zeta rhs rc?) :: letEnv) ((x, .zeta d2 rec? rhs) :: t2) y := by
  simp only [NameOk]
  cases hyx : nameEq y x with
  | true =>
      have hy := nameEq_true_iff.mp hyx; subst hy
      simp only [↓reduceIte]
      exact ⟨d2, rec?, t2, resolveSurfaceVar_cons_zeta_eq, hDim, hRhs, hRec⟩
  | false =>
      have hne := nameEq_false_iff.mp hyx
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hOld := hPrev hne
      clear hPrev hRhs hDim hRec
      induction letEnv with
      | nil =>
          rcases hOld with ⟨tgt, h2, h1⟩
          exact ⟨tgt, by rw [resolveSurfaceVar_cons_zeta_ne hne]; exact h2, h1⟩
      | cons p rest ih =>
          rcases p with ⟨z, s⟩
          simp only [NameOk] at hOld ⊢
          cases hyz : nameEq y z with
          | true =>
              simp only [hyz, ↓reduceIte] at hOld ⊢
              cases s with
              | bound =>
                  rcases hOld with ⟨tgt, h2, h1⟩
                  exact ⟨tgt, by rw [resolveSurfaceVar_cons_zeta_ne hne]; exact h2, h1⟩
              | blocked => trivial
              | zeta e0 rc0? =>
                  rcases hOld with ⟨d2', rec?', t2', h2, hD, hZ, hR'⟩
                  exact ⟨d2', rec?', t2', by rw [resolveSurfaceVar_cons_zeta_ne hne]; exact h2, hD, hZ, hR'⟩
          | false =>
              simp only [hyz, Bool.false_eq_true, ↓reduceIte] at hOld ⊢
              exact ih hOld

private theorem dimOk_cons_shared {d2 d1 i id body}
    (hDim : ∀ j, nameEq j i = false → surfaceDimOccurs j body = true →
      resolveCore d1 j = some (resolveSurfaceDim d2 j)) :
    ∀ j, surfaceDimOccurs j body = true →
      resolveCore ((i, .shared id) :: d1) j = some (resolveSurfaceDim ((i, id) :: d2) j) := by
  intro j hj
  cases hji : nameEq j i with
  | true =>
      have hjeq := nameEq_true_iff.mp hji; subst hjeq
      cases hw : nameEq j wildcardName with
      | true =>
          have hjw := nameEq_true_iff.mp hw; subst hjw
          rw [resolveCore_wildcard, resolveSurfaceDim_wildcard]
      | false =>
          rw [resolveCore_cons_eq hw, resolveSurfaceDim_cons_eq hw]
  | false =>
      have hne := nameEq_false_iff.mp hji
      rw [resolveCore_cons_ne hne, resolveSurfaceDim_cons_ne hne]
      exact hDim j hji hj

private theorem collectSurfaceAppAux_varFree {x : Name} :
    ∀ {e hd : SurfaceExpr} {acc args : List SurfaceExpr},
      collectSurfaceAppAux e acc = (hd, args) →
      ((surfaceVarFree x e = true ∨ ∃ a ∈ acc, surfaceVarFree x a = true) ↔
       (surfaceVarFree x hd = true ∨ ∃ a ∈ args, surfaceVarFree x a = true))
  | .app f u, hd, acc, args, hC => by
      simp only [collectSurfaceAppAux_app] at hC
      have h := collectSurfaceAppAux_varFree (x := x) hC
      constructor
      · intro hIn
        apply h.mp
        rcases hIn with hApp | ⟨a, ha, hfa⟩
        · simp only [surfaceVarFree, SurfaceExpr.anyScoped, Bool.false_or, Bool.or_eq_true] at hApp
          rcases hApp with hf | hu
          · exact Or.inl hf
          · exact Or.inr ⟨u, List.mem_cons_self, hu⟩
        · exact Or.inr ⟨a, List.mem_cons_of_mem u ha, hfa⟩
      · intro hOut
        rcases h.mpr hOut with hf | ⟨a, ha, hfa⟩
        · exact Or.inl (by simp [surfaceVarFree, hf])
        · rcases List.mem_cons.mp ha with rfl | hrest
          · exact Or.inl (by simp [surfaceVarFree, hfa])
          · exact Or.inr ⟨a, hrest, hfa⟩
  | .leaf _, _, _, _, hC | .var _ _, _, _, _, hC | .qvar _ _ _, _, _, _, hC
  | .noImpVar _ _, _, _, _, hC | .noImpQVar _ _ _, _, _, _, hC | .hole _, _, _, _, hC
  | .unOp _ _, _, _, _, hC | .binOp _ _ _, _, _, _, hC | .pi _ _ _ _, _, _, _, hC
  | .sigma _ _ _, _, _, _, hC | .pathP _ _ _ _, _, _, _, hC | .cPi _ _ _, _, _, _, hC
  | .cSigma _ _ _, _, _, _, hC | .cPathP _ _ _ _, _, _, _, hC | .id _ _ _, _, _, _, hC
  | .cId _ _ _, _, _, _, hC | .arrow _ _, _, _, _, hC | .prod _ _, _, _, _, hC
  | .path _ _ _, _, _, _, hC | .eqPath _ _, _, _, _, hC | .lam _ _ _, _, _, _, hC
  | .plam _ _, _, _, _, hC | .split _ _ _ _, _, _, _, hC | .glue _ _ _ _, _, _, _, hC
  | .cGlue _ _ _ _, _, _, _, hC | .glueTm _ _ _ _ _ _, _, _, _, hC | .unglue _ _ _ _, _, _, _, hC
  | .com _ _ _ _ _ _ _ _, _, _, _, hC | .fhcom _ _ _ _ _ _ _, _, _, _, hC
  | .coe _ _ _ _ _, _, _, _, hC | .coeSusp _ _ _ _ _, _, _, _, hC | .coeTrunc _ _ _ _ _, _, _, _, hC
  | .coeId _ _ _ _ _ _ _, _, _, _, hC | .hcom _ _ _ _ _ _ _, _, _, _, hC
  | .emptyRec _ _, _, _, _, hC | .boolRec _ _ _ _, _, _, _, hC | .natRec _ _ _ _ _ _, _, _, _, hC
  | .sumRec _ _ _ _ _ _, _, _, _, hC | .listRec _ _ _ _ _ _ _, _, _, _, hC
  | .s1Rec _ _ _ _ _, _, _, _, hC | .suspRec _ _ _ _ _ _ _, _, _, _, hC
  | .truncRec _ _ _ _ _, _, _, _, hC | .idRec _ _ _ _ _ _ _, _, _, _, hC
  | .quot _ _ _ _, _, _, _, hC | .cQuot _ _ _ _, _, _, _, hC
  | .quotEq _ _ _ _, _, _, _, hC | .quotTrunc _ _ _ _ _ _, _, _, _, hC
  | .coeQuot _ _ _ _ _ _ _ _, _, _, _, hC | .quotRec _ _ _ _ _ _, _, _, _, hC
  | .pushout _ _ _ _ _, _, _, _, hC | .cPushout _ _ _ _ _, _, _, _, hC
  | .glueP _ _ _ _, _, _, _, hC | .coePushout _ _ _ _ _ _ _ _ _, _, _, _, hC
  | .pushoutRec _ _ _ _ _ _ _ _ _, _, _, _, hC
  | .proj _ _, _, _, _, hC
  | .letIn _ _ _ _, _, _, _, hC | .matchExpr _ _ _, _, _, _, hC | .byTactics _, _, _, _, hC => by
      cases hC
      exact Iff.rfl

private theorem collectSurfaceApp_varFree_hd {x : Name} {e hd : SurfaceExpr} {args : List SurfaceExpr}
    (hC : collectSurfaceApp e = (hd, args)) (h : surfaceVarFree x hd = true) :
    surfaceVarFree x e = true := by
  have := (collectSurfaceAppAux_varFree hC).mpr (Or.inl h)
  rcases this with he | ⟨_, hm, _⟩
  · exact he
  · cases hm

private theorem collectSurfaceApp_varFree_arg {x : Name} {e hd a : SurfaceExpr} {args : List SurfaceExpr}
    (hC : collectSurfaceApp e = (hd, args)) (hm : a ∈ args) (h : surfaceVarFree x a = true) :
    surfaceVarFree x e = true := by
  have := (collectSurfaceAppAux_varFree hC).mpr (Or.inr ⟨a, hm, h⟩)
  rcases this with he | ⟨_, hm0, _⟩
  · exact he
  · cases hm0

private theorem collectSurfaceAppAux_dimOccurs {i : Name} :
    ∀ {e hd : SurfaceExpr} {acc args : List SurfaceExpr},
      collectSurfaceAppAux e acc = (hd, args) →
      ((surfaceDimOccurs i e = true ∨ ∃ a ∈ acc, surfaceDimOccurs i a = true) ↔
       (surfaceDimOccurs i hd = true ∨ ∃ a ∈ args, surfaceDimOccurs i a = true))
  | .app f u, hd, acc, args, hC => by
      simp only [collectSurfaceAppAux_app] at hC
      have h := collectSurfaceAppAux_dimOccurs (i := i) hC
      constructor
      · intro hIn
        apply h.mp
        rcases hIn with hApp | ⟨a, ha, hfa⟩
        · simp only [surfaceDimOccurs, SurfaceExpr.anyScoped, Bool.false_or, Bool.or_eq_true] at hApp
          rcases hApp with hf | hu
          · exact Or.inl hf
          · exact Or.inr ⟨u, List.mem_cons_self, hu⟩
        · exact Or.inr ⟨a, List.mem_cons_of_mem u ha, hfa⟩
      · intro hOut
        rcases h.mpr hOut with hf | ⟨a, ha, hfa⟩
        · exact Or.inl (by simp [surfaceDimOccurs, hf])
        · rcases List.mem_cons.mp ha with rfl | hrest
          · exact Or.inl (by simp [surfaceDimOccurs, hfa])
          · exact Or.inr ⟨a, hrest, hfa⟩
  | .leaf _, _, _, _, hC | .var _ _, _, _, _, hC | .qvar _ _ _, _, _, _, hC
  | .noImpVar _ _, _, _, _, hC | .noImpQVar _ _ _, _, _, _, hC | .hole _, _, _, _, hC
  | .unOp _ _, _, _, _, hC | .binOp _ _ _, _, _, _, hC | .pi _ _ _ _, _, _, _, hC
  | .sigma _ _ _, _, _, _, hC | .pathP _ _ _ _, _, _, _, hC | .cPi _ _ _, _, _, _, hC
  | .cSigma _ _ _, _, _, _, hC | .cPathP _ _ _ _, _, _, _, hC | .id _ _ _, _, _, _, hC
  | .cId _ _ _, _, _, _, hC | .arrow _ _, _, _, _, hC | .prod _ _, _, _, _, hC
  | .path _ _ _, _, _, _, hC | .eqPath _ _, _, _, _, hC | .lam _ _ _, _, _, _, hC
  | .plam _ _, _, _, _, hC | .split _ _ _ _, _, _, _, hC | .glue _ _ _ _, _, _, _, hC
  | .cGlue _ _ _ _, _, _, _, hC | .glueTm _ _ _ _ _ _, _, _, _, hC | .unglue _ _ _ _, _, _, _, hC
  | .com _ _ _ _ _ _ _ _, _, _, _, hC | .fhcom _ _ _ _ _ _ _, _, _, _, hC
  | .coe _ _ _ _ _, _, _, _, hC | .coeSusp _ _ _ _ _, _, _, _, hC | .coeTrunc _ _ _ _ _, _, _, _, hC
  | .coeId _ _ _ _ _ _ _, _, _, _, hC | .hcom _ _ _ _ _ _ _, _, _, _, hC
  | .emptyRec _ _, _, _, _, hC | .boolRec _ _ _ _, _, _, _, hC | .natRec _ _ _ _ _ _, _, _, _, hC
  | .sumRec _ _ _ _ _ _, _, _, _, hC | .listRec _ _ _ _ _ _ _, _, _, _, hC
  | .s1Rec _ _ _ _ _, _, _, _, hC | .suspRec _ _ _ _ _ _ _, _, _, _, hC
  | .truncRec _ _ _ _ _, _, _, _, hC | .idRec _ _ _ _ _ _ _, _, _, _, hC
  | .quot _ _ _ _, _, _, _, hC | .cQuot _ _ _ _, _, _, _, hC
  | .quotEq _ _ _ _, _, _, _, hC | .quotTrunc _ _ _ _ _ _, _, _, _, hC
  | .coeQuot _ _ _ _ _ _ _ _, _, _, _, hC | .quotRec _ _ _ _ _ _, _, _, _, hC
  | .pushout _ _ _ _ _, _, _, _, hC | .cPushout _ _ _ _ _, _, _, _, hC
  | .glueP _ _ _ _, _, _, _, hC | .coePushout _ _ _ _ _ _ _ _ _, _, _, _, hC
  | .pushoutRec _ _ _ _ _ _ _ _ _, _, _, _, hC
  | .proj _ _, _, _, _, hC
  | .letIn _ _ _ _, _, _, _, hC | .matchExpr _ _ _, _, _, _, hC | .byTactics _, _, _, _, hC => by
      cases hC
      exact Iff.rfl

private theorem collectSurfaceApp_dimOccurs_arg {i : Name} {e hd a : SurfaceExpr} {args : List SurfaceExpr}
    (hC : collectSurfaceApp e = (hd, args)) (hm : a ∈ args) (h : surfaceDimOccurs i a = true) :
    surfaceDimOccurs i e = true := by
  have := (collectSurfaceAppAux_dimOccurs hC).mpr (Or.inr ⟨a, hm, h⟩)
  rcases this with he | ⟨_, hm0, _⟩
  · exact he
  · cases hm0

/-! ## 5. Main Binding-Preservation Theorems (`[propext]`) -/

private theorem dimNameAlphaEq_wildcard_left :
    ∀ {ren : List (Name × Name)} {x' : Name},
      dimNameAlphaEq ren wildcardName x' = true → x' = wildcardName
  | [], _, h => (nameEq_true_iff.mp h).symm
  | (_, b') :: rest, x', h => by
      simp only [dimNameAlphaEq, nameEq_refl, Bool.not_true, Bool.false_and,
                 Bool.false_or, Bool.false_eq_true, ↓reduceIte] at h
      cases h1 : (!nameEq x' wildcardName && nameEq x' b') with
      | true => rw [h1] at h; cases h
      | false =>
          rw [h1] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
          exact dimNameAlphaEq_wildcard_left h

private theorem dimNameAlphaEq_wildcard_right :
    ∀ {ren : List (Name × Name)} {x : Name},
      dimNameAlphaEq ren x wildcardName = true → x = wildcardName
  | [], _, h => nameEq_true_iff.mp h
  | (b, _) :: rest, x, h => by
      simp only [dimNameAlphaEq, nameEq_refl, Bool.not_true, Bool.false_and,
                 Bool.and_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at h
      cases h2 : (!nameEq x wildcardName && nameEq x b) with
      | true => rw [h2] at h; cases h
      | false =>
          rw [h2] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
          exact dimNameAlphaEq_wildcard_right h

private theorem dimBindingPreserved_of_alphaEq_aux
    {ren : List (Name × Name)} {d2 : List (Name × Nat)} {d1 : List (Name × CoreTag)}
    {r r' : SDim}
    (hAlpha : sdimAlphaEq ren r r' = true)
    (hMap : ∀ x x', sDimHasVar x r = true → dimNameAlphaEq ren x x' = true →
      resolveCore d1 x' = some (resolveSurfaceDim d2 x)) :
    DimBindingPreserved d2 d1 r r' := by
  cases r <;> cases r' <;> simp only [sdimAlphaEq] at hAlpha
  · exact .zero
  · cases hAlpha
  · cases hAlpha
  · cases hAlpha
  · exact .one
  · cases hAlpha
  · cases hAlpha
  · cases hAlpha
  · exact .var (hMap _ _ (by simp [sDimHasVar, nameEq_refl]) hAlpha)

private theorem cofBindingPreserved_of_alphaEq_aux
    {ren : List (Name × Name)} {d2 : List (Name × Nat)} {d1 : List (Name × CoreTag)}
    {φ φ' : SCof}
    (hAlpha : scofAlphaEq ren φ φ' = true)
    (hMap : ∀ x x', sCofHasDim x φ = true → dimNameAlphaEq ren x x' = true →
      resolveCore d1 x' = some (resolveSurfaceDim d2 x)) :
    CofBindingPreserved d2 d1 φ φ' := by
  induction φ generalizing φ' ren d2 d1 with
  | eq r s =>
      cases φ' <;> simp only [scofAlphaEq, Bool.and_eq_true] at hAlpha
      · exact .eq
          (dimBindingPreserved_of_alphaEq_aux hAlpha.1 fun x x' hx hd =>
            hMap x x' (by simp [sCofHasDim, hx]) hd)
          (dimBindingPreserved_of_alphaEq_aux hAlpha.2 fun x x' hx hd =>
            hMap x x' (by simp [sCofHasDim, hx]) hd)
      · cases hAlpha
      · cases hAlpha
      · cases hAlpha
  | or a b iha ihb =>
      cases φ' <;> simp only [scofAlphaEq, Bool.and_eq_true] at hAlpha
      · cases hAlpha
      · exact .or
          (iha hAlpha.1 fun x x' hx hd => hMap x x' (by simp [sCofHasDim, hx]) hd)
          (ihb hAlpha.2 fun x x' hx hd => hMap x x' (by simp [sCofHasDim, hx]) hd)
      · cases hAlpha
      · cases hAlpha
  | and a b iha ihb =>
      cases φ' <;> simp only [scofAlphaEq, Bool.and_eq_true] at hAlpha
      · cases hAlpha
      · cases hAlpha
      · exact .and
          (iha hAlpha.1 fun x x' hx hd => hMap x x' (by simp [sCofHasDim, hx]) hd)
          (ihb hAlpha.2 fun x x' hx hd => hMap x x' (by simp [sCofHasDim, hx]) hd)
      · cases hAlpha
  | all i a iha =>
      cases φ' <;> simp only [scofAlphaEq] at hAlpha
      · cases hAlpha
      · cases hAlpha
      · cases hAlpha
      · rename_i i' a'
        refine .all fun id => iha hAlpha fun x x' hx hDim => ?_
        simp only [dimNameAlphaEq] at hDim
        cases h2 : (!nameEq x wildcardName && nameEq x i) with
        | true =>
            cases h1 : (!nameEq x' wildcardName && nameEq x' i') with
            | true =>
                simp only [Bool.and_eq_true, Bool.not_eq_true'] at h2 h1
                have hxEq := nameEq_true_iff.mp h2.2
                have hx'Eq := nameEq_true_iff.mp h1.2
                subst hxEq; subst hx'Eq
                rw [resolveCore_cons_eq h1.1, resolveSurfaceDim_cons_eq h2.1]
            | false =>
                rw [h2, h1] at hDim; cases hDim
        | false =>
            cases h1 : (!nameEq x' wildcardName && nameEq x' i') with
            | true =>
                rw [h2, h1] at hDim; cases hDim
            | false =>
                rw [h2, h1] at hDim
                simp only [Bool.and_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hDim
                cases hw : nameEq x wildcardName with
                | true =>
                    have hxw := nameEq_true_iff.mp hw; subst hxw
                    have hx'w := dimNameAlphaEq_wildcard_left hDim; subst hx'w
                    rw [resolveCore_wildcard, resolveSurfaceDim_wildcard]
                | false =>
                    cases hw' : nameEq x' wildcardName with
                    | true =>
                        have hx'w := nameEq_true_iff.mp hw'; subst hx'w
                        have hxw := dimNameAlphaEq_wildcard_right hDim
                        rw [hxw, nameEq_refl] at hw; cases hw
                    | false =>
                        rw [hw] at h2; simp only [Bool.not_false, Bool.true_and] at h2
                        rw [hw'] at h1; simp only [Bool.not_false, Bool.true_and] at h1
                        rw [resolveCore_cons_ne (nameEq_false_iff.mp h1),
                            resolveSurfaceDim_cons_ne (nameEq_false_iff.mp h2)]
                        exact hMap x x' (by simp [sCofHasDim, h2, hx]) hDim

private theorem cofBindingPreserved_of_alphaEq
    {d2 : List (Name × Nat)} {d1 : List (Name × CoreTag)} {φ φ' : SCof}
    (hAlpha : scofAlphaEq [] φ φ' = true)
    (hFree : ∀ x, sCofHasDim x φ = true → resolveCore d1 x = some (resolveSurfaceDim d2 x)) :
    CofBindingPreserved d2 d1 φ φ' :=
  cofBindingPreserved_of_alphaEq_aux hAlpha fun x x' hx hDim => by
    have hEq := nameEq_true_iff.mp hDim
    subst hEq
    exact hFree x hx

/-- Expression-level binding-structure preservation: if `SurfaceMatches ctx e v1`
under a well-aligned context, then `BindingPreserved rec? d2 d1 t2 t1 e v1`. -/
theorem surfaceMatches_preserves_binding {ctx e v1 rec? d2 d1 t2 t1}
    (hTctx : ctx.tctx = t1.map Prod.fst)
    (hDim : ∀ i, surfaceDimOccurs i e = true → resolveCore d1 i = some (resolveSurfaceDim d2 i))
    (hName : ∀ y, surfaceVarFree y e = true → NameOk d1 t1 ctx.letEnv t2 y)
    (hRec : RecOptAligned ctx.recCtx rec? t2 t1)
    (h : SurfaceMatches ctx e v1) :
    BindingPreserved rec? d2 d1 t2 t1 e v1 := by
  let P_M : ∀ ctx m? x C', SurfaceMotiveMatch ctx m? x C' → Prop :=
    fun ctx m? x C' _ => ∀ {rec? d2 d1 t2 t1},
      ctx.tctx = t1.map Prod.fst →
      (∀ i, surfaceMotiveDimOccurs i m? = true → resolveCore d1 i = some (resolveSurfaceDim d2 i)) →
      (∀ y, surfaceMotiveVarFree y m? = true → NameOk d1 t1 ctx.letEnv t2 y) →
      RecOptAligned ctx.recCtx rec? t2 t1 →
      MotiveBindingPreserved rec? d2 d1 t2 t1 m? x C'
  let P_O : ∀ ctx A? A', SurfaceOptMatch ctx A? A' → Prop :=
    fun ctx A? A' _ => ∀ {rec? d2 d1 t2 t1},
      ctx.tctx = t1.map Prod.fst →
      (∀ i, surfaceOptDimOccurs i A? = true → resolveCore d1 i = some (resolveSurfaceDim d2 i)) →
      (∀ y, surfaceOptVarFree y A? = true → NameOk d1 t1 ctx.letEnv t2 y) →
      RecOptAligned ctx.recCtx rec? t2 t1 →
      OptBindingPreserved rec? d2 d1 t2 t1 A? A'
  let P_A : ∀ ctx ms v2s v1s, SurfaceArgsMatch ctx ms v2s v1s → Prop :=
    fun ctx ms v2s v1s _ => ∀ {rec? d2 d1 t2 t1},
      ctx.tctx = t1.map Prod.fst →
      (∀ a ∈ v2s, ∀ i, surfaceDimOccurs i a = true → resolveCore d1 i = some (resolveSurfaceDim d2 i)) →
      (∀ a ∈ v2s, ∀ y, surfaceVarFree y a = true → NameOk d1 t1 ctx.letEnv t2 y) →
      RecOptAligned ctx.recCtx rec? t2 t1 →
      ArgsBindingPreserved rec? d2 d1 t2 t1 ms v2s v1s
  let P_E : ∀ ctx e v1, SurfaceMatches ctx e v1 → Prop :=
    fun ctx e v1 _ => ∀ {rec? d2 d1 t2 t1},
      ctx.tctx = t1.map Prod.fst →
      (∀ i, surfaceDimOccurs i e = true → resolveCore d1 i = some (resolveSurfaceDim d2 i)) →
      (∀ y, surfaceVarFree y e = true → NameOk d1 t1 ctx.letEnv t2 y) →
      RecOptAligned ctx.recCtx rec? t2 t1 →
      BindingPreserved rec? d2 d1 t2 t1 e v1
  refine (?_ : P_E ctx e v1 h) hTctx hDim hName hRec
  apply @SurfaceMatches.rec P_M P_O P_A P_E (t := h)
  · exact fun _ _ _ _ => .none
  · exact fun _ ihC => fun hTctx hDim hName hRec =>
      .some (ihC
        (by simp [ValCtx.bindVar, hTctx])
        (fun i hi => hDim i hi)
        (fun y hy => nameOk_bindVar_shared (fun hne => hName y (by simp [surfaceMotiveVarFree, nameEq_false_iff.mpr hne, hy])))
        (recOpt_bindVar_shared hRec))
  · exact fun _ _ _ _ => .none
  · exact fun _ ihA => fun hTctx hDim hName hRec => .some (ihA hTctx hDim hName hRec)
  · exact fun _ _ _ _ => .nil
  · exact fun _ ihRest => fun hTctx hDim hName hRec => .skipImp (ihRest hTctx hDim hName hRec)
  · exact fun _ _ ihA ihRest => fun hTctx hDim hName hRec =>
      .consExp
        (ihA hTctx (hDim _ List.mem_cons_self) (hName _ List.mem_cons_self) hRec)
        (ihRest hTctx
          (fun a ha => hDim a (List.mem_cons_of_mem _ ha))
          (fun a ha => hName a (List.mem_cons_of_mem _ ha)) hRec)
  · exact fun _ _ ihA ihRest => fun hTctx hDim hName hRec =>
      .consExtra
        (ihA hTctx (hDim _ List.mem_cons_self) (hName _ List.mem_cons_self) hRec)
        (ihRest hTctx
          (fun a ha => hDim a (List.mem_cons_of_mem _ ha))
          (fun a ha => hName a (List.mem_cons_of_mem _ ha)) hRec)
  · exact fun _ _ _ _ => .dropTrailingModes
  · exact fun _ _ ihRest => fun hTctx hDim hName hRec => .skipInst (ihRest hTctx hDim hName hRec)
  · exact fun _ _ ihA ihRest => fun hTctx hDim hName hRec =>
      .consInst
        (ihA hTctx
          (fun i hi => hDim _ List.mem_cons_self i (by simp [surfaceDimOccurs, hi]))
          (fun y hy => hName _ List.mem_cons_self y (by simp [surfaceVarFree, hy])) hRec)
        (ihRest hTctx
          (fun a ha => hDim a (List.mem_cons_of_mem _ ha))
          (fun a ha => hName a (List.mem_cons_of_mem _ ha)) hRec)
  case elWrap =>
    refine fun h1 ih_h1 => fun hTctx hDim hName hRec => ?_
    exact .elWrap (ih_h1 hTctx hDim hName hRec)
  case liftWrap =>
    refine fun h1 ih_h1 => fun hTctx hDim hName hRec => ?_
    exact .liftWrap (ih_h1 hTctx hDim hName hRec)
  case annWrap =>
    refine fun h1 ih_h1 => fun hTctx hDim hName hRec => ?_
    exact .annWrap (ih_h1 hTctx hDim hName hRec)
  case wildcard =>
    refine fun hTctx hDim hName hRec => ?_
    exact .wildcard
  case leaf =>
    refine fun hL => fun hTctx hDim hName hRec => ?_
    exact .leaf hL fun r hr i hi => by
      subst hr; exact hDim i (by simp [surfaceDimOccurs, surfaceLeafDimOccurs, hi])
  case unOp =>
    refine fun hU hA ih_hA => fun hTctx hDim hName hRec => ?_
    exact .unOp hU
      (fun r hr i hi => hDim i (by rcases hr with rfl | rfl <;> simp [surfaceDimOccurs, surfaceUnOpDimOccurs, hi]))
      (fun φ φ' p hφ hv1 => by
        subst hφ; subst hv1
        have hAlpha : scofAlphaEq [] φ φ' = true := by
          simp only [unOpUnwrap] at hU
          split at hU
          · assumption
          · cases hU
        exact cofBindingPreserved_of_alphaEq hAlpha
          (fun i hi => hDim i (by simp [surfaceDimOccurs, surfaceUnOpDimOccurs, hi])))
      (ih_hA hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
  case binOp =>
    refine fun hU hA hB ih_hA ih_hB => fun hTctx hDim hName hRec => ?_
    exact .binOp hU
      (fun r hr i hi => hDim i (by subst hr; simp [surfaceDimOccurs, surfaceBinOpDimOccurs, hi]))
      (ih_hA hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hB hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
  case annImplicits =>
    refine fun hC _ _ _ _ ih_hA ih_hT => fun hTctx hDim hName hRec => ?_
    exact .annImplicits hC
      (ih_hA hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hT hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
  case varSame =>
    refine fun {ctx x _ _} hMatch _ _ => fun hTctx hDim hName hRec => ?_
    have hOk := hName x (by simp [surfaceVarFree, nameEq_refl])
    rcases nameOk_of_nameMatchable hOk ((Bool.and_eq_true _ _).mp hMatch).1 with ⟨tgt, h2, h1⟩
    exact .varSame h2 h1
  case varQual =>
    refine fun {ctx m x _ _} hNotTctx hMatch _ _ => fun {rec? d2 d1 t2 t1} hTctx hDim hName hRec => ?_
    have hOk := hName x (by simp [surfaceVarFree, nameEq_refl])
    rcases nameOk_of_nameMatchable hOk ((Bool.and_eq_true _ _).mp hMatch).1 with ⟨tgt, h2, h1⟩
    have hGlob1 : resolveCore t1 x = some (.global x) :=
      resolveCore_of_not_mem (by rw [← hTctx]; exact hNotTctx)
    rw [hGlob1] at h1
    simp only [Option.some.injEq] at h1
    subst h1
    exact .varQual h2
  case qvarSame =>
    refine fun _ => fun hTctx hDim hName hRec => ?_
    exact .qvarSame
  case noImpVarSame =>
    refine fun {ctx x _ _} hMatch _ _ => fun hTctx hDim hName hRec => ?_
    have hOk := hName x (by simp [surfaceVarFree, nameEq_refl])
    rcases nameOk_of_nameMatchable hOk ((Bool.and_eq_true _ _).mp hMatch).1 with ⟨tgt, h2, h1⟩
    exact .noImpVarSame h2 h1
  case noImpVarQual =>
    refine fun {ctx m x _ _} hNotTctx hMatch _ _ => fun {rec? d2 d1 t2 t1} hTctx hDim hName hRec => ?_
    have hOk := hName x (by simp [surfaceVarFree, nameEq_refl])
    rcases nameOk_of_nameMatchable hOk ((Bool.and_eq_true _ _).mp hMatch).1 with ⟨tgt, h2, h1⟩
    have hGlob1 : resolveCore t1 x = some (.global x) :=
      resolveCore_of_not_mem (by rw [← hTctx]; exact hNotTctx)
    rw [hGlob1] at h1
    simp only [Option.some.injEq] at h1
    subst h1
    exact .noImpVarQual h2
  case noImpQVarSame =>
    refine fun _ => fun hTctx hDim hName hRec => ?_
    exact .noImpQVarSame
  case letVarZeta =>
    refine fun {ctx x _ _ _ _} hL hE ih_hE => fun hTctx hDim hName hRec => ?_
    have hOk := hName x (by simp [surfaceVarFree, nameEq_refl])
    rcases nameOk_of_lookupZeta hOk hL with ⟨d2', rec?', t2', h2, hD', hN', hR'⟩
    exact .letVarZeta h2
      (ih_hE hTctx hD' (fun z hz => nameOk_boundSinceLet_append x _ _ (hN' z hz)) hR')
  case globalApp =>
    refine fun {ctx g _ _ _ _ _ _} hC2 hC1 hNotTctx hMatch _ _ hArgs ih_hArgs => fun {rec? d2 d1 t2 t1} hTctx hDim hName hRec => ?_
    have hfg : surfaceVarFree g _ = true :=
      collectSurfaceApp_varFree_hd hC2 (by simp [surfaceVarFree, nameEq_refl])
    rcases nameOk_of_nameMatchable (hName g hfg) ((Bool.and_eq_true _ _).mp hMatch).1 with ⟨tgt, h2, h1⟩
    have hGlob1 : resolveCore t1 g = some (.global g) :=
      resolveCore_of_not_mem (by rw [← hTctx]; exact hNotTctx)
    rw [hGlob1] at h1
    simp only [Option.some.injEq] at h1
    subst h1
    exact .globalApp hC2 hC1 h2 hGlob1
      (ih_hArgs hTctx
        (fun a ha i hi => hDim i (collectSurfaceApp_dimOccurs_arg hC2 ha hi))
        (fun a ha y hy => hName y (collectSurfaceApp_varFree_arg hC2 ha hy)) hRec)
  case globalAppQual =>
    refine fun {ctx m g _ _ _ _ _ _} hC2 hC1 hNotTctx hMatch _ _ hArgs ih_hArgs => fun {rec? d2 d1 t2 t1} hTctx hDim hName hRec => ?_
    have hfg : surfaceVarFree g _ = true :=
      collectSurfaceApp_varFree_hd hC2 (by simp [surfaceVarFree, nameEq_refl])
    rcases nameOk_of_nameMatchable (hName g hfg) ((Bool.and_eq_true _ _).mp hMatch).1 with ⟨tgt, h2, h1⟩
    have hGlob1 : resolveCore t1 g = some (.global g) :=
      resolveCore_of_not_mem (by rw [← hTctx]; exact hNotTctx)
    rw [hGlob1] at h1
    simp only [Option.some.injEq] at h1
    subst h1
    exact .globalAppQual hC2 hC1 h2
      (ih_hArgs hTctx
        (fun a ha i hi => hDim i (collectSurfaceApp_dimOccurs_arg hC2 ha hi))
        (fun a ha y hy => hName y (collectSurfaceApp_varFree_arg hC2 ha hy)) hRec)
  case qualGlobalApp =>
    refine fun hC2 hC1 _ hArgs ih_hArgs => fun hTctx hDim hName hRec => ?_
    exact .qualGlobalApp hC2 hC1
      (ih_hArgs hTctx
        (fun a ha i hi => hDim i (collectSurfaceApp_dimOccurs_arg hC2 ha hi))
        (fun a ha y hy => hName y (collectSurfaceApp_varFree_arg hC2 ha hy)) hRec)
  case methodApp =>
    refine fun {ctx f _ _ _ _ _ _ _ _ _} hC2 hC1 hNotTctx hMatch _ _ _ _ _ hArgs ih_hArgs =>
      fun {rec? d2 d1 t2 t1} hTctx hDim hName hRec => ?_
    have hff : surfaceVarFree f _ = true :=
      collectSurfaceApp_varFree_hd hC2 (by simp [surfaceVarFree, nameEq_refl])
    rcases nameOk_of_nameMatchable (hName f hff) ((Bool.and_eq_true _ _).mp hMatch).1 with ⟨tgt, h2, h1⟩
    have hGlob1 : resolveCore t1 f = some (.global f) :=
      resolveCore_of_not_mem (by rw [← hTctx]; exact hNotTctx)
    rw [hGlob1] at h1
    simp only [Option.some.injEq] at h1
    subst h1
    exact .methodApp hC2 hC1 h2
      (ih_hArgs hTctx
        (fun a ha i hi => hDim i (collectSurfaceApp_dimOccurs_arg hC2 ha hi))
        (fun a ha y hy => hName y (collectSurfaceApp_varFree_arg hC2 ha hy)) hRec)
  case noImpApp =>
    refine fun _ hF hU ih_hF ih_hU => fun hTctx hDim hName hRec => ?_
    exact .app
      (ih_hF hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hU hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
  case recSelfCall =>
    refine fun {ctx rc surfaceExpr surfaceArgs lvls?} hRc _ hDisj => fun {rec? d2 d1 t2 t1} hTctx hDim hName hRec => ?_
    rw [hRc] at hRec
    cases rec? with
    | none => exact False.elim hRec
    | some rb =>
        rcases hRec with ⟨hFnEq, hExpEq, hAllEq, hScrEq, hRecEq, hIhEq, hFn, hR, hIh, hParams, hExp⟩
        rw [hIhEq]
        refine .recSelfCall (surfaceArgs := surfaceArgs) (lvls? := lvls?) hFn hIh ?_
        rw [hFnEq, hExpEq, hAllEq, hScrEq, hRecEq] at hDisj
        rcases hDisj with ⟨hC2, _, hMA⟩ | ⟨hC2, hMA⟩
        · exact Or.inl ⟨hC2, matchRecArgs_aligned hExp hR hParams hMA⟩
        · exact Or.inr ⟨hC2, matchRecArgs_aligned (fun _ hp => hp) hR hParams hMA⟩
  case pi =>
    refine fun hA hB ih_hA ih_hB => fun hTctx hDim hName hRec => ?_
    exact .pi
      (ih_hA hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hB (by simp [ValCtx.bindVar, hTctx])
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => nameOk_bindVar_shared (fun hne => hName y (by simp [surfaceVarFree, nameEq_false_iff.mpr hne, hy])))
        (recOpt_bindVar_shared hRec))
  case piCode =>
    refine fun hA hB ih_hA ih_hB => fun hTctx hDim hName hRec => ?_
    exact .piCode
      (ih_hA hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hB (by simp [ValCtx.bindVar, hTctx])
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => nameOk_bindVar_shared (fun hne => hName y (by simp [surfaceVarFree, nameEq_false_iff.mpr hne, hy])))
        (recOpt_bindVar_shared hRec))
  case sigma =>
    refine fun hA hB ih_hA ih_hB => fun hTctx hDim hName hRec => ?_
    exact .sigma
      (ih_hA hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hB (by simp [ValCtx.bindVar, hTctx])
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => nameOk_bindVar_shared (fun hne => hName y (by simp [surfaceVarFree, nameEq_false_iff.mpr hne, hy])))
        (recOpt_bindVar_shared hRec))
  case sigmaCode =>
    refine fun hA hB ih_hA ih_hB => fun hTctx hDim hName hRec => ?_
    exact .sigmaCode
      (ih_hA hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hB (by simp [ValCtx.bindVar, hTctx])
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => nameOk_bindVar_shared (fun hne => hName y (by simp [surfaceVarFree, nameEq_false_iff.mpr hne, hy])))
        (recOpt_bindVar_shared hRec))
  case pathP =>
    refine fun hA h0 h1 ih_hA ih_h0 ih_h1 => fun hTctx hDim hName hRec => ?_
    exact .pathP
      (ih_hA hTctx
        (dimOk_cons_shared (fun j hne hj => hDim j (by simp [surfaceDimOccurs, hne, hj])))
        (fun y hy => nameOk_bindDim (hName y (by simp [surfaceVarFree, hy]))) hRec)
      (ih_h0 hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_h1 hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
  case pathPCode =>
    refine fun hA h0 h1 ih_hA ih_h0 ih_h1 => fun hTctx hDim hName hRec => ?_
    exact .pathPCode
      (ih_hA hTctx
        (dimOk_cons_shared (fun j hne hj => hDim j (by simp [surfaceDimOccurs, hne, hj])))
        (fun y hy => nameOk_bindDim (hName y (by simp [surfaceVarFree, hy]))) hRec)
      (ih_h0 hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_h1 hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
  case cPi =>
    refine fun hA hB ih_hA ih_hB => fun hTctx hDim hName hRec => ?_
    exact .cPi
      (ih_hA hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hB (by simp [ValCtx.bindVar, hTctx])
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => nameOk_bindVar_shared (fun hne => hName y (by simp [surfaceVarFree, nameEq_false_iff.mpr hne, hy])))
        (recOpt_bindVar_shared hRec))
  case cSigma =>
    refine fun hA hB ih_hA ih_hB => fun hTctx hDim hName hRec => ?_
    exact .cSigma
      (ih_hA hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hB (by simp [ValCtx.bindVar, hTctx])
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => nameOk_bindVar_shared (fun hne => hName y (by simp [surfaceVarFree, nameEq_false_iff.mpr hne, hy])))
        (recOpt_bindVar_shared hRec))
  case cPathP =>
    refine fun hA h0 h1 ih_hA ih_h0 ih_h1 => fun hTctx hDim hName hRec => ?_
    exact .cPathP
      (ih_hA hTctx
        (dimOk_cons_shared (fun j hne hj => hDim j (by simp [surfaceDimOccurs, hne, hj])))
        (fun y hy => nameOk_bindDim (hName y (by simp [surfaceVarFree, hy]))) hRec)
      (ih_h0 hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_h1 hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
  case id =>
    refine fun hA h0 h1 ih_hA ih_h0 ih_h1 => fun hTctx hDim hName hRec => ?_
    exact .id
      (ih_hA hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_h0 hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_h1 hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
  case idCode =>
    refine fun hA h0 h1 ih_hA ih_h0 ih_h1 => fun hTctx hDim hName hRec => ?_
    exact .idCode
      (ih_hA hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_h0 hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_h1 hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
  case cId =>
    refine fun hA h0 h1 ih_hA ih_h0 ih_h1 => fun hTctx hDim hName hRec => ?_
    exact .cId
      (ih_hA hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_h0 hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_h1 hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
  case quot =>
    refine fun hA hR ih_hA ih_hR => fun hTctx hDim hName hRec => ?_
    exact .quot
      (ih_hA hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hR (by simp [ValCtx.bindVar, hTctx])
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun v hv => nameOk_bindVar_shared (fun hney =>
          nameOk_bindVar_shared (fun hnex =>
            hName v (by simp [surfaceVarFree, nameEq_false_iff.mpr hnex, nameEq_false_iff.mpr hney, hv]))))
        (recOpt_bindVar_shared (recOpt_bindVar_shared hRec)))
  case quotCode =>
    refine fun hA hR ih_hA ih_hR => fun hTctx hDim hName hRec => ?_
    exact .quotCode
      (ih_hA hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hR (by simp [ValCtx.bindVar, hTctx])
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun v hv => nameOk_bindVar_shared (fun hney =>
          nameOk_bindVar_shared (fun hnex =>
            hName v (by simp [surfaceVarFree, nameEq_false_iff.mpr hnex, nameEq_false_iff.mpr hney, hv]))))
        (recOpt_bindVar_shared (recOpt_bindVar_shared hRec)))
  case cQuot =>
    refine fun hA hR ih_hA ih_hR => fun hTctx hDim hName hRec => ?_
    exact .cQuot
      (ih_hA hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hR (by simp [ValCtx.bindVar, hTctx])
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun v hv => nameOk_bindVar_shared (fun hney =>
          nameOk_bindVar_shared (fun hnex =>
            hName v (by simp [surfaceVarFree, nameEq_false_iff.mpr hnex, nameEq_false_iff.mpr hney, hv]))))
        (recOpt_bindVar_shared (recOpt_bindVar_shared hRec)))
  case quotEq =>
    refine fun h0 h1 hRel ih_h0 ih_h1 ih_hRel => fun hTctx hDim hName hRec => ?_
    exact .quotEq
      (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
      (ih_h0 hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_h1 hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hRel hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
  case quotTrunc =>
    refine fun hX hY hP hQ ih_hX ih_hY ih_hP ih_hQ => fun hTctx hDim hName hRec => ?_
    exact .quotTrunc
      (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
      (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
      (ih_hX hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hY hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hP hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hQ hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
  case pushout =>
    refine fun hA hB hC hF hG ih_hA ih_hB ih_hC ih_hF ih_hG => fun hTctx hDim hName hRec => ?_
    exact .pushout
      (ih_hA hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hB hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hC hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hF hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hG hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
  case pushoutCode =>
    refine fun hA hB hC hF hG ih_hA ih_hB ih_hC ih_hF ih_hG => fun hTctx hDim hName hRec => ?_
    exact .pushoutCode
      (ih_hA hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hB hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hC hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hF hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hG hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
  case cPushout =>
    refine fun hA hB hC hF hG ih_hA ih_hB ih_hC ih_hF ih_hG => fun hTctx hDim hName hRec => ?_
    exact .cPushout
      (ih_hA hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hB hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hC hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hF hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hG hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
  case glueP =>
    refine fun hF hG hC ih_hF ih_hG ih_hC => fun hTctx hDim hName hRec => ?_
    exact .glueP
      (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
      (ih_hF hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hG hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hC hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
  case arrow =>
    refine fun hNF hA hB ih_hA ih_hB => fun hTctx hDim hName hRec => ?_
    exact .arrow
      (ih_hA hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (bindingPreserved_weakenCoreVar hNF
        (ih_hB hTctx
          (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
          (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec))
  case arrowCode =>
    refine fun hNF hA hB ih_hA ih_hB => fun hTctx hDim hName hRec => ?_
    exact .arrowCode
      (ih_hA hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (bindingPreserved_weakenCoreVar hNF
        (ih_hB hTctx
          (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
          (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec))
  case prod =>
    refine fun hNF hA hB ih_hA ih_hB => fun hTctx hDim hName hRec => ?_
    exact .prod
      (ih_hA hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (bindingPreserved_weakenCoreVar hNF
        (ih_hB hTctx
          (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
          (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec))
  case prodCode =>
    refine fun hNF hA hB ih_hA ih_hB => fun hTctx hDim hName hRec => ?_
    exact .prodCode
      (ih_hA hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (bindingPreserved_weakenCoreVar hNF
        (ih_hB hTctx
          (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
          (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec))
  case path =>
    refine fun hNF hA h0 h1 ih_hA ih_h0 ih_h1 => fun hTctx hDim hName hRec => ?_
    exact .path
      (bindingPreserved_weakenCoreDim hNF
        (ih_hA hTctx
          (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
          (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec))
      (ih_h0 hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_h1 hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
  case pathCode =>
    refine fun hNF hA h0 h1 ih_hA ih_h0 ih_h1 => fun hTctx hDim hName hRec => ?_
    exact .pathCode
      (bindingPreserved_weakenCoreDim hNF
        (ih_hA hTctx
          (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
          (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec))
      (ih_h0 hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_h1 hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
  case eqPath =>
    refine fun _ h0 h1 ih_h0 ih_h1 => fun hTctx hDim hName hRec => ?_
    exact .eqPath
      (ih_h0 hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_h1 hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
  case eqPathCode =>
    refine fun _ h0 h1 ih_h0 ih_h1 => fun hTctx hDim hName hRec => ?_
    exact .eqPathCode
      (ih_h0 hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_h1 hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
  case lam =>
    refine fun hA hB ih_hA ih_hB => fun hTctx hDim hName hRec => ?_
    exact .lam
      (ih_hA hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hB (by simp [ValCtx.bindVar, hTctx])
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => nameOk_bindVar_shared (fun hne => hName y (by simp [surfaceVarFree, nameEq_false_iff.mpr hne, hy])))
        (recOpt_bindVar_shared hRec))
  case lamWild =>
    refine fun hNF _ hA hB ih_hA ih_hB => fun hTctx hDim hName hRec => ?_
    exact .lamWild
      (ih_hA hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hB (by simp [ValCtx.bindVar, hTctx])
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy =>
          have hne : y ≠ _ := by intro heq; subst heq; rw [hNF] at hy; cases hy
          nameOk_bindVar_coreOnly hne (hName y (by
            simp [surfaceVarFree, wildcardName, nameEq_refl, hy])))
        (recOpt_bindVar_coreOnly hRec))
  case plam =>
    refine fun hT ih_hT => fun hTctx hDim hName hRec => ?_
    exact .plam
      (ih_hT hTctx
        (dimOk_cons_shared (fun j hne hj => hDim j (by simp [surfaceDimOccurs, hne, hj])))
        (fun y hy => nameOk_bindDim (hName y (by simp [surfaceVarFree, hy]))) hRec)
  case split =>
    refine fun hφ hψ hT hU ih_hT ih_hU => fun hTctx hDim hName hRec => ?_
    exact .split
      (cofBindingPreserved_of_alphaEq hφ (fun i hi => hDim i (by simp [surfaceDimOccurs, hi])))
      (cofBindingPreserved_of_alphaEq hψ (fun i hi => hDim i (by simp [surfaceDimOccurs, hi])))
      (ih_hT hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hU hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
  case glue =>
    refine fun hφ hT hE hB ih_hT ih_hE ih_hB => fun hTctx hDim hName hRec => ?_
    exact .glue
      (cofBindingPreserved_of_alphaEq hφ (fun i hi => hDim i (by simp [surfaceDimOccurs, hi])))
      (ih_hT hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hE hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hB hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
  case cGlue =>
    refine fun hφ hT hE hB ih_hT ih_hE ih_hB => fun hTctx hDim hName hRec => ?_
    exact .cGlue
      (cofBindingPreserved_of_alphaEq hφ (fun i hi => hDim i (by simp [surfaceDimOccurs, hi])))
      (ih_hT hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hE hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hB hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
  case glueTm =>
    refine fun hφ hT hE ht hB ha ih_hT ih_hE ih_ht ih_hB ih_ha => fun hTctx hDim hName hRec => ?_
    exact .glueTm
      (cofBindingPreserved_of_alphaEq hφ (fun i hi => hDim i (by simp [surfaceDimOccurs, hi])))
      (ih_hT hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hE hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_ht hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hB hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_ha hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
  case unglue =>
    refine fun hφ hE hB hG ih_hE ih_hB ih_hG => fun hTctx hDim hName hRec => ?_
    exact .unglue
      (cofBindingPreserved_of_alphaEq hφ (fun i hi => hDim i (by simp [surfaceDimOccurs, hi])))
      (ih_hE hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hB hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hG hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
  case com =>
    refine fun hφ hA hT hB ih_hA ih_hT ih_hB => fun hTctx hDim hName hRec => ?_
    exact .com
      (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
      (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
      (cofBindingPreserved_of_alphaEq hφ (fun i hi => hDim i (by simp [surfaceDimOccurs, hi])))
      (ih_hA hTctx
        (dimOk_cons_shared (fun j hne hj => hDim j (by simp [surfaceDimOccurs, hne, hj])))
        (fun y hy => nameOk_bindDim (hName y (by simp [surfaceVarFree, hy]))) hRec)
      (ih_hT hTctx
        (dimOk_cons_shared (fun j hne hj => hDim j (by simp [surfaceDimOccurs, hne, hj])))
        (fun y hy => nameOk_bindDim (hName y (by simp [surfaceVarFree, hy]))) hRec)
      (ih_hB hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
  case fhcom =>
    refine fun hφ hA hT hB ih_hA ih_hT ih_hB => fun hTctx hDim hName hRec => ?_
    exact .fhcom
      (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
      (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
      (cofBindingPreserved_of_alphaEq hφ (fun i hi => hDim i (by simp [surfaceDimOccurs, hi])))
      (ih_hA hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hT hTctx
        (dimOk_cons_shared (fun j hne hj => hDim j (by simp [surfaceDimOccurs, hne, hj])))
        (fun y hy => nameOk_bindDim (hName y (by simp [surfaceVarFree, hy]))) hRec)
      (ih_hB hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
  case coe =>
    refine fun hA hB ih_hA ih_hB => fun hTctx hDim hName hRec => ?_
    exact .coe
      (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
      (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
      (ih_hA hTctx
        (dimOk_cons_shared (fun j hne hj => hDim j (by simp [surfaceDimOccurs, hne, hj])))
        (fun y hy => nameOk_bindDim (hName y (by simp [surfaceVarFree, hy]))) hRec)
      (ih_hB hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
  case coeSusp =>
    refine fun hA hB ih_hA ih_hB => fun hTctx hDim hName hRec => ?_
    exact .coeSusp
      (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
      (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
      (ih_hA hTctx
        (dimOk_cons_shared (fun j hne hj => hDim j (by simp [surfaceDimOccurs, hne, hj])))
        (fun y hy => nameOk_bindDim (hName y (by simp [surfaceVarFree, hy]))) hRec)
      (ih_hB hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
  case coeTrunc =>
    refine fun hA hB ih_hA ih_hB => fun hTctx hDim hName hRec => ?_
    exact .coeTrunc
      (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
      (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
      (ih_hA hTctx
        (dimOk_cons_shared (fun j hne hj => hDim j (by simp [surfaceDimOccurs, hne, hj])))
        (fun y hy => nameOk_bindDim (hName y (by simp [surfaceVarFree, hy]))) hRec)
      (ih_hB hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
  case coeId =>
    refine fun hA h0 h1 hB ih_hA ih_h0 ih_h1 ih_hB => fun hTctx hDim hName hRec => ?_
    exact .coeId
      (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
      (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
      (ih_hA hTctx
        (dimOk_cons_shared (fun j hne hj => hDim j (by simp [surfaceDimOccurs, hne, hj])))
        (fun y hy => nameOk_bindDim (hName y (by simp [surfaceVarFree, hy]))) hRec)
      (ih_h0 hTctx
        (dimOk_cons_shared (fun j hne hj => hDim j (by simp [surfaceDimOccurs, hne, hj])))
        (fun y hy => nameOk_bindDim (hName y (by simp [surfaceVarFree, hy]))) hRec)
      (ih_h1 hTctx
        (dimOk_cons_shared (fun j hne hj => hDim j (by simp [surfaceDimOccurs, hne, hj])))
        (fun y hy => nameOk_bindDim (hName y (by simp [surfaceVarFree, hy]))) hRec)
      (ih_hB hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
  case coeQuot =>
    refine fun hA hR hB ih_hA ih_hR ih_hB => fun hTctx hDim hName hRec => ?_
    exact .coeQuot
      (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
      (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
      (ih_hA hTctx
        (dimOk_cons_shared (fun j hne hj => hDim j (by simp [surfaceDimOccurs, hne, hj])))
        (fun y hy => nameOk_bindDim (hName y (by simp [surfaceVarFree, hy]))) hRec)
      (ih_hR (by simp [ValCtx.bindVar, ValCtx.bindDim, hTctx])
        (dimOk_cons_shared (fun j hne hj => hDim j (by simp [surfaceDimOccurs, hne, hj])))
        (fun v hv => nameOk_bindVar_shared (fun hney =>
          nameOk_bindVar_shared (fun hnex =>
            nameOk_bindDim (hName v (by simp [surfaceVarFree, nameEq_false_iff.mpr hnex, nameEq_false_iff.mpr hney, hv])))))
        (recOpt_bindVar_shared (recOpt_bindVar_shared hRec)))
      (ih_hB hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
  case coePushout =>
    refine fun hA hB hC hF hG hBb ih_hA ih_hB ih_hC ih_hF ih_hG ih_hBb => fun hTctx hDim hName hRec => ?_
    exact .coePushout
      (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
      (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
      (ih_hA hTctx
        (dimOk_cons_shared (fun j hne hj => hDim j (by simp [surfaceDimOccurs, hne, hj])))
        (fun y hy => nameOk_bindDim (hName y (by simp [surfaceVarFree, hy]))) hRec)
      (ih_hB hTctx
        (dimOk_cons_shared (fun j hne hj => hDim j (by simp [surfaceDimOccurs, hne, hj])))
        (fun y hy => nameOk_bindDim (hName y (by simp [surfaceVarFree, hy]))) hRec)
      (ih_hC hTctx
        (dimOk_cons_shared (fun j hne hj => hDim j (by simp [surfaceDimOccurs, hne, hj])))
        (fun y hy => nameOk_bindDim (hName y (by simp [surfaceVarFree, hy]))) hRec)
      (ih_hF hTctx
        (dimOk_cons_shared (fun j hne hj => hDim j (by simp [surfaceDimOccurs, hne, hj])))
        (fun y hy => nameOk_bindDim (hName y (by simp [surfaceVarFree, hy]))) hRec)
      (ih_hG hTctx
        (dimOk_cons_shared (fun j hne hj => hDim j (by simp [surfaceDimOccurs, hne, hj])))
        (fun y hy => nameOk_bindDim (hName y (by simp [surfaceVarFree, hy]))) hRec)
      (ih_hBb hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
  case hcom =>
    refine fun hφ hA hT hB ih_hA ih_hT ih_hB => fun hTctx hDim hName hRec => ?_
    exact .hcom
      (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
      (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
      (cofBindingPreserved_of_alphaEq hφ (fun i hi => hDim i (by simp [surfaceDimOccurs, hi])))
      (ih_hA hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hT hTctx
        (dimOk_cons_shared (fun j hne hj => hDim j (by simp [surfaceDimOccurs, hne, hj])))
        (fun y hy => nameOk_bindDim (hName y (by simp [surfaceVarFree, hy]))) hRec)
      (ih_hB hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
  case emptyRec =>
    refine fun hM hT ih_hM ih_hT => fun hTctx hDim hName hRec => ?_
    exact .emptyRec
      (ih_hM hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hT hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
  case boolRec =>
    refine fun hM hT h0 h1 ih_hM ih_hT ih_h0 ih_h1 => fun hTctx hDim hName hRec => ?_
    exact .boolRec
      (ih_hM hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hT hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_h0 hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_h1 hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
  case natRec =>
    refine fun hM hZ hS hT ih_hM ih_hZ ih_hS ih_hT => fun hTctx hDim hName hRec => ?_
    exact .natRec
      (ih_hM hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hZ hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hS (by simp [ValCtx.bindVar, hTctx])
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => nameOk_bindVar_shared (fun hner =>
          nameOk_bindVar_shared (fun hnek =>
            hName y (by simp [surfaceVarFree, nameEq_false_iff.mpr hnek, nameEq_false_iff.mpr hner, hy]))))
        (recOpt_bindVar_shared (recOpt_bindVar_shared hRec)))
      (ih_hT hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
  case sumRec =>
    refine fun hM hU hV hT ih_hM ih_hU ih_hV ih_hT => fun hTctx hDim hName hRec => ?_
    exact .sumRec
      (ih_hM hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hU (by simp [ValCtx.bindVar, hTctx])
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => nameOk_bindVar_shared (fun hne => hName y (by simp [surfaceVarFree, nameEq_false_iff.mpr hne, hy])))
        (recOpt_bindVar_shared hRec))
      (ih_hV (by simp [ValCtx.bindVar, hTctx])
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => nameOk_bindVar_shared (fun hne => hName y (by simp [surfaceVarFree, nameEq_false_iff.mpr hne, hy])))
        (recOpt_bindVar_shared hRec))
      (ih_hT hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
  case listRec =>
    refine fun hM hZ hC hXs ih_hM ih_hZ ih_hC ih_hXs => fun hTctx hDim hName hRec => ?_
    exact .listRec
      (ih_hM hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hZ hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hC (by simp [ValCtx.bindVar, hTctx])
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => nameOk_bindVar_shared (fun hner =>
          nameOk_bindVar_shared (fun hnet =>
            nameOk_bindVar_shared (fun hneh =>
              hName y (by simp [surfaceVarFree, nameEq_false_iff.mpr hneh, nameEq_false_iff.mpr hnet, nameEq_false_iff.mpr hner, hy])))))
        (recOpt_bindVar_shared (recOpt_bindVar_shared (recOpt_bindVar_shared hRec))))
      (ih_hXs hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
  case s1Rec =>
    refine fun hM hB hL hSc ih_hM ih_hB ih_hL ih_hSc => fun hTctx hDim hName hRec => ?_
    exact .s1Rec
      (ih_hM hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hB hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hL hTctx
        (dimOk_cons_shared (fun j hne hj => hDim j (by simp [surfaceDimOccurs, hne, hj])))
        (fun y hy => nameOk_bindDim (hName y (by simp [surfaceVarFree, hy]))) hRec)
      (ih_hSc hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
  case suspRec =>
    refine fun hM hN hS hMer hSc ih_hM ih_hN ih_hS ih_hMer ih_hSc => fun hTctx hDim hName hRec => ?_
    exact .suspRec
      (ih_hM hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hN hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hS hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hMer (by simp [ValCtx.bindDim, ValCtx.bindVar, hTctx])
        (dimOk_cons_shared (fun j hne hj => hDim j (by simp [surfaceDimOccurs, hne, hj])))
        (fun y hy => nameOk_bindDim (nameOk_bindVar_shared (fun hne =>
          hName y (by simp [surfaceVarFree, nameEq_false_iff.mpr hne, hy]))))
        (recOpt_bindVar_shared hRec))
      (ih_hSc hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
  case truncRec =>
    refine fun hM hF hSq hSc ih_hM ih_hF ih_hSq ih_hSc => fun hTctx hDim hName hRec => ?_
    exact .truncRec
      (ih_hM hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hF (by simp [ValCtx.bindVar, hTctx])
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => nameOk_bindVar_shared (fun hne => hName y (by simp [surfaceVarFree, nameEq_false_iff.mpr hne, hy])))
        (recOpt_bindVar_shared hRec))
      (ih_hSq hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hSc hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
  case idRec =>
    refine fun hC hA h0 hD hE ih_hC ih_hA ih_h0 ih_hD ih_hE => fun hTctx hDim hName hRec => ?_
    exact .idRec
      (ih_hC (by simp [ValCtx.bindVar, hTctx])
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => nameOk_bindVar_shared (fun hnep =>
          nameOk_bindVar_shared (fun hney =>
            hName y (by simp [surfaceVarFree, nameEq_false_iff.mpr hney, nameEq_false_iff.mpr hnep, hy]))))
        (recOpt_bindVar_shared (recOpt_bindVar_shared hRec)))
      (ih_hA hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_h0 hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hD hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hE hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
  case quotRec =>
    refine fun hM hF hEq hTr hSc ih_hM ih_hF ih_hEq ih_hTr ih_hSc => fun hTctx hDim hName hRec => ?_
    exact .quotRec
      (ih_hM hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hF (by simp [ValCtx.bindVar, hTctx])
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => nameOk_bindVar_shared (fun hne => hName y (by simp [surfaceVarFree, nameEq_false_iff.mpr hne, hy])))
        (recOpt_bindVar_shared hRec))
      (ih_hEq hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hTr hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hSc hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
  case pushoutRec =>
    refine fun hM hFl hFr hFg hSc ih_hM ih_hFl ih_hFr ih_hFg ih_hSc => fun hTctx hDim hName hRec => ?_
    exact .pushoutRec
      (ih_hM hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hFl (by simp [ValCtx.bindVar, hTctx])
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => nameOk_bindVar_shared (fun hne => hName y (by simp [surfaceVarFree, nameEq_false_iff.mpr hne, hy])))
        (recOpt_bindVar_shared hRec))
      (ih_hFr (by simp [ValCtx.bindVar, hTctx])
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => nameOk_bindVar_shared (fun hne => hName y (by simp [surfaceVarFree, nameEq_false_iff.mpr hne, hy])))
        (recOpt_bindVar_shared hRec))
      (ih_hFg (by simp [ValCtx.bindDim, ValCtx.bindVar, hTctx])
        (dimOk_cons_shared (fun j hne hj => hDim j (by simp [surfaceDimOccurs, hne, hj])))
        (fun y hy => nameOk_bindDim (nameOk_bindVar_shared (fun hne =>
          hName y (by simp [surfaceVarFree, nameEq_false_iff.mpr hne, hy]))))
        (recOpt_bindVar_shared hRec))
      (ih_hSc hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
  case proj =>
    refine fun hRes hChain hE ih_hE => fun hTctx hDim hName hRec => ?_
    exact .proj hRes hChain
      (ih_hE hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
  case letBeta =>
    refine fun hTy hE hB ih_hTy ih_hE ih_hB => fun hTctx hDim hName hRec => ?_
    exact .letBeta
      (ih_hTy hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hE hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hB (by simp [ValCtx.bindVar, hTctx])
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => nameOk_bindVar_shared (fun hne => hName y (by simp [surfaceVarFree, nameEq_false_iff.mpr hne, hy])))
        (recOpt_bindVar_shared hRec))
  case letBetaAnn =>
    refine fun hTy hE hB ih_hTy ih_hE ih_hB => fun hTctx hDim hName hRec => ?_
    exact .letBetaAnn
      (ih_hTy hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hE hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hB (by simp [ValCtx.bindVar, hTctx])
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => nameOk_bindVar_shared (fun hne => hName y (by simp [surfaceVarFree, nameEq_false_iff.mpr hne, hy])))
        (recOpt_bindVar_shared hRec))
  case letZeta =>
    refine fun {ctx x ty? e body v1} _ hB ih_hB => fun hTctx hDim hName hRec => ?_
    refine .letZeta (ih_hB (by simp [ValCtx.bindLet, hTctx])
      (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
      (fun y hy => nameOk_bindLet
        (fun i hi => hDim i (by
          cases ty? with
          | none => simp [surfaceDimOccurs, hi]
          | some T =>
              simp only [surfaceDimOccurs, SurfaceExpr.anyScoped, surfaceBinOpDimOccurs, Bool.false_or, Bool.or_eq_true] at hi
              rcases hi with he | hT
              · simp [surfaceDimOccurs, he]
              · simp [surfaceDimOccurs, hT]))
        (fun z hz => hName z (by
          cases ty? with
          | none => simp [surfaceVarFree, hz]
          | some T =>
              simp only [surfaceVarFree, SurfaceExpr.anyScoped, Bool.false_or, Bool.or_eq_true] at hz
              rcases hz with he | hT
              · simp [surfaceVarFree, he]
              · simp [surfaceVarFree, hT]))
        hRec
        (fun hne => hName y (by simp [surfaceVarFree, nameEq_false_iff.mpr hne, hy])))
      (recOpt_bindLet hRec))
  case matchEmpty =>
    refine fun hM hSc ih_hM ih_hSc => fun hTctx hDim hName hRec => ?_
    exact .matchEmpty
      (ih_hM hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hSc hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
  case matchBool =>
    refine fun hM hSc h0 h1 ih_hM ih_hSc ih_h0 ih_h1 => fun hTctx hDim hName hRec => ?_
    exact .matchBool
      (ih_hM hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hSc hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_h0 hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, surfacePatBinds, hy])) hRec)
      (ih_h1 hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, surfacePatBinds, hy])) hRec)
  case matchNat =>
    refine fun hNF hM hZ hS hSc ih_hM ih_hZ ih_hS ih_hSc => fun hTctx hDim hName hRec => ?_
    exact .matchNat
      (ih_hM hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hZ hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, surfacePatBinds, hy])) hRec)
      (ih_hS (by simp [ValCtx.bindRecHyp, ValCtx.bindVar, hTctx])
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy =>
          have hner : y ≠ _ := by intro heq; subst heq; rw [hNF] at hy; cases hy
          nameOk_hide hner (nameOk_bindVar_coreOnly hner
            (nameOk_bindVar_shared (fun hnek =>
              hName y (by simp [surfaceVarFree, surfacePatBinds, nameEq_false_iff.mpr hnek, hy])))))
        (recOpt_bindVar_coreOnly (recOpt_bindVar_shared hRec)))
      (ih_hSc hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
  case matchSum =>
    refine fun hM hU hV hSc ih_hM ih_hU ih_hV ih_hSc => fun hTctx hDim hName hRec => ?_
    exact .matchSum
      (ih_hM hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hU (by simp [ValCtx.bindVar, hTctx])
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => nameOk_bindVar_shared (fun hne =>
          hName y (by simp [surfaceVarFree, surfacePatBinds, nameEq_false_iff.mpr hne, hy])))
        (recOpt_bindVar_shared hRec))
      (ih_hV (by simp [ValCtx.bindVar, hTctx])
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => nameOk_bindVar_shared (fun hne =>
          hName y (by simp [surfaceVarFree, surfacePatBinds, nameEq_false_iff.mpr hne, hy])))
        (recOpt_bindVar_shared hRec))
      (ih_hSc hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
  case matchList =>
    refine fun hNF hM hZ hC hSc ih_hM ih_hZ ih_hC ih_hSc => fun hTctx hDim hName hRec => ?_
    exact .matchList
      (ih_hM hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hZ hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, surfacePatBinds, hy])) hRec)
      (ih_hC (by simp [ValCtx.bindRecHyp, ValCtx.bindVar, hTctx])
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy =>
          have hner : y ≠ _ := by intro heq; subst heq; rw [hNF] at hy; cases hy
          nameOk_hide hner (nameOk_bindVar_coreOnly hner
            (nameOk_bindVar_shared (fun hnet =>
              nameOk_bindVar_shared (fun hneh =>
                hName y (by simp [surfaceVarFree, surfacePatBinds, nameEq_false_iff.mpr hneh, nameEq_false_iff.mpr hnet, hy]))))))
        (recOpt_bindVar_coreOnly (recOpt_bindVar_shared (recOpt_bindVar_shared hRec))))
      (ih_hSc hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
  case matchS1 =>
    refine fun hM hB hL hSc ih_hM ih_hB ih_hL ih_hSc => fun hTctx hDim hName hRec => ?_
    exact .matchS1
      (ih_hM hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hB hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, surfacePatBinds, hy])) hRec)
      (ih_hL hTctx
        (dimOk_cons_shared (fun j hne hj => hDim j (by simp [surfaceDimOccurs, hne, hj])))
        (fun y hy => nameOk_bindDim (hName y (by simp [surfaceVarFree, surfacePatBinds, hy]))) hRec)
      (ih_hSc hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
  case matchSusp =>
    refine fun hM hN hS hMer hSc ih_hM ih_hN ih_hS ih_hMer ih_hSc => fun hTctx hDim hName hRec => ?_
    exact .matchSusp
      (ih_hM hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hN hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, surfacePatBinds, hy])) hRec)
      (ih_hS hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, surfacePatBinds, hy])) hRec)
      (ih_hMer (by simp [ValCtx.bindDim, ValCtx.bindVar, hTctx])
        (dimOk_cons_shared (fun j hne hj => hDim j (by simp [surfaceDimOccurs, hne, hj])))
        (fun y hy => nameOk_bindDim (nameOk_bindVar_shared (fun hne =>
          hName y (by simp [surfaceVarFree, surfacePatBinds, nameEq_false_iff.mpr hne, hy]))))
        (recOpt_bindVar_shared hRec))
      (ih_hSc hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
  case matchTrunc =>
    refine fun hM hF hSq hSc ih_hM ih_hF ih_hSq ih_hSc => fun hTctx hDim hName hRec => ?_
    exact .matchTrunc
      (ih_hM hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)
      (ih_hF (by simp [ValCtx.bindVar, hTctx])
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => nameOk_bindVar_shared (fun hne =>
          hName y (by simp [surfaceVarFree, surfacePatBinds, nameEq_false_iff.mpr hne, hy])))
        (recOpt_bindVar_shared hRec))
      (ih_hSq hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, surfacePatBinds, hy])) hRec)
      (ih_hSc hTctx
        (fun i hi => hDim i (by simp [surfaceDimOccurs, hi]))
        (fun y hy => hName y (by simp [surfaceVarFree, hy])) hRec)

/-! ### Declaration & Multi-Module Binding Preservation -/

private theorem nameOk_empty (y : Name) : NameOk [] [] [] [] y :=
  ⟨.global y, rfl, resolveCore_nil y⟩

private theorem memName_filter_map {p : SurfaceParam → Bool} {ps : List SurfaceParam} {q : Name}
    (h : memName q ((ps.filter p).map (·.name)) = true) :
    memName q (ps.map (·.name)) = true := by
  induction ps with
  | nil => cases h
  | cons a as ih =>
      simp only [List.filter, List.map, memName_cons] at h ⊢
      cases hpa : p a with
      | true =>
          rw [hpa] at h
          simp only [List.map, memName_cons] at h
          cases hqa : nameEq q a.name with
          | true => simp
          | false => simp [hqa] at h ⊢; exact ih h
      | false =>
          rw [hpa] at h
          cases hqa : nameEq q a.name with
          | true => simp
          | false => simp at h ⊢; exact ih h

private theorem surfaceMotiveMatch_preserves_binding {ctx m? x C' rec? d2 d1 t2 t1}
    (hTctx : ctx.tctx = t1.map Prod.fst)
    (hDim : ∀ i, surfaceMotiveDimOccurs i m? = true → resolveCore d1 i = some (resolveSurfaceDim d2 i))
    (hName : ∀ y, surfaceMotiveVarFree y m? = true → NameOk d1 t1 ctx.letEnv t2 y)
    (hRec : RecOptAligned ctx.recCtx rec? t2 t1)
    (h : SurfaceMotiveMatch ctx m? x C') :
    MotiveBindingPreserved rec? d2 d1 t2 t1 m? x C' := by
  cases h with
  | none => exact .none
  | some hC =>
      exact .some (surfaceMatches_preserves_binding
        (by simp [ValCtx.bindVar, hTctx])
        (fun i hi => hDim i hi)
        (fun y hy => nameOk_bindVar_shared (fun hne =>
          hName y (by simp [surfaceMotiveVarFree, nameEq_false_iff.mpr hne, hy])))
        (recOpt_bindVar_shared hRec)
        hC)

/-! ### Scrutinee slots in root-level recursive branches (issue #38)

Inside a branch of a root-level structurally recursive `match`, the author's scrutinee is the
current call's argument, i.e. the branch's constructor form. The validator binds it as a zeta-`let`
(`ValCtx.bindScrut`) and the specification as a zeta slot (`scrutSlot`); these lemmas carry the
alignment invariants through that extra slot. -/

private theorem ne_of_memName_of_any_false {x y : Name} :
    ∀ {ps : List Name}, memName x ps = true → ps.any (nameEq · y) = false → x ≠ y
  | [], h, _ => by simp [memName_nil] at h
  | p :: ps, hm, ha => by
      simp only [List.any_cons, Bool.or_eq_false_iff] at ha
      cases hxp : nameEq x p with
      | true =>
          have hx := nameEq_true_iff.mp hxp; subst hx
          exact nameEq_false_iff.mp ha.1
      | false =>
          simp only [memName_cons, hxp, Bool.false_eq_true, ↓reduceIte] at hm
          exact ne_of_memName_of_any_false hm ha.2

private theorem recAligned_cons_scrutZeta {rc : RecCtx} {rb : RecBindInfo} {t2 t1} {rhs : SurfaceExpr}
    (hFn : rb.scrutName ≠ rb.selfFn) (hRv : rb.recVar ≠ rb.scrutName)
    (h : RecAligned rc rb t2 t1) :
    RecAligned rc rb ((rb.scrutName, .zeta [] none rhs) :: t2) t1 := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, hFnR, hRecR, hIh, hParams, hExp⟩
  refine ⟨h1, h2, h3, h4, h5, h6, ?_, ?_, hIh, ?_, hExp⟩
  · rw [resolveSurfaceVar_cons_zeta_ne (Ne.symm hFn)]; exact hFnR
  · intro hw; rw [resolveSurfaceVar_cons_zeta_ne hRv]; exact hRecR hw
  · intro p hp hpne hpw
    rcases hParams p hp hpne hpw with ⟨pid, hpid, hres⟩
    exact ⟨pid, hpid, by rw [resolveSurfaceVar_cons_zeta_ne hpne]; exact hres⟩

/-- A base branch checked under `ctx.bindScrut scrutName [] rhs` preserves binding in the author
    scope extended by the scrutinee's zeta slot. -/
private theorem surfaceMatches_preserves_binding_scrutBase {ctx : ValCtx} {scrutName : Name}
    {rhs e : SurfaceExpr} {v1 : CoreExpr} {t2 t1}
    (hTctx : ctx.tctx = t1.map Prod.fst)
    (hName : ∀ y, NameOk [] t1 ctx.letEnv t2 y)
    (hRec : ctx.recCtx = none)
    (h : SurfaceMatches (ctx.bindScrut scrutName [] rhs) e v1) :
    BindingPreserved none [] [] (scrutSlot scrutName [] rhs t2) t1 e v1 := by
  have hc : ctx.bindScrut scrutName [] rhs = ctx.bindLet scrutName rhs := rfl
  have hs : scrutSlot scrutName [] rhs t2 = (scrutName, .zeta [] none rhs) :: t2 := rfl
  rw [hc] at h; rw [hs]
  exact surfaceMatches_preserves_binding (ctx := ctx.bindLet scrutName rhs)
    (by simp [ValCtx.bindLet, hTctx])
    (fun i _ => by rw [resolveCore_nil, resolveSurfaceDim_nil])
    (fun y _ => nameOk_bindLet (fun i _ => by rw [resolveCore_nil, resolveSurfaceDim_nil])
      (fun w _ => hName w) (by rw [hRec]; trivial) (fun _ => hName y))
    (by simp [ValCtx.bindLet, hRec, clearRecOn, RecOptAligned])
    h

/-- A recursive step branch checked under `ctx₁.bindScrut rb.scrutName pats rhs` with the
    recursion context `rc` preserves binding in the author scope `scrutSlot … t2`. -/
private theorem surfaceMatches_preserves_binding_scrutStep {ctx₁ : ValCtx} {rc : RecCtx}
    {rb : RecBindInfo} {pats : List Name} {rhs e : SurfaceExpr} {v1 : CoreExpr} {t2 t1}
    (hTctx : ctx₁.tctx = t1.map Prod.fst)
    (hName : ∀ y, surfaceVarFree y e = true → NameOk [] t1 ctx₁.letEnv t2 y)
    (hRhs : ∀ w, surfaceVarFree w rhs = true → NameOk [] t1 ctx₁.letEnv t2 w)
    (hRec1 : ctx₁.recCtx = none)
    (hFnNe : rb.scrutName ≠ rb.selfFn)
    (hRv : memName rb.recVar pats = true)
    (hAl : RecAligned rc rb t2 t1)
    (h : SurfaceMatches ((ctx₁.bindScrut rb.scrutName pats rhs).withRec (some rc)) e v1) :
    BindingPreserved (some rb) [] [] (scrutSlot rb.scrutName pats rhs t2) t1 e v1 := by
  unfold ValCtx.bindScrut at h
  unfold scrutSlot
  cases hp : pats.any (nameEq · rb.scrutName) with
  | true =>
      simp only [hp, ↓reduceIte] at h
      simp only [↓reduceIte]
      exact surfaceMatches_preserves_binding (ctx := ctx₁.withRec (some rc))
        (by simp [ValCtx.withRec, hTctx]) (fun i _ => by rw [resolveCore_nil, resolveSurfaceDim_nil])
        hName hAl h
  | false =>
      simp only [hp, Bool.false_eq_true, ↓reduceIte] at h
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact surfaceMatches_preserves_binding (ctx := (ctx₁.bindLet rb.scrutName rhs).withRec (some rc))
        (by simp [ValCtx.withRec, ValCtx.bindLet, hTctx])
        (fun i _ => by rw [resolveCore_nil, resolveSurfaceDim_nil])
        (fun y hy => nameOk_bindLet (fun i _ => by rw [resolveCore_nil, resolveSurfaceDim_nil])
          hRhs (by rw [hRec1]; trivial) (fun _ => hName y hy))
        (recAligned_cons_scrutZeta hFnNe (ne_of_memName_of_any_false hRv hp) hAl) h

private theorem memName_filter_not {p : Name} {sufNames : List Name}
    (params : List Name) :
    memName p (params.filter (fun q => !memName q sufNames)) = true ↔
      memName p params = true ∧ memName p sufNames = false := by
  induction params with
  | nil => simp [memName_nil]
  | cons q qs ih =>
      unfold List.filter
      cases hq : memName q sufNames with
      | true =>
          cases hpq : nameEq p q with
          | true =>
              have heq := nameEq_true_iff.mp hpq; subst heq
              simp only [Bool.not_true, memName_cons, nameEq_refl, ↓reduceIte, true_and, hq]
              exact ⟨fun h => by have h0 := ih.mp h; rw [hq] at h0; exact h0.2, fun h => by cases h⟩
          | false =>
              simp only [Bool.not_true, memName_cons, hpq, Bool.false_eq_true, ↓reduceIte]
              exact ih
      | false =>
          cases hpq : nameEq p q with
          | true =>
              have heq := nameEq_true_iff.mp hpq; subst heq
              simp only [Bool.not_false, memName_cons, nameEq_refl, ↓reduceIte, hq, and_self]
          | false =>
              simp only [Bool.not_false, memName_cons, hpq, Bool.false_eq_true, ↓reduceIte]
              exact ih

private theorem memName_sufPreNames {p : Name} {params : List Name} {suf : List SurfaceParam} :
    memName p (sufPreNames params suf) = true ↔
      memName p params = true ∧ memName p (suf.map (·.name)) = false :=
  memName_filter_not params

private theorem surfaceSuffixPiMatch_preserves_binding {ctx ps body coreBody t2 t1}
    (hTctx : ctx.tctx = t1.map Prod.fst)
    (hName : ∀ y, NameOk [] t1 ctx.letEnv t2 y)
    (hRec : ctx.recCtx = none)
    (h : SurfaceSuffixPiMatch ctx ps body coreBody) :
    SuffixPiBindingPreserved t2 t1 ps body coreBody := by
  induction h generalizing t2 t1 with
  | nil hBody =>
      exact .nil (surfaceMatches_preserves_binding hTctx
        (fun i _ => by rw [resolveCore_nil, resolveSurfaceDim_nil])
        (fun y _ => hName y)
        (by rw [hRec]; trivial)
        hBody)
  | cons _ ih =>
      exact .cons (ih
        (by simp [ValCtx.bindVar, hTctx])
        (fun y => nameOk_bindVar_shared (fun _ => hName y))
        (by simp [ValCtx.bindVar, hRec, clearRecOn]))

private theorem surfaceSuffixMotiveMatch_preserves_binding {ctx ps m? x C' t2 t1}
    (hTctx : ctx.tctx = t1.map Prod.fst)
    (hName : ∀ y, NameOk [] t1 ctx.letEnv t2 y)
    (hRec : ctx.recCtx = none)
    (h : SurfaceSuffixMotiveMatch ctx ps m? x C') :
    SuffixMotiveBindingPreserved t2 t1 ps m? x C' := by
  cases h with
  | none => exact .none
  | some hDisj hPi =>
      exact .some hDisj (surfaceSuffixPiMatch_preserves_binding
        (by simp [ValCtx.bindVar, hTctx])
        (fun y => nameOk_bindVar_shared (fun _ => hName y))
        (by simp [ValCtx.bindVar, hRec, clearRecOn])
        hPi)

private theorem surfaceSuffixLamMatch_preserves_binding {ctx ps body coreBody rec? t2 t1}
    (hTctx : ctx.tctx = t1.map Prod.fst)
    (hName : ∀ y, surfaceVarFree y body = true → NameOk [] t1 ctx.letEnv t2 y)
    (hRec : RecOptAligned ctx.recCtx rec? t2 t1)
    (h : SurfaceSuffixLamMatch ctx ps body coreBody) :
    SuffixLamBindingPreserved rec? t2 t1 ps body coreBody := by
  induction h generalizing t2 t1 with
  | nil hBody =>
      exact .nil (surfaceMatches_preserves_binding hTctx
        (fun i _ => by rw [resolveCore_nil, resolveSurfaceDim_nil])
        hName hRec hBody)
  | cons _ ih =>
      exact .cons (ih
        (by simp [ValCtx.bindVar, hTctx])
        (fun y hy => nameOk_bindVar_shared (fun _ => hName y hy))
        (recOpt_bindVar_shared hRec))

private theorem surfaceSuffixLamMatch_preserves_binding_scrutBase {ctx : ValCtx} {scrutName : Name}
    {ps : List SurfaceParam} {rhs e : SurfaceExpr} {v1 : CoreExpr} {t2 t1}
    (hTctx : ctx.tctx = t1.map Prod.fst)
    (hName : ∀ y, NameOk [] t1 ctx.letEnv t2 y)
    (hRec : ctx.recCtx = none)
    (h : SurfaceSuffixLamMatch (ctx.bindScrut scrutName [] rhs) ps e v1) :
    SuffixLamBindingPreserved none (scrutSlot scrutName [] rhs t2) t1 ps e v1 := by
  have hc : ctx.bindScrut scrutName [] rhs = ctx.bindLet scrutName rhs := rfl
  have hs : scrutSlot scrutName [] rhs t2 = (scrutName, .zeta [] none rhs) :: t2 := rfl
  rw [hc] at h; rw [hs]
  exact surfaceSuffixLamMatch_preserves_binding (ctx := ctx.bindLet scrutName rhs)
    (by simp [ValCtx.bindLet, hTctx])
    (fun y _ => nameOk_bindLet (fun i _ => by rw [resolveCore_nil, resolveSurfaceDim_nil])
      (fun w _ => hName w) (by rw [hRec]; trivial) (fun _ => hName y))
    (by simp [ValCtx.bindLet, hRec, clearRecOn, RecOptAligned])
    h

private theorem surfaceSuffixLamMatch_preserves_binding_scrutStep {ctx₁ : ValCtx} {rc : RecCtx}
    {rb : RecBindInfo} {ps : List SurfaceParam} {pats : List Name} {rhs e : SurfaceExpr} {v1 : CoreExpr} {t2 t1}
    (hTctx : ctx₁.tctx = t1.map Prod.fst)
    (hName : ∀ y, surfaceVarFree y e = true → NameOk [] t1 ctx₁.letEnv t2 y)
    (hRhs : ∀ w, surfaceVarFree w rhs = true → NameOk [] t1 ctx₁.letEnv t2 w)
    (hRec1 : ctx₁.recCtx = none)
    (hFnNe : rb.scrutName ≠ rb.selfFn)
    (hRv : memName rb.recVar pats = true)
    (hAl : RecAligned rc rb t2 t1)
    (h : SurfaceSuffixLamMatch ((ctx₁.bindScrut rb.scrutName pats rhs).withRec (some rc)) ps e v1) :
    SuffixLamBindingPreserved (some rb) (scrutSlot rb.scrutName pats rhs t2) t1 ps e v1 := by
  unfold ValCtx.bindScrut at h
  unfold scrutSlot
  cases hp : pats.any (nameEq · rb.scrutName) with
  | true =>
      simp only [hp, ↓reduceIte] at h
      simp only [↓reduceIte]
      exact surfaceSuffixLamMatch_preserves_binding (ctx := ctx₁.withRec (some rc))
        (by simp [ValCtx.withRec, hTctx]) hName hAl h
  | false =>
      simp only [hp, Bool.false_eq_true, ↓reduceIte] at h
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact surfaceSuffixLamMatch_preserves_binding (ctx := (ctx₁.bindLet rb.scrutName rhs).withRec (some rc))
        (by simp [ValCtx.withRec, ValCtx.bindLet, hTctx])
        (fun y hy => nameOk_bindLet (fun i _ => by rw [resolveCore_nil, resolveSurfaceDim_nil])
          hRhs (by rw [hRec1]; trivial) (fun _ => hName y hy))
        (recAligned_cons_scrutZeta hFnNe (ne_of_memName_of_any_false hRv hp) hAl) h

private theorem surfaceParamsTyMatch_preserves_binding_aux {ctx ps retTy coreTy t2 t1}
    (hTctx : ctx.tctx = t1.map Prod.fst)
    (hName : ∀ y, NameOk [] t1 ctx.letEnv t2 y)
    (hRec : ctx.recCtx = none)
    (h : SurfaceParamsTyMatch ctx ps retTy coreTy) :
    ParamsTyBindingPreserved t2 t1 ps retTy coreTy := by
  induction h generalizing t2 t1 with
  | nil hRet =>
      exact .nil (surfaceMatches_preserves_binding hTctx
        (fun i _ => by rw [resolveCore_nil, resolveSurfaceDim_nil])
        (fun y _ => hName y)
        (by rw [hRec]; trivial)
        hRet)
  | cons hTy hRest ih =>
      refine .cons
        (surfaceMatches_preserves_binding hTctx
          (fun i _ => by rw [resolveCore_nil, resolveSurfaceDim_nil])
          (fun y _ => hName y)
          (by rw [hRec]; trivial)
          hTy)
        (ih (by simp [ValCtx.bindParam, hTctx])
          (fun y => nameOk_bindVar_shared (fun _ => hName y))
          hRec)

private theorem surfaceParamsBodyMatch_preserves_binding_aux
    {selfFn expParams allParams ctx sd? ps body coreBody outerRhs t2 t1 prevParams paramIds}
    (hTctx : ctx.tctx = t1.map Prod.fst)
    (hName : ∀ y, NameOk [] t1 ctx.letEnv t2 y)
    (hRec : ctx.recCtx = none)
    (hSd : match sd? with
      | none => True
      | some sd =>
          sd.selfFn = selfFn ∧
          sd.expParams = expParams ∧
          sd.allParams = allParams ∧
          sd.outerLetRhs = outerRhs ∧
          resolveSurfaceVar t2 sd.selfFn = .target (.global sd.selfFn) ∧
          memName sd.selfFn (ps.map (·.name)) = false ∧
          distinctNames (ps.map (·.name)) = true ∧
          (∀ q, memName q prevParams = true → memName q (ps.map (·.name)) = false) ∧
          (∀ q, memName q prevParams = true ∨ memName q (ps.map (·.name)) = true → memName q sd.allParams = true) ∧
          (∀ q, memName q sd.allParams = true →
            memName q prevParams = true ∨ memName q (ps.map (·.name)) = true) ∧
          (∀ q, memName q prevParams = true → nameEq q wildcardName = false →
            ∃ pid, lookupParamId q paramIds = some pid ∧ resolveSurfaceVar t2 q = .target (.local pid)) ∧
          (∀ q, memName q sd.expParams = true → memName q sd.allParams = true))
    (h : SurfaceParamsBodyMatch ctx sd? ps body coreBody) :
    ParamsBodyBindingPreserved selfFn expParams allParams outerRhs paramIds t2 t1 ps body coreBody := by
  induction h generalizing outerRhs t2 t1 prevParams paramIds with
  | @nil ctx sd? body coreBody hBody =>
      exact .nil (surfaceMatches_preserves_binding hTctx
        (fun i _ => by rw [resolveCore_nil, resolveSurfaceDim_nil])
        (fun y _ => hName y)
        (by rw [hRec]; trivial)
        hBody)
  | nilElWrap _ ih => exact .nilElWrap (ih hTctx hName hRec hSd)
  | nilLiftWrap _ ih => exact .nilLiftWrap (ih hTctx hName hRec hSd)
  | nilAnnWrap _ ih => exact .nilAnnWrap (ih hTctx hName hRec hSd)
  | @nilLetZeta ctx sd x ty? eVal body coreBody hFnNe hMemFalse hFree hRest ih =>
      rcases hSd with ⟨hFnEq, hExpEq, hAllEq, hOutEq, hFn, hFnNotMem, hDist, hDisj, hSub, hCov, hPrev, hExp⟩
      have hneFn : sd.selfFn ≠ x := Ne.symm (nameEq_false_iff.mp hFnNe)
      refine .nilLetZeta (by rw [← hFnEq]; exact hFnNe) (by rw [← hAllEq]; exact hMemFalse) hFree
        (ih (outerRhs := letRhsExpr ty? eVal :: outerRhs)
          (t2 := (x, .zeta [] none (letRhsExpr ty? eVal)) :: t2)
          (t1 := t1) (prevParams := prevParams) (paramIds := paramIds)
          (by simp [ValCtx.bindLet, hTctx])
          (fun y => nameOk_bindLet (fun i _ => by rw [resolveCore_nil, resolveSurfaceDim_nil])
            (fun w _ => hName w) (by rw [hRec]; trivial) (fun _ => hName y))
          (by simp [ValCtx.bindLet, hRec, clearRecOn]) ?_)
      refine ⟨hFnEq, hExpEq, hAllEq, by simp [hOutEq], ?_, hFnNotMem, hDist, hDisj, hSub, hCov, ?_, hExp⟩
      · rw [resolveSurfaceVar_cons_zeta_ne hneFn]; exact hFn
      · intro q hq hqw
        have hneq : q ≠ x := by
          intro heq; subst heq
          have hqAll := hSub q (Or.inl hq)
          rw [hMemFalse] at hqAll; cases hqAll
        rcases hPrev q hq hqw with ⟨pid, hpid, hres⟩
        exact ⟨pid, hpid, by rw [resolveSurfaceVar_cons_zeta_ne hneq]; exact hres⟩
  | @nilLetBeta ctx sd x ty? eVal body A' body' eVal' hFnNe hMemFalse hOpt hE hRest ih =>
      rcases hSd with ⟨hFnEq, hExpEq, hAllEq, hOutEq, hFn, hFnNotMem, hDist, hDisj, hSub, hCov, hPrev, hExp⟩
      have hneFn : sd.selfFn ≠ x := Ne.symm (nameEq_false_iff.mp hFnNe)
      have hOptB : OptBindingPreserved none [] [] t2 t1 ty? A' :=
        match hOpt with
        | .none => .none
        | .some hA =>
            .some (surfaceMatches_preserves_binding hTctx
              (fun i _ => by rw [resolveCore_nil, resolveSurfaceDim_nil])
              (fun y _ => hName y) (by rw [hRec]; trivial) hA)
      refine .nilLetBeta (by rw [← hFnEq]; exact hFnNe) (by rw [← hAllEq]; exact hMemFalse) hOptB
        (surfaceMatches_preserves_binding hTctx
          (fun i _ => by rw [resolveCore_nil, resolveSurfaceDim_nil])
          (fun y _ => hName y) (by rw [hRec]; trivial) hE)
        (ih (outerRhs := letRhsExpr ty? eVal :: outerRhs)
          (t2 := (x, .binder t2.length) :: t2) (t1 := (x, .shared t2.length) :: t1)
          (prevParams := prevParams) (paramIds := paramIds)
          (by simp [ValCtx.bindVar, hTctx])
          (fun y => nameOk_bindVar_shared (fun _ => hName y))
          (by simp [ValCtx.bindVar, hRec, clearRecOn]) ?_)
      refine ⟨hFnEq, hExpEq, hAllEq, by simp [hOutEq], ?_, hFnNotMem, hDist, hDisj, hSub, hCov, ?_, hExp⟩
      · rw [resolveSurfaceVar_cons_binder_ne hneFn]; exact hFn
      · intro q hq hqw
        have hneq : q ≠ x := by
          intro heq; subst heq
          have hqAll := hSub q (Or.inl hq)
          rw [hMemFalse] at hqAll; cases hqAll
        rcases hPrev q hq hqw with ⟨pid, hpid, hres⟩
        exact ⟨pid, hpid, by rw [resolveSurfaceVar_cons_binder_ne hneq]; exact hres⟩
  | @nilLetBetaAnn ctx sd x ty? eVal body A' B' body' eVal' hFnNe hMemFalse hOpt hE hRest ih =>
      rcases hSd with ⟨hFnEq, hExpEq, hAllEq, hOutEq, hFn, hFnNotMem, hDist, hDisj, hSub, hCov, hPrev, hExp⟩
      have hneFn : sd.selfFn ≠ x := Ne.symm (nameEq_false_iff.mp hFnNe)
      have hOptB : OptBindingPreserved none [] [] t2 t1 ty? A' :=
        match hOpt with
        | .none => .none
        | .some hA =>
            .some (surfaceMatches_preserves_binding hTctx
              (fun i _ => by rw [resolveCore_nil, resolveSurfaceDim_nil])
              (fun y _ => hName y) (by rw [hRec]; trivial) hA)
      refine .nilLetBetaAnn (by rw [← hFnEq]; exact hFnNe) (by rw [← hAllEq]; exact hMemFalse) hOptB
        (surfaceMatches_preserves_binding hTctx
          (fun i _ => by rw [resolveCore_nil, resolveSurfaceDim_nil])
          (fun y _ => hName y) (by rw [hRec]; trivial) hE)
        (ih (outerRhs := letRhsExpr ty? eVal :: outerRhs)
          (t2 := (x, .binder t2.length) :: t2) (t1 := (x, .shared t2.length) :: t1)
          (prevParams := prevParams) (paramIds := paramIds)
          (by simp [ValCtx.bindVar, hTctx])
          (fun y => nameOk_bindVar_shared (fun _ => hName y))
          (by simp [ValCtx.bindVar, hRec, clearRecOn]) ?_)
      refine ⟨hFnEq, hExpEq, hAllEq, by simp [hOutEq], ?_, hFnNotMem, hDist, hDisj, hSub, hCov, ?_, hExp⟩
      · rw [resolveSurfaceVar_cons_binder_ne hneFn]; exact hFn
      · intro q hq hqw
        have hneq : q ≠ x := by
          intro heq; subst heq
          have hqAll := hSub q (Or.inl hq)
          rw [hMemFalse] at hqAll; cases hqAll
        rcases hPrev q hq hqw with ⟨pid, hpid, hres⟩
        exact ⟨pid, hpid, by rw [resolveSurfaceVar_cons_binder_ne hneq]; exact hres⟩
  | @nilNatRec ctx sd scrutName m? z k s x C' z' r s' sc' hMem hSelf hSafe hNF hMScr hSB hOuter hM hZ hS hSc =>
      rcases hSd with ⟨hFnEq, hExpEq, hAllEq, hOutEq, hFn, _, _, _, _, hCov, hPrev, hExp⟩
      subst hFnEq; subst hExpEq; subst hAllEq; subst hOutEq
      have hParams : ∀ p, memName p sd.allParams = true → nameEq p wildcardName = false →
          ∃ pid, lookupParamId p paramIds = some pid ∧ resolveSurfaceVar t2 p = .target (.local pid) := by
        intro q hq hqw
        rcases hCov q hq with hInPrev | hInNil
        · exact hPrev q hInPrev hqw
        · simp [memName_nil] at hInNil
      let rb : RecBindInfo :=
        ⟨sd.selfFn, sd.expParams, sd.allParams, paramIds, scrutName, k, t2.length, r, t2.length⟩
      simp only [recBindersSafe, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
        Bool.not_eq_true'] at hSafe
      have hrW := hSafe.1.1.1.1
      have hkFn := hSafe.2.1
      have hkParam := hSafe.2.2
      have hrk : r ≠ k := by
        have hD := hSafe.1.2
        intro heq; subst heq
        simp [nameEq_refl] at hD
      have hRecNew : RecAligned
          ⟨sd.selfFn, sd.selfLvlParams, sd.expParams, sd.allParams, scrutName, k, r⟩ rb
          ((k, .binder t2.length) :: t2) ((r, .recIH t2.length) :: (k, .shared t2.length) :: t1) := by
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, hExp⟩
        · rw [resolveSurfaceVar_cons_binder_ne (Ne.symm (nameEq_false_iff.mp hkFn))]; exact hFn
        · intro hkw; simp [rb, resolveSurfaceVar_cons_binder_eq, hkw]
        · exact resolveCoreRecIH_cons_eq hrW
        · intro p hp hpne hpw
          have hnepk : p ≠ k := by
            intro heq
            have hp' : memName k sd.allParams = true := by rw [← heq]; exact hp
            have hns : nameEq k scrutName = false := by rw [← heq]; exact nameEq_false_iff.mpr hpne
            have ht : (memName k sd.allParams && !nameEq k scrutName) = true := by rw [hp', hns]; rfl
            rw [hkParam] at ht; cases ht
          rcases hParams p hp hpw with ⟨pid, hpid, hres⟩
          exact ⟨pid, hpid, by rw [resolveSurfaceVar_cons_binder_ne hnepk]; exact hres⟩
      exact .nilNatRec hMem hMScr hSB hOuter
        (surfaceMotiveMatch_preserves_binding hTctx
          (fun i _ => by rw [resolveCore_nil, resolveSurfaceDim_nil])
          (fun y _ => hName y)
          (by rw [hRec]; trivial) hM)
        (surfaceMatches_preserves_binding_scrutBase hTctx hName hRec hZ)
        (surfaceMatches_preserves_binding_scrutStep (ctx₁ := (ctx.bindVar k).bindRecHyp r) (rb := rb)
          (rc := ⟨sd.selfFn, sd.selfLvlParams, sd.expParams, sd.allParams, scrutName, k, r⟩)
          (by simp [ValCtx.bindRecHyp, ValCtx.bindVar, hTctx])
          (fun y hy =>
            have hner : y ≠ r := by intro heq; subst heq; rw [hNF] at hy; cases hy
            nameOk_hide hner (nameOk_bindVar_coreOnly hner (nameOk_bindVar_shared (fun _ => hName y))))
          (fun w hw =>
            have hwk : w = k := nameEq_true_iff.mp (by simpa [natStepScrut, surfaceVarFree] using hw)
            have hwr : w ≠ r := by rw [hwk]; exact Ne.symm hrk
            nameOk_hide hwr (nameOk_bindVar_coreOnly hwr
              (nameOk_bindVar_shared (fun _ => hName w))))
          (by simp [ValCtx.bindRecHyp, ValCtx.bindVar, hRec, clearRecOn])
          (nameEq_false_iff.mp hSelf)
          (by simp [rb, nameEq_refl])
          hRecNew hS)
        (surfaceMatches_preserves_binding hTctx
          (fun i _ => by rw [resolveCore_nil, resolveSurfaceDim_nil])
          (fun y _ => hName y)
          (by rw [hRec]; trivial) hSc)
  | @nilListRec ctx sd scrutName m? z h0 t c x C' z' r c' sc' hMem hSelf hSafe hNF hMScr hSB hOuter hM hZ hC hSc =>
      rcases hSd with ⟨hFnEq, hExpEq, hAllEq, hOutEq, hFn, _, _, _, _, hCov, hPrev, hExp⟩
      subst hFnEq; subst hExpEq; subst hAllEq; subst hOutEq
      have hParams : ∀ p, memName p sd.allParams = true → nameEq p wildcardName = false →
          ∃ pid, lookupParamId p paramIds = some pid ∧ resolveSurfaceVar t2 p = .target (.local pid) := by
        intro q hq hqw
        rcases hCov q hq with hInPrev | hInNil
        · exact hPrev q hInPrev hqw
        · simp [memName_nil] at hInNil
      let rb : RecBindInfo :=
        ⟨sd.selfFn, sd.expParams, sd.allParams, paramIds, scrutName, t, t2.length + 1, r, t2.length⟩
      simp only [recBindersSafe, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
        Bool.not_eq_true'] at hSafe
      have hrW := hSafe.1.1.1.1
      have hhFn := hSafe.2.1.1
      have hhParam := hSafe.2.1.2
      have htFn := hSafe.2.2.1
      have htParam := hSafe.2.2.2
      have hRecNew : RecAligned
          ⟨sd.selfFn, sd.selfLvlParams, sd.expParams, sd.allParams, scrutName, t, r⟩ rb
          ((t, .binder (t2.length + 1)) :: (h0, .binder t2.length) :: t2)
          ((r, .recIH t2.length) :: (t, .shared (t2.length + 1)) :: (h0, .shared t2.length) :: t1) := by
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, hExp⟩
        · rw [resolveSurfaceVar_cons_binder_ne (Ne.symm (nameEq_false_iff.mp htFn)),
              resolveSurfaceVar_cons_binder_ne (Ne.symm (nameEq_false_iff.mp hhFn))]
          exact hFn
        · intro htw; simp [rb, resolveSurfaceVar_cons_binder_eq, htw]
        · exact resolveCoreRecIH_cons_eq hrW
        · intro p hp hpne hpw
          have hnept : p ≠ t := by
            intro heq
            have hp' : memName t sd.allParams = true := by rw [← heq]; exact hp
            have hns : nameEq t scrutName = false := by rw [← heq]; exact nameEq_false_iff.mpr hpne
            have ht : (memName t sd.allParams && !nameEq t scrutName) = true := by rw [hp', hns]; rfl
            rw [htParam] at ht; cases ht
          have hneph : p ≠ h0 := by
            intro heq
            have hp' : memName h0 sd.allParams = true := by rw [← heq]; exact hp
            have hns : nameEq h0 scrutName = false := by rw [← heq]; exact nameEq_false_iff.mpr hpne
            have ht : (memName h0 sd.allParams && !nameEq h0 scrutName) = true := by rw [hp', hns]; rfl
            rw [hhParam] at ht; cases ht
          rcases hParams p hp hpw with ⟨pid, hpid, hres⟩
          exact ⟨pid, hpid, by
            rw [resolveSurfaceVar_cons_binder_ne hnept, resolveSurfaceVar_cons_binder_ne hneph]; exact hres⟩
      have hrPats : ∀ w, surfaceVarFree w (listStepScrut h0 t) = true → w ≠ r := by
        intro w hw heq; subst heq
        have hD := hSafe.1.2
        simp only [listStepScrut, surfaceVarFree, SurfaceExpr.anyScoped, Bool.false_or, Bool.or_eq_true] at hw
        simp only [memName_nil, memName_cons] at hD
        rcases hw with h1 | h1 <;> simp [h1] at hD
      exact .nilListRec hMem hMScr hSB hOuter
        (surfaceMotiveMatch_preserves_binding hTctx
          (fun i _ => by rw [resolveCore_nil, resolveSurfaceDim_nil])
          (fun y _ => hName y)
          (by rw [hRec]; trivial) hM)
        (surfaceMatches_preserves_binding_scrutBase hTctx hName hRec hZ)
        (surfaceMatches_preserves_binding_scrutStep (ctx₁ := ((ctx.bindVar h0).bindVar t).bindRecHyp r) (rb := rb)
          (rc := ⟨sd.selfFn, sd.selfLvlParams, sd.expParams, sd.allParams, scrutName, t, r⟩)
          (by simp [ValCtx.bindRecHyp, ValCtx.bindVar, hTctx])
          (fun y hy =>
            have hner : y ≠ r := by intro heq; subst heq; rw [hNF] at hy; cases hy
            nameOk_hide hner (nameOk_bindVar_coreOnly hner
              (nameOk_bindVar_shared (fun _ => nameOk_bindVar_shared (fun _ => hName y)))))
          (fun w hw =>
            nameOk_hide (hrPats w hw) (nameOk_bindVar_coreOnly (hrPats w hw)
              (nameOk_bindVar_shared (fun _ => nameOk_bindVar_shared (fun _ => hName w)))))
          (by simp [ValCtx.bindRecHyp, ValCtx.bindVar, hRec, clearRecOn])
          (nameEq_false_iff.mp hSelf)
          (by simp [rb, nameEq_refl])
          hRecNew hC)
        (surfaceMatches_preserves_binding hTctx
          (fun i _ => by rw [resolveCore_nil, resolveSurfaceDim_nil])
          (fun y _ => hName y)
          (by rw [hRec]; trivial) hSc)
  | @sufNatRec ctx sd q qs scrutName m? z k s x C' z' r s' sc'
      hExpSuf hMem hSelf hSafe hNF hMScr hSB hOuter hM hZ hS hSc =>
      rcases hSd with ⟨hFnEq, hExpEq, hAllEq, hOutEq, hFn, _, _, _, _, hCov, hPrev, hExp⟩
      subst hFnEq; subst hExpEq; subst hAllEq; subst hOutEq
      let preAll := sufPreNames sd.allParams (q :: qs)
      let preExp := sufPreNames sd.expParams (q :: qs)
      have hParams : ∀ p, memName p preAll = true → nameEq p wildcardName = false →
          ∃ pid, lookupParamId p paramIds = some pid ∧ resolveSurfaceVar t2 p = .target (.local pid) := by
        intro p hp hpw
        obtain ⟨hpAll, hpNotSuf⟩ := memName_sufPreNames.mp hp
        rcases hCov p hpAll with hInPrev | hInSuf
        · exact hPrev p hInPrev hpw
        · rw [hpNotSuf] at hInSuf; cases hInSuf
      have hExpPre : ∀ p, memName p preExp = true → memName p preAll = true := by
        intro p hp
        obtain ⟨hpExp, hpNotSuf⟩ := memName_sufPreNames.mp hp
        exact memName_sufPreNames.mpr ⟨hExp p hpExp, hpNotSuf⟩
      let rb : RecBindInfo :=
        ⟨sd.selfFn, preExp, preAll, paramIds, scrutName, k, t2.length, r, t2.length⟩
      simp only [recBindersSafe, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
        Bool.not_eq_true'] at hSafe
      have hrW := hSafe.1.1.1.1
      have hkFn := hSafe.2.1
      have hkParam := hSafe.2.2
      have hrk : r ≠ k := by
        have hD := hSafe.1.2
        intro heq; subst heq
        simp [nameEq_refl] at hD
      have hRecNew : RecAligned
          ⟨sd.selfFn, sd.selfLvlParams, preExp, preAll, scrutName, k, r⟩ rb
          ((k, .binder t2.length) :: t2) ((r, .recIH t2.length) :: (k, .shared t2.length) :: t1) := by
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, hExpPre⟩
        · rw [resolveSurfaceVar_cons_binder_ne (Ne.symm (nameEq_false_iff.mp hkFn))]; exact hFn
        · intro hkw; simp [rb, resolveSurfaceVar_cons_binder_eq, hkw]
        · exact resolveCoreRecIH_cons_eq hrW
        · intro p hp hpne hpw
          have hpAll := (memName_sufPreNames.mp hp).1
          have hnepk : p ≠ k := by
            intro heq
            have hp' : memName k sd.allParams = true := by rw [← heq]; exact hpAll
            have hns : nameEq k scrutName = false := by rw [← heq]; exact nameEq_false_iff.mpr hpne
            have ht : (memName k sd.allParams && !nameEq k scrutName) = true := by rw [hp', hns]; rfl
            rw [hkParam] at ht; cases ht
          rcases hParams p hp hpw with ⟨pid, hpid, hres⟩
          exact ⟨pid, hpid, by rw [resolveSurfaceVar_cons_binder_ne hnepk]; exact hres⟩
      exact .sufNatRec hExpSuf hMem hMScr hSB hOuter
        (surfaceSuffixMotiveMatch_preserves_binding hTctx hName hRec hM)
        (surfaceSuffixLamMatch_preserves_binding_scrutBase hTctx hName hRec hZ)
        (surfaceSuffixLamMatch_preserves_binding_scrutStep (ctx₁ := (ctx.bindVar k).bindRecHyp r) (rb := rb)
          (rc := ⟨sd.selfFn, sd.selfLvlParams, preExp, preAll, scrutName, k, r⟩)
          (by simp [ValCtx.bindRecHyp, ValCtx.bindVar, hTctx])
          (fun y hy =>
            have hner : y ≠ r := by intro heq; subst heq; rw [hNF] at hy; cases hy
            nameOk_hide hner (nameOk_bindVar_coreOnly hner (nameOk_bindVar_shared (fun _ => hName y))))
          (fun w hw =>
            have hwk : w = k := nameEq_true_iff.mp (by simpa [natStepScrut, surfaceVarFree] using hw)
            have hwr : w ≠ r := by rw [hwk]; exact Ne.symm hrk
            nameOk_hide hwr (nameOk_bindVar_coreOnly hwr
              (nameOk_bindVar_shared (fun _ => hName w))))
          (by simp [ValCtx.bindRecHyp, ValCtx.bindVar, hRec, clearRecOn])
          (nameEq_false_iff.mp hSelf)
          (by simp [rb, nameEq_refl])
          hRecNew hS)
        (surfaceMatches_preserves_binding hTctx
          (fun i _ => by rw [resolveCore_nil, resolveSurfaceDim_nil])
          (fun y _ => hName y)
          (by rw [hRec]; trivial) hSc)
  | @sufListRec ctx sd q qs scrutName m? z h0 t c x C' z' r c' sc'
      hExpSuf hMem hSelf hSafe hNF hMScr hSB hOuter hM hZ hC hSc =>
      rcases hSd with ⟨hFnEq, hExpEq, hAllEq, hOutEq, hFn, _, _, _, _, hCov, hPrev, hExp⟩
      subst hFnEq; subst hExpEq; subst hAllEq; subst hOutEq
      let preAll := sufPreNames sd.allParams (q :: qs)
      let preExp := sufPreNames sd.expParams (q :: qs)
      have hParams : ∀ p, memName p preAll = true → nameEq p wildcardName = false →
          ∃ pid, lookupParamId p paramIds = some pid ∧ resolveSurfaceVar t2 p = .target (.local pid) := by
        intro p hp hpw
        obtain ⟨hpAll, hpNotSuf⟩ := memName_sufPreNames.mp hp
        rcases hCov p hpAll with hInPrev | hInSuf
        · exact hPrev p hInPrev hpw
        · rw [hpNotSuf] at hInSuf; cases hInSuf
      have hExpPre : ∀ p, memName p preExp = true → memName p preAll = true := by
        intro p hp
        obtain ⟨hpExp, hpNotSuf⟩ := memName_sufPreNames.mp hp
        exact memName_sufPreNames.mpr ⟨hExp p hpExp, hpNotSuf⟩
      let rb : RecBindInfo :=
        ⟨sd.selfFn, preExp, preAll, paramIds, scrutName, t, t2.length + 1, r, t2.length⟩
      simp only [recBindersSafe, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
        Bool.not_eq_true'] at hSafe
      have hrW := hSafe.1.1.1.1
      have hhFn := hSafe.2.1.1
      have hhParam := hSafe.2.1.2
      have htFn := hSafe.2.2.1
      have htParam := hSafe.2.2.2
      have hRecNew : RecAligned
          ⟨sd.selfFn, sd.selfLvlParams, preExp, preAll, scrutName, t, r⟩ rb
          ((t, .binder (t2.length + 1)) :: (h0, .binder t2.length) :: t2)
          ((r, .recIH t2.length) :: (t, .shared (t2.length + 1)) :: (h0, .shared t2.length) :: t1) := by
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, hExpPre⟩
        · rw [resolveSurfaceVar_cons_binder_ne (Ne.symm (nameEq_false_iff.mp htFn)),
              resolveSurfaceVar_cons_binder_ne (Ne.symm (nameEq_false_iff.mp hhFn))]
          exact hFn
        · intro htw; simp [rb, resolveSurfaceVar_cons_binder_eq, htw]
        · exact resolveCoreRecIH_cons_eq hrW
        · intro p hp hpne hpw
          have hpAll := (memName_sufPreNames.mp hp).1
          have hnept : p ≠ t := by
            intro heq
            have hp' : memName t sd.allParams = true := by rw [← heq]; exact hpAll
            have hns : nameEq t scrutName = false := by rw [← heq]; exact nameEq_false_iff.mpr hpne
            have ht : (memName t sd.allParams && !nameEq t scrutName) = true := by rw [hp', hns]; rfl
            rw [htParam] at ht; cases ht
          have hneph : p ≠ h0 := by
            intro heq
            have hp' : memName h0 sd.allParams = true := by rw [← heq]; exact hpAll
            have hns : nameEq h0 scrutName = false := by rw [← heq]; exact nameEq_false_iff.mpr hpne
            have ht : (memName h0 sd.allParams && !nameEq h0 scrutName) = true := by rw [hp', hns]; rfl
            rw [hhParam] at ht; cases ht
          rcases hParams p hp hpw with ⟨pid, hpid, hres⟩
          exact ⟨pid, hpid, by
            rw [resolveSurfaceVar_cons_binder_ne hnept, resolveSurfaceVar_cons_binder_ne hneph]; exact hres⟩
      have hrPats : ∀ w, surfaceVarFree w (listStepScrut h0 t) = true → w ≠ r := by
        intro w hw heq; subst heq
        have hD := hSafe.1.2
        simp only [listStepScrut, surfaceVarFree, SurfaceExpr.anyScoped, Bool.false_or, Bool.or_eq_true] at hw
        simp only [memName_nil, memName_cons] at hD
        rcases hw with h1 | h1 <;> simp [h1] at hD
      exact .sufListRec hExpSuf hMem hMScr hSB hOuter
        (surfaceSuffixMotiveMatch_preserves_binding hTctx hName hRec hM)
        (surfaceSuffixLamMatch_preserves_binding_scrutBase hTctx hName hRec hZ)
        (surfaceSuffixLamMatch_preserves_binding_scrutStep (ctx₁ := ((ctx.bindVar h0).bindVar t).bindRecHyp r) (rb := rb)
          (rc := ⟨sd.selfFn, sd.selfLvlParams, preExp, preAll, scrutName, t, r⟩)
          (by simp [ValCtx.bindRecHyp, ValCtx.bindVar, hTctx])
          (fun y hy =>
            have hner : y ≠ r := by intro heq; subst heq; rw [hNF] at hy; cases hy
            nameOk_hide hner (nameOk_bindVar_coreOnly hner
              (nameOk_bindVar_shared (fun _ => nameOk_bindVar_shared (fun _ => hName y)))))
          (fun w hw =>
            nameOk_hide (hrPats w hw) (nameOk_bindVar_coreOnly (hrPats w hw)
              (nameOk_bindVar_shared (fun _ => nameOk_bindVar_shared (fun _ => hName w)))))
          (by simp [ValCtx.bindRecHyp, ValCtx.bindVar, hRec, clearRecOn])
          (nameEq_false_iff.mp hSelf)
          (by simp [rb, nameEq_refl])
          hRecNew hC)
        (surfaceMatches_preserves_binding hTctx
          (fun i _ => by rw [resolveCore_nil, resolveSurfaceDim_nil])
          (fun y _ => hName y)
          (by rw [hRec]; trivial) hSc)
  | @cons ctx sd? p ps body A' body' hTy hRest ih =>
      refine .cons
        (surfaceMatches_preserves_binding hTctx
          (fun i _ => by rw [resolveCore_nil, resolveSurfaceDim_nil])
          (fun y _ => hName y)
          (by rw [hRec]; trivial)
          hTy)
        (ih (outerRhs := outerRhs) (t2 := (p.name, .binder t2.length) :: t2)
          (t1 := (p.name, .shared t2.length) :: t1)
          (prevParams := p.name :: prevParams) (paramIds := (p.name, t2.length) :: paramIds)
          (by simp [ValCtx.bindParam, hTctx])
          (fun y => nameOk_bindVar_shared (fun _ => hName y))
          hRec ?_)
      cases sd? with
      | none => trivial
      | some sd =>
          rcases hSd with ⟨hFnEq, hExpEq, hAllEq, hOutEq, hFn, hFnNotMem, hDist, hDisj, hSub, hCov, hPrev, hExp⟩
          have hFnNotIn : sd.selfFn ∉ p.name :: ps.map (·.name) := by
            simpa only [List.map_cons] using memName_false_iff.mp hFnNotMem
          have hFnNeP : sd.selfFn ≠ p.name := fun heq => hFnNotIn (heq ▸ List.mem_cons_self)
          have hFnNotPs : memName sd.selfFn (ps.map (·.name)) = false :=
            memName_false_iff.mpr fun hm => hFnNotIn (List.mem_cons_of_mem _ hm)
          simp only [List.map_cons, distinctNames, Bool.and_eq_true, Bool.not_eq_true'] at hDist
          refine ⟨hFnEq, hExpEq, hAllEq, hOutEq, ?_, hFnNotPs, hDist.2, ?_, ?_, ?_, ?_, hExp⟩
          · rw [resolveSurfaceVar_cons_binder_ne hFnNeP]; exact hFn
          · intro q hq
            rcases List.mem_cons.mp (memName_iff.mp hq) with rfl | hqprev
            · exact hDist.1
            · have hqNotIn : q ∉ p.name :: ps.map (·.name) := by
                simpa only [List.map_cons] using memName_false_iff.mp (hDisj q (memName_iff.mpr hqprev))
              exact memName_false_iff.mpr fun hm => hqNotIn (List.mem_cons_of_mem _ hm)
          · intro q hq
            rcases hq with hInPrev | hInPs
            · rcases List.mem_cons.mp (memName_iff.mp hInPrev) with rfl | hqprev
              · exact hSub p.name (Or.inr (memName_iff.mpr (by simp)))
              · exact hSub q (Or.inl (memName_iff.mpr hqprev))
            · exact hSub q (Or.inr (memName_iff.mpr (by simp [memName_iff.mp hInPs])))
          · intro q hq
            rcases hCov q hq with hInPrev | hInPs
            · exact Or.inl (memName_iff.mpr (List.mem_cons_of_mem _ (memName_iff.mp hInPrev)))
            · rcases List.mem_cons.mp (by simpa only [List.map_cons] using memName_iff.mp hInPs) with rfl | hrest
              · exact Or.inl (memName_iff.mpr List.mem_cons_self)
              · exact Or.inr (memName_iff.mpr hrest)
          · intro q hq hqw
            cases hqp : nameEq q p.name with
            | true =>
                have heq := nameEq_true_iff.mp hqp; subst heq
                exact ⟨t2.length, by simp [lookupParamId, nameEq_refl], by simp [resolveSurfaceVar_cons_binder_eq, hqw]⟩
            | false =>
                have hne := nameEq_false_iff.mp hqp
                rcases List.mem_cons.mp (memName_iff.mp hq) with rfl | hqprev
                · exact absurd rfl hne
                · rcases hPrev q (memName_iff.mpr hqprev) hqw with ⟨pid, hpid, hres⟩
                  exact ⟨pid, by simp [lookupParamId, hqp, hpid], by rw [resolveSurfaceVar_cons_binder_ne hne]; exact hres⟩

/-- Declaration-level binding preservation from `SurfaceDeclMatches`. -/
theorem surfaceDeclMatches_preserves_binding {env curMod impMods d2 d1}
    (h : SurfaceDeclMatches env curMod impMods d2 d1) :
    SurfaceDeclBindingPreserved d2 d1 := by
  dsimp only [SurfaceDeclMatches] at h
  rcases h with ⟨_, _, _, _, hTy, hBody⟩
  refine ⟨surfaceParamsTyMatch_preserves_binding_aux rfl nameOk_empty rfl hTy, ?_⟩
  cases hk : d2.kind with
  | defDecl =>
      rw [hk] at hBody
      rcases hBody with ⟨b2, b1, hb2, hb1, _, hPB⟩
      refine ⟨b2, b1, hb2, hb1, surfaceParamsBodyMatch_preserves_binding_aux
        (outerRhs := []) (prevParams := []) rfl nameOk_empty rfl ?_ hPB⟩
      cases hOk : (distinctNames (d2.params.map (·.name)) && !memName d2.name (d2.params.map (·.name))) with
      | false => simp
      | true =>
          simp only [↓reduceIte]
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hOk
          refine ⟨trivial, trivial, trivial, trivial, rfl, hOk.2, hOk.1, fun q hq => by simp [memName_nil] at hq,
            fun q hq => hq.elim (fun h1 => by simp [memName_nil] at h1) id,
            fun q hq => Or.inr hq,
            fun q hq _ => by simp [memName_nil] at hq, fun q hq => memName_filter_map hq⟩
  | axiomDecl | opaqueDecl | theoremDecl => trivial

/-- Declaration-list binding preservation from `SurfaceDeclsMatch`. -/
theorem surfaceDeclsMatch_preserves_binding {curMod impMods env ds2 ds1 env'}
    (h : SurfaceDeclsMatch curMod impMods env ds2 ds1 env') :
    SurfaceDeclsBindingPreserved ds2 ds1 := by
  induction h with
  | nil => exact .nil
  | cons hd _ ih => exact .cons (surfaceDeclMatches_preserves_binding hd) ih

/-- Module-level binding preservation from `SurfaceModMatches`. -/
theorem surfaceModMatches_preserves_binding {env m2 m1 env'}
    (h : SurfaceModMatches env m2 m1 env') :
    SurfaceModBindingPreserved m2 m1 :=
  surfaceDeclsMatch_preserves_binding h.2.2

/-- Multi-module binding preservation from `SurfaceModsMatch`. -/
theorem surfaceModsMatch_preserves_binding {env env' ms2 ms1}
    (h : SurfaceModsMatch env ms2 ms1 env') :
    SurfaceModsBindingPreserved ms2 ms1 := by
  induction h with
  | nil => exact .nil
  | cons hm _ ih => exact .cons (surfaceModMatches_preserves_binding hm) ih

/-- End-to-end executable-validator binding preservation (Issue #16):
    whenever `checkSurfaceModsMatches` accepts a list of surface modules against canonical core modules,
    every declaration type and transparent `def` body preserves all author bindings across
    variables, shared/core-only binders, zeta-`let` expansions, and structural recursion,
    resolved directly through `Feijoa.Frontend.lookupLocal`. -/
theorem checkSurfaceModsMatches_preserves_binding {fuel env env' ms2 ms1}
    (h : checkSurfaceModsMatches fuel env ms2 ms1 = .ok env') :
    SurfaceModsBindingPreserved ms2 ms1 :=
  surfaceModsMatch_preserves_binding (checkSurfaceModsMatches_sound h)

end Feijoa.Frontend.Surface
