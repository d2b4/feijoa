import Feijoa.Frontend.Surface.Binding.Defs

/-!
# Surface Binding-Preservation Congruence and Weakening Lemmas

Proves `bindingPreserved_t1_congr`, `bindingPreserved_d1_congr`, and their
weakening corollaries `bindingPreserved_weakenCoreVar` /
`bindingPreserved_weakenCoreDim` for core-only synthetic binders (`arrow`,
`prod`, `path`, `eqPath`). Uses only `@BindingPreserved.rec` (`[propext]`).
-/

namespace Feijoa.Frontend.Surface

/-! ## 3. Congruence Lemmas for Core-Only Binders (`arrow`, `prod`, `path`) -/

private theorem collectSAppAux_varFree {y : Name} {v1 hd : CoreExpr} {acc args : List CoreExpr}
    (hC : collectSAppAux v1 acc = (hd, args)) :
    (coreExprVarFree y v1 = true ∨ ∃ a ∈ acc, coreExprVarFree y a = true) ↔
    (coreExprVarFree y hd = true ∨ ∃ a ∈ args, coreExprVarFree y a = true) := by
  induction v1 generalizing acc with
  | app f u ihf _ =>
      simp only [collectSAppAux_app] at hC
      have h := ihf hC
      constructor
      · intro hIn
        apply h.mp
        rcases hIn with hApp | ⟨a, ha, hfa⟩
        · simp only [coreExprVarFree, Bool.or_eq_true] at hApp
          rcases hApp with hf | hu
          · exact Or.inl hf
          · exact Or.inr ⟨u, List.mem_cons_self, hu⟩
        · exact Or.inr ⟨a, List.mem_cons_of_mem u ha, hfa⟩
      · intro hOut
        rcases h.mpr hOut with hf | ⟨a, ha, hfa⟩
        · exact Or.inl (by simp [coreExprVarFree, hf])
        · rcases List.mem_cons.mp ha with rfl | hrest
          · exact Or.inl (by simp [coreExprVarFree, hfa])
          · exact Or.inr ⟨a, hrest, hfa⟩
  | _ =>
      cases hC
      exact Iff.rfl

private theorem collectSApp_varFree_hd {y : Name} {v1 hd : CoreExpr} {args : List CoreExpr}
    (hC : collectSApp v1 = (hd, args)) (h : coreExprVarFree y hd = true) :
    coreExprVarFree y v1 = true := by
  have := (collectSAppAux_varFree hC).mpr (Or.inl h)
  rcases this with hv | ⟨_, hmem, _⟩
  · exact hv
  · cases hmem

private theorem collectSApp_varFree_arg {y : Name} {v1 hd a : CoreExpr} {args : List CoreExpr}
    (hC : collectSApp v1 = (hd, args)) (hmem : a ∈ args) (h : coreExprVarFree y a = true) :
    coreExprVarFree y v1 = true := by
  have := (collectSAppAux_varFree hC).mpr (Or.inr ⟨a, hmem, h⟩)
  rcases this with hv | ⟨_, hmem0, _⟩
  · exact hv
  · cases hmem0

private theorem collectSAppAux_dimFree {j : Name} {v1 hd : CoreExpr} {acc args : List CoreExpr}
    (hC : collectSAppAux v1 acc = (hd, args)) :
    (coreExprDimFree j v1 = true ∨ ∃ a ∈ acc, coreExprDimFree j a = true) ↔
    (coreExprDimFree j hd = true ∨ ∃ a ∈ args, coreExprDimFree j a = true) := by
  induction v1 generalizing acc with
  | app f u ihf _ =>
      simp only [collectSAppAux_app] at hC
      have h := ihf hC
      constructor
      · intro hIn
        apply h.mp
        rcases hIn with hApp | ⟨a, ha, hfa⟩
        · simp only [coreExprDimFree, Bool.or_eq_true] at hApp
          rcases hApp with hf | hu
          · exact Or.inl hf
          · exact Or.inr ⟨u, List.mem_cons_self, hu⟩
        · exact Or.inr ⟨a, List.mem_cons_of_mem u ha, hfa⟩
      · intro hOut
        rcases h.mpr hOut with hf | ⟨a, ha, hfa⟩
        · exact Or.inl (by simp [coreExprDimFree, hf])
        · rcases List.mem_cons.mp ha with rfl | hrest
          · exact Or.inl (by simp [coreExprDimFree, hfa])
          · exact Or.inr ⟨a, hrest, hfa⟩
  | _ =>
      cases hC
      exact Iff.rfl

private theorem collectSApp_dimFree_hd {j : Name} {v1 hd : CoreExpr} {args : List CoreExpr}
    (hC : collectSApp v1 = (hd, args)) (h : coreExprDimFree j hd = true) :
    coreExprDimFree j v1 = true := by
  have := (collectSAppAux_dimFree hC).mpr (Or.inl h)
  rcases this with hv | ⟨_, hmem, _⟩
  · exact hv
  · cases hmem

private theorem collectSApp_dimFree_arg {j : Name} {v1 hd a : CoreExpr} {args : List CoreExpr}
    (hC : collectSApp v1 = (hd, args)) (hmem : a ∈ args) (h : coreExprDimFree j a = true) :
    coreExprDimFree j v1 = true := by
  have := (collectSAppAux_dimFree hC).mpr (Or.inr ⟨a, hmem, h⟩)
  rcases this with hv | ⟨_, hmem0, _⟩
  · exact hv
  · cases hmem0

private theorem projChain_varFree {y : Name} {env curMod impMods} :
    ∀ {chain : List (ModName × Name)} {recv v1 : CoreExpr},
      ProjChainMatches env curMod impMods chain recv v1 →
      coreExprVarFree y recv = true →
      coreExprVarFree y v1 = true
  | _, _, _, .single ⟨_, _, _, hC, _, hLast⟩, h =>
      collectSApp_varFree_arg hC (List.mem_of_getLast? hLast) h
  | _, _, _, .cons ⟨_, _, _, hC, _, hLast⟩ hRest, h =>
      projChain_varFree hRest (collectSApp_varFree_arg hC (List.mem_of_getLast? hLast) h)

private theorem projChain_dimFree {j : Name} {env curMod impMods} :
    ∀ {chain : List (ModName × Name)} {recv v1 : CoreExpr},
      ProjChainMatches env curMod impMods chain recv v1 →
      coreExprDimFree j recv = true →
      coreExprDimFree j v1 = true
  | _, _, _, .single ⟨_, _, _, hC, _, hLast⟩, h =>
      collectSApp_dimFree_arg hC (List.mem_of_getLast? hLast) h
  | _, _, _, .cons ⟨_, _, _, hC, _, hLast⟩ hRest, h =>
      projChain_dimFree hRest (collectSApp_dimFree_arg hC (List.mem_of_getLast? hLast) h)

private theorem unOpUnwrap_varFree {y : Name} {op : SurfaceUnOp} {v1 a' : CoreExpr}
    (hU : unOpUnwrap op v1 = some a') (h : coreExprVarFree y a' = true) :
    coreExprVarFree y v1 = true := by
  unfold unOpUnwrap at hU
  split at hU
  all_goals first
    | contradiction
    | (simp only [Option.some.injEq] at hU; subst hU; simp [coreExprVarFree, h])
    | (split at hU <;> first | contradiction | (simp only [Option.some.injEq] at hU; subst hU; simp [coreExprVarFree, h]))

private theorem binOpUnwrap_varFree {y : Name} {op : SurfaceBinOp} {v1 a' b' : CoreExpr}
    (hU : binOpUnwrap op v1 = some (a', b')) :
    (coreExprVarFree y a' = true → coreExprVarFree y v1 = true) ∧
    (coreExprVarFree y b' = true → coreExprVarFree y v1 = true) := by
  unfold binOpUnwrap at hU
  split at hU
  all_goals first
    | contradiction
    | (simp only [Option.some.injEq, Prod.mk.injEq] at hU; rcases hU with ⟨rfl, rfl⟩;
       exact ⟨fun h => by simp [coreExprVarFree, h], fun h => by simp [coreExprVarFree, h]⟩)
    | (split at hU <;> first
        | contradiction
        | (simp only [Option.some.injEq, Prod.mk.injEq] at hU; rcases hU with ⟨rfl, rfl⟩;
           exact ⟨fun h => by simp [coreExprVarFree, h], fun h => by simp [coreExprVarFree, h]⟩))

private theorem leafMatches_loop_dimFree {j : Name} {r : SDim} {v1 : CoreExpr}
    (hL : leafMatches (.loop r) v1 = true) (h : sDimHasVar j r = true) :
    coreExprDimFree j v1 = true := by
  cases v1 <;> simp only [leafMatches] at hL
  all_goals try cases hL
  simp only [decide_eq_true_eq] at hL; subst hL; exact h

private theorem unOpUnwrap_dimFree {j : Name} {op : SurfaceUnOp} {v1 a' : CoreExpr}
    (hU : unOpUnwrap op v1 = some a') :
    (coreExprDimFree j a' = true → coreExprDimFree j v1 = true) ∧
    (∀ r, op = .papp r ∨ op = .merid r → sDimHasVar j r = true → coreExprDimFree j v1 = true) := by
  unfold unOpUnwrap at hU
  split at hU
  all_goals first
    | contradiction
    | (simp only [Option.some.injEq] at hU; subst hU;
       exact ⟨fun h => (by simp [coreExprDimFree, h]),
              fun _ hr => (by rcases hr with h | h <;> cases h)⟩)
    | (split at hU <;> first
        | contradiction
        | (simp only [Option.some.injEq] at hU; subst hU;
           refine ⟨fun h => (by simp [coreExprDimFree, h]), fun _ hr hrj => ?_⟩;
           rcases hr with h1 | h1 <;> first
             | contradiction
             | (cases h1; rename_i hEq; simp only [decide_eq_true_eq] at hEq; subst hEq;
                simp [coreExprDimFree, hrj])))

private theorem dimBindingPreserved_d1_congr {d2 d1 d1' r r'}
    (h : DimBindingPreserved d2 d1 r r')
    (hC : ∀ j, sDimHasVar j r' = true → resolveCore d1 j = resolveCore d1' j) :
    DimBindingPreserved d2 d1' r r' := by
  cases h with
  | zero => exact .zero
  | one => exact .one
  | var hv =>
      refine .var ?_
      rw [← hC _ (by simp [sDimHasVar, nameEq_refl])]
      exact hv

private theorem cofBindingPreserved_d1_congr {d2 d1 d1' φ φ'}
    (h : CofBindingPreserved d2 d1 φ φ')
    (hC : ∀ j, sCofHasDim j φ' = true → resolveCore d1 j = resolveCore d1' j) :
    CofBindingPreserved d2 d1' φ φ' := by
  induction h generalizing d1' with
  | eq hr hs =>
      exact .eq
        (dimBindingPreserved_d1_congr hr fun j hj => hC j (by simp [sCofHasDim, hj]))
        (dimBindingPreserved_d1_congr hs fun j hj => hC j (by simp [sCofHasDim, hj]))
  | or _ _ iha ihb =>
      exact .or
        (iha fun j hj => hC j (by simp [sCofHasDim, hj]))
        (ihb fun j hj => hC j (by simp [sCofHasDim, hj]))
  | and _ _ iha ihb =>
      exact .and
        (iha fun j hj => hC j (by simp [sCofHasDim, hj]))
        (ihb fun j hj => hC j (by simp [sCofHasDim, hj]))
  | all hAll ih =>
      rename_i d2' d1'' i i' a a'
      refine .all fun id => ih id fun j hj => ?_
      cases hjEq : nameEq j i' with
      | true =>
          have heq := nameEq_true_iff.mp hjEq; subst heq
          cases hw : nameEq j wildcardName with
          | true =>
              have hyw := nameEq_true_iff.mp hw; subst hyw
              rw [resolveCore_wildcard, resolveCore_wildcard]
          | false =>
              rw [resolveCore_cons_eq hw, resolveCore_cons_eq hw]
      | false =>
          have hne := nameEq_false_iff.mp hjEq
          rw [resolveCore_cons_ne hne, resolveCore_cons_ne hne]
          exact hC j (by simp [sCofHasDim, hjEq, hj])

private theorem binOpUnwrap_dimFree {j : Name} {op : SurfaceBinOp} {v1 a' b' : CoreExpr}
    (hU : binOpUnwrap op v1 = some (a', b')) :
    (coreExprDimFree j a' = true → coreExprDimFree j v1 = true) ∧
    (coreExprDimFree j b' = true → coreExprDimFree j v1 = true) ∧
    (∀ r, op = .squash r → sDimHasVar j r = true → coreExprDimFree j v1 = true) := by
  unfold binOpUnwrap at hU
  split at hU
  all_goals first
    | contradiction
    | (simp only [Option.some.injEq, Prod.mk.injEq] at hU; rcases hU with ⟨rfl, rfl⟩;
       exact ⟨fun h => by simp [coreExprDimFree, h],
              fun h => by simp [coreExprDimFree, h],
              fun _ hr => by cases hr⟩)
    | (split at hU <;> first
        | contradiction
        | (simp only [Option.some.injEq, Prod.mk.injEq] at hU; rcases hU with ⟨rfl, rfl⟩;
           rename_i hEq; simp only [decide_eq_true_eq] at hEq; subst hEq;
           exact ⟨fun h => by simp [coreExprDimFree, h],
                  fun h => by simp [coreExprDimFree, h],
                  fun _ hr hrj => by cases hr; simp [coreExprDimFree, hrj]⟩))

private theorem lift_var_congr {t1 t1' : List (Name × CoreTag)} {x : Name} {tag : CoreTag}
    (h : ∀ y, nameEq y x = false → resolveCore t1 y = resolveCore t1' y) :
    ∀ y, resolveCore ((x, tag) :: t1) y = resolveCore ((x, tag) :: t1') y := by
  intro y
  cases hxy : nameEq y x with
  | true =>
      have hyx := nameEq_true_iff.mp hxy; subst hyx
      cases hw : nameEq y wildcardName with
      | true =>
          have hyw := nameEq_true_iff.mp hw; subst hyw
          rw [resolveCore_wildcard, resolveCore_wildcard]
      | false =>
          rw [resolveCore_cons_eq hw, resolveCore_cons_eq hw]
  | false =>
      have hne := nameEq_false_iff.mp hxy
      rw [resolveCore_cons_ne hne, resolveCore_cons_ne hne]
      exact h y hxy

private theorem lift_ih_congr {t1 t1' : List (Name × CoreTag)} {x : Name} {tag : CoreTag}
    (h : ∀ y, nameEq y x = false → resolveCoreRecIH t1 y = resolveCoreRecIH t1' y) :
    ∀ y, resolveCoreRecIH ((x, tag) :: t1) y = resolveCoreRecIH ((x, tag) :: t1') y := by
  intro y
  cases hxy : nameEq y x with
  | true =>
      have hyx := nameEq_true_iff.mp hxy; subst hyx
      cases hw : nameEq y wildcardName with
      | true =>
          have hyw := nameEq_true_iff.mp hw; subst hyw
          rw [resolveCoreRecIH_wildcard, resolveCoreRecIH_wildcard]
      | false =>
          rw [resolveCoreRecIH_cons_eq hw, resolveCoreRecIH_cons_eq hw]
  | false =>
      have hne := nameEq_false_iff.mp hxy
      rw [resolveCoreRecIH_cons_ne hne, resolveCoreRecIH_cons_ne hne]
      exact h y hxy

private theorem lift_var_congr_free {t1 t1' : List (Name × CoreTag)} {x : Name} {tag : CoreTag} {body' : CoreExpr}
    (h : ∀ y, (!nameEq y x && coreExprVarFree y body') = true → resolveCore t1 y = resolveCore t1' y) :
    ∀ y, coreExprVarFree y body' = true → resolveCore ((x, tag) :: t1) y = resolveCore ((x, tag) :: t1') y := by
  intro y hf
  cases hxy : nameEq y x with
  | true =>
      have hyx := nameEq_true_iff.mp hxy; subst hyx
      cases hw : nameEq y wildcardName with
      | true =>
          have hyw := nameEq_true_iff.mp hw; subst hyw
          rw [resolveCore_wildcard, resolveCore_wildcard]
      | false =>
          rw [resolveCore_cons_eq hw, resolveCore_cons_eq hw]
  | false =>
      have hne := nameEq_false_iff.mp hxy
      rw [resolveCore_cons_ne hne, resolveCore_cons_ne hne]
      exact h y (by simp [hxy, hf])

private theorem lift_ih_congr_free {t1 t1' : List (Name × CoreTag)} {x : Name} {tag : CoreTag} {body' : CoreExpr}
    (h : ∀ y, (!nameEq y x && coreExprVarFree y body') = true → resolveCoreRecIH t1 y = resolveCoreRecIH t1' y) :
    ∀ y, coreExprVarFree y body' = true → resolveCoreRecIH ((x, tag) :: t1) y = resolveCoreRecIH ((x, tag) :: t1') y := by
  intro y hf
  cases hxy : nameEq y x with
  | true =>
      have hyx := nameEq_true_iff.mp hxy; subst hyx
      cases hw : nameEq y wildcardName with
      | true =>
          have hyw := nameEq_true_iff.mp hw; subst hyw
          rw [resolveCoreRecIH_wildcard, resolveCoreRecIH_wildcard]
      | false =>
          rw [resolveCoreRecIH_cons_eq hw, resolveCoreRecIH_cons_eq hw]
  | false =>
      have hne := nameEq_false_iff.mp hxy
      rw [resolveCoreRecIH_cons_ne hne, resolveCoreRecIH_cons_ne hne]
      exact h y (by simp [hxy, hf])

private theorem lift_var_congr_free2 {t1 t1' : List (Name × CoreTag)} {x1 x2 : Name} {tag1 tag2 : CoreTag} {body' : CoreExpr}
    (h : ∀ y, (!nameEq y x1 && !nameEq y x2 && coreExprVarFree y body') = true → resolveCore t1 y = resolveCore t1' y) :
    ∀ y, coreExprVarFree y body' = true →
      resolveCore ((x2, tag2) :: (x1, tag1) :: t1) y = resolveCore ((x2, tag2) :: (x1, tag1) :: t1') y := by
  intro y hf
  cases hx2 : nameEq y x2 with
  | true =>
      have heq := nameEq_true_iff.mp hx2; subst heq
      cases hw : nameEq y wildcardName with
      | true => have hyw := nameEq_true_iff.mp hw; subst hyw; rw [resolveCore_wildcard, resolveCore_wildcard]
      | false => rw [resolveCore_cons_eq hw, resolveCore_cons_eq hw]
  | false =>
      rw [resolveCore_cons_ne (nameEq_false_iff.mp hx2), resolveCore_cons_ne (nameEq_false_iff.mp hx2)]
      cases hx1 : nameEq y x1 with
      | true =>
          have heq := nameEq_true_iff.mp hx1; subst heq
          cases hw : nameEq y wildcardName with
          | true => have hyw := nameEq_true_iff.mp hw; subst hyw; rw [resolveCore_wildcard, resolveCore_wildcard]
          | false => rw [resolveCore_cons_eq hw, resolveCore_cons_eq hw]
      | false =>
          rw [resolveCore_cons_ne (nameEq_false_iff.mp hx1), resolveCore_cons_ne (nameEq_false_iff.mp hx1)]
          exact h y (by simp [hx1, hx2, hf])

private theorem lift_ih_congr_free2 {t1 t1' : List (Name × CoreTag)} {x1 x2 : Name} {tag1 tag2 : CoreTag} {body' : CoreExpr}
    (h : ∀ y, (!nameEq y x1 && !nameEq y x2 && coreExprVarFree y body') = true → resolveCoreRecIH t1 y = resolveCoreRecIH t1' y) :
    ∀ y, coreExprVarFree y body' = true →
      resolveCoreRecIH ((x2, tag2) :: (x1, tag1) :: t1) y = resolveCoreRecIH ((x2, tag2) :: (x1, tag1) :: t1') y := by
  intro y hf
  cases hx2 : nameEq y x2 with
  | true =>
      have heq := nameEq_true_iff.mp hx2; subst heq
      cases hw : nameEq y wildcardName with
      | true => have hyw := nameEq_true_iff.mp hw; subst hyw; rw [resolveCoreRecIH_wildcard, resolveCoreRecIH_wildcard]
      | false => rw [resolveCoreRecIH_cons_eq hw, resolveCoreRecIH_cons_eq hw]
  | false =>
      rw [resolveCoreRecIH_cons_ne (nameEq_false_iff.mp hx2), resolveCoreRecIH_cons_ne (nameEq_false_iff.mp hx2)]
      cases hx1 : nameEq y x1 with
      | true =>
          have heq := nameEq_true_iff.mp hx1; subst heq
          cases hw : nameEq y wildcardName with
          | true => have hyw := nameEq_true_iff.mp hw; subst hyw; rw [resolveCoreRecIH_wildcard, resolveCoreRecIH_wildcard]
          | false => rw [resolveCoreRecIH_cons_eq hw, resolveCoreRecIH_cons_eq hw]
      | false =>
          rw [resolveCoreRecIH_cons_ne (nameEq_false_iff.mp hx1), resolveCoreRecIH_cons_ne (nameEq_false_iff.mp hx1)]
          exact h y (by simp [hx1, hx2, hf])

private theorem lift_var_congr_free3 {t1 t1' : List (Name × CoreTag)} {x1 x2 x3 : Name} {tag1 tag2 tag3 : CoreTag} {body' : CoreExpr}
    (h : ∀ y, (!nameEq y x1 && !nameEq y x2 && !nameEq y x3 && coreExprVarFree y body') = true → resolveCore t1 y = resolveCore t1' y) :
    ∀ y, coreExprVarFree y body' = true →
      resolveCore ((x3, tag3) :: (x2, tag2) :: (x1, tag1) :: t1) y =
      resolveCore ((x3, tag3) :: (x2, tag2) :: (x1, tag1) :: t1') y := by
  intro y hf
  cases hx3 : nameEq y x3 with
  | true =>
      have heq := nameEq_true_iff.mp hx3; subst heq
      cases hw : nameEq y wildcardName with
      | true => have hyw := nameEq_true_iff.mp hw; subst hyw; rw [resolveCore_wildcard, resolveCore_wildcard]
      | false => rw [resolveCore_cons_eq hw, resolveCore_cons_eq hw]
  | false =>
      rw [resolveCore_cons_ne (nameEq_false_iff.mp hx3), resolveCore_cons_ne (nameEq_false_iff.mp hx3)]
      cases hx2 : nameEq y x2 with
      | true =>
          have heq := nameEq_true_iff.mp hx2; subst heq
          cases hw : nameEq y wildcardName with
          | true => have hyw := nameEq_true_iff.mp hw; subst hyw; rw [resolveCore_wildcard, resolveCore_wildcard]
          | false => rw [resolveCore_cons_eq hw, resolveCore_cons_eq hw]
      | false =>
          rw [resolveCore_cons_ne (nameEq_false_iff.mp hx2), resolveCore_cons_ne (nameEq_false_iff.mp hx2)]
          cases hx1 : nameEq y x1 with
          | true =>
              have heq := nameEq_true_iff.mp hx1; subst heq
              cases hw : nameEq y wildcardName with
              | true => have hyw := nameEq_true_iff.mp hw; subst hyw; rw [resolveCore_wildcard, resolveCore_wildcard]
              | false => rw [resolveCore_cons_eq hw, resolveCore_cons_eq hw]
          | false =>
              rw [resolveCore_cons_ne (nameEq_false_iff.mp hx1), resolveCore_cons_ne (nameEq_false_iff.mp hx1)]
              exact h y (by simp [hx1, hx2, hx3, hf])

private theorem lift_ih_congr_free3 {t1 t1' : List (Name × CoreTag)} {x1 x2 x3 : Name} {tag1 tag2 tag3 : CoreTag} {body' : CoreExpr}
    (h : ∀ y, (!nameEq y x1 && !nameEq y x2 && !nameEq y x3 && coreExprVarFree y body') = true → resolveCoreRecIH t1 y = resolveCoreRecIH t1' y) :
    ∀ y, coreExprVarFree y body' = true →
      resolveCoreRecIH ((x3, tag3) :: (x2, tag2) :: (x1, tag1) :: t1) y =
      resolveCoreRecIH ((x3, tag3) :: (x2, tag2) :: (x1, tag1) :: t1') y := by
  intro y hf
  cases hx3 : nameEq y x3 with
  | true =>
      have heq := nameEq_true_iff.mp hx3; subst heq
      cases hw : nameEq y wildcardName with
      | true => have hyw := nameEq_true_iff.mp hw; subst hyw; rw [resolveCoreRecIH_wildcard, resolveCoreRecIH_wildcard]
      | false => rw [resolveCoreRecIH_cons_eq hw, resolveCoreRecIH_cons_eq hw]
  | false =>
      rw [resolveCoreRecIH_cons_ne (nameEq_false_iff.mp hx3), resolveCoreRecIH_cons_ne (nameEq_false_iff.mp hx3)]
      cases hx2 : nameEq y x2 with
      | true =>
          have heq := nameEq_true_iff.mp hx2; subst heq
          cases hw : nameEq y wildcardName with
          | true => have hyw := nameEq_true_iff.mp hw; subst hyw; rw [resolveCoreRecIH_wildcard, resolveCoreRecIH_wildcard]
          | false => rw [resolveCoreRecIH_cons_eq hw, resolveCoreRecIH_cons_eq hw]
      | false =>
          rw [resolveCoreRecIH_cons_ne (nameEq_false_iff.mp hx2), resolveCoreRecIH_cons_ne (nameEq_false_iff.mp hx2)]
          cases hx1 : nameEq y x1 with
          | true =>
              have heq := nameEq_true_iff.mp hx1; subst heq
              cases hw : nameEq y wildcardName with
              | true => have hyw := nameEq_true_iff.mp hw; subst hyw; rw [resolveCoreRecIH_wildcard, resolveCoreRecIH_wildcard]
              | false => rw [resolveCoreRecIH_cons_eq hw, resolveCoreRecIH_cons_eq hw]
          | false =>
              rw [resolveCoreRecIH_cons_ne (nameEq_false_iff.mp hx1), resolveCoreRecIH_cons_ne (nameEq_false_iff.mp hx1)]
              exact h y (by simp [hx1, hx2, hx3, hf])

private theorem lift_dim_congr_free {d1 d1' : List (Name × CoreTag)} {i : Name} {tag : CoreTag} {body' : CoreExpr}
    (h : ∀ j, (!nameEq j i && coreExprDimFree j body') = true → resolveCore d1 j = resolveCore d1' j) :
    ∀ j, coreExprDimFree j body' = true → resolveCore ((i, tag) :: d1) j = resolveCore ((i, tag) :: d1') j := by
  intro j hf
  cases hji : nameEq j i with
  | true =>
      have hjeq := nameEq_true_iff.mp hji; subst hjeq
      cases hw : nameEq j wildcardName with
      | true =>
          have hjw := nameEq_true_iff.mp hw; subst hjw
          rw [resolveCore_wildcard, resolveCore_wildcard]
      | false =>
          rw [resolveCore_cons_eq hw, resolveCore_cons_eq hw]
  | false =>
      have hne := nameEq_false_iff.mp hji
      rw [resolveCore_cons_ne hne, resolveCore_cons_ne hne]
      exact h j (by simp [hji, hf])

/-- `BindingPreserved` is invariant under changing `t1` on names not free in `v1`. -/
theorem bindingPreserved_t1_congr {rec? d2 d1 t2 t1 t1' e v1}
    (hVar : ∀ y, coreExprVarFree y v1 = true → resolveCore t1 y = resolveCore t1' y)
    (hIH : ∀ y, coreExprVarFree y v1 = true → resolveCoreRecIH t1 y = resolveCoreRecIH t1' y)
    (h : BindingPreserved rec? d2 d1 t2 t1 e v1) :
    BindingPreserved rec? d2 d1 t2 t1' e v1 := by
  let P_M : ∀ rec? d2 d1 t2 t1 m? x C', MotiveBindingPreserved rec? d2 d1 t2 t1 m? x C' → Prop :=
    fun rec? d2 d1 t2 t1 m? x C' _ => ∀ {t1'},
      (∀ y, (!nameEq y x && coreExprVarFree y C') = true → resolveCore t1 y = resolveCore t1' y) →
      (∀ y, (!nameEq y x && coreExprVarFree y C') = true → resolveCoreRecIH t1 y = resolveCoreRecIH t1' y) →
      MotiveBindingPreserved rec? d2 d1 t2 t1' m? x C'
  let P_O : ∀ rec? d2 d1 t2 t1 A? A', OptBindingPreserved rec? d2 d1 t2 t1 A? A' → Prop :=
    fun rec? d2 d1 t2 t1 A? A' _ => ∀ {t1'},
      (∀ y, coreExprVarFree y A' = true → resolveCore t1 y = resolveCore t1' y) →
      (∀ y, coreExprVarFree y A' = true → resolveCoreRecIH t1 y = resolveCoreRecIH t1' y) →
      OptBindingPreserved rec? d2 d1 t2 t1' A? A'
  let P_A : ∀ rec? d2 d1 t2 t1 ms v2s v1s, ArgsBindingPreserved rec? d2 d1 t2 t1 ms v2s v1s → Prop :=
    fun rec? d2 d1 t2 t1 ms v2s v1s _ => ∀ {t1'},
      (∀ a ∈ v1s, ∀ y, coreExprVarFree y a = true → resolveCore t1 y = resolveCore t1' y) →
      (∀ a ∈ v1s, ∀ y, coreExprVarFree y a = true → resolveCoreRecIH t1 y = resolveCoreRecIH t1' y) →
      ArgsBindingPreserved rec? d2 d1 t2 t1' ms v2s v1s
  let P_E : ∀ rec? d2 d1 t2 t1 e v1, BindingPreserved rec? d2 d1 t2 t1 e v1 → Prop :=
    fun rec? d2 d1 t2 t1 e v1 _ => ∀ {t1'},
      (∀ y, coreExprVarFree y v1 = true → resolveCore t1 y = resolveCore t1' y) →
      (∀ y, coreExprVarFree y v1 = true → resolveCoreRecIH t1 y = resolveCoreRecIH t1' y) →
      BindingPreserved rec? d2 d1 t2 t1' e v1
  refine (?_ : P_E rec? d2 d1 t2 t1 e v1 h) hVar hIH
  apply @BindingPreserved.rec P_M P_O P_A P_E (t := h)
  · exact fun _ _ => .none
  · exact fun _ ihC => fun hVar hIH => .some (ihC (lift_var_congr_free hVar) (lift_ih_congr_free hIH))
  · exact fun _ _ => .none
  · exact fun _ ihA => fun hVar hIH => .some (ihA hVar hIH)
  · exact fun _ _ => .nil
  · exact fun _ ihRest => fun hVar hIH =>
      .skipImp (ihRest
        (fun a ha => hVar a (List.mem_cons_of_mem _ ha))
        (fun a ha => hIH a (List.mem_cons_of_mem _ ha)))
  · exact fun _ _ ihA ihRest => fun hVar hIH =>
      .consExp
        (ihA (hVar _ List.mem_cons_self) (hIH _ List.mem_cons_self))
        (ihRest
          (fun a ha => hVar a (List.mem_cons_of_mem _ ha))
          (fun a ha => hIH a (List.mem_cons_of_mem _ ha)))
  · exact fun _ _ ihA ihRest => fun hVar hIH =>
      .consExtra
        (ihA (hVar _ List.mem_cons_self) (hIH _ List.mem_cons_self))
        (ihRest
          (fun a ha => hVar a (List.mem_cons_of_mem _ ha))
          (fun a ha => hIH a (List.mem_cons_of_mem _ ha)))
  · exact fun _ _ => .dropTrailingModes
  · exact fun _ ihRest => fun hVar hIH =>
      .skipInst (ihRest
        (fun a ha => hVar a (List.mem_cons_of_mem _ ha))
        (fun a ha => hIH a (List.mem_cons_of_mem _ ha)))
  · exact fun _ _ ihA ihRest => fun hVar hIH =>
      .consInst
        (ihA (hVar _ List.mem_cons_self) (hIH _ List.mem_cons_self))
        (ihRest
          (fun a ha => hVar a (List.mem_cons_of_mem _ ha))
          (fun a ha => hIH a (List.mem_cons_of_mem _ ha)))
  case elWrap =>
    refine fun h1 ih_h1 => fun hVar hIH => ?_
    exact .elWrap (ih_h1 hVar hIH)
  case liftWrap =>
    refine fun h1 ih_h1 => fun hVar hIH => ?_
    exact .liftWrap (ih_h1 hVar hIH)
  case annWrap =>
    refine fun h1 ih_h1 => fun hVar hIH => ?_
    exact .annWrap (ih_h1
      (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
      (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
  case wildcard =>
    refine fun hVar hIH => ?_
    exact .wildcard
  case leaf =>
    refine fun hL hD => fun hVar hIH => ?_
    exact .leaf hL hD
  case unOp =>
    refine fun hU hD hC hA ih_hA => fun hVar hIH => ?_
    exact .unOp hU hD hC (ih_hA
      (fun y hy => hVar y (unOpUnwrap_varFree hU hy))
      (fun y hy => hIH y (unOpUnwrap_varFree hU hy)))
  case binOp =>
    refine fun hU hD hA hB ih_hA ih_hB => fun hVar hIH => ?_
    exact .binOp hU hD
      (ih_hA
        (fun y hy => hVar y ((binOpUnwrap_varFree hU).1 hy))
        (fun y hy => hIH y ((binOpUnwrap_varFree hU).1 hy)))
      (ih_hB
        (fun y hy => hVar y ((binOpUnwrap_varFree hU).2 hy))
        (fun y hy => hIH y ((binOpUnwrap_varFree hU).2 hy)))
  case annImplicits =>
    refine fun hC hA hT ih_hA ih_hT => fun hVar hIH => ?_
    exact .annImplicits hC
      (ih_hA
        (fun y hy => hVar y (collectSApp_varFree_hd hC (by simp [coreExprVarFree, hy])))
        (fun y hy => hIH y (collectSApp_varFree_hd hC (by simp [coreExprVarFree, hy]))))
      (ih_hT
        (fun y hy => hVar y (collectSApp_varFree_hd hC (by simp [coreExprVarFree, hy])))
        (fun y hy => hIH y (collectSApp_varFree_hd hC (by simp [coreExprVarFree, hy]))))
  case varSame =>
    refine fun h2 h1 => fun hVar hIH => ?_
    exact .varSame h2 (by rw [← hVar _ (by simp [coreExprVarFree, nameEq_refl])]; exact h1)
  case varQual =>
    refine fun h2 => fun hVar hIH => ?_
    exact .varQual h2
  case qvarSame =>
    refine fun hVar hIH => ?_
    exact .qvarSame
  case noImpVarSame =>
    refine fun h2 h1 => fun hVar hIH => ?_
    exact .noImpVarSame h2 (by rw [← hVar _ (by simp [coreExprVarFree, nameEq_refl])]; exact h1)
  case noImpVarQual =>
    refine fun h2 => fun hVar hIH => ?_
    exact .noImpVarQual h2
  case noImpQVarSame =>
    refine fun hVar hIH => ?_
    exact .noImpQVarSame
  case letVarZeta =>
    refine fun h2 hE ih_hE => fun hVar hIH => ?_
    exact .letVarZeta h2 (ih_hE hVar hIH)
  case globalApp =>
    refine fun hC2 hC1 h2 h1 hArgs ih_hArgs => fun hVar hIH => ?_
    exact .globalApp hC2 hC1 h2
      (by rw [← hVar _ (collectSApp_varFree_hd hC1 (by simp [coreExprVarFree, nameEq_refl]))]; exact h1)
      (ih_hArgs
        (fun a ha y hy => hVar y (collectSApp_varFree_arg hC1 ha hy))
        (fun a ha y hy => hIH y (collectSApp_varFree_arg hC1 ha hy)))
  case globalAppQual =>
    refine fun hC2 hC1 h2 hArgs ih_hArgs => fun hVar hIH => ?_
    exact .globalAppQual hC2 hC1 h2
      (ih_hArgs
        (fun a ha y hy => hVar y (collectSApp_varFree_arg hC1 ha hy))
        (fun a ha y hy => hIH y (collectSApp_varFree_arg hC1 ha hy)))
  case qualGlobalApp =>
    refine fun hC2 hC1 hArgs ih_hArgs => fun hVar hIH => ?_
    exact .qualGlobalApp hC2 hC1
      (ih_hArgs
        (fun a ha y hy => hVar y (collectSApp_varFree_arg hC1 ha hy))
        (fun a ha y hy => hIH y (collectSApp_varFree_arg hC1 ha hy)))
  case methodApp =>
    refine fun hC2 hC1 h2 hArgs ih_hArgs => fun hVar hIH => ?_
    exact .methodApp hC2 hC1 h2
      (ih_hArgs
        (fun a ha y hy => hVar y (collectSApp_varFree_arg hC1 ha hy))
        (fun a ha y hy => hIH y (collectSApp_varFree_arg hC1 ha hy)))
  case app =>
    refine fun hF hU ih_hF ih_hU => fun hVar hIH => ?_
    exact .app
      (ih_hF (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hU (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
  case recSelfCall =>
    refine fun hSelf hRecIH hArgs => fun hVar hIH => ?_
    exact .recSelfCall hSelf
      (by rw [← hIH _ (by simp [coreExprVarFree, nameEq_refl])]; exact hRecIH) hArgs
  case pi =>
    refine fun hA hB ih_hA ih_hB => fun hVar hIH => ?_
    exact .pi
      (ih_hA (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hB
        (lift_var_congr_free (fun y hy => hVar y (by simp [coreExprVarFree, hy])))
        (lift_ih_congr_free (fun y hy => hIH y (by simp [coreExprVarFree, hy]))))
  case piCode =>
    refine fun hA hB ih_hA ih_hB => fun hVar hIH => ?_
    exact .piCode
      (ih_hA (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hB
        (lift_var_congr_free (fun y hy => hVar y (by simp [coreExprVarFree, hy])))
        (lift_ih_congr_free (fun y hy => hIH y (by simp [coreExprVarFree, hy]))))
  case sigma =>
    refine fun hA hB ih_hA ih_hB => fun hVar hIH => ?_
    exact .sigma
      (ih_hA (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hB
        (lift_var_congr_free (fun y hy => hVar y (by simp [coreExprVarFree, hy])))
        (lift_ih_congr_free (fun y hy => hIH y (by simp [coreExprVarFree, hy]))))
  case sigmaCode =>
    refine fun hA hB ih_hA ih_hB => fun hVar hIH => ?_
    exact .sigmaCode
      (ih_hA (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hB
        (lift_var_congr_free (fun y hy => hVar y (by simp [coreExprVarFree, hy])))
        (lift_ih_congr_free (fun y hy => hIH y (by simp [coreExprVarFree, hy]))))
  case pathP =>
    refine fun hA h0 h1 ih_hA ih_h0 ih_h1 => fun hVar hIH => ?_
    exact .pathP
      (ih_hA (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_h0 (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_h1 (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
  case pathPCode =>
    refine fun hA h0 h1 ih_hA ih_h0 ih_h1 => fun hVar hIH => ?_
    exact .pathPCode
      (ih_hA (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_h0 (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_h1 (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
  case cPi =>
    refine fun hA hB ih_hA ih_hB => fun hVar hIH => ?_
    exact .cPi
      (ih_hA (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hB
        (lift_var_congr_free (fun y hy => hVar y (by simp [coreExprVarFree, hy])))
        (lift_ih_congr_free (fun y hy => hIH y (by simp [coreExprVarFree, hy]))))
  case cSigma =>
    refine fun hA hB ih_hA ih_hB => fun hVar hIH => ?_
    exact .cSigma
      (ih_hA (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hB
        (lift_var_congr_free (fun y hy => hVar y (by simp [coreExprVarFree, hy])))
        (lift_ih_congr_free (fun y hy => hIH y (by simp [coreExprVarFree, hy]))))
  case cPathP =>
    refine fun hA h0 h1 ih_hA ih_h0 ih_h1 => fun hVar hIH => ?_
    exact .cPathP
      (ih_hA (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_h0 (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_h1 (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
  case id =>
    refine fun hA h0 h1 ih_hA ih_h0 ih_h1 => fun hVar hIH => ?_
    exact .id
      (ih_hA (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_h0 (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_h1 (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
  case idCode =>
    refine fun hA h0 h1 ih_hA ih_h0 ih_h1 => fun hVar hIH => ?_
    exact .idCode
      (ih_hA (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_h0 (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_h1 (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
  case cId =>
    refine fun hA h0 h1 ih_hA ih_h0 ih_h1 => fun hVar hIH => ?_
    exact .cId
      (ih_hA (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_h0 (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_h1 (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
  case quot =>
    refine fun hA hR ih_hA ih_hR => fun hVar hIH => ?_
    exact .quot
      (ih_hA (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hR
        (lift_var_congr_free2 (fun y hy => hVar y (by simp [coreExprVarFree, hy])))
        (lift_ih_congr_free2 (fun y hy => hIH y (by simp [coreExprVarFree, hy]))))
  case quotCode =>
    refine fun hA hR ih_hA ih_hR => fun hVar hIH => ?_
    exact .quotCode
      (ih_hA (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hR
        (lift_var_congr_free2 (fun y hy => hVar y (by simp [coreExprVarFree, hy])))
        (lift_ih_congr_free2 (fun y hy => hIH y (by simp [coreExprVarFree, hy]))))
  case cQuot =>
    refine fun hA hR ih_hA ih_hR => fun hVar hIH => ?_
    exact .cQuot
      (ih_hA (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hR
        (lift_var_congr_free2 (fun y hy => hVar y (by simp [coreExprVarFree, hy])))
        (lift_ih_congr_free2 (fun y hy => hIH y (by simp [coreExprVarFree, hy]))))
  case quotEq =>
    refine fun hr h0 h1 hRel ih_h0 ih_h1 ih_hRel => fun hVar hIH => ?_
    exact .quotEq hr
      (ih_h0 (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_h1 (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hRel (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
  case quotTrunc =>
    refine fun hr hs hX hY hP hQ ih_hX ih_hY ih_hP ih_hQ => fun hVar hIH => ?_
    exact .quotTrunc hr hs
      (ih_hX (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hY (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hP (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hQ (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
  case pushout =>
    refine fun hA hB hC hF hG ih_hA ih_hB ih_hC ih_hF ih_hG => fun hVar hIH => ?_
    exact .pushout
      (ih_hA (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hB (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hC (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hF (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hG (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
  case pushoutCode =>
    refine fun hA hB hC hF hG ih_hA ih_hB ih_hC ih_hF ih_hG => fun hVar hIH => ?_
    exact .pushoutCode
      (ih_hA (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hB (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hC (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hF (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hG (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
  case cPushout =>
    refine fun hA hB hC hF hG ih_hA ih_hB ih_hC ih_hF ih_hG => fun hVar hIH => ?_
    exact .cPushout
      (ih_hA (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hB (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hC (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hF (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hG (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
  case glueP =>
    refine fun hr hF hG hC ih_hF ih_hG ih_hC => fun hVar hIH => ?_
    exact .glueP hr
      (ih_hF (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hG (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hC (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
  case arrow =>
    refine fun hA hB ih_hA ih_hB => fun hVar hIH => ?_
    exact .arrow
      (ih_hA (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hB
        (lift_var_congr_free (fun y hy => hVar y (by simp [coreExprVarFree, hy])))
        (lift_ih_congr_free (fun y hy => hIH y (by simp [coreExprVarFree, hy]))))
  case arrowCode =>
    refine fun hA hB ih_hA ih_hB => fun hVar hIH => ?_
    exact .arrowCode
      (ih_hA (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hB
        (lift_var_congr_free (fun y hy => hVar y (by simp [coreExprVarFree, hy])))
        (lift_ih_congr_free (fun y hy => hIH y (by simp [coreExprVarFree, hy]))))
  case prod =>
    refine fun hA hB ih_hA ih_hB => fun hVar hIH => ?_
    exact .prod
      (ih_hA (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hB
        (lift_var_congr_free (fun y hy => hVar y (by simp [coreExprVarFree, hy])))
        (lift_ih_congr_free (fun y hy => hIH y (by simp [coreExprVarFree, hy]))))
  case prodCode =>
    refine fun hA hB ih_hA ih_hB => fun hVar hIH => ?_
    exact .prodCode
      (ih_hA (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hB
        (lift_var_congr_free (fun y hy => hVar y (by simp [coreExprVarFree, hy])))
        (lift_ih_congr_free (fun y hy => hIH y (by simp [coreExprVarFree, hy]))))
  case path =>
    refine fun hA h0 h1 ih_hA ih_h0 ih_h1 => fun hVar hIH => ?_
    exact .path
      (ih_hA (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_h0 (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_h1 (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
  case pathCode =>
    refine fun hA h0 h1 ih_hA ih_h0 ih_h1 => fun hVar hIH => ?_
    exact .pathCode
      (ih_hA (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_h0 (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_h1 (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
  case eqPath =>
    refine fun h0 h1 ih_h0 ih_h1 => fun hVar hIH => ?_
    exact .eqPath
      (ih_h0 (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_h1 (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
  case eqPathCode =>
    refine fun h0 h1 ih_h0 ih_h1 => fun hVar hIH => ?_
    exact .eqPathCode
      (ih_h0 (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_h1 (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
  case lam =>
    refine fun hA hB ih_hA ih_hB => fun hVar hIH => ?_
    exact .lam
      (ih_hA (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hB
        (lift_var_congr_free (fun y hy => hVar y (by simp [coreExprVarFree, hy])))
        (lift_ih_congr_free (fun y hy => hIH y (by simp [coreExprVarFree, hy]))))
  case lamWild =>
    refine fun hA hB ih_hA ih_hB => fun hVar hIH => ?_
    exact .lamWild
      (ih_hA (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hB
        (lift_var_congr_free (fun y hy => hVar y (by simp [coreExprVarFree, hy])))
        (lift_ih_congr_free (fun y hy => hIH y (by simp [coreExprVarFree, hy]))))
  case plam =>
    refine fun hT ih_hT => fun hVar hIH => ?_
    exact .plam (ih_hT hVar hIH)
  case split =>
    refine fun hφ hψ hT hU ih_hT ih_hU => fun hVar hIH => ?_
    exact .split hφ hψ
      (ih_hT (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hU (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
  case glue =>
    refine fun hφ hT hE hB ih_hT ih_hE ih_hB => fun hVar hIH => ?_
    exact .glue hφ
      (ih_hT (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hE (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hB (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
  case cGlue =>
    refine fun hφ hT hE hB ih_hT ih_hE ih_hB => fun hVar hIH => ?_
    exact .cGlue hφ
      (ih_hT (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hE (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hB (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
  case glueTm =>
    refine fun hφ hT hE ht hB ha ih_hT ih_hE ih_ht ih_hB ih_ha => fun hVar hIH => ?_
    exact .glueTm hφ
      (ih_hT (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hE (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_ht (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hB (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_ha (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
  case unglue =>
    refine fun hφ hE hB hG ih_hE ih_hB ih_hG => fun hVar hIH => ?_
    exact .unglue hφ
      (ih_hE (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hB (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hG (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
  case com =>
    refine fun hr hr' hφ hA hT hB ih_hA ih_hT ih_hB => fun hVar hIH => ?_
    exact .com hr hr' hφ
      (ih_hA (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hT (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hB (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
  case fhcom =>
    refine fun hr hr' hφ hA hT hB ih_hA ih_hT ih_hB => fun hVar hIH => ?_
    exact .fhcom hr hr' hφ
      (ih_hA (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hT (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hB (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
  case coe =>
    refine fun hr hr' hA hB ih_hA ih_hB => fun hVar hIH => ?_
    exact .coe hr hr'
      (ih_hA (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hB (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
  case coeSusp =>
    refine fun hr hr' hA hB ih_hA ih_hB => fun hVar hIH => ?_
    exact .coeSusp hr hr'
      (ih_hA (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hB (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
  case coeTrunc =>
    refine fun hr hr' hA hB ih_hA ih_hB => fun hVar hIH => ?_
    exact .coeTrunc hr hr'
      (ih_hA (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hB (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
  case coeId =>
    refine fun hr hr' hA h0 h1 hB ih_hA ih_h0 ih_h1 ih_hB => fun hVar hIH => ?_
    exact .coeId hr hr'
      (ih_hA (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_h0 (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_h1 (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hB (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
  case coeQuot =>
    refine fun hr hr' hA hR hB ih_hA ih_hR ih_hB => fun hVar hIH => ?_
    exact .coeQuot hr hr'
      (ih_hA (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hR
        (lift_var_congr_free2 (fun y hy => hVar y (by simp [coreExprVarFree, hy])))
        (lift_ih_congr_free2 (fun y hy => hIH y (by simp [coreExprVarFree, hy]))))
      (ih_hB (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
  case coePushout =>
    refine fun hr hr' hA hB hC hF hG hBb ih_hA ih_hB ih_hC ih_hF ih_hG ih_hBb => fun hVar hIH => ?_
    exact .coePushout hr hr'
      (ih_hA (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hB (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hC (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hF (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hG (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hBb (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
  case hcom =>
    refine fun hr hr' hφ hA hT hB ih_hA ih_hT ih_hB => fun hVar hIH => ?_
    exact .hcom hr hr' hφ
      (ih_hA (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hT (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hB (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
  case emptyRec =>
    refine fun hM hT ih_hM ih_hT => fun hVar hIH => ?_
    exact .emptyRec
      (ih_hM (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hT (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
  case boolRec =>
    refine fun hM hT h0 h1 ih_hM ih_hT ih_h0 ih_h1 => fun hVar hIH => ?_
    exact .boolRec
      (ih_hM (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hT (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_h0 (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_h1 (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
  case natRec =>
    refine fun hM hZ hS hT ih_hM ih_hZ ih_hS ih_hT => fun hVar hIH => ?_
    exact .natRec
      (ih_hM (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hZ (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hS
        (lift_var_congr_free2 (fun y hy => hVar y (by simp [coreExprVarFree, hy])))
        (lift_ih_congr_free2 (fun y hy => hIH y (by simp [coreExprVarFree, hy]))))
      (ih_hT (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
  case sumRec =>
    refine fun hM hU hV hT ih_hM ih_hU ih_hV ih_hT => fun hVar hIH => ?_
    exact .sumRec
      (ih_hM (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hU
        (lift_var_congr_free (fun y hy => hVar y (by simp [coreExprVarFree, hy])))
        (lift_ih_congr_free (fun y hy => hIH y (by simp [coreExprVarFree, hy]))))
      (ih_hV
        (lift_var_congr_free (fun y hy => hVar y (by simp [coreExprVarFree, hy])))
        (lift_ih_congr_free (fun y hy => hIH y (by simp [coreExprVarFree, hy]))))
      (ih_hT (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
  case listRec =>
    refine fun hM hZ hC hXs ih_hM ih_hZ ih_hC ih_hXs => fun hVar hIH => ?_
    exact .listRec
      (ih_hM (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hZ (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hC
        (lift_var_congr_free3 (fun y hy => hVar y (by simp [coreExprVarFree, hy])))
        (lift_ih_congr_free3 (fun y hy => hIH y (by simp [coreExprVarFree, hy]))))
      (ih_hXs (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
  case s1Rec =>
    refine fun hM hB hL hSc ih_hM ih_hB ih_hL ih_hSc => fun hVar hIH => ?_
    exact .s1Rec
      (ih_hM (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hB (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hL (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hSc (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
  case suspRec =>
    refine fun hM hN hS hMer hSc ih_hM ih_hN ih_hS ih_hMer ih_hSc => fun hVar hIH => ?_
    exact .suspRec
      (ih_hM (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hN (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hS (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hMer
        (lift_var_congr_free (fun y hy => hVar y (by simp [coreExprVarFree, hy])))
        (lift_ih_congr_free (fun y hy => hIH y (by simp [coreExprVarFree, hy]))))
      (ih_hSc (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
  case truncRec =>
    refine fun hM hF hSq hSc ih_hM ih_hF ih_hSq ih_hSc => fun hVar hIH => ?_
    exact .truncRec
      (ih_hM (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hF
        (lift_var_congr_free (fun y hy => hVar y (by simp [coreExprVarFree, hy])))
        (lift_ih_congr_free (fun y hy => hIH y (by simp [coreExprVarFree, hy]))))
      (ih_hSq (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hSc (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
  case idRec =>
    refine fun hC hA h0 hD hE ih_hC ih_hA ih_h0 ih_hD ih_hE => fun hVar hIH => ?_
    exact .idRec
      (ih_hC
        (lift_var_congr_free2 (fun y hy => hVar y (by simp [coreExprVarFree, hy])))
        (lift_ih_congr_free2 (fun y hy => hIH y (by simp [coreExprVarFree, hy]))))
      (ih_hA (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_h0 (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hD (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hE (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
  case quotRec =>
    refine fun hM hF hEq hTr hSc ih_hM ih_hF ih_hEq ih_hTr ih_hSc => fun hVar hIH => ?_
    exact .quotRec
      (ih_hM (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hF
        (lift_var_congr_free (fun y hy => hVar y (by simp [coreExprVarFree, hy])))
        (lift_ih_congr_free (fun y hy => hIH y (by simp [coreExprVarFree, hy]))))
      (ih_hEq (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hTr (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hSc (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
  case pushoutRec =>
    refine fun hM hFl hFr hFg hSc ih_hM ih_hFl ih_hFr ih_hFg ih_hSc => fun hVar hIH => ?_
    exact .pushoutRec
      (ih_hM (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hFl
        (lift_var_congr_free (fun y hy => hVar y (by simp [coreExprVarFree, hy])))
        (lift_ih_congr_free (fun y hy => hIH y (by simp [coreExprVarFree, hy]))))
      (ih_hFr
        (lift_var_congr_free (fun y hy => hVar y (by simp [coreExprVarFree, hy])))
        (lift_ih_congr_free (fun y hy => hIH y (by simp [coreExprVarFree, hy]))))
      (ih_hFg
        (lift_var_congr_free (fun y hy => hVar y (by simp [coreExprVarFree, hy])))
        (lift_ih_congr_free (fun y hy => hIH y (by simp [coreExprVarFree, hy]))))
      (ih_hSc (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
  case proj =>
    refine fun hRes hChain hE ih_hE => fun hVar hIH => ?_
    exact .proj hRes hChain
      (ih_hE (fun y hy => hVar y (projChain_varFree hChain hy))
        (fun y hy => hIH y (projChain_varFree hChain hy)))
  case letBeta =>
    refine fun hTy hE hB ih_hTy ih_hE ih_hB => fun hVar hIH => ?_
    exact .letBeta
      (ih_hTy (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hE (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hB
        (lift_var_congr_free (fun y hy => hVar y (by simp [coreExprVarFree, hy])))
        (lift_ih_congr_free (fun y hy => hIH y (by simp [coreExprVarFree, hy]))))
  case letBetaAnn =>
    refine fun hTy hE hB ih_hTy ih_hE ih_hB => fun hVar hIH => ?_
    exact .letBetaAnn
      (ih_hTy (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hE (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hB
        (lift_var_congr_free (fun y hy => hVar y (by simp [coreExprVarFree, hy])))
        (lift_ih_congr_free (fun y hy => hIH y (by simp [coreExprVarFree, hy]))))
  case letZeta =>
    refine fun hB ih_hB => fun hVar hIH => ?_
    exact .letZeta (ih_hB hVar hIH)
  case matchEmpty =>
    refine fun hM hSc ih_hM ih_hSc => fun hVar hIH => ?_
    exact .matchEmpty
      (ih_hM (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hSc (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
  case matchBool =>
    refine fun hM hSc h0 h1 ih_hM ih_hSc ih_h0 ih_h1 => fun hVar hIH => ?_
    exact .matchBool
      (ih_hM (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hSc (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_h0 (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_h1 (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
  case matchNat =>
    refine fun hM hZ hS hSc ih_hM ih_hZ ih_hS ih_hSc => fun hVar hIH => ?_
    exact .matchNat
      (ih_hM (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hZ (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hS
        (lift_var_congr_free2 (fun y hy => hVar y (by simp [coreExprVarFree, hy])))
        (lift_ih_congr_free2 (fun y hy => hIH y (by simp [coreExprVarFree, hy]))))
      (ih_hSc (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
  case matchSum =>
    refine fun hM hU hV hSc ih_hM ih_hU ih_hV ih_hSc => fun hVar hIH => ?_
    exact .matchSum
      (ih_hM (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hU
        (lift_var_congr_free (fun y hy => hVar y (by simp [coreExprVarFree, hy])))
        (lift_ih_congr_free (fun y hy => hIH y (by simp [coreExprVarFree, hy]))))
      (ih_hV
        (lift_var_congr_free (fun y hy => hVar y (by simp [coreExprVarFree, hy])))
        (lift_ih_congr_free (fun y hy => hIH y (by simp [coreExprVarFree, hy]))))
      (ih_hSc (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
  case matchList =>
    refine fun hM hZ hC hSc ih_hM ih_hZ ih_hC ih_hSc => fun hVar hIH => ?_
    exact .matchList
      (ih_hM (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hZ (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hC
        (lift_var_congr_free3 (fun y hy => hVar y (by simp [coreExprVarFree, hy])))
        (lift_ih_congr_free3 (fun y hy => hIH y (by simp [coreExprVarFree, hy]))))
      (ih_hSc (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
  case matchS1 =>
    refine fun hM hB hL hSc ih_hM ih_hB ih_hL ih_hSc => fun hVar hIH => ?_
    exact .matchS1
      (ih_hM (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hB (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hL (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hSc (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
  case matchSusp =>
    refine fun hM hN hS hMer hSc ih_hM ih_hN ih_hS ih_hMer ih_hSc => fun hVar hIH => ?_
    exact .matchSusp
      (ih_hM (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hN (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hS (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hMer
        (lift_var_congr_free (fun y hy => hVar y (by simp [coreExprVarFree, hy])))
        (lift_ih_congr_free (fun y hy => hIH y (by simp [coreExprVarFree, hy]))))
      (ih_hSc (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
  case matchTrunc =>
    refine fun hM hF hSq hSc ih_hM ih_hF ih_hSq ih_hSc => fun hVar hIH => ?_
    exact .matchTrunc
      (ih_hM (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hF
        (lift_var_congr_free (fun y hy => hVar y (by simp [coreExprVarFree, hy])))
        (lift_ih_congr_free (fun y hy => hIH y (by simp [coreExprVarFree, hy]))))
      (ih_hSq (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))
      (ih_hSc (fun y hy => hVar y (by simp [coreExprVarFree, hy]))
        (fun y hy => hIH y (by simp [coreExprVarFree, hy])))

/-- `BindingPreserved` is invariant under changing `d1` on dimension names not free in `v1`. -/
theorem bindingPreserved_d1_congr {rec? d2 d1 d1' t2 t1 e v1}
    (hDim : ∀ j, coreExprDimFree j v1 = true → resolveCore d1 j = resolveCore d1' j)
    (h : BindingPreserved rec? d2 d1 t2 t1 e v1) :
    BindingPreserved rec? d2 d1' t2 t1 e v1 := by
  let P_M : ∀ rec? d2 d1 t2 t1 m? x C', MotiveBindingPreserved rec? d2 d1 t2 t1 m? x C' → Prop :=
    fun rec? d2 d1 t2 t1 m? x C' _ => ∀ {d1'},
      (∀ j, coreExprDimFree j C' = true → resolveCore d1 j = resolveCore d1' j) →
      MotiveBindingPreserved rec? d2 d1' t2 t1 m? x C'
  let P_O : ∀ rec? d2 d1 t2 t1 A? A', OptBindingPreserved rec? d2 d1 t2 t1 A? A' → Prop :=
    fun rec? d2 d1 t2 t1 A? A' _ => ∀ {d1'},
      (∀ j, coreExprDimFree j A' = true → resolveCore d1 j = resolveCore d1' j) →
      OptBindingPreserved rec? d2 d1' t2 t1 A? A'
  let P_A : ∀ rec? d2 d1 t2 t1 ms v2s v1s, ArgsBindingPreserved rec? d2 d1 t2 t1 ms v2s v1s → Prop :=
    fun rec? d2 d1 t2 t1 ms v2s v1s _ => ∀ {d1'},
      (∀ a ∈ v1s, ∀ j, coreExprDimFree j a = true → resolveCore d1 j = resolveCore d1' j) →
      ArgsBindingPreserved rec? d2 d1' t2 t1 ms v2s v1s
  let P_E : ∀ rec? d2 d1 t2 t1 e v1, BindingPreserved rec? d2 d1 t2 t1 e v1 → Prop :=
    fun rec? d2 d1 t2 t1 e v1 _ => ∀ {d1'},
      (∀ j, coreExprDimFree j v1 = true → resolveCore d1 j = resolveCore d1' j) →
      BindingPreserved rec? d2 d1' t2 t1 e v1
  refine (?_ : P_E rec? d2 d1 t2 t1 e v1 h) hDim
  apply @BindingPreserved.rec P_M P_O P_A P_E (t := h)
  · exact fun _ => .none
  · exact fun _ ihC => fun hDim => .some (ihC hDim)
  · exact fun _ => .none
  · exact fun _ ihA => fun hDim => .some (ihA hDim)
  · exact fun _ => .nil
  · exact fun _ ihRest => fun hDim =>
      .skipImp (ihRest (fun a ha => hDim a (List.mem_cons_of_mem _ ha)))
  · exact fun _ _ ihA ihRest => fun hDim =>
      .consExp
        (ihA (hDim _ List.mem_cons_self))
        (ihRest (fun a ha => hDim a (List.mem_cons_of_mem _ ha)))
  · exact fun _ _ ihA ihRest => fun hDim =>
      .consExtra
        (ihA (hDim _ List.mem_cons_self))
        (ihRest (fun a ha => hDim a (List.mem_cons_of_mem _ ha)))
  · exact fun _ => .dropTrailingModes
  · exact fun _ ihRest => fun hDim =>
      .skipInst (ihRest (fun a ha => hDim a (List.mem_cons_of_mem _ ha)))
  · exact fun _ _ ihA ihRest => fun hDim =>
      .consInst
        (ihA (hDim _ List.mem_cons_self))
        (ihRest (fun a ha => hDim a (List.mem_cons_of_mem _ ha)))
  case elWrap =>
    refine fun h1 ih_h1 => fun hDim => ?_
    exact .elWrap (ih_h1 hDim)
  case liftWrap =>
    refine fun h1 ih_h1 => fun hDim => ?_
    exact .liftWrap (ih_h1 hDim)
  case annWrap =>
    refine fun h1 ih_h1 => fun hDim => ?_
    exact .annWrap (ih_h1 (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
  case wildcard =>
    refine fun hDim => ?_
    exact .wildcard
  case leaf =>
    refine fun hL hD => fun hDim => ?_
    exact .leaf hL fun r hr j hj => by
      subst hr
      rw [← hDim j (leafMatches_loop_dimFree hL hj)]
      exact hD r rfl j hj
  case unOp =>
    refine fun hU hD hC hA ih_hA => fun hDim => ?_
    exact .unOp hU
      (fun r hr j hj => by rw [← hDim j ((unOpUnwrap_dimFree hU).2 r hr hj)]; exact hD r hr j hj)
      (fun φ φ' p hφ hv1 =>
        cofBindingPreserved_d1_congr (hC φ φ' p hφ hv1)
          (fun j hj => hDim j (by subst hv1; simp [coreExprDimFree, hj])))
      (ih_hA (fun j hj => hDim j ((unOpUnwrap_dimFree hU).1 hj)))
  case binOp =>
    refine fun hU hD hA hB ih_hA ih_hB => fun hDim => ?_
    exact .binOp hU
      (fun r hr j hj => by rw [← hDim j ((binOpUnwrap_dimFree hU).2.2 r hr hj)]; exact hD r hr j hj)
      (ih_hA (fun j hj => hDim j ((binOpUnwrap_dimFree hU).1 hj)))
      (ih_hB (fun j hj => hDim j ((binOpUnwrap_dimFree hU).2.1 hj)))
  case annImplicits =>
    refine fun hC hA hT ih_hA ih_hT => fun hDim => ?_
    exact .annImplicits hC
      (ih_hA (fun j hj => hDim j (collectSApp_dimFree_hd hC (by simp [coreExprDimFree, hj]))))
      (ih_hT (fun j hj => hDim j (collectSApp_dimFree_hd hC (by simp [coreExprDimFree, hj]))))
  case varSame =>
    refine fun h2 h1 => fun hDim => ?_
    exact .varSame h2 h1
  case varQual =>
    refine fun h2 => fun hDim => ?_
    exact .varQual h2
  case qvarSame =>
    refine fun hDim => ?_
    exact .qvarSame
  case noImpVarSame =>
    refine fun h2 h1 => fun hDim => ?_
    exact .noImpVarSame h2 h1
  case noImpVarQual =>
    refine fun h2 => fun hDim => ?_
    exact .noImpVarQual h2
  case noImpQVarSame =>
    refine fun hDim => ?_
    exact .noImpQVarSame
  case letVarZeta =>
    refine fun h2 hE ih_hE => fun hDim => ?_
    exact .letVarZeta h2 (ih_hE hDim)
  case globalApp =>
    refine fun hC2 hC1 h2 h1 hArgs ih_hArgs => fun hDim => ?_
    exact .globalApp hC2 hC1 h2 h1
      (ih_hArgs (fun a ha j hj => hDim j (collectSApp_dimFree_arg hC1 ha hj)))
  case globalAppQual =>
    refine fun hC2 hC1 h2 hArgs ih_hArgs => fun hDim => ?_
    exact .globalAppQual hC2 hC1 h2
      (ih_hArgs (fun a ha j hj => hDim j (collectSApp_dimFree_arg hC1 ha hj)))
  case qualGlobalApp =>
    refine fun hC2 hC1 hArgs ih_hArgs => fun hDim => ?_
    exact .qualGlobalApp hC2 hC1
      (ih_hArgs (fun a ha j hj => hDim j (collectSApp_dimFree_arg hC1 ha hj)))
  case methodApp =>
    refine fun hC2 hC1 h2 hArgs ih_hArgs => fun hDim => ?_
    exact .methodApp hC2 hC1 h2
      (ih_hArgs (fun a ha j hj => hDim j (collectSApp_dimFree_arg hC1 ha hj)))
  case app =>
    refine fun hF hU ih_hF ih_hU => fun hDim => ?_
    exact .app
      (ih_hF (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hU (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
  case recSelfCall =>
    refine fun hSelf hRecIH hArgs => fun hDim => ?_
    exact .recSelfCall hSelf hRecIH hArgs
  case pi =>
    refine fun hA hB ih_hA ih_hB => fun hDim => ?_
    exact .pi
      (ih_hA (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hB (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
  case piCode =>
    refine fun hA hB ih_hA ih_hB => fun hDim => ?_
    exact .piCode
      (ih_hA (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hB (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
  case sigma =>
    refine fun hA hB ih_hA ih_hB => fun hDim => ?_
    exact .sigma
      (ih_hA (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hB (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
  case sigmaCode =>
    refine fun hA hB ih_hA ih_hB => fun hDim => ?_
    exact .sigmaCode
      (ih_hA (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hB (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
  case pathP =>
    refine fun hA h0 h1 ih_hA ih_h0 ih_h1 => fun hDim => ?_
    exact .pathP
      (ih_hA (lift_dim_congr_free (fun j hj => hDim j (by simp [coreExprDimFree, hj]))))
      (ih_h0 (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_h1 (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
  case pathPCode =>
    refine fun hA h0 h1 ih_hA ih_h0 ih_h1 => fun hDim => ?_
    exact .pathPCode
      (ih_hA (lift_dim_congr_free (fun j hj => hDim j (by simp [coreExprDimFree, hj]))))
      (ih_h0 (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_h1 (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
  case cPi =>
    refine fun hA hB ih_hA ih_hB => fun hDim => ?_
    exact .cPi
      (ih_hA (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hB (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
  case cSigma =>
    refine fun hA hB ih_hA ih_hB => fun hDim => ?_
    exact .cSigma
      (ih_hA (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hB (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
  case cPathP =>
    refine fun hA h0 h1 ih_hA ih_h0 ih_h1 => fun hDim => ?_
    exact .cPathP
      (ih_hA (lift_dim_congr_free (fun j hj => hDim j (by simp [coreExprDimFree, hj]))))
      (ih_h0 (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_h1 (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
  case id =>
    refine fun hA h0 h1 ih_hA ih_h0 ih_h1 => fun hDim => ?_
    exact .id
      (ih_hA (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_h0 (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_h1 (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
  case idCode =>
    refine fun hA h0 h1 ih_hA ih_h0 ih_h1 => fun hDim => ?_
    exact .idCode
      (ih_hA (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_h0 (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_h1 (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
  case cId =>
    refine fun hA h0 h1 ih_hA ih_h0 ih_h1 => fun hDim => ?_
    exact .cId
      (ih_hA (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_h0 (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_h1 (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
  case quot =>
    refine fun hA hR ih_hA ih_hR => fun hDim => ?_
    exact .quot
      (ih_hA (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hR (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
  case quotCode =>
    refine fun hA hR ih_hA ih_hR => fun hDim => ?_
    exact .quotCode
      (ih_hA (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hR (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
  case cQuot =>
    refine fun hA hR ih_hA ih_hR => fun hDim => ?_
    exact .cQuot
      (ih_hA (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hR (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
  case quotEq =>
    refine fun hr h0 h1 hRel ih_h0 ih_h1 ih_hRel => fun hDim => ?_
    exact .quotEq
      (fun j hj => by rw [← hDim j (by simp [coreExprDimFree, hj])]; exact hr j hj)
      (ih_h0 (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_h1 (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hRel (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
  case quotTrunc =>
    refine fun hr hs hX hY hP hQ ih_hX ih_hY ih_hP ih_hQ => fun hDim => ?_
    exact .quotTrunc
      (fun j hj => by rw [← hDim j (by simp [coreExprDimFree, hj])]; exact hr j hj)
      (fun j hj => by rw [← hDim j (by simp [coreExprDimFree, hj])]; exact hs j hj)
      (ih_hX (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hY (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hP (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hQ (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
  case pushout =>
    refine fun hA hB hC hF hG ih_hA ih_hB ih_hC ih_hF ih_hG => fun hDim => ?_
    exact .pushout
      (ih_hA (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hB (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hC (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hF (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hG (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
  case pushoutCode =>
    refine fun hA hB hC hF hG ih_hA ih_hB ih_hC ih_hF ih_hG => fun hDim => ?_
    exact .pushoutCode
      (ih_hA (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hB (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hC (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hF (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hG (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
  case cPushout =>
    refine fun hA hB hC hF hG ih_hA ih_hB ih_hC ih_hF ih_hG => fun hDim => ?_
    exact .cPushout
      (ih_hA (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hB (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hC (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hF (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hG (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
  case glueP =>
    refine fun hr hF hG hC ih_hF ih_hG ih_hC => fun hDim => ?_
    exact .glueP
      (fun j hj => by rw [← hDim j (by simp [coreExprDimFree, hj])]; exact hr j hj)
      (ih_hF (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hG (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hC (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
  case arrow =>
    refine fun hA hB ih_hA ih_hB => fun hDim => ?_
    exact .arrow
      (ih_hA (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hB (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
  case arrowCode =>
    refine fun hA hB ih_hA ih_hB => fun hDim => ?_
    exact .arrowCode
      (ih_hA (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hB (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
  case prod =>
    refine fun hA hB ih_hA ih_hB => fun hDim => ?_
    exact .prod
      (ih_hA (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hB (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
  case prodCode =>
    refine fun hA hB ih_hA ih_hB => fun hDim => ?_
    exact .prodCode
      (ih_hA (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hB (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
  case path =>
    refine fun hA h0 h1 ih_hA ih_h0 ih_h1 => fun hDim => ?_
    exact .path
      (ih_hA (lift_dim_congr_free (fun j hj => hDim j (by simp [coreExprDimFree, hj]))))
      (ih_h0 (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_h1 (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
  case pathCode =>
    refine fun hA h0 h1 ih_hA ih_h0 ih_h1 => fun hDim => ?_
    exact .pathCode
      (ih_hA (lift_dim_congr_free (fun j hj => hDim j (by simp [coreExprDimFree, hj]))))
      (ih_h0 (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_h1 (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
  case eqPath =>
    refine fun h0 h1 ih_h0 ih_h1 => fun hDim => ?_
    exact .eqPath
      (ih_h0 (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_h1 (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
  case eqPathCode =>
    refine fun h0 h1 ih_h0 ih_h1 => fun hDim => ?_
    exact .eqPathCode
      (ih_h0 (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_h1 (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
  case lam =>
    refine fun hA hB ih_hA ih_hB => fun hDim => ?_
    exact .lam
      (ih_hA (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hB (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
  case lamWild =>
    refine fun hA hB ih_hA ih_hB => fun hDim => ?_
    exact .lamWild
      (ih_hA (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hB (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
  case plam =>
    refine fun hT ih_hT => fun hDim => ?_
    exact .plam (ih_hT (lift_dim_congr_free hDim))
  case split =>
    refine fun hφ hψ hT hU ih_hT ih_hU => fun hDim => ?_
    exact .split
      (cofBindingPreserved_d1_congr hφ (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (cofBindingPreserved_d1_congr hψ (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hT (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hU (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
  case glue =>
    refine fun hφ hT hE hB ih_hT ih_hE ih_hB => fun hDim => ?_
    exact .glue
      (cofBindingPreserved_d1_congr hφ (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hT (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hE (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hB (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
  case cGlue =>
    refine fun hφ hT hE hB ih_hT ih_hE ih_hB => fun hDim => ?_
    exact .cGlue
      (cofBindingPreserved_d1_congr hφ (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hT (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hE (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hB (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
  case glueTm =>
    refine fun hφ hT hE ht hB ha ih_hT ih_hE ih_ht ih_hB ih_ha => fun hDim => ?_
    exact .glueTm
      (cofBindingPreserved_d1_congr hφ (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hT (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hE (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_ht (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hB (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_ha (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
  case unglue =>
    refine fun hφ hE hB hG ih_hE ih_hB ih_hG => fun hDim => ?_
    exact .unglue
      (cofBindingPreserved_d1_congr hφ (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hE (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hB (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hG (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
  case com =>
    refine fun hr hr' hφ hA hT hB ih_hA ih_hT ih_hB => fun hDim => ?_
    exact .com
      (fun j hj => by rw [← hDim j (by simp [coreExprDimFree, hj])]; exact hr j hj)
      (fun j hj => by rw [← hDim j (by simp [coreExprDimFree, hj])]; exact hr' j hj)
      (cofBindingPreserved_d1_congr hφ (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hA (lift_dim_congr_free (fun j hj => hDim j (by simp [coreExprDimFree, hj]))))
      (ih_hT (lift_dim_congr_free (fun j hj => hDim j (by simp [coreExprDimFree, hj]))))
      (ih_hB (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
  case fhcom =>
    refine fun hr hr' hφ hA hT hB ih_hA ih_hT ih_hB => fun hDim => ?_
    exact .fhcom
      (fun j hj => by rw [← hDim j (by simp [coreExprDimFree, hj])]; exact hr j hj)
      (fun j hj => by rw [← hDim j (by simp [coreExprDimFree, hj])]; exact hr' j hj)
      (cofBindingPreserved_d1_congr hφ (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hA (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hT (lift_dim_congr_free (fun j hj => hDim j (by simp [coreExprDimFree, hj]))))
      (ih_hB (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
  case coe =>
    refine fun hr hr' hA hB ih_hA ih_hB => fun hDim => ?_
    exact .coe
      (fun j hj => by rw [← hDim j (by simp [coreExprDimFree, hj])]; exact hr j hj)
      (fun j hj => by rw [← hDim j (by simp [coreExprDimFree, hj])]; exact hr' j hj)
      (ih_hA (lift_dim_congr_free (fun j hj => hDim j (by simp [coreExprDimFree, hj]))))
      (ih_hB (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
  case coeSusp =>
    refine fun hr hr' hA hB ih_hA ih_hB => fun hDim => ?_
    exact .coeSusp
      (fun j hj => by rw [← hDim j (by simp [coreExprDimFree, hj])]; exact hr j hj)
      (fun j hj => by rw [← hDim j (by simp [coreExprDimFree, hj])]; exact hr' j hj)
      (ih_hA (lift_dim_congr_free (fun j hj => hDim j (by simp [coreExprDimFree, hj]))))
      (ih_hB (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
  case coeTrunc =>
    refine fun hr hr' hA hB ih_hA ih_hB => fun hDim => ?_
    exact .coeTrunc
      (fun j hj => by rw [← hDim j (by simp [coreExprDimFree, hj])]; exact hr j hj)
      (fun j hj => by rw [← hDim j (by simp [coreExprDimFree, hj])]; exact hr' j hj)
      (ih_hA (lift_dim_congr_free (fun j hj => hDim j (by simp [coreExprDimFree, hj]))))
      (ih_hB (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
  case coeId =>
    refine fun hr hr' hA h0 h1 hB ih_hA ih_h0 ih_h1 ih_hB => fun hDim => ?_
    exact .coeId
      (fun j hj => by rw [← hDim j (by simp [coreExprDimFree, hj])]; exact hr j hj)
      (fun j hj => by rw [← hDim j (by simp [coreExprDimFree, hj])]; exact hr' j hj)
      (ih_hA (lift_dim_congr_free (fun j hj => hDim j (by
        simp only [coreExprDimFree, Bool.or_eq_true, Bool.and_eq_true] at hj ⊢
        exact Or.inl (Or.inl (Or.inl ⟨hj.1, Or.inl (Or.inl hj.2)⟩))))))
      (ih_h0 (lift_dim_congr_free (fun j hj => hDim j (by
        simp only [coreExprDimFree, Bool.or_eq_true, Bool.and_eq_true] at hj ⊢
        exact Or.inl (Or.inl (Or.inl ⟨hj.1, Or.inl (Or.inr hj.2)⟩))))))
      (ih_h1 (lift_dim_congr_free (fun j hj => hDim j (by
        simp only [coreExprDimFree, Bool.or_eq_true, Bool.and_eq_true] at hj ⊢
        exact Or.inl (Or.inl (Or.inl ⟨hj.1, Or.inr hj.2⟩))))))
      (ih_hB (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
  case coeQuot =>
    refine fun hr hr' hA hR hB ih_hA ih_hR ih_hB => fun hDim => ?_
    exact .coeQuot
      (fun j hj => by rw [← hDim j (by simp [coreExprDimFree, hj])]; exact hr j hj)
      (fun j hj => by rw [← hDim j (by simp [coreExprDimFree, hj])]; exact hr' j hj)
      (ih_hA (lift_dim_congr_free (fun j hj => hDim j (by
        simp only [coreExprDimFree, Bool.or_eq_true, Bool.and_eq_true] at hj ⊢
        exact Or.inl (Or.inl (Or.inl ⟨hj.1, Or.inl hj.2⟩))))))
      (ih_hR (lift_dim_congr_free (fun j hj => hDim j (by
        simp only [coreExprDimFree, Bool.or_eq_true, Bool.and_eq_true] at hj ⊢
        exact Or.inl (Or.inl (Or.inl ⟨hj.1, Or.inr hj.2⟩))))))
      (ih_hB (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
  case coePushout =>
    refine fun hr hr' hA hB hC hF hG hBb ih_hA ih_hB ih_hC ih_hF ih_hG ih_hBb => fun hDim => ?_
    exact .coePushout
      (fun j hj => by rw [← hDim j (by simp [coreExprDimFree, hj])]; exact hr j hj)
      (fun j hj => by rw [← hDim j (by simp [coreExprDimFree, hj])]; exact hr' j hj)
      (ih_hA (lift_dim_congr_free (fun j hj => hDim j (by
        simp only [coreExprDimFree, Bool.or_eq_true, Bool.and_eq_true] at hj ⊢
        exact Or.inl (Or.inl (Or.inl ⟨hj.1, Or.inl (Or.inl (Or.inl (Or.inl hj.2)))⟩))))))
      (ih_hB (lift_dim_congr_free (fun j hj => hDim j (by
        simp only [coreExprDimFree, Bool.or_eq_true, Bool.and_eq_true] at hj ⊢
        exact Or.inl (Or.inl (Or.inl ⟨hj.1, Or.inl (Or.inl (Or.inl (Or.inr hj.2)))⟩))))))
      (ih_hC (lift_dim_congr_free (fun j hj => hDim j (by
        simp only [coreExprDimFree, Bool.or_eq_true, Bool.and_eq_true] at hj ⊢
        exact Or.inl (Or.inl (Or.inl ⟨hj.1, Or.inl (Or.inl (Or.inr hj.2))⟩))))))
      (ih_hF (lift_dim_congr_free (fun j hj => hDim j (by
        simp only [coreExprDimFree, Bool.or_eq_true, Bool.and_eq_true] at hj ⊢
        exact Or.inl (Or.inl (Or.inl ⟨hj.1, Or.inl (Or.inr hj.2)⟩))))))
      (ih_hG (lift_dim_congr_free (fun j hj => hDim j (by
        simp only [coreExprDimFree, Bool.or_eq_true, Bool.and_eq_true] at hj ⊢
        exact Or.inl (Or.inl (Or.inl ⟨hj.1, Or.inr hj.2⟩))))))
      (ih_hBb (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
  case hcom =>
    refine fun hr hr' hφ hA hT hB ih_hA ih_hT ih_hB => fun hDim => ?_
    exact .hcom
      (fun j hj => by rw [← hDim j (by simp [coreExprDimFree, hj])]; exact hr j hj)
      (fun j hj => by rw [← hDim j (by simp [coreExprDimFree, hj])]; exact hr' j hj)
      (cofBindingPreserved_d1_congr hφ (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hA (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hT (lift_dim_congr_free (fun j hj => hDim j (by simp [coreExprDimFree, hj]))))
      (ih_hB (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
  case emptyRec =>
    refine fun hM hT ih_hM ih_hT => fun hDim => ?_
    exact .emptyRec
      (ih_hM (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hT (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
  case boolRec =>
    refine fun hM hT h0 h1 ih_hM ih_hT ih_h0 ih_h1 => fun hDim => ?_
    exact .boolRec
      (ih_hM (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hT (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_h0 (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_h1 (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
  case natRec =>
    refine fun hM hZ hS hT ih_hM ih_hZ ih_hS ih_hT => fun hDim => ?_
    exact .natRec
      (ih_hM (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hZ (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hS (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hT (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
  case sumRec =>
    refine fun hM hU hV hT ih_hM ih_hU ih_hV ih_hT => fun hDim => ?_
    exact .sumRec
      (ih_hM (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hU (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hV (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hT (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
  case listRec =>
    refine fun hM hZ hC hXs ih_hM ih_hZ ih_hC ih_hXs => fun hDim => ?_
    exact .listRec
      (ih_hM (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hZ (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hC (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hXs (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
  case s1Rec =>
    refine fun hM hB hL hSc ih_hM ih_hB ih_hL ih_hSc => fun hDim => ?_
    exact .s1Rec
      (ih_hM (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hB (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hL (lift_dim_congr_free (fun j hj => hDim j (by simp [coreExprDimFree, hj]))))
      (ih_hSc (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
  case suspRec =>
    refine fun hM hN hS hMer hSc ih_hM ih_hN ih_hS ih_hMer ih_hSc => fun hDim => ?_
    exact .suspRec
      (ih_hM (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hN (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hS (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hMer (lift_dim_congr_free (fun j hj => hDim j (by simp [coreExprDimFree, hj]))))
      (ih_hSc (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
  case truncRec =>
    refine fun hM hF hSq hSc ih_hM ih_hF ih_hSq ih_hSc => fun hDim => ?_
    exact .truncRec
      (ih_hM (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hF (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hSq (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hSc (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
  case idRec =>
    refine fun hC hA h0 hD hE ih_hC ih_hA ih_h0 ih_hD ih_hE => fun hDim => ?_
    exact .idRec
      (ih_hC (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hA (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_h0 (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hD (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hE (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
  case quotRec =>
    refine fun hM hF hEq hTr hSc ih_hM ih_hF ih_hEq ih_hTr ih_hSc => fun hDim => ?_
    exact .quotRec
      (ih_hM (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hF (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hEq (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hTr (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hSc (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
  case pushoutRec =>
    refine fun hM hFl hFr hFg hSc ih_hM ih_hFl ih_hFr ih_hFg ih_hSc => fun hDim => ?_
    exact .pushoutRec
      (ih_hM (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hFl (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hFr (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hFg (lift_dim_congr_free (fun j hj => hDim j (by simp [coreExprDimFree, hj]))))
      (ih_hSc (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
  case proj =>
    refine fun hRes hChain hE ih_hE => fun hDim => ?_
    exact .proj hRes hChain (ih_hE (fun j hj => hDim j (projChain_dimFree hChain hj)))
  case letBeta =>
    refine fun hTy hE hB ih_hTy ih_hE ih_hB => fun hDim => ?_
    exact .letBeta
      (ih_hTy (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hE (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hB (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
  case letBetaAnn =>
    refine fun hTy hE hB ih_hTy ih_hE ih_hB => fun hDim => ?_
    exact .letBetaAnn
      (ih_hTy (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hE (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hB (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
  case letZeta =>
    refine fun hB ih_hB => fun hDim => ?_
    exact .letZeta (ih_hB hDim)
  case matchEmpty =>
    refine fun hM hSc ih_hM ih_hSc => fun hDim => ?_
    exact .matchEmpty
      (ih_hM (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hSc (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
  case matchBool =>
    refine fun hM hSc h0 h1 ih_hM ih_hSc ih_h0 ih_h1 => fun hDim => ?_
    exact .matchBool
      (ih_hM (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hSc (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_h0 (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_h1 (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
  case matchNat =>
    refine fun hM hZ hS hSc ih_hM ih_hZ ih_hS ih_hSc => fun hDim => ?_
    exact .matchNat
      (ih_hM (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hZ (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hS (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hSc (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
  case matchSum =>
    refine fun hM hU hV hSc ih_hM ih_hU ih_hV ih_hSc => fun hDim => ?_
    exact .matchSum
      (ih_hM (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hU (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hV (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hSc (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
  case matchList =>
    refine fun hM hZ hC hSc ih_hM ih_hZ ih_hC ih_hSc => fun hDim => ?_
    exact .matchList
      (ih_hM (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hZ (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hC (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hSc (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
  case matchS1 =>
    refine fun hM hB hL hSc ih_hM ih_hB ih_hL ih_hSc => fun hDim => ?_
    exact .matchS1
      (ih_hM (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hB (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hL (lift_dim_congr_free (fun j hj => hDim j (by simp [coreExprDimFree, hj]))))
      (ih_hSc (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
  case matchSusp =>
    refine fun hM hN hS hMer hSc ih_hM ih_hN ih_hS ih_hMer ih_hSc => fun hDim => ?_
    exact .matchSusp
      (ih_hM (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hN (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hS (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hMer (lift_dim_congr_free (fun j hj => hDim j (by simp [coreExprDimFree, hj]))))
      (ih_hSc (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
  case matchTrunc =>
    refine fun hM hF hSq hSc ih_hM ih_hF ih_hSq ih_hSc => fun hDim => ?_
    exact .matchTrunc
      (ih_hM (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hF (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hSq (fun j hj => hDim j (by simp [coreExprDimFree, hj])))
      (ih_hSc (fun j hj => hDim j (by simp [coreExprDimFree, hj])))

theorem bindingPreserved_weakenCoreVar {rec? d2 d1 t2 t1 x e v1}
    (hNotFree : varNotFreeIn x v1 = true)
    (h : BindingPreserved rec? d2 d1 t2 t1 e v1) :
    BindingPreserved rec? d2 d1 t2 ((x, .coreOnly) :: t1) e v1 := by
  simp only [varNotFreeIn, Bool.not_eq_true'] at hNotFree
  refine bindingPreserved_t1_congr ?_ ?_ h
  · intro y hy
    have hne : y ≠ x := by intro heq; subst heq; rw [hNotFree] at hy; cases hy
    exact (resolveCore_cons_ne hne).symm
  · intro y hy
    have hne : y ≠ x := by intro heq; subst heq; rw [hNotFree] at hy; cases hy
    exact (resolveCoreRecIH_cons_ne hne).symm

theorem bindingPreserved_weakenCoreDim {rec? d2 d1 t2 t1 i e v1}
    (hNotFree : dimNotFreeIn i v1 = true)
    (h : BindingPreserved rec? d2 d1 t2 t1 e v1) :
    BindingPreserved rec? d2 ((i, .coreOnly) :: d1) t2 t1 e v1 := by
  simp only [dimNotFreeIn, Bool.not_eq_true'] at hNotFree
  refine bindingPreserved_d1_congr ?_ h
  intro j hj
  have hne : j ≠ i := by intro heq; subst heq; rw [hNotFree] at hj; cases hj
  exact (resolveCore_cons_ne hne).symm


end Feijoa.Frontend.Surface
