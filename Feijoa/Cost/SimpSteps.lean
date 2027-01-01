import Feijoa.Cost.LoopSizes

/-!
# How long the simplifier takes (`Feijoa.Cost.SimpSteps`, ADR-35, ADR-40)

At each node, `IRExpr.simp` first simplifies the parts and then looks at them again: it counts how often a variable is
used, and puts a value in its place. The parts stay small (`IRExpr.simp_nodes_le`), so each look is short, and
`IRExpr.simp_steps_le` bounds all of them together.
-/

namespace Feijoa.Extract

count_steps IRSub.one IRSub.two IRExpr.isCheap IRExpr.goesIn
  IRExpr.letS IRPRen.drop0 IRPRen.drop01 IRExpr.eta1 IRExpr.eta2 IRExpr.eta IRExpr.fstS IRExpr.sndS IRExpr.lamBody?
  IRExpr.appS IRExpr.app2S IRExpr.sumS.back IRExpr.sumS.same IRExpr.sumS IRExpr.isNatBack IRExpr.natS IRExpr.simp

/-! ### Types -/

/-- The size of the types that `simp` and `optIndex` compare: those of functions, of the sums in a case split, and of
    recursions to functions. -/
def IRExpr.typeSize {Γ : List IRTy} {A : IRTy} : IRExpr Γ A → Nat
  | .var _ | .unitLit | .bLit _ | .nLit _ | .nil => 0
  | .succ e | .fst e | .snd e | .inl e | .inr e => e.typeSize
  | .lam (A := A) (B := B) e => e.typeSize + A.size + B.size
  | .natOp _ a b | .pair a b | .cons a b | .app a b | .letIn a b => a.typeSize + b.typeSize
  | .ite c t e => c.typeSize + t.typeSize + e.typeSize
  | .natCase z s n | .natFold z s n | .natFoldStop z s n => z.typeSize + s.typeSize + n.typeSize
  | .natFoldFun (A := A) (B := B) z s n => z.typeSize + s.typeSize + n.typeSize + A.size + B.size
  | .sumCase (A := A) (B := B) u v s => u.typeSize + v.typeSize + s.typeSize + A.size + B.size
  | .listCase z c xs | .listFold z c xs | .listFoldFun z c xs | .listFoldStop z c xs =>
      z.typeSize + c.typeSize + xs.typeSize

/-! ### Programs of at most a given size -/

theorem IRExpr.depth_le_weight {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) : e.depth ≤ 4 * e.weight := by
  induction e <;> simp only [depth, weight] <;> omega

/-- At most `n` nodes that are not `succ`, and at most `n` times `succ` in a row. -/
def IRExpr.Within (n : Nat) {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) : Prop := e.weight ≤ n ∧ e.runs ≤ n

theorem IRExpr.Within.nodes {n : Nat} {Γ : List IRTy} {A : IRTy} {e : IRExpr Γ A} (h : e.Within n) :
    e.nodes ≤ n * (n + 1) :=
  Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (e.nodes_le_weight_mul _ (Nat.le_refl _)))
    (Nat.mul_le_mul h.1 (Nat.succ_le_succ h.2))

theorem IRExpr.Within.depth {n : Nat} {Γ : List IRTy} {A : IRTy} {e : IRExpr Γ A} (h : e.Within n) :
    e.depth ≤ 4 * n := Nat.le_trans e.depth_le_weight (Nat.mul_le_mul_left 4 h.1)

/-! ### Putting a value in the place of a variable

Unlike `IRExpr.subst_steps_le`, this bound counts the cost of a value only where the value is used. -/

theorem IRSub.lift_there_steps_le {Δ Γ : List IRTy} {X : IRTy} (σ : IRSub Δ Γ) {σs : ∀ {A : IRTy}, IRMem Γ A → Nat}
    {A : IRTy} (m : IRMem Γ A) : IRSub.lift.steps (B := X) σ σs (.there m) ≤ σs m + (σ m).moveCost := by
  have := (σ m).weaken1_steps_le (B := X)
  unfold IRExpr.moveCost; unfold_steps; dsimp only; omega

theorem IRSub.lift_there_moveCost {Δ Γ : List IRTy} {X : IRTy} (σ : IRSub Δ Γ) {A : IRTy} (m : IRMem Γ A) :
    (σ.lift (B := X) (.there m)).moveCost = (σ m).moveCost := by
  have h := (σ m).nodes_rename (fun m => .there (B := X) m)
  unfold IRExpr.moveCost; simp only [lift, IRExpr.weaken1, h.1, h.2]

/-- `σ` puts something that costs at most `3 + w` to move in place of the variable `i`, at most `3 + v` for `j`, and at
    most 3 for each other one. `k` counts the binders that it has passed. -/
def IRSub.CostsAt (w v i j k : Nat) {Δ Γ : List IRTy} (σ : IRSub Δ Γ) (σs : ∀ {A : IRTy}, IRMem Γ A → Nat) : Prop :=
  ∀ {B : IRTy} (m : IRMem Γ B),
    (σ m).moveCost ≤ 3 + (if m.isAt i then 1 else 0) * w + (if m.isAt j then 1 else 0) * v ∧
    σs m ≤ k * (3 + (if m.isAt i then 1 else 0) * w + (if m.isAt j then 1 else 0) * v)

theorem IRSub.CostsAt.lift {w v i j k : Nat} {Δ Γ : List IRTy} {X : IRTy} {σ : IRSub Δ Γ}
    {σs : ∀ {A : IRTy}, IRMem Γ A → Nat} (h : σ.CostsAt w v i j k σs) :
    CostsAt w v (i + 1) (j + 1) (k + 1) (IRSub.lift (B := X) σ) (fun m => IRSub.lift.steps (B := X) σ σs m) := by
  intro B m
  cases m with
  | here =>
      refine ⟨by show 3 ≤ _; omega, ?_⟩
      refine Nat.le_trans (m := 1) (Nat.le_refl _) ?_
      exact Nat.mul_pos (Nat.succ_pos _) (by omega)
  | there m =>
      have h1 := h m; have h2 := lift_there_steps_le (X := X) σ (σs := σs) m
      refine ⟨Nat.le_trans (Nat.le_of_eq (lift_there_moveCost σ m)) h1.1, ?_⟩
      rw [Nat.succ_mul]
      exact Nat.le_trans h2 (Nat.add_le_add h1.2 h1.1)

theorem IRExpr.subst_use_steps_le (w v J : Nat) {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) :
    ∀ {Δ : List IRTy} (σ : IRSub Δ Γ) {σs : ∀ {A : IRTy}, IRMem Γ A → Nat} {i j k : Nat},
      σ.CostsAt w v i j k σs → k + e.depth ≤ J →
      subst.steps σ σs e ≤ e.nodes * (J * 3 + 2) + e.uses i * (J * w) + e.uses j * (J * v) := by
  induction e <;> intro Δ σ σs i j k h hJ <;> simp only [depth] at hJ <;> simp only [nodes, uses, Nat.add_mul, Nat.one_mul]
  case var m =>
    have h1 : σs m ≤ _ := Nat.le_trans (h m).2 (Nat.mul_le_mul_right _ (show k ≤ J by omega))
    have e1 : J * (3 + (if m.isAt i then 1 else 0) * w + (if m.isAt j then 1 else 0) * v) =
        J * 3 + (if m.isAt i then 1 else 0) * (J * w) + (if m.isAt j then 1 else 0) * (J * v) := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_left_comm, Nat.mul_left_comm J _ v]
    unfold_steps; (try dsimp only); omega
  all_goals
    unfold_steps
    use_bounds [] using repeat' first | exact h | apply IRSub.CostsAt.lift | omega
    first | omega | (simp only [Nat.add_assoc, Nat.reduceAdd] at *; omega)

/-! ### Each combinator

`N` bounds the nodes of the parts, and `D` is two more than their depth. -/

theorem IRExpr.isCheap_steps_le {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) : isCheap.steps e ≤ 2 := by
  unfold_steps; split <;> use_bounds [isAtom_steps_le] <;> omega

theorem IRExpr.moveCost_of_isCheap {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) (h : e.isCheap = true) :
    e.moveCost ≤ 4 := by
  unfold isCheap at h
  split at h
  · rename_i a; cases a <;> first | exact Nat.le_refl 4 | cases h
  · cases e <;> first | exact Nat.le_succ 3 | cases h

theorem IRExpr.goesIn_steps_le (D : Nat) {Γ Δ : List IRTy} {X A : IRTy} (e : IRExpr Γ X) (b : IRExpr Δ A) (i : Nat)
    (h : i + b.depth + 2 ≤ D) : goesIn.steps e b i ≤ 2 * (b.nodes * D) + e.nodes + 3 := by
  have h1 := b.uses_steps_le (D - 2) i (by omega); have h2 := b.direct_steps_le (D - 2) i (by omega)
  rw [Nat.sub_add_cancel (by omega)] at h1 h2
  have h3 := e.isCheap_steps_le; have h4 := e.isValue_steps_le
  unfold_steps; dsimp only; simp only [Bool.cond_eq_ite]
  (repeat' split) <;> omega

/-- When a value goes in, it is used once, or it is cheap. So all its uses together cost no more than one use of a
    value, and a little for each node. -/
theorem IRExpr.uses_mul_moveCost_le {Γ Δ : List IRTy} {X A : IRTy} {e : IRExpr Γ X} {b : IRExpr Δ A} {i : Nat}
    (h : e.goesIn b i = true) (J : Nat) : b.uses i * (J * (e.moveCost - 3)) ≤ J * e.moveCost + b.uses i * J := by
  unfold goesIn at h; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (h | h) | h
  · rw [h, Nat.zero_mul]; exact Nat.zero_le _
  · have := e.moveCost_of_isCheap h
    refine Nat.le_trans (Nat.mul_le_mul_left _ ?_) (Nat.le_add_left _ _)
    exact Nat.le_trans (Nat.mul_le_mul_left J (show e.moveCost - 3 ≤ 1 by omega)) (Nat.le_of_eq (Nat.mul_one J))
  · rw [h.1, Nat.one_mul]
    exact Nat.le_trans (Nat.mul_le_mul_left J (Nat.sub_le _ _)) (Nat.le_add_right _ _)

theorem IRExpr.uses_le_nodes {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) : ∀ i, e.uses i ≤ e.nodes := by
  induction e <;> intro i <;> simp only [uses, nodes]
  case var => split <;> omega
  case succ ih | fst ih | snd ih | inl ih | inr ih => have := ih i; omega
  case lam ih => have := ih (i + 1); omega
  case natOp ha hb | pair ha hb | cons ha hb | app ha hb => have := ha i; have := hb i; omega
  case letIn ha hb => have := ha i; have := hb (i + 1); omega
  case ite ha hb hc => have := ha i; have := hb i; have := hc i; omega
  case sumCase ha hb hc => have := ha (i + 1); have := hb (i + 1); have := hc i; omega
  case natCase ha hb hc | natFoldStop ha hb hc => have := ha i; have := hb (i + 1); have := hc i; omega
  case natFold ha hb hc | listCase ha hb hc | listFoldStop ha hb hc =>
    have := ha i; have := hb (i + 2); have := hc i; omega
  case natFoldFun ha hb hc | listFold ha hb hc => have := ha i; have := hb (i + 3); have := hc i; omega
  case listFoldFun ha hb hc => have := ha i; have := hb (i + 4); have := hc i; omega
  all_goals omega

/-- What one look at a part costs, up to a factor: `N` nodes, and two times the depth. -/
def look (N D : Nat) : Nat := N * (D * D)

theorem look_facts {N D : Nat} (hN : 1 ≤ N) (hD : 2 ≤ D) :
    2 * (N * D) ≤ look N D ∧ 4 * N ≤ look N D ∧ 2 * D ≤ look N D ∧ 4 ≤ look N D ∧ D * (N * D) = look N D := by
  have h1 : 2 * (N * D) ≤ look N D := by
    unfold look; rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left N (Nat.mul_le_mul_right D hD)
  have h2 : N * 2 ≤ N * D := Nat.mul_le_mul_left N hD
  have h3 : 1 * D ≤ N * D := Nat.mul_le_mul_right D hN
  exact ⟨h1, by omega, by omega, by omega, by unfold look; rw [Nat.mul_left_comm]⟩

theorem IRExpr.moveCost_mul_le {N D : Nat} (hN : 1 ≤ N) (hD : 2 ≤ D) {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A)
    (h : e.nodes ≤ N) (hd : e.depth + 2 ≤ D) : D * e.moveCost ≤ 2 * look N D := by
  have ⟨_, _, h3, _, h5⟩ := look_facts hN hD
  have h1 : e.nodes * (e.depth + 1) ≤ N * D := Nat.mul_le_mul h (by omega)
  have h2 := Nat.mul_le_mul_left D h1
  unfold moveCost; rw [Nat.mul_add]; omega

theorem IRSub.one_costs {Γ : List IRTy} {X : IRTy} (e : IRExpr Γ X) :
    CostsAt (e.moveCost - 3) 0 0 0 1 (IRSub.one e) (fun m => IRSub.one.steps e m) := by
  intro B m
  cases m with
  | here => exact ⟨show e.moveCost ≤ 3 + 1 * (e.moveCost - 3) + 1 * 0 by omega,
      show 1 ≤ 1 * (3 + 1 * (e.moveCost - 3) + 1 * 0) by omega⟩
  | there m => exact ⟨show 3 ≤ 3 + 0 * (e.moveCost - 3) + 0 * 0 by omega,
      show 1 ≤ 1 * (3 + 0 * (e.moveCost - 3) + 0 * 0) by omega⟩

theorem IRSub.two_costs {Γ : List IRTy} {X Y : IRTy} (a : IRExpr Γ Y) (e : IRExpr Γ X) :
    CostsAt (a.moveCost - 3) (e.moveCost - 3) 0 1 1 (IRSub.two a e) (fun m => IRSub.two.steps a e m) := by
  intro B m
  cases m with
  | here => exact ⟨show a.moveCost ≤ 3 + 1 * (a.moveCost - 3) + 0 * (e.moveCost - 3) by omega,
      show 1 ≤ 1 * (3 + 1 * (a.moveCost - 3) + 0 * (e.moveCost - 3)) by omega⟩
  | there m => cases m with
    | here => exact ⟨show e.moveCost ≤ 3 + 0 * (a.moveCost - 3) + 1 * (e.moveCost - 3) by omega,
        show 1 ≤ 1 * (3 + 0 * (a.moveCost - 3) + 1 * (e.moveCost - 3)) by omega⟩
    | there m => exact ⟨show 3 ≤ 3 + 0 * (a.moveCost - 3) + 0 * (e.moveCost - 3) by omega,
        show 1 ≤ 1 * (3 + 0 * (a.moveCost - 3) + 0 * (e.moveCost - 3)) by omega⟩

section
variable {N D : Nat} (hN : 1 ≤ N) (hD : 2 ≤ D)
include hN hD

theorem IRExpr.goesIn_look_le {Γ Δ : List IRTy} {X A : IRTy} (e : IRExpr Γ X) (b : IRExpr Δ A) (i : Nat)
    (he : e.nodes ≤ N) (hb : b.nodes ≤ N) (h : i + b.depth + 2 ≤ D) : goesIn.steps e b i ≤ 3 * look N D := by
  have := e.goesIn_steps_le D b i h; have := Nat.mul_le_mul_right D hb; have := look_facts hN hD
  omega

/-- A value that goes in, with all its uses. -/
theorem IRExpr.uses_look_le {Γ Δ : List IRTy} {X A : IRTy} {e : IRExpr Γ X} {b : IRExpr Δ A} {i : Nat}
    (h : e.goesIn b i = true) (he : e.nodes ≤ N) (hb : b.nodes ≤ N) (hd : e.depth + 2 ≤ D) :
    b.uses i * (D * (e.moveCost - 3)) ≤ 3 * look N D := by
  have h1 := uses_mul_moveCost_le h D; have h2 := e.moveCost_mul_le hN hD he hd
  have h3 := Nat.mul_le_mul_right D (Nat.le_trans (b.uses_le_nodes i) hb); have := look_facts hN hD
  omega

theorem IRExpr.letS_steps_le {Γ : List IRTy} {X A : IRTy} (e : IRExpr Γ X) (b : IRExpr (X :: Γ) A)
    (he : e.nodes ≤ N) (hb : b.nodes ≤ N) (hde : e.depth + 2 ≤ D) (hdb : b.depth + 2 ≤ D) :
    letS.steps e b ≤ 9 * look N D := by
  have h1 := goesIn_look_le hN hD e b 0 he hb (by omega); have h2 := look_facts hN hD
  unfold_steps
  split
  · rename_i h
    have h3 : subst.steps (IRSub.one e) (fun m => IRSub.one.steps e m) b ≤ _ :=
      b.subst_use_steps_le _ _ D (IRSub.one e) (IRSub.one_costs e) (by omega)
    have h4 := uses_look_le hN hD h he hb hde
    have h5 : b.nodes * (D * 3 + 2) ≤ N * (D * 3 + 2) := Nat.mul_le_mul_right _ hb
    have h6 : N * (D * 3 + 2) = 3 * (N * D) + 2 * N := by rw [Nat.mul_add, ← Nat.mul_assoc]; omega
    rw [Nat.mul_zero, Nat.mul_zero] at h3
    omega
  · omega

theorem IRExpr.appS_steps_le {Γ : List IRTy} {A B : IRTy} (f : IRExpr Γ (.arr A B)) (a : IRExpr Γ A)
    (hf : f.nodes ≤ N) (ha : a.nodes ≤ N) (hdf : f.depth + 2 ≤ D) (hda : a.depth + 2 ≤ D) :
    appS.steps f a ≤ 10 * look N D := by
  have h2 := look_facts hN hD
  have hl : lamBody?.steps f ≤ 1 := by unfold_steps; omega
  unfold_steps; split
  · rename_i b hb
    rw [lamBody?_some hb] at hf hdf; simp only [nodes, depth] at hf hdf
    have := letS_steps_le hN hD a b ha (by omega) hda (by omega)
    omega
  · omega

theorem IRExpr.app2S_steps_le {Γ : List IRTy} {A B C : IRTy} (f : IRExpr Γ (.arr A (.arr B C))) (e : IRExpr Γ A)
    (a : IRExpr Γ B) (hf : f.nodes ≤ N) (he : e.nodes ≤ N) (ha : a.nodes ≤ N) (hdf : f.depth + 2 ≤ D)
    (hde : e.depth + 2 ≤ D) (hda : a.depth + 2 ≤ D)
    (hg : ∀ g, f = .lam g → (letS e g).nodes ≤ N ∧ (letS e g).depth + 2 ≤ D) :
    app2S.steps f e a ≤ 28 * look N D := by
  have h2 := look_facts hN hD
  have hl : ∀ {Γ : List IRTy} {A B : IRTy} (f : IRExpr Γ (.arr A B)), lamBody?.steps f ≤ 1 := fun f => by
    unfold_steps; omega
  have := hl f
  unfold_steps; split
  · rename_i g hg'
    have hG := hg g (lamBody?_some hg'); have := hl g
    rw [lamBody?_some hg'] at hf hdf; simp only [nodes, depth] at hf hdf
    have h3 := letS_steps_le hN hD e g he (by omega) hde (by omega)
    have h4 := appS_steps_le hN hD (letS e g) a hG.1 ha hG.2 hda
    split
    · rename_i b hb
      rw [lamBody?_some hb] at hf hdf; simp only [nodes, depth] at hf hdf
      have h5 := goesIn_look_le hN hD a b 0 ha (by omega) (by omega)
      have h6 := goesIn_look_le hN hD e b 1 he (by omega) (by omega)
      simp only [Bool.cond_eq_ite]
      by_cases h : (a.goesIn b 0 && e.goesIn b 1) = true
      · rw [ite_eq_left h]; rw [Bool.and_eq_true] at h
        have h7 : subst.steps (IRSub.two a e) (fun m => IRSub.two.steps a e m) b ≤ _ :=
          b.subst_use_steps_le _ _ D (IRSub.two a e) (IRSub.two_costs a e) (by omega)
        have h8 := uses_look_le hN hD h.1 ha (by omega) hda
        have h9 := uses_look_le hN hD h.2 he (by omega) hde
        have h10 : b.nodes * (D * 3 + 2) ≤ N * (D * 3 + 2) := Nat.mul_le_mul_right _ (by omega)
        have h11 : N * (D * 3 + 2) = 3 * (N * D) + 2 * N := by rw [Nat.mul_add, ← Nat.mul_assoc]; omega
        split <;> omega
      · rw [ite_eq_right h]; split <;> omega
    · omega
  · omega
end

theorem IRPRen.drop0_steps_le {Γ : List IRTy} {X A : IRTy} (m : IRMem (X :: Γ) A) : IRPRen.drop0.steps m ≤ 1 := by
  cases m <;> exact Nat.le_refl 1

theorem IRPRen.drop01_steps_le {Γ : List IRTy} {X Y A : IRTy} (m : IRMem (X :: Y :: Γ) A) :
    IRPRen.drop01.steps m ≤ 1 := by
  cases m with
  | here => exact Nat.le_refl 1
  | there m => cases m <;> exact Nat.le_refl 1

theorem IRExpr.eta1_steps_le {Γ : List IRTy} {A B : IRTy} (b : IRExpr (A :: Γ) B) :
    eta1.steps b ≤ A.size + Γ.length + 5 := by
  unfold_steps; split
  · rename_i A' m a
    have h1 := A'.same_steps_le A; have h2 := a.isVar_steps_le 0; simp only [List.length] at h2
    split
    · unfold optMap.steps; use_bounds [IRPRen.drop0_steps_le]; (try dsimp only); (repeat' split) <;> omega
    · omega
  · omega

theorem IRExpr.eta2_steps_le {Γ : List IRTy} {A B C : IRTy} (b : IRExpr (B :: A :: Γ) C) :
    eta2.steps b ≤ A.size + B.size + 2 * Γ.length + 9 := by
  unfold_steps; split
  · rename_i B' A' m a b
    have h1 := A'.same_steps_le A; have h2 := B'.same_steps_le B
    have h3 := a.isVar_steps_le 1; have h4 := b.isVar_steps_le 0; simp only [List.length] at h3 h4
    split
    · unfold optMap.steps; use_bounds [IRPRen.drop01_steps_le]; simp only [Bool.cond_eq_ite]; (repeat' split) <;> omega
    · omega
  · omega

theorem IRExpr.eta_steps_le {Γ : List IRTy} {A B : IRTy} (b : IRExpr (A :: Γ) B) :
    eta.steps b ≤ A.size + B.size + 2 * Γ.length + 10 := by
  unfold_steps; split
  · use_bounds [eta2_steps_le]; simp only [IRTy.size]; omega
  · use_bounds [eta1_steps_le]; omega

theorem IRExpr.fstS_steps_le {Γ : List IRTy} {A B : IRTy} (p : IRExpr Γ (.pair A B)) : fstS.steps p ≤ p.nodes + 1 := by
  unfold_steps; split
  · use_bounds [isValue_steps_le]; simp only [nodes]; omega
  · omega

theorem IRExpr.sndS_steps_le {Γ : List IRTy} {A B : IRTy} (p : IRExpr Γ (.pair A B)) : sndS.steps p ≤ p.nodes + 1 := by
  unfold_steps; split
  · use_bounds [isValue_steps_le]; simp only [nodes]; omega
  · omega

theorem IRExpr.sumS_back_steps_le {Γ : List IRTy} {X Y : IRTy} (x : IRExpr (X :: Γ) Y) :
    sumS.back.steps x ≤ Γ.length + 4 := by
  unfold_steps; use_bounds [isVar_steps_le]; simp only [List.length] at *; omega

theorem IRExpr.sumS_same_steps_le {Γ : List IRTy} {X C : IRTy} (e : IRExpr (X :: Γ) C) (l : Bool) :
    sumS.same.steps e l ≤ Γ.length + 6 := by
  unfold_steps; split <;> use_bounds [sumS_back_steps_le] <;> (try simp only [Bool.cond_eq_ite]) <;> (repeat' split) <;> omega

theorem IRExpr.sumS_steps_le {Γ : List IRTy} {A B C : IRTy} (u : IRExpr (A :: Γ) C) (v : IRExpr (B :: Γ) C)
    (s : IRExpr Γ (.sum A B)) : sumS.steps u v s ≤ A.size + B.size + 2 * Γ.length + 14 := by
  unfold_steps; split
  · use_bounds [same_steps_le_left]
    split
    · use_bounds [sumS_same_steps_le]; (try simp only [Bool.cond_eq_ite]); (repeat' split) <;> omega
    · omega
  · omega

theorem IRExpr.natS_steps_le {Γ : List IRTy} {C : IRTy} (z : IRExpr Γ C) (s : IRExpr (.nat :: Γ) C)
    (n : IRExpr Γ .nat) : natS.steps z s n ≤ Γ.length + 6 := by
  have h1 : IRExpr.isNatBack.steps z s ≤ Γ.length + 3 := by
    unfold_steps; split
    · use_bounds [isVar_steps_le]; simp only [List.length] at *; omega
    · omega
  have h2 := same_steps_le_left .nat C; simp only [IRTy.size] at h2
  unfold_steps; split <;> omega

/-! ### The whole pass -/

private def IRExpr.SimpOk (n L K : Nat) {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) : Prop :=
  e.nodes ≤ n → Γ.length + e.depth ≤ L → simp.steps e ≤ e.nodes * K + e.typeSize

/-- `n` bounds the nodes of the program, and `L` the variables at each place. -/
theorem IRExpr.simp_steps_le_of (n L : Nat) {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) (hn : e.nodes ≤ n)
    (hL : Γ.length + e.depth ≤ L) :
    simp.steps e ≤ e.nodes * (28 * look (n * (n + 1)) (4 * n + 2) + 2 * L + 15) + e.typeSize := by
  have small : ∀ {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A), e.Within n →
      e.nodes ≤ n * (n + 1) ∧ e.depth + 2 ≤ 4 * n + 2 := fun e h => ⟨h.nodes, Nat.add_le_add_right h.depth 2⟩
  have part : ∀ {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A), e.nodes ≤ n → e.simp.Within n := fun e h => by
    have := e.runs_simp_le; have := e.simp_weight_le; exact ⟨by omega, by omega⟩
  have hn1 : 1 ≤ n := Nat.le_trans e.nodes_pos hn
  have hN : 1 ≤ n * (n + 1) := Nat.mul_pos hn1 (Nat.succ_pos _)
  have hD : 2 ≤ 4 * n + 2 := Nat.le_add_left 2 _
  have hl := look_facts hN hD
  generalize hW : look (n * (n + 1)) (4 * n + 2) = W at hl
  generalize hK : 28 * W + 2 * L + 15 = K
  have key : e.SimpOk n L K ∧ e.ForParts (SimpOk n L K) := by
    clear hn hL
    induction e
    case app f u hf hu =>
      refine ⟨fun hn hL => ?_, hf.1, hu.1⟩
      simp only [nodes, depth] at hn hL
      have hu1 := hu.1 (by omega) (by omega)
      have hu2 := small _ (part u (by omega))
      have hf1 := hf.1 (by omega) (by omega); have hf2 := small _ (part f (by omega))
      cases f with
      | app g e =>
          simp only [nodes, depth] at hn hL
          have hg1 := hf.2.1 (by omega) (by omega); have he1 := hf.2.2 (by omega) (by omega)
          have hg2 := small _ (part g (by omega)); have he2 := small _ (part e (by omega))
          have h := app2S_steps_le hN hD g.simp e.simp u.simp hg2.1 he2.1 hu2.1 hg2.2 he2.2 hu2.2 fun b hb => by
            refine small _ ?_
            have h1 := weight_letS_le e.simp b; have h2 := runs_letS_le e.simp b
            have h3 := g.simp_weight_le; have h4 := e.simp_weight_le
            have h5 := g.runs_simp_le; have h6 := e.runs_simp_le
            rw [hb] at h3 h5; simp only [weight, runs] at h3 h5
            exact ⟨by omega, by omega⟩
          simp only [nodes, typeSize, Nat.add_mul, Nat.one_mul]; unfold_steps; omega
      | _ =>
          have h := appS_steps_le hN hD _ u.simp hf2.1 hu2.1 hf2.2 hu2.2
          simp only [nodes, typeSize, Nat.add_mul, Nat.one_mul] at hf1 ⊢; unfold_steps; omega
    all_goals (refine ⟨fun hn hL => ?_, trivial⟩; simp only [nodes, depth] at hn hL
               simp only [nodes, typeSize, Nat.add_mul, Nat.one_mul]; unfold_steps)
    case succ ih | inl ih | inr ih => have := ih.1 (by omega) (by omega); omega
    case fst p ih =>
      have := ih.1 (by omega) (by omega); have := p.simp.fstS_steps_le; have := small _ (part p (by omega)); omega
    case snd p ih =>
      have := ih.1 (by omega) (by omega); have := p.simp.sndS_steps_le; have := small _ (part p (by omega)); omega
    case lam b ih =>
      have := ih.1 (by omega) (by simp only [List.length_cons]; omega); have := b.simp.eta_steps_le; omega
    case letIn e b he hb =>
      have := he.1 (by omega) (by omega); have := hb.1 (by omega) (by simp only [List.length_cons]; omega)
      have h1 := small _ (part e (by omega)); have h2 := small _ (part b (by omega))
      have := letS_steps_le hN hD e.simp b.simp h1.1 h2.1 h1.2 h2.2; omega
    case natOp ha hb | pair ha hb | cons ha hb =>
      have := ha.1 (by omega) (by omega); have := hb.1 (by omega) (by omega); omega
    case ite ha hb hc =>
      have := ha.1 (by omega) (by omega); have := hb.1 (by omega) (by omega); have := hc.1 (by omega) (by omega); omega
    case natCase z s n ha hb hc =>
      have := ha.1 (by omega) (by omega); have := hb.1 (by omega) (by simp only [List.length_cons]; omega)
      have := hc.1 (by omega) (by omega); have := natS_steps_le z.simp s.simp n.simp; omega
    case sumCase u v s ha hb hc =>
      have := ha.1 (by omega) (by simp only [List.length_cons]; omega)
      have := hb.1 (by omega) (by simp only [List.length_cons]; omega)
      have := hc.1 (by omega) (by omega); have := sumS_steps_le u.simp v.simp s.simp; omega
    case natFold ha hb hc | natFoldFun ha hb hc | natFoldStop ha hb hc | listCase ha hb hc | listFold ha hb hc
       | listFoldFun ha hb hc | listFoldStop ha hb hc =>
      have := ha.1 (by omega) (by omega); have := hb.1 (by omega) (by simp only [List.length_cons]; omega)
      have := hc.1 (by omega) (by omega); omega
    all_goals omega
  subst hK
  exact key.1 hn hL

/-- With `n` for the size of the program, the simplifier takes on the order of `n ^ 5` steps at most, and it looks at each
    type once. It is that many because a run of `succ` can be copied, so that the parts could have `n ^ 2` nodes, and
    because a value is renamed at each binder above its place. Programs have few of either. -/
theorem IRExpr.simp_steps_le {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) :
    simp.steps e ≤ e.nodes * (28 * (e.nodes * (e.nodes + 1) * ((4 * e.nodes + 2) * (4 * e.nodes + 2))) +
      2 * (Γ.length + e.depth) + 15) + e.typeSize :=
  e.simp_steps_le_of e.nodes _ (Nat.le_refl _) (Nat.le_refl _)

end Feijoa.Extract
