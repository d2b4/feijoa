import Feijoa.Cost.Loops
import Feijoa.Cost.LoopSteps
import Feijoa.Extract.CoreIR.SimpFastSound

/-!
# How long the simplifier takes (`Feijoa.Cost.SimpSteps`, ADR-35, ADR-40)

`IRExpr.simpU` walks the program once and hands the uses of the variables up. Where a value goes in, it also walks the part that
the value goes into. The parts stay small (`IRExpr.simp_nodes_le`), so each such walk is short, and `IRExpr.simpU_steps_le` bounds
all of them together.
-/

namespace Feijoa.Extract

count_steps IRSub.one IRSub.two IRExpr.isNext IRExpr.isLam IRExpr.goesIn IRExpr.letS IRPRen.drop0 IRPRen.drop01 IRExpr.eta1 IRExpr.eta2
  IRExpr.eta IRExpr.lamBody? IRExpr.sumS.back IRExpr.sumS.same IRExpr.isNatBack
  Use.join Uses.get Uses.join Uses.tail Uses.inside IRMem.use IRExpr.allUses IRUsed.body IRUsed.lam IRExpr.used IRExpr.goesTo
  IRUsed.letU IRUsed.etaU IRUsed.fstU IRUsed.sndU IRUsed.appU IRUsed.app2U IRUsed.sumU.split IRUsed.sumU IRUsed.natU.split
  IRUsed.natU IRUsed.succU IRExpr.simpU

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

theorem IRExpr.depth_le_nodes {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) : e.depth ≤ 4 * e.nodes := by
  induction e <;> simp only [depth, nodes] <;> omega

/-- At most `n` nodes, with the copies of `succ` that the program can still get. -/
def IRExpr.Within (n : Nat) {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) : Prop := e.grown succRoom ≤ n

theorem IRExpr.Within.nodes {n : Nat} {Γ : List IRTy} {A : IRTy} {e : IRExpr Γ A} (h : e.Within n) : e.nodes ≤ n :=
  Nat.le_trans (e.nodes_le_grown _) h

theorem IRExpr.Within.depth {n : Nat} {Γ : List IRTy} {A : IRTy} {e : IRExpr Γ A} (h : e.Within n) :
    e.depth ≤ 4 * n := Nat.le_trans e.depth_le_nodes (Nat.mul_le_mul_left 4 h.nodes)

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

theorem IRExpr.isLam_steps_le {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) : isLam.steps e ≤ 1 := by
  unfold_steps; omega

theorem IRExpr.isNext_steps_le {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) : isNext.steps e ≤ 2 := by
  unfold_steps; split <;> use_bounds [isAtom_steps_le] <;> omega

theorem IRExpr.moveCost_of_isAtom {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) (h : e.isAtom = true) :
    e.moveCost = 3 := by cases e <;> first | rfl | cases h

theorem IRExpr.moveCost_of_isNext {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) (h : e.isNext = true) :
    e.moveCost = 4 := by
  cases e <;> first | cases h; done | skip
  rename_i a; cases a <;> first | rfl | cases h

theorem IRExpr.goesIn_steps_le (D : Nat) {Γ Δ : List IRTy} {X A : IRTy} (e : IRExpr Γ X) (b : IRExpr Δ A) (i : Nat)
    (h : i + b.depth + 2 ≤ D) : goesIn.steps e b i ≤ 3 * (b.nodes * D) + e.nodes + 4 := by
  have h1 := b.uses_steps_le (D - 2) i (by omega); have h2 := b.direct_steps_le (D - 2) i (by omega)
  have h3 := b.hasRoom_steps_le (D - 2) i succRoom (by omega)
  rw [Nat.sub_add_cancel (by omega)] at h1 h2 h3
  have h4 := e.isNext_steps_le; have h5 := e.isLam_steps_le; have h0 := e.nodes_pos; have h6 := e.isAtom_steps_le
  unfold_steps; dsimp only; simp only [Bool.cond_eq_ite]
  (repeat' split) <;> omega

/-- When a value goes in, it is used once, or it is an atom or the number after one. So all its uses together cost no more
    than one use of a value, and a little for each node. -/
theorem IRExpr.uses_mul_moveCost_le {Γ Δ : List IRTy} {X A : IRTy} {e : IRExpr Γ X} {b : IRExpr Δ A} {i : Nat}
    (h : e.goesIn b i = true) (J : Nat) : b.uses i * (J * (e.moveCost - 3)) ≤ J * e.moveCost + b.uses i * J := by
  have small : e.moveCost ≤ 4 → b.uses i * (J * (e.moveCost - 3)) ≤ J * e.moveCost + b.uses i * J := fun h => by
    refine Nat.le_trans (Nat.mul_le_mul_left _ ?_) (Nat.le_add_left _ _)
    exact Nat.le_trans (Nat.mul_le_mul_left J (show e.moveCost - 3 ≤ 1 by omega)) (Nat.le_of_eq (Nat.mul_one J))
  unfold goesIn at h; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ((h | h) | h) | h
  · rw [h, Nat.zero_mul]; exact Nat.zero_le _
  · exact small (by rw [e.moveCost_of_isAtom h]; decide)
  · rw [h.1, Nat.one_mul]
    exact Nat.le_trans (Nat.mul_le_mul_left J (Nat.sub_le _ _)) (Nat.le_add_right _ _)
  · exact small (Nat.le_of_eq (e.moveCost_of_isNext h.1))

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
    (he : e.nodes ≤ N) (hb : b.nodes ≤ N) (h : i + b.depth + 2 ≤ D) : goesIn.steps e b i ≤ 4 * look N D := by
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
    letS.steps e b ≤ 10 * look N D := by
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

theorem IRExpr.sumS_back_steps_le {Γ : List IRTy} {X Y : IRTy} (x : IRExpr (X :: Γ) Y) :
    sumS.back.steps x ≤ Γ.length + 4 := by
  unfold_steps; use_bounds [isVar_steps_le]; simp only [List.length] at *; omega

theorem IRExpr.sumS_same_steps_le {Γ : List IRTy} {X C : IRTy} (e : IRExpr (X :: Γ) C) (l : Bool) :
    sumS.same.steps e l ≤ Γ.length + 6 := by
  unfold_steps; split <;> use_bounds [sumS_back_steps_le] <;> (try simp only [Bool.cond_eq_ite]) <;> (repeat' split) <;> omega

theorem IRExpr.isNatBack_steps_le {Γ : List IRTy} {C : IRTy} (z : IRExpr Γ C) (s : IRExpr (.nat :: Γ) C) :
    isNatBack.steps z s ≤ Γ.length + 3 := by
  unfold_steps; split
  · use_bounds [isVar_steps_le]; simp only [List.length] at *; omega
  · omega

/-! ### The uses of the variables -/

theorem Uses.get_steps_le : ∀ (us : Uses) (i : Nat), get.steps us i ≤ i + 1
  | [], _ | _ :: _, 0 => by unfold_steps; omega
  | _ :: us, i + 1 => by have := get_steps_le us i; unfold_steps; omega

theorem Uses.tail_steps_le (us : Uses) : tail.steps us ≤ 1 := by unfold_steps; omega

theorem Uses.join_steps_le : ∀ (us vs : Uses), join.steps us vs ≤ 2 * us.length + 1
  | [], _ | _ :: _, [] => by unfold_steps; omega
  | u :: us, v :: vs => by
      have := join_steps_le us vs; have : Use.join.steps u v ≤ 1 := by unfold_steps; omega
      unfold_steps; simp only [List.length_cons]; omega

theorem Uses.inside_steps_le : ∀ us : Uses, inside.steps us ≤ us.length + 1
  | [] => by unfold_steps; omega
  | _ :: us => by have := inside_steps_le us; unfold_steps; simp only [List.length_cons]; omega

theorem Uses.length_join {n : Nat} : ∀ {us vs : Uses}, us.length ≤ n → vs.length ≤ n → (us.join vs).length ≤ n
  | [], _, _, h => h
  | _ :: _, [], h, _ => h
  | _ :: us, _ :: vs, h, h' => by
      simp only [List.length_cons] at h h'
      have := length_join (n := n - 1) (us := us) (vs := vs) (by omega) (by omega)
      simp only [join, List.length_cons]; omega

theorem Uses.length_tail {n : Nat} : ∀ {us : Uses}, us.length ≤ n + 1 → us.tail.length ≤ n
  | [], _ => Nat.zero_le _
  | _ :: _, h => Nat.le_of_succ_le_succ h

theorem Uses.length_inside : ∀ us : Uses, us.inside.length = us.length
  | [] => rfl
  | _ :: us => congrArg Nat.succ (length_inside us)

theorem IRMem.length_use (s : Bool) {Γ : List IRTy} {A : IRTy} (m : IRMem Γ A) : (m.use s).length ≤ Γ.length := by
  induction m with
  | here => exact Nat.succ_le_succ (Nat.zero_le _)
  | there m ih => exact Nat.succ_le_succ ih

theorem IRMem.use_steps_le (s : Bool) {Γ : List IRTy} {A : IRTy} (m : IRMem Γ A) : use.steps s m ≤ Γ.length := by
  induction m with
  | here => unfold_steps; simp only [List.length_cons]; omega
  | there m ih => unfold_steps; simp only [List.length_cons]; omega

theorem IRExpr.length_allUses {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) : e.allUses.length ≤ Γ.length := by
  induction e
  case var m => exact m.length_use _
  case succ e ih => cases e <;> first | exact IRMem.length_use .. | exact ih
  all_goals
    simp only [allUses]
    repeat' first
      | assumption
      | exact Nat.zero_le _
      | apply Uses.length_join
      | (rw [Uses.length_inside])
      | apply Uses.length_tail

theorem Uses.join_at_le {n : Nat} {us : Uses} (vs : Uses) (h : us.length ≤ n) : join.steps us vs ≤ 2 * n + 1 := by
  have := join_steps_le us vs; omega
theorem Uses.inside_at_le {n : Nat} {us : Uses} (h : us.length ≤ n) : inside.steps us ≤ n + 1 := by
  have := inside_steps_le us; omega

/-- That a list of uses, put together from those of parts, has at most `L` entries. -/
macro "uses_length" : tactic => `(tactic| with_reducible repeat' first
  | apply Uses.length_join
  | rw [Uses.length_inside]
  | (refine Uses.length_tail (Nat.le_succ_of_le ?_))
  | exact Nat.le_trans (IRExpr.length_allUses _) (by first | omega | (simp only [List.length_cons]; omega)))

/-- The walk looks at each node once, and puts lists of uses together that have at most one entry for each variable. -/
theorem IRExpr.allUses_steps_le (L : Nat) {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) (h : Γ.length + e.depth ≤ L) :
    allUses.steps e ≤ e.nodes * (5 * L + 20) := by
  have join : ∀ (us vs : Uses), us.length ≤ L → Uses.join.steps us vs ≤ 2 * L + 1 := fun us vs h => us.join_at_le vs h
  have inside : ∀ (us : Uses), us.length ≤ L → Uses.inside.steps us ≤ L + 1 := fun us h => us.inside_at_le h
  induction e <;> simp only [depth] at h
  case var m => have := m.use_steps_le false; simp only [nodes]; unfold_steps; omega
  case succ e ih =>
    have := ih h
    cases e
    case var m => have := m.use_steps_le true; simp only [nodes]; unfold_steps; omega
    all_goals (simp only [nodes, Nat.add_mul, Nat.one_mul] at *; rw [allUses.steps] <;> first | omega | (intro _ h; cases h))
  all_goals
    simp only [nodes, Nat.add_mul, Nat.one_mul]; unfold_steps
    use_bounds [join, inside, Uses.tail_steps_le] using
      first | (uses_length; done) | omega | (simp only [List.length_cons]; omega)
    omega

theorem IRExpr.used_steps_le (L : Nat) {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) (h : Γ.length + e.depth ≤ L) :
    used.steps e ≤ e.nodes * (5 * L + 20) + 1 := by
  induction e
  case lam b ih =>
    simp only [depth] at h
    have := ih (by simp only [List.length_cons]; omega)
    have h1 := b.length_allUses; simp only [List.length_cons] at h1
    have h2 := b.allUses.tail_steps_le; have h3 := Uses.length_tail h1; have h4 := b.allUses.tail.inside_steps_le
    have h5 : IRUsed.lam.steps b.used ≤ L + 3 := by
      unfold_steps; rw [(IRUsed.used_expr b).2]; omega
    simp only [nodes, Nat.add_mul, Nat.one_mul]; unfold_steps; omega
  all_goals
    have := allUses_steps_le L _ h
    unfold_steps; omega

theorem IRExpr.goesTo_steps_le {Γ : List IRTy} {X : IRTy} (e : IRExpr Γ X) (u : Use) : goesTo.steps e u ≤ e.nodes + 5 := by
  have h4 := e.isNext_steps_le; have h5 := e.isLam_steps_le; have h0 := e.nodes_pos; have h6 := e.isAtom_steps_le
  unfold_steps; simp only [Bool.cond_eq_ite]
  (repeat' split) <;> omega

/-! ### Each combinator of `simpU` -/

/-- At most `N` nodes, and the depth is at least two below `D`. -/
def IRExpr.Small (N D : Nat) {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) : Prop := e.nodes ≤ N ∧ e.depth + 2 ≤ D

namespace IRUsed
open IRExpr

variable {N D L : Nat} (hN : 1 ≤ N) (hD : 2 ≤ D)

theorem used_small_le {Γ : List IRTy} {A : IRTy} {e : IRExpr Γ A} (he : e.Small N D) (hL : Γ.length + D ≤ L) :
    used.steps e ≤ N * (5 * L + 20) + 1 :=
  Nat.le_trans (e.used_steps_le L (by have := he.2; omega)) (Nat.add_le_add_right (Nat.mul_le_mul_right _ he.1) 1)

theorem join_used_le {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) (vs : Uses) (hL : Γ.length + D ≤ L) :
    Uses.join.steps e.used.uses vs ≤ 2 * L + 1 := by
  rw [(used_expr e).2]; exact Uses.join_at_le vs (by have := e.length_allUses; omega)

theorem body_steps_le {Γ : List IRTy} {A X B : IRTy} (f : IRUsed Γ A) (b : IRExpr (X :: Γ) B) : body.steps f b ≤ 1 := by
  unfold_steps; omega

theorem lamBody?_steps_le {Γ : List IRTy} {A B : IRTy} (f : IRExpr Γ (.arr A B)) : lamBody?.steps f ≤ 1 := by
  unfold_steps; omega

section
include hN hD

theorem letU_steps_le {Γ : List IRTy} {X A : IRTy} {e : IRExpr Γ X} {b : IRExpr (X :: Γ) A} (he : e.Small N D)
    (hb : b.Small N D) (hr : (letS e b).Small N D) (hL : Γ.length + D ≤ L) :
    letU.steps e.used b.used ≤ 11 * look N D + 2 * (N * (5 * L + 20)) := by
  have h1 := letS_steps_le hN hD e b he.1 hb.1 he.2 hb.2; have h2 := look_facts hN hD
  have h3 := used_small_le hr hL; have h4 := e.goesTo_steps_le (b.allUses.get 0); have h5 := b.allUses.get_steps_le 0
  have h6 := b.allUses.tail_steps_le; have h7 := join_used_le e b.allUses.tail hL; have h8 := he.1
  have h9 : 1 * (5 * L + 20) ≤ N * (5 * L + 20) := Nat.mul_le_mul_right _ hN
  rw [letS.steps] at h1; unfold letS at h3; unfold_steps
  rw [(used_expr b).2, (used_expr e).1, (used_expr b).1, goesTo_eq]
  split <;> rename_i h
  · rw [ite_eq_left h] at h1 h3; omega
  · omega

theorem appU_steps_le {Γ : List IRTy} {A B : IRTy} {f : IRExpr Γ (.arr A B)} {a : IRExpr Γ A} (hf : f.Small N D)
    (ha : a.Small N D) (hr : (appS f a).Small N D) (hL : Γ.length + D ≤ L) :
    appU.steps f.used a.used ≤ 12 * look N D + 2 * (N * (5 * L + 20)) := by
  have h2 := look_facts hN hD; have h3 := lamBody?_steps_le f
  have h9 : 1 * (5 * L + 20) ≤ N * (5 * L + 20) := Nat.mul_le_mul_right _ hN
  have h7 := join_used_le f a.allUses hL
  unfold appS at hr; unfold_steps; rw [(used_expr f).1]
  split <;> rename_i h
  · rename_i b
    rw [h] at hr; cases lamBody?_some h
    have := body_steps_le (IRExpr.lam b).used b
    have := letU_steps_le hN hD ha (b := b) ⟨Nat.le_of_succ_le hf.1, Nat.le_of_succ_le hf.2⟩ hr hL
    rw [body_used]; omega
  · rw [(used_expr a).2]; omega

theorem app2U_steps_le {Γ : List IRTy} {A B C : IRTy} {f : IRExpr Γ (.arr A (.arr B C))} {e : IRExpr Γ A} {a : IRExpr Γ B}
    (hf : f.Small N D) (he : e.Small N D) (ha : a.Small N D) (hg : ∀ g, f = .lam g → (letS e g).Small N D)
    (hr : (app2S f e a).Small N D) (hL : Γ.length + D ≤ L) :
    app2U.steps f.used e.used a.used ≤ 32 * look N D + 5 * (N * (5 * L + 20)) := by
  have h2 := look_facts hN hD; have h3 := lamBody?_steps_le f
  have h9 : 1 * (5 * L + 20) ≤ N * (5 * L + 20) := Nat.mul_le_mul_right _ hN
  unfold app2S at hr; unfold_steps; rw [(used_expr f).1]
  split <;> rename_i h
  · rename_i g
    rw [h] at hr; cases lamBody?_some h
    have hG := hg g rfl; have hg' : g.Small N D := ⟨Nat.le_of_succ_le hf.1, Nat.le_of_succ_le hf.2⟩
    have b1 := body_steps_le (IRExpr.lam g).used g; have b2 := lamBody?_steps_le g
    have l1 := letU_steps_le hN hD he hg' hG hL
    have l2 : (appS (letS e g) a).Small N D → _ := fun hr => appU_steps_le hN hD hG ha hr hL
    rw [body_used, letU_used]; dsimp only at hr
    split <;> rename_i h
    · rename_i b
      rw [h] at hr; cases lamBody?_some h
      have hb : b.Small N D := ⟨Nat.le_of_succ_le hg'.1, Nat.le_of_succ_le hg'.2⟩
      have hdb : b.depth + 3 ≤ D := hg'.2
      have b3 := body_steps_le (IRExpr.lam b).used b
      have g0 := b.allUses.get_steps_le 0; have g1 := b.allUses.get_steps_le 1
      have t0 := a.goesTo_steps_le (b.allUses.get 0); have t1 := e.goesTo_steps_le (b.allUses.get 1)
      have := ha.1; have := he.1
      rw [body_used, (used_expr b).2, (used_expr a).1, (used_expr e).1]
      dsimp only at hr ⊢; rw [goesTo_eq, goesTo_eq]; simp only [Bool.cond_eq_ite]
      by_cases h : (a.goesIn b 0 && e.goesIn b 1) = true
      · rw [ite_eq_left h] at hr ⊢; rw [Bool.and_eq_true] at h
        have h7 : subst.steps (IRSub.two a e) (fun m => IRSub.two.steps a e m) b ≤ _ :=
          b.subst_use_steps_le _ _ D (IRSub.two a e) (IRSub.two_costs a e) (by omega)
        have h8 := uses_look_le hN hD h.1 ha.1 hb.1 ha.2
        have h9 := uses_look_le hN hD h.2 he.1 hb.1 he.2
        have h10 : b.nodes * (D * 3 + 2) ≤ N * (D * 3 + 2) := Nat.mul_le_mul_right _ hb.1
        have h11 : N * (D * 3 + 2) = 3 * (N * D) + 2 * N := by rw [Nat.mul_add, ← Nat.mul_assoc]; omega
        have h12 := used_small_le hr hL
        split <;> omega
      · rw [ite_eq_right h] at hr ⊢; have := l2 hr; split <;> omega
    · rw [h] at hr; have := l2 hr; omega
  · have j1 := join_used_le f e.used.uses hL
    have j2 : Uses.join.steps (f.used.uses.join e.used.uses) a.used.uses ≤ 2 * L + 1 := by
      rw [(used_expr f).2, (used_expr e).2]
      exact Uses.join_at_le _ (Uses.length_join (by have := f.length_allUses; omega) (by have := e.length_allUses; omega))
    omega
end

section
include hN

theorem etaU_steps_le {Γ : List IRTy} {A B : IRTy} (b : IRExpr (A :: Γ) B) (hL : Γ.length + D ≤ L) (hD : 2 ≤ D) :
    etaU.steps b.used ≤ A.size + B.size + 2 * (N * (5 * L + 20)) := by
  have h1 := b.eta_steps_le
  have h9 : 1 * (5 * L + 20) ≤ N * (5 * L + 20) := Nat.mul_le_mul_right _ hN
  unfold_steps; rw [(used_expr b).1]
  split
  · have h1 := b.length_allUses; simp only [List.length_cons] at h1
    have h2 := b.allUses.tail_steps_le; have h3 := Uses.length_tail h1; have h4 := b.allUses.tail.inside_steps_le
    have h5 : IRUsed.lam.steps b.used ≤ L + 3 := by
      unfold_steps; rw [(used_expr b).2]; omega
    omega
  · rename_i r hr
    rcases eta_eq b with h | ⟨m, h⟩
    · exact absurd h (hr b)
    · rw [h]; have := (IRExpr.var m).used_steps_le L (by simp only [depth]; omega); simp only [nodes] at this; omega

theorem fstU_steps_le {Γ : List IRTy} {A B : IRTy} {p : IRExpr Γ (.pair A B)} (hp : p.Small N D) (hL : Γ.length + D ≤ L) :
    fstU.steps p.used ≤ 2 * (N * (5 * L + 20)) := by
  have h9 : 1 * (5 * L + 20) ≤ N * (5 * L + 20) := Nat.mul_le_mul_right _ hN
  have h8 : N * 20 ≤ N * (5 * L + 20) := Nat.mul_le_mul_left _ (by omega)
  have := hp.1
  unfold_steps; rw [(used_expr p).1]; split
  · rename_i a b
    have h1 := b.isValue_steps_le; simp only [nodes] at *
    have h3 := hp.2; simp only [depth] at h3
    have h2 : used.steps a ≤ _ := used_small_le (N := N) ⟨(by omega : a.nodes ≤ N), (by omega : a.depth + 2 ≤ D)⟩ hL
    split <;> omega
  · omega

theorem sndU_steps_le {Γ : List IRTy} {A B : IRTy} {p : IRExpr Γ (.pair A B)} (hp : p.Small N D) (hL : Γ.length + D ≤ L) :
    sndU.steps p.used ≤ 2 * (N * (5 * L + 20)) := by
  have h9 : 1 * (5 * L + 20) ≤ N * (5 * L + 20) := Nat.mul_le_mul_right _ hN
  have h8 : N * 20 ≤ N * (5 * L + 20) := Nat.mul_le_mul_left _ (by omega)
  have := hp.1
  unfold_steps; rw [(used_expr p).1]; split
  · rename_i a b
    have h1 := a.isValue_steps_le; simp only [nodes] at *
    have h3 := hp.2; simp only [depth] at h3
    have h2 : used.steps b ≤ _ := used_small_le (N := N) ⟨(by omega : b.nodes ≤ N), (by omega : b.depth + 2 ≤ D)⟩ hL
    split <;> omega
  · omega

theorem sumU_steps_le {Γ : List IRTy} {A B C : IRTy} (u : IRExpr (A :: Γ) C) (v : IRExpr (B :: Γ) C)
    (s : IRExpr Γ (.sum A B)) (hL : Γ.length + D ≤ L) (hD : 2 ≤ D) :
    sumU.steps u.used v.used s.used ≤ A.size + B.size + 3 * (N * (5 * L + 20)) := by
  have h9 : 1 * (5 * L + 20) ≤ N * (5 * L + 20) := Nat.mul_le_mul_right _ hN
  have hu := u.length_allUses; have hv := v.length_allUses; have hs := s.length_allUses
  simp only [List.length_cons] at hu hv
  have h1 : sumU.split.steps u.used v.used s.used ≤ 5 * L + 10 := by
    unfold_steps; rw [(used_expr u).2, (used_expr v).2, (used_expr s).2]
    have j1 := u.allUses.join_steps_le v.allUses; have j2 := (u.allUses.join v.allUses).tail_steps_le
    have j3 := Uses.length_tail (Uses.length_join hu hv)
    have j4 := (u.allUses.join v.allUses).tail.inside_steps_le
    have j5 := s.allUses.join_steps_le (u.allUses.join v.allUses).tail.inside
    omega
  unfold_steps; split
  · use_bounds [same_steps_le_left]
    split
    · rw [(used_expr u).1, (used_expr v).1] at *
      use_bounds [sumS_same_steps_le]; (try simp only [Bool.cond_eq_ite]); (repeat' split) <;> omega
    · omega
  · omega

theorem natU_steps_le {Γ : List IRTy} {C : IRTy} (z : IRExpr Γ C) (s : IRExpr (.nat :: Γ) C) (n : IRExpr Γ .nat)
    (hL : Γ.length + D ≤ L) (hD : 2 ≤ D) : natU.steps z.used s.used n.used ≤ 3 * (N * (5 * L + 20)) := by
  have h9 : 1 * (5 * L + 20) ≤ N * (5 * L + 20) := Nat.mul_le_mul_right _ hN
  have hz := z.length_allUses; have hs := s.length_allUses; have hn := n.length_allUses
  simp only [List.length_cons] at hs
  have h1 : natU.split.steps z.used s.used n.used ≤ 5 * L + 10 := by
    unfold_steps; rw [(used_expr z).2, (used_expr s).2, (used_expr n).2]
    have j1 := z.allUses.join_steps_le s.allUses.tail; have j2 := s.allUses.tail_steps_le
    have j3 := Uses.length_join hz (Uses.length_tail hs)
    have j4 := (z.allUses.join s.allUses.tail).inside_steps_le
    have j5 := n.allUses.join_steps_le (z.allUses.join s.allUses.tail).inside
    omega
  have h2 := same_steps_le_left .nat C; simp only [IRTy.size] at h2
  have h3 := z.isNatBack_steps_le s
  unfold_steps; rw [(used_expr z).1, (used_expr s).1]; (repeat' split) <;> omega

theorem succU_steps_le {Γ : List IRTy} (e : IRExpr Γ .nat) (hL : Γ.length + D ≤ L) :
    succU.steps e.used ≤ N * (5 * L + 20) := by
  have h9 : 1 * (5 * L + 20) ≤ N * (5 * L + 20) := Nat.mul_le_mul_right _ hN
  unfold_steps; split
  · use_bounds [IRMem.use_steps_le]; omega
  · omega
end

end IRUsed

/-! ### The whole pass -/

private def IRExpr.SimpOk (n L K : Nat) {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) : Prop :=
  e.nodes ≤ n → Γ.length + e.depth ≤ L → simpU.steps e ≤ e.nodes * K + e.typeSize

open IRUsed in
/-- `n` bounds the nodes of the program, and `L` the variables at each place. -/
theorem IRExpr.simpU_steps_le_of (n L : Nat) {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) (hn : e.nodes ≤ n)
    (hL : Γ.length + e.depth ≤ L) :
    simpU.steps e ≤ e.nodes * (32 * look (2 * n) (8 * n + 2) + 6 * (2 * n * (5 * (L + (8 * n + 2)) + 20))) + e.typeSize := by
  have small : ∀ {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A), e.Within (2 * n) → e.Small (2 * n) (8 * n + 2) :=
    fun e h => ⟨h.nodes, by have := h.depth; omega⟩
  have twice : ∀ {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A), e.simp.grown succRoom ≤ 2 * e.nodes := fun e =>
    Nat.le_trans (e.simp_grown_le _ (Nat.le_refl _)) (e.grown_le _ (Nat.le_refl _))
  have part : ∀ {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A), e.nodes ≤ n → e.simp.Small (2 * n) (8 * n + 2) := fun e h =>
    small _ (Nat.le_trans (twice e) (Nat.mul_le_mul_left 2 h))
  have hn1 : 1 ≤ n := Nat.le_trans e.nodes_pos hn
  have hN : 1 ≤ 2 * n := by omega
  have hD : 2 ≤ 8 * n + 2 := Nat.le_add_left 2 _
  have join : ∀ (us vs : Uses), us.length ≤ L → Uses.join.steps us vs ≤ 2 * L + 1 := fun us vs h => us.join_at_le vs h
  have inside : ∀ (us : Uses), us.length ≤ L → Uses.inside.steps us ≤ L + 1 := fun us h => us.inside_at_le h
  have hV : 2 * (5 * (L + (8 * n + 2)) + 20) ≤ 2 * n * (5 * (L + (8 * n + 2)) + 20) := Nat.mul_le_mul_right _ (by omega)
  have hl := look_facts hN hD
  have key : e.SimpOk n L (32 * look (2 * n) (8 * n + 2) + 6 * (2 * n * (5 * (L + (8 * n + 2)) + 20))) ∧
      e.ForParts (SimpOk n L (32 * look (2 * n) (8 * n + 2) + 6 * (2 * n * (5 * (L + (8 * n + 2)) + 20)))) := by
    clear hn hL
    induction e
    case app f u hf hu =>
      refine ⟨fun hn hL => ?_, hf.1, hu.1⟩
      simp only [nodes, depth] at hn hL
      have hr := small _ (Nat.le_trans (twice (.app f u)) (Nat.mul_le_mul_left 2 (by simp only [nodes]; omega)))
      have hu1 := hu.1 (by omega) (by omega); have hu2 := part u (by omega)
      have hf1 := hf.1 (by omega) (by omega); have hf2 := part f (by omega)
      cases f with
      | app g e =>
          simp only [nodes, depth] at hn hL
          have hg1 := hf.2.1 (by omega) (by omega); have he1 := hf.2.2 (by omega) (by omega)
          have h := app2U_steps_le hN hD (part g (by omega)) (part e (by omega)) hu2 (L := L + (8 * n + 2)) (fun b hb => by
            refine small _ (Nat.le_trans (grown_letS_le e.simp b) ?_)
            have h1 := twice g; have h2 := twice e; rw [hb] at h1; simp only [grown] at h1; omega) hr (by omega)
          simp only [nodes, typeSize, Nat.add_mul, Nat.one_mul]; unfold_steps; rw [simpU_eq, simpU_eq, simpU_eq]; omega
      | _ =>
          have h := appU_steps_le hN hD hf2 hu2 (L := L + (8 * n + 2)) hr (by omega)
          simp only [nodes, typeSize, Nat.add_mul, Nat.one_mul] at hf1 ⊢; unfold_steps; rw [simpU_eq, simpU_eq]; omega
    all_goals (refine ⟨fun hn hL => ?_, trivial⟩; simp only [nodes, depth] at hn hL
               simp only [nodes, typeSize, Nat.add_mul, Nat.one_mul]; unfold_steps; (try simp only [simpU_eq, used_expr]))
    case var m => have := m.use_steps_le false; omega
    case succ e ih =>
      have := ih.1 (by omega) (by omega); have := succU_steps_le hN e.simp (L := L + (8 * n + 2)) (D := 8 * n + 2) (by omega); omega
    case inl ih | inr ih => have := ih.1 (by omega) (by omega); omega
    case fst p ih =>
      have := ih.1 (by omega) (by omega); have := fstU_steps_le hN (part p (by omega)) (L := L + (8 * n + 2)) (by omega); omega
    case snd p ih =>
      have := ih.1 (by omega) (by omega); have := sndU_steps_le hN (part p (by omega)) (L := L + (8 * n + 2)) (by omega); omega
    case lam b ih =>
      have := ih.1 (by omega) (by simp only [List.length_cons]; omega)
      have := etaU_steps_le hN b.simp (L := L + (8 * n + 2)) (D := 8 * n + 2) (by omega) hD; omega
    case letIn e b he hb =>
      have := he.1 (by omega) (by omega); have := hb.1 (by omega) (by simp only [List.length_cons]; omega)
      have hr := small _ (Nat.le_trans (twice (.letIn e b)) (Nat.mul_le_mul_left 2 (by simp only [nodes]; omega)))
      have := letU_steps_le hN hD (part e (by omega)) (part b (by omega)) (L := L + (8 * n + 2)) hr (by omega); omega
    case natCase z s i ha hb hc =>
      have := ha.1 (by omega) (by omega); have := hb.1 (by omega) (by simp only [List.length_cons]; omega)
      have := hc.1 (by omega) (by omega)
      have := natU_steps_le hN z.simp s.simp i.simp (L := L + (8 * n + 2)) (D := 8 * n + 2) (by omega) hD; omega
    case sumCase u v s ha hb hc =>
      have := ha.1 (by omega) (by simp only [List.length_cons]; omega)
      have := hb.1 (by omega) (by simp only [List.length_cons]; omega)
      have := hc.1 (by omega) (by omega)
      have := sumU_steps_le hN u.simp v.simp s.simp (L := L + (8 * n + 2)) (D := 8 * n + 2) (by omega) hD; omega
    case natOp ha hb | pair ha hb | cons ha hb =>
      have := ha.1 (by omega) (by omega); have := hb.1 (by omega) (by omega)
      use_bounds [join] using uses_length
      omega
    case ite ha hb hc =>
      have := ha.1 (by omega) (by omega); have := hb.1 (by omega) (by omega); have := hc.1 (by omega) (by omega)
      use_bounds [join, inside] using uses_length
      omega
    case natFold ha hb hc | natFoldFun ha hb hc | natFoldStop ha hb hc | listCase ha hb hc | listFold ha hb hc
       | listFoldFun ha hb hc | listFoldStop ha hb hc =>
      have := ha.1 (by omega) (by omega); have := hb.1 (by omega) (by simp only [List.length_cons]; omega)
      have := hc.1 (by omega) (by omega)
      use_bounds [join, inside, Uses.tail_steps_le] using uses_length
      omega
    all_goals omega
  exact key.1 hn hL

/-- With `n` for the size of the program, the simplifier takes on the order of `n ^ 4` steps at most, and it looks at each type
    once. It is that many because it walks a part again when a value goes into it, where each variable is as far up as there are
    binders above it, and because a value is renamed at each binder above its place. Where no value goes in, a node takes as many
    steps as there are variables. -/
theorem IRExpr.simpU_steps_le {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) :
    simpU.steps e ≤ e.nodes * (64 * (e.nodes * ((8 * e.nodes + 2) * (8 * e.nodes + 2))) +
      60 * (e.nodes * (Γ.length + e.depth + 8 * e.nodes + 6))) + e.typeSize := by
  have h := e.simpU_steps_le_of e.nodes _ (Nat.le_refl _) (Nat.le_refl _)
  have h1 : 32 * look (2 * e.nodes) (8 * e.nodes + 2) + 6 * (2 * e.nodes * (5 * (Γ.length + e.depth + (8 * e.nodes + 2)) + 20)) =
      64 * (e.nodes * ((8 * e.nodes + 2) * (8 * e.nodes + 2))) + 60 * (e.nodes * (Γ.length + e.depth + 8 * e.nodes + 6)) := by
    have e1 : 5 * (Γ.length + e.depth + (8 * e.nodes + 2)) + 20 = 5 * (Γ.length + e.depth + 8 * e.nodes + 6) := by omega
    rw [e1, look, Nat.mul_assoc 2, Nat.mul_assoc 2, Nat.mul_left_comm e.nodes 5]; omega
  rw [h1] at h; exact h

end Feijoa.Extract
