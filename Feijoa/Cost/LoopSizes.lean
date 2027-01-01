import Feijoa.Cost.Loops
import Feijoa.Cost.LoopSteps

/-!
# A program stays small, with `succ` counted (`Feijoa.Cost.LoopSizes`, ADR-35, ADR-41)

`Feijoa.Cost.Loops` counts the nodes of a program without those of `succ`, because `IRExpr.simp` copies `succ x` for a
variable `x`. A number can pass through several `let`s that each add one, so these copies can become copies of
`succ (succ x)` and so on. Here `runs` bounds how many `succ` follow each other. So the whole size after either pass is at
most a constant times the square of the size before.
-/

namespace Feijoa.Extract

/-- Both halves of a goal, each by `omega`, which would use choice for the two together. -/
local macro "omega2" : tactic => `(tactic| first | (refine ⟨?_, ?_⟩ <;> omega) | omega)

/-- How many `succ` the expression begins with. -/
def IRExpr.top {Γ : List IRTy} {A : IRTy} : IRExpr Γ A → Nat
  | .succ e => e.top + 1
  | _ => 0

/-- The largest number of `succ` that follow each other. -/
def IRExpr.runs {Γ : List IRTy} {A : IRTy} : IRExpr Γ A → Nat
  | .var _ | .unitLit | .bLit _ | .nLit _ | .nil => 0
  | .succ e => max e.runs (e.top + 1)
  | .fst e | .snd e | .inl e | .inr e | .lam e => e.runs
  | .natOp _ a b | .pair a b | .cons a b | .app a b | .letIn a b => max a.runs b.runs
  | .ite c t e => max c.runs (max t.runs e.runs)
  | .natCase z s n | .natFold z s n | .natFoldFun z s n | .natFoldStop z s n => max z.runs (max s.runs n.runs)
  | .sumCase u v s => max u.runs (max v.runs s.runs)
  | .listCase z c xs | .listFold z c xs | .listFoldFun z c xs | .listFoldStop z c xs => max z.runs (max c.runs xs.runs)

theorem IRExpr.top_le_runs {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) : e.top ≤ e.runs := by
  cases e <;> simp only [top, runs] <;> omega

/-- Each node other than `succ` has at most `runs` nodes `succ` right above it. -/
theorem IRExpr.nodes_le_weight_mul {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) :
    ∀ K, e.runs ≤ K → e.nodes + (K - e.top) ≤ e.weight * (K + 1) := by
  induction e <;> intro K h <;> simp only [runs] at h <;> simp only [nodes, weight, top, Nat.add_mul, Nat.one_mul]
  case succ e ih => have := ih K (by omega); omega
  case fst ih | snd ih | inl ih | inr ih | lam ih => have := ih K h; omega
  case natOp ha hb | pair ha hb | cons ha hb | app ha hb | letIn ha hb =>
    have := ha K (by omega); have := hb K (by omega); omega
  case ite ha hb hc | natCase ha hb hc | natFold ha hb hc | natFoldFun ha hb hc | natFoldStop ha hb hc
     | sumCase ha hb hc | listCase ha hb hc | listFold ha hb hc | listFoldFun ha hb hc | listFoldStop ha hb hc =>
    have := ha K (by omega); have := hb K (by omega); have := hc K (by omega); omega
  all_goals omega

/-- All the `succ` of an expression, and its other nodes, are its nodes. -/
theorem IRExpr.runs_add_weight_le {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) : e.runs + e.weight ≤ e.nodes := by
  have key : e.runs + e.weight ≤ e.nodes ∧ e.top + e.weight ≤ e.nodes := by
    induction e <;> simp only [runs, nodes, weight, top] <;> omega
  exact key.1

theorem IRExpr.runs_rename {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) :
    ∀ {Δ : List IRTy} (r : IRRen Δ Γ), (e.rename r).runs = e.runs ∧ (e.rename r).top = e.top := by
  induction e <;> intro Δ r <;> simp only [rename, runs, top, *, and_self]

private theorem max3 {a b c a' b' c' w : Nat} (h1 : a ≤ a' + w) (h2 : b ≤ b' + w) (h3 : c ≤ c' + w) :
    max a (max b c) ≤ max a' (max b' c') + w := by omega

/-- If no variable stands for an expression with more than `w` `succ` in a row, then the substitution makes the runs at
    most `w` longer. -/
theorem IRExpr.runs_subst_le (w : Nat) {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) :
    ∀ {Δ : List IRTy} (σ : IRSub Δ Γ), (∀ {B : IRTy} (m : IRMem Γ B), (σ m).runs ≤ w) →
      (e.subst σ).runs ≤ e.runs + w ∧ (e.subst σ).top ≤ e.top + w := by
  have up : ∀ {Δ Γ : List IRTy} {X : IRTy} (σ : IRSub Δ Γ), (∀ {B : IRTy} (m : IRMem Γ B), (σ m).runs ≤ w) →
      ∀ {B : IRTy} (m : IRMem (X :: Γ) B), (σ.lift m).runs ≤ w := by
    intro Δ Γ X σ h B m
    cases m with
    | here => exact Nat.zero_le _
    | there m => exact Nat.le_trans (Nat.le_of_eq (runs_rename _ _).1) (h m)
  induction e <;> intro Δ σ h <;> simp only [subst, runs, top]
  case var m => have := h m; have := (σ m).top_le_runs; omega2
  case succ ih => have := ih σ h; omega2
  case lam ih => have := (ih _ (up σ h)).1; omega2
  case fst ih | snd ih | inl ih | inr ih => have := (ih σ h).1; omega2
  case letIn he hb => have := (he σ h).1; have := (hb _ (up σ h)).1; omega2
  case natOp ha hb | pair ha hb | cons ha hb | app ha hb => have := (ha σ h).1; have := (hb σ h).1; omega2
  case ite hc ht he => have := (hc σ h).1; have := (ht σ h).1; have := (he σ h).1; omega2
  case sumCase hu hv hs => have := (hu _ (up σ h)).1; have := (hv _ (up σ h)).1; have := (hs σ h).1; omega2
  case natCase hz hs hn | natFoldStop hz hs hn =>
    have := (hz σ h).1; have := (hs _ (up σ h)).1; have := (hn σ h).1; omega2
  case natFold hz hs hn | listCase hz hs hn | listFoldStop hz hs hn =>
    exact ⟨max3 (hz σ h).1 (hs _ (up _ (up σ h))).1 (hn σ h).1, Nat.zero_le _⟩
  case natFoldFun hz hs hn | listFold hz hs hn =>
    exact ⟨max3 (hz σ h).1 (hs _ (up _ (up _ (up σ h)))).1 (hn σ h).1, Nat.zero_le _⟩
  case listFoldFun hz hs hn =>
    exact ⟨max3 (hz σ h).1 (hs _ (up _ (up _ (up _ (up σ h))))).1 (hn σ h).1, Nat.zero_le _⟩
  all_goals omega2

theorem IRExpr.runs_letS_le {Γ : List IRTy} {X A : IRTy} (e : IRExpr Γ X) (b : IRExpr (X :: Γ) A) :
    (letS e b).runs ≤ b.runs + e.runs := by
  unfold letS; split
  · exact (b.runs_subst_le e.runs (IRSub.one e) fun m => by
      cases m with
      | here => exact Nat.le_refl _
      | there m => exact Nat.zero_le _).1
  · simp only [runs]; omega

private theorem runs_eta1 {Γ : List IRTy} {A B : IRTy} (b : IRExpr (A :: Γ) B) {f : IRExpr Γ (.arr A B)}
    (h : b.eta1 = some f) : f.runs = 0 := by
  unfold IRExpr.eta1 at h; split at h
  · split at h
    · split at h
      · obtain ⟨_, _, rfl⟩ := optMap_some h; rfl
      · cases h
    · cases h
  · cases h

private theorem runs_eta2 {Γ : List IRTy} {A B C : IRTy} (b : IRExpr (B :: A :: Γ) C)
    {f : IRExpr Γ (.arr A (.arr B C))} (h : b.eta2 = some f) : f.runs = 0 := by
  unfold IRExpr.eta2 at h; split at h
  · split at h
    · split at h
      · obtain ⟨_, _, rfl⟩ := optMap_some h; rfl
      · cases h
    · cases h
  · cases h

theorem IRExpr.runs_eta_le {Γ : List IRTy} {A B : IRTy} (b : IRExpr (A :: Γ) B) : b.eta.runs ≤ b.runs := by
  unfold eta; split <;> split
  · rename_i h; rw [runs_eta2 _ h]; omega
  · exact Nat.le_refl _
  · rename_i h; rw [runs_eta1 _ h]; omega
  · exact Nat.le_refl _

theorem IRExpr.runs_sumS_le {Γ : List IRTy} {A B C : IRTy} (u : IRExpr (A :: Γ) C) (v : IRExpr (B :: Γ) C)
    (s : IRExpr Γ (.sum A B)) : (sumS u v s).runs ≤ max u.runs (max v.runs s.runs) := by
  unfold sumS; split
  · split
    · rename_i h1 h2 _ _; subst h1; subst h2
      split
      · show s.runs ≤ _; omega
      · exact Nat.le_refl _
    · exact Nat.le_refl _
  · exact Nat.le_refl _

theorem IRExpr.runs_natS_le {Γ : List IRTy} {C : IRTy} (z : IRExpr Γ C) (s : IRExpr (.nat :: Γ) C)
    (n : IRExpr Γ .nat) : (natS z s n).runs ≤ max z.runs (max s.runs n.runs) := by
  unfold natS; split
  · rename_i h _; subst h; split
    · show n.runs ≤ _; omega
    · exact Nat.le_refl _
  · exact Nat.le_refl _

theorem IRExpr.runs_appS_le {Γ : List IRTy} {A B : IRTy} (f : IRExpr Γ (.arr A B)) (a : IRExpr Γ A) :
    (appS f a).runs ≤ f.runs + a.runs := by
  unfold appS; split
  · rename_i b hb
    have h := runs_letS_le a b
    rw [lamBody?_some hb]; simp only [runs]; omega
  · simp only [runs]; omega

theorem IRExpr.runs_app2S_le {Γ : List IRTy} {A B C : IRTy} (f : IRExpr Γ (.arr A (.arr B C))) (e : IRExpr Γ A)
    (a : IRExpr Γ B) : (app2S f e a).runs ≤ f.runs + e.runs + a.runs := by
  have one : ∀ g : IRExpr (A :: Γ) (.arr B C), (appS (letS e g) a).runs ≤ g.lam.runs + e.runs + a.runs := fun g => by
    have h1 := runs_appS_le (letS e g) a; have h2 := runs_letS_le e g
    simp only [runs]; omega
  unfold app2S; split
  · rename_i g hg; rw [lamBody?_some hg]; split
    · rename_i b hb; split
      · rw [lamBody?_some hb]
        have h := (b.runs_subst_le (max a.runs e.runs) (IRSub.two a e) fun m => by
          cases m with
          | here => exact Nat.le_max_left _ _
          | there m => cases m with
            | here => exact Nat.le_max_right _ _
            | there m => exact Nat.zero_le _).1
        simp only [runs]; omega
      · exact one g
    · exact one g
  · simp only [runs]; omega

theorem IRExpr.runs_fstS_le {Γ : List IRTy} {A B : IRTy} (p : IRExpr Γ (.pair A B)) : p.fstS.runs ≤ p.runs := by
  unfold fstS; split
  · split <;> simp only [runs] <;> omega
  · exact Nat.le_refl _

theorem IRExpr.runs_sndS_le {Γ : List IRTy} {A B : IRTy} (p : IRExpr Γ (.pair A B)) : p.sndS.runs ≤ p.runs := by
  unfold sndS; split
  · split <;> simp only [runs] <;> omega
  · exact Nat.le_refl _

/-- Simplifying makes no run of `succ` longer than all the `succ` of the program together. -/
theorem IRExpr.runs_simp_le {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) : e.simp.runs + e.weight ≤ e.nodes := by
  have key : e.simp.runs + e.weight ≤ e.nodes ∧ e.ForParts fun e => e.simp.runs + e.weight ≤ e.nodes := by
    induction e
    case app f u hf hu =>
      refine ⟨?_, hf.1, hu.1⟩
      cases f with
      | app g e =>
          have h := runs_app2S_le g.simp e.simp u.simp; have h1 := hf.2.1; have h2 := hf.2.2; have h3 := hu.1
          simp only [simp, weight, nodes]; omega
      | _ =>
          refine Nat.le_trans (Nat.add_le_add_right (runs_appS_le _ _) _) ?_
          have h1 := hf.1; have h2 := hu.1; rw [weight, nodes]; omega
    all_goals (refine ⟨?_, trivial⟩; simp only [simp, weight, nodes, runs])
    case succ e _ => have := e.simp.top_le_runs; omega
    case natCase z s n _ _ _ => have := runs_natS_le z.simp s.simp n.simp; omega
    case sumCase u v s _ _ _ => have := runs_sumS_le u.simp v.simp s.simp; omega
    case fst p _ => have := runs_fstS_le p.simp; omega
    case snd p _ => have := runs_sndS_le p.simp; omega
    case lam b _ => have := runs_eta_le b.simp; omega
    case letIn e b _ _ => have := runs_letS_le e.simp b.simp; omega
    all_goals omega
  exact key.1

/-- The result of simplifying has at most as many nodes as the square of the size of the program, with `succ` counted. -/
theorem IRExpr.simp_nodes_le {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) : e.simp.nodes ≤ e.nodes * e.nodes := by
  have h1 := e.simp.nodes_le_weight_mul e.simp.runs (Nat.le_refl _)
  have h2 := e.runs_simp_le
  have h3 := e.simp_weight_le
  have h4 := e.one_le_weight
  exact Nat.le_trans (by omega) (Nat.le_trans h1 (Nat.mul_le_mul (by omega) (by omega)))

/-! ### The pass that makes loops -/

theorem IRExpr.runs_prename {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) :
    ∀ {Δ : List IRTy} {r : IRPRen Δ Γ} {e' : IRExpr Δ A}, e.prename r = some e' → e'.runs = e.runs ∧ e'.top = e.top := by
  induction e <;> intro Δ r e' h
  case unitLit | bLit | nLit | nil => all_goals (cases h; exact ⟨rfl, rfl⟩)
  case var => obtain ⟨_, _, rfl⟩ := optMap_some h; exact ⟨rfl, rfl⟩
  case succ ih | fst ih | snd ih | inl ih | inr ih | lam ih =>
    all_goals (obtain ⟨_, h1, rfl⟩ := optMap_some h; have := ih h1; simp only [runs, top, and_true]; omega2)
  case natOp ha hb | pair ha hb | cons ha hb | app ha hb | letIn ha hb =>
    all_goals (obtain ⟨_, h1, h⟩ := optBind_some h; obtain ⟨_, h2, rfl⟩ := optMap_some h
               have := ha h1; have := hb h2; simp only [runs, top, and_true]; omega2)
  case ite ha hb hc | natCase ha hb hc | natFold ha hb hc | natFoldFun ha hb hc | natFoldStop ha hb hc
     | sumCase ha hb hc | listCase ha hb hc | listFold ha hb hc | listFoldFun ha hb hc | listFoldStop ha hb hc =>
    all_goals (obtain ⟨_, h1, h⟩ := optBind_some h; obtain ⟨_, h2, h⟩ := optBind_some h
               obtain ⟨_, h3, rfl⟩ := optMap_some h
               have := ha h1; have := hb h2; have := hc h3; simp only [runs, top, and_true]; omega2)

theorem IRExpr.runs_passOn_le {hit : ∀ {Γ : List IRTy} {A : IRTy}, Nat → IRExpr Γ A → Bool} {B : IRTy} {Γ : List IRTy}
    {A : IRTy} (e : IRExpr Γ A) : ∀ {Δ : List IRTy} {r : IRPRen Δ Γ} {d : Nat} {q : IRMem Δ B} {e' : IRExpr Δ A},
      e.passOn hit r d q = some e' → e'.runs ≤ e.runs ∧ e'.top ≤ e.top := by
  induction e <;> intro Δ r d q e' h
  case app f a ihf iha =>
    unfold passOn at h; split at h
    · split at h
      · rename_i hE _; subst hE; cases h; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
      · cases h
    · obtain ⟨_, h1, h⟩ := optBind_some h; obtain ⟨_, h2, rfl⟩ := optMap_some h
      have := ihf h1; have := iha h2; simp only [runs, top]; omega2
  case succ ih | fst ih | snd ih | inl ih | inr ih =>
    all_goals (obtain ⟨_, h1, rfl⟩ := optMap_some h; have := ih h1; simp only [runs, top]; omega2)
  case natOp ha hb | pair ha hb | cons ha hb | letIn ha hb =>
    all_goals (obtain ⟨_, h1, h⟩ := optBind_some h; obtain ⟨_, h2, rfl⟩ := optMap_some h
               have := ha h1; have := hb h2; simp only [runs, top]; omega2)
  case ite ha hb hc | natCase ha hb hc | sumCase ha hb hc | listCase ha hb hc =>
    all_goals (obtain ⟨_, h1, h⟩ := optBind_some h; obtain ⟨_, h2, h⟩ := optBind_some h
               obtain ⟨_, h3, rfl⟩ := optMap_some h
               have := ha h1; have := hb h2; have := hc h3; simp only [runs, top]; omega2)
  all_goals exact ⟨Nat.le_of_eq (runs_prename _ h).1, Nat.le_of_eq (runs_prename _ h).2⟩

theorem IRExpr.runs_of_fits : ∀ (k : Nat) {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A), e.fits k = true →
    e.runs < k ∧ e.top < k
  | 0, _, _, _, h => by cases h
  | k + 1, _, _, e, h => by
      cases e <;> simp only [fits, Bool.and_eq_true] at h <;> simp only [runs, top] <;> first
        | omega2
        | (have := runs_of_fits k _ h; omega2)
        | (have := runs_of_fits k _ h.1; have := runs_of_fits k _ h.2; omega2)
        | cases h

theorem IRExpr.runs_foldFrom_le {Γ : List IRTy} {A : IRTy} (z : IRExpr Γ A) (s : IRExpr (A :: .nat :: Γ) A)
    (n : IRExpr Γ .nat) : (foldFrom z s n).runs ≤ max 7 (max z.runs (max s.runs n.runs)) := by
  unfold foldFrom; split
  · omega
  · split
    · simp only [runs]; omega
    · rename_i m _ _ h
      have := runs_of_fits 8 m (by simpa using h)
      simp only [runs, weaken1, (runs_rename _ _).1]; omega
  · simp only [runs]; omega

theorem IRExpr.runs_foldPass1_le {Γ : List IRTy} {A B : IRTy} (z : IRExpr Γ (.arr A B))
    (s : IRExpr (A :: .arr A B :: .nat :: Γ) B) (n : IRExpr Γ .nat) :
    (foldPass1 z s n).runs ≤ max 7 (max z.runs (max s.runs n.runs)) := by
  unfold foldPass1; split
  · simp only [runs]; omega
  · rename_i s' h
    have := runs_passOn_le _ h
    have := runs_foldFrom_le (.app z.weaken1 (.var .here)) s' n.weaken1
    simp only [runs, weaken1, (runs_rename _ _).1] at *; omega

theorem IRExpr.runs_foldPass_le {Γ : List IRTy} {A B : IRTy} (z : IRExpr Γ (.arr A B))
    (s : IRExpr (A :: .arr A B :: .nat :: Γ) B) (n : IRExpr Γ .nat) :
    (foldPass z s n).runs ≤ max 7 (max z.runs (max s.runs n.runs)) := by
  have h1 := runs_foldPass1_le z s n
  unfold foldPass; split
  · split
    · omega
    · rename_i hb
      split
      · omega
      · rename_i s' h
        have := runs_passOn_le _ h
        rw [lamBody?_some hb]
        refine Nat.le_trans (runs_foldFrom_le _ _ _) ?_
        simp only [runs, weaken1, (runs_rename _ _).1]; omega
  · omega

theorem IRExpr.runs_optIndex_le {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) :
    e.optIndex.runs + e.weight ≤ e.nodes + 7 ∧ e.weight ≤ e.nodes := by
  induction e <;> simp only [optIndex, runs, weight, nodes]
  case succ e _ => have := e.optIndex.top_le_runs; omega2
  case natFold z s n _ _ _ => have := runs_foldFrom_le z.optIndex s.optIndex n.optIndex; omega2
  case natFoldFun z s n _ _ _ => have := runs_foldPass_le z.optIndex s.optIndex n.optIndex; omega2
  all_goals omega2

theorem IRExpr.natFolds_le_weight {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) : e.natFolds ≤ e.weight := by
  induction e <;> simp only [natFolds, weight] <;> omega

/-- Making loops keeps the size below a multiple of its square. -/
theorem IRExpr.optIndex_nodes_le {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) :
    e.optIndex.nodes ≤ 267 * e.nodes * (e.nodes + 7) := by
  have h1 := e.optIndex.nodes_le_weight_mul _ (Nat.le_refl _)
  have h2 := e.optIndex_weight_le
  have h3 := e.natFolds_le_weight
  have h4 := e.runs_optIndex_le
  have h5 := e.one_le_weight
  exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) h1) (Nat.mul_le_mul (by omega) (by omega))

end Feijoa.Extract
