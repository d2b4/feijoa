import CountSteps
import Feijoa.Cost.Nodes
import Feijoa.Cost.Recast
import Feijoa.Extract.CoreIR.LoopsSound

/-!
# Simplifying a program never makes it larger (`Feijoa.Cost.Loops`, ADR-35)

`IRExpr.simp` puts the value of a `let` in place of its variable. A pass that did this for each small function made a
chain of `n` functions, each calling the one before twice, into a program of `2 ^ n` calls. `IRExpr.simp_weight_le`
rules that out for the pass as it is: the result has at most as many nodes as the program had, where `succ` is not
counted.
Copies of `succ x` for a variable `x` are the only ones that the pass makes.
-/

namespace Feijoa.Extract

/-- The number of nodes, without those of `succ`. -/
def IRExpr.weight {Γ : List IRTy} {A : IRTy} : IRExpr Γ A → Nat
  | .var _ | .unitLit | .bLit _ | .nLit _ | .nil => 1
  | .succ e => e.weight
  | .fst e | .snd e | .inl e | .inr e | .lam e => e.weight + 1
  | .natOp _ a b | .pair a b | .cons a b | .app a b | .letIn a b => a.weight + b.weight + 1
  | .ite c t e => c.weight + t.weight + e.weight + 1
  | .natCase z s n | .natFold z s n | .natFoldFun z s n | .natFoldStop z s n => z.weight + s.weight + n.weight + 1
  | .sumCase u v s => u.weight + v.weight + s.weight + 1
  | .listCase z c xs | .listFold z c xs | .listFoldFun z c xs | .listFoldStop z c xs =>
      z.weight + c.weight + xs.weight + 1

theorem IRExpr.one_le_weight {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) : 1 ≤ e.weight := by
  induction e <;> simp only [weight] <;> omega

theorem IRExpr.weight_rename {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) :
    ∀ {Δ : List IRTy} (r : IRRen Δ Γ), (e.rename r).weight = e.weight := by
  induction e <;> intro Δ r <;> simp only [rename, weight, *]

private theorem add3 {a b c a' b' c' x y z x' y' z' : Nat} (h1 : a ≤ a' + x + x') (h2 : b ≤ b' + y + y')
    (h3 : c ≤ c' + z + z') : a + b + c + 1 ≤ a' + b' + c' + 1 + (x + y + z) + (x' + y' + z') := by omega

/-- If the variable `i` stands for at most `w + 1` nodes, `j` for at most `v + 1` and every other one for at most one, then
    the substitution adds at most `w` nodes for each use of `i` and `v` for each use of `j`. -/
theorem IRExpr.weight_subst_le (w v : Nat) {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) :
    ∀ {Δ : List IRTy} (σ : IRSub Δ Γ) (i j : Nat),
      (∀ {B : IRTy} (m : IRMem Γ B), (σ m).weight ≤ 1 + (if m.isAt i then 1 else 0) * w + (if m.isAt j then 1 else 0) * v) →
      (e.subst σ).weight ≤ e.weight + e.uses i * w + e.uses j * v := by
  have up : ∀ {Δ Γ : List IRTy} {X : IRTy} (σ : IRSub Δ Γ) (i j : Nat),
      (∀ {B : IRTy} (m : IRMem Γ B), (σ m).weight ≤ 1 + (if m.isAt i then 1 else 0) * w + (if m.isAt j then 1 else 0) * v) →
      ∀ {B : IRTy} (m : IRMem (X :: Γ) B), (σ.lift m).weight ≤ 1 + (if m.isAt (i + 1) then 1 else 0) * w +
        (if m.isAt (j + 1) then 1 else 0) * v := by
    intro Δ Γ X σ i j h B m
    cases m with
    | here => exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    | there m => exact Nat.le_trans (Nat.le_of_eq (weight_rename _ _)) (h m)
  induction e <;> intro Δ σ i j h <;> simp only [subst, weight, uses, Nat.add_mul]
  case var m => exact h m
  case succ ih => exact ih σ i j h
  case lam ih => have := ih _ _ _ (up σ i j h); omega
  case letIn he hb => have := he σ i j h; have := hb _ _ _ (up σ i j h); omega
  case ite hc ht he => have := hc σ i j h; have := ht σ i j h; have := he σ i j h; omega
  case sumCase hu hv hs => have := hu _ _ _ (up σ i j h); have := hv _ _ _ (up σ i j h); have := hs σ i j h; omega
  case natCase hz hs hn | natFoldStop hz hs hn =>
    have := hz σ i j h; have := hs _ _ _ (up σ i j h); have := hn σ i j h; omega
  case natFold hz hs hn | listCase hz hs hn | listFoldStop hz hs hn =>
    exact add3 (hz σ i j h) (hs _ _ _ (up _ _ _ (up σ i j h))) (hn σ i j h)
  case natFoldFun hz hs hn | listFold hz hs hn =>
    exact add3 (hz σ i j h) (hs _ _ _ (up _ _ _ (up _ _ _ (up σ i j h)))) (hn σ i j h)
  case listFoldFun hz hs hn =>
    exact add3 (hz σ i j h) (hs _ _ _ (up _ _ _ (up _ _ _ (up _ _ _ (up σ i j h))))) (hn σ i j h)
  case natOp ha hb | pair ha hb | cons ha hb | app ha hb => have := ha σ i j h; have := hb σ i j h; omega
  case fst ih | snd ih | inl ih | inr ih => have := ih σ i j h; omega
  all_goals omega

theorem IRExpr.weight_goesIn {Γ Δ : List IRTy} {X A : IRTy} {e : IRExpr Γ X} {b : IRExpr Δ A} {i : Nat}
    (h : e.goesIn b i = true) : b.uses i * (e.weight - 1) ≤ e.weight - 1 := by
  unfold goesIn at h; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (h | h) | h
  · rw [h, Nat.zero_mul]; exact Nat.zero_le _
  · have h1 : e.weight = 1 := by
      unfold isCheap at h; split at h
      · rename_i a; cases a <;> first | rfl | cases h
      · cases e <;> first | rfl | cases h
    rw [h1]; exact Nat.le_refl _
  · rw [h.1, Nat.one_mul]; exact Nat.le_refl _

theorem IRExpr.weight_letS_le {Γ : List IRTy} {X A : IRTy} (e : IRExpr Γ X) (b : IRExpr (X :: Γ) A) :
    (letS e b).weight ≤ e.weight + b.weight + 1 := by
  have he := e.one_le_weight
  unfold letS; split
  · rename_i h
    have h1 := weight_goesIn h
    have h2 := b.weight_subst_le (e.weight - 1) 0 (IRSub.one e) 0 0 fun m => by
      cases m with
      | here => show e.weight ≤ 1 + 1 * (e.weight - 1) + 1 * 0; omega
      | there m => show 1 ≤ 1 + 0 * (e.weight - 1) + 0 * 0; omega
    omega
  · exact Nat.le_refl _

private theorem weight_eta1_le {Γ : List IRTy} {A B : IRTy} (b : IRExpr (A :: Γ) B) {f : IRExpr Γ (.arr A B)}
    (h : b.eta1 = some f) : f.weight = 1 := by
  unfold IRExpr.eta1 at h; split at h
  · split at h
    · split at h
      · obtain ⟨_, _, rfl⟩ := optMap_some h; rfl
      · cases h
    · cases h
  · cases h

private theorem weight_eta2_le {Γ : List IRTy} {A B C : IRTy} (b : IRExpr (B :: A :: Γ) C)
    {f : IRExpr Γ (.arr A (.arr B C))} (h : b.eta2 = some f) : f.weight = 1 := by
  unfold IRExpr.eta2 at h; split at h
  · split at h
    · split at h
      · obtain ⟨_, _, rfl⟩ := optMap_some h; rfl
      · cases h
    · cases h
  · cases h

theorem IRExpr.weight_eta_le {Γ : List IRTy} {A B : IRTy} (b : IRExpr (A :: Γ) B) : b.eta.weight ≤ b.weight + 1 := by
  unfold eta; split <;> split
  · rename_i h; rw [weight_eta2_le _ h]; omega
  · exact Nat.le_refl _
  · rename_i h; rw [weight_eta1_le _ h]; omega
  · exact Nat.le_refl _

theorem IRExpr.weight_sumS_le {Γ : List IRTy} {A B C : IRTy} (u : IRExpr (A :: Γ) C) (v : IRExpr (B :: Γ) C)
    (s : IRExpr Γ (.sum A B)) : (sumS u v s).weight ≤ u.weight + v.weight + s.weight + 1 := by
  unfold sumS; split
  · split
    · rename_i h1 h2 _ _; subst h1; subst h2
      split
      · show s.weight ≤ _; omega
      · exact Nat.le_refl _
    · exact Nat.le_refl _
  · exact Nat.le_refl _

theorem IRExpr.weight_natS_le {Γ : List IRTy} {C : IRTy} (z : IRExpr Γ C) (s : IRExpr (.nat :: Γ) C)
    (n : IRExpr Γ .nat) : (natS z s n).weight ≤ z.weight + s.weight + n.weight + 1 := by
  unfold natS; split
  · rename_i h _; subst h; split
    · show n.weight ≤ _; omega
    · exact Nat.le_refl _
  · exact Nat.le_refl _

theorem IRExpr.weight_appS_le {Γ : List IRTy} {A B : IRTy} (f : IRExpr Γ (.arr A B)) (a : IRExpr Γ A) :
    (appS f a).weight ≤ f.weight + a.weight + 1 := by
  unfold appS; split
  · rename_i b hb
    have h := weight_letS_le a b
    rw [lamBody?_some hb]; simp only [weight]; omega
  · exact Nat.le_refl _

theorem IRExpr.weight_app2S_le {Γ : List IRTy} {A B C : IRTy} (f : IRExpr Γ (.arr A (.arr B C))) (e : IRExpr Γ A)
    (a : IRExpr Γ B) : (app2S f e a).weight ≤ f.weight + e.weight + a.weight + 2 := by
  have one : ∀ g : IRExpr (A :: Γ) (.arr B C), (appS (letS e g) a).weight ≤ g.lam.weight + e.weight + a.weight + 2 :=
    fun g => by
      have h1 := weight_appS_le (letS e g) a; have h2 := weight_letS_le e g
      simp only [weight]; omega
  unfold app2S; split
  · rename_i g hg; rw [lamBody?_some hg]; split
    · rename_i b hb; split
      · rename_i h
        rw [Bool.and_eq_true] at h; rw [lamBody?_some hb]
        have ha := a.one_le_weight; have he := e.one_le_weight
        have h1 := weight_goesIn h.1; have h2 := weight_goesIn h.2
        have h3 := b.weight_subst_le (a.weight - 1) (e.weight - 1) (IRSub.two a e) 0 1 fun m => by
          cases m with
          | here => show a.weight ≤ 1 + 1 * (a.weight - 1) + 0 * (e.weight - 1); omega
          | there m => cases m with
            | here => show e.weight ≤ 1 + 0 * (a.weight - 1) + 1 * (e.weight - 1); omega
            | there m => show 1 ≤ 1 + 0 * (a.weight - 1) + 0 * (e.weight - 1); omega
        simp only [weight]; omega
      · exact one g
    · exact one g
  · simp only [weight]; omega

/-- `simp` treats a function with two arguments together, so an induction needs the bound for both parts of a call. -/
def IRExpr.ForParts (P : ∀ {Γ : List IRTy} {A : IRTy}, IRExpr Γ A → Prop) {Γ : List IRTy} {A : IRTy} : IRExpr Γ A → Prop
  | .app f u => P f ∧ P u
  | _ => True

theorem IRExpr.weight_fstS_le {Γ : List IRTy} {A B : IRTy} (p : IRExpr Γ (.pair A B)) : p.fstS.weight ≤ p.weight + 1 := by
  unfold fstS; split
  · split <;> simp only [weight] <;> omega
  · exact Nat.le_refl _

theorem IRExpr.weight_sndS_le {Γ : List IRTy} {A B : IRTy} (p : IRExpr Γ (.pair A B)) : p.sndS.weight ≤ p.weight + 1 := by
  unfold sndS; split
  · split <;> simp only [weight] <;> omega
  · exact Nat.le_refl _

/-- Simplifying a program does not add nodes to it. -/
theorem IRExpr.simp_weight_le {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) : e.simp.weight ≤ e.weight := by
  have key : e.simp.weight ≤ e.weight ∧ e.ForParts fun e => e.simp.weight ≤ e.weight := by
    induction e
    case app f u hf hu =>
      refine ⟨?_, hf.1, hu.1⟩
      cases f with
      | app g e =>
          have h := weight_app2S_le g.simp e.simp u.simp; have h1 := hf.2.1; have h2 := hf.2.2; have h3 := hu.1
          simp only [simp, weight]; omega
      | _ => exact Nat.le_trans (weight_appS_le _ _) (Nat.succ_le_succ (Nat.add_le_add hf.1 hu.1))
    all_goals (refine ⟨?_, trivial⟩; simp only [simp, weight])
    case natCase z s n _ _ _ => have := weight_natS_le z.simp s.simp n.simp; omega
    case sumCase u v s _ _ _ => have := weight_sumS_le u.simp v.simp s.simp; omega
    case fst p _ => have := weight_fstS_le p.simp; omega
    case snd p _ => have := weight_sndS_le p.simp; omega
    case lam b _ => have := weight_eta_le b.simp; omega
    case letIn e b _ _ => have := weight_letS_le e.simp b.simp; omega
    all_goals omega
  exact key.1

/-! ## The pass that makes loops -/

theorem IRExpr.weight_prename {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) :
    ∀ {Δ : List IRTy} {r : IRPRen Δ Γ} {e' : IRExpr Δ A}, e.prename r = some e' → e'.weight = e.weight := by
  induction e <;> intro Δ r e' h
  case unitLit | bLit | nLit | nil => all_goals (cases h; rfl)
  case var => obtain ⟨_, _, rfl⟩ := optMap_some h; rfl
  case succ ih | fst ih | snd ih | inl ih | inr ih | lam ih =>
    all_goals (obtain ⟨_, h1, rfl⟩ := optMap_some h; have := ih h1; simp only [weight]; omega)
  case natOp ha hb | pair ha hb | cons ha hb | app ha hb | letIn ha hb =>
    all_goals (obtain ⟨_, h1, h⟩ := optBind_some h; obtain ⟨_, h2, rfl⟩ := optMap_some h
               have := ha h1; have := hb h2; simp only [weight]; omega)
  case ite ha hb hc | natCase ha hb hc | natFold ha hb hc | natFoldFun ha hb hc | natFoldStop ha hb hc
     | sumCase ha hb hc | listCase ha hb hc | listFold ha hb hc | listFoldFun ha hb hc | listFoldStop ha hb hc =>
    all_goals (obtain ⟨_, h1, h⟩ := optBind_some h; obtain ⟨_, h2, h⟩ := optBind_some h
               obtain ⟨_, h3, rfl⟩ := optMap_some h
               have := ha h1; have := hb h2; have := hc h3; simp only [weight]; omega)

/-- A step in which the recursive calls became variables is not larger than it was. -/
theorem IRExpr.weight_passOn_le {hit : ∀ {Γ : List IRTy} {A : IRTy}, Nat → IRExpr Γ A → Bool} {B : IRTy} {Γ : List IRTy}
    {A : IRTy} (e : IRExpr Γ A) : ∀ {Δ : List IRTy} {r : IRPRen Δ Γ} {d : Nat} {q : IRMem Δ B} {e' : IRExpr Δ A},
      e.passOn hit r d q = some e' → e'.weight ≤ e.weight := by
  induction e <;> intro Δ r d q e' h
  case app f a ihf iha =>
    unfold passOn at h; split at h
    · split at h
      · rename_i hE _; subst hE; cases h; exact one_le_weight _
      · cases h
    · obtain ⟨_, h1, h⟩ := optBind_some h; obtain ⟨_, h2, rfl⟩ := optMap_some h
      have := ihf h1; have := iha h2; simp only [weight]; omega
  case succ ih | fst ih | snd ih | inl ih | inr ih =>
    all_goals (obtain ⟨_, h1, rfl⟩ := optMap_some h; have := ih h1; simp only [weight]; omega)
  case natOp ha hb | pair ha hb | cons ha hb | letIn ha hb =>
    all_goals (obtain ⟨_, h1, h⟩ := optBind_some h; obtain ⟨_, h2, rfl⟩ := optMap_some h
               have := ha h1; have := hb h2; simp only [weight]; omega)
  case ite ha hb hc | natCase ha hb hc | sumCase ha hb hc | listCase ha hb hc =>
    all_goals (obtain ⟨_, h1, h⟩ := optBind_some h; obtain ⟨_, h2, h⟩ := optBind_some h
               obtain ⟨_, h3, rfl⟩ := optMap_some h
               have := ha h1; have := hb h2; have := hc h3; simp only [weight]; omega)
  all_goals exact Nat.le_of_eq (weight_prename _ h)

theorem IRExpr.weight_of_fits : ∀ (k : Nat) {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A), e.fits k = true → e.weight < 2 ^ k
  | 0, _, _, _, h => by cases h
  | k + 1, _, _, e, h => by
      have : 1 ≤ 2 ^ k := Nat.two_pow_pos k
      rw [Nat.pow_succ]
      cases e <;> simp only [fits, Bool.and_eq_true] at h <;> simp only [weight] <;> first
        | omega
        | (have := weight_of_fits k _ h; omega)
        | (have := weight_of_fits k _ h.1; have := weight_of_fits k _ h.2; omega)
        | cases h

theorem IRExpr.weight_foldFrom_le {Γ : List IRTy} {A : IRTy} (z : IRExpr Γ A) (s : IRExpr (A :: .nat :: Γ) A)
    (n : IRExpr Γ .nat) : (foldFrom z s n).weight ≤ z.weight + s.weight + n.weight + 262 := by
  unfold foldFrom; split
  · omega
  · split
    · simp only [weight]; omega
    · rename_i m _ _ h
      have := weight_of_fits 8 m (by simpa using h)
      simp only [weight, weaken1, weight_rename]; omega
  · simp only [weight]; omega

theorem IRExpr.weight_foldPass1_le {Γ : List IRTy} {A B : IRTy} (z : IRExpr Γ (.arr A B))
    (s : IRExpr (A :: .arr A B :: .nat :: Γ) B) (n : IRExpr Γ .nat) :
    (foldPass1 z s n).weight ≤ z.weight + s.weight + n.weight + 265 := by
  unfold foldPass1; split
  · simp only [weight]; omega
  · rename_i s' h
    have := weight_passOn_le _ h
    have := weight_foldFrom_le (.app z.weaken1 (.var .here)) s' n.weaken1
    simp only [weight, weaken1, weight_rename] at *; omega

theorem IRExpr.weight_foldPass_le {Γ : List IRTy} {A B : IRTy} (z : IRExpr Γ (.arr A B))
    (s : IRExpr (A :: .arr A B :: .nat :: Γ) B) (n : IRExpr Γ .nat) :
    (foldPass z s n).weight ≤ z.weight + s.weight + n.weight + 267 := by
  have h1 := weight_foldPass1_le z s n
  unfold foldPass; split
  · split
    · omega
    · rename_i hb
      split
      · omega
      · rename_i s' h
        have := weight_passOn_le _ h
        rw [lamBody?_some hb]
        refine Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ (weight_foldFrom_le _ _ _))) ?_
        simp only [weight, weaken1, weight_rename]; omega
  · omega

/-- How many recursions over a number the program has. -/
def IRExpr.natFolds {Γ : List IRTy} {A : IRTy} : IRExpr Γ A → Nat
  | .var _ | .unitLit | .bLit _ | .nLit _ | .nil => 0
  | .succ e | .fst e | .snd e | .inl e | .inr e | .lam e => e.natFolds
  | .natOp _ a b | .pair a b | .cons a b | .app a b | .letIn a b => a.natFolds + b.natFolds
  | .ite c t e => c.natFolds + t.natFolds + e.natFolds
  | .natFold z s n | .natFoldFun z s n => z.natFolds + s.natFolds + n.natFolds + 1
  | .natCase z s n | .natFoldStop z s n => z.natFolds + s.natFolds + n.natFolds
  | .sumCase u v s => u.natFolds + v.natFolds + s.natFolds
  | .listCase z c xs | .listFold z c xs | .listFoldFun z c xs | .listFoldStop z c xs =>
      z.natFolds + c.natFolds + xs.natFolds

private theorem add_folds {a b c a' b' c' x y z r k : Nat} (h : r ≤ a' + b' + c' + (k + 1)) (h1 : a' ≤ a + k * x)
    (h2 : b' ≤ b + k * y) (h3 : c' ≤ c + k * z) : r ≤ a + b + c + 1 + k * (x + y + z + 1) := by
  simp only [Nat.mul_add, Nat.mul_one]; omega

/-- Making loops adds at most 266 nodes for each recursion over a number, however the recursions are nested. -/
theorem IRExpr.optIndex_weight_le {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) :
    e.optIndex.weight ≤ e.weight + 266 * e.natFolds := by
  induction e <;> simp only [optIndex, weight, natFolds] <;> try omega
  case natFold h1 h2 h3 => exact add_folds (Nat.le_trans (weight_foldFrom_le _ _ _) (Nat.add_le_add_left (by decide) _)) h1 h2 h3
  case natFoldFun h1 h2 h3 => exact add_folds (weight_foldPass_le _ _ _) h1 h2 h3

end Feijoa.Extract
