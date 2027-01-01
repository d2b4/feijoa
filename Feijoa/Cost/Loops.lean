import CountSteps
import Feijoa.Cost.Nodes
import Feijoa.Cost.Recast
import Feijoa.Extract.CoreIR.LoopsSound

/-!
# A simplified program is at most twice as large (`Feijoa.Cost.Loops`, ADR-35, ADR-41)

`IRExpr.simp` puts the value of a `let` in place of its variable. A pass that did this for each small function made a
chain of `n` functions, each calling the one before twice, into a program of `2 ^ n` calls. So `simp` copies only atoms and
the number after an atom, and that one only to places with no `succ` right above. Then each variable can get one `succ`
above it, and no more. `IRExpr.grown` counts the nodes with this one included, and no pass over the program makes it larger.
So `IRExpr.simp_nodes_le` bounds the program after any number of these passes by twice the size before them all.
-/

namespace Feijoa.Extract

/-- The nodes, and the copies of `succ` that there is still room for above a variable, where `k` is what the `succ` right
    above the expression leave of it. -/
def IRExpr.grown {Γ : List IRTy} {A : IRTy} (k : Nat) : IRExpr Γ A → Nat
  | .var _ => k + 1
  | .unitLit | .bLit _ | .nLit _ | .nil => 1
  | .succ e => e.grown (k - 1) + 1
  | .fst e | .snd e | .inl e | .inr e | .lam e => e.grown succRoom + 1
  | .natOp _ a b | .pair a b | .cons a b | .app a b | .letIn a b => a.grown succRoom + b.grown succRoom + 1
  | .ite a b c | .natCase a b c | .natFold a b c | .natFoldFun a b c | .natFoldStop a b c | .sumCase a b c
  | .listCase a b c | .listFold a b c | .listFoldFun a b c | .listFoldStop a b c =>
      a.grown succRoom + b.grown succRoom + c.grown succRoom + 1

theorem IRExpr.grown_mono {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) : ∀ {k l : Nat}, k ≤ l → e.grown k ≤ e.grown l := by
  induction e <;> intro k l h <;> simp only [grown] <;> first | exact Nat.le_refl _ | omega | skip
  case succ ih => exact Nat.succ_le_succ (ih (by omega))

theorem IRExpr.nodes_le_grown {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) : ∀ k, e.nodes ≤ e.grown k := by
  induction e <;> intro k <;> simp only [grown, nodes]
  case succ ih => exact Nat.succ_le_succ (ih _)
  case fst ih | snd ih | inl ih | inr ih | lam ih => exact Nat.succ_le_succ (ih _)
  case natOp ha hb | pair ha hb | cons ha hb | app ha hb | letIn ha hb => have := ha succRoom; have := hb succRoom; omega
  case ite ha hb hc | natCase ha hb hc | natFold ha hb hc | natFoldFun ha hb hc | natFoldStop ha hb hc
     | sumCase ha hb hc | listCase ha hb hc | listFold ha hb hc | listFoldFun ha hb hc | listFoldStop ha hb hc =>
    have := ha succRoom; have := hb succRoom; have := hc succRoom; omega
  all_goals omega

theorem IRExpr.grown_le {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) : ∀ k, k ≤ succRoom → e.grown k ≤ 2 * e.nodes := by
  induction e <;> intro k hk <;> simp only [grown, nodes]
  case succ ih => have := ih (k - 1) (by omega); omega
  case fst ih | snd ih | inl ih | inr ih | lam ih => have := ih _ (Nat.le_refl _); omega
  case natOp ha hb | pair ha hb | cons ha hb | app ha hb | letIn ha hb =>
    have := ha _ (Nat.le_refl _); have := hb _ (Nat.le_refl _); omega
  case ite ha hb hc | natCase ha hb hc | natFold ha hb hc | natFoldFun ha hb hc | natFoldStop ha hb hc
     | sumCase ha hb hc | listCase ha hb hc | listFold ha hb hc | listFoldFun ha hb hc | listFoldStop ha hb hc =>
    have := ha _ (Nat.le_refl _); have := hb _ (Nat.le_refl _); have := hc _ (Nat.le_refl _); omega
  all_goals omega

theorem IRExpr.one_le_grown {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) (k : Nat) : 1 ≤ e.grown k := by
  cases e <;> simp only [grown] <;> omega

theorem IRExpr.grown_rename {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) :
    ∀ {Δ : List IRTy} (r : IRRen Δ Γ) (k : Nat), (e.rename r).grown k = e.grown k := by
  induction e <;> intro Δ r k <;> simp only [rename, grown, *]

private theorem add3 {a b c a' b' c' x y z x' y' z' : Nat} (h1 : a ≤ a' + x + x') (h2 : b ≤ b' + y + y')
    (h3 : c ≤ c' + z + z') : a + b + c + 1 ≤ a' + b' + c' + 1 + (x + y + z) + (x' + y' + z') := by omega

/-- What the variables with index `i` and `j` stand for has at most `w` and `v` nodes more than a variable has. If `p` or `q`
    holds, that is known for the places only where a `succ` has room. -/
structure IRSub.Adds (w v i j : Nat) (p q : Bool) {Δ Γ : List IRTy} (σ : IRSub Δ Γ) : Prop where
  at_most : ∀ {B : IRTy} (m : IRMem Γ B) (k : Nat), k ≤ succRoom → (p = true → m.isAt i = true → k ≠ 0) →
    (q = true → m.isAt j = true → k ≠ 0) →
    (σ m).grown k ≤ k + 1 + (if m.isAt i then 1 else 0) * w + (if m.isAt j then 1 else 0) * v

theorem IRSub.Adds.lift {w v i j : Nat} {p q : Bool} {Δ Γ : List IRTy} {X : IRTy} {σ : IRSub Δ Γ} (h : σ.Adds w v i j p q) :
    Adds w v (i + 1) (j + 1) p q (IRSub.lift (B := X) σ) := by
  refine ⟨fun m k hk hp hq => ?_⟩
  cases m with
  | here => exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  | there m => exact Nat.le_trans (Nat.le_of_eq (IRExpr.grown_rename _ _ _)) (h.at_most m k hk hp hq)

/-- The substitution adds at most `w` nodes for each use of `i`, and `v` for each use of `j`. -/
theorem IRExpr.grown_subst_le (w v : Nat) (p q : Bool) {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) :
    ∀ {Δ : List IRTy} (σ : IRSub Δ Γ) (i j k : Nat), σ.Adds w v i j p q → k ≤ succRoom →
      (p = true → e.hasRoom i k = true) → (q = true → e.hasRoom j k = true) →
      (e.subst σ).grown k ≤ e.grown k + e.uses i * w + e.uses j * v := by
  have R := Nat.le_refl succRoom
  have and1 : ∀ {p a b : Bool}, (p = true → (a && b) = true) → p = true → a = true := fun h hp =>
    ((Bool.and_eq_true _ _).mp (h hp)).1
  have and2 : ∀ {p a b : Bool}, (p = true → (a && b) = true) → p = true → b = true := fun h hp =>
    ((Bool.and_eq_true _ _).mp (h hp)).2
  induction e <;> intro Δ σ i j k h hk hp hq <;> simp only [subst, grown, uses, Nat.add_mul] <;>
    simp only [hasRoom] at hp hq
  case var m =>
    refine h.at_most m k hk (fun h1 h2 => ?_) fun h1 h2 => ?_
    · have := hp h1; rw [h2] at this; intro h; rw [ite_eq_left h] at this; cases this
    · have := hq h1; rw [h2] at this; intro h; rw [ite_eq_left h] at this; cases this
  case succ ih => have := ih σ i j (k - 1) h (by omega) hp hq; omega
  case lam ih => have := ih _ _ _ _ h.lift R hp hq; omega
  case fst ih | snd ih | inl ih | inr ih => have := ih σ i j _ h R hp hq; omega
  case letIn he hb => have := he σ i j _ h R (and1 hp) (and1 hq); have := hb _ _ _ _ h.lift R (and2 hp) (and2 hq); omega
  case natOp ha hb | pair ha hb | cons ha hb | app ha hb =>
    have := ha σ i j _ h R (and1 hp) (and1 hq); have := hb σ i j _ h R (and2 hp) (and2 hq); omega
  case ite ha hb hc =>
    exact add3 (ha σ i j _ h R (and1 (and1 hp)) (and1 (and1 hq))) (hb σ i j _ h R (and2 (and1 hp)) (and2 (and1 hq)))
      (hc σ i j _ h R (and2 hp) (and2 hq))
  case sumCase ha hb hc =>
    exact add3 (ha _ _ _ _ h.lift R (and1 (and1 hp)) (and1 (and1 hq))) (hb _ _ _ _ h.lift R (and2 (and1 hp)) (and2 (and1 hq)))
      (hc σ i j _ h R (and2 hp) (and2 hq))
  case natCase ha hb hc | natFoldStop ha hb hc =>
    exact add3 (ha σ i j _ h R (and1 (and1 hp)) (and1 (and1 hq))) (hb _ _ _ _ h.lift R (and2 (and1 hp)) (and2 (and1 hq)))
      (hc σ i j _ h R (and2 hp) (and2 hq))
  case natFold ha hb hc | listCase ha hb hc | listFoldStop ha hb hc =>
    exact add3 (ha σ i j _ h R (and1 (and1 hp)) (and1 (and1 hq)))
      (hb _ _ _ _ h.lift.lift R (and2 (and1 hp)) (and2 (and1 hq))) (hc σ i j _ h R (and2 hp) (and2 hq))
  case natFoldFun ha hb hc | listFold ha hb hc =>
    exact add3 (ha σ i j _ h R (and1 (and1 hp)) (and1 (and1 hq)))
      (hb _ _ _ _ h.lift.lift.lift R (and2 (and1 hp)) (and2 (and1 hq))) (hc σ i j _ h R (and2 hp) (and2 hq))
  case listFoldFun ha hb hc =>
    exact add3 (ha σ i j _ h R (and1 (and1 hp)) (and1 (and1 hq)))
      (hb _ _ _ _ h.lift.lift.lift.lift R (and2 (and1 hp)) (and2 (and1 hq))) (hc σ i j _ h R (and2 hp) (and2 hq))
  all_goals omega

theorem IRExpr.grown_atom {Γ : List IRTy} {A : IRTy} {e : IRExpr Γ A} (h : e.isAtom = true) (k : Nat) : e.grown k ≤ k + 1 := by
  cases e <;> first | cases h; done | (simp only [grown]; omega)

theorem IRExpr.grown_next {Γ : List IRTy} {A : IRTy} {e : IRExpr Γ A} (h : e.isNext = true) {k : Nat} (hk : k ≠ 0) :
    e.grown k ≤ k + 1 := by
  cases e <;> first | cases h; done | skip
  rename_i e; have := grown_atom (e := e) h (k - 1); simp only [grown]; omega

/-- What `goesIn` lets in: where `succ` has room, if `e` is the number after an atom, and everywhere if not. -/
theorem IRExpr.goesIn_adds {Γ Δ : List IRTy} {X A : IRTy} {e : IRExpr Γ X} {b : IRExpr Δ A} {i : Nat}
    (h : e.goesIn b i = true) : ∃ (p : Bool) (w : Nat), (p = true → b.hasRoom i succRoom = true) ∧
      b.uses i * w ≤ e.grown succRoom - 1 ∧ ∀ k, k ≤ succRoom → (p = true → k ≠ 0) → e.grown k ≤ k + 1 + w := by
  have hw : ∀ k, k ≤ succRoom → e.grown k ≤ k + 1 + (e.grown succRoom - 1) := fun k hk => by
    have := e.grown_mono hk; omega
  unfold goesIn at h; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ((h | h) | h) | h
  · exact ⟨false, e.grown succRoom - 1, fun h => (nomatch h), by rw [h, Nat.zero_mul]; exact Nat.zero_le _, fun k hk _ => hw k hk⟩
  · exact ⟨false, 0, fun h => (nomatch h), Nat.zero_le _, fun k _ _ => grown_atom h k⟩
  · exact ⟨false, e.grown succRoom - 1, fun h => (nomatch h), by rw [h.1, Nat.one_mul]; exact Nat.le_refl _, fun k hk _ => hw k hk⟩
  · exact ⟨true, 0, fun _ => h.2, Nat.zero_le _, fun k _ hk => grown_next h.1 (hk rfl)⟩

theorem IRExpr.grown_letS_le {Γ : List IRTy} {X A : IRTy} (e : IRExpr Γ X) (b : IRExpr (X :: Γ) A) :
    (letS e b).grown succRoom ≤ e.grown succRoom + b.grown succRoom + 1 := by
  have he := e.one_le_grown succRoom
  unfold letS; split
  · rename_i h
    obtain ⟨p, w, h1, h2, h3⟩ := goesIn_adds h
    have h4 := b.grown_subst_le w 0 p false (IRSub.one e) 0 0 succRoom ⟨fun m k hk hp _ => by
      cases m with
      | here => show e.grown k ≤ k + 1 + 1 * w + 1 * 0; have := h3 k hk fun h => hp h rfl; omega
      | there m => show k + 1 ≤ k + 1 + 0 * w + 0 * 0; omega⟩ (Nat.le_refl _) h1 fun h => nomatch h
    omega
  · exact Nat.le_refl _

private theorem grown_eta1_le {Γ : List IRTy} {A B : IRTy} (b : IRExpr (A :: Γ) B) {f : IRExpr Γ (.arr A B)}
    (h : b.eta1 = some f) (k : Nat) : f.grown k = k + 1 := by
  unfold IRExpr.eta1 at h; split at h
  · split at h
    · split at h
      · obtain ⟨_, _, rfl⟩ := optMap_some h; rfl
      · cases h
    · cases h
  · cases h

private theorem grown_eta2_le {Γ : List IRTy} {A B C : IRTy} (b : IRExpr (B :: A :: Γ) C)
    {f : IRExpr Γ (.arr A (.arr B C))} (h : b.eta2 = some f) (k : Nat) : f.grown k = k + 1 := by
  unfold IRExpr.eta2 at h; split at h
  · split at h
    · split at h
      · obtain ⟨_, _, rfl⟩ := optMap_some h; rfl
      · cases h
    · cases h
  · cases h

theorem IRExpr.grown_eta_le {Γ : List IRTy} {A B : IRTy} (b : IRExpr (A :: Γ) B) :
    b.eta.grown succRoom ≤ b.grown succRoom + 1 := by
  unfold eta; split <;> split
  · rename_i b _ _ h; have := b.one_le_grown succRoom; rw [grown_eta2_le _ h]; simp only [grown]; omega
  · exact Nat.le_refl _
  · rename_i h; have := b.one_le_grown succRoom; rw [grown_eta1_le _ h]; omega
  · exact Nat.le_refl _

theorem IRExpr.grown_sumS_le {Γ : List IRTy} {A B C : IRTy} (u : IRExpr (A :: Γ) C) (v : IRExpr (B :: Γ) C)
    (s : IRExpr Γ (.sum A B)) :
    (sumS u v s).grown succRoom ≤ u.grown succRoom + v.grown succRoom + s.grown succRoom + 1 := by
  unfold sumS; split
  · split
    · rename_i h1 h2 _ _; subst h1; subst h2
      split
      · show s.grown succRoom ≤ _; omega
      · exact Nat.le_refl _
    · exact Nat.le_refl _
  · exact Nat.le_refl _

theorem IRExpr.grown_natS_le {Γ : List IRTy} {C : IRTy} (z : IRExpr Γ C) (s : IRExpr (.nat :: Γ) C)
    (n : IRExpr Γ .nat) :
    (natS z s n).grown succRoom ≤ z.grown succRoom + s.grown succRoom + n.grown succRoom + 1 := by
  unfold natS; split
  · rename_i h _; subst h; split
    · show n.grown succRoom ≤ _; omega
    · exact Nat.le_refl _
  · exact Nat.le_refl _

theorem IRExpr.grown_appS_le {Γ : List IRTy} {A B : IRTy} (f : IRExpr Γ (.arr A B)) (a : IRExpr Γ A) :
    (appS f a).grown succRoom ≤ f.grown succRoom + a.grown succRoom + 1 := by
  unfold appS; split
  · rename_i b hb
    have h := grown_letS_le a b
    rw [lamBody?_some hb]; simp only [grown]; omega
  · exact Nat.le_refl _

theorem IRExpr.grown_app2S_le {Γ : List IRTy} {A B C : IRTy} (f : IRExpr Γ (.arr A (.arr B C))) (e : IRExpr Γ A)
    (a : IRExpr Γ B) :
    (app2S f e a).grown succRoom ≤ f.grown succRoom + e.grown succRoom + a.grown succRoom + 2 := by
  have one : ∀ g : IRExpr (A :: Γ) (.arr B C),
      (appS (letS e g) a).grown succRoom ≤ g.lam.grown succRoom + e.grown succRoom + a.grown succRoom + 2 := fun g => by
    have h1 := grown_appS_le (letS e g) a; have h2 := grown_letS_le e g
    simp only [grown]; omega
  unfold app2S; split
  · rename_i g hg; rw [lamBody?_some hg]; split
    · rename_i b hb; split
      · rename_i h
        rw [Bool.and_eq_true] at h; rw [lamBody?_some hb]
        have ha := a.one_le_grown succRoom; have he := e.one_le_grown succRoom
        obtain ⟨p, w, h1, h2, h3⟩ := goesIn_adds h.1; obtain ⟨q, v, h4, h5, h6⟩ := goesIn_adds h.2
        have h7 := b.grown_subst_le w v p q (IRSub.two a e) 0 1 succRoom ⟨fun m k hk hp hq => by
          cases m with
          | here => show a.grown k ≤ k + 1 + 1 * w + 0 * v; have := h3 k hk fun h => hp h rfl; omega
          | there m => cases m with
            | here => show e.grown k ≤ k + 1 + 0 * w + 1 * v; have := h6 k hk fun h => hq h rfl; omega
            | there m => show k + 1 ≤ k + 1 + 0 * w + 0 * v; omega⟩ (Nat.le_refl _) h1 h4
        simp only [grown]; omega
      · exact one g
    · exact one g
  · simp only [grown]; omega

/-- `simp` treats a function with two arguments together, so an induction needs the bound for both parts of a call. -/
def IRExpr.ForParts (P : ∀ {Γ : List IRTy} {A : IRTy}, IRExpr Γ A → Prop) {Γ : List IRTy} {A : IRTy} : IRExpr Γ A → Prop
  | .app f u => P f ∧ P u
  | _ => True

theorem IRExpr.grown_fstS_le {Γ : List IRTy} {A B : IRTy} (p : IRExpr Γ (.pair A B)) :
    p.fstS.grown succRoom ≤ p.grown succRoom + 1 := by
  unfold fstS; split
  · split <;> simp only [grown] <;> omega
  · exact Nat.le_refl _

theorem IRExpr.grown_sndS_le {Γ : List IRTy} {A B : IRTy} (p : IRExpr Γ (.pair A B)) :
    p.sndS.grown succRoom ≤ p.grown succRoom + 1 := by
  unfold sndS; split
  · split <;> simp only [grown] <;> omega
  · exact Nat.le_refl _

/-- Simplifying a program does not add nodes to it, when the copies of `succ` that it can still get are counted. -/
theorem IRExpr.simp_grown_le {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) :
    ∀ k, k ≤ succRoom → e.simp.grown k ≤ e.grown k := by
  have R := Nat.le_refl succRoom
  have up : ∀ {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) {k n : Nat}, k ≤ succRoom → e.grown succRoom ≤ n → e.grown k ≤ n :=
    fun e _ _ hk h => Nat.le_trans (e.grown_mono hk) h
  have key : (∀ k, k ≤ succRoom → e.simp.grown k ≤ e.grown k) ∧
      e.ForParts fun e => e.simp.grown succRoom ≤ e.grown succRoom := by
    induction e
    case app f u hf hu =>
      refine ⟨fun k hk => ?_, hf.1 _ R, hu.1 _ R⟩
      have h3 := hu.1 _ R
      cases f with
      | app g e =>
          have h := grown_app2S_le g.simp e.simp u.simp; have h1 := hf.2.1; have h2 := hf.2.2
          refine up _ hk ?_; simp only [simp, grown]; omega
      | _ => exact up _ hk (Nat.le_trans (grown_appS_le _ _) (Nat.succ_le_succ (Nat.add_le_add (hf.1 _ R) h3)))
    case succ ih => exact ⟨fun k hk => Nat.succ_le_succ (ih.1 (k - 1) (by omega)), trivial⟩
    all_goals refine ⟨fun k hk => ?_, trivial⟩
    case var | unitLit | bLit | nLit | nil => all_goals exact Nat.le_refl _
    case natCase z s n ha hb hc =>
      have := grown_natS_le z.simp s.simp n.simp; have := ha.1 _ R; have := hb.1 _ R; have := hc.1 _ R
      refine up _ hk ?_; simp only [simp, grown]; omega
    case sumCase u v s ha hb hc =>
      have := grown_sumS_le u.simp v.simp s.simp; have := ha.1 _ R; have := hb.1 _ R; have := hc.1 _ R
      refine up _ hk ?_; simp only [simp, grown]; omega
    case fst p ih => have := grown_fstS_le p.simp; have := ih.1 _ R; refine up _ hk ?_; simp only [simp, grown]; omega
    case snd p ih => have := grown_sndS_le p.simp; have := ih.1 _ R; refine up _ hk ?_; simp only [simp, grown]; omega
    case lam b ih => have := grown_eta_le b.simp; have := ih.1 _ R; refine up _ hk ?_; simp only [simp, grown]; omega
    case letIn e b he hb =>
      have := grown_letS_le e.simp b.simp; have := he.1 _ R; have := hb.1 _ R
      refine up _ hk ?_; simp only [simp, grown]; omega
    case inl ih | inr ih => have := ih.1 _ R; simp only [simp, grown]; omega
    case natOp ha hb | pair ha hb | cons ha hb => have := ha.1 _ R; have := hb.1 _ R; simp only [simp, grown]; omega
    all_goals (rename_i ha hb hc; have := ha.1 _ R; have := hb.1 _ R; have := hc.1 _ R; simp only [simp, grown]; omega)
  exact key.1

/-- A simplified program is at most twice as large as before. -/
theorem IRExpr.simp_nodes_le {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) : e.simp.nodes ≤ 2 * e.nodes :=
  Nat.le_trans (e.simp.nodes_le_grown _) (Nat.le_trans (e.simp_grown_le _ (Nat.le_refl _)) (e.grown_le _ (Nat.le_refl _)))

/-! ## The pass that makes loops -/

theorem IRExpr.grown_prename {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) :
    ∀ {Δ : List IRTy} {r : IRPRen Δ Γ} {e' : IRExpr Δ A}, e.prename r = some e' → ∀ k, e'.grown k = e.grown k := by
  induction e <;> intro Δ r e' h k
  case unitLit | bLit | nLit | nil => all_goals (cases h; rfl)
  case var => obtain ⟨_, _, rfl⟩ := optMap_some h; rfl
  case succ ih | fst ih | snd ih | inl ih | inr ih | lam ih =>
    all_goals (obtain ⟨_, h1, rfl⟩ := optMap_some h; simp only [grown, ih h1])
  case natOp ha hb | pair ha hb | cons ha hb | app ha hb | letIn ha hb =>
    all_goals (obtain ⟨_, h1, h⟩ := optBind_some h; obtain ⟨_, h2, rfl⟩ := optMap_some h
               simp only [grown, ha h1, hb h2])
  case ite ha hb hc | natCase ha hb hc | natFold ha hb hc | natFoldFun ha hb hc | natFoldStop ha hb hc
     | sumCase ha hb hc | listCase ha hb hc | listFold ha hb hc | listFoldFun ha hb hc | listFoldStop ha hb hc =>
    all_goals (obtain ⟨_, h1, h⟩ := optBind_some h; obtain ⟨_, h2, h⟩ := optBind_some h
               obtain ⟨_, h3, rfl⟩ := optMap_some h
               simp only [grown, ha h1, hb h2, hc h3])

/-- A step in which the recursive calls became variables is not larger than it was. -/
theorem IRExpr.grown_passOn_le {hit : ∀ {Γ : List IRTy} {A : IRTy}, Nat → IRExpr Γ A → Bool} {B : IRTy} {Γ : List IRTy}
    {A : IRTy} (e : IRExpr Γ A) : ∀ {Δ : List IRTy} {r : IRPRen Δ Γ} {d : Nat} {q : IRMem Δ B} {e' : IRExpr Δ A},
      e.passOn hit r d q = some e' → ∀ k, k ≤ succRoom → e'.grown k ≤ e.grown k := by
  have R := Nat.le_refl succRoom
  induction e <;> intro Δ r d q e' h k hk
  case app f a ihf iha =>
    have := f.one_le_grown succRoom; have := a.one_le_grown succRoom
    unfold passOn at h; split at h
    · split at h
      · rename_i hE _; subst hE; cases h; simp only [grown]; omega
      · cases h
    · obtain ⟨_, h1, h⟩ := optBind_some h; obtain ⟨_, h2, rfl⟩ := optMap_some h
      have := ihf h1 _ R; have := iha h2 _ R; simp only [grown]; omega
  case succ ih => obtain ⟨_, h1, rfl⟩ := optMap_some h; exact Nat.succ_le_succ (ih h1 _ (by omega))
  case fst ih | snd ih | inl ih | inr ih =>
    all_goals (obtain ⟨_, h1, rfl⟩ := optMap_some h; have := ih h1 _ R; simp only [grown]; omega)
  case natOp ha hb | pair ha hb | cons ha hb | letIn ha hb =>
    all_goals (obtain ⟨_, h1, h⟩ := optBind_some h; obtain ⟨_, h2, rfl⟩ := optMap_some h
               have := ha h1 _ R; have := hb h2 _ R; simp only [grown]; omega)
  case ite ha hb hc | natCase ha hb hc | sumCase ha hb hc | listCase ha hb hc =>
    all_goals (obtain ⟨_, h1, h⟩ := optBind_some h; obtain ⟨_, h2, h⟩ := optBind_some h
               obtain ⟨_, h3, rfl⟩ := optMap_some h
               have := ha h1 _ R; have := hb h2 _ R; have := hc h3 _ R; simp only [grown]; omega)
  all_goals exact Nat.le_of_eq (grown_prename _ h k)

theorem IRExpr.nodes_of_fits : ∀ (k : Nat) {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A), e.fits k = true → e.nodes < 2 ^ k
  | 0, _, _, _, h => by cases h
  | k + 1, _, _, e, h => by
      have : 1 ≤ 2 ^ k := Nat.two_pow_pos k
      rw [Nat.pow_succ]
      cases e <;> simp only [fits, Bool.and_eq_true] at h <;> simp only [nodes] <;> first
        | omega
        | (have := nodes_of_fits k _ h; omega)
        | (have := nodes_of_fits k _ h.1; have := nodes_of_fits k _ h.2; omega)
        | cases h

theorem IRExpr.grown_foldFrom_le {Γ : List IRTy} {A : IRTy} (z : IRExpr Γ A) (s : IRExpr (A :: .nat :: Γ) A)
    (n : IRExpr Γ .nat) :
    (foldFrom z s n).grown succRoom ≤ z.grown succRoom + s.grown succRoom + n.grown succRoom + 518 := by
  unfold foldFrom; split
  · omega
  · split
    · simp only [grown]; omega
    · rename_i m _ _ h
      have h1 := nodes_of_fits 8 m (by simpa using h); have h2 := m.grown_le _ (Nat.le_refl _)
      have h3 : (2 : Nat) ^ 8 = 256 := rfl
      simp only [grown, weaken1, grown_rename]; omega
  · simp only [grown]; omega

theorem IRExpr.grown_foldPass1_le {Γ : List IRTy} {A B : IRTy} (z : IRExpr Γ (.arr A B))
    (s : IRExpr (A :: .arr A B :: .nat :: Γ) B) (n : IRExpr Γ .nat) :
    (foldPass1 z s n).grown succRoom ≤ z.grown succRoom + s.grown succRoom + n.grown succRoom + 528 := by
  unfold foldPass1; split
  · simp only [grown]; omega
  · rename_i s' h
    split
    · have h1 := grown_passOn_le _ h _ (Nat.le_refl _)
      refine Nat.le_trans (grown_letS_le _ _) ?_
      refine Nat.le_trans (Nat.succ_le_succ (Nat.add_le_add_left (grown_letS_le _ _) _)) ?_
      have h2 := grown_foldFrom_le (.app (.var (.there .here)) (.var .here)) (s'.rename (IRRen.lift (IRRen.lift (IRRen.lift
        fun {_} m => .there (B := .arr A B) (.there (B := .nat) m))))) (.var (.there (.there .here)))
      simp only [grown, weaken1, grown_rename] at h2 ⊢; omega
    · simp only [grown]; omega

theorem IRExpr.grown_foldPass_le {Γ : List IRTy} {A B : IRTy} (z : IRExpr Γ (.arr A B))
    (s : IRExpr (A :: .arr A B :: .nat :: Γ) B) (n : IRExpr Γ .nat) :
    (foldPass z s n).grown succRoom ≤ z.grown succRoom + s.grown succRoom + n.grown succRoom + 532 := by
  have h1 := grown_foldPass1_le z s n
  unfold foldPass; split
  · rename_i A2 B z s
    split
    · omega
    · rename_i hb
      split
      · omega
      · rename_i s' h
        split
        · have h1 := grown_passOn_le _ h _ (Nat.le_refl _)
          refine Nat.le_trans (grown_letS_le _ _) ?_
          refine Nat.le_trans (Nat.succ_le_succ (Nat.add_le_add_left (grown_letS_le _ _) _)) ?_
          have h2 := grown_foldFrom_le (.app (.app (.var (.there (.there .here))) (.var (.there .here))) (.var .here))
            (s'.rename (IRRen.lift (IRRen.lift (IRRen.lift (IRRen.lift
              fun {_} m => .there (B := .arr A (.arr A2 B)) (.there (B := .nat) m))))))
            (.var (.there (.there (.there .here))))
          rw [lamBody?_some hb]
          simp only [grown, weaken1, grown_rename] at h2 ⊢; omega
        · omega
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

theorem IRExpr.natFolds_lt_nodes {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) : e.natFolds < e.nodes := by
  induction e <;> simp only [natFolds, nodes] <;> omega

private theorem add_folds {a b c a' b' c' x y z r k : Nat} (h : r ≤ a' + b' + c' + (k + 1)) (h1 : a' ≤ a + k * x)
    (h2 : b' ≤ b + k * y) (h3 : c' ≤ c + k * z) : r ≤ a + b + c + 1 + k * (x + y + z + 1) := by
  simp only [Nat.mul_add, Nat.mul_one]; omega

/-- Making loops adds at most 531 nodes for each recursion over a number, however the recursions are nested. -/
theorem IRExpr.optIndex_grown_le {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) :
    ∀ k, k ≤ succRoom → e.optIndex.grown k ≤ e.grown k + 531 * e.natFolds := by
  have R := Nat.le_refl succRoom
  induction e <;> intro k hk <;> simp only [optIndex, grown, natFolds]
  case succ ih => have := ih (k - 1) (by omega); omega
  case fst ih | snd ih | inl ih | inr ih | lam ih => have := ih _ R; omega
  case natOp ha hb | pair ha hb | cons ha hb | app ha hb | letIn ha hb => have := ha _ R; have := hb _ R; omega
  case natFold ha hb hc =>
    exact add_folds (Nat.le_trans (grown_mono _ hk) (Nat.le_trans (grown_foldFrom_le _ _ _)
      (Nat.add_le_add_left (by decide) _))) (ha _ R) (hb _ R) (hc _ R)
  case natFoldFun ha hb hc =>
    exact add_folds (Nat.le_trans (grown_mono _ hk) (grown_foldPass_le _ _ _)) (ha _ R) (hb _ R) (hc _ R)
  case ite ha hb hc | natCase ha hb hc | natFoldStop ha hb hc | sumCase ha hb hc | listCase ha hb hc | listFold ha hb hc
     | listFoldFun ha hb hc | listFoldStop ha hb hc =>
    have := ha _ R; have := hb _ R; have := hc _ R; omega
  all_goals omega

/-- Making loops keeps the size below a multiple of the size before. -/
theorem IRExpr.optIndex_nodes_le {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) :
    e.optIndex.nodes ≤ 2 * e.nodes + 531 * e.natFolds := by
  have h1 := e.optIndex.nodes_le_grown succRoom; have h2 := e.optIndex_grown_le _ (Nat.le_refl _)
  have h3 := e.grown_le _ (Nat.le_refl _); omega

end Feijoa.Extract
