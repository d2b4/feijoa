module



@[expose] public section

/-!
# Universe Level Algebra & Sound/Complete Order Decider (`Feijoa.Syntax.Lvl`)

Declaration-level universe level expressions (`zero`, `succ`, `lmax`, `lvar i`),
simultaneous level maps (`lmap`) and list substitutions (`subst`), semantic order
relations (`Le`, `Eqv`, `Lt`, `ListEqv`), normal-form sound+complete deciders
(`leDec_iff`, `eqDec_iff`, `ltDec_iff`, `listEqDec_iff`), constructive counterexample
witnesses (`exists_ne_of_not_eqv`), and binary ground-`eval0` preservation — all
strictly within `[propext, Quot.sound]` (zero `Classical.choice`, zero Mathlib).
-/

namespace Feijoa.Syntax

/-- Universe level expressions (`zero`, `succ`, `lmax`, declaration-scoped `lvar i`). -/
inductive Lvl where
  | zero
  | succ (l : Lvl)
  | lmax (l₁ l₂ : Lvl)
  | lvar (i : Nat)
  deriving DecidableEq, Repr

namespace Lvl

/-- Concrete natural-number level `0, 1, 2, …`. -/
def ofNat : Nat → Lvl
  | 0 => .zero
  | n + 1 => .succ (ofNat n)

instance (n : Nat) : OfNat Lvl n where
  ofNat := ofNat n

/-- Whether every level variable occurring in `l` has index `< u`. -/
def inScope (u : Nat) : Lvl → Bool
  | .zero => true
  | .succ l => l.inScope u
  | .lmax a b => a.inScope u && b.inScope u
  | .lvar i => decide (i < u)

/-- General level-variable substitution map `f : Nat → Lvl`. -/
def lmap (f : Nat → Lvl) : Lvl → Lvl
  | .zero => .zero
  | .succ l => .succ (l.lmap f)
  | .lmax a b => .lmax (a.lmap f) (b.lmap f)
  | .lvar i => f i

/-- Simultaneous level substitution from an instantiation list `lvar i ↦ ls.getD i .zero`. -/
def subst (ls : List Lvl) (l : Lvl) : Lvl :=
  l.lmap (fun i => ls.getD i .zero)

/-- Evaluate `l` under a level-variable assignment `ρ : Nat → Nat`. -/
def eval (ρ : Nat → Nat) : Lvl → Nat
  | .zero => 0
  | .succ l => l.eval ρ + 1
  | .lmax a b => max (a.eval ρ) (b.eval ρ)
  | .lvar i => ρ i

/-- Ground evaluation assigning `0` to any free level variable (exact on `inScope 0` levels). -/
def eval0 (l : Lvl) : Nat := l.eval (fun _ => 0)

@[simp] theorem eval_zero (ρ : Nat → Nat) : eval ρ .zero = 0 := rfl
@[simp] theorem eval_succ (ρ : Nat → Nat) (l : Lvl) : eval ρ (.succ l) = l.eval ρ + 1 := rfl
@[simp] theorem eval_lmax (ρ : Nat → Nat) (a b : Lvl) :
    eval ρ (.lmax a b) = max (a.eval ρ) (b.eval ρ) := rfl
@[simp] theorem eval_lvar (ρ : Nat → Nat) (i : Nat) : eval ρ (.lvar i) = ρ i := rfl

@[simp] theorem eval0_zero : eval0 .zero = 0 := rfl
@[simp] theorem eval0_succ (l : Lvl) : eval0 (.succ l) = l.eval0 + 1 := rfl
@[simp] theorem eval0_lmax (a b : Lvl) : eval0 (.lmax a b) = max a.eval0 b.eval0 := rfl

theorem eval_ofNat (ρ : Nat → Nat) : ∀ n : Nat, (ofNat n).eval ρ = n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (eval_ofNat ρ n)

@[simp] theorem eval0_ofNat (n : Nat) : (ofNat n).eval0 = n :=
  eval_ofNat (fun _ => 0) n

theorem lmap_id : ∀ l : Lvl, l.lmap .lvar = l
  | .zero => rfl
  | .succ l => congrArg succ (lmap_id l)
  | .lmax a b => by simp only [lmap, lmap_id a, lmap_id b]
  | .lvar _ => rfl

theorem lmap_comp (g f : Nat → Lvl) :
    ∀ l : Lvl, (l.lmap f).lmap g = l.lmap (fun i => (f i).lmap g)
  | .zero => rfl
  | .succ l => congrArg succ (lmap_comp g f l)
  | .lmax a b => by simp only [lmap, lmap_comp g f a, lmap_comp g f b]
  | .lvar _ => rfl

theorem lmap_ofNat (f : Nat → Lvl) : ∀ n : Nat, (ofNat n).lmap f = ofNat n
  | 0 => rfl
  | n + 1 => congrArg succ (lmap_ofNat f n)

theorem subst_ofNat (ls : List Lvl) (n : Nat) : (ofNat n).subst ls = ofNat n :=
  lmap_ofNat _ n

theorem lmap_subst (f : Nat → Lvl) (ls : List Lvl) (l : Lvl) :
    (l.subst ls).lmap f = l.subst (ls.map (lmap f)) := by
  simp only [subst, lmap_comp]
  have hfn : (fun i => (ls.getD i .zero).lmap f) = (fun i => (ls.map (lmap f)).getD i .zero) := by
    funext i
    simp only [List.getD, List.getElem?_map]
    cases ls[i]? <;> rfl
  rw [hfn]

theorem subst_comp (ls₂ ls₁ : List Lvl) (l : Lvl) :
    (l.subst ls₁).subst ls₂ = l.subst (ls₁.map (subst ls₂)) :=
  lmap_subst (fun i => ls₂.getD i .zero) ls₁ l

theorem eval_lmap (ρ : Nat → Nat) (f : Nat → Lvl) :
    ∀ l : Lvl, (l.lmap f).eval ρ = l.eval (fun i => (f i).eval ρ)
  | .zero => rfl
  | .succ l => congrArg (· + 1) (eval_lmap ρ f l)
  | .lmax a b => by simp only [lmap, eval, eval_lmap ρ f a, eval_lmap ρ f b]
  | .lvar _ => rfl

theorem eval_subst (ρ : Nat → Nat) (ls : List Lvl) (l : Lvl) :
    (l.subst ls).eval ρ = l.eval (fun i => (ls.getD i .zero).eval ρ) :=
  eval_lmap ρ _ l

theorem eval_mono {ρ₁ ρ₂ : Nat → Nat} (h : ∀ i, ρ₁ i ≤ ρ₂ i) :
    ∀ l : Lvl, l.eval ρ₁ ≤ l.eval ρ₂
  | .zero => Nat.le_refl 0
  | .succ l => Nat.succ_le_succ (eval_mono h l)
  | .lmax a b => Nat.max_le.mpr
      ⟨Nat.le_trans (eval_mono h a) (Nat.le_max_left _ _),
       Nat.le_trans (eval_mono h b) (Nat.le_max_right _ _)⟩
  | .lvar i => h i

theorem eval_eq_of_inScope {u : Nat} {ρ₁ ρ₂ : Nat → Nat} (h : ∀ i, i < u → ρ₁ i = ρ₂ i)
    (l : Lvl) : l.inScope u = true → l.eval ρ₁ = l.eval ρ₂ := by
  induction l with
  | zero => intro _; rfl
  | succ l ih => intro hs; exact congrArg (· + 1) (ih hs)
  | lmax a b iha ihb =>
      intro hs
      simp only [inScope, Bool.and_eq_true] at hs
      simp only [eval, iha hs.1, ihb hs.2]
  | lvar i =>
      intro hs
      simp only [inScope, decide_eq_true_eq] at hs
      exact h i hs

theorem inScope_ofNat (u : Nat) : ∀ n : Nat, (ofNat n).inScope u = true
  | 0 => rfl
  | n + 1 => inScope_ofNat u n

theorem inScope_mono {u₁ u₂ : Nat} (hle : u₁ ≤ u₂) (l : Lvl) :
    l.inScope u₁ = true → l.inScope u₂ = true := by
  induction l with
  | zero => intro _; rfl
  | succ l ih => exact ih
  | lmax a b iha ihb =>
      intro hs
      simp only [inScope, Bool.and_eq_true] at hs ⊢
      exact ⟨iha hs.1, ihb hs.2⟩
  | lvar i =>
      intro hs
      simp only [inScope, decide_eq_true_eq] at hs ⊢
      exact Nat.lt_of_lt_of_le hs hle

theorem inScope_lmap {u k : Nat} {f : Nat → Lvl}
    (hf : ∀ i, i < u → (f i).inScope k = true) (l : Lvl) :
    l.inScope u = true → (l.lmap f).inScope k = true := by
  induction l with
  | zero => intro _; rfl
  | succ l ih => exact ih
  | lmax a b iha ihb =>
      intro hs
      simp only [inScope, Bool.and_eq_true] at hs
      simp only [lmap, inScope, Bool.and_eq_true]
      exact ⟨iha hs.1, ihb hs.2⟩
  | lvar i =>
      intro hs
      simp only [inScope, decide_eq_true_eq] at hs
      exact hf i hs

theorem inScope_subst {u k : Nat} {ls : List Lvl}
    (hls : ∀ l ∈ ls, l.inScope k = true) (l : Lvl) :
    l.inScope u = true → (l.subst ls).inScope k = true :=
  inScope_lmap (fun i _ => by
    simp only [List.getD]
    cases h : ls[i]? with
    | none => rfl
    | some l' => exact hls l' (List.mem_of_getElem? h)) l

theorem lmap_eq_of_inScope {u : Nat} {f₁ f₂ : Nat → Lvl} (h : ∀ i, i < u → f₁ i = f₂ i)
    (l : Lvl) : l.inScope u = true → l.lmap f₁ = l.lmap f₂ := by
  induction l with
  | zero => intro _; rfl
  | succ l ih => intro hs; exact congrArg succ (ih hs)
  | lmax a b iha ihb =>
      intro hs
      simp only [inScope, Bool.and_eq_true] at hs
      simp only [lmap, iha hs.1, ihb hs.2]
  | lvar i =>
      intro hs
      simp only [inScope, decide_eq_true_eq] at hs
      exact h i hs

theorem subst_nil_of_inScope0 {l : Lvl} (h : l.inScope 0 = true) : l.subst [] = l := by
  calc l.subst [] = l.lmap .lvar := lmap_eq_of_inScope (fun _ hi => absurd hi (Nat.not_lt_zero _)) l h
    _ = l := lmap_id l

/-- Standard identity level instantiation `[lvar 0, ..., lvar (u - 1)]`. -/
def idList (u : Nat) : List Lvl :=
  (List.range u).map .lvar

theorem idList_length (u : Nat) : (idList u).length = u := by
  simp [idList]

theorem idList_getD {u i : Nat} (hi : i < u) : (idList u).getD i .zero = .lvar i := by
  simp only [idList, List.getD, List.getElem?_map, List.getElem?_range hi, Option.map_some,
    Option.getD_some]

theorem subst_idList {u : Nat} {l : Lvl} (h : l.inScope u = true) : l.subst (idList u) = l := by
  calc l.subst (idList u) = l.lmap .lvar :=
        lmap_eq_of_inScope (fun i hi => idList_getD hi) l h
    _ = l := lmap_id l

/-! ## Semantic Level Order, Equality & Strict Inequality -/

/-- Semantic level inequality `a ≤ b` across all level-variable assignments `ρ : Nat → Nat`. -/
def Le (a b : Lvl) : Prop := ∀ ρ : Nat → Nat, a.eval ρ ≤ b.eval ρ

/-- Semantic level equality `a = b` across all level-variable assignments `ρ : Nat → Nat`. -/
def Eqv (a b : Lvl) : Prop := ∀ ρ : Nat → Nat, a.eval ρ = b.eval ρ

/-- Semantic strict level inequality `a < b` across all level-variable assignments `ρ : Nat → Nat`. -/
def Lt (a b : Lvl) : Prop := ∀ ρ : Nat → Nat, a.eval ρ < b.eval ρ

theorem Le.refl (a : Lvl) : Le a a := fun _ => Nat.le_refl _
theorem Le.trans {a b c : Lvl} (h1 : Le a b) (h2 : Le b c) : Le a c :=
  fun ρ => Nat.le_trans (h1 ρ) (h2 ρ)
theorem Le.lmap {a b : Lvl} (h : Le a b) (f : Nat → Lvl) : Le (a.lmap f) (b.lmap f) := by
  intro ρ; rw [eval_lmap, eval_lmap]; exact h _
theorem Le.subst {a b : Lvl} (h : Le a b) (ls : List Lvl) : Le (a.subst ls) (b.subst ls) :=
  h.lmap _

theorem Eqv.refl (a : Lvl) : Eqv a a := fun _ => rfl
theorem Eqv.symm {a b : Lvl} (h : Eqv a b) : Eqv b a := fun ρ => (h ρ).symm
theorem Eqv.trans {a b c : Lvl} (h1 : Eqv a b) (h2 : Eqv b c) : Eqv a c :=
  fun ρ => (h1 ρ).trans (h2 ρ)
theorem Eqv.lmap {a b : Lvl} (h : Eqv a b) (f : Nat → Lvl) : Eqv (a.lmap f) (b.lmap f) := by
  intro ρ; rw [eval_lmap, eval_lmap]; exact h _
theorem Eqv.lmap_cong {f g : Nat → Lvl} (h : ∀ i, Eqv (f i) (g i)) (a : Lvl) :
    Eqv (a.lmap f) (a.lmap g) := by
  intro ρ
  induction a with
  | zero => rfl
  | succ a ih => exact congrArg (· + 1) ih
  | lmax _ _ iha ihb => show Nat.max _ _ = Nat.max _ _; rw [iha, ihb]
  | lvar i => exact h i ρ
theorem Eqv.subst {a b : Lvl} (h : Eqv a b) (ls : List Lvl) : Eqv (a.subst ls) (b.subst ls) :=
  h.lmap _
theorem Eqv.iff_le {a b : Lvl} : Eqv a b ↔ Le a b ∧ Le b a :=
  ⟨fun h => ⟨fun ρ => Nat.le_of_eq (h ρ), fun ρ => Nat.le_of_eq (h ρ).symm⟩,
   fun ⟨h1, h2⟩ ρ => Nat.le_antisymm (h1 ρ) (h2 ρ)⟩
theorem Eqv.succ_cong {a b : Lvl} (h : Eqv a b) : Eqv (.succ a) (.succ b) :=
  fun ρ => congrArg (· + 1) (h ρ)
theorem Eqv.succ_pred_inj {a b : Lvl} (h : Eqv (.succ a) (.succ b)) : Eqv a b :=
  fun ρ => Nat.succ.inj (h ρ)
theorem Eqv.lmax_cong {a₁ a₂ b₁ b₂ : Lvl} (ha : Eqv a₁ a₂) (hb : Eqv b₁ b₂) :
    Eqv (.lmax a₁ b₁) (.lmax a₂ b₂) :=
  fun ρ => by simp only [eval_lmax, ha ρ, hb ρ]
theorem Eqv.lmax_self (l : Lvl) : Eqv (.lmax l l) l :=
  fun ρ => by simp [eval_lmax]
theorem Eqv.lmax_comm (a b : Lvl) : Eqv (.lmax a b) (.lmax b a) :=
  fun ρ => by simp only [eval_lmax]; omega
theorem Eqv.succ_lmax (a b : Lvl) : Eqv (.succ (.lmax a b)) (.lmax (.succ a) (.succ b)) :=
  fun ρ => by simp only [eval_succ, eval_lmax]; omega

theorem Lt.lmap {a b : Lvl} (h : Lt a b) (f : Nat → Lvl) : Lt (a.lmap f) (b.lmap f) := by
  intro ρ; rw [eval_lmap, eval_lmap]; exact h _
theorem Lt.subst {a b : Lvl} (h : Lt a b) (ls : List Lvl) : Lt (a.subst ls) (b.subst ls) :=
  h.lmap _
theorem Lt.iff_succ_le {a b : Lvl} : Lt a b ↔ Le (.succ a) b :=
  ⟨fun h ρ => h ρ, fun h ρ => h ρ⟩
theorem Lt.succ_self (l : Lvl) : Lt l (.succ l) :=
  fun ρ => Nat.lt_succ_self (l.eval ρ)
theorem Lt.succ_right {j l : Lvl} (h : Lt j l) : Lt j (.succ l) :=
  fun ρ => Nat.lt_succ_of_lt (h ρ)
theorem Lt.of_eqv {j₁ j₂ l₁ l₂ : Lvl} (hlt : Lt j₁ l₁) (hj : Eqv j₁ j₂) (hl : Eqv l₁ l₂) :
    Lt j₂ l₂ :=
  fun ρ => by rw [← hj ρ, ← hl ρ]; exact hlt ρ
theorem Lt.ofNat_iff {j l : Nat} : Lt (ofNat j) (ofNat l) ↔ j < l :=
  ⟨fun h => by have := h (fun _ => 0); simpa only [eval_ofNat] using this,
   fun h ρ => by simpa only [eval_ofNat] using h⟩

/-- Pointwise semantic equality on level argument lists (Mathlib-free). -/
inductive ListEqv : List Lvl → List Lvl → Prop where
  | nil : ListEqv [] []
  | cons {a b : Lvl} {as bs : List Lvl} : Eqv a b → ListEqv as bs → ListEqv (a :: as) (b :: bs)

theorem ListEqv.refl : ∀ ls : List Lvl, ListEqv ls ls
  | [] => .nil
  | a :: as => .cons (.refl a) (ListEqv.refl as)

theorem ListEqv.symm : ∀ {ls₁ ls₂ : List Lvl}, ListEqv ls₁ ls₂ → ListEqv ls₂ ls₁
  | _, _, .nil => .nil
  | _, _, .cons h hr => .cons h.symm hr.symm

theorem ListEqv.trans : ∀ {ls₁ ls₂ ls₃ : List Lvl},
    ListEqv ls₁ ls₂ → ListEqv ls₂ ls₃ → ListEqv ls₁ ls₃
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h1 hr1, .cons h2 hr2 => .cons (h1.trans h2) (hr1.trans hr2)

theorem ListEqv.length_eq : ∀ {ls₁ ls₂ : List Lvl}, ListEqv ls₁ ls₂ → ls₁.length = ls₂.length
  | _, _, .nil => rfl
  | _, _, .cons _ hr => congrArg (· + 1) hr.length_eq

theorem ListEqv.lmap {ls₁ ls₂ : List Lvl} (h : ListEqv ls₁ ls₂) (f : Nat → Lvl) :
    ListEqv (ls₁.map (Lvl.lmap f)) (ls₂.map (Lvl.lmap f)) := by
  induction h with
  | nil => exact .nil
  | cons hab _ ih => exact .cons (hab.lmap f) ih

theorem ListEqv.map_cong {f g : Nat → Lvl} (h : ∀ i, Eqv (f i) (g i)) :
    ∀ ls : List Lvl, ListEqv (ls.map (Lvl.lmap f)) (ls.map (Lvl.lmap g))
  | [] => .nil
  | a :: as => .cons (Eqv.lmap_cong h a) (ListEqv.map_cong h as)

theorem ListEqv.getD_eqv : ∀ {ls₁ ls₂ : List Lvl}, ListEqv ls₁ ls₂ → ∀ i : Nat,
    Eqv (ls₁.getD i .zero) (ls₂.getD i .zero)
  | _, _, .nil, _ => .refl .zero
  | _, _, .cons hab _, 0 => hab
  | _, _, .cons _ hr, i + 1 => hr.getD_eqv i

/-! ## Sound & Complete Normal-Form Order Decider (`leDec`, `eqDec`, `ltDec`, `listEqDec`) -/

/-- Normal form `(c, vs)` denoting `max c (max_{(i, k) ∈ vs} (ρ i + k))`. -/
def nf : Lvl → Nat × List (Nat × Nat)
  | .zero => (0, [])
  | .succ l =>
      let p := l.nf
      (p.1 + 1, p.2.map fun ik => (ik.1, ik.2 + 1))
  | .lmax a b =>
      let pa := a.nf
      let pb := b.nf
      (max pa.1 pb.1, pa.2 ++ pb.2)
  | .lvar i => (0, [(i, 0)])

def evalVars (ρ : Nat → Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (i, k) :: rest => max (ρ i + k) (evalVars ρ rest)

def evalNf (ρ : Nat → Nat) (p : Nat × List (Nat × Nat)) : Nat :=
  max p.1 (evalVars ρ p.2)

private theorem evalVars_map_succ (ρ : Nat → Nat) :
    ∀ (vs : List (Nat × Nat)) (c : Nat),
      max (c + 1) (evalVars ρ (vs.map fun ik => (ik.1, ik.2 + 1))) =
      max c (evalVars ρ vs) + 1
  | [], c => by simp [evalVars]
  | (i, k) :: rest, c => by
      simp only [List.map, evalVars]
      have ih := evalVars_map_succ ρ rest c
      omega

private theorem evalVars_append (ρ : Nat → Nat) :
    ∀ (v1 v2 : List (Nat × Nat)),
      evalVars ρ (v1 ++ v2) = max (evalVars ρ v1) (evalVars ρ v2)
  | [], v2 => by simp [evalVars]
  | (i, k) :: rest, v2 => by
      simp only [List.cons_append, evalVars, evalVars_append ρ rest v2]
      omega

theorem evalNf_nf (ρ : Nat → Nat) : ∀ l : Lvl, evalNf ρ l.nf = l.eval ρ
  | .zero => rfl
  | .succ l => by
      simp only [nf, evalNf, eval]
      rw [evalVars_map_succ, ← evalNf, evalNf_nf]
  | .lmax a b => by
      simp only [nf, evalNf, eval, evalVars_append]
      have ha := evalNf_nf ρ a
      have hb := evalNf_nf ρ b
      simp only [evalNf] at ha hb
      omega
  | .lvar i => by simp [nf, evalNf, evalVars, eval]

private theorem evalVars_ge_mem {ρ : Nat → Nat} :
    ∀ {vs : List (Nat × Nat)} {i k : Nat},
      (i, k) ∈ vs → ρ i + k ≤ evalVars ρ vs
  | (j, m) :: rest, i, k, h => by
      simp only [evalVars]
      cases h with
      | head => exact Nat.le_max_left _ _
      | tail _ ht => exact Nat.le_trans (evalVars_ge_mem ht) (Nat.le_max_right _ _)

private theorem evalVars_le_of_all {ρ : Nat → Nat} {B : Nat} :
    ∀ {vs : List (Nat × Nat)},
      (∀ ik ∈ vs, ρ ik.1 + ik.2 ≤ B) → evalVars ρ vs ≤ B
  | [], _ => Nat.zero_le B
  | (i, k) :: rest, h => by
      simp only [evalVars]
      exact Nat.max_le.mpr
        ⟨h (i, k) List.mem_cons_self,
         evalVars_le_of_all (fun ik hm => h ik (List.mem_cons_of_mem _ hm))⟩

private theorem evalVars_le_spike {i M B : Nat} :
    ∀ {vs : List (Nat × Nat)},
      (∀ p ∈ vs, p.1 = i → p.2 ≤ B) →
      (∀ p ∈ vs, p.1 ≠ i → p.2 ≤ M + B) →
      evalVars (fun j => if j = i then M else 0) vs ≤ M + B
  | [], _, _ => Nat.zero_le _
  | (j, m) :: rest, hi, hne => by
      simp only [evalVars]
      refine Nat.max_le.mpr ⟨?_, evalVars_le_spike
        (fun p hp => hi p (List.mem_cons_of_mem _ hp))
        (fun p hp => hne p (List.mem_cons_of_mem _ hp))⟩
      by_cases hj : j = i
      · subst hj
        simp only [ite_true]
        exact Nat.add_le_add_left (hi (j, m) List.mem_cons_self rfl) M
      · simp only [hj, ite_false, Nat.zero_add]
        exact hne (j, m) List.mem_cons_self hj

/-- Constant floor `b.eval (fun _ => 0)`. -/
def floorVars : List (Nat × Nat) → Nat
  | [] => 0
  | (_, k) :: rest => max k (floorVars rest)

private theorem floorVars_eq_evalVars0 :
    ∀ vs : List (Nat × Nat), floorVars vs = evalVars (fun _ => 0) vs
  | [] => rfl
  | (_, k) :: rest => by simp [floorVars, evalVars, floorVars_eq_evalVars0 rest]

private theorem floorVars_ge_mem :
    ∀ {vs : List (Nat × Nat)} {i k : Nat}, (i, k) ∈ vs → k ≤ floorVars vs
  | (j, m) :: rest, i, k, h => by
      simp only [floorVars]
      cases h with
      | head => exact Nat.le_max_left _ _
      | tail _ ht => exact Nat.le_trans (floorVars_ge_mem ht) (Nat.le_max_right _ _)

/-- Exact decidable level order `a ≤ b` across all `ρ : Nat → Nat`. -/
def leDec (a b : Lvl) : Bool :=
  let pa := a.nf
  let pb := b.nf
  let floorB := max pb.1 (floorVars pb.2)
  Nat.ble pa.1 floorB &&
    pa.2.all (fun ik => pb.2.any (fun jm => Nat.beq ik.1 jm.1 && Nat.ble ik.2 jm.2))

/-- Exact decidable semantic level equality `a = b`. -/
def eqDec (a b : Lvl) : Bool := leDec a b && leDec b a

/-- Exact decidable strict level inequality `a < b`. -/
def ltDec (a b : Lvl) : Bool := leDec (.succ a) b

/-- Exact decidable pointwise semantic level-list equality. -/
def listEqDec : List Lvl → List Lvl → Bool
  | [], [] => true
  | a :: as, b :: bs => eqDec a b && listEqDec as bs
  | _, _ => false

theorem leDec_sound {a b : Lvl} (h : leDec a b = true) : Le a b := by
  intro ρ
  rw [← evalNf_nf ρ a, ← evalNf_nf ρ b]
  simp only [leDec, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨hc, hvs⟩ := h
  simp only [evalNf]
  refine Nat.max_le.mpr ⟨?_, ?_⟩
  · have hfl : max b.nf.1 (floorVars b.nf.2) = evalNf (fun _ => 0) b.nf := by
      simp only [evalNf, floorVars_eq_evalVars0]
    have h0 : evalNf (fun _ => 0) b.nf ≤ evalNf ρ b.nf := by
      rw [evalNf_nf, evalNf_nf]; exact eval_mono (fun _ => Nat.zero_le _) b
    exact Nat.le_trans hc (hfl ▸ h0)
  · refine evalVars_le_of_all ?_
    intro ik hik
    obtain ⟨jm, hjm, hjeq, hkjm⟩ := hvs ik hik
    rw [hjeq]
    exact Nat.le_trans (Nat.add_le_add_left hkjm (ρ jm.1))
      (Nat.le_trans (evalVars_ge_mem hjm) (Nat.le_max_right _ _))

theorem leDec_complete {a b : Lvl} (h : Le a b) : leDec a b = true := by
  simp only [leDec, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, List.all_eq_true, List.any_eq_true]
  constructor
  · have h0 := h (fun _ => 0)
    rw [← evalNf_nf _ a, ← evalNf_nf _ b] at h0
    simp only [evalNf, ← floorVars_eq_evalVars0] at h0
    exact Nat.le_trans (Nat.le_max_left _ _) h0
  · intro ik hik
    by_cases hex : ∃ jm ∈ b.nf.2, ik.1 = jm.1 ∧ ik.2 ≤ jm.2
    · exact hex
    · exfalso
      let floorB := max b.nf.1 (floorVars b.nf.2)
      let M := floorB + ik.2 + 1
      let ρ : Nat → Nat := fun j => if j = ik.1 then M else 0
      have hρ := h ρ
      rw [← evalNf_nf ρ a, ← evalNf_nf ρ b] at hρ
      have hLHS : M + ik.2 ≤ evalNf ρ a.nf := by
        simp only [evalNf]
        have h1 : ρ ik.1 + ik.2 ≤ evalVars ρ a.nf.2 := evalVars_ge_mem hik
        have h2 : ρ ik.1 = M := by simp [ρ]
        rw [h2] at h1
        exact Nat.le_trans h1 (Nat.le_max_right _ _)
      by_cases hk0 : ik.2 = 0
      · have hRHS : evalNf ρ b.nf ≤ floorB := by
          simp only [evalNf]
          refine Nat.max_le.mpr ⟨Nat.le_max_left _ _, ?_⟩
          refine evalVars_le_of_all ?_
          intro jm hjm
          by_cases hje : jm.1 = ik.1
          · exfalso; exact hex ⟨jm, hjm, hje.symm, by omega⟩
          · simp only [ρ, hje, ite_false, Nat.zero_add]
            exact Nat.le_trans (floorVars_ge_mem hjm) (Nat.le_max_right _ _)
        omega
      · have hRHS : evalNf ρ b.nf ≤ M + (ik.2 - 1) := by
          simp only [evalNf]
          have hb1 : b.nf.1 ≤ floorB := Nat.le_max_left _ _
          refine Nat.max_le.mpr ⟨by omega, ?_⟩
          refine evalVars_le_spike ?_ ?_
          · intro jm hjm hje
            have hnot : ¬ (ik.2 ≤ jm.2) := fun hle => hex ⟨jm, hjm, hje.symm, hle⟩
            omega
          · intro jm hjm _
            have hf : jm.2 ≤ floorB := Nat.le_trans (floorVars_ge_mem hjm) (Nat.le_max_right _ _)
            omega
        omega

theorem leDec_iff (a b : Lvl) : leDec a b = true ↔ Le a b :=
  ⟨leDec_sound, leDec_complete⟩

theorem eqDec_iff (a b : Lvl) : eqDec a b = true ↔ Eqv a b := by
  simp only [eqDec, Bool.and_eq_true, leDec_iff, Eqv.iff_le]

theorem ltDec_iff (a b : Lvl) : ltDec a b = true ↔ Lt a b := by
  simp only [ltDec, leDec_iff, Lt.iff_succ_le]

theorem listEqDec_iff : ∀ ls₁ ls₂ : List Lvl, listEqDec ls₁ ls₂ = true ↔ ListEqv ls₁ ls₂
  | [], [] => ⟨fun _ => .nil, fun _ => rfl⟩
  | [], _ :: _ => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | _ :: _, [] => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | a :: as, b :: bs => by
      simp only [listEqDec, Bool.and_eq_true, eqDec_iff, listEqDec_iff as bs]
      exact ⟨fun ⟨h1, h2⟩ => .cons h1 h2, fun h => by cases h; exact ⟨‹_›, ‹_›⟩⟩

/-! ## Constructive Counterexample Witness & Binary Ground-`eval0` Bridge -/

private def findFailingVar (b : Lvl) : List (Nat × Nat) → Option (Nat × Nat)
  | [] => none
  | ik :: rest =>
      if b.nf.2.any (fun jm => Nat.beq ik.1 jm.1 && Nat.ble ik.2 jm.2) then
        findFailingVar b rest
      else some ik

private theorem findFailingVar_some {b : Lvl} :
    ∀ {vs : List (Nat × Nat)} {ik : Nat × Nat},
      findFailingVar b vs = some ik →
      ik ∈ vs ∧ ∀ jm ∈ b.nf.2, ¬ (ik.1 = jm.1 ∧ ik.2 ≤ jm.2)
  | [], _, h => nomatch h
  | x :: rest, ik, h => by
      simp only [findFailingVar] at h
      split at h
      · obtain ⟨hm, hno⟩ := findFailingVar_some h
        exact ⟨List.mem_cons_of_mem _ hm, hno⟩
      · next hfalse =>
          cases h
          refine ⟨List.mem_cons_self, fun jm hjm ⟨h1, h2⟩ => ?_⟩
          apply hfalse
          rw [List.any_eq_true]
          exact ⟨jm, hjm, by simp [h1, h2]⟩

private theorem findFailingVar_none {b : Lvl} :
    ∀ {vs : List (Nat × Nat)},
      findFailingVar b vs = none →
      vs.all (fun ik => b.nf.2.any (fun jm => Nat.beq ik.1 jm.1 && Nat.ble ik.2 jm.2)) = true
  | [], _ => rfl
  | x :: rest, h => by
      simp only [findFailingVar] at h
      split at h
      · next htrue =>
          simp only [List.all_cons, htrue, Bool.true_and]
          exact findFailingVar_none h
      · cases h

theorem exists_gt_of_not_le {a b : Lvl} (h : ¬ Le a b) : ∃ ρ : Nat → Nat, b.eval ρ < a.eval ρ := by
  have hf : leDec a b = false := by
    cases hd : leDec a b with
    | false => rfl
    | true => exact absurd (leDec_sound hd) h
  unfold leDec at hf
  dsimp only at hf
  let floorB := max b.nf.1 (floorVars b.nf.2)
  cases hc : Nat.ble a.nf.1 floorB with
  | false =>
      refine ⟨fun _ => 0, ?_⟩
      rw [← evalNf_nf _ a, ← evalNf_nf _ b]
      simp only [evalNf, ← floorVars_eq_evalVars0]
      have hlt : floorB < a.nf.1 := by
        have : ¬ a.nf.1 ≤ floorB := fun hle => by rw [Nat.ble_eq_true_of_le hle] at hc; cases hc
        omega
      have ha : a.nf.1 ≤ max a.nf.1 (floorVars a.nf.2) := Nat.le_max_left _ _
      exact Nat.lt_of_lt_of_le hlt ha
  | true =>
      change (Nat.ble a.nf.1 floorB && _) = false at hf
      rw [hc, Bool.true_and] at hf
      cases hfind : findFailingVar b a.nf.2 with
      | none =>
          have hall := findFailingVar_none hfind
          rw [hall] at hf; cases hf
      | some ik =>
          obtain ⟨hik, hno⟩ := findFailingVar_some hfind
          let M := floorB + ik.2 + 1
          let ρ : Nat → Nat := fun j => if j = ik.1 then M else 0
          refine ⟨ρ, ?_⟩
          rw [← evalNf_nf ρ a, ← evalNf_nf ρ b]
          have hLHS : M + ik.2 ≤ evalNf ρ a.nf := by
            simp only [evalNf]
            have h1 : ρ ik.1 + ik.2 ≤ evalVars ρ a.nf.2 := evalVars_ge_mem hik
            have h2 : ρ ik.1 = M := by simp [ρ]
            rw [h2] at h1
            exact Nat.le_trans h1 (Nat.le_max_right _ _)
          by_cases hk0 : ik.2 = 0
          · have hRHS : evalNf ρ b.nf ≤ floorB := by
              simp only [evalNf]
              refine Nat.max_le.mpr ⟨Nat.le_max_left _ _, ?_⟩
              refine evalVars_le_of_all ?_
              intro jm hjm
              by_cases hje : jm.1 = ik.1
              · exact absurd ⟨hje.symm, by omega⟩ (hno jm hjm)
              · simp only [ρ, hje, ite_false, Nat.zero_add]
                exact Nat.le_trans (floorVars_ge_mem hjm) (Nat.le_max_right _ _)
            omega
          · have hRHS : evalNf ρ b.nf ≤ M + (ik.2 - 1) := by
              simp only [evalNf]
              have hb1 : b.nf.1 ≤ floorB := Nat.le_max_left _ _
              refine Nat.max_le.mpr ⟨by omega, ?_⟩
              refine evalVars_le_spike ?_ ?_
              · intro jm hjm hje
                have hnot : ¬ (ik.2 ≤ jm.2) := fun hle => hno jm hjm ⟨hje.symm, hle⟩
                omega
              · intro jm hjm _
                have hf2 : jm.2 ≤ floorB := Nat.le_trans (floorVars_ge_mem hjm) (Nat.le_max_right _ _)
                omega
            omega

theorem exists_ne_of_not_eqv {a b : Lvl} (h : ¬ Eqv a b) : ∃ ρ : Nat → Nat, a.eval ρ ≠ b.eval ρ := by
  cases h1 : leDec a b with
  | false =>
      have hnot : ¬ Le a b := fun hle => by rw [leDec_complete hle] at h1; cases h1
      obtain ⟨ρ, hlt⟩ := exists_gt_of_not_le hnot
      exact ⟨ρ, by omega⟩
  | true =>
      have hnot : ¬ Le b a := fun hle => h (Eqv.iff_le.mpr ⟨leDec_sound h1, hle⟩)
      obtain ⟨ρ, hlt⟩ := exists_gt_of_not_le hnot
      exact ⟨ρ, by omega⟩

/-- Two ground level maps that agree pointwise on `eval0` (used by `Feijoa.Model.Interp`). -/
def GroundPair (f₁ f₂ : Nat → Lvl) : Prop :=
  ∀ i : Nat, (f₁ i).inScope 0 = true ∧ (f₂ i).inScope 0 = true ∧ (f₁ i).eval0 = (f₂ i).eval0

theorem GroundPair.of_val (ρ : Nat → Nat) :
    GroundPair (fun i => ofNat (ρ i)) (fun i => ofNat (ρ i)) :=
  fun i => ⟨inScope_ofNat 0 (ρ i), inScope_ofNat 0 (ρ i), rfl⟩

theorem GroundPair.zero : GroundPair (fun _ => .zero) (fun _ => .zero) :=
  fun _ => ⟨rfl, rfl, rfl⟩

theorem eval0_lmap_ext {f₁ f₂ : Nat → Lvl} (hf : ∀ i, (f₁ i).eval0 = (f₂ i).eval0)
    {l₁ l₂ : Lvl} (hl : Eqv l₁ l₂) :
    (l₁.lmap f₁).eval0 = (l₂.lmap f₂).eval0 := by
  simp only [eval0, eval_lmap]
  have hfn : (fun i => (f₁ i).eval (fun _ => 0)) = (fun i => (f₂ i).eval (fun _ => 0)) :=
    funext hf
  rw [hfn]
  exact hl _

theorem eval0_lmap_lt {f₁ f₂ : Nat → Lvl} (hf : ∀ i, (f₁ i).eval0 = (f₂ i).eval0)
    {j l : Lvl} (hlt : Lt j l) :
    (j.lmap f₁).eval0 < (l.lmap f₂).eval0 := by
  have heq : (l.lmap f₁).eval0 = (l.lmap f₂).eval0 := eval0_lmap_ext hf (.refl l)
  rw [← heq]
  simp only [eval0, eval_lmap]
  exact hlt _

theorem GroundPair.comp_list {f₁ f₂ : Nat → Lvl} (hf : GroundPair f₁ f₂)
    {ls₁ ls₂ : List Lvl} (hls : ListEqv ls₁ ls₂) :
    GroundPair (fun i => (ls₁.getD i .zero).lmap f₁) (fun i => (ls₂.getD i .zero).lmap f₂) := by
  have hg1 : ∀ l : Lvl, (l.lmap f₁).inScope 0 = true := fun l => by
    induction l with
    | zero => rfl
    | succ l ih => exact ih
    | lmax a b iha ihb => simp only [lmap, inScope, iha, ihb, Bool.and_self]
    | lvar i => exact (hf i).1
  have hg2 : ∀ l : Lvl, (l.lmap f₂).inScope 0 = true := fun l => by
    induction l with
    | zero => rfl
    | succ l ih => exact ih
    | lmax a b iha ihb => simp only [lmap, inScope, iha, ihb, Bool.and_self]
    | lvar i => exact (hf i).2.1
  have hext : ∀ i, ((ls₁.getD i .zero).lmap f₁).eval0 = ((ls₂.getD i .zero).lmap f₂).eval0 := by
    induction hls with
    | nil => intro _; rfl
    | @cons a b as bs hab _ ih =>
        intro i
        cases i with
        | zero => exact eval0_lmap_ext (fun j => (hf j).2.2) hab
        | succ j => exact ih j
  intro i
  exact ⟨hg1 _, hg2 _, hext i⟩

end Lvl

end Feijoa.Syntax
