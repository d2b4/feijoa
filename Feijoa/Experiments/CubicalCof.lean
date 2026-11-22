/-!
# PoC 5A — Well-Scoped Cartesian Cofibrations with Conjunction & Verified Decider

Tests the cofibration layer of `F2` (`ADR-08`, `Q5`, and `ADR-06` well-scoped `Fin d`):
- Well-scoped dimensions `Dim d` and cofibrations `Cof d` (`=, ∨, ∧, ∀`, with `⊥ := 0 = 1`, `⊤ := 0 = 0`).
- Declarative Cartesian entailment `Entails Φ φ` (all 12 rules including `∧` and `E_all_fresh`).
- Cube satisfaction semantics `Sat σ φ` and `Models Φ φ`.
- Executable DNF normalizer `nf` (with `∀` elimination via `keep0`/`down0`),
  finite dimension unifier `solve`, and `entailsDec` / `cofEqDec`.
- Proved **soundness and completeness** for both the rules and the cube model
  (`entailsDec_sound`, `entailsDec_complete`, `models_iff_entails`) with zero `sorry`
  and zero `Classical.choice`.
-/

namespace Feijoa.Experiments.CubicalCof

/-! ## 1. Well-Scoped Dimensions & Cube Substitutions -/

inductive Dim (d : Nat) where
  | zero
  | one
  | var (i : Fin d)
  deriving DecidableEq, Repr

abbrev DSub (k d : Nat) := Fin d → Dim k

def Dim.subst {k d : Nat} (σ : DSub k d) : Dim d → Dim k
  | .zero => .zero
  | .one => .one
  | .var i => σ i

def DSub.id {d : Nat} : DSub d d := Dim.var
def DSub.wk {d : Nat} : DSub (d + 1) d := fun i => Dim.var i.succ
def DSub.single {d : Nat} (r : Dim d) : DSub d (d + 1) := Fin.cases r Dim.var
def DSub.comp {m k d : Nat} (τ : DSub m k) (σ : DSub k d) : DSub m d :=
  fun i => (σ i).subst τ
def DSub.lift {k d : Nat} (σ : DSub k d) : DSub (k + 1) (d + 1) :=
  Fin.cases (.var 0) (fun i => (σ i).subst DSub.wk)

abbrev Dim.dshift {d : Nat} (r : Dim d) : Dim (d + 1) := r.subst DSub.wk
abbrev Dim.dsubst1 {d : Nat} (s : Dim (d + 1)) (r : Dim d) : Dim d := s.subst (DSub.single r)

theorem Dim.subst_id {d : Nat} : ∀ (r : Dim d), r.subst DSub.id = r
  | .zero => rfl
  | .one => rfl
  | .var _ => rfl

theorem Dim.subst_comp {m k d : Nat} (τ : DSub m k) (σ : DSub k d) :
    ∀ (r : Dim d), (r.subst σ).subst τ = r.subst (DSub.comp τ σ)
  | .zero => rfl
  | .one => rfl
  | .var _ => rfl

theorem DSub.lift_id {d : Nat} : DSub.lift (DSub.id (d := d)) = DSub.id := by
  funext i; exact Fin.cases rfl (fun _ => rfl) i

theorem DSub.lift_comp {m k d : Nat} (τ : DSub m k) (σ : DSub k d) :
    DSub.comp (DSub.lift τ) (DSub.lift σ) = DSub.lift (DSub.comp τ σ) := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  simp only [DSub.comp, DSub.lift, Fin.cases_succ]
  rw [Dim.subst_comp]
  cases σ j <;> rfl

theorem DSub.single_wk {d : Nat} (r : Dim d) :
    DSub.comp (DSub.single r) DSub.wk = DSub.id := by
  funext i; rfl

theorem DSub.comp_single {k d : Nat} (σ : DSub k d) (r : Dim d) :
    DSub.comp σ (DSub.single r) = DSub.comp (DSub.single (r.subst σ)) (DSub.lift σ) := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  simp only [DSub.comp, DSub.single, DSub.lift, Fin.cases_succ]
  rw [Dim.subst_comp, DSub.single_wk, Dim.subst_id]; rfl

theorem Dim.dsubst1_dshift {d : Nat} (r s : Dim d) : s.dshift.dsubst1 r = s := by
  rw [Dim.dsubst1, Dim.dshift, Dim.subst_comp, DSub.single_wk, Dim.subst_id]

theorem Dim.dshift_inj {d : Nat} {r s : Dim d} (h : r.dshift = s.dshift) : r = s := by
  have := congrArg (fun u => u.dsubst1 .zero) h
  simpa [Dim.dsubst1_dshift] using this

/-- Check whether `r : Dim (d + 1)` is the innermost bound dimension `var 0`. -/
def Dim.isVar0 {d : Nat} : Dim (d + 1) → Bool
  | .var i => Fin.cases true (fun _ => false) i
  | _ => false

/-- Lower a dimension `Dim (d + 1)` that does not equal `var 0` down to `Dim d`. -/
def Dim.down0 {d : Nat} : Dim (d + 1) → Option (Dim d)
  | .zero => some .zero
  | .one => some .one
  | .var i => Fin.cases none (fun j => some (.var j)) i

theorem Dim.isVar0_eq_true {d : Nat} {r : Dim (d + 1)} (h : r.isVar0 = true) : r = .var 0 := by
  cases r with
  | zero => simp [Dim.isVar0] at h
  | one => simp [Dim.isVar0] at h
  | var i =>
      refine Fin.cases (fun _ => rfl) (fun j hj => ?_) i h
      simp [Dim.isVar0] at hj

theorem Dim.down0_of_not_var0 {d : Nat} {r : Dim (d + 1)} (h : r.isVar0 = false) :
    ∃ r' : Dim d, r.down0 = some r' ∧ r'.dshift = r := by
  cases r with
  | zero => exact ⟨.zero, rfl, rfl⟩
  | one => exact ⟨.one, rfl, rfl⟩
  | var i =>
      refine Fin.cases (fun h0 => ?_) (fun j _ => ⟨.var j, rfl, rfl⟩) i h
      simp [Dim.isVar0] at h0

theorem Dim.dshift_down0 {d : Nat} {r : Dim (d + 1)} {r' : Dim d} (h : r.down0 = some r') :
    r'.dshift = r := by
  cases r with
  | zero => simp [Dim.down0] at h; subst h; rfl
  | one => simp [Dim.down0] at h; subst h; rfl
  | var i =>
      refine Fin.cases (fun h0 => ?_) (fun j hj => ?_) i h
      · simp [Dim.down0] at h0
      · simp [Dim.down0] at hj; subst hj; rfl

theorem Dim.lift_subst_neq0 {k d : Nat} (σ : DSub k d) {r : Dim (d + 1)} (h : r.isVar0 = false) :
    r.subst (DSub.lift σ) ≠ .var 0 := by
  obtain ⟨r', _, rfl⟩ := Dim.down0_of_not_var0 h
  rw [Dim.dshift, Dim.subst_comp]
  have hcomp : DSub.comp (DSub.lift σ) DSub.wk = DSub.comp DSub.wk σ := by
    funext j; rfl
  rw [hcomp, ← Dim.subst_comp]
  cases r'.subst σ with
  | zero => intro heq; cases heq
  | one => intro heq; cases heq
  | var j => intro heq; cases heq

/-! ## 2. Well-Scoped Cofibrations (`=, ∨, ∧, ∀`) -/

inductive Cof : Nat → Type where
  | ceq (r s : Dim d) : Cof d
  | cor (a b : Cof d) : Cof d
  | cand (a b : Cof d) : Cof d
  | call (a : Cof (d + 1)) : Cof d
  deriving DecidableEq, Repr

abbrev Cof.cbot {d : Nat} : Cof d := .ceq .zero .one
abbrev Cof.ctop {d : Nat} : Cof d := .ceq .zero .zero

def Cof.dsubst {k d : Nat} (σ : DSub k d) : Cof d → Cof k
  | .ceq r s => .ceq (r.subst σ) (s.subst σ)
  | .cor a b => .cor (a.dsubst σ) (b.dsubst σ)
  | .cand a b => .cand (a.dsubst σ) (b.dsubst σ)
  | .call a => .call (a.dsubst (DSub.lift σ))

abbrev Cof.dshift {d : Nat} (a : Cof d) : Cof (d + 1) := a.dsubst DSub.wk
abbrev Cof.dsubst1 {d : Nat} (r : Dim d) (a : Cof (d + 1)) : Cof d := a.dsubst (DSub.single r)

theorem Cof.dsubst_id {d : Nat} : ∀ (a : Cof d), a.dsubst DSub.id = a
  | .ceq r s => by simp [Cof.dsubst, Dim.subst_id]
  | .cor a b => by simp [Cof.dsubst, Cof.dsubst_id a, Cof.dsubst_id b]
  | .cand a b => by simp [Cof.dsubst, Cof.dsubst_id a, Cof.dsubst_id b]
  | .call a => by simp [Cof.dsubst, DSub.lift_id, Cof.dsubst_id a]

theorem Cof.dsubst_comp {m k d : Nat} (τ : DSub m k) (σ : DSub k d) :
    ∀ (a : Cof d), (a.dsubst σ).dsubst τ = a.dsubst (DSub.comp τ σ)
  | .ceq r s => by simp [Cof.dsubst, Dim.subst_comp]
  | .cor a b => by simp [Cof.dsubst, Cof.dsubst_comp τ σ a, Cof.dsubst_comp τ σ b]
  | .cand a b => by simp [Cof.dsubst, Cof.dsubst_comp τ σ a, Cof.dsubst_comp τ σ b]
  | .call a => by simp [Cof.dsubst, DSub.lift_comp, Cof.dsubst_comp (DSub.lift τ) (DSub.lift σ) a]

theorem Cof.dsubst1_dshift {d : Nat} (r : Dim d) (a : Cof d) : (a.dshift).dsubst1 r = a := by
  rw [Cof.dsubst1, Cof.dshift, Cof.dsubst_comp, DSub.single_wk, Cof.dsubst_id]

theorem Cof.dsubst_dsubst1 {k d : Nat} (σ : DSub k d) (r : Dim d) (a : Cof (d + 1)) :
    (a.dsubst1 r).dsubst σ = (a.dsubst (DSub.lift σ)).dsubst1 (r.subst σ) := by
  simp only [Cof.dsubst1, Cof.dsubst_comp, DSub.comp_single]

theorem Cof.dsubst_dshift {k d : Nat} (σ : DSub k d) (a : Cof d) :
    (a.dshift).dsubst (DSub.lift σ) = (a.dsubst σ).dshift := by
  simp only [Cof.dshift, Cof.dsubst_comp]
  have h : DSub.comp (DSub.lift σ) DSub.wk = DSub.comp DSub.wk σ := by funext i; rfl
  rw [h]

/-! ## 3. Declarative Entailment (`Entails`) & Cube Satisfaction (`Sat`) -/

inductive Entails : {d : Nat} → List (Cof d) → Cof d → Prop where
  | hyp {d : Nat} {Φ : List (Cof d)} {a : Cof d} :
      a ∈ Φ → Entails Φ a
  | or_l {d : Nat} {Φ : List (Cof d)} {a b : Cof d} :
      Entails Φ a → Entails Φ (.cor a b)
  | or_r {d : Nat} {Φ : List (Cof d)} {a b : Cof d} :
      Entails Φ b → Entails Φ (.cor a b)
  | or_elim {d : Nat} {Φ : List (Cof d)} {a b c : Cof d} :
      Entails (a :: Φ) c → Entails (b :: Φ) c → Entails Φ (.cor a b) → Entails Φ c
  | and_intro {d : Nat} {Φ : List (Cof d)} {a b : Cof d} :
      Entails Φ a → Entails Φ b → Entails Φ (.cand a b)
  | and_elim {d : Nat} {Φ : List (Cof d)} {a b c : Cof d} :
      Entails Φ (.cand a b) → Entails (b :: a :: Φ) c → Entails Φ c
  | all_intro {d : Nat} {Φ : List (Cof d)} {a : Cof (d + 1)} :
      Entails (Φ.map Cof.dshift) a → Entails Φ (.call a)
  | all_elim {d : Nat} {Φ : List (Cof d)} {a : Cof (d + 1)} (r : Dim d) :
      Entails Φ (.call a) → Entails Φ (a.dsubst1 r)
  | absurd {d : Nat} {Φ : List (Cof d)} {c : Cof d} :
      Entails Φ .cbot → Entails Φ c
  | refl {d : Nat} {Φ : List (Cof d)} (r : Dim d) :
      Entails Φ (.ceq r r)
  | transport {d : Nat} {Φ : List (Cof d)} (a : Cof (d + 1)) (r s : Dim d) :
      Entails Φ (.ceq r s) → Entails Φ (a.dsubst1 r) → Entails Φ (a.dsubst1 s)
  | all_fresh {d : Nat} {Φ : List (Cof d)} {a : Cof (d + 1)} (r : Dim d) :
      Entails Φ (.call (.cor (.ceq (.var 0) r.dshift) a)) → Entails Φ (.call a)

def CofEq {d : Nat} (Φ : List (Cof d)) (a b : Cof d) : Prop :=
  Entails (a :: Φ) b ∧ Entails (b :: Φ) a

theorem Entails.head {d : Nat} (Φ : List (Cof d)) (a : Cof d) : Entails (a :: Φ) a :=
  .hyp (List.mem_cons_self)

theorem Entails.and_l {d : Nat} {Φ : List (Cof d)} {a b : Cof d} (h : Entails Φ (.cand a b)) :
    Entails Φ a :=
  .and_elim h (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))

theorem Entails.and_r {d : Nat} {Φ : List (Cof d)} {a b : Cof d} (h : Entails Φ (.cand a b)) :
    Entails Φ b :=
  .and_elim h (.hyp List.mem_cons_self)

theorem Entails.symm {d : Nat} {Φ : List (Cof d)} {r s : Dim d} (h : Entails Φ (.ceq r s)) :
    Entails Φ (.ceq s r) := by
  have ht := Entails.transport (.ceq (.var 0) r.dshift) r s h
  have h1 : (Cof.ceq (.var 0) r.dshift).dsubst1 r = .ceq r r := by
    simp only [Cof.dsubst1, Cof.dsubst]; congr 1; exact Dim.dsubst1_dshift r r
  have h2 : (Cof.ceq (.var 0) r.dshift).dsubst1 s = .ceq s r := by
    simp only [Cof.dsubst1, Cof.dsubst]; congr 1; exact Dim.dsubst1_dshift s r
  rw [h1, h2] at ht
  exact ht (.refl r)

theorem Entails.trans {d : Nat} {Φ : List (Cof d)} {r s t : Dim d}
    (hrs : Entails Φ (.ceq r s)) (hst : Entails Φ (.ceq s t)) :
    Entails Φ (.ceq r t) := by
  have ht := Entails.transport (.ceq r.dshift (.var 0)) s t hst
  have h1 : (Cof.ceq r.dshift (.var 0)).dsubst1 s = .ceq r s := by
    simp only [Cof.dsubst1, Cof.dsubst]; congr 1; exact Dim.dsubst1_dshift s r
  have h2 : (Cof.ceq r.dshift (.var 0)).dsubst1 t = .ceq r t := by
    simp only [Cof.dsubst1, Cof.dsubst]; congr 1; exact Dim.dsubst1_dshift t r
  rw [h1, h2] at ht
  exact ht hrs

theorem Entails.weaken {d : Nat} {Φ Ψ : List (Cof d)} {a : Cof d}
    (h : Entails Φ a) (hsub : ∀ x ∈ Φ, x ∈ Ψ) : Entails Ψ a := by
  induction h with
  | hyp hm => exact .hyp (hsub _ hm)
  | or_l _ ih => exact .or_l (ih hsub)
  | or_r _ ih => exact .or_r (ih hsub)
  | or_elim _ _ _ ih1 ih2 ih3 =>
      refine .or_elim (ih1 ?_) (ih2 ?_) (ih3 hsub)
      · intro x hx; cases hx with
        | head => exact List.mem_cons_self
        | tail _ ht => exact List.mem_cons_of_mem _ (hsub _ ht)
      · intro x hx; cases hx with
        | head => exact List.mem_cons_self
        | tail _ ht => exact List.mem_cons_of_mem _ (hsub _ ht)
  | and_intro _ _ ih1 ih2 => exact .and_intro (ih1 hsub) (ih2 hsub)
  | and_elim _ _ ih1 ih2 =>
      refine .and_elim (ih1 hsub) (ih2 ?_)
      intro x hx; cases hx with
      | head => exact List.mem_cons_self
      | tail _ ht =>
          cases ht with
          | head => exact List.mem_cons_of_mem _ List.mem_cons_self
          | tail _ ht2 => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hsub _ ht2))
  | all_intro _ ih =>
      refine .all_intro (ih ?_)
      intro x hx
      rw [List.mem_map] at hx ⊢
      rcases hx with ⟨y, hy, rfl⟩
      exact ⟨y, hsub _ hy, rfl⟩
  | all_elim r _ ih => exact .all_elim r (ih hsub)
  | absurd _ ih => exact .absurd (ih hsub)
  | refl r => exact .refl r
  | transport a r s _ _ ih1 ih2 => exact .transport a r s (ih1 hsub) (ih2 hsub)
  | all_fresh r _ ih => exact .all_fresh r (ih hsub)

theorem Entails.dsubst {k d : Nat} {Φ : List (Cof d)} {a : Cof d}
    (h : Entails Φ a) (σ : DSub k d) : Entails (Φ.map (Cof.dsubst σ)) (a.dsubst σ) := by
  induction h generalizing k with
  | hyp hm => exact .hyp (List.mem_map_of_mem hm)
  | or_l _ ih => exact .or_l (ih σ)
  | or_r _ ih => exact .or_r (ih σ)
  | or_elim _ _ _ ih1 ih2 ih3 => exact .or_elim (ih1 σ) (ih2 σ) (ih3 σ)
  | and_intro _ _ ih1 ih2 => exact .and_intro (ih1 σ) (ih2 σ)
  | and_elim _ _ ih1 ih2 => exact .and_elim (ih1 σ) (ih2 σ)
  | all_intro _ ih =>
      refine .all_intro ?_
      have hmap : ∀ {d0 : Nat} (Ψ : List (Cof d0)) (σ0 : DSub k d0),
          (Ψ.map Cof.dshift).map (Cof.dsubst (DSub.lift σ0)) =
          (Ψ.map (Cof.dsubst σ0)).map Cof.dshift := by
        intro d0 Ψ σ0
        simp only [List.map_map]
        congr 1; funext c; exact Cof.dsubst_dshift σ0 c
      rw [← hmap _ σ]
      exact ih (DSub.lift σ)
  | all_elim r _ ih =>
      rw [Cof.dsubst_dsubst1]
      exact .all_elim (r.subst σ) (ih σ)
  | absurd _ ih => exact .absurd (ih σ)
  | refl r => exact .refl (r.subst σ)
  | transport a r s _ _ ih1 ih2 =>
      rw [Cof.dsubst_dsubst1]
      have h2 := ih2 σ
      rw [Cof.dsubst_dsubst1] at h2
      exact .transport (a.dsubst (DSub.lift σ)) (r.subst σ) (s.subst σ) (ih1 σ) h2
  | all_fresh r _ ih =>
      have hih := ih σ
      have hsh : r.dshift.subst (DSub.lift σ) = (r.subst σ).dshift := by
        rw [Dim.dshift, Dim.subst_comp]
        have hc : DSub.comp (DSub.lift σ) DSub.wk = DSub.comp DSub.wk σ := by funext i; rfl
        rw [hc, ← Dim.subst_comp]
      have h0 : (Dim.var 0).subst (DSub.lift σ) = Dim.var 0 := rfl
      simp only [Cof.dsubst] at hih
      rw [h0, hsh] at hih
      exact .all_fresh (r.subst σ) hih

theorem Entails.dshift {d : Nat} {Φ : List (Cof d)} {a : Cof d} (h : Entails Φ a) :
    Entails (Φ.map Cof.dshift) a.dshift :=
  h.dsubst DSub.wk

theorem Entails.cut_all {d : Nat} {Φ Ψ : List (Cof d)} {a : Cof d}
    (h : Entails Φ a) (hΨ : ∀ x ∈ Φ, Entails Ψ x) : Entails Ψ a := by
  induction h with
  | hyp hm => exact hΨ _ hm
  | or_l _ ih => exact .or_l (ih hΨ)
  | or_r _ ih => exact .or_r (ih hΨ)
  | or_elim _ _ _ ih1 ih2 ih3 =>
      refine .or_elim (ih1 ?_) (ih2 ?_) (ih3 hΨ)
      · intro x hx; cases hx with
        | head => exact .head _ _
        | tail _ ht => exact (hΨ _ ht).weaken (fun _ hy => List.mem_cons_of_mem _ hy)
      · intro x hx; cases hx with
        | head => exact .head _ _
        | tail _ ht => exact (hΨ _ ht).weaken (fun _ hy => List.mem_cons_of_mem _ hy)
  | and_intro _ _ ih1 ih2 => exact .and_intro (ih1 hΨ) (ih2 hΨ)
  | and_elim _ _ ih1 ih2 =>
      refine .and_elim (ih1 hΨ) (ih2 ?_)
      intro x hx; cases hx with
      | head => exact .head _ _
      | tail _ ht =>
          cases ht with
          | head => exact .hyp (List.mem_cons_of_mem _ List.mem_cons_self)
          | tail _ ht2 =>
              exact (hΨ _ ht2).weaken (fun _ hy => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy))
  | all_intro _ ih =>
      refine .all_intro (ih ?_)
      intro x hx
      rw [List.mem_map] at hx
      rcases hx with ⟨y, hy, rfl⟩
      exact (hΨ y hy).dshift
  | all_elim r _ ih => exact .all_elim r (ih hΨ)
  | absurd _ ih => exact .absurd (ih hΨ)
  | refl r => exact .refl r
  | transport a r s _ _ ih1 ih2 => exact .transport a r s (ih1 hΨ) (ih2 hΨ)
  | all_fresh r _ ih => exact .all_fresh r (ih hΨ)

theorem Entails.cut1 {d : Nat} {Φ : List (Cof d)} {a b : Cof d}
    (ha : Entails Φ a) (hb : Entails (a :: Φ) b) : Entails Φ b :=
  hb.cut_all fun x hx => by
    cases hx with
    | head => exact ha
    | tail _ ht => exact .hyp ht

theorem Entails.all_mono {d : Nat} {Φ : List (Cof d)} {a b : Cof (d + 1)}
    (ha : Entails Φ (.call a)) (hab : Entails (a :: Φ.map Cof.dshift) b) :
    Entails Φ (.call b) := by
  refine .all_intro (Entails.cut1 ?_ hab)
  have h1 := Entails.all_elim (Dim.var 0) ha.dshift
  have heq : (a.dsubst (DSub.lift DSub.wk)).dsubst1 (.var 0) = a := by
    rw [Cof.dsubst1, Cof.dsubst_comp]
    have hc : DSub.comp (DSub.single (.var 0)) (DSub.lift (DSub.wk (d := d))) = DSub.id := by
      funext i; exact Fin.cases rfl (fun _ => rfl) i
    rw [hc, Cof.dsubst_id]
  simpa [Cof.dsubst, heq] using h1

/-! ### Cube Satisfaction Semantics (`Sat`, `Models`) -/

def Sat {k d : Nat} (σ : DSub k d) : Cof d → Prop
  | .ceq r s => r.subst σ = s.subst σ
  | .cor a b => Sat σ a ∨ Sat σ b
  | .cand a b => Sat σ a ∧ Sat σ b
  | .call a => Sat (DSub.lift σ) a

theorem sat_dsubst {m k d : Nat} (τ : DSub m k) (σ : DSub k d) :
    ∀ (a : Cof d), Sat τ (a.dsubst σ) ↔ Sat (DSub.comp τ σ) a
  | .ceq r s => by simp [Sat, Cof.dsubst, Dim.subst_comp]
  | .cor a b => by simp [Sat, Cof.dsubst, sat_dsubst τ σ a, sat_dsubst τ σ b]
  | .cand a b => by simp [Sat, Cof.dsubst, sat_dsubst τ σ a, sat_dsubst τ σ b]
  | .call a => by simp [Sat, Cof.dsubst, sat_dsubst (DSub.lift τ) (DSub.lift σ) a, DSub.lift_comp]

theorem sat_mono {m k d : Nat} (τ : DSub m k) (σ : DSub k d) :
    ∀ (a : Cof d), Sat σ a → Sat (DSub.comp τ σ) a
  | .ceq r s, h => by
      simp only [Sat] at h ⊢
      rw [← Dim.subst_comp, ← Dim.subst_comp, h]
  | .cor a b, h => h.elim (fun ha => Or.inl (sat_mono τ σ a ha)) (fun hb => Or.inr (sat_mono τ σ b hb))
  | .cand a b, h => ⟨sat_mono τ σ a h.1, sat_mono τ σ b h.2⟩
  | .call a, h => by
      simp only [Sat] at h ⊢
      rw [← DSub.lift_comp]
      exact sat_mono (DSub.lift τ) (DSub.lift σ) a h

def Models {d : Nat} (Φ : List (Cof d)) (a : Cof d) : Prop :=
  ∀ {k : Nat} (σ : DSub k d), (∀ c ∈ Φ, Sat σ c) → Sat σ a

theorem entails_models {d : Nat} {Φ : List (Cof d)} {a : Cof d} (h : Entails Φ a) :
    Models Φ a := by
  induction h with
  | hyp hm => intro k σ hΦ; exact hΦ _ hm
  | or_l _ ih => intro k σ hΦ; exact Or.inl (ih σ hΦ)
  | or_r _ ih => intro k σ hΦ; exact Or.inr (ih σ hΦ)
  | or_elim _ _ _ ih1 ih2 ih3 =>
      intro k σ hΦ
      rcases ih3 σ hΦ with ha | hb
      · exact ih1 σ fun c hc => by cases hc with | head => exact ha | tail _ ht => exact hΦ _ ht
      · exact ih2 σ fun c hc => by cases hc with | head => exact hb | tail _ ht => exact hΦ _ ht
  | and_intro _ _ ih1 ih2 => intro k σ hΦ; exact ⟨ih1 σ hΦ, ih2 σ hΦ⟩
  | and_elim _ _ ih1 ih2 =>
      intro k σ hΦ
      obtain ⟨ha, hb⟩ := ih1 σ hΦ
      refine ih2 σ fun c hc => ?_
      cases hc with
      | head => exact hb
      | tail _ ht => cases ht with | head => exact ha | tail _ ht2 => exact hΦ _ ht2
  | all_intro _ ih =>
      intro k σ hΦ
      refine ih (DSub.lift σ) fun c hc => ?_
      rw [List.mem_map] at hc
      rcases hc with ⟨y, hy, rfl⟩
      rw [Cof.dshift, sat_dsubst]
      have hcomp : DSub.comp (DSub.lift σ) DSub.wk = DSub.comp DSub.wk σ := by funext i; rfl
      rw [hcomp]
      exact sat_mono DSub.wk σ y (hΦ y hy)
  | all_elim r _ ih =>
      intro k σ hΦ
      have hall := ih σ hΦ
      rw [Cof.dsubst1, sat_dsubst, DSub.comp_single]
      exact sat_mono (DSub.single (r.subst σ)) (DSub.lift σ) _ hall
  | absurd _ ih =>
      intro k σ hΦ
      have hbot := ih σ hΦ
      cases hbot
  | refl _ => intro _ _ _; rfl
  | transport a r s _ _ ih1 ih2 =>
      intro k σ hΦ
      have heq : r.subst σ = s.subst σ := ih1 σ hΦ
      have hr := ih2 σ hΦ
      rw [Cof.dsubst1, sat_dsubst, DSub.comp_single] at hr ⊢
      rwa [← heq]
  | all_fresh r _ ih =>
      intro k σ hΦ
      rcases ih σ hΦ with heq | ha
      · simp only [Sat, Dim.subst, DSub.lift, Fin.cases_zero] at heq
        have hne : r.dshift.subst (DSub.lift σ) ≠ .var 0 :=
          Dim.lift_subst_neq0 σ (by cases r <;> rfl)
        exact absurd heq.symm hne
      · exact ha

/-! ## 4. DNF Normal Form (`nf`) & Syntactic / Semantic Equivalence -/

abbrev Eqn (d : Nat) := Dim d × Dim d

def eqc {d : Nat} (e : Eqn d) : Cof d := .ceq e.1 e.2

def conj {d : Nat} : List (Eqn d) → Cof d
  | [] => .ctop
  | e :: C => .cand (eqc e) (conj C)

def dnf {d : Nat} : List (List (Eqn d)) → Cof d
  | [] => .cbot
  | C :: Ds => .cor (conj C) (dnf Ds)

def eshift {d : Nat} (e : Eqn d) : Eqn (d + 1) := (e.1.dshift, e.2.dshift)
def isRefl0 {d : Nat} (e : Eqn (d + 1)) : Bool := e.1.isVar0 && e.2.isVar0
def mentions0 {d : Nat} (e : Eqn (d + 1)) : Bool := e.1.isVar0 || e.2.isVar0
def keep0 {d : Nat} (C : List (Eqn (d + 1))) : Bool :=
  C.all fun e => isRefl0 e || !mentions0 e

def edown0 {d : Nat} (e : Eqn (d + 1)) : Option (Eqn d) :=
  if isRefl0 e then none
  else
    match e.1.down0, e.2.down0 with
    | some r, some s => some (r, s)
    | _, _ => none

def down0 {d : Nat} (C : List (Eqn (d + 1))) : List (Eqn d) := C.filterMap edown0

def nf {d : Nat} : Cof d → List (List (Eqn d))
  | .ceq r s => [[(r, s)]]
  | .cor a b => nf a ++ nf b
  | .cand a b => (nf a).flatMap fun C => (nf b).map (C ++ ·)
  | .call a => ((nf a).filter keep0).map down0

/-! ### DNF Syntactic Rules & `nf_equiv` -/

theorem conj_intro {d : Nat} {Φ : List (Cof d)} (C : List (Eqn d))
    (h : ∀ e ∈ C, Entails Φ (eqc e)) : Entails Φ (conj C) := by
  induction C with
  | nil => exact .refl .zero
  | cons e C ih =>
      exact .and_intro (h e List.mem_cons_self)
        (ih fun e' he' => h e' (List.mem_cons_of_mem _ he'))

theorem conj_proj {d : Nat} {Φ : List (Cof d)} {C : List (Eqn d)} {e : Eqn d}
    (he : e ∈ C) (h : Entails Φ (conj C)) : Entails Φ (eqc e) := by
  induction C with
  | nil => cases he
  | cons e' C ih =>
      cases he with
      | head => exact h.and_l
      | tail _ ht => exact ih ht h.and_r

theorem in_dnf {d : Nat} {Φ : List (Cof d)} {C : List (Eqn d)} {Ds : List (List (Eqn d))}
    (hC : C ∈ Ds) (h : Entails Φ (conj C)) : Entails Φ (dnf Ds) := by
  induction Ds with
  | nil => cases hC
  | cons C' Ds ih =>
      cases hC with
      | head => exact .or_l h
      | tail _ ht => exact .or_r (ih ht)

theorem dnf_elim {d : Nat} {Φ : List (Cof d)} {Ds : List (List (Eqn d))} {c : Cof d}
    (h : Entails Φ (dnf Ds))
    (hC : ∀ C ∈ Ds, Entails (conj C :: Φ) c) : Entails Φ c := by
  induction Ds generalizing Φ with
  | nil => exact .absurd h
  | cons C Ds ih =>
      refine .or_elim (hC C List.mem_cons_self) ?_ h
      refine ih (.head _ _) fun C' hC' => ?_
      exact (hC C' (List.mem_cons_of_mem _ hC')).weaken fun x hx => by
        cases hx with
        | head => exact List.mem_cons_self
        | tail _ ht => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)

theorem dnf_sub {d : Nat} {Φ : List (Cof d)} {Ds Ds' : List (List (Eqn d))}
    (hsub : ∀ C ∈ Ds, C ∈ Ds') (h : Entails Φ (dnf Ds)) : Entails Φ (dnf Ds') :=
  dnf_elim h fun C hC => in_dnf (hsub C hC) (.head _ _)

theorem dshift_conj {d : Nat} (C : List (Eqn d)) :
    (conj C).dshift = conj (C.map eshift) := by
  induction C with
  | nil => rfl
  | cons e C ih => simp only [conj, Cof.dshift, Cof.dsubst, List.map_cons, eqc, eshift]; rw [← ih]

theorem dshift_dnf {d : Nat} (Ds : List (List (Eqn d))) :
    (dnf Ds).dshift = dnf (Ds.map (List.map eshift)) := by
  induction Ds with
  | nil => rfl
  | cons C Ds ih =>
      simp only [dnf, Cof.dshift, Cof.dsubst, List.map_cons]
      rw [← dshift_conj, ← ih]

theorem conj_down0 {d : Nat} (Φ : List (Cof (d + 1))) (C : List (Eqn (d + 1)))
    (hk : keep0 C = true) :
    Entails (conj ((down0 C).map eshift) :: Φ) (conj C) := by
  refine conj_intro C fun e he => ?_
  have h1 : (isRefl0 e || !mentions0 e) = true := List.all_eq_true.mp hk e he
  cases hr : isRefl0 e with
  | true =>
      simp only [isRefl0, Bool.and_eq_true] at hr
      have h1' := Dim.isVar0_eq_true hr.1
      have h2' := Dim.isVar0_eq_true hr.2
      simp only [eqc, h1', h2']
      exact .refl (.var 0)
  | false =>
      simp only [hr, Bool.false_or, Bool.not_eq_true', mentions0, Bool.or_eq_false_iff] at h1
      obtain ⟨r', hr', hsr⟩ := Dim.down0_of_not_var0 h1.1
      obtain ⟨s', hs', hss⟩ := Dim.down0_of_not_var0 h1.2
      have hmem : eshift (r', s') ∈ (down0 C).map eshift := by
        apply List.mem_map_of_mem
        unfold down0
        rw [List.mem_filterMap]
        exact ⟨e, he, by simp [edown0, hr, hr', hs']⟩
      have heq : eshift (r', s') = e := by
        cases e; simp only [eshift] at *; exact Prod.ext hsr hss
      rw [← heq]
      exact conj_proj hmem (.head _ _)

theorem conj_down0_rev {d : Nat} (Φ : List (Cof (d + 1))) (C : List (Eqn (d + 1)))
    (_hk : keep0 C = true) :
    Entails (conj C :: Φ) (conj ((down0 C).map eshift)) := by
  refine conj_intro _ fun e' he' => ?_
  rw [List.mem_map] at he'
  rcases he' with ⟨e0, he0, rfl⟩
  unfold down0 at he0
  rw [List.mem_filterMap] at he0
  rcases he0 with ⟨e, he, hed⟩
  unfold edown0 at hed
  split at hed
  · cases hed
  · cases hr : e.1.down0 with
    | none => simp [hr] at hed
    | some r' =>
      cases hs : e.2.down0 with
      | none => simp [hr, hs] at hed
      | some s' =>
        simp only [hr, hs, Option.some.injEq] at hed
        subst hed
        have heq : eshift (r', s') = e := by
          cases e; exact Prod.ext (Dim.dshift_down0 hr) (Dim.dshift_down0 hs)
        rw [heq]
        exact conj_proj he (.head _ _)

theorem conj_fresh {d : Nat} (Φ : List (Cof (d + 1))) (C : List (Eqn (d + 1)))
    (hk : keep0 C = false) :
    ∃ r : Dim d, Entails (conj C :: Φ) (.ceq (.var 0) r.dshift) := by
  induction C with
  | nil => simp [keep0] at hk
  | cons e C ih =>
      simp only [keep0, List.all_cons, Bool.and_eq_false_iff] at hk
      cases h1 : (isRefl0 e || !mentions0 e) with
      | true =>
          have hk' : keep0 C = false := by
            rcases hk with h | h
            · rw [h1] at h; cases h
            · exact h
          obtain ⟨t, ht⟩ := ih hk'
          exact ⟨t, Entails.cut1 (Entails.and_r (.head _ _))
            (ht.weaken fun x hx => by
              cases hx with
              | head => exact List.mem_cons_self
              | tail _ hxt => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hxt))⟩
      | false =>
          simp only [Bool.or_eq_false_iff, Bool.not_eq_false', isRefl0, mentions0,
            Bool.and_eq_false_iff, Bool.or_eq_true] at h1
          have hhead : Entails (conj (e :: C) :: Φ) (eqc e) :=
            Entails.and_l (.head _ _)
          rcases h1.2 with hv1 | hv2
          · have h2f : e.2.isVar0 = false := by
              rcases h1.1 with h | h
              · rw [hv1] at h; cases h
              · exact h
            obtain ⟨r', _, hsr⟩ := Dim.down0_of_not_var0 h2f
            have hv1' := Dim.isVar0_eq_true hv1
            refine ⟨r', ?_⟩
            simpa [eqc, hv1', hsr] using hhead
          · cases hv1 : e.1.isVar0 with
            | true =>
                rcases h1.1 with h | h
                · rw [hv1] at h; cases h
                · rw [hv2] at h; cases h
            | false =>
                obtain ⟨r', _, hsr⟩ := Dim.down0_of_not_var0 hv1
                have hv2' := Dim.isVar0_eq_true hv2
                refine ⟨r', ?_⟩
                have hsym := hhead.symm
                simpa [eqc, hv2', hsr] using hsym

theorem strip_fresh {d : Nat} (Φ : List (Cof d)) (xs rs : List (List (Eqn (d + 1))))
    (hx : ∀ C ∈ xs, keep0 C = false)
    (h : Entails Φ (.call (dnf (xs ++ rs)))) :
    Entails Φ (.call (dnf rs)) := by
  induction xs with
  | nil => exact h
  | cons C xs ih =>
      refine ih (fun C' hC' => hx C' (List.mem_cons_of_mem _ hC')) ?_
      obtain ⟨t, ht⟩ := conj_fresh (Φ.map Cof.dshift) C (hx C List.mem_cons_self)
      refine .all_fresh t (Entails.all_mono h ?_)
      refine .or_elim ?_ (.or_r (.head _ _)) (.head _ _)
      exact .or_l (ht.weaken fun x hxm => by
        cases hxm with
        | head => exact List.mem_cons_self
        | tail _ hxt => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hxt))

theorem nf_all_fwd {d : Nat} (Φ : List (Cof d)) (Ds : List (List (Eqn (d + 1))))
    (h : Entails Φ (.call (dnf Ds))) :
    Entails Φ (dnf ((Ds.filter keep0).map down0)) := by
  let rs := Ds.filter keep0
  have hs : Entails Φ (.call (dnf rs)) := by
    refine strip_fresh Φ (Ds.filter fun C => !keep0 C) rs ?_ ?_
    · intro C hC; rw [List.mem_filter] at hC; cases hk : keep0 C <;> simp [hk] at hC ⊢
    · refine Entails.all_mono h (dnf_sub (fun C hC => ?_) (.head _ _))
      rw [List.mem_append]
      cases hk : keep0 C with
      | true => exact Or.inr (List.mem_filter.mpr ⟨hC, hk⟩)
      | false => exact Or.inl (List.mem_filter.mpr ⟨hC, by simp [hk]⟩)
  rw [← Cof.dsubst1_dshift .zero (dnf (rs.map down0))]
  refine .all_elim .zero (Entails.all_mono hs ?_)
  rw [dshift_dnf]
  refine dnf_elim (.head _ _) fun C hC => ?_
  have hmem : (down0 C).map eshift ∈ (rs.map down0).map (List.map eshift) :=
    List.mem_map_of_mem (List.mem_map_of_mem hC)
  have hk : keep0 C = true := (List.mem_filter.mp hC).2
  exact in_dnf hmem (conj_down0_rev _ C hk)

theorem nf_equiv {d : Nat} (a : Cof d) :
    ∀ (Φ : List (Cof d)),
      (Entails Φ a → Entails Φ (dnf (nf a))) ∧
      (Entails Φ (dnf (nf a)) → Entails Φ a) := by
  induction a with
  | ceq r s =>
      intro Φ; refine ⟨?_, ?_⟩
      · intro h; exact .or_l (.and_intro h (.refl .zero))
      · intro h; refine dnf_elim h fun C hC => ?_
        simp only [nf, List.mem_singleton] at hC; subst hC
        exact Entails.and_l (.head _ _)
  | cor a b iha ihb =>
      intro Φ; refine ⟨?_, ?_⟩
      · intro h
        refine .or_elim ?_ ?_ h
        · refine dnf_elim ((iha _).1 (.head _ _)) fun C hC => ?_
          exact in_dnf (List.mem_append_left _ hC) (.head _ _)
        · refine dnf_elim ((ihb _).1 (.head _ _)) fun C hC => ?_
          exact in_dnf (List.mem_append_right _ hC) (.head _ _)
      · intro h
        refine dnf_elim h fun C hC => ?_
        rcases List.mem_append.mp hC with hCa | hCb
        · exact .or_l ((iha _).2 (in_dnf hCa (.head _ _)))
        · exact .or_r ((ihb _).2 (in_dnf hCb (.head _ _)))
  | cand a b iha ihb =>
      intro Φ; refine ⟨?_, ?_⟩
      · intro h
        refine dnf_elim ((iha _).1 h.and_l) fun C hC => ?_
        have hb' : Entails (conj C :: Φ) b :=
          h.and_r.weaken fun _ hx => List.mem_cons_of_mem _ hx
        refine dnf_elim ((ihb _).1 hb') fun D hD => ?_
        have hmem : C ++ D ∈ (nf a).flatMap (fun C => (nf b).map (C ++ ·)) := by
          rw [List.mem_flatMap]; exact ⟨C, hC, List.mem_map_of_mem hD⟩
        refine in_dnf hmem (conj_intro _ fun e he => ?_)
        rcases List.mem_append.mp he with heC | heD
        · exact conj_proj heC (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))
        · exact conj_proj heD (.head _ _)
      · intro h
        refine dnf_elim h fun CD hCD => ?_
        simp only [nf, List.mem_flatMap] at hCD
        rcases hCD with ⟨C, hC, hCD⟩
        rw [List.mem_map] at hCD
        rcases hCD with ⟨D, hD, rfl⟩
        refine .and_intro ((iha _).2 ?_) ((ihb _).2 ?_)
        · exact in_dnf hC (conj_intro _ fun e he => conj_proj (List.mem_append_left _ he) (.head _ _))
        · exact in_dnf hD (conj_intro _ fun e he => conj_proj (List.mem_append_right _ he) (.head _ _))
  | call a iha =>
      intro Φ; refine ⟨?_, ?_⟩
      · intro h
        exact nf_all_fwd Φ (nf a) (Entails.all_mono h ((iha _).1 (.head _ _)))
      · intro h
        refine .all_intro ((iha _).2 ?_)
        have hsh := h.dshift
        rw [dshift_dnf] at hsh
        refine dnf_elim hsh fun C' hC' => ?_
        rw [List.mem_map] at hC'
        rcases hC' with ⟨C0, hC0, rfl⟩
        simp only [nf, List.mem_map] at hC0
        rcases hC0 with ⟨C, hC, rfl⟩
        rw [List.mem_filter] at hC
        exact in_dnf hC.1 (conj_down0 _ C hC.2)

/-! ### Semantic Equivalence `sat_nf` -/

def SatConj {k d : Nat} (σ : DSub k d) (C : List (Eqn d)) : Prop :=
  ∀ e ∈ C, Sat σ (eqc e)

theorem sat_nf {k d : Nat} (σ : DSub k d) (a : Cof d) :
    Sat σ a ↔ ∃ C ∈ nf a, SatConj σ C := by
  induction a generalizing k with
  | ceq r s =>
      constructor
      · intro h; exact ⟨[(r, s)], List.mem_singleton_self _, fun e he => by
          rw [List.mem_singleton] at he; subst he; exact h⟩
      · rintro ⟨C, hC, h⟩; simp only [nf, List.mem_singleton] at hC; subst hC
        exact h (r, s) (List.mem_singleton_self _)
  | cor a b iha ihb =>
      simp only [Sat, nf, iha, ihb]
      constructor
      · rintro (⟨C, hC, h⟩ | ⟨C, hC, h⟩)
        · exact ⟨C, List.mem_append_left _ hC, h⟩
        · exact ⟨C, List.mem_append_right _ hC, h⟩
      · rintro ⟨C, hC, h⟩
        rcases List.mem_append.mp hC with h1 | h2
        · exact Or.inl ⟨C, h1, h⟩
        · exact Or.inr ⟨C, h2, h⟩
  | cand a b iha ihb =>
      simp only [Sat, nf, iha, ihb]
      constructor
      · rintro ⟨⟨C, hC, h1⟩, ⟨D, hD, h2⟩⟩
        refine ⟨C ++ D, List.mem_flatMap.mpr ⟨C, hC, List.mem_map_of_mem hD⟩, fun e he => ?_⟩
        rcases List.mem_append.mp he with he1 | he2
        · exact h1 e he1
        · exact h2 e he2
      · rintro ⟨CD, hCD, h⟩
        rcases List.mem_flatMap.mp hCD with ⟨C, hC, hCD⟩
        rcases List.mem_map.mp hCD with ⟨D, hD, rfl⟩
        exact ⟨⟨C, hC, fun e he => h e (List.mem_append_left _ he)⟩,
               ⟨D, hD, fun e he => h e (List.mem_append_right _ he)⟩⟩
  | call a iha =>
      simp only [Sat, nf, iha]
      constructor
      · rintro ⟨C, hC, h⟩
        have hk : keep0 C = true := by
          rw [keep0, List.all_eq_true]
          intro e he
          have heq : e.1.subst (DSub.lift σ) = e.2.subst (DSub.lift σ) := h e he
          cases h1 : e.1.isVar0 <;> cases h2 : e.2.isVar0
          · simp [isRefl0, mentions0, h1, h2]
          · have hv2 := Dim.isVar0_eq_true h2
            rw [hv2] at heq
            exact absurd heq (Dim.lift_subst_neq0 σ h1)
          · have hv1 := Dim.isVar0_eq_true h1
            rw [hv1] at heq
            exact absurd heq.symm (Dim.lift_subst_neq0 σ h2)
          · simp [isRefl0, h1, h2]
        refine ⟨down0 C, List.mem_map_of_mem (List.mem_filter.mpr ⟨hC, hk⟩), fun e' he' => ?_⟩
        rcases List.mem_filterMap.mp he' with ⟨e, he, hed⟩
        unfold edown0 at hed
        split at hed
        · cases hed
        · cases hr : e.1.down0 with
          | none => simp [hr] at hed
          | some r' =>
            cases hs : e.2.down0 with
            | none => simp [hr, hs] at hed
            | some s' =>
              simp only [hr, hs, Option.some.injEq] at hed
              subst hed
              have hsat := h e he
              simp only [Sat, eqc] at hsat ⊢
              rw [← Dim.dshift_down0 hr, ← Dim.dshift_down0 hs] at hsat
              have hcomp : DSub.comp (DSub.lift σ) DSub.wk = DSub.comp DSub.wk σ := by
                funext i; rfl
              simp only [Dim.dshift, Dim.subst_comp, hcomp] at hsat
              rw [← Dim.subst_comp, ← Dim.subst_comp] at hsat
              exact Dim.dshift_inj hsat
      · rintro ⟨C', hC', h⟩
        rcases List.mem_map.mp hC' with ⟨C, hC, rfl⟩
        rcases List.mem_filter.mp hC with ⟨hC, hk⟩
        refine ⟨C, hC, fun e he => ?_⟩
        have hall := List.all_eq_true.mp hk e he
        cases hr : isRefl0 e with
        | true =>
            simp only [isRefl0, Bool.and_eq_true] at hr
            simp only [Sat, eqc, Dim.isVar0_eq_true hr.1, Dim.isVar0_eq_true hr.2]
        | false =>
            simp only [hr, Bool.false_or, Bool.not_eq_true', mentions0, Bool.or_eq_false_iff] at hall
            obtain ⟨r', hr', hsr⟩ := Dim.down0_of_not_var0 hall.1
            obtain ⟨s', hs', hss⟩ := Dim.down0_of_not_var0 hall.2
            have hmem : (r', s') ∈ down0 C :=
              List.mem_filterMap.mpr ⟨e, he, by simp [edown0, hr, hr', hs']⟩
            have hsat := h (r', s') hmem
            simp only [Sat, eqc] at hsat ⊢
            rw [← hsr, ← hss]
            have hcomp : DSub.comp (DSub.lift σ) DSub.wk = DSub.comp DSub.wk σ := by
              funext i; rfl
            simp only [Dim.dshift, Dim.subst_comp, hcomp]
            rw [← Dim.subst_comp, ← Dim.subst_comp, hsat]

/-! ## 5. Unifier (`solve`), Face Enumeration (`choices`), and Verified Decider -/

def dassign {d : Nat} (n : Fin d) (t : Dim d) : DSub d d :=
  fun m => if m = n then t else .var m

def assign {d : Nat} (θ : DSub d d) (n : Fin d) (t : Dim d) : DSub d d :=
  DSub.comp (dassign n t) θ

/-- Unify a finite conjunction of dimension equations into a substitution `θ : DSub d d`,
    or return `none` when `0 = 1` (inconsistent face). -/
def solve {d : Nat} : DSub d d → List (Eqn d) → Option (DSub d d)
  | θ, [] => some θ
  | θ, (r, s) :: rest =>
      let r' := r.subst θ
      let s' := s.subst θ
      if r' == s' then solve θ rest
      else
        match r', s' with
        | .var n, t => solve (assign θ n t) rest
        | .zero, .var n => solve (assign θ n .zero) rest
        | .one, .var n => solve (assign θ n .one) rest
        | .zero, .one => none
        | .one, .zero => none
        | .zero, .zero => solve θ rest
        | .one, .one => solve θ rest

def choices {α : Type} : List (List (List α)) → List (List α)
  | [] => [[]]
  | D :: Ds => D.flatMap fun C => (choices Ds).map (C ++ ·)

def branchOk {d : Nat} (a : Cof d) (C : List (Eqn d)) : Bool :=
  match solve DSub.id C with
  | none => true
  | some θ =>
      (nf a).any fun D => D.all fun e => e.1.subst θ == e.2.subst θ

/-- Executable decision procedure for Cartesian cofibration entailment `Φ ⊢ a`. -/
def entailsDec (d : Nat) (Φ : List (Cof d)) (a : Cof d) : Bool :=
  (choices (Φ.map nf)).all (branchOk a)

def cofEqDec (d : Nat) (Φ : List (Cof d)) (a b : Cof d) : Bool :=
  entailsDec d (a :: Φ) b && entailsDec d (b :: Φ) a

/-! ### Soundness of `entailsDec` -/

def EntailsUnifier {d : Nat} (Γ : List (Cof d)) (θ : DSub d d) : Prop :=
  ∀ k : Fin d, Entails Γ (.ceq (.var k) (θ k))

theorem entailsUnifier_dim {d : Nat} {Γ : List (Cof d)} {θ : DSub d d}
    (h : EntailsUnifier Γ θ) : ∀ r : Dim d, Entails Γ (.ceq r (r.subst θ))
  | .zero => .refl .zero
  | .one => .refl .one
  | .var k => h k

theorem entailsUnifier_assign {d : Nat} {Γ : List (Cof d)} {θ : DSub d d}
    {n : Fin d} {t : Dim d}
    (hθ : EntailsUnifier Γ θ) (hn : Entails Γ (.ceq (.var n) t)) :
    EntailsUnifier Γ (assign θ n t) := by
  intro k
  have hk := hθ k
  simp only [assign, DSub.comp]
  cases htk : θ k with
  | zero => simpa [htk, Dim.subst] using hk
  | one => simpa [htk, Dim.subst] using hk
  | var m =>
      rw [htk] at hk
      simp only [Dim.subst, dassign]
      split
      · rename_i heq; subst heq; exact hk.trans hn
      · exact hk

theorem solve_entails {d : Nat} (Γ : List (Cof d)) (C : List (Eqn d)) (θ : DSub d d)
    (hC : ∀ e ∈ C, Entails Γ (eqc e)) (hθ : EntailsUnifier Γ θ) :
    match solve θ C with
    | none => Entails Γ .cbot
    | some θ' => EntailsUnifier Γ θ' := by
  induction C generalizing θ with
  | nil => exact hθ
  | cons e rest ih =>
      rcases e with ⟨r, s⟩
      have hrs : Entails Γ (.ceq (r.subst θ) (s.subst θ)) :=
        ((entailsUnifier_dim hθ r).symm.trans (hC (r, s) List.mem_cons_self)).trans
          (entailsUnifier_dim hθ s)
      have hrest : ∀ e' ∈ rest, Entails Γ (eqc e') :=
        fun e' he' => hC e' (List.mem_cons_of_mem _ he')
      simp only [solve]
      cases heq : (r.subst θ == s.subst θ) with
      | true =>
          simp only [↓reduceIte]
          exact ih θ hrest hθ
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases hr : r.subst θ with
          | var n =>
              rw [hr] at hrs
              exact ih (assign θ n (s.subst θ)) hrest (entailsUnifier_assign hθ hrs)
          | zero =>
              cases hs : s.subst θ with
              | var n =>
                  rw [hr, hs] at hrs
                  exact ih (assign θ n .zero) hrest (entailsUnifier_assign hθ hrs.symm)
              | one => rw [hr, hs] at hrs; exact hrs
              | zero => exact ih θ hrest hθ
          | one =>
              cases hs : s.subst θ with
              | var n =>
                  rw [hr, hs] at hrs
                  exact ih (assign θ n .one) hrest (entailsUnifier_assign hθ hrs.symm)
              | zero => rw [hr, hs] at hrs; exact hrs.symm
              | one => exact ih θ hrest hθ

theorem branchOk_entails {d : Nat} (a : Cof d) (C : List (Eqn d)) (Γ : List (Cof d))
    (h : branchOk a C = true) : Entails (C.map eqc ++ Γ) a := by
  let G := C.map eqc ++ Γ
  have hC : ∀ e ∈ C, Entails G (eqc e) :=
    fun e he => .hyp (List.mem_append_left _ (List.mem_map_of_mem he))
  have hs := solve_entails G C DSub.id hC (fun k => .refl (.var k))
  unfold branchOk at h
  cases hsol : solve DSub.id C with
  | none =>
      rw [hsol] at hs
      exact .absurd hs
  | some θ =>
      rw [hsol] at hs h
      rcases List.any_eq_true.mp h with ⟨D, hD, hall⟩
      refine (nf_equiv a G).2 (in_dnf hD (conj_intro D fun e he => ?_))
      have heq : e.1.subst θ = e.2.subst θ := beq_iff_eq.mp (List.all_eq_true.mp hall e he)
      have h1 := entailsUnifier_dim hs e.1
      have h2 := entailsUnifier_dim hs e.2
      rw [heq] at h1
      exact h1.trans h2.symm

theorem entails_split {d : Nat} (a : Cof d) (Ds : List (List (List (Eqn d)))) :
    ∀ (Γ : List (Cof d)),
      (∀ D ∈ Ds, Entails Γ (dnf D)) →
      (∀ C ∈ choices Ds, Entails (C.map eqc ++ Γ) a) →
      Entails Γ a := by
  induction Ds with
  | nil =>
      intro Γ _ hC
      exact hC [] List.mem_cons_self
  | cons D Ds ih =>
      intro Γ hD hC
      refine dnf_elim (hD D List.mem_cons_self) fun C0 hC0 => ?_
      refine ih (conj C0 :: Γ) (fun D' hD' => ?_) (fun C' hC' => ?_)
      · exact (hD D' (List.mem_cons_of_mem _ hD')).weaken fun _ hx => List.mem_cons_of_mem _ hx
      · have hmem : C0 ++ C' ∈ choices (D :: Ds) :=
          List.mem_flatMap.mpr ⟨C0, hC0, List.mem_map_of_mem hC'⟩
        refine (hC (C0 ++ C') hmem).cut_all fun x hx => ?_
        rw [List.map_append, List.append_assoc] at hx
        rcases List.mem_append.mp hx with h1 | h2
        · rcases List.mem_map.mp h1 with ⟨e, he, rfl⟩
          exact conj_proj he (.hyp (List.mem_append_right _ List.mem_cons_self))
        · rcases List.mem_append.mp h2 with h21 | h22
          · exact .hyp (List.mem_append_left _ h21)
          · exact .hyp (List.mem_append_right _ (List.mem_cons_of_mem _ h22))

/-- **Main Soundness Theorem for Cartesian Cofibrations (`entailsDec_sound`):** -/
theorem entailsDec_sound {d : Nat} (Φ : List (Cof d)) (a : Cof d)
    (h : entailsDec d Φ a = true) : Entails Φ a := by
  refine entails_split a (Φ.map nf) Φ (fun D hD => ?_) (fun C hC => ?_)
  · rcases List.mem_map.mp hD with ⟨c, hc, rfl⟩
    exact (nf_equiv c Φ).1 (.hyp hc)
  · exact branchOk_entails a C Φ (List.all_eq_true.mp h C hC)

/-! ### Completeness of `entailsDec` & Completeness of `Entails` for the Cube Model -/

theorem assign_idem {d : Nat} (θ : DSub d d) (n : Fin d) (t : Dim d)
    (hneq : t ≠ .var n) (hinv : ∀ k, (θ k).subst θ = θ k)
    (ht : t.subst θ = t) (hn : θ n = .var n) :
    (∀ k, (assign θ n t k).subst (assign θ n t) = assign θ n t k) ∧
    (∀ r s : Dim d, r.subst θ = s.subst θ → r.subst (assign θ n t) = s.subst (assign θ n t)) ∧
    ((.var n : Dim d).subst (assign θ n t) = t.subst (assign θ n t)) := by
  have hd_t : t.subst (dassign n t) = t := by
    cases t with
    | zero => rfl
    | one => rfl
    | var m =>
        simp only [Dim.subst, dassign]
        split
        · rename_i heq; subst heq; exact absurd rfl hneq
        · rfl
  have hd_n : (.var n : Dim d).subst (dassign n t) = t := by
    simp [Dim.subst, dassign]
  have hcomp_t : t.subst (assign θ n t) = t := by
    rw [assign, ← Dim.subst_comp, ht, hd_t]
  refine ⟨?_, ?_, ?_⟩
  · intro k
    have hstep : (assign θ n t k).subst (assign θ n t) =
        ((θ k).subst (dassign n t)).subst (assign θ n t) := rfl
    rw [hstep]
    cases htk : θ k with
    | zero => simp [assign, DSub.comp, htk, Dim.subst]
    | one => simp [assign, DSub.comp, htk, Dim.subst]
    | var m =>
        by_cases hm : m = n
        · have hdn : (Dim.var m).subst (dassign n t) = t := by simp [Dim.subst, dassign, hm]
          rw [hdn, hcomp_t]
          simp [assign, DSub.comp, htk, Dim.subst, dassign, hm]
        · have hmk : θ m = .var m := by
            have := hinv k; rw [htk] at this; exact this
          simp [assign, DSub.comp, Dim.subst, hmk, dassign, htk, hm]
  · intro r s hrs
    simp only [assign, ← Dim.subst_comp, hrs]
  · have h1 : (Dim.var n).subst (assign θ n t) = t := by
      simp [Dim.subst, assign, DSub.comp, hn, dassign]
    rw [h1, hcomp_t]

theorem solve_unifies {d : Nat} (C : List (Eqn d)) (θ θ' : DSub d d)
    (hinv : ∀ k, (θ k).subst θ = θ k)
    (hsol : solve θ C = some θ') :
    (∀ k, (θ' k).subst θ' = θ' k) ∧
    (∀ r s : Dim d, r.subst θ = s.subst θ → r.subst θ' = s.subst θ') ∧
    (∀ e ∈ C, e.1.subst θ' = e.2.subst θ') := by
  induction C generalizing θ with
  | nil =>
      simp only [solve, Option.some.injEq] at hsol; subst hsol
      exact ⟨hinv, fun _ _ h => h, fun _ he => nomatch he⟩
  | cons e rest ih =>
      rcases e with ⟨r, s⟩
      simp only [solve] at hsol
      split at hsol
      · rename_i heq
        obtain ⟨hi, hp, hr⟩ := ih θ hinv hsol
        exact ⟨hi, hp, fun e' he' => by
          cases he' with
          | head => exact hp r s (beq_iff_eq.mp heq)
          | tail _ ht => exact hr _ ht⟩
      · rename_i hne_b
        have hne : r.subst θ ≠ s.subst θ := fun h => hne_b (beq_iff_eq.mpr h)
        have hdim_idem : ∀ u : Dim d, (u.subst θ).subst θ = u.subst θ := fun u => by
          cases u with | zero => rfl | one => rfl | var k => exact hinv k
        cases hr : r.subst θ with
        | var n =>
            rw [hr] at hsol hne
            have hn : θ n = .var n := by
              have := hdim_idem r; rw [hr] at this; exact this
            obtain ⟨ha_idem, ha_pres, ha_eq⟩ :=
              assign_idem θ n (s.subst θ) (Ne.symm hne) hinv (hdim_idem s) hn
            obtain ⟨hi, hp, hrest⟩ := ih (assign θ n (s.subst θ)) ha_idem hsol
            refine ⟨hi, fun u v huv => hp u v (ha_pres u v huv), fun e' he' => ?_⟩
            cases he' with
            | head =>
                have hrs1 : r.subst (assign θ n (s.subst θ)) = s.subst (assign θ n (s.subst θ)) := by
                  have hsub : ∀ u : Dim d, u.subst (assign θ n (s.subst θ)) =
                      (u.subst θ).subst (assign θ n (s.subst θ)) := fun u => by
                    rw [assign, ← Dim.subst_comp, ← Dim.subst_comp, hdim_idem u]
                  rw [hsub r, hsub s, hr]
                  exact ha_eq
                exact hp r s hrs1
            | tail _ ht => exact hrest _ ht
        | zero =>
            cases hs : s.subst θ with
            | var n =>
                rw [hr, hs] at hsol hne
                have hn : θ n = .var n := by
                  have := hdim_idem s; rw [hs] at this; exact this
                obtain ⟨ha_idem, ha_pres, ha_eq⟩ :=
                  assign_idem θ n .zero hne hinv rfl hn
                obtain ⟨hi, hp, hrest⟩ := ih (assign θ n .zero) ha_idem hsol
                refine ⟨hi, fun u v huv => hp u v (ha_pres u v huv), fun e' he' => ?_⟩
                cases he' with
                | head =>
                    have hrs1 : r.subst (assign θ n .zero) = s.subst (assign θ n .zero) := by
                      have hsub : ∀ u : Dim d, u.subst (assign θ n .zero) =
                          (u.subst θ).subst (assign θ n .zero) := fun u => by
                        rw [assign, ← Dim.subst_comp, ← Dim.subst_comp, hdim_idem u]
                      rw [hsub r, hsub s, hr, hs]
                      exact ha_eq.symm
                    exact hp r s hrs1
                | tail _ ht => exact hrest _ ht
            | one => rw [hr, hs] at hsol; cases hsol
            | zero => rw [hr, hs] at hne; exact absurd rfl hne
        | one =>
            cases hs : s.subst θ with
            | var n =>
                rw [hr, hs] at hsol hne
                have hn : θ n = .var n := by
                  have := hdim_idem s; rw [hs] at this; exact this
                obtain ⟨ha_idem, ha_pres, ha_eq⟩ :=
                  assign_idem θ n .one hne hinv rfl hn
                obtain ⟨hi, hp, hrest⟩ := ih (assign θ n .one) ha_idem hsol
                refine ⟨hi, fun u v huv => hp u v (ha_pres u v huv), fun e' he' => ?_⟩
                cases he' with
                | head =>
                    have hrs1 : r.subst (assign θ n .one) = s.subst (assign θ n .one) := by
                      have hsub : ∀ u : Dim d, u.subst (assign θ n .one) =
                          (u.subst θ).subst (assign θ n .one) := fun u => by
                        rw [assign, ← Dim.subst_comp, ← Dim.subst_comp, hdim_idem u]
                      rw [hsub r, hsub s, hr, hs]
                      exact ha_eq.symm
                    exact hp r s hrs1
                | tail _ ht => exact hrest _ ht
            | zero => rw [hr, hs] at hsol; cases hsol
            | one => rw [hr, hs] at hne; exact absurd rfl hne

theorem choices_pick {α : Type} (Ds : List (List (List α))) (C : List α) (D : List (List α))
    (hC : C ∈ choices Ds) (hD : D ∈ Ds) :
    ∃ C0 ∈ D, ∀ e ∈ C0, e ∈ C := by
  induction Ds generalizing C with
  | nil => cases hD
  | cons D' Ds ih =>
      rcases List.mem_flatMap.mp hC with ⟨C0, hC0, hC'⟩
      rcases List.mem_map.mp hC' with ⟨C1, hC1, rfl⟩
      cases hD with
      | head => exact ⟨C0, hC0, fun e he => List.mem_append_left _ he⟩
      | tail _ ht =>
          obtain ⟨C2, hC2, hsub⟩ := ih C1 hC1 ht
          exact ⟨C2, hC2, fun e he => List.mem_append_right _ (hsub e he)⟩

/-- **Completeness for the Cube Model (`models_entailsDec`):** -/
theorem models_entailsDec {d : Nat} (Φ : List (Cof d)) (a : Cof d)
    (hm : Models Φ a) : entailsDec d Φ a = true := by
  unfold entailsDec
  rw [List.all_eq_true]
  intro C hC
  unfold branchOk
  cases hsol : solve DSub.id C with
  | none => rfl
  | some θ =>
      obtain ⟨_, _, hu⟩ := solve_unifies C DSub.id θ (fun _ => rfl) hsol
      have ha : Sat θ a := by
        refine hm θ fun c hc => (sat_nf θ c).2 ?_
        obtain ⟨C0, hC0, hsub⟩ := choices_pick (Φ.map nf) C (nf c) hC (List.mem_map_of_mem hc)
        exact ⟨C0, hC0, fun e he => hu e (hsub e he)⟩
      rcases (sat_nf θ a).1 ha with ⟨D, hD, hsat⟩
      exact List.any_eq_true.mpr ⟨D, hD, List.all_eq_true.mpr fun e he => beq_iff_eq.mpr (hsat e he)⟩

theorem entailsDec_complete {d : Nat} (Φ : List (Cof d)) (a : Cof d)
    (h : Entails Φ a) : entailsDec d Φ a = true :=
  models_entailsDec Φ a (entails_models h)

theorem models_iff_entails {d : Nat} (Φ : List (Cof d)) (a : Cof d) :
    Models Φ a ↔ Entails Φ a :=
  ⟨fun hm => entailsDec_sound Φ a (models_entailsDec Φ a hm), entails_models⟩

theorem cofEqDec_sound {d : Nat} (Φ : List (Cof d)) (a b : Cof d)
    (h : cofEqDec d Φ a b = true) : CofEq Φ a b := by
  simp only [cofEqDec, Bool.and_eq_true] at h
  exact ⟨entailsDec_sound _ _ h.1, entailsDec_sound _ _ h.2⟩

theorem cofEqDec_complete {d : Nat} (Φ : List (Cof d)) (a b : Cof d)
    (h : CofEq Φ a b) : cofEqDec d Φ a b = true := by
  simp only [cofEqDec, Bool.and_eq_true]
  exact ⟨entailsDec_complete _ _ h.1, entailsDec_complete _ _ h.2⟩

/-! ## 6. Concrete Positive & Mandatory Negative Tests (Verified by `rfl`) -/

/-- Mandatory negative test: rejects Boolean excluded middle `i = 0 ∨ i = 1` on a generic dimension. -/
theorem test_reject_dim_em :
    entailsDec 1 [] (.cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one)) = false := rfl

/-- Freshness + conjunction: `∀ i. ((i = j ∧ j = 0) ∨ j = 1) ⊢ j = 1`. -/
theorem test_all_fresh_conj :
    entailsDec 1
      [.call (.cor (.cand (.ceq (.var 0) (.var 1)) (.ceq (.var 1) .zero)) (.ceq (.var 1) .one))]
      (.ceq (.var 0) .one) = true := rfl

/-- Distribution of `∧` over `∨`. -/
theorem test_and_or_distrib :
    entailsDec 2
      [.cand (.ceq (.var 1) .zero) (.cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one))]
      (.cor (.cand (.ceq (.var 1) .zero) (.ceq (.var 0) .zero))
            (.cand (.ceq (.var 0) .one) (.ceq (.var 1) .zero))) = true := rfl

/-- Inconsistent diagonal face `i = j, i = 0, j = 1 ⊢ ⊥`. -/
theorem test_diagonal_contradiction :
    entailsDec 2 [.ceq (.var 0) (.var 1), .ceq (.var 0) .zero, .ceq (.var 1) .one] .cbot = true := rfl

/-- Cofibration interprovability: `(i = 0 ∧ j = 1) ∨ ⊥ ≡ (j = 1 ∧ i = 0)`. -/
theorem test_cof_eq_comm_bot :
    cofEqDec 2 []
      (.cor (.cand (.ceq (.var 0) .zero) (.ceq (.var 1) .one)) .cbot)
      (.cand (.ceq (.var 1) .one) (.ceq (.var 0) .zero)) = true := rfl

#print axioms nf
#print axioms solve
#print axioms entailsDec
#print axioms entailsDec_sound
#print axioms entailsDec_complete
#print axioms models_iff_entails
#print axioms test_reject_dim_em

end Feijoa.Experiments.CubicalCof
