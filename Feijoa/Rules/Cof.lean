module

public import Feijoa.Syntax.Cof

@[expose] public section

/-!
# Declarative Cartesian Cofibration Entailment (`Feijoa.Rules.Cof`)

Defines the 12-rule declarative Cartesian cofibration entailment relation
`CofEntails Φ φ` (Angiuli et al. §2.4, §2.16; Loquat `C1a-Conj`; ADR-08),
mutual entailment `CofEq`, pointwise face-context entailment `FaceEntails`,
and structural admissibility (`weaken`, `dsubst`, `dshift`, `cut_all`, `cut1`,
`symm`, `trans`, `all_mono`).

All definitions and proofs stay strictly within `[propext, Quot.sound]`.
-/

namespace Feijoa.Rules

open Feijoa.Syntax

/-! ## 1. Declarative Entailment (`CofEntails`) -/

/-- Declarative Cartesian cofibration entailment `Ψ ∣ Φ ⊢ a`. -/
inductive CofEntails : {d : Nat} → FaceCtx d → Cof d → Prop where
  | hyp {d : Nat} {Φ : FaceCtx d} {a : Cof d} :
      a ∈ Φ → CofEntails Φ a
  | or_l {d : Nat} {Φ : FaceCtx d} {a b : Cof d} :
      CofEntails Φ a → CofEntails Φ (.cor a b)
  | or_r {d : Nat} {Φ : FaceCtx d} {a b : Cof d} :
      CofEntails Φ b → CofEntails Φ (.cor a b)
  | or_elim {d : Nat} {Φ : FaceCtx d} {a b c : Cof d} :
      CofEntails (a :: Φ) c → CofEntails (b :: Φ) c → CofEntails Φ (.cor a b) → CofEntails Φ c
  | and_intro {d : Nat} {Φ : FaceCtx d} {a b : Cof d} :
      CofEntails Φ a → CofEntails Φ b → CofEntails Φ (.cand a b)
  | and_elim {d : Nat} {Φ : FaceCtx d} {a b c : Cof d} :
      CofEntails Φ (.cand a b) → CofEntails (b :: a :: Φ) c → CofEntails Φ c
  | all_intro {d : Nat} {Φ : FaceCtx d} {a : Cof (d + 1)} :
      CofEntails Φ.dshift a → CofEntails Φ (.call a)
  | all_elim {d : Nat} {Φ : FaceCtx d} {a : Cof (d + 1)} (r : Dim d) :
      CofEntails Φ (.call a) → CofEntails Φ (a.dsubst1 r)
  | absurd {d : Nat} {Φ : FaceCtx d} {c : Cof d} :
      CofEntails Φ .cbot → CofEntails Φ c
  | refl {d : Nat} {Φ : FaceCtx d} (r : Dim d) :
      CofEntails Φ (.ceq r r)
  | transport {d : Nat} {Φ : FaceCtx d} (a : Cof (d + 1)) (r s : Dim d) :
      CofEntails Φ (.ceq r s) → CofEntails Φ (a.dsubst1 r) → CofEntails Φ (a.dsubst1 s)
  | all_fresh {d : Nat} {Φ : FaceCtx d} {a : Cof (d + 1)} (r : Dim d) :
      CofEntails Φ (.call (.cor (.ceq (.var 0) r.dshift) a)) → CofEntails Φ (.call a)

/-- Cofibration equivalence (interprovability under `Φ`). -/
def CofEq {d : Nat} (Φ : FaceCtx d) (a b : Cof d) : Prop :=
  CofEntails (a :: Φ) b ∧ CofEntails (b :: Φ) a

/-- Pointwise face-context entailment: `Ψ` entails every hypothesis in `Φ`. -/
def FaceEntails {d : Nat} (Ψ Φ : FaceCtx d) : Prop :=
  ∀ φ ∈ Φ, CofEntails Ψ φ

/-! ## 2. Derived Rules & Structural Admissibility -/

theorem CofEntails.head {d : Nat} (Φ : FaceCtx d) (a : Cof d) : CofEntails (a :: Φ) a :=
  .hyp List.mem_cons_self

theorem CofEntails.and_l {d : Nat} {Φ : FaceCtx d} {a b : Cof d} (h : CofEntails Φ (.cand a b)) :
    CofEntails Φ a :=
  .and_elim h (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))

theorem CofEntails.and_r {d : Nat} {Φ : FaceCtx d} {a b : Cof d} (h : CofEntails Φ (.cand a b)) :
    CofEntails Φ b :=
  .and_elim h (.hyp List.mem_cons_self)

theorem CofEntails.symm {d : Nat} {Φ : FaceCtx d} {r s : Dim d} (h : CofEntails Φ (.ceq r s)) :
    CofEntails Φ (.ceq s r) := by
  have ht := CofEntails.transport (.ceq (.var 0) r.dshift) r s h
  have h1 : (Cof.ceq (.var 0) r.dshift).dsubst1 r = .ceq r r := by
    simp only [Cof.dsubst1, Cof.dsubst]; congr 1; exact Dim.dsubst1_dshift r r
  have h2 : (Cof.ceq (.var 0) r.dshift).dsubst1 s = .ceq s r := by
    simp only [Cof.dsubst1, Cof.dsubst]; congr 1; exact Dim.dsubst1_dshift s r
  rw [h1, h2] at ht
  exact ht (.refl r)

theorem CofEntails.trans {d : Nat} {Φ : FaceCtx d} {r s t : Dim d}
    (hrs : CofEntails Φ (.ceq r s)) (hst : CofEntails Φ (.ceq s t)) :
    CofEntails Φ (.ceq r t) := by
  have ht := CofEntails.transport (.ceq r.dshift (.var 0)) s t hst
  have h1 : (Cof.ceq r.dshift (.var 0)).dsubst1 s = .ceq r s := by
    simp only [Cof.dsubst1, Cof.dsubst]; congr 1; exact Dim.dsubst1_dshift s r
  have h2 : (Cof.ceq r.dshift (.var 0)).dsubst1 t = .ceq r t := by
    simp only [Cof.dsubst1, Cof.dsubst]; congr 1; exact Dim.dsubst1_dshift t r
  rw [h1, h2] at ht
  exact ht hrs

theorem CofEntails.weaken {d : Nat} {Φ Ψ : FaceCtx d} {a : Cof d}
    (h : CofEntails Φ a) (hsub : ∀ x ∈ Φ, x ∈ Ψ) : CofEntails Ψ a := by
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
      rw [FaceCtx.dshift, List.mem_map] at hx ⊢
      rcases hx with ⟨y, hy, rfl⟩
      exact ⟨y, hsub _ hy, rfl⟩
  | all_elim r _ ih => exact .all_elim r (ih hsub)
  | absurd _ ih => exact .absurd (ih hsub)
  | refl r => exact .refl r
  | transport a r s _ _ ih1 ih2 => exact .transport a r s (ih1 hsub) (ih2 hsub)
  | all_fresh r _ ih => exact .all_fresh r (ih hsub)

theorem CofEntails.dsubst {k d : Nat} {Φ : FaceCtx d} {a : Cof d}
    (h : CofEntails Φ a) (σ : DSub k d) : CofEntails (Φ.dsubst σ) (a.dsubst σ) := by
  induction h generalizing k with
  | hyp hm => exact .hyp (List.mem_map_of_mem hm)
  | or_l _ ih => exact .or_l (ih σ)
  | or_r _ ih => exact .or_r (ih σ)
  | or_elim _ _ _ ih1 ih2 ih3 => exact .or_elim (ih1 σ) (ih2 σ) (ih3 σ)
  | and_intro _ _ ih1 ih2 => exact .and_intro (ih1 σ) (ih2 σ)
  | and_elim _ _ ih1 ih2 => exact .and_elim (ih1 σ) (ih2 σ)
  | all_intro _ ih =>
      refine .all_intro ?_
      rw [← FaceCtx.dshift_dsubst]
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
      have hsh : r.dshift.subst (DSub.lift σ) = (r.subst σ).dshift := Dim.dshift_subst σ r
      have h0 : (Dim.var 0).subst (DSub.lift σ) = Dim.var 0 := rfl
      simp only [Cof.dsubst] at hih
      rw [h0, hsh] at hih
      exact .all_fresh (r.subst σ) hih

theorem CofEntails.dshift {d : Nat} {Φ : FaceCtx d} {a : Cof d} (h : CofEntails Φ a) :
    CofEntails Φ.dshift a.dshift :=
  h.dsubst DSub.shift

theorem CofEntails.cut_all {d : Nat} {Φ Ψ : FaceCtx d} {a : Cof d}
    (h : CofEntails Φ a) (hΨ : FaceEntails Ψ Φ) : CofEntails Ψ a := by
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
      rw [FaceCtx.dshift, List.mem_map] at hx
      rcases hx with ⟨y, hy, rfl⟩
      exact (hΨ y hy).dshift
  | all_elim r _ ih => exact .all_elim r (ih hΨ)
  | absurd _ ih => exact .absurd (ih hΨ)
  | refl r => exact .refl r
  | transport a r s _ _ ih1 ih2 => exact .transport a r s (ih1 hΨ) (ih2 hΨ)
  | all_fresh r _ ih => exact .all_fresh r (ih hΨ)

theorem CofEntails.cut1 {d : Nat} {Φ : FaceCtx d} {a b : Cof d}
    (ha : CofEntails Φ a) (hb : CofEntails (a :: Φ) b) : CofEntails Φ b :=
  hb.cut_all fun x hx => by
    cases hx with
    | head => exact ha
    | tail _ ht => exact .hyp ht

theorem CofEntails.all_mono {d : Nat} {Φ : FaceCtx d} {a b : Cof (d + 1)}
    (ha : CofEntails Φ (.call a)) (hab : CofEntails (a :: Φ.dshift) b) :
    CofEntails Φ (.call b) := by
  refine .all_intro (CofEntails.cut1 ?_ hab)
  have h1 := CofEntails.all_elim (Dim.var 0) ha.dshift
  have heq : (a.dsubst (DSub.lift DSub.shift)).dsubst1 (.var 0) = a := by
    rw [Cof.dsubst1, Cof.dsubst_comp]
    have hc : DSub.comp (DSub.single (.var 0)) (DSub.lift (DSub.shift (d := d))) = DSub.id := by
      funext i; exact Fin.cases rfl (fun _ => rfl) i
    rw [hc, Cof.dsubst_id]
  simpa [Cof.dsubst, heq] using h1

theorem FaceEntails.refl {d : Nat} (Φ : FaceCtx d) : FaceEntails Φ Φ :=
  fun _ h => .hyp h

theorem FaceEntails.lift {d : Nat} {Ψ Φ : FaceCtx d} (h : FaceEntails Ψ Φ) :
    FaceEntails Ψ.dshift Φ.dshift := by
  intro φ hφ
  rw [FaceCtx.dshift, List.mem_map] at hφ
  rcases hφ with ⟨ψ, hψ, rfl⟩
  exact (h ψ hψ).dshift

theorem FaceEntails.cons {d : Nat} {Ψ Φ : FaceCtx d} {φ : Cof d}
    (h : FaceEntails Ψ Φ) : FaceEntails (φ :: Ψ) (φ :: Φ) := by
  intro ψ hψ
  cases hψ with
  | head => exact .head _ _
  | tail _ ht => exact (h ψ ht).weaken (fun _ hy => List.mem_cons_of_mem _ hy)

theorem FaceEntails.dsubst {k d : Nat} {Ψ Φ : FaceCtx d} (h : FaceEntails Ψ Φ) (σ : DSub k d) :
    FaceEntails (Ψ.dsubst σ) (Φ.dsubst σ) := by
  intro φ hφ
  rw [FaceCtx.dsubst, List.mem_map] at hφ
  rcases hφ with ⟨ψ, hψ, rfl⟩
  exact (h ψ hψ).dsubst σ

end Feijoa.Rules
