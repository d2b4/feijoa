import Feijoa.Rules.Cof
import Feijoa.Rules.CofDec.Defs

namespace Feijoa.Rules

open Feijoa.Syntax

/-! ## 1. Cube Satisfaction Semantics (`CofSat`, `CofModels`) -/

def CofSat {k d : Nat} (σ : DSub k d) : Cof d → Prop
  | .ceq r s => r.subst σ = s.subst σ
  | .cor a b => CofSat σ a ∨ CofSat σ b
  | .cand a b => CofSat σ a ∧ CofSat σ b
  | .call a => CofSat (DSub.lift σ) a

theorem cofSat_dsubst {m k d : Nat} (τ : DSub m k) (σ : DSub k d) :
    ∀ (a : Cof d), CofSat τ (a.dsubst σ) ↔ CofSat (DSub.comp τ σ) a
  | .ceq r s => by simp [CofSat, Cof.dsubst, Dim.subst_comp]
  | .cor a b => by simp [CofSat, Cof.dsubst, cofSat_dsubst τ σ a, cofSat_dsubst τ σ b]
  | .cand a b => by simp [CofSat, Cof.dsubst, cofSat_dsubst τ σ a, cofSat_dsubst τ σ b]
  | .call a => by simp [CofSat, Cof.dsubst, cofSat_dsubst (DSub.lift τ) (DSub.lift σ) a, DSub.lift_comp]

theorem cofSat_mono {m k d : Nat} (τ : DSub m k) (σ : DSub k d) :
    ∀ (a : Cof d), CofSat σ a → CofSat (DSub.comp τ σ) a
  | .ceq r s, h => by
      simp only [CofSat] at h ⊢
      rw [← Dim.subst_comp, ← Dim.subst_comp, h]
  | .cor a b, h => h.elim (fun ha => Or.inl (cofSat_mono τ σ a ha)) (fun hb => Or.inr (cofSat_mono τ σ b hb))
  | .cand a b, h => ⟨cofSat_mono τ σ a h.1, cofSat_mono τ σ b h.2⟩
  | .call a, h => by
      simp only [CofSat] at h ⊢
      rw [← DSub.lift_comp]
      exact cofSat_mono (DSub.lift τ) (DSub.lift σ) a h

/-- Cube-model semantic entailment: every cube map satisfying `Φ` satisfies `a`. -/
def CofModels {d : Nat} (Φ : FaceCtx d) (a : Cof d) : Prop :=
  ∀ {k : Nat} (σ : DSub k d), (∀ c ∈ Φ, CofSat σ c) → CofSat σ a

theorem cofEntails_models {d : Nat} {Φ : FaceCtx d} {a : Cof d} (h : CofEntails Φ a) :
    CofModels Φ a := by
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
      rw [FaceCtx.dshift, List.mem_map] at hc
      rcases hc with ⟨y, hy, rfl⟩
      rw [Cof.dshift, cofSat_dsubst, DSub.shift_lift]
      exact cofSat_mono DSub.shift σ y (hΦ y hy)
  | all_elim r _ ih =>
      intro k σ hΦ
      have hall := ih σ hΦ
      rw [Cof.dsubst1, cofSat_dsubst, ← DSub.single_lift]
      exact cofSat_mono (DSub.single (r.subst σ)) (DSub.lift σ) _ hall
  | absurd _ ih =>
      intro k σ hΦ
      have hbot := ih σ hΦ
      cases hbot
  | refl _ => intro _ _ _; rfl
  | transport a r s _ _ ih1 ih2 =>
      intro k σ hΦ
      have heq : r.subst σ = s.subst σ := ih1 σ hΦ
      have hr := ih2 σ hΦ
      rw [Cof.dsubst1, cofSat_dsubst, ← DSub.single_lift] at hr ⊢
      rwa [← heq]
  | all_fresh r _ ih =>
      intro k σ hΦ
      rcases ih σ hΦ with heq | ha
      · simp only [CofSat, Dim.subst, DSub.lift, Fin.cases_zero] at heq
        have hne : r.dshift.subst (DSub.lift σ) ≠ .var 0 :=
          Dim.lift_subst_neq0 σ (by cases r <;> rfl)
        exact absurd heq.symm hne
      · exact ha

/-! ## 2. DNF Normal Form (`cofNf`) & Syntactic / Semantic Equivalence -/


/-! ### DNF Syntactic Rules & `cofNf_equiv` -/

theorem conj_intro {d : Nat} {Φ : FaceCtx d} (C : List (DimEqn d))
    (h : ∀ e ∈ C, CofEntails Φ (eqc e)) : CofEntails Φ (conj C) := by
  induction C with
  | nil => exact .refl .zero
  | cons e C ih =>
      exact .and_intro (h e List.mem_cons_self)
        (ih fun e' he' => h e' (List.mem_cons_of_mem _ he'))

theorem conj_proj {d : Nat} {Φ : FaceCtx d} {C : List (DimEqn d)} {e : DimEqn d}
    (he : e ∈ C) (h : CofEntails Φ (conj C)) : CofEntails Φ (eqc e) := by
  induction C with
  | nil => cases he
  | cons e' C ih =>
      cases he with
      | head => exact h.and_l
      | tail _ ht => exact ih ht h.and_r

theorem in_dnf {d : Nat} {Φ : FaceCtx d} {C : List (DimEqn d)} {Ds : List (List (DimEqn d))}
    (hC : C ∈ Ds) (h : CofEntails Φ (conj C)) : CofEntails Φ (dnf Ds) := by
  induction Ds with
  | nil => cases hC
  | cons C' Ds ih =>
      cases hC with
      | head => exact .or_l h
      | tail _ ht => exact .or_r (ih ht)

theorem dnf_elim {d : Nat} {Φ : FaceCtx d} {Ds : List (List (DimEqn d))} {c : Cof d}
    (h : CofEntails Φ (dnf Ds))
    (hC : ∀ C ∈ Ds, CofEntails (conj C :: Φ) c) : CofEntails Φ c := by
  induction Ds generalizing Φ with
  | nil => exact .absurd h
  | cons C Ds ih =>
      refine .or_elim (hC C List.mem_cons_self) ?_ h
      refine ih (.head _ _) fun C' hC' => ?_
      exact (hC C' (List.mem_cons_of_mem _ hC')).weaken fun x hx => by
        cases hx with
        | head => exact List.mem_cons_self
        | tail _ ht => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)

theorem dnf_sub {d : Nat} {Φ : FaceCtx d} {Ds Ds' : List (List (DimEqn d))}
    (hsub : ∀ C ∈ Ds, C ∈ Ds') (h : CofEntails Φ (dnf Ds)) : CofEntails Φ (dnf Ds') :=
  dnf_elim h fun C hC => in_dnf (hsub C hC) (.head _ _)

theorem dshift_conj {d : Nat} (C : List (DimEqn d)) :
    (conj C).dshift = conj (C.map eshift) := by
  induction C with
  | nil => rfl
  | cons e C ih => simp only [conj, Cof.dshift, Cof.dsubst, List.map_cons, eqc, eshift]; rw [← ih]

theorem dshift_dnf {d : Nat} (Ds : List (List (DimEqn d))) :
    (dnf Ds).dshift = dnf (Ds.map (List.map eshift)) := by
  induction Ds with
  | nil => rfl
  | cons C Ds ih =>
      simp only [dnf, Cof.dshift, Cof.dsubst, List.map_cons]
      rw [← dshift_conj, ← ih]

@[simp] private theorem dimEqb_eq {d : Nat} (r s : Dim d) :
    dimEqb r s = decide (r = s) := by
  cases r with
  | zero => cases s <;> rfl
  | one => cases s <;> rfl
  | var i =>
      cases s with
      | zero => rfl
      | one => rfl
      | var j =>
          simp only [dimEqb, Dim.var.injEq, Fin.ext_iff]
          by_cases heq : i.val = j.val <;> simp [heq]

@[simp] private theorem dimIsVar0_eq {d : Nat} (r : Dim (d + 1)) :
    dimIsVar0 r = r.isVar0 := by
  cases r with
  | zero => rfl
  | one => rfl
  | var i =>
      rcases i with ⟨_ | k, hk⟩
      · rfl
      · rfl

@[simp] private theorem dimDown0_eq {d : Nat} (r : Dim (d + 1)) :
    dimDown0 r = r.down0 := by
  cases r with
  | zero => rfl
  | one => rfl
  | var i =>
      rcases i with ⟨_ | k, hk⟩
      · rfl
      · rfl

/-! ### `Id` runs of the counted sources (issue #124)

Production runs the counted sources of `Defs.lean` in `Id`. These lemmas state what each run
computes in the terms the proofs below use. -/

theorem listAppendM_id {α : Type} : ∀ (xs ys : List α), Id.run (listAppendM xs ys) = xs ++ ys
  | [], _ => rfl
  | x :: xs, ys => by
      show x :: Id.run (listAppendM xs ys) = _
      rw [listAppendM_id xs ys]; rfl

theorem listAllM_id {α : Type} (f : α → Id Bool) :
    ∀ (xs : List α), Id.run (listAllM f xs) = xs.all fun x => Id.run (f x)
  | [] => rfl
  | x :: xs => by
      show (match Id.run (f x) with | true => Id.run (listAllM f xs) | false => false) = _
      rw [listAllM_id f xs, List.all_cons]
      cases Id.run (f x) <;> rfl

theorem listAnyM_id {α : Type} (f : α → Id Bool) :
    ∀ (xs : List α), Id.run (listAnyM f xs) = xs.any fun x => Id.run (f x)
  | [] => rfl
  | x :: xs => by
      show (match Id.run (f x) with | true => true | false => Id.run (listAnyM f xs)) = _
      rw [listAnyM_id f xs, List.any_cons]
      cases Id.run (f x) <;> rfl

theorem keepEqn0_eq {d : Nat} (e : DimEqn (d + 1)) : keepEqn0 e = (isRefl0 e || !mentions0 e) := by
  unfold keepEqn0 isRefl0 mentions0
  cases dimIsVar0 e.1 <;> cases dimIsVar0 e.2 <;> rfl

theorem edown0Flat_eq {d : Nat} (e : DimEqn (d + 1)) : edown0Flat e = edown0 e := by
  unfold edown0Flat edown0 isRefl0
  rcases e with ⟨r, s⟩
  cases r with
  | zero => cases s <;> simp [dimIsVar0, dimDown0]
  | one => cases s <;> simp [dimIsVar0, dimDown0]
  | var i =>
      rcases i with ⟨_ | k, hk⟩ <;> cases s <;> simp [dimIsVar0, dimDown0]
      all_goals (rename_i j; rcases j with ⟨_ | k', hk'⟩ <;> simp [dimIsVar0, dimDown0])

theorem keep0M_id {d : Nat} : ∀ (C : List (DimEqn (d + 1))), Id.run (keep0M C) = keep0 C
  | [] => rfl
  | e :: C => by
      show (match keepEqn0 e with | true => Id.run (keep0M C) | false => false) = _
      rw [keep0M_id C, keepEqn0_eq]
      simp only [keep0, List.all_cons]
      cases (isRefl0 e || !mentions0 e) <;> rfl

theorem down0M_id {d : Nat} : ∀ (C : List (DimEqn (d + 1))), Id.run (down0M C) = down0 C
  | [] => rfl
  | e :: C => by
      show (match edown0Flat e with | some e' => e' :: Id.run (down0M C) | none => Id.run (down0M C)) = _
      rw [down0M_id C, edown0Flat_eq]
      simp only [down0, List.filterMap_cons]
      cases edown0 e <;> rfl

theorem keepDown0M_id {d : Nat} :
    ∀ (xs : List (List (DimEqn (d + 1)))), Id.run (keepDown0M xs) = (xs.filter keep0).map down0
  | [] => rfl
  | C :: xs => by
      show (match Id.run (keep0M C) with
        | true => Id.run (down0M C) :: Id.run (keepDown0M xs)
        | false => Id.run (keepDown0M xs)) = _
      rw [keepDown0M_id xs, keep0M_id, down0M_id, List.filter_cons]
      cases keep0 C <;> rfl

theorem prefixOntoM_id {α : Type} (C : List α) :
    ∀ (ys rest : List (List α)), Id.run (prefixOntoM C ys rest) = ys.map (C ++ ·) ++ rest
  | [], _ => rfl
  | C' :: ys, rest => by
      show Id.run (listAppendM C C') :: Id.run (prefixOntoM C ys rest) = _
      rw [listAppendM_id, prefixOntoM_id C ys rest]; rfl

theorem productM_id {α : Type} :
    ∀ (xs ys : List (List α)), Id.run (productM xs ys) = xs.flatMap fun C => ys.map (C ++ ·)
  | [], _ => rfl
  | C :: xs, ys => by
      show Id.run (prefixOntoM C ys (Id.run (productM xs ys))) = _
      rw [prefixOntoM_id, productM_id xs ys, List.flatMap_cons]

theorem cofNf_ceq {d : Nat} (r s : Dim d) : cofNf (.ceq r s) = [[(r, s)]] := rfl

theorem cofNf_cor {d : Nat} (a b : Cof d) : cofNf (.cor a b) = cofNf a ++ cofNf b :=
  listAppendM_id (cofNf a) (cofNf b)

theorem cofNf_cand {d : Nat} (a b : Cof d) :
    cofNf (.cand a b) = (cofNf a).flatMap fun C => (cofNf b).map (C ++ ·) :=
  productM_id (cofNf a) (cofNf b)

theorem cofNf_call {d : Nat} (a : Cof (d + 1)) :
    cofNf (.call a) = ((cofNf a).filter keep0).map down0 :=
  keepDown0M_id (cofNf a)

theorem cofNfListM_id {d : Nat} : ∀ (Φ : FaceCtx d), Id.run (cofNfListM Φ) = Φ.map cofNf
  | [] => rfl
  | φ :: Φ => by
      show cofNf φ :: Id.run (cofNfListM Φ) = _
      rw [cofNfListM_id Φ]; rfl

private theorem conj_down0 {d : Nat} (Φ : FaceCtx (d + 1)) (C : List (DimEqn (d + 1)))
    (hk : keep0 C = true) :
    CofEntails (conj ((down0 C).map eshift) :: Φ) (conj C) := by
  refine conj_intro C fun e he => ?_
  have h1 : (isRefl0 e || !mentions0 e) = true := List.all_eq_true.mp hk e he
  cases hr : isRefl0 e with
  | true =>
      simp only [isRefl0, dimIsVar0_eq, Bool.and_eq_true] at hr
      have h1' := Dim.isVar0_eq_true hr.1
      have h2' := Dim.isVar0_eq_true hr.2
      simp only [eqc, h1', h2']
      exact .refl (.var 0)
  | false =>
      simp only [hr, Bool.false_or, Bool.not_eq_true', mentions0, dimIsVar0_eq, Bool.or_eq_false_iff] at h1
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

private theorem conj_down0_rev {d : Nat} (Φ : FaceCtx (d + 1)) (C : List (DimEqn (d + 1)))
    (_hk : keep0 C = true) :
    CofEntails (conj C :: Φ) (conj ((down0 C).map eshift)) := by
  refine conj_intro _ fun e' he' => ?_
  rw [List.mem_map] at he'
  rcases he' with ⟨e0, he0, rfl⟩
  unfold down0 at he0
  rw [List.mem_filterMap] at he0
  rcases he0 with ⟨e, he, hed⟩
  unfold edown0 at hed
  rw [dimDown0_eq, dimDown0_eq] at hed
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

private theorem conj_fresh {d : Nat} (Φ : FaceCtx (d + 1)) (C : List (DimEqn (d + 1)))
    (hk : keep0 C = false) :
    ∃ r : Dim d, CofEntails (conj C :: Φ) (.ceq (.var 0) r.dshift) := by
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
          exact ⟨t, CofEntails.cut1 (CofEntails.and_r (.head _ _))
            (ht.weaken fun x hx => by
              cases hx with
              | head => exact List.mem_cons_self
              | tail _ hxt => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hxt))⟩
      | false =>
          simp only [Bool.or_eq_false_iff, Bool.not_eq_false', isRefl0, mentions0, dimIsVar0_eq,
            Bool.and_eq_false_iff, Bool.or_eq_true] at h1
          have hhead : CofEntails (conj (e :: C) :: Φ) (eqc e) :=
            CofEntails.and_l (.head _ _)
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

private theorem strip_fresh {d : Nat} (Φ : FaceCtx d) (xs rs : List (List (DimEqn (d + 1))))
    (hx : ∀ C ∈ xs, keep0 C = false)
    (h : CofEntails Φ (.call (dnf (xs ++ rs)))) :
    CofEntails Φ (.call (dnf rs)) := by
  induction xs with
  | nil => exact h
  | cons C xs ih =>
      refine ih (fun C' hC' => hx C' (List.mem_cons_of_mem _ hC')) ?_
      obtain ⟨t, ht⟩ := conj_fresh Φ.dshift C (hx C List.mem_cons_self)
      refine .all_fresh t (CofEntails.all_mono h ?_)
      refine .or_elim ?_ (.or_r (.head _ _)) (.head _ _)
      exact .or_l (ht.weaken fun x hxm => by
        cases hxm with
        | head => exact List.mem_cons_self
        | tail _ hxt => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hxt))

private theorem cofNf_all_fwd {d : Nat} (Φ : FaceCtx d) (Ds : List (List (DimEqn (d + 1))))
    (h : CofEntails Φ (.call (dnf Ds))) :
    CofEntails Φ (dnf ((Ds.filter keep0).map down0)) := by
  let rs := Ds.filter keep0
  have hs : CofEntails Φ (.call (dnf rs)) := by
    refine strip_fresh Φ (Ds.filter fun C => !keep0 C) rs ?_ ?_
    · intro C hC; rw [List.mem_filter] at hC; cases hk : keep0 C <;> simp [hk] at hC ⊢
    · refine CofEntails.all_mono h (dnf_sub (fun C hC => ?_) (.head _ _))
      rw [List.mem_append]
      cases hk : keep0 C with
      | true => exact Or.inr (List.mem_filter.mpr ⟨hC, hk⟩)
      | false => exact Or.inl (List.mem_filter.mpr ⟨hC, by simp [hk]⟩)
  rw [← Cof.dsubst1_dshift .zero (dnf (rs.map down0))]
  refine .all_elim .zero (CofEntails.all_mono hs ?_)
  rw [dshift_dnf]
  refine dnf_elim (.head _ _) fun C hC => ?_
  have hmem : (down0 C).map eshift ∈ (rs.map down0).map (List.map eshift) :=
    List.mem_map_of_mem (List.mem_map_of_mem hC)
  have hk : keep0 C = true := (List.mem_filter.mp hC).2
  exact in_dnf hmem (conj_down0_rev _ C hk)

theorem cofNf_equiv {d : Nat} (a : Cof d) :
    ∀ (Φ : FaceCtx d),
      (CofEntails Φ a → CofEntails Φ (dnf (cofNf a))) ∧
      (CofEntails Φ (dnf (cofNf a)) → CofEntails Φ a) := by
  induction a with
  | ceq r s =>
      rw [cofNf_ceq]; intro Φ; refine ⟨?_, ?_⟩
      · intro h; exact .or_l (.and_intro h (.refl .zero))
      · intro h; refine dnf_elim h fun C hC => ?_
        simp only [List.mem_singleton] at hC; subst hC
        exact CofEntails.and_l (.head _ _)
  | cor a b iha ihb =>
      rw [cofNf_cor]; intro Φ; refine ⟨?_, ?_⟩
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
      rw [cofNf_cand]; intro Φ; refine ⟨?_, ?_⟩
      · intro h
        refine dnf_elim ((iha _).1 h.and_l) fun C hC => ?_
        have hb' : CofEntails (conj C :: Φ) b :=
          h.and_r.weaken fun _ hx => List.mem_cons_of_mem _ hx
        refine dnf_elim ((ihb _).1 hb') fun D hD => ?_
        have hmem : C ++ D ∈ (cofNf a).flatMap (fun C => (cofNf b).map (C ++ ·)) := by
          rw [List.mem_flatMap]; exact ⟨C, hC, List.mem_map_of_mem hD⟩
        refine in_dnf hmem (conj_intro _ fun e he => ?_)
        rcases List.mem_append.mp he with heC | heD
        · exact conj_proj heC (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))
        · exact conj_proj heD (.head _ _)
      · intro h
        refine dnf_elim h fun CD hCD => ?_
        simp only [List.mem_flatMap] at hCD
        rcases hCD with ⟨C, hC, hCD⟩
        rw [List.mem_map] at hCD
        rcases hCD with ⟨D, hD, rfl⟩
        refine .and_intro ((iha _).2 ?_) ((ihb _).2 ?_)
        · exact in_dnf hC (conj_intro _ fun e he => conj_proj (List.mem_append_left _ he) (.head _ _))
        · exact in_dnf hD (conj_intro _ fun e he => conj_proj (List.mem_append_right _ he) (.head _ _))
  | call a iha =>
      rw [cofNf_call]; intro Φ; refine ⟨?_, ?_⟩
      · intro h
        exact cofNf_all_fwd Φ (cofNf a) (CofEntails.all_mono h ((iha _).1 (.head _ _)))
      · intro h
        refine .all_intro ((iha _).2 ?_)
        have hsh := h.dshift
        rw [dshift_dnf] at hsh
        refine dnf_elim hsh fun C' hC' => ?_
        rw [List.mem_map] at hC'
        rcases hC' with ⟨C0, hC0, rfl⟩
        simp only [List.mem_map] at hC0
        rcases hC0 with ⟨C, hC, rfl⟩
        rw [List.mem_filter] at hC
        exact in_dnf hC.1 (conj_down0 _ C hC.2)

/-! ### Semantic Equivalence `cofSat_nf` -/

def SatConj {k d : Nat} (σ : DSub k d) (C : List (DimEqn d)) : Prop :=
  ∀ e ∈ C, CofSat σ (eqc e)

theorem cofSat_nf {k d : Nat} (σ : DSub k d) (a : Cof d) :
    CofSat σ a ↔ ∃ C ∈ cofNf a, SatConj σ C := by
  induction a generalizing k with
  | ceq r s =>
      rw [cofNf_ceq]
      constructor
      · intro h; exact ⟨[(r, s)], List.mem_singleton_self _, fun e he => by
          rw [List.mem_singleton] at he; subst he; exact h⟩
      · rintro ⟨C, hC, h⟩; simp only [List.mem_singleton] at hC; subst hC
        exact h (r, s) (List.mem_singleton_self _)
  | cor a b iha ihb =>
      simp only [CofSat, cofNf_cor, iha, ihb]
      constructor
      · rintro (⟨C, hC, h⟩ | ⟨C, hC, h⟩)
        · exact ⟨C, List.mem_append_left _ hC, h⟩
        · exact ⟨C, List.mem_append_right _ hC, h⟩
      · rintro ⟨C, hC, h⟩
        rcases List.mem_append.mp hC with h1 | h2
        · exact Or.inl ⟨C, h1, h⟩
        · exact Or.inr ⟨C, h2, h⟩
  | cand a b iha ihb =>
      simp only [CofSat, cofNf_cand, iha, ihb]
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
      simp only [CofSat, cofNf_call, iha]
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
        rw [dimDown0_eq, dimDown0_eq] at hed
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
              simp only [CofSat, eqc] at hsat ⊢
              rw [← Dim.dshift_down0 hr, ← Dim.dshift_down0 hs] at hsat
              rw [Dim.dshift_subst, Dim.dshift_subst] at hsat
              exact Dim.dshift_inj hsat
      · rintro ⟨C', hC', h⟩
        rcases List.mem_map.mp hC' with ⟨C, hC, rfl⟩
        rcases List.mem_filter.mp hC with ⟨hC, hk⟩
        refine ⟨C, hC, fun e he => ?_⟩
        have hall := List.all_eq_true.mp hk e he
        cases hr : isRefl0 e with
        | true =>
            simp only [isRefl0, dimIsVar0_eq, Bool.and_eq_true] at hr
            simp only [CofSat, eqc, Dim.isVar0_eq_true hr.1, Dim.isVar0_eq_true hr.2]
        | false =>
            simp only [hr, Bool.false_or, Bool.not_eq_true', mentions0, dimIsVar0_eq, Bool.or_eq_false_iff] at hall
            obtain ⟨r', hr', hsr⟩ := Dim.down0_of_not_var0 hall.1
            obtain ⟨s', hs', hss⟩ := Dim.down0_of_not_var0 hall.2
            have hmem : (r', s') ∈ down0 C :=
              List.mem_filterMap.mpr ⟨e, he, by simp [edown0, hr, hr', hs']⟩
            have hsat := h (r', s') hmem
            simp only [CofSat, eqc] at hsat ⊢
            rw [← hsr, ← hss, Dim.dshift_subst, Dim.dshift_subst, hsat]

/-! ## 3. Unifier (`cofSolve`), Face Enumeration (`choices`), and Verified Decider -/

/-! ### Soundness of `entailsDec` -/

def EntailsUnifier {d : Nat} (Γ : FaceCtx d) (θ : DSub d d) : Prop :=
  ∀ k : Fin d, CofEntails Γ (.ceq (.var k) (θ k))

theorem entailsUnifier_dim {d : Nat} {Γ : FaceCtx d} {θ : DSub d d}
    (h : EntailsUnifier Γ θ) : ∀ r : Dim d, CofEntails Γ (.ceq r (r.subst θ))
  | .zero => .refl .zero
  | .one => .refl .one
  | .var k => h k

theorem entailsUnifier_assign {d : Nat} {Γ : FaceCtx d} {θ : DSub d d}
    {n : Fin d} {t : Dim d}
    (hθ : EntailsUnifier Γ θ) (hn : CofEntails Γ (.ceq (.var n) t)) :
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
      by_cases hm : m = n
      · subst hm; simp only [↓reduceIte]; exact hk.trans hn
      · simp only [hm, ↓reduceIte]; exact hk

theorem cofSolve_entails {d : Nat} (Γ : FaceCtx d) (C : List (DimEqn d)) (θ : DSub d d)
    (hC : ∀ e ∈ C, CofEntails Γ (eqc e)) (hθ : EntailsUnifier Γ θ) :
    match cofSolve θ C with
    | none => CofEntails Γ .cbot
    | some θ' => EntailsUnifier Γ θ' := by
  induction C generalizing θ with
  | nil => exact hθ
  | cons e rest ih =>
      rcases e with ⟨r, s⟩
      have hrs : CofEntails Γ (.ceq (r.subst θ) (s.subst θ)) :=
        ((entailsUnifier_dim hθ r).symm.trans (hC (r, s) List.mem_cons_self)).trans
          (entailsUnifier_dim hθ s)
      have hrest : ∀ e' ∈ rest, CofEntails Γ (eqc e') :=
        fun e' he' => hC e' (List.mem_cons_of_mem _ he')
      simp only [cofSolve]
      by_cases heq : r.subst θ = s.subst θ
      · simp only [heq, ↓reduceIte]
        exact ih θ hrest hθ
      · simp only [heq, ↓reduceIte]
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

theorem branchOk_entails {d : Nat} (a : Cof d) (C : List (DimEqn d)) (Γ : FaceCtx d)
    (h : branchOk a C = true) : CofEntails (C.map eqc ++ Γ) a := by
  let G := C.map eqc ++ Γ
  have hC : ∀ e ∈ C, CofEntails G (eqc e) :=
    fun e he => .hyp (List.mem_append_left _ (List.mem_map_of_mem he))
  have hs := cofSolve_entails G C DSub.id hC (fun k => .refl (.var k))
  unfold branchOk at h
  cases hsol : cofSolve DSub.id C with
  | none =>
      rw [hsol] at hs
      exact .absurd hs
  | some θ =>
      rw [hsol] at hs h
      rcases List.any_eq_true.mp h with ⟨D, hD, hall⟩
      refine (cofNf_equiv a G).2 (in_dnf hD (conj_intro D fun e he => ?_))
      have heq : e.1.subst θ = e.2.subst θ := of_decide_eq_true (List.all_eq_true.mp hall e he)
      have h1 := entailsUnifier_dim hs e.1
      have h2 := entailsUnifier_dim hs e.2
      rw [heq] at h1
      exact h1.trans h2.symm

theorem entails_split {d : Nat} (a : Cof d) (Ds : List (List (List (DimEqn d)))) :
    ∀ (Γ : FaceCtx d),
      (∀ D ∈ Ds, CofEntails Γ (dnf D)) →
      (∀ C ∈ choices Ds, CofEntails (C.map eqc ++ Γ) a) →
      CofEntails Γ a := by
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

theorem entailsSpec_sound {d : Nat} (Φ : FaceCtx d) (a : Cof d)
    (h : entailsSpec d Φ a = true) : CofEntails Φ a := by
  refine entails_split a (Φ.map cofNf) Φ (fun D hD => ?_) (fun C hC => ?_)
  · rcases List.mem_map.mp hD with ⟨c, hc, rfl⟩
    exact (cofNf_equiv c Φ).1 (.hyp hc)
  · exact branchOk_entails a C Φ (List.all_eq_true.mp h C hC)

/-! ### Completeness of `entailsSpec` & Cube-Model Adequacy -/

private theorem assign_idem {d : Nat} (θ : DSub d d) (n : Fin d) (t : Dim d)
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
        by_cases hm : m = n
        · subst hm; exact absurd rfl hneq
        · simp only [hm, ↓reduceIte]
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

theorem cofSolve_unifies {d : Nat} (C : List (DimEqn d)) (θ θ' : DSub d d)
    (hinv : ∀ k, (θ k).subst θ = θ k)
    (hsol : cofSolve θ C = some θ') :
    (∀ k, (θ' k).subst θ' = θ' k) ∧
    (∀ r s : Dim d, r.subst θ = s.subst θ → r.subst θ' = s.subst θ') ∧
    (∀ e ∈ C, e.1.subst θ' = e.2.subst θ') := by
  induction C generalizing θ with
  | nil =>
      simp only [cofSolve, Option.some.injEq] at hsol; subst hsol
      exact ⟨hinv, fun _ _ h => h, fun _ he => nomatch he⟩
  | cons e rest ih =>
      rcases e with ⟨r, s⟩
      simp only [cofSolve] at hsol
      by_cases heq : r.subst θ = s.subst θ
      · simp only [heq, ↓reduceIte] at hsol
        obtain ⟨hi, hp, hr⟩ := ih θ hinv hsol
        exact ⟨hi, hp, fun e' he' => by
          cases he' with
          | head => exact hp r s heq
          | tail _ ht => exact hr _ ht⟩
      · simp only [heq, ↓reduceIte] at hsol
        have hdim_idem : ∀ u : Dim d, (u.subst θ).subst θ = u.subst θ := fun u => by
          cases u with | zero => rfl | one => rfl | var k => exact hinv k
        cases hr : r.subst θ with
        | var n =>
            rw [hr] at hsol heq
            have hn : θ n = .var n := by
              have := hdim_idem r; rw [hr] at this; exact this
            obtain ⟨ha_idem, ha_pres, ha_eq⟩ :=
              assign_idem θ n (s.subst θ) (Ne.symm heq) hinv (hdim_idem s) hn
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
                rw [hr, hs] at hsol heq
                have hn : θ n = .var n := by
                  have := hdim_idem s; rw [hs] at this; exact this
                obtain ⟨ha_idem, ha_pres, ha_eq⟩ :=
                  assign_idem θ n .zero heq hinv rfl hn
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
            | zero => rw [hr, hs] at heq; exact absurd rfl heq
        | one =>
            cases hs : s.subst θ with
            | var n =>
                rw [hr, hs] at hsol heq
                have hn : θ n = .var n := by
                  have := hdim_idem s; rw [hs] at this; exact this
                obtain ⟨ha_idem, ha_pres, ha_eq⟩ :=
                  assign_idem θ n .one heq hinv rfl hn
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
            | one => rw [hr, hs] at heq; exact absurd rfl heq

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

theorem models_entailsSpec {d : Nat} (Φ : FaceCtx d) (a : Cof d)
    (hm : CofModels Φ a) : entailsSpec d Φ a = true := by
  unfold entailsSpec
  rw [List.all_eq_true]
  intro C hC
  unfold branchOk
  cases hsol : cofSolve DSub.id C with
  | none => rfl
  | some θ =>
      obtain ⟨_, _, hu⟩ := cofSolve_unifies C DSub.id θ (fun _ => rfl) hsol
      have ha : CofSat θ a := by
        refine hm θ fun c hc => (cofSat_nf θ c).2 ?_
        obtain ⟨C0, hC0, hsub⟩ := choices_pick (Φ.map cofNf) C (cofNf c) hC (List.mem_map_of_mem hc)
        exact ⟨C0, hC0, fun e he => hu e (hsub e he)⟩
      rcases (cofSat_nf θ a).1 ha with ⟨D, hD, hsat⟩
      exact List.any_eq_true.mpr ⟨D, hD, List.all_eq_true.mpr fun e he => decide_eq_true (hsat e he)⟩

/-! ## 4. Equivalence of `DimUnifier`, `cofSolveFast`, and `entailsFast` to `entailsSpec` (#152) -/

private theorem mkUnifierIdLoop_get? (d rem : Nat) (acc : Array (Dim d))
    (h : acc.size + rem = d) (i : Nat) (hi : i < d) :
    (mkUnifierIdLoop d rem acc h).1[i]? =
      if i < acc.size then acc[i]? else some (.var ⟨i, hi⟩) := by
  induction rem generalizing acc with
  | zero =>
      have hlt : i < acc.size := by omega
      simp [mkUnifierIdLoop, hlt]
  | succ rem ih =>
      simp only [mkUnifierIdLoop]
      rw [ih (acc.push (.var ⟨acc.size, by omega⟩)) (by simp; omega)]
      by_cases hlt : i < acc.size
      · simp [hlt, show i < acc.size + 1 by omega, Array.getElem_push_lt hlt]
      · by_cases heq : i = acc.size
        · subst heq
          simp
        · simp [hlt, show ¬ i < acc.size + 1 by omega]

theorem mkUnifierIdLoopM_id (d : Nat) : ∀ (rem : Nat) (acc : Array (Dim d)) (h : acc.size + rem = d),
    Id.run (mkUnifierIdLoopM d rem acc h) = mkUnifierIdLoop d rem acc h
  | 0, _, _ => rfl
  | rem + 1, acc, _ => mkUnifierIdLoopM_id d rem (acc.push (.var ⟨acc.size, by omega⟩)) _

theorem assignUnifierLoopM_id {d : Nat} (n : Fin d) (t : Dim d) :
    ∀ (k : Nat) (vals : Array (Dim d)) (hsize : vals.size = d) (hk : k ≤ d),
      Id.run (assignUnifierLoopM n t k vals hsize hk) = assignUnifierLoop n t k vals hsize hk
  | 0, _, _, _ => rfl
  | k + 1, vals, hsize, hk => by
      have hlt : k < vals.size := by omega
      have e1 : Id.run (assignUnifierLoopM n t (k + 1) vals hsize hk) =
          Id.run (match vals[k] with
            | .var mv =>
                if mv.val = n.val then
                  assignUnifierLoopM n t k (vals.set k t) (by simp [hsize]) (by omega)
                else assignUnifierLoopM n t k vals hsize (by omega)
            | _ => assignUnifierLoopM n t k vals hsize (by omega)) := rfl
      have e2 : assignUnifierLoop n t (k + 1) vals hsize hk =
          (match vals[k] with
            | .var mv =>
                if Nat.beq mv.val n.val then
                  assignUnifierLoop n t k (vals.set k t) (by simp [hsize]) (by omega)
                else assignUnifierLoop n t k vals hsize (by omega)
            | _ => assignUnifierLoop n t k vals hsize (by omega)) := rfl
      rw [e1, e2]
      cases vals[k] with
      | zero => exact assignUnifierLoopM_id n t k vals hsize _
      | one => exact assignUnifierLoopM_id n t k vals hsize _
      | var mv =>
          by_cases h : mv.val = n.val
          · have hb : Nat.beq mv.val n.val = true := Nat.beq_eq.mpr h
            dsimp only
            rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true hb)]
            exact assignUnifierLoopM_id n t k _ _ _
          · have hb : Nat.beq mv.val n.val = false := by
              cases hb' : Nat.beq mv.val n.val
              · rfl
              · exact absurd (Nat.beq_eq.mp hb') h
            dsimp only
            rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (by rw [hb]; decide)]
            exact assignUnifierLoopM_id n t k vals hsize _

theorem DimUnifier.toDSub_apply_of_vals {d : Nat} (θ : DimUnifier d) (v : Array (Dim d))
    (h : θ.vals = v) (i : Fin d) (hi : i.val < v.size) : θ.toDSub i = v[i.val] := by
  subst h; rfl

theorem DimUnifier.id_vals (d : Nat) :
    (DimUnifier.id d).vals = (mkUnifierIdLoop d d (Array.mkEmpty d) (by simp)).1 := by
  show (Id.run (mkUnifierIdLoopM d d (Array.mkEmpty d) (by simp))).1 = _
  rw [mkUnifierIdLoopM_id]

theorem DimUnifier.assign_vals {d : Nat} (θ : DimUnifier d) (n : Fin d) (t : Dim d) :
    (θ.assign n t).vals = (assignUnifierLoop n t d θ.vals θ.hsize (Nat.le_refl d)).1 := by
  show (Id.run (assignUnifierLoopM n t d θ.vals θ.hsize (Nat.le_refl d))).1 = _
  rw [assignUnifierLoopM_id]

@[simp] theorem DimUnifier.toDSub_id (d : Nat) : (DimUnifier.id d).toDSub = DSub.id := by
  funext i
  have hq := mkUnifierIdLoop_get? d d (Array.mkEmpty d) (by simp) i.val i.isLt
  have hsz : (Array.mkEmpty d : Array (Dim d)).size = 0 := rfl
  simp only [hsz, Nat.not_lt_zero, ↓reduceIte] at hq
  have hlt : i.val < (mkUnifierIdLoop d d (Array.mkEmpty d) (by simp)).1.size := by
    rw [(mkUnifierIdLoop d d (Array.mkEmpty d) (by simp)).2]; exact i.isLt
  rw [Array.getElem?_eq_getElem hlt, Option.some.injEq] at hq
  rw [DimUnifier.toDSub_apply_of_vals _ _ (DimUnifier.id_vals d) i hlt]
  exact hq

@[simp] theorem DimUnifier.substDim_eq {d : Nat} (θ : DimUnifier d) (r : Dim d) :
    θ.substDim r = r.subst θ.toDSub := by
  cases r <;> rfl

private theorem assignUnifierLoop_get? {d : Nat} (n : Fin d) (t : Dim d)
    (k : Nat) (vals : Array (Dim d)) (hsize : vals.size = d) (hk : k ≤ d)
    (i : Nat) (_hi : i < d) :
    (assignUnifierLoop n t k vals hsize hk).1[i]? =
      if i < k then vals[i]?.map (Dim.subst (dassign n t))
      else vals[i]? := by
  induction k generalizing vals with
  | zero => simp [assignUnifierLoop]
  | succ k ih =>
      have hlt_k : k < vals.size := by omega
      unfold assignUnifierLoop
      dsimp only []
      cases hv : vals[k]'hlt_k with
      | zero =>
          rw [ih vals hsize (by omega)]
          by_cases hik : i < k
          · simp [hik, show i < k + 1 by omega]
          · by_cases heq : i = k
            · subst heq
              simp [hik, Array.getElem?_eq_getElem hlt_k, hv, Dim.subst]
            · simp [hik, show ¬ i < k + 1 by omega]
      | one =>
          rw [ih vals hsize (by omega)]
          by_cases hik : i < k
          · simp [hik, show i < k + 1 by omega]
          · by_cases heq : i = k
            · subst heq
              simp [hik, Array.getElem?_eq_getElem hlt_k, hv, Dim.subst]
            · simp [hik, show ¬ i < k + 1 by omega]
      | var m =>
          cases hmn : Nat.beq m.val n.val with
          | true =>
              simp only [hmn, ↓reduceIte]
              rw [ih (vals.set k t) (by simp [hsize]) (by omega)]
              have hmn_eq : m = n := Fin.ext (Nat.beq_eq.mp hmn)
              by_cases hik : i < k
              · simp [hik, show i < k + 1 by omega, show k ≠ i by omega]
              · by_cases heq : i = k
                · subst heq
                  simp [hik, Array.getElem?_eq_getElem hlt_k, hv, Dim.subst, dassign, hmn_eq]
                · simp [hik, show ¬ i < k + 1 by omega, show k ≠ i by omega]
          | false =>
              simp only [hmn, Bool.false_eq_true, ↓reduceIte]
              rw [ih vals hsize (by omega)]
              have hmn_ne : m ≠ n := fun h => by
                have := Nat.beq_eq.mpr (congrArg Fin.val h)
                rw [hmn] at this; cases this
              by_cases hik : i < k
              · simp [hik, show i < k + 1 by omega]
              · by_cases heq : i = k
                · subst heq
                  simp [hik, Array.getElem?_eq_getElem hlt_k, hv, Dim.subst, dassign, hmn_ne]
                · simp [hik, show ¬ i < k + 1 by omega]

@[simp] theorem DimUnifier.toDSub_assign {d : Nat} (θ : DimUnifier d) (n : Fin d) (t : Dim d) :
    (θ.assign n t).toDSub = Feijoa.Rules.assign θ.toDSub n t := by
  funext i
  have hq := assignUnifierLoop_get? n t d θ.vals θ.hsize (Nat.le_refl d) i.val i.isLt
  have hlt_out : i.val < (assignUnifierLoop n t d θ.vals θ.hsize (Nat.le_refl d)).1.size := by
    rw [(assignUnifierLoop n t d θ.vals θ.hsize (Nat.le_refl d)).2]; exact i.isLt
  have hlt_in : i.val < θ.vals.size := by rw [θ.hsize]; exact i.isLt
  simp only [i.isLt, ↓reduceIte, Array.getElem?_eq_getElem hlt_out,
    Array.getElem?_eq_getElem hlt_in, Option.map_some, Option.some.injEq] at hq
  rw [DimUnifier.toDSub_apply_of_vals _ _ (DimUnifier.assign_vals θ n t) i hlt_out]
  exact hq

theorem cofSolveFast_cons {d : Nat} (θ : DimUnifier d) (r s : Dim d) (rest : List (DimEqn d)) :
    cofSolveFast θ ((r, s) :: rest) =
      match dimEqb (θ.substDim r) (θ.substDim s) with
      | true => cofSolveFast θ rest
      | false =>
          match θ.substDim r, θ.substDim s with
          | .var n, t => cofSolveFast (θ.assign n t) rest
          | .zero, .var n => cofSolveFast (θ.assign n .zero) rest
          | .one, .var n => cofSolveFast (θ.assign n .one) rest
          | .zero, .one => none
          | .one, .zero => none
          | .zero, .zero => cofSolveFast θ rest
          | .one, .one => cofSolveFast θ rest := rfl

/-- **Unifier Equivalence (`cofSolveFast_map_toDSub`):** the zero-closure array unifier computes
    the exact same substitution (or inconsistency witness) as `cofSolve`. -/
theorem cofSolveFast_map_toDSub {d : Nat} (θ : DimUnifier d) (C : List (DimEqn d)) :
    (cofSolveFast θ C).map DimUnifier.toDSub = cofSolve θ.toDSub C := by
  induction C generalizing θ with
  | nil => rfl
  | cons e rest ih =>
      rcases e with ⟨r, s⟩
      rw [cofSolveFast_cons]
      simp only [cofSolve, DimUnifier.substDim_eq, dimEqb_eq]
      by_cases heq : r.subst θ.toDSub = s.subst θ.toDSub
      · simp [heq, ih θ]
      · simp only [heq, decide_false, ↓reduceIte]
        cases hr : r.subst θ.toDSub with
        | var n =>
            simpa [DimUnifier.toDSub_assign] using ih (θ.assign n (s.subst θ.toDSub))
        | zero =>
            cases hs : s.subst θ.toDSub with
            | var n => simpa [DimUnifier.toDSub_assign] using ih (θ.assign n .zero)
            | one => rfl
            | zero => exact ih θ
        | one =>
            cases hs : s.subst θ.toDSub with
            | var n => simpa [DimUnifier.toDSub_assign] using ih (θ.assign n .one)
            | zero => rfl
            | one => exact ih θ

theorem cofSolve_append {d : Nat} (θ : DSub d d) (C C' : List (DimEqn d)) :
    cofSolve θ (C ++ C') = (cofSolve θ C).bind (fun θ' => cofSolve θ' C') := by
  induction C generalizing θ with
  | nil => rfl
  | cons e rest ih =>
      rcases e with ⟨r, s⟩
      simp only [List.cons_append, cofSolve]
      by_cases heq : r.subst θ = s.subst θ
      · simp [heq, ih θ]
      · simp only [heq, ↓reduceIte]
        cases r.subst θ with
        | var n => exact ih (assign θ n (s.subst θ))
        | zero =>
            cases s.subst θ with
            | var n => exact ih (assign θ n .zero)
            | one => rfl
            | zero => exact ih θ
        | one =>
            cases s.subst θ with
            | var n => exact ih (assign θ n .one)
            | zero => rfl
            | one => exact ih θ

private theorem filter_flatMap_eq {α β : Type} (p : β → Bool) (g : α → List β) :
    ∀ l : List α, (l.flatMap g).filter p = l.flatMap fun x => (g x).filter p
  | [] => rfl
  | x :: xs => by
      simp only [List.flatMap_cons, List.filter_append, filter_flatMap_eq p g xs]

private theorem filter_map_eq_nil {α β : Type} (p : β → Bool) (f : α → β)
    (h : ∀ x, p (f x) = false) : ∀ l : List α, (l.map f).filter p = []
  | [] => rfl
  | x :: xs => by
      simp only [List.map_cons, List.filter_cons, h x, Bool.false_eq_true, ↓reduceIte]
      exact filter_map_eq_nil p f h xs

private theorem map_map_append {α : Type} (pre C : List α) :
    ∀ l : List (List α), ((l.map (C ++ ·)).map (pre ++ ·)) = l.map (pre ++ C ++ ·)
  | [] => rfl
  | x :: xs => by
      simp only [List.map_cons, List.append_assoc, map_map_append pre C xs]

theorem consistentChoicesFrom_eq {d : Nat} (Ds : List (List (List (DimEqn d)))) :
    ∀ (θ : DSub d d) (pre : List (DimEqn d)), cofSolve DSub.id pre = some θ →
      consistentChoicesFrom θ pre Ds =
        ((choices Ds).map (pre ++ ·)).filter fun C => (cofSolve DSub.id C).isSome := by
  induction Ds with
  | nil =>
      intro θ pre h
      simp only [consistentChoicesFrom, choices, List.map_cons, List.map_nil, List.append_nil,
        List.filter_cons, List.filter_nil, h, Option.isSome_some, ↓reduceIte]
  | cons D Ds ih =>
      intro θ pre h
      simp only [consistentChoicesFrom, choices, List.map_flatMap]
      rw [filter_flatMap_eq]
      congr 1
      funext C
      rw [map_map_append]
      have hpre : ∀ C', cofSolve DSub.id (pre ++ C ++ C') =
          (cofSolve θ C).bind (fun θ' => cofSolve θ' C') := by
        intro C'
        rw [List.append_assoc, cofSolve_append, h, Option.bind_some, cofSolve_append]
      cases hC : cofSolve θ C with
      | none =>
          refine (filter_map_eq_nil _ _ (fun C' => ?_) _).symm
          simp only [hpre, hC, Option.bind_none, Option.isSome_none]
      | some θ' =>
          have h' : cofSolve DSub.id (pre ++ C) = some θ' := by
            rw [cofSolve_append, h, Option.bind_some, hC]
          exact ih θ' (pre ++ C) h'

theorem consistentChoices_eq {d : Nat} (Ds : List (List (List (DimEqn d)))) :
    consistentChoices Ds = (choices Ds).filter fun C => (cofSolve DSub.id C).isSome := by
  have hid : ∀ l : List (List (DimEqn d)), l.map (([] : List (DimEqn d)) ++ ·) = l := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih => exact congrArg (x :: ·) ih
  rw [consistentChoices, consistentChoicesFrom_eq Ds DSub.id [] rfl, hid]

theorem listFoldrM_id {α β : Type} (f : α → β → Id β) (init : β) :
    ∀ (xs : List α), Id.run (listFoldrM f init xs) = xs.foldr (fun x acc => Id.run (f x acc)) init
  | [] => rfl
  | x :: xs => by
      show Id.run (f x (Id.run (listFoldrM f init xs))) = _
      rw [listFoldrM_id f init xs]; rfl

theorem consistentSubstsM_id_cons {d : Nat} (D : List (List (DimEqn d)))
    (Ds : List (List (List (DimEqn d)))) (θ : DimUnifier d) (rest : List (DSub d d)) :
    Id.run (consistentSubstsM (D :: Ds) θ rest) = D.foldr (fun C acc =>
      match cofSolveFast θ C with
      | none => acc
      | some θ' => Id.run (consistentSubstsM Ds θ' acc)) rest :=
  listFoldrM_id _ rest D

/-- The search `consistentSubstsM` lists, before `rest`, the unifier of each branch that
    `consistentChoicesFrom` keeps, in the same order. -/
theorem consistentSubstsM_id {d : Nat} :
    ∀ (Ds : List (List (List (DimEqn d)))) (θ : DimUnifier d) (pre : List (DimEqn d))
      (rest : List (DSub d d)), cofSolve DSub.id pre = some θ.toDSub →
      Id.run (consistentSubstsM Ds θ rest) =
        (consistentChoicesFrom θ.toDSub pre Ds).filterMap (cofSolve DSub.id) ++ rest
  | [], θ, pre, rest, h => by
      show θ.toDSub :: rest = _
      simp [consistentChoicesFrom, h]
  | D :: Ds, θ, pre, rest, h => by
      rw [consistentSubstsM_id_cons, consistentChoicesFrom]
      induction D with
      | nil => rfl
      | cons C D ih =>
          rw [List.foldr_cons, ih, List.flatMap_cons, List.filterMap_append, List.append_assoc]
          have hmap := cofSolveFast_map_toDSub θ C
          cases hs : cofSolveFast θ C with
          | none =>
              rw [hs] at hmap
              rw [← hmap]; rfl
          | some θ' =>
              rw [hs] at hmap
              rw [← hmap]
              dsimp only [Option.map_some]
              refine consistentSubstsM_id Ds θ' (pre ++ C) _ ?_
              rw [cofSolve_append, h, Option.bind_some, ← hmap]; rfl

/-- **`faceSubsts_eq`:** conversion's unifiers under a face context are those of the branches
    `consistentChoices` keeps, in the same order. -/
theorem faceSubsts_eq {d : Nat} (Φ : FaceCtx d) :
    faceSubsts d Φ = (consistentChoices (Φ.map cofNf)).filterMap (cofSolve DSub.id) := by
  show Id.run (consistentSubstsM (Id.run (cofNfListM Φ)) (DimUnifier.id d) []) = _
  rw [cofNfListM_id, consistentSubstsM_id (Φ.map cofNf) (DimUnifier.id d) [] [] (by
    rw [DimUnifier.toDSub_id]; rfl), DimUnifier.toDSub_id, List.append_nil]
  rfl

/-- Every unifier of a branch that `cofSolve` solves is one `faceSubsts` lists. -/
theorem mem_faceSubsts {d : Nat} {Φ : FaceCtx d} {C : List (DimEqn d)} {θ : DSub d d}
    (hC : C ∈ choices (Φ.map cofNf)) (hs : cofSolve DSub.id C = some θ) :
    θ ∈ faceSubsts d Φ := by
  rw [faceSubsts_eq, List.mem_filterMap]
  refine ⟨C, ?_, hs⟩
  rw [consistentChoices_eq, List.mem_filter, hs]
  exact ⟨hC, rfl⟩

private def branchOkFrom {d : Nat} (aNf : List (List (DimEqn d))) (θ0 : DSub d d)
    (C : List (DimEqn d)) : Bool :=
  match cofSolve θ0 C with
  | none => true
  | some θ => aNf.any fun D => D.all fun e => decide (e.1.subst θ = e.2.subst θ)

private theorem goalSatisfied_eq {d : Nat} (aNf : List (List (DimEqn d))) (θ : DimUnifier d) :
    goalSatisfied aNf θ = branchOkFrom aNf θ.toDSub [] := by
  show Id.run (listAnyM _ aNf) = _
  rw [listAnyM_id]
  simp only [listAllM_id]
  simp [branchOkFrom, cofSolve]

theorem entailsDfs_cons {d : Nat} (aNf : List (List (DimEqn d))) (D : List (List (DimEqn d)))
    (Ds : List (List (List (DimEqn d)))) (θ : DimUnifier d) :
    entailsDfs aNf (D :: Ds) θ = D.all fun C =>
      match cofSolveFast θ C with
      | none => true
      | some θ' => entailsDfs aNf Ds θ' :=
  listAllM_id _ D

private theorem entailsDfs_eq {d : Nat} (aNf : List (List (DimEqn d))) :
    ∀ (Ds : List (List (List (DimEqn d)))) (θ : DimUnifier d),
      entailsDfs aNf Ds θ = (choices Ds).all (branchOkFrom aNf θ.toDSub)
  | [], θ => by
      show goalSatisfied aNf θ = _
      simp [choices, goalSatisfied_eq]
  | D :: Ds, θ => by
      rw [entailsDfs_cons]
      simp only [choices, List.all_flatMap, List.all_map]
      refine congrArg (List.all D) (funext fun C => ?_)
      have hmap := cofSolveFast_map_toDSub θ C
      cases hsol : cofSolveFast θ C with
      | none =>
          dsimp only []
          rw [hsol] at hmap
          have hsol' : cofSolve θ.toDSub C = none := hmap.symm
          suffices (choices Ds).all (branchOkFrom aNf θ.toDSub ∘ (C ++ ·)) = true by
            exact this.symm
          rw [List.all_eq_true]
          intro C' _
          simp [Function.comp, branchOkFrom, cofSolve_append, hsol']
      | some θ' =>
          dsimp only []
          rw [hsol] at hmap
          have hsol' : cofSolve θ.toDSub C = some θ'.toDSub := hmap.symm
          rw [entailsDfs_eq aNf Ds θ']
          refine congrArg (List.all (choices Ds)) (funext fun C' => ?_)
          simp [Function.comp, branchOkFrom, cofSolve_append, hsol']

theorem entailsFast_def {d : Nat} (Φ : FaceCtx d) (a : Cof d) :
    entailsFast d Φ a = entailsDfs (cofNf a) (Φ.map cofNf) (DimUnifier.id d) := by
  show entailsDfs (cofNf a) (Id.run (cofNfListM Φ)) (DimUnifier.id d) = _
  rw [cofNfListM_id]

theorem entailsDec_def {d : Nat} (Φ : FaceCtx d) (a : Cof d) :
    entailsDec d Φ a = entailsFast d Φ a := rfl

theorem cofEqDec_def {d : Nat} (Φ : FaceCtx d) (a b : Cof d) :
    cofEqDec d Φ a b = (entailsDec d (a :: Φ) b && entailsDec d (b :: Φ) a) := by
  show (match entailsDec d (a :: Φ) b with
    | true => entailsDec d (b :: Φ) a | false => false) = _
  cases entailsDec d (a :: Φ) b <;> rfl

/-- **Headline Fast Entailment Equivalence (`entailsFast_eq`, `[propext, Quot.sound]`):**
    the zero-closure incremental DFS solver computes the exact same Boolean verdict as
    full DNF enumeration `entailsSpec`. -/
theorem entailsFast_eq {d : Nat} (Φ : FaceCtx d) (a : Cof d) :
    entailsFast d Φ a = entailsSpec d Φ a := by
  rw [entailsFast_def]
  unfold entailsSpec
  rw [entailsDfs_eq (cofNf a) (Φ.map cofNf) (DimUnifier.id d), DimUnifier.toDSub_id]
  rfl

/-- **Headline Cofibration Soundness Theorem (`entailsDec_sound`, `[propext, Quot.sound]`):** -/
theorem entailsDec_sound {d : Nat} (Φ : FaceCtx d) (a : Cof d)
    (h : entailsDec d Φ a = true) : CofEntails Φ a := by
  rw [entailsDec_def] at h
  rw [entailsFast_eq] at h
  exact entailsSpec_sound Φ a h

/-- **Completeness for the Cube Model (`models_entailsDec`):** -/
theorem models_entailsDec {d : Nat} (Φ : FaceCtx d) (a : Cof d)
    (hm : CofModels Φ a) : entailsDec d Φ a = true := by
  rw [entailsDec_def]
  rw [entailsFast_eq]
  exact models_entailsSpec Φ a hm

/-- **Headline Cofibration Completeness Theorem (`entailsDec_complete`, `[propext, Quot.sound]`):** -/
theorem entailsDec_complete {d : Nat} (Φ : FaceCtx d) (a : Cof d)
    (h : CofEntails Φ a) : entailsDec d Φ a = true :=
  models_entailsDec Φ a (cofEntails_models h)

/-- **Cube-Model Soundness & Completeness Equivalence (`models_iff_entails`):** -/
theorem models_iff_entails {d : Nat} (Φ : FaceCtx d) (a : Cof d) :
    CofModels Φ a ↔ CofEntails Φ a :=
  ⟨fun hm => entailsDec_sound Φ a (models_entailsDec Φ a hm), cofEntails_models⟩

theorem cofEqDec_sound {d : Nat} (Φ : FaceCtx d) (a b : Cof d)
    (h : cofEqDec d Φ a b = true) : CofEq Φ a b := by
  simp only [cofEqDec_def, Bool.and_eq_true] at h
  exact ⟨entailsDec_sound _ _ h.1, entailsDec_sound _ _ h.2⟩

theorem cofEqDec_complete {d : Nat} (Φ : FaceCtx d) (a b : Cof d)
    (h : CofEq Φ a b) : cofEqDec d Φ a b = true := by
  simp only [cofEqDec_def, Bool.and_eq_true]
  exact ⟨entailsDec_complete _ _ h.1, entailsDec_complete _ _ h.2⟩

end Feijoa.Rules
