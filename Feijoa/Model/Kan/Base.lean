import Feijoa.Model.Universe

/-!
# Kan Fibrancy Base: Substitution Algebra, Combinators & Ground/`Sum` (`Feijoa.Model.Kan.Base`)
-/

namespace Feijoa.Model

open Feijoa.Syntax
open Feijoa.Rules

/-! ## 1. `KanClosed` Specification & Substitution Helpers -/

/-- Dimension substitution identity: `DSub.comp (DSub.single (r.subst τ)) (DSub.lift τ) = DSub.comp τ (DSub.single r)`. -/
theorem dsub_single_comp_lift {m k : Nat} (τ : DSub m k) (r : Dim k) :
    DSub.comp (DSub.single (r.subst τ)) (DSub.lift τ) = DSub.comp τ (DSub.single r) := by
  have h1 := dsubExt_comp τ DSub.id r
  rw [dsubExt_id, DSub.comp_id] at h1
  rw [← dsubExt_id, dsubExt_comp_lift, DSub.id_comp, h1]

/-- Dimension substitution identity: `DSub.comp τ (DSub.single r) = dsubExt τ (r.subst τ)`. -/
theorem dsub_comp_single {m k : Nat} (τ : DSub m k) (r : Dim k) :
    DSub.comp τ (DSub.single r) = dsubExt τ (r.subst τ) := by
  have h1 := dsubExt_comp τ DSub.id r
  simpa only [dsubExt_id, DSub.comp_id] using h1

/-- Dimension substitution identity: `DSub.comp (DSub.lift τ) DSub.shift = DSub.comp DSub.shift τ`. -/
theorem dsub_lift_comp_shift {m k : Nat} (τ : DSub m k) :
    DSub.comp (DSub.lift τ) DSub.shift = DSub.comp DSub.shift τ := by
  funext i; rfl

/-- Dimension substitution identity: `DSub.comp (DSub.single r) DSub.shift = DSub.id`. -/
theorem dsub_single_comp_shift {d : Nat} (r : Dim d) :
    DSub.comp (DSub.single r) DSub.shift = DSub.id :=
  DSub.single_shift r

/-- Dimension substitution identity: `DSub.comp (DSub.single (.var 0)) DSub.wk1 = DSub.id`. -/
theorem dsub_single_var0_wk1 {d : Nat} :
    DSub.comp (DSub.single (.var 0)) (DSub.wk1 (d := d)) = DSub.id := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · rfl

/-- Dimension substitution identity: `DSub.comp (DSub.single r.dshift) DSub.wk1 = DSub.comp DSub.shift (DSub.single r)`. -/
theorem dsub_single_dshift_wk1 {d : Nat} (r : Dim d) :
    DSub.comp (DSub.single r.dshift) (DSub.wk1 (d := d)) = DSub.comp DSub.shift (DSub.single r) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · rfl

/-- Dimension substitution identity: `DSub.comp (DSub.lift (DSub.single r)) DSub.wk1 = DSub.id`. -/
theorem dsub_lift_single_wk1 {d : Nat} (r : Dim d) :
    DSub.comp (DSub.lift (DSub.single r)) (DSub.wk1 (d := d)) = DSub.id := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · rfl

/-- Dimension substitution identity: `DSub.comp (DSub.lift (DSub.lift τ)) DSub.wk1 = DSub.comp DSub.wk1 (DSub.lift τ)`. -/
theorem dsub_lift_lift_wk1 {m k : Nat} (τ : DSub m k) :
    DSub.comp (DSub.lift (DSub.lift τ)) DSub.wk1 = DSub.comp DSub.wk1 (DSub.lift τ) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simp only [DSub.comp, DSub.wk1, DSub.lift, DSub.shift, Fin.cases_succ, Dim.subst]
    cases τ j <;> rfl

/-- Dimension substitution identity: `DSub.comp (DSub.lift (DSub.lift τ)) DSub.swap01 = DSub.comp DSub.swap01 (DSub.lift (DSub.lift τ))`. -/
theorem dsub_lift_lift_swap01 {m k : Nat} (τ : DSub m k) :
    DSub.comp (DSub.lift (DSub.lift τ)) DSub.swap01 = DSub.comp DSub.swap01 (DSub.lift (DSub.lift τ)) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · refine Fin.cases ?_ (fun l => ?_) j
    · rfl
    · simp only [DSub.comp, DSub.swap01, DSub.lift, DSub.shift, Fin.cases_succ, Dim.subst]
      cases τ l <;> rfl

/-- `DSub.comp (DSub.single r) (DSub.comp (DSub.lift (DSub.single s)) DSub.swap01) = DSub.comp (DSub.single s) (DSub.lift (DSub.single r))`. -/
theorem dsub_single_lift_single_swap01 {k : Nat} (r s : Dim k) :
    DSub.comp (DSub.single r) (DSub.comp (DSub.lift (DSub.single s)) DSub.swap01) =
    DSub.comp (DSub.single s) (DSub.lift (DSub.single r)) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [DSub.comp, DSub.single, DSub.lift, DSub.swap01, Fin.cases_zero, Dim.subst]
    cases s <;> rfl
  · refine Fin.cases ?_ (fun l => ?_) j
    · simp only [DSub.comp, DSub.single, DSub.lift, DSub.swap01, Fin.cases_succ, Fin.cases_zero, Dim.subst]
      cases r <;> rfl
    · simp [DSub.comp, DSub.single, DSub.lift, DSub.swap01, DSub.shift, Dim.subst]

/-- `DSub.comp (DSub.single r) (DSub.comp (DSub.lift (dsubExt τ s)) DSub.swap01) = dsubExt (dsubExt τ r) s`. -/
theorem dsub_comp_single_lift_single_dsubst {m k : Nat} (τ : DSub m k) (s : Dim m) (r : Dim m) :
    DSub.comp (DSub.single r) (DSub.comp (DSub.lift (dsubExt τ s)) DSub.swap01) =
    dsubExt (dsubExt τ r) s := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [dsubExt, DSub.comp, DSub.single, DSub.lift, DSub.swap01, Fin.cases_zero, Dim.subst]
    cases s <;> rfl
  · refine Fin.cases ?_ (fun l => ?_) j
    · simp only [dsubExt, DSub.comp, DSub.single, DSub.lift, DSub.swap01, Fin.cases_succ, Fin.cases_zero, Dim.subst]
      cases r <;> rfl
    · simp only [dsubExt, DSub.comp, DSub.single, DSub.lift, DSub.swap01, Fin.cases_succ, Dim.subst]
      cases τ l <;> rfl

/-- `DSub.comp (DSub.lift (dsubExt τ s)) DSub.swap01` applied to `DSub.single r` matches `dsubExt (DSub.comp (DSub.single r) (DSub.lift τ)) s`. -/
theorem dsub_swap01_ext {m k : Nat} (τ : DSub m k) (s r : Dim m) :
    DSub.comp (DSub.single r) (DSub.comp (DSub.lift (dsubExt τ s)) DSub.swap01) =
    DSub.comp (DSub.single s) (DSub.lift (DSub.comp (DSub.single r) (DSub.lift τ))) := by
  rw [dsub_comp_single_lift_single_dsubst, ← dsubExt_id, dsubExt_comp_lift, DSub.id_comp,
    ← dsubExt_id, dsubExt_comp_lift, DSub.id_comp]

/-- Every cube map `ρ : DSub p (k + 1)` factors as `dsubExt (DSub.comp ρ DSub.shift) (ρ 0)`. -/
theorem dsub_eta_ext {p k : Nat} (ρ : DSub p (k + 1)) :
    dsubExt (DSub.comp ρ DSub.shift) (ρ 0) = ρ := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simp only [dsubExt, DSub.comp, DSub.single, DSub.lift, DSub.shift, Fin.cases_succ, Dim.subst]
    cases ρ j.succ <;> rfl

/-- Every cube map `ρ : DSub p (k + 1)` factors through `DSub.lift (DSub.comp ρ DSub.shift)`. -/
theorem dsub_factor_lift {p k : Nat} (ρ : DSub p (k + 1)) :
    DSub.comp (DSub.single (ρ 0)) (DSub.lift (DSub.comp ρ DSub.shift)) = ρ := by
  rw [← dsubExt_id, dsubExt_comp_lift, DSub.id_comp, dsub_eta_ext]

/-- Substitution of a 1-free-variable type with `TSub.replace0 back` followed by `tsubst1 u`. -/
theorem ty_tsubst_replace0_tsubst1 {d : Nat} (B : Ty d 1) (back : Tm d 1) (u : Tm d 0) :
    (B.tsubst (TSub.replace0 back)).tsubst1 u = B.tsubst1 (back.tsubst1 u) := by
  rw [Ty.tsubst1, Ty.tsubst_comp, Ty.tsubst1]
  congr 1; funext x
  refine Fin.cases ?_ (fun y => Fin.elim0 y) x
  simp [TSub.comp, TSub.single, TSub.replace0, Tm.tsubst1]

/-- Substitution of `B.tsubst (TSub.replace0 back)` by `TSub.dshift (TSub.single u)`. -/
theorem ty_tsubst_replace0_dshift_single {d : Nat} (B : Ty (d + 1) 1) (back : Tm (d + 1) 1) (u : Tm d 0) :
    (B.tsubst (TSub.replace0 back)).tsubst (TSub.dshift (TSub.single u)) =
    B.tsubst1 (back.tsubst1 u.dshift) := by
  rw [Ty.tsubst_comp, Ty.tsubst1]
  congr 1; funext x
  refine Fin.cases ?_ (fun y => Fin.elim0 y) x
  simp only [TSub.comp, TSub.dshift, TSub.single, TSub.replace0, Fin.cases_zero, Tm.tsubst1]
  congr 1; funext y
  refine Fin.cases ?_ (fun z => Fin.elim0 z) y
  rfl

/-- `TSub.dshift (TSub.single u) = TSub.single u.dshift`. -/
theorem tsub_dshift_single {d : Nat} (u : Tm d 0) :
    TSub.dshift (TSub.single u) = TSub.single u.dshift := by
  funext x
  refine Fin.cases ?_ (fun y => Fin.elim0 y) x
  rfl

/-- `(t.tshift).tsubst1 u = t` (already `Tm.tsubst1_tshift`), and lifted over `dshift`:
    `(t.tshift).tsubst (TSub.single u.dshift) = t` for `t : Tm (d + 1) 0`. -/
theorem tm_tshift_tsubst_single {d : Nat} (t : Tm d 0) (u : Tm d 0) :
    t.tshift.tsubst (TSub.single u) = t :=
  Tm.tsubst1_tshift t u

/-- A pair of equal semantic types `(T1, T2, R)` at level `l`, dimension `d` is `KanTy` if
    dependent Kan composition `com` preserves `R` along every cube line `σ : DSub (k + 1) d`
    and every pair of types `A1, A2 : Ty (k + 1) 0` semantically equal to `T1[σ]` and `T2[σ]`.
    Quantifying over `A1 ~ T1[σ]` and `A2 ~ T2[σ]` makes `com` congruent across syntactically
    distinct but semantically equal head reductions at different cube restrictions. -/
def KanTy (S : Sig) (l : Nat) {d : Nat} (T1 T2 : Ty d 0) (R : CubPer d) : Prop :=
  ∀ {k : Nat} (σ : DSub (k + 1) d) {A1 A2 : Ty (k + 1) 0},
    SemTyAt S l A1 (T1.dsubst σ) (R.res σ) →
    SemTyAt S l A2 (T2.dsubst σ) (R.res σ) →
    ∀ (r r' : Dim k) (φ1 φ2 : Cof k) (t1 t2 : Tm (k + 1) 0) (b1 b2 : Tm k 0),
      (∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 ↔ CofSat τ φ2) →
      (∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
        R.rel (DSub.comp (DSub.lift τ) σ) (t1.dsubst (DSub.lift τ)) (t2.dsubst (DSub.lift τ))) →
      R.rel (DSub.comp (DSub.single r) σ) b1 b2 →
      (∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
        R.rel (DSub.comp τ (DSub.comp (DSub.single r) σ)) ((t1.dsubst1 r).dsubst τ) (b1.dsubst τ)) →
      R.rel (DSub.comp (DSub.single r') σ) (.com A1 r r' φ1 t1 b1) (.com A2 r r' φ2 t2 b2)

/-- `KanTy` is immediately closed under arbitrary cube restriction `ρ : DSub k d`. -/
theorem kanTy_dsubst {S : Sig} {l k d : Nat} (ρ : DSub k d) {T1 T2 : Ty d 0} {R : CubPer d}
    (h : KanTy S l T1 T2 R) :
    KanTy S l (T1.dsubst ρ) (T2.dsubst ρ) (R.res ρ) := by
  intro m σ A1 A2 hA1 hA2 r r' φ1 φ2 t1 t2 b1 b2 hφ ht hb hbd
  rw [Ty.dsubst_comp, CubPer.res_comp] at hA1 hA2
  rw [CubPer.res_rel, ← DSub.comp_assoc]
  refine h (DSub.comp σ ρ) hA1 hA2 r r' φ1 φ2 t1 t2 b1 b2 hφ ?_ ?_ ?_
  · intro p τ hτ; simpa only [CubPer.res_rel, DSub.comp_assoc] using ht τ hτ
  · simpa only [CubPer.res_rel, DSub.comp_assoc] using hb
  · intro p τ hτ; simpa only [CubPer.res_rel, DSub.comp_assoc] using hbd τ hτ

/-- `KanTy` congruence along `SemTyAt` equality. -/
theorem kanTy_congr {S : Sig} {l d : Nat} {T1 T2 T1' T2' : Ty d 0} {R : CubPer d}
    (h1 : SemTyAt S l T1' T1 R) (h2 : SemTyAt S l T2' T2 R) (h : KanTy S l T1 T2 R) :
    KanTy S l T1' T2' R := by
  intro k σ A1 A2 hA1 hA2
  exact h σ (semTyAt_trans hA1 (semTyAt_dsubst σ h1)) (semTyAt_trans hA2 (semTyAt_dsubst σ h2))

/-- `KanTy` at the identity line `σ = DSub.id` (`A1, A2 : Ty (d + 1) 0`). -/
theorem KanTy.at_id {S : Sig} {l d : Nat} {T1 T2 A1 A2 : Ty (d + 1) 0} {RA : CubPer (d + 1)}
    (h : KanTy S l T1 T2 RA) (hA1 : SemTyAt S l A1 T1 RA) (hA2 : SemTyAt S l A2 T2 RA)
    (r r' : Dim d) (φ1 φ2 : Cof d) (t1 t2 : Tm (d + 1) 0) (b1 b2 : Tm d 0)
    (hφ : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ1 ↔ CofSat τ φ2)
    (ht : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ1 →
      RA.rel (DSub.lift τ) (t1.dsubst (DSub.lift τ)) (t2.dsubst (DSub.lift τ)))
    (hb : RA.rel (DSub.single r) b1 b2)
    (hbd : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ1 →
      RA.rel (DSub.comp τ (DSub.single r)) ((t1.dsubst1 r).dsubst τ) (b1.dsubst τ)) :
    RA.rel (DSub.single r') (.com A1 r r' φ1 t1 b1) (.com A2 r r' φ2 t2 b2) := by
  have h0 := h DSub.id (by rwa [Ty.dsubst_id, CubPer.res_id]) (by rwa [Ty.dsubst_id, CubPer.res_id])
    r r' φ1 φ2 t1 t2 b1 b2 hφ
    (fun τ hτ => by rw [DSub.comp_id]; exact ht τ hτ)
    (by rw [DSub.comp_id]; exact hb)
    (fun τ hτ => by rw [DSub.comp_id]; exact hbd τ hτ)
  simpa only [DSub.comp_id] using h0

/-- `KanTy` directly on `(T1, T2)` at `σ = DSub.id`. -/
theorem KanTy.com {S : Sig} {l d : Nat} {T1 T2 : Ty (d + 1) 0} {RA : CubPer (d + 1)}
    (hT : SemTyAt S l T1 T2 RA) (h : KanTy S l T1 T2 RA)
    (r r' : Dim d) (φ1 φ2 : Cof d) (t1 t2 : Tm (d + 1) 0) (b1 b2 : Tm d 0)
    (hφ : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ1 ↔ CofSat τ φ2)
    (ht : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ1 →
      RA.rel (DSub.lift τ) (t1.dsubst (DSub.lift τ)) (t2.dsubst (DSub.lift τ)))
    (hb : RA.rel (DSub.single r) b1 b2)
    (hbd : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ1 →
      RA.rel (DSub.comp τ (DSub.single r)) ((t1.dsubst1 r).dsubst τ) (b1.dsubst τ)) :
    RA.rel (DSub.single r') (.com T1 r r' φ1 t1 b1) (.com T2 r r' φ2 t2 b2) :=
  h.at_id (semTyAt_refl_left hT) (semTyAt_refl_right hT) r r' φ1 φ2 t1 t2 b1 b2 hφ ht hb hbd

/-- Coercion specialization of `KanTy`: `Tm.coe A1 r r' b1 ~ Tm.coe A2 r r' b2`. -/
theorem KanTy.coe {S : Sig} {l d : Nat} {T1 T2 A1 A2 : Ty (d + 1) 0} {RA : CubPer (d + 1)}
    (h : KanTy S l T1 T2 RA) (hA1 : SemTyAt S l A1 T1 RA) (hA2 : SemTyAt S l A2 T2 RA)
    (r r' : Dim d) {b1 b2 : Tm d 0} (hb : RA.rel (DSub.single r) b1 b2) :
    RA.rel (DSub.single r') (Tm.coe A1 r r' b1) (Tm.coe A2 r r' b2) :=
  h.at_id hA1 hA2 r r' .cbot .cbot .abort .abort b1 b2
    (fun _ => Iff.rfl)
    (fun _ hbot => absurd hbot (by simp [CofSat]))
    hb
    (fun _ hbot => absurd hbot (by simp [CofSat]))

/-- Homogeneous composition specialization of `KanTy`: `Tm.hcom A1 r r' φ1 t1 b1 ~ Tm.hcom A2 r r' φ2 t2 b2`. -/
theorem KanTy.hcom {S : Sig} {l d : Nat} {T1 T2 A1 A2 : Ty d 0} {RA : CubPer d}
    (h : KanTy S l T1 T2 RA) (hA1 : SemTyAt S l A1 T1 RA) (hA2 : SemTyAt S l A2 T2 RA)
    (r r' : Dim d) (φ1 φ2 : Cof d) (t1 t2 : Tm (d + 1) 0) (b1 b2 : Tm d 0)
    (hφ : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ1 ↔ CofSat τ φ2)
    (ht : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ1 →
      RA.rel (DSub.comp DSub.shift τ) (t1.dsubst (DSub.lift τ)) (t2.dsubst (DSub.lift τ)))
    (hb : RA.rel DSub.id b1 b2)
    (hbd : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ1 →
      RA.rel τ ((t1.dsubst1 r).dsubst τ) (b1.dsubst τ)) :
    RA.rel DSub.id (Tm.hcom A1 r r' φ1 t1 b1) (Tm.hcom A2 r r' φ2 t2 b2) := by
  have h0 := h DSub.shift (semTyAt_dsubst DSub.shift hA1) (semTyAt_dsubst DSub.shift hA2)
    r r' φ1 φ2 t1 t2 b1 b2 hφ
    (fun τ hτ => by rw [dsub_lift_comp_shift]; exact ht τ hτ)
    (by rwa [DSub.single_shift])
    (fun τ hτ => by rw [DSub.single_shift, DSub.comp_id]; exact hbd τ hτ)
  simpa only [DSub.single_shift, Tm.hcom, Ty.dshift] using h0

/-! ## 2. General Semantic Term Combinators & Universal `com` Boundary Equations -/

/-- Semantic soundness of `split` (partial system union) in any valid cubical PER. -/
theorem split_ok {S : Sig} {d k : Nat} {R : CubPer d} (hR : PerValid S R)
    {ψ : DSub k d} {φ1 φ2 ψ1 ψ2 : Cof k} {t1 t2 u1 u2 : Tm k 0}
    (hφ : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 ↔ CofSat τ φ2)
    (hψ : ∀ {m : Nat} (τ : DSub m k), CofSat τ ψ1 ↔ CofSat τ ψ2)
    (hcov : CofSat DSub.id (.cor φ1 ψ1))
    (ht : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 → R.rel (DSub.comp τ ψ) (t1.dsubst τ) (t2.dsubst τ))
    (hu : ∀ {m : Nat} (τ : DSub m k), CofSat τ ψ1 → R.rel (DSub.comp τ ψ) (u1.dsubst τ) (u2.dsubst τ))
    (hov : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 → CofSat τ ψ1 →
      R.rel (DSub.comp τ ψ) (t1.dsubst τ) (u1.dsubst τ)) :
    R.rel ψ (.split φ1 t1 ψ1 u1) (.split φ2 t2 ψ2 u2) := by
  rcases hcov with h1 | h2
  · have ht0 : R.rel ψ t1 t2 := by simpa only [DSub.id_comp, Tm.dsubst_id] using ht DSub.id h1
    refine hR.coh_exp_step_both ht0 (fun τ => ?_) (fun τ => ?_)
    · have hτ : CofSat τ φ1 := by simpa only [DSub.comp_id] using cofSat_mono τ DSub.id φ1 h1
      exact Steps.single (Step.split_l _ _ _ _ ((cofEvalId_dsubst_iff τ φ1).mpr hτ))
    · have hτ : CofSat τ φ2 := (hφ τ).mp (by simpa only [DSub.comp_id] using cofSat_mono τ DSub.id φ1 h1)
      exact Steps.single (Step.split_l _ _ _ _ ((cofEvalId_dsubst_iff τ φ2).mpr hτ))
  · have hu0 : R.rel ψ u1 u2 := by simpa only [DSub.id_comp, Tm.dsubst_id] using hu DSub.id h2
    refine hR.coh_exp hu0 fun τ => ?_
    have hτ2 : CofSat τ ψ1 := by simpa only [DSub.comp_id] using cofSat_mono τ DSub.id ψ1 h2
    have hτ2' : CofSat τ ψ2 := (hψ τ).mp hτ2
    by_cases hτ1 : CofSat τ φ1
    · have hτ1' : CofSat τ φ2 := (hφ τ).mp hτ1
      have hs1 : Steps S ((Tm.split φ1 t1 ψ1 u1).dsubst τ) (t1.dsubst τ) :=
        Steps.single (Step.split_l _ _ _ _ ((cofEvalId_dsubst_iff τ φ1).mpr hτ1))
      have hs2 : Steps S ((Tm.split φ2 t2 ψ2 u2).dsubst τ) (t2.dsubst τ) :=
        Steps.single (Step.split_l _ _ _ _ ((cofEvalId_dsubst_iff τ φ2).mpr hτ1'))
      exact ⟨t1.dsubst τ, t2.dsubst τ, hs1, hs2, hov τ hτ1 hτ2,
        hR.trans (hR.sym (ht τ hτ1)) (hR.trans (hov τ hτ1 hτ2) (hu τ hτ2))⟩
    · have hτ1' : ¬ CofSat τ φ2 := fun h => hτ1 ((hφ τ).mpr h)
      have hf1 : cofEvalId (φ1.dsubst τ) = false := (cofEvalId_dsubst_false_iff τ φ1).mpr hτ1
      have hf2 : cofEvalId (φ2.dsubst τ) = false := (cofEvalId_dsubst_false_iff τ φ2).mpr hτ1'
      have ht2 := (cofEvalId_dsubst_iff τ ψ1).mpr hτ2
      have ht2' := (cofEvalId_dsubst_iff τ ψ2).mpr hτ2'
      exact ⟨u1.dsubst τ, u2.dsubst τ,
        Steps.single (Step.split_r _ _ _ _ hf1 ht2),
        Steps.single (Step.split_r _ _ _ _ hf2 ht2'),
        hR.refl_left (hu τ hτ2), hR.refl_right (hu τ hτ2)⟩

/-- Left face reduction of `split` in any valid cubical PER. -/
theorem split_l_eq {S : Sig} {d k : Nat} {R : CubPer d} (hR : PerValid S R)
    {ψ : DSub k d} {φ1 ψ1 : Cof k} {t1 u1 : Tm k 0}
    (hφ : CofSat DSub.id φ1) (ht : R.rel ψ t1 t1) :
    R.rel ψ (.split φ1 t1 ψ1 u1) t1 :=
  hR.coh_exp_step_left ht fun τ => by
    have hτ : CofSat τ φ1 := by simpa only [DSub.comp_id] using cofSat_mono τ DSub.id φ1 hφ
    exact Steps.single (Step.split_l _ _ _ _ ((cofEvalId_dsubst_iff τ φ1).mpr hτ))

/-- Right face reduction of `split` in any valid cubical PER (given overlap agreement). -/
theorem split_r_eq {S : Sig} {d k : Nat} {R : CubPer d} (hR : PerValid S R)
    {ψ : DSub k d} {φ1 ψ1 : Cof k} {t1 u1 : Tm k 0}
    (hψ : CofSat DSub.id ψ1) (hu : R.rel ψ u1 u1)
    (hov : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 → R.rel (DSub.comp τ ψ) (t1.dsubst τ) (u1.dsubst τ)) :
    R.rel ψ (.split φ1 t1 ψ1 u1) u1 := by
  refine hR.coh_exp_left hu fun τ => ?_
  have hτ2 : CofSat τ ψ1 := by simpa only [DSub.comp_id] using cofSat_mono τ DSub.id ψ1 hψ
  by_cases hτ1 : CofSat τ φ1
  · exact ⟨t1.dsubst τ, Steps.single (Step.split_l _ _ _ _ ((cofEvalId_dsubst_iff τ φ1).mpr hτ1)),
      hov τ hτ1⟩
  · exact ⟨u1.dsubst τ,
      Steps.single (Step.split_r _ _ _ _
        ((cofEvalId_dsubst_false_iff τ φ1).mpr hτ1)
        ((cofEvalId_dsubst_iff τ ψ1).mpr hτ2)),
      hR.res τ hu⟩

/-- Universal `com` reflexivity equation: if `r = r'`, `com A r r' φ t b ~ b` in any valid PER. -/
theorem com_refl_eq {S : Sig} {d k : Nat} {R : CubPer d} (hR : PerValid S R)
    {ψ : DSub k d} {A : Ty (k + 1) 0} {r r' : Dim k} {φ : Cof k} {t : Tm (k + 1) 0} {b : Tm k 0}
    (hrr : r = r') (hb : R.rel ψ b b) :
    R.rel ψ (.com A r r' φ t b) b :=
  hR.coh_exp_step_left hb fun τ =>
    Steps.single (Step.com_refl _ _ _ _ _ _ (by rw [hrr]))

/-- Universal `com` face equation: if `CofSat DSub.id φ`, `com A r r' φ t b ~ t[r']` in any valid PER. -/
theorem com_face_eq {S : Sig} {d k : Nat} {R : CubPer d} (hR : PerValid S R)
    {ψ : DSub k d} {A : Ty (k + 1) 0} {r r' : Dim k} {φ : Cof k} {t : Tm (k + 1) 0} {b : Tm k 0}
    (hφ : CofSat DSub.id φ)
    (ht : R.rel ψ (t.dsubst1 r') (t.dsubst1 r'))
    (hbd : ∀ {m : Nat} (τ : DSub m k), r.subst τ = r'.subst τ →
      R.rel (DSub.comp τ ψ) (b.dsubst τ) ((t.dsubst1 r').dsubst τ)) :
    R.rel ψ (.com A r r' φ t b) (t.dsubst1 r') := by
  refine hR.coh_exp_left ht fun τ => ?_
  by_cases hrr : r.subst τ = r'.subst τ
  · exact ⟨b.dsubst τ, Steps.single (Step.com_refl _ _ _ _ _ _ hrr), hbd τ hrr⟩
  · have hτ : CofSat τ φ := by simpa only [DSub.comp_id] using cofSat_mono τ DSub.id φ hφ
    have hs : Steps S ((Tm.com A r r' φ t b).dsubst τ) ((t.dsubst1 r').dsubst τ) := by
      simp only [Tm.dsubst, Tm.dsubst1_dsubst]
      exact Steps.single (Step.com_face _ _ _ _ _ _ hrr ((cofEvalId_dsubst_iff τ φ).mpr hτ))
    exact ⟨(t.dsubst1 r').dsubst τ, hs, hR.res τ ht⟩

/-- Semantic lambda introduction in `PiPer`. -/
theorem lam_ok {S : Sig} {d k : Nat} {RA : CubPer d} {RB : FamPer d}
    (hBv : ∀ {m : Nat} {ρ : DSub m d} {a1 a2 : Tm m 0}, RA.rel ρ a1 a2 → PerValid S (RB.at ρ a1))
    {ψ : DSub k d} {A1 A2 : Ty k 0} {t1 t2 : Tm k 1}
    (ht : ∀ {m : Nat} (τ : DSub m k) {a1 a2 : Tm m 0}, RA.rel (DSub.comp τ ψ) a1 a2 →
      (RB.at (DSub.comp τ ψ) a1).rel DSub.id ((t1.dsubst τ).tsubst1 a1) ((t2.dsubst τ).tsubst1 a2)) :
    (PiPer RA RB).rel ψ (.lam A1 t1) (.lam A2 t2) := by
  intro m τ a1 a2 ha
  have hv := hBv ha
  have h0 : (RB.at (DSub.comp τ ψ) a1).rel DSub.id
      (.app ((Tm.lam A1 t1).dsubst τ) a1) (.app ((Tm.lam A2 t2).dsubst τ) a2) := by
    refine hv.coh_exp_step_both (ht τ ha) (fun ρ => ?_) (fun ρ => ?_)
    · simp only [Tm.dsubst, Tm.tsubst1_dsubst]
      exact Steps.single (Step.app_lam _ _ _)
    · simp only [Tm.dsubst, Tm.tsubst1_dsubst]
      exact Steps.single (Step.app_lam _ _ _)
  simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using h0

/-- Semantic function application in `PiPer`. -/
theorem app_ok {d k : Nat} {RA : CubPer d} {RB : FamPer d} {ψ : DSub k d}
    {f1 f2 a1 a2 : Tm k 0}
    (hf : (PiPer RA RB).rel ψ f1 f2) (ha : RA.rel ψ a1 a2) :
    (RB.at ψ a1).rel DSub.id (.app f1 a1) (.app f2 a2) := by
  have h0 := hf DSub.id a1 a2 (by rwa [DSub.id_comp])
  simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using h0

/-- Semantic `β`-reduction `(.app (.lam A t) a) ~ t.tsubst1 a`. -/
theorem app_lam_eq {S : Sig} {d k : Nat} {R : CubPer d} (hR : PerValid S R)
    {ψ : DSub k d} {A : Ty k 0} {t : Tm k 1} {a : Tm k 0}
    (h : R.rel ψ (t.tsubst1 a) (t.tsubst1 a)) :
    R.rel ψ (.app (.lam A t) a) (t.tsubst1 a) :=
  hR.coh_exp_step_left h fun τ => by
    simp only [Tm.dsubst, Tm.tsubst1_dsubst]
    exact Steps.single (Step.app_lam _ _ _)

/-- Semantic pair introduction in `SigmaPer`. -/
theorem pair_ok {S : Sig} {d k : Nat} {RA : CubPer d} {RB : FamPer d}
    (hAv : PerValid S RA)
    (hBv : ∀ {m : Nat} {ρ : DSub m d} {a1 a2 : Tm m 0}, RA.rel ρ a1 a2 → PerValid S (RB.at ρ a1))
    (hBeq : ∀ {m : Nat} {ρ : DSub m d} {a1 a2 : Tm m 0}, RA.rel ρ a1 a2 → RB.at ρ a1 = RB.at ρ a2)
    {ψ : DSub k d} {a1 a2 b1 b2 : Tm k 0}
    (ha : RA.rel ψ a1 a2)
    (hb : (RB.at ψ a1).rel DSub.id b1 b2) :
    (SigmaPer RA RB).rel ψ (.pair a1 b1) (.pair a2 b2) := by
  have hfst : RA.rel ψ (.fst (.pair a1 b1)) (.fst (.pair a2 b2)) :=
    hAv.coh_exp_step_both ha (fun _ => Steps.single (Step.fst_pair _ _))
      (fun _ => Steps.single (Step.fst_pair _ _))
  have hfst_eq : RA.rel ψ (.fst (.pair a1 b1)) a1 :=
    hAv.coh_exp_step_left (hAv.refl_left ha) (fun _ => Steps.single (Step.fst_pair _ _))
  have hv := hBv (hAv.refl_left ha)
  have hsnd : (RB.at ψ a1).rel DSub.id (.snd (.pair a1 b1)) (.snd (.pair a2 b2)) :=
    hv.coh_exp_step_both hb (fun _ => Steps.single (Step.snd_pair _ _))
      (fun _ => Steps.single (Step.snd_pair _ _))
  rw [← hBeq hfst_eq] at hsnd
  exact ⟨hfst, by simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using hsnd⟩

/-- Semantic `fst` projection. -/
theorem fst_ok {d k : Nat} {RA : CubPer d} {RB : FamPer d} {ψ : DSub k d} {p1 p2 : Tm k 0}
    (hp : (SigmaPer RA RB).rel ψ p1 p2) : RA.rel ψ (.fst p1) (.fst p2) := hp.1

/-- Semantic `snd` projection. -/
theorem snd_ok {d k : Nat} {RA : CubPer d} {RB : FamPer d} {ψ : DSub k d} {p1 p2 : Tm k 0}
    (hp : (SigmaPer RA RB).rel ψ p1 p2) : (RB.at ψ (.fst p1)).rel DSub.id (.snd p1) (.snd p2) := by
  simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using hp.2

/-- Semantic `fst (pair a b) ~ a`. -/
theorem fst_pair_eq {S : Sig} {d k : Nat} {R : CubPer d} (hR : PerValid S R)
    {ψ : DSub k d} {a b : Tm k 0} (ha : R.rel ψ a a) :
    R.rel ψ (.fst (.pair a b)) a :=
  hR.coh_exp_step_left ha fun _ => Steps.single (Step.fst_pair _ _)

/-- Semantic `snd (pair a b) ~ b`. -/
theorem snd_pair_eq {S : Sig} {d k : Nat} {R : CubPer d} (hR : PerValid S R)
    {ψ : DSub k d} {a b : Tm k 0} (hb : R.rel ψ b b) :
    R.rel ψ (.snd (.pair a b)) b :=
  hR.coh_exp_step_left hb fun _ => Steps.single (Step.snd_pair _ _)

/-- Semantic path lambda introduction in `PathPPer`. -/
theorem plam_ok {S : Sig} {d k : Nat} {RA : CubPer (d + 1)} (hAv : PerValid S RA)
    {ψ : DSub k d} {a0 a1 : Tm d 0} {t1 t2 : Tm (k + 1) 0}
    (ht : RA.rel (DSub.lift ψ) t1 t2)
    (h0 : RA.rel (dsubExt ψ .zero) (t1.dsubst1 .zero) (a0.dsubst ψ))
    (h1 : RA.rel (dsubExt ψ .one) (t1.dsubst1 .one) (a1.dsubst ψ)) :
    (PathPPer RA a0 a1).rel ψ (.plam t1) (.plam t2) := by
  refine ⟨fun τ r => ?_, ?_, ?_⟩
  · have htr : RA.rel (dsubExt (DSub.comp τ ψ) r)
        ((t1.dsubst (DSub.lift τ)).dsubst1 r) ((t2.dsubst (DSub.lift τ)).dsubst1 r) := by
      have h' := hAv.res (DSub.comp (DSub.single r) (DSub.lift τ)) ht
      have hd : DSub.comp (DSub.comp (DSub.single r) (DSub.lift τ)) (DSub.lift ψ) =
          dsubExt (DSub.comp τ ψ) r := by
        rw [← DSub.comp_assoc, DSub.lift_comp, ← dsubExt_id, dsubExt_comp_lift, DSub.id_comp]
      rw [hd] at h'
      simpa only [Tm.dsubst1, Tm.dsubst_comp] using h'
    refine hAv.coh_exp_step_both htr (fun ρ => ?_) (fun ρ => ?_)
    · simp only [Tm.dsubst, Tm.dsubst1_dsubst]
      exact Steps.single (Step.papp_plam _ _)
    · simp only [Tm.dsubst, Tm.dsubst1_dsubst]
      exact Steps.single (Step.papp_plam _ _)
  · refine hAv.coh_exp_step_left h0 fun ρ => ?_
    simp only [Tm.dsubst, Tm.dsubst1_dsubst, Dim.subst]
    exact Steps.single (Step.papp_plam _ _)
  · refine hAv.coh_exp_step_left h1 fun ρ => ?_
    simp only [Tm.dsubst, Tm.dsubst1_dsubst, Dim.subst]
    exact Steps.single (Step.papp_plam _ _)

/-- Semantic path application in `PathPPer`. -/
theorem papp_ok {d k : Nat} {RA : CubPer (d + 1)} {ψ : DSub k d} {a0 a1 : Tm d 0}
    {p1 p2 : Tm k 0} (hp : (PathPPer RA a0 a1).rel ψ p1 p2) (r : Dim k) :
    RA.rel (dsubExt ψ r) (.papp p1 r) (.papp p2 r) := by
  have h0 := hp.1 DSub.id r
  simpa only [DSub.id_comp, Tm.dsubst_id] using h0

/-- Semantic `papp (plam t) r ~ t.dsubst1 r`. -/
theorem papp_plam_eq {S : Sig} {d k : Nat} {R : CubPer d} (hR : PerValid S R)
    {ψ : DSub k d} {t : Tm (k + 1) 0} {r : Dim k}
    (h : R.rel ψ (t.dsubst1 r) (t.dsubst1 r)) :
    R.rel ψ (.papp (.plam t) r) (t.dsubst1 r) :=
  hR.coh_exp_step_left h fun τ => by
    simp only [Tm.dsubst, Tm.dsubst1_dsubst]
    exact Steps.single (Step.papp_plam _ _)

/-- Semantic `papp p 0 ~ a0` for `p` in `PathPPer`. -/
theorem papp_zero_eq {d : Nat} {RA : CubPer (d + 1)} {a0 a1 p1 p2 : Tm d 0}
    (hp : (PathPPer RA a0 a1).rel DSub.id p1 p2) :
    RA.rel (DSub.single .zero) (.papp p1 .zero) a0 := by
  simpa only [dsubExt_id, Tm.dsubst_id] using hp.2.1

/-- Semantic `papp p 1 ~ a1` for `p` in `PathPPer`. -/
theorem papp_one_eq {d : Nat} {RA : CubPer (d + 1)} {a0 a1 p1 p2 : Tm d 0}
    (hp : (PathPPer RA a0 a1).rel DSub.id p1 p2) :
    RA.rel (DSub.single .one) (.papp p1 .one) a1 := by
  simpa only [dsubExt_id, Tm.dsubst_id] using hp.2.2

/-- Semantic `unglue` elimination from negative `GluePer`. -/
theorem unglue_ok {S : Sig} {d k : Nat} {φ : Cof d} {e : Tm d 0} {RT RB : CubPer d}
    (hTv : ∀ {m : Nat} {ρ : DSub m d}, CofSat ρ φ → PerValid S (RT.res ρ))
    (hBv : PerValid S RB)
    {ψ : DSub k d} {φ1 φ2 : Cof k} {e1 e2 : Tm k 0} {B1 B2 : Ty k 0} {g1 g2 : Tm k 0}
    (hφ1 : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 ↔ CofSat (DSub.comp τ ψ) φ)
    (hφ2 : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ2 ↔ CofSat (DSub.comp τ ψ) φ)
    (he1 : ∀ {m : Nat} (τ : DSub m k), CofSat (DSub.comp τ ψ) φ →
      (EquivPer (RT.res (DSub.comp τ ψ)) (RB.res (DSub.comp τ ψ))).rel DSub.id
        (e1.dsubst τ) (e.dsubst (DSub.comp τ ψ)))
    (he2 : ∀ {m : Nat} (τ : DSub m k), CofSat (DSub.comp τ ψ) φ →
      (EquivPer (RT.res (DSub.comp τ ψ)) (RB.res (DSub.comp τ ψ))).rel DSub.id
        (e2.dsubst τ) (e.dsubst (DSub.comp τ ψ)))
    (hg : (GluePer φ e RT RB).rel ψ g1 g2) :
    RB.rel ψ (.unglue φ1 e1 B1 g1) (.unglue φ2 e2 B2 g2) := by
  simp only [GluePer] at hg
  by_cases hψ : CofSat ψ φ
  · simp only [hψ, ↓reduceIte] at hg
    have hψ1 : CofSat DSub.id φ1 := (hφ1 DSub.id).mpr (by rwa [DSub.id_comp])
    have hψ2 : CofSat DSub.id φ2 := (hφ2 DSub.id).mpr (by rwa [DSub.id_comp])
    have he10 : (EquivPer (RT.res ψ) (RB.res ψ)).rel DSub.id e1 (e.dsubst ψ) := by
      simpa only [DSub.id_comp, Tm.dsubst_id] using he1 DSub.id (by rwa [DSub.id_comp])
    have he20 : (EquivPer (RT.res ψ) (RB.res ψ)).rel DSub.id e2 (e.dsubst ψ) := by
      simpa only [DSub.id_comp, Tm.dsubst_id] using he2 DSub.id (by rwa [DSub.id_comp])
    have hEv := perValid_equiv (hTv hψ) (hBv.res_valid ψ)
    have he12 := hEv.trans he10 (hEv.sym he20)
    have happ : RB.rel ψ (.app (.fst e1) g1) (.app (.fst e2) g2) := by
      have h0 := he12.1 DSub.id g1 g2 (by simpa only [CubPer.res_rel, DSub.id_comp] using hg)
      simpa only [CubPer.res_rel, DSub.id_comp, Tm.dsubst_id] using h0
    refine hBv.coh_exp_step_both happ (fun τ => ?_) (fun τ => ?_)
    · have hτ : CofSat τ φ1 := by simpa only [DSub.comp_id] using cofSat_mono τ DSub.id φ1 hψ1
      exact Steps.single (Step.unglue_face _ _ _ _ ((cofEvalId_dsubst_iff τ φ1).mpr hτ))
    · have hτ : CofSat τ φ2 := by simpa only [DSub.comp_id] using cofSat_mono τ DSub.id φ2 hψ2
      exact Steps.single (Step.unglue_face _ _ _ _ ((cofEvalId_dsubst_iff τ φ2).mpr hτ))
  · simp only [hψ, ↓reduceIte] at hg
    have h0 := hg.2 DSub.id (by rwa [DSub.id_comp]) φ1 φ2 e1 e2 B1 B2
      (fun τ => by rw [DSub.id_comp]; exact hφ1 τ)
      (fun τ => by rw [DSub.id_comp]; exact hφ2 τ)
      (fun τ hτ => by rw [DSub.id_comp] at hτ ⊢; exact he1 τ hτ)
      (fun τ hτ => by rw [DSub.id_comp] at hτ ⊢; exact he2 τ hτ)
    simpa only [DSub.id_comp, Tm.dsubst_id] using h0

/-- Semantic `unglue` face reduction: on `CofSat DSub.id φ1`, `unglue φ1 e1 B1 g ~ e1.1 g`. -/
theorem unglue_face_eq {S : Sig} {d k : Nat} {RB : CubPer d} (hBv : PerValid S RB)
    {ψ : DSub k d} {φ1 : Cof k} {e1 g : Tm k 0} {B1 : Ty k 0}
    (hφ : CofSat DSub.id φ1)
    (happ : RB.rel ψ (.app (.fst e1) g) (.app (.fst e1) g)) :
    RB.rel ψ (.unglue φ1 e1 B1 g) (.app (.fst e1) g) :=
  hBv.coh_exp_step_left happ fun τ => by
    have hτ : CofSat τ φ1 := by simpa only [DSub.comp_id] using cofSat_mono τ DSub.id φ1 hφ
    exact Steps.single (Step.unglue_face _ _ _ _ ((cofEvalId_dsubst_iff τ φ1).mpr hτ))

/-- Semantic `glueTm` face reduction: on `CofSat DSub.id φ1`, `glueTm φ1 T1 e1 B1 t a ~ t`. -/
theorem glueTm_face_eq {S : Sig} {d k : Nat} {RT : CubPer d} (hTv : PerValid S RT)
    {ψ : DSub k d} {φ1 : Cof k} {T1 B1 : Ty k 0} {e1 t a : Tm k 0}
    (hφ : CofSat DSub.id φ1) (ht : RT.rel ψ t t) :
    RT.rel ψ (.glueTm φ1 T1 e1 B1 t a) t :=
  hTv.coh_exp_step_left ht fun τ => by
    have hτ : CofSat τ φ1 := by simpa only [DSub.comp_id] using cofSat_mono τ DSub.id φ1 hφ
    exact Steps.single (Step.glueTm_face _ _ _ _ _ _ ((cofEvalId_dsubst_iff τ φ1).mpr hτ))

/-- Semantic `unglue (glueTm ... t a) ~ a` in `RB` (given `e1` is an equivalence and `e1.1 t ~ a` on `φ1`). -/
theorem unglue_beta_eq {S : Sig} {d k : Nat} {RT RB : CubPer d}
    {ψ : DSub k d} {φ1 φ' : Cof k} {T' B1 B' : Ty k 0} {e1 e' t a : Tm k 0}
    (hTv : ∀ {m : Nat} {τ : DSub m k}, CofSat τ φ1 → PerValid S (RT.res (DSub.comp τ ψ)))
    (hBv : PerValid S RB)
    (hφ : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 ↔ CofSat τ φ')
    (ht : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 → RT.rel (DSub.comp τ ψ) (t.dsubst τ) (t.dsubst τ))
    (he1 : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
      (EquivPer (RT.res (DSub.comp τ ψ)) (RB.res (DSub.comp τ ψ))).rel DSub.id (e1.dsubst τ) (e1.dsubst τ))
    (ha : RB.rel ψ a a)
    (hcoh : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
      RB.rel (DSub.comp τ ψ) (.app (.fst (e1.dsubst τ)) (t.dsubst τ)) (a.dsubst τ)) :
    RB.rel ψ (.unglue φ1 e1 B1 (.glueTm φ' T' e' B' t a)) a := by
  refine hBv.coh_exp_left ha fun τ => ?_
  by_cases hτ : CofSat τ φ1
  · have hτ' := (hφ τ).mp hτ
    have ht1 := (cofEvalId_dsubst_iff τ φ1).mpr hτ
    have hg_eq : (RT.res (DSub.comp τ ψ)).rel DSub.id
        ((Tm.glueTm φ' T' e' B' t a).dsubst τ) (t.dsubst τ) :=
      glueTm_face_eq (hTv hτ) ((cofEvalId_iff _).mp ((cofEvalId_dsubst_iff τ φ').mpr hτ'))
        (by simpa only [CubPer.res_rel, DSub.id_comp] using ht τ hτ)
    have happ : RB.rel (DSub.comp τ ψ)
        (.app (.fst (e1.dsubst τ)) ((Tm.glueTm φ' T' e' B' t a).dsubst τ))
        (.app (.fst (e1.dsubst τ)) (t.dsubst τ)) := by
      have h0 := (he1 τ hτ).1 DSub.id _ _ hg_eq
      simpa only [CubPer.res_rel, DSub.id_comp, Tm.dsubst_id] using h0
    exact ⟨.app (.fst (e1.dsubst τ)) ((Tm.glueTm φ' T' e' B' t a).dsubst τ),
      Steps.single (Step.unglue_face _ _ _ _ ht1), hBv.trans happ (hcoh τ hτ)⟩
  · have hf1 := (cofEvalId_dsubst_false_iff τ φ1).mpr hτ
    have hf' := (cofEvalId_dsubst_false_iff τ φ').mpr (fun h => hτ ((hφ τ).mpr h))
    exact ⟨a.dsubst τ, Steps.single (Step.unglue_beta _ _ _ _ _ _ _ _ _ hf1 hf'), hBv.res τ ha⟩

/-- Semantic `glueTm` introduction into `GluePer`. -/
theorem glueTm_ok {S : Sig} {d k : Nat} {φ : Cof d} {e : Tm d 0} {RT RB : CubPer d}
    (hTv : ∀ {m : Nat} {ρ : DSub m d}, CofSat ρ φ → PerValid S (RT.res ρ))
    (hBv : PerValid S RB)
    {ψ : DSub k d} {φ1 φ2 : Cof k} {T1 T2 B1 B2 : Ty k 0} {e1 e2 t1 t2 a1 a2 : Tm k 0}
    (hφ1 : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 ↔ CofSat (DSub.comp τ ψ) φ)
    (hφ2 : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ2 ↔ CofSat (DSub.comp τ ψ) φ)
    (ht : ∀ {m : Nat} (τ : DSub m k), CofSat (DSub.comp τ ψ) φ →
      RT.rel (DSub.comp τ ψ) (t1.dsubst τ) (t2.dsubst τ))
    (ha : RB.rel ψ a1 a2)
    (hcoh1 : ∀ {m : Nat} (τ : DSub m k), CofSat (DSub.comp τ ψ) φ →
      RB.rel (DSub.comp τ ψ) (.app (.fst (e.dsubst (DSub.comp τ ψ))) (t1.dsubst τ)) (a1.dsubst τ))
    (hcoh2 : ∀ {m : Nat} (τ : DSub m k), CofSat (DSub.comp τ ψ) φ →
      RB.rel (DSub.comp τ ψ) (.app (.fst (e.dsubst (DSub.comp τ ψ))) (t2.dsubst τ)) (a2.dsubst τ)) :
    (GluePer φ e RT RB).rel ψ (.glueTm φ1 T1 e1 B1 t1 a1) (.glueTm φ2 T2 e2 B2 t2 a2) := by
  have hFace : ∀ {m : Nat} (τ : DSub m k), CofSat (DSub.comp τ ψ) φ →
      RT.rel (DSub.comp τ ψ) ((Tm.glueTm φ1 T1 e1 B1 t1 a1).dsubst τ)
        ((Tm.glueTm φ2 T2 e2 B2 t2 a2).dsubst τ) := by
    intro m τ hτ
    have hτ1 := (hφ1 τ).mpr hτ
    have hτ2 := (hφ2 τ).mpr hτ
    have hT := hTv hτ
    have ht0 : (RT.res (DSub.comp τ ψ)).rel DSub.id (t1.dsubst τ) (t2.dsubst τ) := by
      simpa only [CubPer.res_rel, DSub.id_comp] using ht τ hτ
    have h0 : (RT.res (DSub.comp τ ψ)).rel DSub.id
        ((Tm.glueTm φ1 T1 e1 B1 t1 a1).dsubst τ) ((Tm.glueTm φ2 T2 e2 B2 t2 a2).dsubst τ) :=
      hT.coh_exp_step_both ht0
        (fun ρ => Steps.single (Step.glueTm_face _ _ _ _ _ _ ((cofEvalId_dsubst_iff ρ (φ1.dsubst τ)).mpr
          ((cofSat_dsubst ρ τ φ1).mpr (cofSat_mono ρ τ φ1 hτ1)))))
        (fun ρ => Steps.single (Step.glueTm_face _ _ _ _ _ _ ((cofEvalId_dsubst_iff ρ (φ2.dsubst τ)).mpr
          ((cofSat_dsubst ρ τ φ2).mpr (cofSat_mono ρ τ φ2 hτ2)))))
    simpa only [CubPer.res_rel, DSub.id_comp] using h0
  simp only [GluePer]
  by_cases hψ : CofSat ψ φ
  · simp only [hψ, ↓reduceIte]
    simpa only [DSub.id_comp, Tm.dsubst_id] using hFace DSub.id (by rwa [DSub.id_comp])
  · simp only [hψ, ↓reduceIte]
    refine ⟨hFace, fun σ hσφ φa φb ea eb Ba Bb hφa hφb hea heb => ?_⟩
    have hbeta1 : RB.rel (DSub.comp σ ψ)
        (.unglue φa ea Ba ((Tm.glueTm φ1 T1 e1 B1 t1 a1).dsubst σ)) (a1.dsubst σ) := by
      refine unglue_beta_eq
        (fun hτ => hTv ((hφa _).mp hτ)) hBv
        (fun τ => (hφa τ).trans (by rw [cofSat_dsubst, DSub.comp_assoc]; exact (hφ1 (DSub.comp τ σ)).symm))
        (fun τ hτ => by
          have hτ0 := (hφa τ).mp hτ
          have hT := hTv hτ0
          have h0 : (RT.res (DSub.comp τ (DSub.comp σ ψ))).rel DSub.id
              ((t1.dsubst σ).dsubst τ) ((t2.dsubst σ).dsubst τ) := by
            rw [Tm.dsubst_comp, Tm.dsubst_comp]
            simpa only [CubPer.res_rel, DSub.id_comp, DSub.comp_assoc] using ht (DSub.comp τ σ) (by rwa [← DSub.comp_assoc])
          simpa only [CubPer.res_rel, DSub.id_comp] using hT.refl_left h0)
        (fun τ hτ => by
          have hτ0 := (hφa τ).mp hτ
          exact (perValid_equiv (hTv hτ0) (hBv.res_valid (DSub.comp τ (DSub.comp σ ψ)))).refl_left (hea τ hτ0))
        (hBv.res σ (hBv.refl_left ha))
        (fun τ hτ => by
          have hτ0 := (hφa τ).mp hτ
          have hT := hTv hτ0
          have ht1r : (RT.res (DSub.comp τ (DSub.comp σ ψ))).rel DSub.id
              ((t1.dsubst σ).dsubst τ) ((t1.dsubst σ).dsubst τ) := by
            have h0 : (RT.res (DSub.comp τ (DSub.comp σ ψ))).rel DSub.id
                ((t1.dsubst σ).dsubst τ) ((t2.dsubst σ).dsubst τ) := by
              rw [Tm.dsubst_comp, Tm.dsubst_comp]
              simpa only [CubPer.res_rel, DSub.id_comp, DSub.comp_assoc] using ht (DSub.comp τ σ) (by rwa [← DSub.comp_assoc])
            exact hT.refl_left h0
          have heapp : RB.rel (DSub.comp τ (DSub.comp σ ψ))
              (.app (.fst (ea.dsubst τ)) ((t1.dsubst σ).dsubst τ))
              (.app (.fst (e.dsubst (DSub.comp τ (DSub.comp σ ψ)))) ((t1.dsubst σ).dsubst τ)) := by
            have h0 := (hea τ hτ0).1 DSub.id _ _ ht1r
            simpa only [CubPer.res_rel, DSub.id_comp, Tm.dsubst_id] using h0
          have hc := hcoh1 (DSub.comp τ σ) (by rwa [← DSub.comp_assoc])
          rw [← DSub.comp_assoc, ← Tm.dsubst_comp τ σ t1, ← Tm.dsubst_comp τ σ a1] at hc
          exact hBv.trans heapp hc)
    have hbeta2 : RB.rel (DSub.comp σ ψ)
        (.unglue φb eb Bb ((Tm.glueTm φ2 T2 e2 B2 t2 a2).dsubst σ)) (a2.dsubst σ) := by
      refine unglue_beta_eq
        (fun hτ => hTv ((hφb _).mp hτ)) hBv
        (fun τ => (hφb τ).trans (by rw [cofSat_dsubst, DSub.comp_assoc]; exact (hφ2 (DSub.comp τ σ)).symm))
        (fun τ hτ => by
          have hτ0 := (hφb τ).mp hτ
          have hT := hTv hτ0
          have h0 : (RT.res (DSub.comp τ (DSub.comp σ ψ))).rel DSub.id
              ((t1.dsubst σ).dsubst τ) ((t2.dsubst σ).dsubst τ) := by
            rw [Tm.dsubst_comp, Tm.dsubst_comp]
            simpa only [CubPer.res_rel, DSub.id_comp, DSub.comp_assoc] using ht (DSub.comp τ σ) (by rwa [← DSub.comp_assoc])
          simpa only [CubPer.res_rel, DSub.id_comp] using hT.refl_right h0)
        (fun τ hτ => by
          have hτ0 := (hφb τ).mp hτ
          exact (perValid_equiv (hTv hτ0) (hBv.res_valid (DSub.comp τ (DSub.comp σ ψ)))).refl_left (heb τ hτ0))
        (hBv.res σ (hBv.refl_right ha))
        (fun τ hτ => by
          have hτ0 := (hφb τ).mp hτ
          have hT := hTv hτ0
          have ht2r : (RT.res (DSub.comp τ (DSub.comp σ ψ))).rel DSub.id
              ((t2.dsubst σ).dsubst τ) ((t2.dsubst σ).dsubst τ) := by
            have h0 : (RT.res (DSub.comp τ (DSub.comp σ ψ))).rel DSub.id
                ((t1.dsubst σ).dsubst τ) ((t2.dsubst σ).dsubst τ) := by
              rw [Tm.dsubst_comp, Tm.dsubst_comp]
              simpa only [CubPer.res_rel, DSub.id_comp, DSub.comp_assoc] using ht (DSub.comp τ σ) (by rwa [← DSub.comp_assoc])
            exact hT.refl_right h0
          have heapp : RB.rel (DSub.comp τ (DSub.comp σ ψ))
              (.app (.fst (eb.dsubst τ)) ((t2.dsubst σ).dsubst τ))
              (.app (.fst (e.dsubst (DSub.comp τ (DSub.comp σ ψ)))) ((t2.dsubst σ).dsubst τ)) := by
            have h0 := (heb τ hτ0).1 DSub.id _ _ ht2r
            simpa only [CubPer.res_rel, DSub.id_comp, Tm.dsubst_id] using h0
          have hc := hcoh2 (DSub.comp τ σ) (by rwa [← DSub.comp_assoc])
          rw [← DSub.comp_assoc, ← Tm.dsubst_comp τ σ t2, ← Tm.dsubst_comp τ σ a2] at hc
          exact hBv.trans heapp hc)
    exact hBv.trans hbeta1 (hBv.trans (hBv.res σ ha) (hBv.sym hbeta2))

/-- Semantic `Glue` η-equivalence: `g ~ glueTm φ1 T1 e1 B1 g (unglue φ1 e1 B1 g)` in `GluePer`. -/
theorem glue_eta_eq {S : Sig} {d k : Nat} {φ : Cof d} {e : Tm d 0} {RT RB : CubPer d}
    (hTv : ∀ {m : Nat} {ρ : DSub m d}, CofSat ρ φ → PerValid S (RT.res ρ))
    (hBv : PerValid S RB)
    {ψ : DSub k d} {φ1 : Cof k} {T1 B1 : Ty k 0} {e1 g : Tm k 0}
    (hφ1 : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 ↔ CofSat (DSub.comp τ ψ) φ)
    (he1 : ∀ {m : Nat} (τ : DSub m k), CofSat (DSub.comp τ ψ) φ →
      (EquivPer (RT.res (DSub.comp τ ψ)) (RB.res (DSub.comp τ ψ))).rel DSub.id
        (e1.dsubst τ) (e.dsubst (DSub.comp τ ψ)))
    (hg : (GluePer φ e RT RB).rel ψ g g) :
    (GluePer φ e RT RB).rel ψ g (.glueTm φ1 T1 e1 B1 g (.unglue φ1 e1 B1 g)) := by
  have hFace : ∀ {m : Nat} (τ : DSub m k), CofSat (DSub.comp τ ψ) φ →
      RT.rel (DSub.comp τ ψ) (g.dsubst τ) ((Tm.glueTm φ1 T1 e1 B1 g (.unglue φ1 e1 B1 g)).dsubst τ) := by
    intro m τ hτ
    have hτ1 := (hφ1 τ).mpr hτ
    have hT := hTv hτ
    have hgr : (RT.res (DSub.comp τ ψ)).rel DSub.id (g.dsubst τ) (g.dsubst τ) := by
      simp only [GluePer] at hg
      by_cases hψ : CofSat ψ φ
      · simp only [hψ, ↓reduceIte] at hg
        have h0 : (RT.res ψ).rel DSub.id g g := by simpa only [CubPer.res_rel, DSub.id_comp] using hg
        simpa only [CubPer.res_rel, DSub.id_comp, DSub.comp_id] using (hTv hψ).res τ h0
      · simp only [hψ, ↓reduceIte] at hg
        simpa only [CubPer.res_rel, DSub.id_comp] using hg.1 τ hτ
    have h0 : (RT.res (DSub.comp τ ψ)).rel DSub.id
        ((Tm.glueTm φ1 T1 e1 B1 g (.unglue φ1 e1 B1 g)).dsubst τ) (g.dsubst τ) :=
      glueTm_face_eq hT ((cofEvalId_iff _).mp ((cofEvalId_dsubst_iff τ φ1).mpr hτ1)) hgr
    simpa only [CubPer.res_rel, DSub.id_comp] using hT.sym h0
  simp only [GluePer]
  by_cases hψ : CofSat ψ φ
  · simp only [hψ, ↓reduceIte]
    simpa only [DSub.id_comp, Tm.dsubst_id] using hFace DSub.id (by rwa [DSub.id_comp])
  · simp only [hψ, ↓reduceIte]
    refine ⟨hFace, fun σ hσφ φa φb ea eb Ba Bb hφa hφb hea heb => ?_⟩
    have hu_g : RB.rel (DSub.comp σ ψ)
        (.unglue φa ea Ba (g.dsubst σ)) (.unglue (φ1.dsubst σ) (e1.dsubst σ) (B1.dsubst σ) (g.dsubst σ)) := by
      simp only [GluePer, hψ, ↓reduceIte] at hg
      exact hg.2 σ hσφ φa (φ1.dsubst σ) ea (e1.dsubst σ) Ba (B1.dsubst σ) hφa
        (fun τ => by rw [cofSat_dsubst, DSub.comp_assoc]; exact hφ1 (DSub.comp τ σ))
        hea
        (fun τ hτ => by
          rw [Tm.dsubst_comp]
          have h0 := he1 (DSub.comp τ σ) (by rwa [← DSub.comp_assoc])
          rwa [← DSub.comp_assoc] at h0)
    have hbeta : RB.rel (DSub.comp σ ψ)
        (.unglue φb eb Bb ((Tm.glueTm φ1 T1 e1 B1 g (.unglue φ1 e1 B1 g)).dsubst σ))
        ((Tm.unglue φ1 e1 B1 g).dsubst σ) := by
      refine unglue_beta_eq
        (fun hτ => hTv ((hφb _).mp hτ)) hBv
        (fun τ => (hφb τ).trans (by rw [cofSat_dsubst, DSub.comp_assoc]; exact (hφ1 (DSub.comp τ σ)).symm))
        (fun τ hτ => by
          have hτ0 := (hφb τ).mp hτ
          simp only [GluePer, hψ, ↓reduceIte] at hg
          rw [Tm.dsubst_comp]
          have h0 := hg.1 (DSub.comp τ σ) (by rwa [← DSub.comp_assoc])
          rwa [← DSub.comp_assoc] at h0)
        (fun τ hτ => by
          have hτ0 := (hφb τ).mp hτ
          exact (perValid_equiv (hTv hτ0) (hBv.res_valid (DSub.comp τ (DSub.comp σ ψ)))).refl_left (heb τ hτ0))
        (hBv.refl_right hu_g)
        (fun τ hτ => by
          have hτ0 := (hφb τ).mp hτ
          have hτ1 : CofSat τ (φ1.dsubst σ) := (cofSat_dsubst τ σ φ1).mpr ((hφ1 (DSub.comp τ σ)).mpr (by rwa [← DSub.comp_assoc]))
          have hEv := perValid_equiv (hTv hτ0) (hBv.res_valid (DSub.comp τ (DSub.comp σ ψ)))
          have he1τ : (EquivPer (RT.res (DSub.comp τ (DSub.comp σ ψ))) (RB.res (DSub.comp τ (DSub.comp σ ψ)))).rel DSub.id
              ((e1.dsubst σ).dsubst τ) (e.dsubst (DSub.comp τ (DSub.comp σ ψ))) := by
            rw [Tm.dsubst_comp]
            have h0 := he1 (DSub.comp τ σ) (by rwa [← DSub.comp_assoc])
            rwa [← DSub.comp_assoc] at h0
          have hebe1 := hEv.trans (heb τ hτ0) (hEv.sym he1τ)
          have hgr : (RT.res (DSub.comp τ (DSub.comp σ ψ))).rel DSub.id
              ((g.dsubst σ).dsubst τ) ((g.dsubst σ).dsubst τ) := by
            simp only [GluePer, hψ, ↓reduceIte] at hg
            rw [Tm.dsubst_comp]
            have h0 := hg.1 (DSub.comp τ σ) (by rwa [← DSub.comp_assoc])
            simpa only [CubPer.res_rel, DSub.id_comp, DSub.comp_assoc] using h0
          have happ : RB.rel (DSub.comp τ (DSub.comp σ ψ))
              (.app (.fst (eb.dsubst τ)) ((g.dsubst σ).dsubst τ))
              (.app (.fst ((e1.dsubst σ).dsubst τ)) ((g.dsubst σ).dsubst τ)) := by
            have h0 := hebe1.1 DSub.id _ _ hgr
            simpa only [CubPer.res_rel, DSub.id_comp, Tm.dsubst_id] using h0
          have huface : RB.rel (DSub.comp τ (DSub.comp σ ψ))
              (.unglue ((φ1.dsubst σ).dsubst τ) ((e1.dsubst σ).dsubst τ) ((B1.dsubst σ).dsubst τ) ((g.dsubst σ).dsubst τ))
              (.app (.fst ((e1.dsubst σ).dsubst τ)) ((g.dsubst σ).dsubst τ)) :=
            unglue_face_eq hBv ((cofEvalId_iff _).mp ((cofEvalId_dsubst_iff τ (φ1.dsubst σ)).mpr hτ1))
              (hBv.refl_right happ)
          exact hBv.trans happ (hBv.sym huface))
    exact hBv.trans hu_g (hBv.sym hbeta)

/-- Extensionality for `GluePer`: two elements that agree on `φ` in `RT` and have equal `unglue`
    under all equivalent `(φ', e', B')` are equal in `GluePer`. -/
theorem gluePer_ext {d k : Nat} {φ : Cof d} {e : Tm d 0} {RT RB : CubPer d}
    {ψ : DSub k d} {g1 g2 : Tm k 0}
    (hFace : ∀ {m : Nat} (τ : DSub m k), CofSat (DSub.comp τ ψ) φ →
      RT.rel (DSub.comp τ ψ) (g1.dsubst τ) (g2.dsubst τ))
    (hBase : ∀ {m : Nat} (σ : DSub m k), ¬ CofSat (DSub.comp σ ψ) φ →
      ∀ (φ1 φ2 : Cof m) (e1 e2 : Tm m 0) (B1 B2 : Ty m 0),
        (∀ {p : Nat} (τ : DSub p m), CofSat τ φ1 ↔ CofSat (DSub.comp τ (DSub.comp σ ψ)) φ) →
        (∀ {p : Nat} (τ : DSub p m), CofSat τ φ2 ↔ CofSat (DSub.comp τ (DSub.comp σ ψ)) φ) →
        (∀ {p : Nat} (τ : DSub p m), CofSat (DSub.comp τ (DSub.comp σ ψ)) φ →
          (EquivPer (RT.res (DSub.comp τ (DSub.comp σ ψ))) (RB.res (DSub.comp τ (DSub.comp σ ψ)))).rel DSub.id
            (e1.dsubst τ) (e.dsubst (DSub.comp τ (DSub.comp σ ψ)))) →
        (∀ {p : Nat} (τ : DSub p m), CofSat (DSub.comp τ (DSub.comp σ ψ)) φ →
          (EquivPer (RT.res (DSub.comp τ (DSub.comp σ ψ))) (RB.res (DSub.comp τ (DSub.comp σ ψ)))).rel DSub.id
            (e2.dsubst τ) (e.dsubst (DSub.comp τ (DSub.comp σ ψ)))) →
        RB.rel (DSub.comp σ ψ) (.unglue φ1 e1 B1 (g1.dsubst σ)) (.unglue φ2 e2 B2 (g2.dsubst σ))) :
    (GluePer φ e RT RB).rel ψ g1 g2 := by
  simp only [GluePer]
  by_cases hψ : CofSat ψ φ
  · simp only [hψ, ↓reduceIte]
    simpa only [DSub.id_comp, Tm.dsubst_id] using hFace DSub.id (by rwa [DSub.id_comp])
  · simp only [hψ, ↓reduceIte]
    exact ⟨hFace, hBase⟩

/-! ## 3. Universal `com` Dispatch, Head Inversion & Kan Composition for Ground & `Sum` -/

private theorem kan_det_nf_all_r {S : Sig} {d : Nat} {T T' U : Ty d 0}
    (V : ∀ {k : Nat}, Ty k 0) (h2 : TySteps S T' U)
    (hall : ∀ {k : Nat} (ψ : DSub k d), TySteps S (T.dsubst ψ) V ∧ TySteps S (T'.dsubst ψ) V)
    (hnf1 : ∀ W, ¬ TyStep S U W) (hnf2 : ∀ W : Ty d 0, ¬ TyStep S (@V d) W) : U = V := by
  have h0 := (hall DSub.id).2; rw [Ty.dsubst_id] at h0
  exact tySteps_det_nf h2 h0 hnf1 hnf2

private theorem kan_det_nf_u_r_contra {S : Sig} {d : Nat} {T T' U : Ty d 0} {j : Nat}
    (h2 : TySteps S T' U)
    (hall : ∀ {k : Nat} (ψ : DSub k d),
      (∃ j1 : Lvl, j1.eval0 = j ∧ TySteps S (T.dsubst ψ) (.u j1)) ∧
      (∃ j2 : Lvl, j2.eval0 = j ∧ TySteps S (T'.dsubst ψ) (.u j2)))
    (hnf1 : ∀ W, ¬ TyStep S U W) (hnotu : ∀ l, U ≠ .u l) : False := by
  obtain ⟨j2, _, h0⟩ := (hall DSub.id).2; rw [Ty.dsubst_id] at h0
  exact hnotu j2 (tySteps_det_nf h2 h0 hnf1 not_tyStep_u)

private theorem kan_det_nf_glue {S : Sig} {d : Nat} {T U G B : Ty d 0} {φ : Cof d} {e : Tm d 0}
    (h1 : TySteps S T U) (h2 : TySteps S T (.glue φ G e B))
    (hnf : ∀ W, ¬ TyStep S U W) (hf : cofEvalId φ = false) : U = .glue φ G e B :=
  tySteps_det_nf h1 h2 hnf (not_tyStep_glue hf)

local macro "kan_contra_r" h2:term:max hnf:term:max : tactic =>
  `(tactic| (
    first
    | (cases kan_det_nf_all_r (fun {_} => .empty) $h2 (by assumption) $hnf not_tyStep_empty; done)
    | (cases kan_det_nf_all_r (fun {_} => .unit) $h2 (by assumption) $hnf not_tyStep_unit; done)
    | (cases kan_det_nf_all_r (fun {_} => .bool) $h2 (by assumption) $hnf not_tyStep_bool; done)
    | (cases kan_det_nf_all_r (fun {_} => .nat) $h2 (by assumption) $hnf not_tyStep_nat; done)
    | (exfalso; apply kan_det_nf_u_r_contra $h2; assumption; exact $hnf; intro _ h; cases h; done)
    | (cases tySteps_det_nf $h2 (by assumption) $hnf not_tyStep_sum; done)
    | (cases tySteps_det_nf $h2 (by assumption) $hnf not_tyStep_pi; done)
    | (cases tySteps_det_nf $h2 (by assumption) $hnf not_tyStep_sigma; done)
    | (cases tySteps_det_nf $h2 (by assumption) $hnf not_tyStep_pathP; done)
    | (cases kan_det_nf_glue $h2 (by assumption) $hnf (by assumption); done)
    | (cases tySteps_det_nf $h2 (by assumption) $hnf not_tyStep_list; done)
    | (cases kan_det_nf_all_r (fun {_} => .s1) $h2 (by assumption) $hnf not_tyStep_s1; done)
    | (cases tySteps_det_nf $h2 (by assumption) $hnf not_tyStep_susp; done)
    | (cases tySteps_det_nf $h2 (by assumption) $hnf not_tyStep_trunc; done)
    | (cases tySteps_det_nf $h2 (by assumption) $hnf not_tyStep_id; done)
    | (cases tySteps_det_nf $h2 (by assumption) $hnf not_tyStep_quot; done)
    | (cases tySteps_det_nf $h2 (by assumption) $hnf not_tyStep_pushout; done)
  ))

theorem semTyAt_head_s1 {S : Sig} {l d k : Nat} {A T : Ty d 0} {R : CubPer d}
    (hAT : SemTyAt S l A T R) (hT : TySteps S T .s1) (ψ : DSub k d) :
    TySteps S (A.dsubst ψ) .s1 := by
  cases hAT with
  | s1 h => exact (h ψ).1
  | _ => kan_contra_r hT not_tyStep_s1

theorem semTyAt_head_unit {S : Sig} {l d k : Nat} {A T : Ty d 0} {R : CubPer d}
    (hAT : SemTyAt S l A T R) (hT : TySteps S T .unit) (ψ : DSub k d) :
    TySteps S (A.dsubst ψ) .unit := by
  cases hAT with
  | unit h => exact (h ψ).1
  | _ => kan_contra_r hT not_tyStep_unit

theorem semTyAt_head_bool {S : Sig} {l d k : Nat} {A T : Ty d 0} {R : CubPer d}
    (hAT : SemTyAt S l A T R) (hT : TySteps S T .bool) (ψ : DSub k d) :
    TySteps S (A.dsubst ψ) .bool := by
  cases hAT with
  | bool h => exact (h ψ).1
  | _ => kan_contra_r hT not_tyStep_bool

theorem semTyAt_head_nat {S : Sig} {l d k : Nat} {A T : Ty d 0} {R : CubPer d}
    (hAT : SemTyAt S l A T R) (hT : TySteps S T .nat) (ψ : DSub k d) :
    TySteps S (A.dsubst ψ) .nat := by
  cases hAT with
  | nat h => exact (h ψ).1
  | _ => kan_contra_r hT not_tyStep_nat

theorem semTyAt_head_u {S : Sig} {l d k : Nat} {j : Lvl} {A T : Ty d 0} {R : CubPer d}
    (hAT : SemTyAt S l A T R) (hT : TySteps S T (.u j)) (ψ : DSub k d) :
    ∃ j1 : Lvl, j1.eval0 = j.eval0 ∧ TySteps S (A.dsubst ψ) (.u j1) := by
  cases hAT with
  | u j' _ h =>
    obtain ⟨j2, hj2, h2⟩ := (h DSub.id).2; rw [Ty.dsubst_id] at h2
    cases tySteps_det_nf hT h2 not_tyStep_u not_tyStep_u
    obtain ⟨j1, hj1, h1⟩ := (h ψ).1
    exact ⟨j1, hj1.trans hj2.symm, h1⟩
  | _ => kan_contra_r hT not_tyStep_u

theorem semTyAt_head_sum {S : Sig} {l d : Nat} {A T X Y : Ty d 0} {R RA RB : CubPer d}
    (hAT : SemTyAt S l A T R) (hT : TySteps S T (.sum X Y))
    (hX : SemTyAt S l X X RA) (hY : SemTyAt S l Y Y RB) :
    ∃ A1 B1 : Ty d 0, TySteps S A (.sum A1 B1) ∧ SemTyAt S l A1 X RA ∧ SemTyAt S l B1 Y RB := by
  cases hAT with
  | sum hs1 hs2 hA1 hB1 _ =>
    cases tySteps_det_nf hT hs2 not_tyStep_sum not_tyStep_sum
    rw [semTyAt_unique_mid hA1 hX] at hA1
    rw [semTyAt_unique_mid hB1 hY] at hB1
    exact ⟨_, _, hs1, hA1, hB1⟩
  | _ => kan_contra_r hT not_tyStep_sum

theorem semTyAt_head_list {S : Sig} {l d : Nat} {A T X : Ty d 0} {R RA : CubPer d}
    (hAT : SemTyAt S l A T R) (hT : TySteps S T (.list X))
    (hX : SemTyAt S l X X RA) :
    ∃ A1 : Ty d 0, TySteps S A (.list A1) ∧ SemTyAt S l A1 X RA := by
  cases hAT with
  | list hs1 hs2 hA1 _ =>
    cases tySteps_det_nf hT hs2 not_tyStep_list not_tyStep_list
    rw [semTyAt_unique_mid hA1 hX] at hA1
    exact ⟨_, hs1, hA1⟩
  | _ => kan_contra_r hT not_tyStep_list

theorem semTyAt_head_susp {S : Sig} {l d : Nat} {A T X : Ty d 0} {R RA : CubPer d}
    (hAT : SemTyAt S l A T R) (hT : TySteps S T (.susp X))
    (hX : SemTyAt S l X X RA) :
    ∃ A1 : Ty d 0, TySteps S A (.susp A1) ∧ SemTyAt S l A1 X RA := by
  cases hAT with
  | susp hs1 hs2 hA1 _ =>
    cases tySteps_det_nf hT hs2 not_tyStep_susp not_tyStep_susp
    rw [semTyAt_unique_mid hA1 hX] at hA1
    exact ⟨_, hs1, hA1⟩
  | _ => kan_contra_r hT not_tyStep_susp

theorem semTyAt_head_trunc {S : Sig} {l d : Nat} {A T X : Ty d 0} {R RA : CubPer d}
    (hAT : SemTyAt S l A T R) (hT : TySteps S T (.trunc X))
    (hX : SemTyAt S l X X RA) :
    ∃ A1 : Ty d 0, TySteps S A (.trunc A1) ∧ SemTyAt S l A1 X RA := by
  cases hAT with
  | trunc hs1 hs2 hA1 _ =>
    cases tySteps_det_nf hT hs2 not_tyStep_trunc not_tyStep_trunc
    rw [semTyAt_unique_mid hA1 hX] at hA1
    exact ⟨_, hs1, hA1⟩
  | _ => kan_contra_r hT not_tyStep_trunc

theorem semTyAt_head_id {S : Sig} {l d : Nat} {A T X : Ty d 0}
    {x0 x1 : Tm d 0} {R RA : CubPer d}
    (hAT : SemTyAt S l A T R) (hT : TySteps S T (.id X x0 x1))
    (hX : SemTyAt S l X X RA) :
    ∃ (A1 : Ty d 0) (u0 u1 : Tm d 0),
      TySteps S A (.id A1 u0 u1) ∧ SemTyAt S l A1 X RA ∧
      RA.rel DSub.id u0 x0 ∧ RA.rel DSub.id u1 x1 := by
  have hAv := semTyAt_valid hX
  cases hAT with
  | @id _ _ _ _ _ c0 c1 _ _ _ _ RA1 hs1 hs2 hA1 hu0 hx0 hu1 hx1 _ =>
    cases tySteps_det_nf hT hs2 not_tyStep_id not_tyStep_id
    have eqA : RA1 = RA := semTyAt_unique_mid hA1 hX
    subst eqA
    exact ⟨_, _, _, hs1, hA1, hAv.trans hu0 (hAv.sym hx0), hAv.trans hu1 (hAv.sym hx1)⟩
  | _ => kan_contra_r hT not_tyStep_id

theorem semTyAt_head_quot {S : Sig} {l d : Nat} {A T X : Ty d 0} {Y : Ty d 2}
    {R RA : CubPer d} {RR : RelPer d}
    (hAT : SemTyAt S l A T R) (hT : TySteps S T (.quot X Y))
    (hX : SemTyAt S l X X RA)
    (hY : ∀ {k : Nat} (ψ : DSub k d) {a0 a1 : Tm k 0}, RA.rel ψ a0 a0 → RA.rel ψ a1 a1 →
      SemTyAt S l ((Y.dsubst ψ).tsubst2 a0 a1) ((Y.dsubst ψ).tsubst2 a0 a1) (RR.at ψ a0 a1)) :
    ∃ (A1 : Ty d 0) (R1 : Ty d 2), TySteps S A (.quot A1 R1) ∧ SemTyAt S l A1 X RA ∧
      (∀ {k : Nat} (ψ : DSub k d) {a01 a02 a11 a12 : Tm k 0},
        RA.rel ψ a01 a02 → RA.rel ψ a11 a12 →
        SemTyAt S l ((R1.dsubst ψ).tsubst2 a01 a11) ((Y.dsubst ψ).tsubst2 a02 a12) (RR.at ψ a01 a11)) := by
  have hAv := semTyAt_valid hX
  cases hAT with
  | @quot _ _ _ _ _ _ _ RA1 RR1 hs1 hs2 hA1 hR1 _ =>
    cases tySteps_det_nf hT hs2 not_tyStep_quot not_tyStep_quot
    have eqA : RA1 = RA := semTyAt_unique_mid hA1 hX
    subst eqA
    refine ⟨_, _, hs1, hA1, fun {_} ψ {a01 a02 a11 a12} ha0 ha1 => ?_⟩
    have h0 := hR1 ψ ha0 ha1
    have eqR := semTyAt_unique_mid h0 (hY ψ (hAv.refl_right ha0) (hAv.refl_right ha1))
    have hReq : RR.at ψ a01 a11 = RR.at ψ a02 a12 := by
      have h1 := hR1 ψ (hAv.refl_left ha0) (hAv.refl_left ha1)
      have e1 := semTyAt_unique_mid h1 (hY ψ (hAv.refl_left ha0) (hAv.refl_left ha1))
      have e2 := semTyAt_unique_left h1 h0
      rw [← e1, e2, eqR]
    rw [eqR, ← hReq] at h0; exact h0
  | _ => kan_contra_r hT not_tyStep_quot

theorem semTyAt_head_pushout {S : Sig} {l d : Nat} {A T X Y Z : Ty d 0}
    {fx gx : Tm d 0} {R RA RB RC : CubPer d}
    (hAT : SemTyAt S l A T R) (hT : TySteps S T (.pushout X Y Z fx gx))
    (hX : SemTyAt S l X X RA) (hY : SemTyAt S l Y Y RB) (hZ : SemTyAt S l Z Z RC) :
    ∃ (A1 B1 C1 : Ty d 0) (f1 g1 : Tm d 0),
      TySteps S A (.pushout A1 B1 C1 f1 g1) ∧
      SemTyAt S l A1 X RA ∧ SemTyAt S l B1 Y RB ∧ SemTyAt S l C1 Z RC ∧
      (ArrowPer RC RA).rel DSub.id f1 fx ∧ (ArrowPer RC RB).rel DSub.id g1 gx := by
  have hAv := semTyAt_valid hX
  have hBv := semTyAt_valid hY
  have hCv := semTyAt_valid hZ
  have hCA := perValid_arrow hCv hAv
  have hCB := perValid_arrow hCv hBv
  cases hAT with
  | @pushout _ _ _ _ _ _ _ _ _ f0 g0 _ _ _ _ RA1 RB1 RC1 hs1 hs2 hA1 hB1 hC1 hf1 hfx hg1 hgx _ =>
    cases tySteps_det_nf hT hs2 not_tyStep_pushout not_tyStep_pushout
    have eqA : RA1 = RA := semTyAt_unique_mid hA1 hX
    have eqB : RB1 = RB := semTyAt_unique_mid hB1 hY
    have eqC : RC1 = RC := semTyAt_unique_mid hC1 hZ
    subst eqA; subst eqB; subst eqC
    exact ⟨_, _, _, _, _, hs1, hA1, hB1, hC1,
      hCA.trans hf1 (hCA.sym hfx), hCB.trans hg1 (hCB.sym hgx)⟩
  | _ => kan_contra_r hT not_tyStep_pushout

theorem semTyAt_head_pi {S : Sig} {l d : Nat} {A T X : Ty d 0} {Y : Ty d 1} {R RA : CubPer d} {RB : FamPer d}
    (hAT : SemTyAt S l A T R) (hT : TySteps S T (.pi X Y))
    (hX : SemTyAt S l X X RA)
    (hY : ∀ {k : Nat} (ψ : DSub k d) {a : Tm k 0}, RA.rel ψ a a →
      SemTyAt S l ((Y.dsubst ψ).tsubst1 a) ((Y.dsubst ψ).tsubst1 a) (RB.at ψ a)) :
    ∃ (A1 : Ty d 0) (B1 : Ty d 1), TySteps S A (.pi A1 B1) ∧ SemTyAt S l A1 X RA ∧
      (∀ {k : Nat} (ψ : DSub k d) {a1 a2 : Tm k 0}, RA.rel ψ a1 a2 →
        SemTyAt S l ((B1.dsubst ψ).tsubst1 a1) ((Y.dsubst ψ).tsubst1 a2) (RB.at ψ a1)) := by
  have hAv := semTyAt_valid hX
  cases hAT with
  | @pi _ _ _ _ _ _ _ RA1 RB1 hs1 hs2 hA1 hB1 _ =>
    cases tySteps_det_nf hT hs2 not_tyStep_pi not_tyStep_pi
    have eqA : RA1 = RA := semTyAt_unique_mid hA1 hX
    subst eqA
    refine ⟨_, _, hs1, hA1, fun {_} ψ {a1 a2} ha => ?_⟩
    have h0 := hB1 ψ ha
    have eqB := semTyAt_unique_mid h0 (hY ψ (hAv.refl_right ha))
    have hBeq : RB.at ψ a1 = RB.at ψ a2 := by
      have h1 := hB1 ψ (hAv.refl_left ha)
      have h2 := hB1 ψ ha
      have e1 := semTyAt_unique_mid h1 (hY ψ (hAv.refl_left ha))
      have e2 := semTyAt_unique_left h1 h2
      rw [← e1, e2, eqB]
    rw [eqB, ← hBeq] at h0; exact h0
  | _ => kan_contra_r hT not_tyStep_pi

theorem semTyAt_head_sigma {S : Sig} {l d : Nat} {A T X : Ty d 0} {Y : Ty d 1} {R RA : CubPer d} {RB : FamPer d}
    (hAT : SemTyAt S l A T R) (hT : TySteps S T (.sigma X Y))
    (hX : SemTyAt S l X X RA)
    (hY : ∀ {k : Nat} (ψ : DSub k d) {a : Tm k 0}, RA.rel ψ a a →
      SemTyAt S l ((Y.dsubst ψ).tsubst1 a) ((Y.dsubst ψ).tsubst1 a) (RB.at ψ a)) :
    ∃ (A1 : Ty d 0) (B1 : Ty d 1), TySteps S A (.sigma A1 B1) ∧ SemTyAt S l A1 X RA ∧
      (∀ {k : Nat} (ψ : DSub k d) {a1 a2 : Tm k 0}, RA.rel ψ a1 a2 →
        SemTyAt S l ((B1.dsubst ψ).tsubst1 a1) ((Y.dsubst ψ).tsubst1 a2) (RB.at ψ a1)) := by
  have hAv := semTyAt_valid hX
  cases hAT with
  | @sigma _ _ _ _ _ _ _ RA1 RB1 hs1 hs2 hA1 hB1 _ =>
    cases tySteps_det_nf hT hs2 not_tyStep_sigma not_tyStep_sigma
    have eqA : RA1 = RA := semTyAt_unique_mid hA1 hX
    subst eqA
    refine ⟨_, _, hs1, hA1, fun {_} ψ {a1 a2} ha => ?_⟩
    have h0 := hB1 ψ ha
    have eqB := semTyAt_unique_mid h0 (hY ψ (hAv.refl_right ha))
    have hBeq : RB.at ψ a1 = RB.at ψ a2 := by
      have h1 := hB1 ψ (hAv.refl_left ha)
      have h2 := hB1 ψ ha
      have e1 := semTyAt_unique_mid h1 (hY ψ (hAv.refl_left ha))
      have e2 := semTyAt_unique_left h1 h2
      rw [← e1, e2, eqB]
    rw [eqB, ← hBeq] at h0; exact h0
  | _ => kan_contra_r hT not_tyStep_sigma

theorem semTyAt_head_pathP {S : Sig} {l d : Nat} {A T : Ty d 0} {X : Ty (d + 1) 0}
    {x0 x1 : Tm d 0} {R : CubPer d} {RA : CubPer (d + 1)}
    (hAT : SemTyAt S l A T R) (hT : TySteps S T (.pathP X x0 x1))
    (hX : SemTyAt S l X X RA) :
    ∃ (A1 : Ty (d + 1) 0) (u0 u1 : Tm d 0),
      TySteps S A (.pathP A1 u0 u1) ∧ SemTyAt S l A1 X RA ∧
      RA.rel (DSub.single .zero) u0 x0 ∧ RA.rel (DSub.single .one) u1 x1 := by
  have hAv := semTyAt_valid hX
  cases hAT with
  | @pathP _ _ _ _ _ c0 c1 _ _ _ _ RA1 hs1 hs2 hA1 hu0 hx0 hu1 hx1 _ =>
    cases tySteps_det_nf hT hs2 not_tyStep_pathP not_tyStep_pathP
    have eqA : RA1 = RA := semTyAt_unique_mid hA1 hX
    subst eqA
    exact ⟨_, _, _, hs1, hA1, hAv.trans hu0 (hAv.sym hx0), hAv.trans hu1 (hAv.sym hx1)⟩
  | _ => kan_contra_r hT not_tyStep_pathP

theorem semTyAt_head_glue {S : Sig} {l d : Nat} {A T : Ty d 0}
    {φ φT : Cof d} {GT BT : Ty d 0} {e eT : Tm d 0} {R RT RB : CubPer d}
    (hAT : SemTyAt S l A T R)
    (hfT : cofEvalId φT = false)
    (hT : TySteps S T (.glue φT GT eT BT))
    (hφT : ∀ {k : Nat} (ψ : DSub k d), CofSat ψ φT ↔ CofSat ψ φ)
    (hGT : ∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ → SemTyAt S l (GT.dsubst ψ) (GT.dsubst ψ) (RT.res ψ))
    (hBT : SemTyAt S l BT BT RB)
    (heT : ∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ →
      (EquivPer (RT.res ψ) (RB.res ψ)).rel DSub.id (eT.dsubst ψ) (e.dsubst ψ)) :
    ∃ (φ1 : Cof d) (G1 B1 : Ty d 0) (e1 : Tm d 0),
      cofEvalId φ1 = false ∧ TySteps S A (.glue φ1 G1 e1 B1) ∧
      (∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ1 ↔ CofSat ψ φ) ∧
      (∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ → SemTyAt S l (G1.dsubst ψ) (GT.dsubst ψ) (RT.res ψ)) ∧
      SemTyAt S l B1 BT RB ∧
      (∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ →
        (EquivPer (RT.res ψ) (RB.res ψ)).rel DSub.id (e1.dsubst ψ) (e.dsubst ψ)) := by
  have hBv := semTyAt_valid hBT
  cases hAT with
  | @glue _ _ _ _ _ _ _ φa _ _ ea _ _ RTa RBa _ hf1 hf2 hs1 hs2 hφ1 hφ2 hG hB he _ _ _ _ =>
    cases tySteps_det_nf hT hs2 (not_tyStep_glue hfT) (not_tyStep_glue hf2)
    have hφeq : ∀ {k : Nat} (ψ : DSub k d), CofSat ψ φa ↔ CofSat ψ φ := fun ψ =>
      (hφ2 ψ).symm.trans (hφT ψ)
    have eqB : RBa = RB := semTyAt_unique_mid hB hBT
    subst eqB
    refine ⟨_, _, _, _, hf1, hs1, fun ψ => (hφ1 ψ).trans (hφeq ψ), fun ψ hψ => ?_, hB, fun ψ hψ => ?_⟩
    · have h0 := hG ψ ((hφeq ψ).mpr hψ)
      have eqT := semTyAt_unique_mid h0 (hGT ψ hψ)
      rwa [eqT] at h0
    · have hψa := (hφeq ψ).mpr hψ
      have eqT := semTyAt_unique_mid (hG ψ hψa) (hGT ψ hψ)
      have ⟨he1a, heTa⟩ := he ψ hψa
      rw [eqT] at he1a heTa
      have hEv := perValid_equiv (semTyAt_valid (hGT ψ hψ)) (hBv.res_valid ψ)
      exact hEv.trans he1a (hEv.trans (hEv.sym heTa) (heT ψ hψ))
  | _ => kan_contra_r hT (not_tyStep_glue hfT)

/-- Universal `com` dispatch lemma at dimension `k + 1`: handles `r = r'`, `CofSat DSub.id φ1`,
    and the `com_refl`/`com_face` branches of `coh_exp` uniformly for every type former. -/
theorem com_from_reduct {S : Sig} {k : Nat} {RA : CubPer (k + 1)} (hRA : PerValid S RA)
    {A1 A2 : Ty (k + 1) 0} {r r' : Dim k} {φ1 φ2 : Cof k}
    {t1 t2 : Tm (k + 1) 0} {b1 b2 : Tm k 0}
    (hφ : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 ↔ CofSat τ φ2)
    (ht : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
      RA.rel (DSub.lift τ) (t1.dsubst (DSub.lift τ)) (t2.dsubst (DSub.lift τ)))
    (hb : RA.rel (DSub.single r) b1 b2)
    (hbd : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
      RA.rel (DSub.comp τ (DSub.single r)) ((t1.dsubst1 r).dsubst τ) (b1.dsubst τ))
    (hMain : r ≠ r' → ¬ CofSat DSub.id φ1 →
      ∃ w1 w2 : Tm k 0,
        RA.rel (DSub.single r') w1 w2 ∧
        (∀ {m : Nat} (τ : DSub m k), r.subst τ = r'.subst τ →
          RA.rel (DSub.comp τ (DSub.single r')) (b1.dsubst τ) (w1.dsubst τ) ∧
          RA.rel (DSub.comp τ (DSub.single r')) (b2.dsubst τ) (w2.dsubst τ)) ∧
        (∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
          RA.rel (DSub.comp τ (DSub.single r')) ((t1.dsubst1 r').dsubst τ) (w1.dsubst τ) ∧
          RA.rel (DSub.comp τ (DSub.single r')) ((t2.dsubst1 r').dsubst τ) (w2.dsubst τ)) ∧
        (∀ {m : Nat} (τ : DSub m k), r.subst τ ≠ r'.subst τ → ¬ CofSat τ φ1 →
          ∃ u1 u2 : Tm m 0,
            Steps S (.com (A1.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ)
                      (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ)) u1 ∧
            Steps S (.com (A2.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ)
                      (φ2.dsubst τ) (t2.dsubst (DSub.lift τ)) (b2.dsubst τ)) u2 ∧
            RA.rel (DSub.comp τ (DSub.single r')) u1 (w1.dsubst τ) ∧
            RA.rel (DSub.comp τ (DSub.single r')) u2 (w2.dsubst τ))) :
    RA.rel (DSub.single r') (.com A1 r r' φ1 t1 b1) (.com A2 r r' φ2 t2 b2) := by
  by_cases hrr : r = r'
  · subst hrr
    exact hRA.trans (com_refl_eq hRA rfl (hRA.refl_left hb))
      (hRA.trans hb (hRA.sym (com_refl_eq hRA rfl (hRA.refl_right hb))))
  · by_cases hφ0 : CofSat DSub.id φ1
    · have hφ02 := (hφ DSub.id).mp hφ0
      have ht0 : RA.rel DSub.id t1 t2 := by
        simpa only [DSub.lift_id, Tm.dsubst_id] using ht DSub.id hφ0
      have ht_r' : RA.rel (DSub.single r') (t1.dsubst1 r') (t2.dsubst1 r') := by
        simpa only [DSub.comp_id] using hRA.res (DSub.single r') ht0
      have h1 := com_face_eq hRA (A := A1) (r := r) (r' := r') (φ := φ1) (t := t1) (b := b1)
        hφ0 (hRA.refl_left ht_r') (fun τ hrrτ => by
          have hτ : CofSat τ φ1 := by simpa only [DSub.comp_id] using cofSat_mono τ DSub.id φ1 hφ0
          have heq : (t1.dsubst1 r).dsubst τ = (t1.dsubst1 r').dsubst τ := by
            rw [Tm.dsubst1_dsubst, Tm.dsubst1_dsubst, hrrτ]
          have hd : DSub.comp τ (DSub.single r) = DSub.comp τ (DSub.single r') := by
            rw [dsub_comp_single, dsub_comp_single, hrrτ]
          have hb1 := hbd τ hτ
          rw [hd, heq] at hb1
          exact hRA.sym hb1)
      have h2 := com_face_eq hRA (A := A2) (r := r) (r' := r') (φ := φ2) (t := t2) (b := b2)
        hφ02 (hRA.refl_right ht_r') (fun τ hrrτ => by
          have hτ : CofSat τ φ1 := by simpa only [DSub.comp_id] using cofSat_mono τ DSub.id φ1 hφ0
          have heq1 : (t1.dsubst1 r).dsubst τ = (t1.dsubst1 r').dsubst τ := by
            rw [Tm.dsubst1_dsubst, Tm.dsubst1_dsubst, hrrτ]
          have hd : DSub.comp τ (DSub.single r) = DSub.comp τ (DSub.single r') := by
            rw [dsub_comp_single, dsub_comp_single, hrrτ]
          have hb1 := hbd τ hτ
          have hb12 := hRA.res τ hb
          rw [hd] at hb1 hb12
          rw [heq1] at hb1
          exact hRA.trans (hRA.sym hb12) (hRA.trans (hRA.sym hb1) (hRA.res τ ht_r')))
      exact hRA.trans h1 (hRA.trans ht_r' (hRA.sym h2))
    · obtain ⟨w1, w2, hw, hbr, htf, hstep⟩ := hMain hrr hφ0
      refine hRA.coh_exp hw fun τ => ?_
      by_cases hrrτ : r.subst τ = r'.subst τ
      · exact ⟨b1.dsubst τ, b2.dsubst τ,
          Steps.single (Step.com_refl _ _ _ _ _ _ hrrτ),
          Steps.single (Step.com_refl _ _ _ _ _ _ hrrτ),
          (hbr τ hrrτ).1, (hbr τ hrrτ).2⟩
      · by_cases hφτ : CofSat τ φ1
        · have hφτ2 := (hφ τ).mp hφτ
          have hs1 : Steps S ((Tm.com A1 r r' φ1 t1 b1).dsubst τ) ((t1.dsubst1 r').dsubst τ) := by
            simp only [Tm.dsubst, Tm.dsubst1_dsubst]
            exact Steps.single (Step.com_face _ _ _ _ _ _ hrrτ ((cofEvalId_dsubst_iff τ φ1).mpr hφτ))
          have hs2 : Steps S ((Tm.com A2 r r' φ2 t2 b2).dsubst τ) ((t2.dsubst1 r').dsubst τ) := by
            simp only [Tm.dsubst, Tm.dsubst1_dsubst]
            exact Steps.single (Step.com_face _ _ _ _ _ _ hrrτ ((cofEvalId_dsubst_iff τ φ2).mpr hφτ2))
          exact ⟨(t1.dsubst1 r').dsubst τ, (t2.dsubst1 r').dsubst τ, hs1, hs2,
            (htf τ hφτ).1, (htf τ hφτ).2⟩
        · exact hstep τ hrrτ hφτ

/-- `Empty` is trivially `KanTy` (ex falso from the base cap). -/
theorem kanTy_empty {S : Sig} {l d : Nat} {T1 T2 : Ty d 0} :
    KanTy S l T1 T2 EmptyPer :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb _ => False.elim hb

/-- `Unit` is `KanTy`. -/
theorem kanTy_unit {S : Sig} {l d : Nat} {T1 T2 : Ty d 0}
    (h : ∀ {k : Nat} (ψ : DSub k d), TySteps S (T1.dsubst ψ) .unit ∧ TySteps S (T2.dsubst ψ) .unit) :
    KanTy S l T1 T2 (UnitPer S) := by
  intro k σ A1 A2 hA1 hA2 r r' φ1 φ2 t1 t2 b1 b2 hφ ht hb hbd
  refine com_from_reduct (RA := UnitPer S (d := k + 1)) (perValid_unit (d := k + 1)) hφ
    (fun τ hτ => ht τ hτ) hb (fun τ hτ => hbd τ hτ) fun _ _ => ?_
  refine ⟨.tt, .tt, fun _ => ⟨.refl, .refl⟩,
    fun τ _ => ⟨fun ρ => ⟨by simpa only [Tm.dsubst_comp] using (hb (DSub.comp ρ τ)).1, .refl⟩,
                fun ρ => ⟨by simpa only [Tm.dsubst_comp] using (hb (DSub.comp ρ τ)).2, .refl⟩⟩,
    fun τ hτ => ?_, fun τ hrrτ hφτ => ?_⟩
  · refine ⟨fun ρ => ⟨?_, .refl⟩, fun ρ => ⟨?_, .refl⟩⟩
    · have h0 := (ht τ hτ (DSub.comp ρ (DSub.single (r'.subst τ)))).1
      rw [Tm.dsubst_comp, ← DSub.comp_assoc, dsub_single_comp_lift] at h0
      simpa only [Tm.dsubst1_dsubst, Tm.dsubst1, Tm.dsubst_comp] using h0
    · have h0 := (ht τ hτ (DSub.comp ρ (DSub.single (r'.subst τ)))).2
      rw [Tm.dsubst_comp, ← DSub.comp_assoc, dsub_single_comp_lift] at h0
      simpa only [Tm.dsubst1_dsubst, Tm.dsubst1, Tm.dsubst_comp] using h0
  · have hφτ2 : ¬ CofSat τ φ2 := fun hc => hφτ ((hφ τ).mpr hc)
    have hf1 := (cofEvalId_dsubst_false_iff τ φ1).mpr hφτ
    have hf2 := (cofEvalId_dsubst_false_iff τ φ2).mpr hφτ2
    exact ⟨.tt, .tt,
      (steps_com_ty hrrτ hf1 (semTyAt_head_unit hA1 (h σ).1 (DSub.lift τ))).trans
        (Steps.single (Step.com_unit _ _ _ _ _ hrrτ hf1)),
      (steps_com_ty hrrτ hf2 (semTyAt_head_unit hA2 (h σ).2 (DSub.lift τ))).trans
        (Steps.single (Step.com_unit _ _ _ _ _ hrrτ hf2)),
      fun _ => ⟨.refl, .refl⟩, fun _ => ⟨.refl, .refl⟩⟩

/-- `Bool` is `KanTy`. -/
theorem kanTy_bool {S : Sig} {l d : Nat} {T1 T2 : Ty d 0}
    (h : ∀ {k : Nat} (ψ : DSub k d), TySteps S (T1.dsubst ψ) .bool ∧ TySteps S (T2.dsubst ψ) .bool) :
    KanTy S l T1 T2 (BoolPer S) := by
  intro k σ A1 A2 hA1 hA2 r r' φ1 φ2 t1 t2 b1 b2 hφ ht hb hbd
  refine com_from_reduct (RA := BoolPer S (d := k + 1)) (perValid_bool (d := k + 1)) hφ
    (fun τ hτ => ht τ hτ) hb (fun τ hτ => hbd τ hτ) fun _ _ => ?_
  rcases hb with hbt | hbf
  · refine ⟨.true, .true, Or.inl fun _ => ⟨.refl, .refl⟩,
      fun τ _ => ⟨Or.inl fun ρ => ⟨by simpa only [Tm.dsubst_comp] using (hbt (DSub.comp ρ τ)).1, .refl⟩,
                  Or.inl fun ρ => ⟨by simpa only [Tm.dsubst_comp] using (hbt (DSub.comp ρ τ)).2, .refl⟩⟩,
      fun τ hτ => ?_, fun τ hrrτ hφτ => ?_⟩
    · rcases ht τ hτ with htt | htf
      · refine ⟨Or.inl fun ρ => ⟨?_, .refl⟩, Or.inl fun ρ => ⟨?_, .refl⟩⟩
        · have h0 := (htt (DSub.comp ρ (DSub.single (r'.subst τ)))).1
          rw [Tm.dsubst_comp, ← DSub.comp_assoc, dsub_single_comp_lift] at h0
          simpa only [Tm.dsubst1_dsubst, Tm.dsubst1, Tm.dsubst_comp] using h0
        · have h0 := (htt (DSub.comp ρ (DSub.single (r'.subst τ)))).2
          rw [Tm.dsubst_comp, ← DSub.comp_assoc, dsub_single_comp_lift] at h0
          simpa only [Tm.dsubst1_dsubst, Tm.dsubst1, Tm.dsubst_comp] using h0
      · exfalso
        have hs1 := (htf (DSub.single (r.subst τ))).1
        rw [← Tm.dsubst1, ← Tm.dsubst1_dsubst] at hs1
        have hs2 := (hbt τ).1
        rcases hbd τ hτ with hdt | hdf
        · have h3 := (hdt DSub.id).1; rw [Tm.dsubst_id] at h3
          cases steps_det_nf hs1 h3 not_step_false not_step_true
        · have h3 := (hdf DSub.id).2; rw [Tm.dsubst_id] at h3
          cases steps_det_nf hs2 h3 not_step_true not_step_false
    · have hφτ2 : ¬ CofSat τ φ2 := fun hc => hφτ ((hφ τ).mpr hc)
      have hf1 := (cofEvalId_dsubst_false_iff τ φ1).mpr hφτ
      have hf2 := (cofEvalId_dsubst_false_iff τ φ2).mpr hφτ2
      exact ⟨.true, .true,
        ((steps_com_ty hrrτ hf1 (semTyAt_head_bool hA1 (h σ).1 (DSub.lift τ))).trans (steps_com_bool hrrτ hf1 (hbt τ).1)).trans
          (Steps.single (Step.com_bool_true _ _ _ _ hrrτ hf1)),
        ((steps_com_ty hrrτ hf2 (semTyAt_head_bool hA2 (h σ).2 (DSub.lift τ))).trans (steps_com_bool hrrτ hf2 (hbt τ).2)).trans
          (Steps.single (Step.com_bool_true _ _ _ _ hrrτ hf2)),
        Or.inl fun _ => ⟨.refl, .refl⟩, Or.inl fun _ => ⟨.refl, .refl⟩⟩
  · refine ⟨.false, .false, Or.inr fun _ => ⟨.refl, .refl⟩,
      fun τ _ => ⟨Or.inr fun ρ => ⟨by simpa only [Tm.dsubst_comp] using (hbf (DSub.comp ρ τ)).1, .refl⟩,
                  Or.inr fun ρ => ⟨by simpa only [Tm.dsubst_comp] using (hbf (DSub.comp ρ τ)).2, .refl⟩⟩,
      fun τ hτ => ?_, fun τ hrrτ hφτ => ?_⟩
    · rcases ht τ hτ with htt | htf
      · exfalso
        have hs1 := (htt (DSub.single (r.subst τ))).1
        rw [← Tm.dsubst1, ← Tm.dsubst1_dsubst] at hs1
        have hs2 := (hbf τ).1
        rcases hbd τ hτ with hdt | hdf
        · have h3 := (hdt DSub.id).2; rw [Tm.dsubst_id] at h3
          cases steps_det_nf hs2 h3 not_step_false not_step_true
        · have h3 := (hdf DSub.id).1; rw [Tm.dsubst_id] at h3
          cases steps_det_nf hs1 h3 not_step_true not_step_false
      · refine ⟨Or.inr fun ρ => ⟨?_, .refl⟩, Or.inr fun ρ => ⟨?_, .refl⟩⟩
        · have h0 := (htf (DSub.comp ρ (DSub.single (r'.subst τ)))).1
          rw [Tm.dsubst_comp, ← DSub.comp_assoc, dsub_single_comp_lift] at h0
          simpa only [Tm.dsubst1_dsubst, Tm.dsubst1, Tm.dsubst_comp] using h0
        · have h0 := (htf (DSub.comp ρ (DSub.single (r'.subst τ)))).2
          rw [Tm.dsubst_comp, ← DSub.comp_assoc, dsub_single_comp_lift] at h0
          simpa only [Tm.dsubst1_dsubst, Tm.dsubst1, Tm.dsubst_comp] using h0
    · have hφτ2 : ¬ CofSat τ φ2 := fun hc => hφτ ((hφ τ).mpr hc)
      have hf1 := (cofEvalId_dsubst_false_iff τ φ1).mpr hφτ
      have hf2 := (cofEvalId_dsubst_false_iff τ φ2).mpr hφτ2
      exact ⟨.false, .false,
        ((steps_com_ty hrrτ hf1 (semTyAt_head_bool hA1 (h σ).1 (DSub.lift τ))).trans (steps_com_bool hrrτ hf1 (hbf τ).1)).trans
          (Steps.single (Step.com_bool_false _ _ _ _ hrrτ hf1)),
        ((steps_com_ty hrrτ hf2 (semTyAt_head_bool hA2 (h σ).2 (DSub.lift τ))).trans (steps_com_bool hrrτ hf2 (hbf τ).2)).trans
          (Steps.single (Step.com_bool_false _ _ _ _ hrrτ hf2)),
        Or.inr fun _ => ⟨.refl, .refl⟩, Or.inr fun _ => ⟨.refl, .refl⟩⟩

/-- Every two elements of `NatPerN S n` are equal in `NatPerN S n` (the equivalence class of numeral `n`). -/
theorem natPerN_irrel {S : Sig} : ∀ {n d1 d2 k : Nat} {ψ1 : DSub k d1} {ψ2 : DSub k d2}
    {a1 a2 b1 b2 : Tm k 0},
    (NatPerN S n).rel ψ1 a1 a2 → (NatPerN S n).rel ψ2 b1 b2 →
    (NatPerN S n).rel ψ1 a1 b1
  | 0, _, _, _, _, _, _, _, _, _, ha, hb => fun τ => ⟨(ha τ).1, (hb τ).1⟩
  | n + 1, _, _, _, _, _, _, _, _, _, ha, hb => fun τ => by
    obtain ⟨v1, _, hs1, _, hv⟩ := ha τ
    obtain ⟨w1, _, hs2, _, hw⟩ := hb τ
    exact ⟨v1, w1, hs1, hs2, natPerN_irrel hv hw⟩

/-- Predecessor `natRec .nat .zero (.var 1) t` maps `NatPerN S (n + 1)` into `NatPerN S n`. -/
theorem natPred_ok {S : Sig} {n d k : Nat} {ψ : DSub k d} {t1 t2 : Tm k 0}
    (ht : (NatPerN S (n + 1)).rel ψ t1 t2) :
    (NatPerN S n).rel ψ (.natRec .nat .zero (.var 1) t1) (.natRec .nat .zero (.var 1) t2) := by
  cases n with
  | zero =>
    intro m τ
    obtain ⟨v1, v2, hs1, hs2, hv⟩ := ht τ
    have ⟨hz1, hz2⟩ := hv DSub.id; rw [Tm.dsubst_id] at hz1 hz2
    exact ⟨((steps_natRec hs1).trans (Steps.single (Step.natRec_succ _ _ _ _))).trans hz1,
           ((steps_natRec hs2).trans (Steps.single (Step.natRec_succ _ _ _ _))).trans hz2⟩
  | succ n' =>
    intro m τ
    obtain ⟨v1, v2, hs1, hs2, hv⟩ := ht τ
    obtain ⟨w1, w2, hsw1, hsw2, hw⟩ := hv DSub.id; rw [Tm.dsubst_id] at hsw1 hsw2
    exact ⟨w1, w2,
      ((steps_natRec hs1).trans (Steps.single (Step.natRec_succ _ _ _ _))).trans hsw1,
      ((steps_natRec hs2).trans (Steps.single (Step.natRec_succ _ _ _ _))).trans hsw2, hw⟩

/-- `NatPerN S n` is independent of the ambient dimension index. -/
private theorem natPerN_cast {S : Sig} {n d1 d2 k : Nat} {ψ1 : DSub k d1} {ψ2 : DSub k d2}
    {a b : Tm k 0} (h : (NatPerN S n).rel ψ1 a b) : (NatPerN S n).rel ψ2 a b := by
  cases n <;> exact h

/-- Stratified `com` preservation for `NatPerN S n`, by induction on `n : Nat`. -/
private theorem kanClosed_natPerN {S : Sig} :
    ∀ (n : Nat) {k : Nat} {A1 A2 : Ty (k + 1) 0},
      (∀ {m : Nat} (ψ : DSub m (k + 1)), TySteps S (A1.dsubst ψ) .nat ∧ TySteps S (A2.dsubst ψ) .nat) →
      ∀ (r r' : Dim k) (φ1 φ2 : Cof k) (t1 t2 : Tm (k + 1) 0) (b1 b2 : Tm k 0),
        (∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 ↔ CofSat τ φ2) →
        (∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
          (NatPer S (d := k + 1)).rel (DSub.lift τ) (t1.dsubst (DSub.lift τ)) (t2.dsubst (DSub.lift τ))) →
        (NatPerN S n (d := k + 1)).rel (DSub.single r) b1 b2 →
        (∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
          (NatPer S (d := k + 1)).rel (DSub.comp τ (DSub.single r)) ((t1.dsubst1 r).dsubst τ) (b1.dsubst τ)) →
        (NatPerN S n (d := k + 1)).rel (DSub.single r') (.com A1 r r' φ1 t1 b1) (.com A2 r r' φ2 t2 b2) := by
  intro n
  induction n with
  | zero =>
    intro k A1 A2 h r r' φ1 φ2 t1 t2 b1 b2 hφ ht hb hbd
    have hV0 : PerValid S (NatPerN S 0 (d := k + 1)) := perValid_natPerN 0
    have ht0 : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
        (NatPerN S 0 (d := k + 1)).rel (DSub.lift τ) (t1.dsubst (DSub.lift τ)) (t2.dsubst (DSub.lift τ)) := by
      intro m τ hτ
      obtain ⟨nt, hnt⟩ := ht τ hτ
      obtain ⟨nbd, hnbd⟩ := hbd τ hτ
      have hnt_r := (perValid_natPerN nt).res (DSub.single (r.subst τ)) hnt
      rw [← Tm.dsubst1, ← Tm.dsubst1_dsubst] at hnt_r
      have h1 : nt = nbd := natPerN_det_left hnt_r hnbd
      have hbτ : (NatPerN S 0 (d := k + 1)).rel (DSub.comp τ (DSub.single r)) (b1.dsubst τ) (b1.dsubst τ) :=
        fun {_} η => by
          have h0 := (hb (DSub.comp η τ)).1
          rw [← Tm.dsubst_comp] at h0
          exact ⟨h0, h0⟩
      have h2 : nbd = 0 :=
        @natPerN_det_right S nbd 0 (k + 1) (k + 1) m
          (DSub.comp τ (DSub.single r)) (DSub.comp τ (DSub.single r)) _ _ _ hnbd hbτ
      subst h1; subst h2; exact fun {_} η => hnt η
    have hbd0 : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
        (NatPerN S 0 (d := k + 1)).rel (DSub.comp τ (DSub.single r)) ((t1.dsubst1 r).dsubst τ) (b1.dsubst τ) := by
      intro m τ hτ
      obtain ⟨nbd, hnbd⟩ := hbd τ hτ
      have hbτ : (NatPerN S 0 (d := k + 1)).rel (DSub.comp τ (DSub.single r)) (b1.dsubst τ) (b1.dsubst τ) :=
        fun {_} η => by
          have h0 := (hb (DSub.comp η τ)).1
          rw [← Tm.dsubst_comp] at h0
          exact ⟨h0, h0⟩
      have h2 : nbd = 0 :=
        @natPerN_det_right S nbd 0 (k + 1) (k + 1) m
          (DSub.comp τ (DSub.single r)) (DSub.comp τ (DSub.single r)) _ _ _ hnbd hbτ
      subst h2; exact fun {_} η => hnbd η
    have hres : (NatPerN S 0 (d := k + 1)).rel (DSub.single r')
        (.com A1 r r' φ1 t1 b1) (.com A2 r r' φ2 t2 b2) := by
      refine com_from_reduct (RA := NatPerN S 0 (d := k + 1)) hV0 hφ ht0 hb hbd0 fun _ _ => ?_
      refine ⟨.zero, .zero, fun _ => ⟨.refl, .refl⟩,
        fun τ _ => ⟨fun ρ => ⟨by simpa only [Tm.dsubst_comp] using (hb (DSub.comp ρ τ)).1, .refl⟩,
                    fun ρ => ⟨by simpa only [Tm.dsubst_comp] using (hb (DSub.comp ρ τ)).2, .refl⟩⟩,
        fun τ hτ => ?_, fun τ hrrτ hφτ => ?_⟩
      · refine ⟨fun ρ => ⟨?_, .refl⟩, fun ρ => ⟨?_, .refl⟩⟩
        · have h0 := (ht0 τ hτ (DSub.comp ρ (DSub.single (r'.subst τ)))).1
          rw [Tm.dsubst_comp, ← DSub.comp_assoc, dsub_single_comp_lift] at h0
          simpa only [Tm.dsubst1_dsubst, Tm.dsubst1, Tm.dsubst_comp] using h0
        · have h0 := (ht0 τ hτ (DSub.comp ρ (DSub.single (r'.subst τ)))).2
          rw [Tm.dsubst_comp, ← DSub.comp_assoc, dsub_single_comp_lift] at h0
          simpa only [Tm.dsubst1_dsubst, Tm.dsubst1, Tm.dsubst_comp] using h0
      · have hφτ2 : ¬ CofSat τ φ2 := fun hc => hφτ ((hφ τ).mpr hc)
        have hf1 := (cofEvalId_dsubst_false_iff τ φ1).mpr hφτ
        have hf2 := (cofEvalId_dsubst_false_iff τ φ2).mpr hφτ2
        have ⟨ht1, ht2⟩ := h (DSub.lift τ)
        exact ⟨.zero, .zero,
          ((steps_com_ty hrrτ hf1 ht1).trans (steps_com_nat hrrτ hf1 (hb τ).1)).trans
            (Steps.single (Step.com_nat_zero _ _ _ _ hrrτ hf1)),
          ((steps_com_ty hrrτ hf2 ht2).trans (steps_com_nat hrrτ hf2 (hb τ).2)).trans
            (Steps.single (Step.com_nat_zero _ _ _ _ hrrτ hf2)),
          fun _ => ⟨.refl, .refl⟩, fun _ => ⟨.refl, .refl⟩⟩
    exact fun {_} η => hres η
  | succ n ih =>
    intro k A1 A2 h r r' φ1 φ2 t1 t2 b1 b2 hφ ht hb hbd
    have hVs : PerValid S (NatPerN S (n + 1) (d := k + 1)) := perValid_natPerN (n + 1)
    have hts : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
        (NatPerN S (n + 1) (d := k + 1)).rel (DSub.lift τ) (t1.dsubst (DSub.lift τ)) (t2.dsubst (DSub.lift τ)) := by
      intro m τ hτ
      obtain ⟨nt, hnt⟩ := ht τ hτ
      obtain ⟨nbd, hnbd⟩ := hbd τ hτ
      have hnt_r := (perValid_natPerN nt).res (DSub.single (r.subst τ)) hnt
      rw [← Tm.dsubst1, ← Tm.dsubst1_dsubst] at hnt_r
      have h1 : nt = nbd := natPerN_det_left hnt_r hnbd
      have hbτ : (NatPerN S (n + 1) (d := k + 1)).rel (DSub.comp τ (DSub.single r)) (b1.dsubst τ) (b1.dsubst τ) :=
        fun {_} η => by
          have ⟨v1, _, hs1, _, hv⟩ := hb (DSub.comp η τ)
          rw [← Tm.dsubst_comp] at hs1
          exact ⟨v1, v1, hs1, hs1, (perValid_natPerN n).refl_left hv⟩
      have h2 : nbd = n + 1 :=
        @natPerN_det_right S nbd (n + 1) (k + 1) (k + 1) m
          (DSub.comp τ (DSub.single r)) (DSub.comp τ (DSub.single r)) _ _ _ hnbd hbτ
      subst h1; subst h2; exact fun {_} η => hnt η
    intro m τ
    by_cases hrrτ : r.subst τ = r'.subst τ
    · obtain ⟨v1, v2, hs1, hs2, hv⟩ := hb τ
      exact ⟨v1, v2,
        Steps.head (Step.com_refl _ _ _ _ _ _ hrrτ) hs1,
        Steps.head (Step.com_refl _ _ _ _ _ _ hrrτ) hs2, hv⟩
    · by_cases hφτ : CofSat τ φ1
      · have hφτ2 := (hφ τ).mp hφτ
        obtain ⟨v1, v2, hs1, hs2, hv⟩ := hts τ hφτ (DSub.single (r'.subst τ))
        exact ⟨v1, v2,
          Steps.head (Step.com_face _ _ _ _ _ _ hrrτ ((cofEvalId_dsubst_iff τ φ1).mpr hφτ)) hs1,
          Steps.head (Step.com_face _ _ _ _ _ _ hrrτ ((cofEvalId_dsubst_iff τ φ2).mpr hφτ2)) hs2, hv⟩
      · have hφτ2 : ¬ CofSat τ φ2 := fun hc => hφτ ((hφ τ).mpr hc)
        have hf1 := (cofEvalId_dsubst_false_iff τ φ1).mpr hφτ
        have hf2 := (cofEvalId_dsubst_false_iff τ φ2).mpr hφτ2
        have ⟨ht1, ht2⟩ := h (DSub.lift τ)
        obtain ⟨v1, v2, hsb1, hsb2, hv⟩ := hb τ
        have hstep1 : Steps S ((Tm.com A1 r r' φ1 t1 b1).dsubst τ)
            (.succ (.com .nat (r.subst τ) (r'.subst τ) (φ1.dsubst τ)
              (.natRec .nat .zero (.var 1) (t1.dsubst (DSub.lift τ))) v1)) :=
          ((steps_com_ty hrrτ hf1 ht1).trans (steps_com_nat hrrτ hf1 hsb1)).trans
            (Steps.single (Step.com_nat_succ _ _ _ _ _ hrrτ hf1))
        have hstep2 : Steps S ((Tm.com A2 r r' φ2 t2 b2).dsubst τ)
            (.succ (.com .nat (r.subst τ) (r'.subst τ) (φ2.dsubst τ)
              (.natRec .nat .zero (.var 1) (t2.dsubst (DSub.lift τ))) v2)) :=
          ((steps_com_ty hrrτ hf2 ht2).trans (steps_com_nat hrrτ hf2 hsb2)).trans
            (Steps.single (Step.com_nat_succ _ _ _ _ _ hrrτ hf2))
        refine ⟨_, _, hstep1, hstep2, ?_⟩
        refine natPerN_cast (ih (k := m) (A1 := .nat) (A2 := .nat) (fun _ => ⟨.refl, .refl⟩)
          (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (φ2.dsubst τ)
          (.natRec .nat .zero (.var 1) (t1.dsubst (DSub.lift τ)))
          (.natRec .nat .zero (.var 1) (t2.dsubst (DSub.lift τ)))
          v1 v2
          (fun ρ => by rw [cofSat_dsubst, cofSat_dsubst]; exact hφ (DSub.comp ρ τ))
          ?_ (natPerN_cast hv) ?_)
        · intro p ρ hρ
          rw [cofSat_dsubst] at hρ
          have h0 : (NatPerN S (n + 1) (d := k + 1)).rel (DSub.lift (DSub.comp ρ τ))
              (t1.dsubst (DSub.lift (DSub.comp ρ τ))) (t2.dsubst (DSub.lift (DSub.comp ρ τ))) :=
            hts (DSub.comp ρ τ) hρ
          rw [← DSub.lift_comp, ← Tm.dsubst_comp, ← Tm.dsubst_comp] at h0
          have hp1 : (NatPerN S n (d := k + 1)).rel (DSub.comp (DSub.lift ρ) (DSub.lift τ)) _ _ :=
            @natPred_ok S n (k + 1) (p + 1) (DSub.comp (DSub.lift ρ) (DSub.lift τ)) _ _ h0
          have hp : (NatPerN S n (d := m + 1)).rel (DSub.lift ρ) _ _ :=
            @natPerN_cast S n (k + 1) (m + 1) (p + 1) (DSub.comp (DSub.lift ρ) (DSub.lift τ)) (DSub.lift ρ) _ _ hp1
          exact ⟨n, by simpa only [Tm.dsubst, Ty.dsubst] using hp⟩
        · intro p ρ hρ
          rw [cofSat_dsubst] at hρ
          have h0 : (NatPerN S (n + 1) (d := k + 1)).rel (DSub.lift (DSub.comp ρ τ))
              (t1.dsubst (DSub.lift (DSub.comp ρ τ))) (t2.dsubst (DSub.lift (DSub.comp ρ τ))) :=
            hts (DSub.comp ρ τ) hρ
          rw [← DSub.lift_comp, ← Tm.dsubst_comp, ← Tm.dsubst_comp] at h0
          have hp1 : (NatPerN S n (d := k + 1)).rel (DSub.comp (DSub.lift ρ) (DSub.lift τ)) _ _ :=
            @natPred_ok S n (k + 1) (p + 1) (DSub.comp (DSub.lift ρ) (DSub.lift τ)) _ _ h0
          have hp0 : (NatPerN S n (d := m + 1)).rel (DSub.lift ρ)
              ((Tm.natRec .nat .zero (.var 1) (t1.dsubst (DSub.lift τ))).dsubst (DSub.lift ρ))
              ((Tm.natRec .nat .zero (.var 1) (t2.dsubst (DSub.lift τ))).dsubst (DSub.lift ρ)) := by
            simpa only [Tm.dsubst, Ty.dsubst] using
              @natPerN_cast S n (k + 1) (m + 1) (p + 1) (DSub.comp (DSub.lift ρ) (DSub.lift τ)) (DSub.lift ρ) _ _ hp1
          have hp : (NatPerN S n (d := m + 1)).rel
              (DSub.comp (DSub.single ((r.subst τ).subst ρ)) (DSub.lift ρ)) _ _ :=
            (perValid_natPerN n).res (DSub.single ((r.subst τ).subst ρ)) hp0
          rw [← Tm.dsubst1, ← Tm.dsubst1_dsubst] at hp
          have hvr : (NatPerN S n (d := m)).rel (DSub.comp ρ DSub.id) (v1.dsubst ρ) (v2.dsubst ρ) :=
            (perValid_natPerN n).res ρ hv
          have hirr : (NatPerN S n (d := m + 1)).rel
              (DSub.comp (DSub.single ((r.subst τ).subst ρ)) (DSub.lift ρ)) _ _ :=
            @natPerN_irrel S n (m + 1) m p
              (DSub.comp (DSub.single ((r.subst τ).subst ρ)) (DSub.lift ρ)) (DSub.comp ρ DSub.id) _ _ _ _ hp hvr
          exact ⟨n, @natPerN_cast S n (m + 1) (m + 1) p _ (DSub.comp ρ (DSub.single (r.subst τ))) _ _ hirr⟩

/-- `Nat` is `KanTy`. -/
theorem kanTy_nat {S : Sig} {l d : Nat} {T1 T2 : Ty d 0}
    (h : ∀ {k : Nat} (ψ : DSub k d), TySteps S (T1.dsubst ψ) .nat ∧ TySteps S (T2.dsubst ψ) .nat) :
    KanTy S l T1 T2 (NatPer S) := by
  intro k σ A1 A2 hA1 hA2 r r' φ1 φ2 t1 t2 b1 b2 hφ ht ⟨n, hbn⟩ hbd
  have hres := kanClosed_natPerN n
    (fun ψ => ⟨semTyAt_head_nat hA1 (h σ).1 ψ, semTyAt_head_nat hA2 (h σ).2 ψ⟩)
    r r' φ1 φ2 t1 t2 b1 b2 hφ
    (fun τ hτ => by obtain ⟨m, hm⟩ := ht τ hτ; exact ⟨m, natPerN_cast hm⟩)
    (natPerN_cast hbn)
    (fun τ hτ => by obtain ⟨m, hm⟩ := hbd τ hτ; exact ⟨m, natPerN_cast hm⟩)
  exact ⟨n, natPerN_cast hres⟩

/-- `Sum` is `KanTy` given `KanTy` on both summands. -/
theorem kanTy_sum {S : Sig} {l d : Nat} {T1 T2 A10 B10 A20 B20 : Ty d 0} {RA RB : CubPer d}
    (hA0 : SemTyAt S l A10 A20 RA) (hKanA0 : KanTy S l A10 A20 RA)
    (hB0 : SemTyAt S l B10 B20 RB) (hKanB0 : KanTy S l B10 B20 RB)
    (hBr : ∀ {k : Nat} (ψ : DSub k d), ∃ X1 Y1 X2 Y2,
      TySteps S (T1.dsubst ψ) (.sum X1 Y1) ∧ TySteps S (T2.dsubst ψ) (.sum X2 Y2) ∧
      SemTyAt S l X1 (A10.dsubst ψ) (RA.res ψ) ∧ SemTyAt S l Y1 (B10.dsubst ψ) (RB.res ψ) ∧
      SemTyAt S l X2 (A20.dsubst ψ) (RA.res ψ) ∧ SemTyAt S l Y2 (B20.dsubst ψ) (RB.res ψ)) :
    KanTy S l T1 T2 (SumPer S RA RB) := by
  intro k σ A1 A2 hA1 hA2 r r' φ1 φ2 t1 t2 b1 b2 hφ ht hb hbd
  obtain ⟨X10, Y10, X20, Y20, hT10, hT20, hX10, hY10, hX20, hY20⟩ := hBr σ
  have hAv0 : PerValid S (RA.res σ) := semTyAt_valid hX10
  have hBv0 : PerValid S (RB.res σ) := semTyAt_valid hY10
  have hSumV0 := perValid_sum hAv0 hBv0
  rw [sumPer_res] at hA1 hA2
  obtain ⟨P1, Q1, hP1s, hP1X, hQ1Y⟩ :=
    semTyAt_head_sum hA1 hT10 (semTyAt_refl_left hX10) (semTyAt_refl_left hY10)
  obtain ⟨P2, Q2, hP2s, hP2X, hQ2Y⟩ :=
    semTyAt_head_sum hA2 hT20 (semTyAt_refl_left hX20) (semTyAt_refl_left hY20)
  have hP1A : SemTyAt S l P1 (A10.dsubst σ) (RA.res σ) := semTyAt_trans hP1X hX10
  have hQ1B : SemTyAt S l Q1 (B10.dsubst σ) (RB.res σ) := semTyAt_trans hQ1Y hY10
  have hP2A : SemTyAt S l P2 (A20.dsubst σ) (RA.res σ) := semTyAt_trans hP2X hX20
  have hQ2B : SemTyAt S l Q2 (B20.dsubst σ) (RB.res σ) := semTyAt_trans hQ2Y hY20
  -- Helper: extract left/right payloads via `sumRec`
  have hExtractL : ∀ {m : Nat} {ρ : DSub (m + 1) (k + 1)} {C1 C2 : Ty (m + 1) 0} {u1 u2 a1 a2 : Tm (m + 1) 0},
      (RA.res σ).rel ρ a1 a2 →
      (∀ {p : Nat} (η : DSub p (m + 1)), ∃ v1 v2,
        Steps S (u1.dsubst η) (.inl v1) ∧ Steps S (u2.dsubst η) (.inl v2) ∧
        (RA.res σ).rel (DSub.comp η ρ) v1 (a1.dsubst η) ∧
        (RA.res σ).rel (DSub.comp η ρ) v2 (a2.dsubst η)) →
      (RA.res σ).rel ρ (.sumRec C1.tshift (.var 0) .abort u1) (.sumRec C2.tshift (.var 0) .abort u2) ∧
      (RA.res σ).rel ρ (.sumRec C1.tshift (.var 0) .abort u1) a1 := by
    intro m ρ C1 C2 u1 u2 a1 a2 ha hu
    refine ⟨hAv0.coh_exp ha fun η => ?_, hAv0.coh_exp_left (hAv0.refl_left ha) fun η => ?_⟩
    · obtain ⟨v1, v2, hs1, hs2, hv1, hv2⟩ := hu η
      exact ⟨v1, v2,
        (steps_sumRec hs1).trans (Steps.single (Step.sumRec_inl _ _ _ _)),
        (steps_sumRec hs2).trans (Steps.single (Step.sumRec_inl _ _ _ _)), hv1, hv2⟩
    · obtain ⟨v1, _, hs1, _, hv1, _⟩ := hu η
      exact ⟨v1, (steps_sumRec hs1).trans (Steps.single (Step.sumRec_inl _ _ _ _)), hv1⟩
  have hExtractR : ∀ {m : Nat} {ρ : DSub (m + 1) (k + 1)} {C1 C2 : Ty (m + 1) 0} {u1 u2 b1' b2' : Tm (m + 1) 0},
      (RB.res σ).rel ρ b1' b2' →
      (∀ {p : Nat} (η : DSub p (m + 1)), ∃ v1 v2,
        Steps S (u1.dsubst η) (.inr v1) ∧ Steps S (u2.dsubst η) (.inr v2) ∧
        (RB.res σ).rel (DSub.comp η ρ) v1 (b1'.dsubst η) ∧
        (RB.res σ).rel (DSub.comp η ρ) v2 (b2'.dsubst η)) →
      (RB.res σ).rel ρ (.sumRec C1.tshift .abort (.var 0) u1) (.sumRec C2.tshift .abort (.var 0) u2) ∧
      (RB.res σ).rel ρ (.sumRec C1.tshift .abort (.var 0) u1) b1' := by
    intro m ρ C1 C2 u1 u2 b1' b2' hb' hu
    refine ⟨hBv0.coh_exp hb' fun η => ?_, hBv0.coh_exp_left (hBv0.refl_left hb') fun η => ?_⟩
    · obtain ⟨v1, v2, hs1, hs2, hv1, hv2⟩ := hu η
      exact ⟨v1, v2,
        (steps_sumRec hs1).trans (Steps.single (Step.sumRec_inr _ _ _ _)),
        (steps_sumRec hs2).trans (Steps.single (Step.sumRec_inr _ _ _ _)), hv1, hv2⟩
    · obtain ⟨v1, _, hs1, _, hv1, _⟩ := hu η
      exact ⟨v1, (steps_sumRec hs1).trans (Steps.single (Step.sumRec_inr _ _ _ _)), hv1⟩
  have hInlOk : ∀ {m : Nat} {ρ : DSub m (k + 1)} {x1 x2 : Tm m 0},
      (RA.res σ).rel ρ x1 x2 → (SumPer S (RA.res σ) (RB.res σ)).rel ρ (.inl x1) (.inl x2) :=
    fun hx => Or.inl ⟨_, _, hx, fun η => ⟨_, _, .refl, .refl, hAv0.res η (hAv0.refl_left hx), hAv0.res η (hAv0.refl_right hx)⟩⟩
  have hInrOk : ∀ {m : Nat} {ρ : DSub m (k + 1)} {x1 x2 : Tm m 0},
      (RB.res σ).rel ρ x1 x2 → (SumPer S (RA.res σ) (RB.res σ)).rel ρ (.inr x1) (.inr x2) :=
    fun hx => Or.inr ⟨_, _, hx, fun η => ⟨_, _, .refl, .refl, hBv0.res η (hBv0.refl_left hx), hBv0.res η (hBv0.refl_right hx)⟩⟩
  have ht' : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
      (SumPer S (RA.res σ) (RB.res σ)).rel (DSub.lift τ) (t1.dsubst (DSub.lift τ)) (t2.dsubst (DSub.lift τ)) :=
    fun τ hτ => by rw [← sumPer_res]; exact ht τ hτ
  have hb' : (SumPer S (RA.res σ) (RB.res σ)).rel (DSub.single r) b1 b2 := by rw [← sumPer_res]; exact hb
  have hbd' : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
      (SumPer S (RA.res σ) (RB.res σ)).rel (DSub.comp τ (DSub.single r)) ((t1.dsubst1 r).dsubst τ) (b1.dsubst τ) :=
    fun τ hτ => by rw [← sumPer_res, CubPer.res_rel, ← DSub.comp_assoc]; exact hbd τ hτ
  have hFinal : (SumPer S (RA.res σ) (RB.res σ)).rel (DSub.single r') (.com A1 r r' φ1 t1 b1) (.com A2 r r' φ2 t2 b2) := by
    refine com_from_reduct hSumV0 hφ ht' hb' hbd' fun _ _ => ?_
    rcases hb' with ⟨ab1, ab2, hab, hstepb⟩ | ⟨bb1, bb2, hbb, hstepb⟩
    · -- `inl` branch
      have hTubeL : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
          ∃ at1 at2, (RA.res σ).rel (DSub.lift τ) at1 at2 ∧
            (∀ {p : Nat} (η : DSub p (m + 1)), ∃ v1 v2,
              Steps S ((t1.dsubst (DSub.lift τ)).dsubst η) (.inl v1) ∧
              Steps S ((t2.dsubst (DSub.lift τ)).dsubst η) (.inl v2) ∧
              (RA.res σ).rel (DSub.comp η (DSub.lift τ)) v1 (at1.dsubst η) ∧
              (RA.res σ).rel (DSub.comp η (DSub.lift τ)) v2 (at2.dsubst η)) ∧
            (RA.res σ).rel (DSub.comp τ (DSub.single r)) (at1.dsubst1 (r.subst τ)) (ab1.dsubst τ) := by
        intro m τ hτ
        rcases ht' τ hτ with ⟨at1, at2, hat, hstept⟩ | ⟨_, _, _, hstept⟩
        · refine ⟨at1, at2, hat, hstept, ?_⟩
          obtain ⟨vt1, _, hst1, _, hvt1, _⟩ := hstept (DSub.single (r.subst τ))
          rw [← Tm.dsubst1, ← Tm.dsubst1_dsubst] at hst1
          rw [dsub_single_comp_lift] at hvt1
          obtain ⟨vb1, _, hsb1, _, hvb1, _⟩ := hstepb τ
          rcases hbd' τ hτ with ⟨ad1, ad2, had, hstepd⟩ | ⟨_, _, _, hstepd⟩
          · obtain ⟨vd1, vd2, hsd1, hsd2, hvd1, hvd2⟩ := hstepd DSub.id
            rw [Tm.dsubst_id] at hsd1 hsd2; rw [DSub.id_comp, Tm.dsubst_id] at hvd1 hvd2
            cases steps_det_nf hst1 hsd1 not_step_inl not_step_inl
            cases steps_det_nf hsb1 hsd2 not_step_inl not_step_inl
            exact hAv0.trans (hAv0.sym hvt1) (hAv0.trans hvd1 (hAv0.trans had (hAv0.trans (hAv0.sym hvd2) hvb1)))
          · obtain ⟨_, vd2, _, hsd2, _, _⟩ := hstepd DSub.id
            rw [Tm.dsubst_id] at hsd2; cases steps_det_nf hsb1 hsd2 not_step_inl not_step_inr
        · exfalso
          obtain ⟨vt1, _, hst1, _, _, _⟩ := hstept (DSub.single (r.subst τ))
          rw [← Tm.dsubst1, ← Tm.dsubst1_dsubst] at hst1
          obtain ⟨vb1, _, hsb1, _, _, _⟩ := hstepb τ
          rcases hbd' τ hτ with ⟨_, _, _, hstepd⟩ | ⟨_, _, _, hstepd⟩
          · obtain ⟨vd1, _, hsd1, _, _, _⟩ := hstepd DSub.id
            rw [Tm.dsubst_id] at hsd1; cases steps_det_nf hst1 hsd1 not_step_inr not_step_inl
          · obtain ⟨_, vd2, _, hsd2, _, _⟩ := hstepd DSub.id
            rw [Tm.dsubst_id] at hsd2; cases steps_det_nf hsb1 hsd2 not_step_inl not_step_inr
      let w1A : Tm k 0 := .com P1 r r' φ1 (.sumRec P1.tshift (.var 0) .abort t1) ab1
      let w2A : Tm k 0 := .com P2 r r' φ2 (.sumRec P2.tshift (.var 0) .abort t2) ab2
      have hRecTube : ∀ {m : Nat} (τ : DSub m k) (C1 C2 : Ty (m + 1) 0), CofSat τ φ1 →
          (RA.res σ).rel (DSub.lift τ)
            (.sumRec C1.tshift (.var 0) .abort (t1.dsubst (DSub.lift τ)))
            (.sumRec C2.tshift (.var 0) .abort (t2.dsubst (DSub.lift τ))) ∧
          (RA.res σ).rel (DSub.comp τ (DSub.single r))
            ((Tm.sumRec C1.tshift (.var 0) .abort (t1.dsubst (DSub.lift τ))).dsubst1 (r.subst τ))
            (ab1.dsubst τ) := by
        intro m τ C1 C2 hτ
        obtain ⟨at1, at2, hat, hstept, hta⟩ := hTubeL τ hτ
        have ⟨h12, h1a⟩ := hExtractL (C1 := C1) (C2 := C2) hat hstept
        have h1ar := hAv0.res (DSub.single (r.subst τ)) h1a
        rw [dsub_single_comp_lift] at h1ar
        exact ⟨h12, hAv0.trans h1ar hta⟩
      have hwA : (RA.res σ).rel (DSub.single r') w1A w2A := by
        refine hKanA0 σ hP1A hP2A r r' φ1 φ2 _ _ ab1 ab2 hφ ?_ hab ?_
        · intro m τ hτ
          have h0 := (hRecTube τ (P1.dsubst (DSub.lift τ)) (P2.dsubst (DSub.lift τ)) hτ).1
          simpa only [Tm.dsubst, Ty.tshift, Ty.dsubst_tren_comm, CubPer.res_rel] using h0
        · intro m τ hτ
          have h0 := (hRecTube τ (P1.dsubst (DSub.lift τ)) (P2.dsubst (DSub.lift τ)) hτ).2
          simpa only [Tm.dsubst, Tm.dsubst1_dsubst, Tm.dsubst1, Ty.tshift, Ty.dsubst_tren_comm,
            Ty.dsubst_comp, Tm.dsubst_comp, dsub_single_comp_lift, CubPer.res_rel, DSub.comp_assoc] using h0
      refine ⟨.inl w1A, .inl w2A, hInlOk hwA, ?_, ?_, ?_⟩
      · intro m τ hrrτ
        have hd : DSub.comp τ (DSub.single r) = DSub.comp τ (DSub.single r') := by
          rw [dsub_comp_single, dsub_comp_single, hrrτ]
        have habτ := hAv0.res τ hab; rw [hd] at habτ
        have hw1_r := com_refl_eq hAv0 (A := P1.dsubst (DSub.lift τ)) (φ := φ1.dsubst τ)
          (t := (Tm.sumRec P1.tshift (.var 0) .abort t1).dsubst (DSub.lift τ)) hrrτ (hAv0.refl_left habτ)
        have hw2_r := com_refl_eq hAv0 (A := P2.dsubst (DSub.lift τ)) (φ := φ2.dsubst τ)
          (t := (Tm.sumRec P2.tshift (.var 0) .abort t2).dsubst (DSub.lift τ)) hrrτ (hAv0.refl_right habτ)
        refine ⟨Or.inl ⟨ab1.dsubst τ, w1A.dsubst τ, hAv0.sym hw1_r, fun η => ?_⟩,
                Or.inl ⟨ab2.dsubst τ, w2A.dsubst τ, hAv0.sym hw2_r, fun η => ?_⟩⟩
        · obtain ⟨v1, _, hs1, _, hv1, _⟩ := hstepb (DSub.comp η τ)
          rw [← Tm.dsubst_comp] at hs1; rw [← DSub.comp_assoc, hd, ← Tm.dsubst_comp] at hv1
          exact ⟨v1, (w1A.dsubst τ).dsubst η, hs1, .refl, hv1, hAv0.res η (hAv0.refl_left hw1_r)⟩
        · obtain ⟨_, v2, _, hs2, _, hv2⟩ := hstepb (DSub.comp η τ)
          rw [← Tm.dsubst_comp] at hs2; rw [← DSub.comp_assoc, hd, ← Tm.dsubst_comp] at hv2
          exact ⟨v2, (w2A.dsubst τ).dsubst η, hs2, .refl, hv2, hAv0.res η (hAv0.refl_left hw2_r)⟩
      · intro m τ hτ
        obtain ⟨at1, at2, hat, hstept, _⟩ := hTubeL τ hτ
        have ⟨h12, h1a⟩ := hExtractL (C1 := P1.dsubst (DSub.lift τ)) (C2 := P2.dsubst (DSub.lift τ)) hat hstept
        have hw1_f : (RA.res σ).rel (DSub.comp τ (DSub.single r')) (w1A.dsubst τ) (at1.dsubst1 (r'.subst τ)) := by
          have htr1 := hAv0.res (DSub.single (r'.subst τ)) (hAv0.refl_left h12)
          rw [dsub_single_comp_lift] at htr1
          have hface : (RA.res σ).rel (DSub.comp τ (DSub.single r')) (w1A.dsubst τ)
              ((Tm.sumRec P1.tshift (.var 0) .abort t1).dsubst (DSub.lift τ) |>.dsubst1 (r'.subst τ)) := by
            refine com_face_eq hAv0 ((cofEvalId_iff _).mp ((cofEvalId_dsubst_iff τ φ1).mpr hτ))
              (by simpa only [Tm.dsubst, Tm.dsubst1, Ty.tshift, Ty.dsubst_tren_comm] using htr1) fun ρ hrrρ => ?_
            have hρτ := cofSat_mono ρ τ φ1 hτ
            have hrr_eq : r.subst (DSub.comp ρ τ) = r'.subst (DSub.comp ρ τ) := by
              rw [← Dim.subst_comp, ← Dim.subst_comp]; exact hrrρ
            have hrt := (hRecTube (DSub.comp ρ τ) (P1.dsubst (DSub.lift (DSub.comp ρ τ)))
              (P2.dsubst (DSub.lift (DSub.comp ρ τ))) hρτ).2
            have hd' : DSub.comp (DSub.comp ρ τ) (DSub.single r) =
                DSub.comp ρ (DSub.comp τ (DSub.single r')) := by
              rw [dsub_comp_single, hrr_eq, ← dsub_comp_single, DSub.comp_assoc]
            rw [hd', hrr_eq] at hrt
            have hsym := hAv0.sym hrt
            simpa only [Tm.dsubst, Tm.dsubst1_dsubst, Tm.dsubst1, Tm.dsubst_comp, DSub.lift_comp,
              Ty.tshift, Ty.dsubst_tren_comm, Ty.dsubst_comp, Dim.subst_comp, dsub_single_comp_lift,
              DSub.comp_assoc] using hsym
          have h1ar' := hAv0.res (DSub.single (r'.subst τ)) h1a
          rw [dsub_single_comp_lift] at h1ar'
          have hface' : (RA.res σ).rel (DSub.comp τ (DSub.single r')) (w1A.dsubst τ)
              ((Tm.sumRec (P1.dsubst (DSub.lift τ)).tshift (.var 0) .abort (t1.dsubst (DSub.lift τ))).dsubst1 (r'.subst τ)) := by
            simpa only [Tm.dsubst, Tm.dsubst1, Ty.tshift, Ty.dsubst_tren_comm] using hface
          exact hAv0.trans hface' h1ar'
        have hw2_f : (RA.res σ).rel (DSub.comp τ (DSub.single r')) (w2A.dsubst τ) (at2.dsubst1 (r'.subst τ)) := by
          have h12' := hAv0.res (DSub.single (r'.subst τ)) hat
          rw [dsub_single_comp_lift] at h12'
          exact hAv0.trans (hAv0.sym (hAv0.res τ hwA)) (hAv0.trans hw1_f h12')
        refine ⟨Or.inl ⟨at1.dsubst1 (r'.subst τ), w1A.dsubst τ, hAv0.sym hw1_f, fun η => ?_⟩,
                Or.inl ⟨at2.dsubst1 (r'.subst τ), w2A.dsubst τ, hAv0.sym hw2_f, fun η => ?_⟩⟩
        · obtain ⟨v1, _, hs1, _, hv1, _⟩ := hstept (DSub.comp η (DSub.single (r'.subst τ)))
          rw [← Tm.dsubst_comp, ← Tm.dsubst1, ← Tm.dsubst1_dsubst] at hs1
          rw [← DSub.comp_assoc, dsub_single_comp_lift, ← Tm.dsubst_comp, ← Tm.dsubst1] at hv1
          exact ⟨v1, (w1A.dsubst τ).dsubst η, hs1, .refl, hv1, hAv0.res η (hAv0.refl_left hw1_f)⟩
        · obtain ⟨_, v2, _, hs2, _, hv2⟩ := hstept (DSub.comp η (DSub.single (r'.subst τ)))
          rw [← Tm.dsubst_comp, ← Tm.dsubst1, ← Tm.dsubst1_dsubst] at hs2
          rw [← DSub.comp_assoc, dsub_single_comp_lift, ← Tm.dsubst_comp, ← Tm.dsubst1] at hv2
          exact ⟨v2, (w2A.dsubst τ).dsubst η, hs2, .refl, hv2, hAv0.res η (hAv0.refl_left hw2_f)⟩
      · intro m τ hrrτ hφτ
        have hφτ2 : ¬ CofSat τ φ2 := fun hc => hφτ ((hφ τ).mpr hc)
        have hf1 := (cofEvalId_dsubst_false_iff τ φ1).mpr hφτ
        have hf2 := (cofEvalId_dsubst_false_iff τ φ2).mpr hφτ2
        obtain ⟨X1', Y1', X2', Y2', hT1', hT2', hX1', hY1', hX2', hY2'⟩ := hBr (DSub.comp (DSub.lift τ) σ)
        have hA1τ : SemTyAt S l (A1.dsubst (DSub.lift τ)) (T1.dsubst (DSub.comp (DSub.lift τ) σ))
            (SumPer S (RA.res (DSub.comp (DSub.lift τ) σ)) (RB.res (DSub.comp (DSub.lift τ) σ))) := by
          simpa only [sumPer_res, Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA1
        have hA2τ : SemTyAt S l (A2.dsubst (DSub.lift τ)) (T2.dsubst (DSub.comp (DSub.lift τ) σ))
            (SumPer S (RA.res (DSub.comp (DSub.lift τ) σ)) (RB.res (DSub.comp (DSub.lift τ) σ))) := by
          simpa only [sumPer_res, Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA2
        obtain ⟨P1', Q1', hP1's, hP1'X', _⟩ := semTyAt_head_sum hA1τ hT1' (semTyAt_refl_left hX1') (semTyAt_refl_left hY1')
        obtain ⟨P2', Q2', hP2's, hP2'X', _⟩ := semTyAt_head_sum hA2τ hT2' (semTyAt_refl_left hX2') (semTyAt_refl_left hY2')
        obtain ⟨vb1, vb2, hsb1, hsb2, hvb1, hvb2⟩ := hstepb τ
        have hP1'_A1 : SemTyAt S l P1' (A10.dsubst (DSub.comp (DSub.lift τ) σ)) (RA.res (DSub.comp (DSub.lift τ) σ)) :=
          semTyAt_trans hP1'X' hX1'
        have hP1τ_A2 : SemTyAt S l (P1.dsubst (DSub.lift τ)) (A20.dsubst (DSub.comp (DSub.lift τ) σ))
            (RA.res (DSub.comp (DSub.lift τ) σ)) := by
          have h0 := semTyAt_dsubst (DSub.lift τ) hP1A
          rw [Ty.dsubst_comp, CubPer.res_comp] at h0
          exact semTyAt_trans h0 (semTyAt_dsubst (DSub.comp (DSub.lift τ) σ) hA0)
        have hP2τ_A1 : SemTyAt S l (P2.dsubst (DSub.lift τ)) (A10.dsubst (DSub.comp (DSub.lift τ) σ))
            (RA.res (DSub.comp (DSub.lift τ) σ)) := by
          have h0 := semTyAt_dsubst (DSub.lift τ) hP2A
          rw [Ty.dsubst_comp, CubPer.res_comp] at h0
          exact semTyAt_trans h0 (semTyAt_sym (semTyAt_dsubst (DSub.comp (DSub.lift τ) σ) hA0))
        have hP2'_A2 : SemTyAt S l P2' (A20.dsubst (DSub.comp (DSub.lift τ) σ)) (RA.res (DSub.comp (DSub.lift τ) σ)) :=
          semTyAt_trans hP2'X' hX2'
        have hStep1 : Steps S ((Tm.com A1 r r' φ1 t1 b1).dsubst τ)
            (.inl (.com P1' (r.subst τ) (r'.subst τ) (φ1.dsubst τ)
              (.sumRec P1'.tshift (.var 0) .abort (t1.dsubst (DSub.lift τ))) vb1)) :=
          ((steps_com_ty hrrτ hf1 hP1's).trans (steps_com_sum hrrτ hf1 hsb1)).trans
            (Steps.single (Step.com_sum_inl _ _ _ _ _ _ _ hrrτ hf1))
        have hStep2 : Steps S ((Tm.com A2 r r' φ2 t2 b2).dsubst τ)
            (.inl (.com P2' (r.subst τ) (r'.subst τ) (φ2.dsubst τ)
              (.sumRec P2'.tshift (.var 0) .abort (t2.dsubst (DSub.lift τ))) vb2)) :=
          ((steps_com_ty hrrτ hf2 hP2's).trans (steps_com_sum hrrτ hf2 hsb2)).trans
            (Steps.single (Step.com_sum_inl _ _ _ _ _ _ _ hrrτ hf2))
        have hEq1 : (RA.res σ).rel (DSub.comp τ (DSub.single r'))
            (.com P1' (r.subst τ) (r'.subst τ) (φ1.dsubst τ)
              (.sumRec P1'.tshift (.var 0) .abort (t1.dsubst (DSub.lift τ))) vb1)
            (w1A.dsubst τ) := by
          have h0 := hKanA0 (DSub.comp (DSub.lift τ) σ) hP1'_A1 hP1τ_A2
            (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (φ1.dsubst τ)
            (.sumRec P1'.tshift (.var 0) .abort (t1.dsubst (DSub.lift τ)))
            (.sumRec (P1.dsubst (DSub.lift τ)).tshift (.var 0) .abort (t1.dsubst (DSub.lift τ)))
            vb1 (ab1.dsubst τ)
            (fun _ => Iff.rfl)
            (fun ρ hρ => by
              rw [cofSat_dsubst] at hρ
              have hrt1 := (hRecTube (DSub.comp ρ τ) (P1'.dsubst (DSub.lift ρ))
                (P2.dsubst (DSub.lift (DSub.comp ρ τ))) hρ).1
              have hrt2 := (hRecTube (DSub.comp ρ τ) ((P1.dsubst (DSub.lift τ)).dsubst (DSub.lift ρ))
                (P2.dsubst (DSub.lift (DSub.comp ρ τ))) hρ).1
              have h11 := hAv0.trans hrt1 (hAv0.sym hrt2)
              simpa only [Tm.dsubst, Tm.dsubst_comp, DSub.lift_comp, Ty.tshift, Ty.dsubst_tren_comm,
                CubPer.res_rel, DSub.comp_assoc] using h11)
            (by simpa only [CubPer.res_rel, DSub.comp_assoc, dsub_single_comp_lift] using hvb1)
            (fun ρ hρ => by
              rw [cofSat_dsubst] at hρ
              have hrt := (hRecTube (DSub.comp ρ τ) (P1'.dsubst (DSub.lift ρ))
                (P2.dsubst (DSub.lift (DSub.comp ρ τ))) hρ).2
              have hvbr := hAv0.res ρ hvb1
              rw [DSub.comp_assoc, Tm.dsubst_comp] at hvbr
              have hfin := hAv0.trans hrt (hAv0.sym hvbr)
              simp only [Tm.dsubst, Tm.dsubst1, Tm.dsubst_comp,
                Ty.tshift, Ty.dsubst_tren_comm, Ty.dsubst_comp, CubPer.res_rel,
                DSub.comp_assoc, dsub_single_comp_lift] at hfin ⊢
              rw [← Dim.subst_comp, dsub_single_comp_lift] at hfin
              exact hfin)
          simpa only [w1A, Tm.dsubst, Ty.tshift, Ty.dsubst_tren_comm, CubPer.res_rel, DSub.comp_assoc,
            dsub_single_comp_lift] using h0
        have hEq2 : (RA.res σ).rel (DSub.comp τ (DSub.single r'))
            (.com P2' (r.subst τ) (r'.subst τ) (φ2.dsubst τ)
              (.sumRec P2'.tshift (.var 0) .abort (t2.dsubst (DSub.lift τ))) vb2)
            (w2A.dsubst τ) := by
          have h0 := hKanA0 (DSub.comp (DSub.lift τ) σ) hP2τ_A1 hP2'_A2
            (r.subst τ) (r'.subst τ) (φ2.dsubst τ) (φ2.dsubst τ)
            (.sumRec (P2.dsubst (DSub.lift τ)).tshift (.var 0) .abort (t2.dsubst (DSub.lift τ)))
            (.sumRec P2'.tshift (.var 0) .abort (t2.dsubst (DSub.lift τ)))
            (ab2.dsubst τ) vb2
            (fun _ => Iff.rfl)
            (fun ρ hρ => by
              have hρ1 : CofSat (DSub.comp ρ τ) φ1 := (hφ _).mpr ((cofSat_dsubst ..).mp hρ)
              have hrt1 := (hRecTube (DSub.comp ρ τ) (P1.dsubst (DSub.lift (DSub.comp ρ τ)))
                ((P2.dsubst (DSub.lift τ)).dsubst (DSub.lift ρ)) hρ1).1
              have hrt2 := (hRecTube (DSub.comp ρ τ) (P1.dsubst (DSub.lift (DSub.comp ρ τ)))
                (P2'.dsubst (DSub.lift ρ)) hρ1).1
              have h22 := hAv0.trans (hAv0.sym hrt1) hrt2
              simpa only [Tm.dsubst, Tm.dsubst_comp, DSub.lift_comp, Ty.tshift, Ty.dsubst_tren_comm,
                CubPer.res_rel, DSub.comp_assoc] using h22)
            (by simpa only [CubPer.res_rel, DSub.comp_assoc, dsub_single_comp_lift] using hAv0.sym hvb2)
            (fun ρ hρ => by
              have hρ1 : CofSat (DSub.comp ρ τ) φ1 := (hφ _).mpr ((cofSat_dsubst ..).mp hρ)
              have hrt1 := (hRecTube (DSub.comp ρ τ) (P1.dsubst (DSub.lift (DSub.comp ρ τ)))
                ((P2.dsubst (DSub.lift τ)).dsubst (DSub.lift ρ)) hρ1)
              have hrt1r := hAv0.res (DSub.single (r.subst (DSub.comp ρ τ))) hrt1.1
              rw [dsub_single_comp_lift] at hrt1r
              have habr := hAv0.res (DSub.comp ρ τ) hab
              have hfin := hAv0.trans (hAv0.sym hrt1r) (hAv0.trans hrt1.2 habr)
              simpa only [Tm.dsubst, Tm.dsubst1_dsubst, Tm.dsubst1, Tm.dsubst_comp, DSub.lift_comp,
                Ty.tshift, Ty.dsubst_tren_comm, Ty.dsubst_comp, Dim.subst_comp, CubPer.res_rel,
                DSub.comp_assoc, dsub_single_comp_lift] using hfin)
          have h0' : (RA.res σ).rel (DSub.comp τ (DSub.single r')) (w2A.dsubst τ)
              (.com P2' (r.subst τ) (r'.subst τ) (φ2.dsubst τ)
                (.sumRec P2'.tshift (.var 0) .abort (t2.dsubst (DSub.lift τ))) vb2) := by
            simpa only [w2A, Tm.dsubst, Ty.tshift, Ty.dsubst_tren_comm, CubPer.res_rel, DSub.comp_assoc,
              dsub_single_comp_lift] using h0
          exact hAv0.sym h0'
        exact ⟨_, _, hStep1, hStep2, hInlOk hEq1, hInlOk hEq2⟩
    · -- `inr` branch (symmetric to `inl`)
      have hTubeR : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
          ∃ bt1 bt2, (RB.res σ).rel (DSub.lift τ) bt1 bt2 ∧
            (∀ {p : Nat} (η : DSub p (m + 1)), ∃ v1 v2,
              Steps S ((t1.dsubst (DSub.lift τ)).dsubst η) (.inr v1) ∧
              Steps S ((t2.dsubst (DSub.lift τ)).dsubst η) (.inr v2) ∧
              (RB.res σ).rel (DSub.comp η (DSub.lift τ)) v1 (bt1.dsubst η) ∧
              (RB.res σ).rel (DSub.comp η (DSub.lift τ)) v2 (bt2.dsubst η)) ∧
            (RB.res σ).rel (DSub.comp τ (DSub.single r)) (bt1.dsubst1 (r.subst τ)) (bb1.dsubst τ) := by
        intro m τ hτ
        rcases ht' τ hτ with ⟨_, _, _, hstept⟩ | ⟨bt1, bt2, hbt, hstept⟩
        · exfalso
          obtain ⟨vt1, _, hst1, _, _, _⟩ := hstept (DSub.single (r.subst τ))
          rw [← Tm.dsubst1, ← Tm.dsubst1_dsubst] at hst1
          obtain ⟨vb1, _, hsb1, _, _, _⟩ := hstepb τ
          rcases hbd' τ hτ with ⟨_, _, _, hstepd⟩ | ⟨_, _, _, hstepd⟩
          · obtain ⟨_, vd2, _, hsd2, _, _⟩ := hstepd DSub.id
            rw [Tm.dsubst_id] at hsd2; cases steps_det_nf hsb1 hsd2 not_step_inr not_step_inl
          · obtain ⟨vd1, _, hsd1, _, _, _⟩ := hstepd DSub.id
            rw [Tm.dsubst_id] at hsd1; cases steps_det_nf hst1 hsd1 not_step_inl not_step_inr
        · refine ⟨bt1, bt2, hbt, hstept, ?_⟩
          obtain ⟨vt1, _, hst1, _, hvt1, _⟩ := hstept (DSub.single (r.subst τ))
          rw [← Tm.dsubst1, ← Tm.dsubst1_dsubst] at hst1
          rw [dsub_single_comp_lift] at hvt1
          obtain ⟨vb1, _, hsb1, _, hvb1, _⟩ := hstepb τ
          rcases hbd' τ hτ with ⟨_, _, _, hstepd⟩ | ⟨bd1, bd2, hbd0, hstepd⟩
          · obtain ⟨_, vd2, _, hsd2, _, _⟩ := hstepd DSub.id
            rw [Tm.dsubst_id] at hsd2; cases steps_det_nf hsb1 hsd2 not_step_inr not_step_inl
          · obtain ⟨vd1, vd2, hsd1, hsd2, hvd1, hvd2⟩ := hstepd DSub.id
            rw [Tm.dsubst_id] at hsd1 hsd2; rw [DSub.id_comp, Tm.dsubst_id] at hvd1 hvd2
            cases steps_det_nf hst1 hsd1 not_step_inr not_step_inr
            cases steps_det_nf hsb1 hsd2 not_step_inr not_step_inr
            exact hBv0.trans (hBv0.sym hvt1) (hBv0.trans hvd1 (hBv0.trans hbd0 (hBv0.trans (hBv0.sym hvd2) hvb1)))
      let w1B : Tm k 0 := .com Q1 r r' φ1 (.sumRec Q1.tshift .abort (.var 0) t1) bb1
      let w2B : Tm k 0 := .com Q2 r r' φ2 (.sumRec Q2.tshift .abort (.var 0) t2) bb2
      have hRecTube : ∀ {m : Nat} (τ : DSub m k) (C1 C2 : Ty (m + 1) 0), CofSat τ φ1 →
          (RB.res σ).rel (DSub.lift τ)
            (.sumRec C1.tshift .abort (.var 0) (t1.dsubst (DSub.lift τ)))
            (.sumRec C2.tshift .abort (.var 0) (t2.dsubst (DSub.lift τ))) ∧
          (RB.res σ).rel (DSub.comp τ (DSub.single r))
            ((Tm.sumRec C1.tshift .abort (.var 0) (t1.dsubst (DSub.lift τ))).dsubst1 (r.subst τ))
            (bb1.dsubst τ) := by
        intro m τ C1 C2 hτ
        obtain ⟨bt1, bt2, hbt, hstept, htb⟩ := hTubeR τ hτ
        have ⟨h12, h1b⟩ := hExtractR (C1 := C1) (C2 := C2) hbt hstept
        have h1br := hBv0.res (DSub.single (r.subst τ)) h1b
        rw [dsub_single_comp_lift] at h1br
        exact ⟨h12, hBv0.trans h1br htb⟩
      have hwB : (RB.res σ).rel (DSub.single r') w1B w2B := by
        refine hKanB0 σ hQ1B hQ2B r r' φ1 φ2 _ _ bb1 bb2 hφ ?_ hbb ?_
        · intro m τ hτ
          have h0 := (hRecTube τ (Q1.dsubst (DSub.lift τ)) (Q2.dsubst (DSub.lift τ)) hτ).1
          simpa only [Tm.dsubst, Ty.tshift, Ty.dsubst_tren_comm, CubPer.res_rel] using h0
        · intro m τ hτ
          have h0 := (hRecTube τ (Q1.dsubst (DSub.lift τ)) (Q2.dsubst (DSub.lift τ)) hτ).2
          simpa only [Tm.dsubst, Tm.dsubst1_dsubst, Tm.dsubst1, Ty.tshift, Ty.dsubst_tren_comm,
            Ty.dsubst_comp, Tm.dsubst_comp, dsub_single_comp_lift, CubPer.res_rel, DSub.comp_assoc] using h0
      refine ⟨.inr w1B, .inr w2B, hInrOk hwB, ?_, ?_, ?_⟩
      · intro m τ hrrτ
        have hd : DSub.comp τ (DSub.single r) = DSub.comp τ (DSub.single r') := by
          rw [dsub_comp_single, dsub_comp_single, hrrτ]
        have hbbτ := hBv0.res τ hbb; rw [hd] at hbbτ
        have hw1_r := com_refl_eq hBv0 (A := Q1.dsubst (DSub.lift τ)) (φ := φ1.dsubst τ)
          (t := (Tm.sumRec Q1.tshift .abort (.var 0) t1).dsubst (DSub.lift τ)) hrrτ (hBv0.refl_left hbbτ)
        have hw2_r := com_refl_eq hBv0 (A := Q2.dsubst (DSub.lift τ)) (φ := φ2.dsubst τ)
          (t := (Tm.sumRec Q2.tshift .abort (.var 0) t2).dsubst (DSub.lift τ)) hrrτ (hBv0.refl_right hbbτ)
        refine ⟨Or.inr ⟨bb1.dsubst τ, w1B.dsubst τ, hBv0.sym hw1_r, fun η => ?_⟩,
                Or.inr ⟨bb2.dsubst τ, w2B.dsubst τ, hBv0.sym hw2_r, fun η => ?_⟩⟩
        · obtain ⟨v1, _, hs1, _, hv1, _⟩ := hstepb (DSub.comp η τ)
          rw [← Tm.dsubst_comp] at hs1; rw [← DSub.comp_assoc, hd, ← Tm.dsubst_comp] at hv1
          exact ⟨v1, (w1B.dsubst τ).dsubst η, hs1, .refl, hv1, hBv0.res η (hBv0.refl_left hw1_r)⟩
        · obtain ⟨_, v2, _, hs2, _, hv2⟩ := hstepb (DSub.comp η τ)
          rw [← Tm.dsubst_comp] at hs2; rw [← DSub.comp_assoc, hd, ← Tm.dsubst_comp] at hv2
          exact ⟨v2, (w2B.dsubst τ).dsubst η, hs2, .refl, hv2, hBv0.res η (hBv0.refl_left hw2_r)⟩
      · intro m τ hτ
        obtain ⟨bt1, bt2, hbt, hstept, _⟩ := hTubeR τ hτ
        have ⟨h12, h1b⟩ := hExtractR (C1 := Q1.dsubst (DSub.lift τ)) (C2 := Q2.dsubst (DSub.lift τ)) hbt hstept
        have hw1_f : (RB.res σ).rel (DSub.comp τ (DSub.single r')) (w1B.dsubst τ) (bt1.dsubst1 (r'.subst τ)) := by
          have htr1 := hBv0.res (DSub.single (r'.subst τ)) (hBv0.refl_left h12)
          rw [dsub_single_comp_lift] at htr1
          have hface : (RB.res σ).rel (DSub.comp τ (DSub.single r')) (w1B.dsubst τ)
              ((Tm.sumRec Q1.tshift .abort (.var 0) t1).dsubst (DSub.lift τ) |>.dsubst1 (r'.subst τ)) := by
            refine com_face_eq hBv0 ((cofEvalId_iff _).mp ((cofEvalId_dsubst_iff τ φ1).mpr hτ))
              (by simpa only [Tm.dsubst, Tm.dsubst1, Ty.tshift, Ty.dsubst_tren_comm] using htr1) fun ρ hrrρ => ?_
            have hρτ := cofSat_mono ρ τ φ1 hτ
            have hrr_eq : r.subst (DSub.comp ρ τ) = r'.subst (DSub.comp ρ τ) := by
              rw [← Dim.subst_comp, ← Dim.subst_comp]; exact hrrρ
            have hrt := (hRecTube (DSub.comp ρ τ) (Q1.dsubst (DSub.lift (DSub.comp ρ τ)))
              (Q2.dsubst (DSub.lift (DSub.comp ρ τ))) hρτ).2
            have hd' : DSub.comp (DSub.comp ρ τ) (DSub.single r) =
                DSub.comp ρ (DSub.comp τ (DSub.single r')) := by
              rw [dsub_comp_single, hrr_eq, ← dsub_comp_single, DSub.comp_assoc]
            rw [hd', hrr_eq] at hrt
            have hsym := hBv0.sym hrt
            simpa only [Tm.dsubst, Tm.dsubst1_dsubst, Tm.dsubst1, Tm.dsubst_comp, DSub.lift_comp,
              Ty.tshift, Ty.dsubst_tren_comm, Ty.dsubst_comp, Dim.subst_comp, dsub_single_comp_lift,
              DSub.comp_assoc] using hsym
          have h1br' := hBv0.res (DSub.single (r'.subst τ)) h1b
          rw [dsub_single_comp_lift] at h1br'
          have hface' : (RB.res σ).rel (DSub.comp τ (DSub.single r')) (w1B.dsubst τ)
              ((Tm.sumRec (Q1.dsubst (DSub.lift τ)).tshift .abort (.var 0) (t1.dsubst (DSub.lift τ))).dsubst1 (r'.subst τ)) := by
            simpa only [Tm.dsubst, Tm.dsubst1, Ty.tshift, Ty.dsubst_tren_comm] using hface
          exact hBv0.trans hface' h1br'
        have hw2_f : (RB.res σ).rel (DSub.comp τ (DSub.single r')) (w2B.dsubst τ) (bt2.dsubst1 (r'.subst τ)) := by
          have h12' := hBv0.res (DSub.single (r'.subst τ)) hbt
          rw [dsub_single_comp_lift] at h12'
          exact hBv0.trans (hBv0.sym (hBv0.res τ hwB)) (hBv0.trans hw1_f h12')
        refine ⟨Or.inr ⟨bt1.dsubst1 (r'.subst τ), w1B.dsubst τ, hBv0.sym hw1_f, fun η => ?_⟩,
                Or.inr ⟨bt2.dsubst1 (r'.subst τ), w2B.dsubst τ, hBv0.sym hw2_f, fun η => ?_⟩⟩
        · obtain ⟨v1, _, hs1, _, hv1, _⟩ := hstept (DSub.comp η (DSub.single (r'.subst τ)))
          rw [← Tm.dsubst_comp, ← Tm.dsubst1, ← Tm.dsubst1_dsubst] at hs1
          rw [← DSub.comp_assoc, dsub_single_comp_lift, ← Tm.dsubst_comp, ← Tm.dsubst1] at hv1
          exact ⟨v1, (w1B.dsubst τ).dsubst η, hs1, .refl, hv1, hBv0.res η (hBv0.refl_left hw1_f)⟩
        · obtain ⟨_, v2, _, hs2, _, hv2⟩ := hstept (DSub.comp η (DSub.single (r'.subst τ)))
          rw [← Tm.dsubst_comp, ← Tm.dsubst1, ← Tm.dsubst1_dsubst] at hs2
          rw [← DSub.comp_assoc, dsub_single_comp_lift, ← Tm.dsubst_comp, ← Tm.dsubst1] at hv2
          exact ⟨v2, (w2B.dsubst τ).dsubst η, hs2, .refl, hv2, hBv0.res η (hBv0.refl_left hw2_f)⟩
      · intro m τ hrrτ hφτ
        have hφτ2 : ¬ CofSat τ φ2 := fun hc => hφτ ((hφ τ).mpr hc)
        have hf1 := (cofEvalId_dsubst_false_iff τ φ1).mpr hφτ
        have hf2 := (cofEvalId_dsubst_false_iff τ φ2).mpr hφτ2
        obtain ⟨X1', Y1', X2', Y2', hT1', hT2', hX1', hY1', hX2', hY2'⟩ := hBr (DSub.comp (DSub.lift τ) σ)
        have hA1τ : SemTyAt S l (A1.dsubst (DSub.lift τ)) (T1.dsubst (DSub.comp (DSub.lift τ) σ))
            (SumPer S (RA.res (DSub.comp (DSub.lift τ) σ)) (RB.res (DSub.comp (DSub.lift τ) σ))) := by
          simpa only [sumPer_res, Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA1
        have hA2τ : SemTyAt S l (A2.dsubst (DSub.lift τ)) (T2.dsubst (DSub.comp (DSub.lift τ) σ))
            (SumPer S (RA.res (DSub.comp (DSub.lift τ) σ)) (RB.res (DSub.comp (DSub.lift τ) σ))) := by
          simpa only [sumPer_res, Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA2
        obtain ⟨_, Q1', hQ1's, _, hQ1'Y'⟩ := semTyAt_head_sum hA1τ hT1' (semTyAt_refl_left hX1') (semTyAt_refl_left hY1')
        obtain ⟨_, Q2', hQ2's, _, hQ2'Y'⟩ := semTyAt_head_sum hA2τ hT2' (semTyAt_refl_left hX2') (semTyAt_refl_left hY2')
        obtain ⟨vb1, vb2, hsb1, hsb2, hvb1, hvb2⟩ := hstepb τ
        have hQ1'_B1 : SemTyAt S l Q1' (B10.dsubst (DSub.comp (DSub.lift τ) σ)) (RB.res (DSub.comp (DSub.lift τ) σ)) :=
          semTyAt_trans hQ1'Y' hY1'
        have hQ1τ_B2 : SemTyAt S l (Q1.dsubst (DSub.lift τ)) (B20.dsubst (DSub.comp (DSub.lift τ) σ))
            (RB.res (DSub.comp (DSub.lift τ) σ)) := by
          have h0 := semTyAt_dsubst (DSub.lift τ) hQ1B
          rw [Ty.dsubst_comp, CubPer.res_comp] at h0
          exact semTyAt_trans h0 (semTyAt_dsubst (DSub.comp (DSub.lift τ) σ) hB0)
        have hQ2τ_B1 : SemTyAt S l (Q2.dsubst (DSub.lift τ)) (B10.dsubst (DSub.comp (DSub.lift τ) σ))
            (RB.res (DSub.comp (DSub.lift τ) σ)) := by
          have h0 := semTyAt_dsubst (DSub.lift τ) hQ2B
          rw [Ty.dsubst_comp, CubPer.res_comp] at h0
          exact semTyAt_trans h0 (semTyAt_sym (semTyAt_dsubst (DSub.comp (DSub.lift τ) σ) hB0))
        have hQ2'_B2 : SemTyAt S l Q2' (B20.dsubst (DSub.comp (DSub.lift τ) σ)) (RB.res (DSub.comp (DSub.lift τ) σ)) :=
          semTyAt_trans hQ2'Y' hY2'
        have hStep1 : Steps S ((Tm.com A1 r r' φ1 t1 b1).dsubst τ)
            (.inr (.com Q1' (r.subst τ) (r'.subst τ) (φ1.dsubst τ)
              (.sumRec Q1'.tshift .abort (.var 0) (t1.dsubst (DSub.lift τ))) vb1)) :=
          ((steps_com_ty hrrτ hf1 hQ1's).trans (steps_com_sum hrrτ hf1 hsb1)).trans
            (Steps.single (Step.com_sum_inr _ _ _ _ _ _ _ hrrτ hf1))
        have hStep2 : Steps S ((Tm.com A2 r r' φ2 t2 b2).dsubst τ)
            (.inr (.com Q2' (r.subst τ) (r'.subst τ) (φ2.dsubst τ)
              (.sumRec Q2'.tshift .abort (.var 0) (t2.dsubst (DSub.lift τ))) vb2)) :=
          ((steps_com_ty hrrτ hf2 hQ2's).trans (steps_com_sum hrrτ hf2 hsb2)).trans
            (Steps.single (Step.com_sum_inr _ _ _ _ _ _ _ hrrτ hf2))
        have hEq1 : (RB.res σ).rel (DSub.comp τ (DSub.single r'))
            (.com Q1' (r.subst τ) (r'.subst τ) (φ1.dsubst τ)
              (.sumRec Q1'.tshift .abort (.var 0) (t1.dsubst (DSub.lift τ))) vb1)
            (w1B.dsubst τ) := by
          have h0 := hKanB0 (DSub.comp (DSub.lift τ) σ) hQ1'_B1 hQ1τ_B2
            (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (φ1.dsubst τ)
            (.sumRec Q1'.tshift .abort (.var 0) (t1.dsubst (DSub.lift τ)))
            (.sumRec (Q1.dsubst (DSub.lift τ)).tshift .abort (.var 0) (t1.dsubst (DSub.lift τ)))
            vb1 (bb1.dsubst τ)
            (fun _ => Iff.rfl)
            (fun ρ hρ => by
              rw [cofSat_dsubst] at hρ
              have hrt1 := (hRecTube (DSub.comp ρ τ) (Q1'.dsubst (DSub.lift ρ))
                (Q2.dsubst (DSub.lift (DSub.comp ρ τ))) hρ).1
              have hrt2 := (hRecTube (DSub.comp ρ τ) ((Q1.dsubst (DSub.lift τ)).dsubst (DSub.lift ρ))
                (Q2.dsubst (DSub.lift (DSub.comp ρ τ))) hρ).1
              have h11 := hBv0.trans hrt1 (hBv0.sym hrt2)
              simpa only [Tm.dsubst, Tm.dsubst_comp, DSub.lift_comp, Ty.tshift, Ty.dsubst_tren_comm,
                CubPer.res_rel, DSub.comp_assoc] using h11)
            (by simpa only [CubPer.res_rel, DSub.comp_assoc, dsub_single_comp_lift] using hvb1)
            (fun ρ hρ => by
              rw [cofSat_dsubst] at hρ
              have hrt := (hRecTube (DSub.comp ρ τ) (Q1'.dsubst (DSub.lift ρ))
                (Q2.dsubst (DSub.lift (DSub.comp ρ τ))) hρ).2
              have hvbr := hBv0.res ρ hvb1
              rw [DSub.comp_assoc, Tm.dsubst_comp] at hvbr
              have hfin := hBv0.trans hrt (hBv0.sym hvbr)
              simp only [Tm.dsubst, Tm.dsubst1, Tm.dsubst_comp,
                Ty.tshift, Ty.dsubst_tren_comm, Ty.dsubst_comp, CubPer.res_rel,
                DSub.comp_assoc, dsub_single_comp_lift] at hfin ⊢
              rw [← Dim.subst_comp, dsub_single_comp_lift] at hfin
              exact hfin)
          simpa only [w1B, Tm.dsubst, Ty.tshift, Ty.dsubst_tren_comm, CubPer.res_rel, DSub.comp_assoc,
            dsub_single_comp_lift] using h0
        have hEq2 : (RB.res σ).rel (DSub.comp τ (DSub.single r'))
            (.com Q2' (r.subst τ) (r'.subst τ) (φ2.dsubst τ)
              (.sumRec Q2'.tshift .abort (.var 0) (t2.dsubst (DSub.lift τ))) vb2)
            (w2B.dsubst τ) := by
          have h0 := hKanB0 (DSub.comp (DSub.lift τ) σ) hQ2τ_B1 hQ2'_B2
            (r.subst τ) (r'.subst τ) (φ2.dsubst τ) (φ2.dsubst τ)
            (.sumRec (Q2.dsubst (DSub.lift τ)).tshift .abort (.var 0) (t2.dsubst (DSub.lift τ)))
            (.sumRec Q2'.tshift .abort (.var 0) (t2.dsubst (DSub.lift τ)))
            (bb2.dsubst τ) vb2
            (fun _ => Iff.rfl)
            (fun ρ hρ => by
              have hρ1 : CofSat (DSub.comp ρ τ) φ1 := (hφ _).mpr ((cofSat_dsubst ..).mp hρ)
              have hrt1 := (hRecTube (DSub.comp ρ τ) (Q1.dsubst (DSub.lift (DSub.comp ρ τ)))
                ((Q2.dsubst (DSub.lift τ)).dsubst (DSub.lift ρ)) hρ1).1
              have hrt2 := (hRecTube (DSub.comp ρ τ) (Q1.dsubst (DSub.lift (DSub.comp ρ τ)))
                (Q2'.dsubst (DSub.lift ρ)) hρ1).1
              have h22 := hBv0.trans (hBv0.sym hrt1) hrt2
              simpa only [Tm.dsubst, Tm.dsubst_comp, DSub.lift_comp, Ty.tshift, Ty.dsubst_tren_comm,
                CubPer.res_rel, DSub.comp_assoc] using h22)
            (by simpa only [CubPer.res_rel, DSub.comp_assoc, dsub_single_comp_lift] using hBv0.sym hvb2)
            (fun ρ hρ => by
              have hρ1 : CofSat (DSub.comp ρ τ) φ1 := (hφ _).mpr ((cofSat_dsubst ..).mp hρ)
              have hrt1 := (hRecTube (DSub.comp ρ τ) (Q1.dsubst (DSub.lift (DSub.comp ρ τ)))
                ((Q2.dsubst (DSub.lift τ)).dsubst (DSub.lift ρ)) hρ1)
              have hrt1r := hBv0.res (DSub.single (r.subst (DSub.comp ρ τ))) hrt1.1
              rw [dsub_single_comp_lift] at hrt1r
              have hbbr := hBv0.res (DSub.comp ρ τ) hbb
              have hfin := hBv0.trans (hBv0.sym hrt1r) (hBv0.trans hrt1.2 hbbr)
              simpa only [Tm.dsubst, Tm.dsubst1_dsubst, Tm.dsubst1, Tm.dsubst_comp, DSub.lift_comp,
                Ty.tshift, Ty.dsubst_tren_comm, Ty.dsubst_comp, Dim.subst_comp, CubPer.res_rel,
                DSub.comp_assoc, dsub_single_comp_lift] using hfin)
          have h0' : (RB.res σ).rel (DSub.comp τ (DSub.single r')) (w2B.dsubst τ)
              (.com Q2' (r.subst τ) (r'.subst τ) (φ2.dsubst τ)
                (.sumRec Q2'.tshift .abort (.var 0) (t2.dsubst (DSub.lift τ))) vb2) := by
            simpa only [w2B, Tm.dsubst, Ty.tshift, Ty.dsubst_tren_comm, CubPer.res_rel, DSub.comp_assoc,
              dsub_single_comp_lift] using h0
          exact hBv0.sym h0'
        exact ⟨_, _, hStep1, hStep2, hInrOk hEq1, hInrOk hEq2⟩
  rw [← sumPer_res] at hFinal; exact hFinal

/-- Stratified `com` preservation for `ListPerN S n (RA.res σ)`, by induction on list length `n`. -/
private theorem kanClosed_listPerN {S : Sig} {l d : Nat} {A10 A20 : Ty d 0} {RA : CubPer d}
    (hA0 : SemTyAt S l A10 A20 RA) (hKanA0 : KanTy S l A10 A20 RA) :
    ∀ (n : Nat) {k : Nat} (σ : DSub (k + 1) d) {A1 A2 : Ty (k + 1) 0},
      (∀ {m : Nat} (ψ : DSub m (k + 1)), ∃ P1, TySteps S (A1.dsubst ψ) (.list P1) ∧
        SemTyAt S l P1 (A10.dsubst (DSub.comp ψ σ)) (RA.res (DSub.comp ψ σ))) →
      (∀ {m : Nat} (ψ : DSub m (k + 1)), ∃ P2, TySteps S (A2.dsubst ψ) (.list P2) ∧
        SemTyAt S l P2 (A20.dsubst (DSub.comp ψ σ)) (RA.res (DSub.comp ψ σ))) →
      ∀ (r r' : Dim k) (φ1 φ2 : Cof k) (t1 t2 : Tm (k + 1) 0) (b1 b2 : Tm k 0),
        (∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 ↔ CofSat τ φ2) →
        (∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
          (ListPer S (RA.res σ)).rel (DSub.lift τ) (t1.dsubst (DSub.lift τ)) (t2.dsubst (DSub.lift τ))) →
        (ListPerN S n (RA.res σ)).rel (DSub.single r) b1 b2 →
        (∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
          (ListPer S (RA.res σ)).rel (DSub.comp τ (DSub.single r)) ((t1.dsubst1 r).dsubst τ) (b1.dsubst τ)) →
        (ListPerN S n (RA.res σ)).rel (DSub.single r') (.com A1 r r' φ1 t1 b1) (.com A2 r r' φ2 t2 b2) := by
  intro n
  induction n with
  | zero =>
    intro k σ A1 A2 hA1 hA2 r r' φ1 φ2 t1 t2 b1 b2 hφ ht hb hbd
    have hAv0 : PerValid S (RA.res σ) := semTyAt_valid (semTyAt_dsubst σ hA0)
    have hV0 : PerValid S (ListPerN S 0 (RA.res σ)) := perValid_listPerN 0 hAv0
    have hLenMatch : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
        (ListPerN S 0 (RA.res σ)).rel (DSub.lift τ) (t1.dsubst (DSub.lift τ)) (t2.dsubst (DSub.lift τ)) ∧
        (ListPerN S 0 (RA.res σ)).rel (DSub.comp τ (DSub.single r)) ((t1.dsubst1 r).dsubst τ) (b1.dsubst τ) := by
      intro m τ hτ
      obtain ⟨nt, hnt⟩ := ht τ hτ
      obtain ⟨nbd, hnbd⟩ := hbd τ hτ
      have hnt_r := (perValid_listPerN nt hAv0).res (DSub.single (r.subst τ)) hnt
      rw [← Tm.dsubst1, ← Tm.dsubst1_dsubst] at hnt_r
      have h1 : nt = nbd := evalListLen_det (listPerN_evalListLen hnt_r).1 (listPerN_evalListLen hnbd).1
      have h2 : nbd = 0 := evalListLen_det (listPerN_evalListLen hnbd).2 (hb τ).1
      subst h1; subst h2
      exact ⟨fun {_} η => hnt η, fun {_} η => hnbd η⟩
    have hres : (ListPerN S 0 (RA.res σ)).rel (DSub.single r')
        (.com A1 r r' φ1 t1 b1) (.com A2 r r' φ2 t2 b2) := by
      refine com_from_reduct (RA := ListPerN S 0 (RA.res σ)) hV0 hφ
        (fun τ hτ => (hLenMatch τ hτ).1) hb (fun τ hτ => (hLenMatch τ hτ).2) fun _ _ => ?_
      refine ⟨.nil, .nil, fun _ => ⟨.refl, .refl⟩,
        fun τ _ => ⟨fun ρ => ⟨by simpa only [Tm.dsubst_comp] using (hb (DSub.comp ρ τ)).1, .refl⟩,
                    fun ρ => ⟨by simpa only [Tm.dsubst_comp] using (hb (DSub.comp ρ τ)).2, .refl⟩⟩,
        fun τ hτ => ?_, fun τ hrrτ hφτ => ?_⟩
      · refine ⟨fun ρ => ⟨?_, .refl⟩, fun ρ => ⟨?_, .refl⟩⟩
        · have h0 := ((hLenMatch τ hτ).1 (DSub.comp ρ (DSub.single (r'.subst τ)))).1
          rw [Tm.dsubst_comp, ← DSub.comp_assoc, dsub_single_comp_lift] at h0
          simpa only [Tm.dsubst1_dsubst, Tm.dsubst1, Tm.dsubst_comp] using h0
        · have h0 := ((hLenMatch τ hτ).1 (DSub.comp ρ (DSub.single (r'.subst τ)))).2
          rw [Tm.dsubst_comp, ← DSub.comp_assoc, dsub_single_comp_lift] at h0
          simpa only [Tm.dsubst1_dsubst, Tm.dsubst1, Tm.dsubst_comp] using h0
      · have hφτ2 : ¬ CofSat τ φ2 := fun hc => hφτ ((hφ τ).mpr hc)
        have hf1 := (cofEvalId_dsubst_false_iff τ φ1).mpr hφτ
        have hf2 := (cofEvalId_dsubst_false_iff τ φ2).mpr hφτ2
        obtain ⟨P1', hP1's, _⟩ := hA1 (DSub.lift τ)
        obtain ⟨P2', hP2's, _⟩ := hA2 (DSub.lift τ)
        exact ⟨.nil, .nil,
          ((steps_com_ty hrrτ hf1 hP1's).trans (steps_com_list hrrτ hf1 (hb τ).1)).trans
            (Steps.single (Step.com_list_nil _ _ _ _ _ hrrτ hf1)),
          ((steps_com_ty hrrτ hf2 hP2's).trans (steps_com_list hrrτ hf2 (hb τ).2)).trans
            (Steps.single (Step.com_list_nil _ _ _ _ _ hrrτ hf2)),
          fun _ => ⟨.refl, .refl⟩, fun _ => ⟨.refl, .refl⟩⟩
    exact fun {_} η => hres η
  | succ n ih =>
    intro k σ A1 A2 hA1 hA2 r r' φ1 φ2 t1 t2 b1 b2 hφ ht hb hbd
    have hAv0 : PerValid S (RA.res σ) := semTyAt_valid (semTyAt_dsubst σ hA0)
    have hTnV0 : PerValid S (ListPerN S n (RA.res σ)) := perValid_listPerN n hAv0
    have hTnsV0 : PerValid S (ListPerN S (n + 1) (RA.res σ)) := perValid_listPerN (n + 1) hAv0
    obtain ⟨P1, hP1s0, hP1A0⟩ := hA1 DSub.id
    obtain ⟨P2, hP2s0, hP2A0⟩ := hA2 DSub.id
    rw [Ty.dsubst_id] at hP1s0 hP2s0
    rw [DSub.id_comp] at hP1A0 hP2A0
    have hLenMatch : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
        (ListPerN S (n + 1) (RA.res σ)).rel (DSub.lift τ) (t1.dsubst (DSub.lift τ)) (t2.dsubst (DSub.lift τ)) ∧
        (ListPerN S (n + 1) (RA.res σ)).rel (DSub.comp τ (DSub.single r)) ((t1.dsubst1 r).dsubst τ) (b1.dsubst τ) := by
      intro m τ hτ
      obtain ⟨nt, hnt⟩ := ht τ hτ
      obtain ⟨nbd, hnbd⟩ := hbd τ hτ
      have hnt_r := (perValid_listPerN nt hAv0).res (DSub.single (r.subst τ)) hnt
      rw [← Tm.dsubst1, ← Tm.dsubst1_dsubst] at hnt_r
      have h1 : nt = nbd := evalListLen_det (listPerN_evalListLen hnt_r).1 (listPerN_evalListLen hnbd).1
      have hbτ := hTnsV0.res τ (hTnsV0.refl_left hb)
      have h2 : nbd = n + 1 := evalListLen_det (listPerN_evalListLen hnbd).2 (listPerN_evalListLen hbτ).1
      subst h1; subst h2
      exact ⟨hnt, hnbd⟩
    -- Helpers: extract head and tail payloads via `listRec`
    have hExtractH : ∀ {m : Nat} {ρ : DSub (m + 1) (k + 1)} {C1 C2 : Ty (m + 1) 0} {u1 u2 h1 h2 r1 r2 : Tm (m + 1) 0},
        (RA.res σ).rel ρ h1 h2 →
        (∀ {p : Nat} (η : DSub p (m + 1)), ∃ vh1 vh2 vr1 vr2,
          Steps S (u1.dsubst η) (.cons vh1 vr1) ∧ Steps S (u2.dsubst η) (.cons vh2 vr2) ∧
          (RA.res σ).rel (DSub.comp η ρ) vh1 (h1.dsubst η) ∧
          (RA.res σ).rel (DSub.comp η ρ) vh2 (h2.dsubst η) ∧
          (ListPerN S n (RA.res σ)).rel (DSub.comp η ρ) vr1 (r1.dsubst η) ∧
          (ListPerN S n (RA.res σ)).rel (DSub.comp η ρ) vr2 (r2.dsubst η)) →
        (RA.res σ).rel ρ (.listRec C1.tshift .abort (.var 2) u1) (.listRec C2.tshift .abort (.var 2) u2) ∧
        (RA.res σ).rel ρ (.listRec C1.tshift .abort (.var 2) u1) h1 := by
      intro m ρ C1 C2 u1 u2 h1 h2 r1 r2 hh hu
      refine ⟨hAv0.coh_exp hh fun η => ?_, hAv0.coh_exp_left (hAv0.refl_left hh) fun η => ?_⟩
      · obtain ⟨vh1, vh2, vr1, vr2, hs1, hs2, hvh1, hvh2, _, _⟩ := hu η
        exact ⟨vh1, vh2,
          (steps_listRec hs1).trans (Steps.single (Step.listRec_cons _ _ _ _ _)),
          (steps_listRec hs2).trans (Steps.single (Step.listRec_cons _ _ _ _ _)), hvh1, hvh2⟩
      · obtain ⟨vh1, _, vr1, _, hs1, _, hvh1, _, _, _⟩ := hu η
        exact ⟨vh1, (steps_listRec hs1).trans (Steps.single (Step.listRec_cons _ _ _ _ _)), hvh1⟩
    have hExtractT : ∀ {m : Nat} {ρ : DSub (m + 1) (k + 1)} {C1 C2 : Ty (m + 1) 0} {u1 u2 h1 h2 r1 r2 : Tm (m + 1) 0},
        (ListPerN S n (RA.res σ)).rel ρ r1 r2 →
        (∀ {p : Nat} (η : DSub p (m + 1)), ∃ vh1 vh2 vr1 vr2,
          Steps S (u1.dsubst η) (.cons vh1 vr1) ∧ Steps S (u2.dsubst η) (.cons vh2 vr2) ∧
          (RA.res σ).rel (DSub.comp η ρ) vh1 (h1.dsubst η) ∧
          (RA.res σ).rel (DSub.comp η ρ) vh2 (h2.dsubst η) ∧
          (ListPerN S n (RA.res σ)).rel (DSub.comp η ρ) vr1 (r1.dsubst η) ∧
          (ListPerN S n (RA.res σ)).rel (DSub.comp η ρ) vr2 (r2.dsubst η)) →
        (ListPerN S n (RA.res σ)).rel ρ (.listRec (Ty.list C1).tshift .nil (.var 1) u1) (.listRec (Ty.list C2).tshift .nil (.var 1) u2) ∧
        (ListPerN S n (RA.res σ)).rel ρ (.listRec (Ty.list C1).tshift .nil (.var 1) u1) r1 := by
      intro m ρ C1 C2 u1 u2 h1 h2 r1 r2 hr hu
      refine ⟨hTnV0.coh_exp hr fun η => ?_, hTnV0.coh_exp_left (hTnV0.refl_left hr) fun η => ?_⟩
      · obtain ⟨vh1, vh2, vr1, vr2, hs1, hs2, _, _, hvr1, hvr2⟩ := hu η
        exact ⟨vr1, vr2,
          (steps_listRec hs1).trans (Steps.single (Step.listRec_cons _ _ _ _ _)),
          (steps_listRec hs2).trans (Steps.single (Step.listRec_cons _ _ _ _ _)), hvr1, hvr2⟩
      · obtain ⟨vh1, _, vr1, _, hs1, _, _, _, hvr1, _⟩ := hu η
        exact ⟨vr1, (steps_listRec hs1).trans (Steps.single (Step.listRec_cons _ _ _ _ _)), hvr1⟩
    have hConsOk : ∀ {m : Nat} {ρ : DSub m (k + 1)} {x1 x2 y1 y2 : Tm m 0},
        (RA.res σ).rel ρ x1 x2 → (ListPerN S n (RA.res σ)).rel ρ y1 y2 →
        (ListPerN S (n + 1) (RA.res σ)).rel ρ (.cons x1 y1) (.cons x2 y2) :=
      fun hx hy => ⟨_, _, _, _, hx, hy, fun η =>
        ⟨_, _, _, _, .refl, .refl,
          hAv0.res η (hAv0.refl_left hx), hAv0.res η (hAv0.refl_right hx),
          hTnV0.res η (hTnV0.refl_left hy), hTnV0.res η (hTnV0.refl_right hy)⟩⟩
    refine com_from_reduct hTnsV0 hφ
      (fun τ hτ => (hLenMatch τ hτ).1) hb (fun τ hτ => (hLenMatch τ hτ).2) fun _ _ => ?_
    obtain ⟨hb1, hb2, rb1, rb2, hhb, hrb, hstepb⟩ := hb
    have hTube : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
        ∃ ht1 ht2 rt1 rt2,
          (RA.res σ).rel (DSub.lift τ) ht1 ht2 ∧
          (ListPerN S n (RA.res σ)).rel (DSub.lift τ) rt1 rt2 ∧
          (∀ {p : Nat} (η : DSub p (m + 1)), ∃ vh1 vh2 vr1 vr2,
            Steps S ((t1.dsubst (DSub.lift τ)).dsubst η) (.cons vh1 vr1) ∧
            Steps S ((t2.dsubst (DSub.lift τ)).dsubst η) (.cons vh2 vr2) ∧
            (RA.res σ).rel (DSub.comp η (DSub.lift τ)) vh1 (ht1.dsubst η) ∧
            (RA.res σ).rel (DSub.comp η (DSub.lift τ)) vh2 (ht2.dsubst η) ∧
            (ListPerN S n (RA.res σ)).rel (DSub.comp η (DSub.lift τ)) vr1 (rt1.dsubst η) ∧
            (ListPerN S n (RA.res σ)).rel (DSub.comp η (DSub.lift τ)) vr2 (rt2.dsubst η)) ∧
          (RA.res σ).rel (DSub.comp τ (DSub.single r)) (ht1.dsubst1 (r.subst τ)) (hb1.dsubst τ) ∧
          (ListPerN S n (RA.res σ)).rel (DSub.comp τ (DSub.single r)) (rt1.dsubst1 (r.subst τ)) (rb1.dsubst τ) := by
      intro m τ hτ
      obtain ⟨ht1, ht2, rt1, rt2, hht, hrt, hstept⟩ := (hLenMatch τ hτ).1
      obtain ⟨hd1, hd2, rd1, rd2, hhd, hrd, hstepd⟩ := (hLenMatch τ hτ).2
      obtain ⟨vht1, _, vrt1, _, hst1, _, hvht1, _, hvrt1, _⟩ := hstept (DSub.single (r.subst τ))
      rw [← Tm.dsubst1, ← Tm.dsubst1_dsubst] at hst1
      rw [dsub_single_comp_lift] at hvht1 hvrt1
      obtain ⟨vhb1, _, vrb1, _, hsb1, _, hvhb1, _, hvrb1, _⟩ := hstepb τ
      obtain ⟨vhd1, vhd2, vrd1, vrd2, hsd1, hsd2, hvhd1, hvhd2, hvrd1, hvrd2⟩ := hstepd DSub.id
      rw [Tm.dsubst_id] at hsd1 hsd2; rw [DSub.id_comp, Tm.dsubst_id] at hvhd1 hvhd2 hvrd1 hvrd2
      cases steps_det_nf hst1 hsd1 not_step_cons not_step_cons
      cases steps_det_nf hsb1 hsd2 not_step_cons not_step_cons
      exact ⟨ht1, ht2, rt1, rt2, hht, hrt, hstept,
        hAv0.trans (hAv0.sym hvht1) (hAv0.trans hvhd1 (hAv0.trans hhd (hAv0.trans (hAv0.sym hvhd2) hvhb1))),
        hTnV0.trans (hTnV0.sym hvrt1) (hTnV0.trans hvrd1 (hTnV0.trans hrd (hTnV0.trans (hTnV0.sym hvrd2) hvrb1)))⟩
    let w1H : Tm k 0 := .com P1 r r' φ1 (.listRec P1.tshift .abort (.var 2) t1) hb1
    let w2H : Tm k 0 := .com P2 r r' φ2 (.listRec P2.tshift .abort (.var 2) t2) hb2
    let w1T : Tm k 0 := .com (.list P1) r r' φ1 (.listRec (Ty.list P1).tshift .nil (.var 1) t1) rb1
    let w2T : Tm k 0 := .com (.list P2) r r' φ2 (.listRec (Ty.list P2).tshift .nil (.var 1) t2) rb2
    have hRecTubeH : ∀ {m : Nat} (τ : DSub m k) (C1 C2 : Ty (m + 1) 0), CofSat τ φ1 →
        (RA.res σ).rel (DSub.lift τ)
          (.listRec C1.tshift .abort (.var 2) (t1.dsubst (DSub.lift τ)))
          (.listRec C2.tshift .abort (.var 2) (t2.dsubst (DSub.lift τ))) ∧
        (RA.res σ).rel (DSub.comp τ (DSub.single r))
          ((Tm.listRec C1.tshift .abort (.var 2) (t1.dsubst (DSub.lift τ))).dsubst1 (r.subst τ))
          (hb1.dsubst τ) := by
      intro m τ C1 C2 hτ
      obtain ⟨ht1, ht2, rt1, rt2, hht, _, hstept, hth, _⟩ := hTube τ hτ
      have ⟨h12, h1h⟩ := hExtractH (C1 := C1) (C2 := C2) (r1 := rt1) (r2 := rt2) hht hstept
      have h1hr := hAv0.res (DSub.single (r.subst τ)) h1h
      rw [dsub_single_comp_lift] at h1hr
      exact ⟨h12, hAv0.trans h1hr hth⟩
    have hRecTubeT : ∀ {m : Nat} (τ : DSub m k) (C1 C2 : Ty (m + 1) 0), CofSat τ φ1 →
        (ListPerN S n (RA.res σ)).rel (DSub.lift τ)
          (.listRec (Ty.list C1).tshift .nil (.var 1) (t1.dsubst (DSub.lift τ)))
          (.listRec (Ty.list C2).tshift .nil (.var 1) (t2.dsubst (DSub.lift τ))) ∧
        (ListPerN S n (RA.res σ)).rel (DSub.comp τ (DSub.single r))
          ((Tm.listRec (Ty.list C1).tshift .nil (.var 1) (t1.dsubst (DSub.lift τ))).dsubst1 (r.subst τ))
          (rb1.dsubst τ) := by
      intro m τ C1 C2 hτ
      obtain ⟨ht1, ht2, rt1, rt2, _, hrt, hstept, _, htr⟩ := hTube τ hτ
      have ⟨h12, h1r⟩ := hExtractT (C1 := C1) (C2 := C2) (h1 := ht1) (h2 := ht2) hrt hstept
      have h1rr := hTnV0.res (DSub.single (r.subst τ)) h1r
      rw [dsub_single_comp_lift] at h1rr
      exact ⟨h12, hTnV0.trans h1rr htr⟩
    have hwH : (RA.res σ).rel (DSub.single r') w1H w2H := by
      refine hKanA0 σ hP1A0 hP2A0 r r' φ1 φ2 _ _ hb1 hb2 hφ ?_ hhb ?_
      · intro m τ hτ
        have h0 := (hRecTubeH τ (P1.dsubst (DSub.lift τ)) (P2.dsubst (DSub.lift τ)) hτ).1
        simpa only [Tm.dsubst, Ty.tshift, Ty.dsubst_tren_comm, CubPer.res_rel] using h0
      · intro m τ hτ
        have h0 := (hRecTubeH τ (P1.dsubst (DSub.lift τ)) (P2.dsubst (DSub.lift τ)) hτ).2
        simpa only [Tm.dsubst, Tm.dsubst1_dsubst, Tm.dsubst1, Ty.tshift, Ty.dsubst_tren_comm,
          Ty.dsubst_comp, Tm.dsubst_comp, dsub_single_comp_lift, CubPer.res_rel, DSub.comp_assoc] using h0
    have hwT : (ListPerN S n (RA.res σ)).rel (DSub.single r') w1T w2T := by
      refine ih σ
        (fun ψ => ⟨P1.dsubst ψ, .refl, by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst ψ hP1A0⟩)
        (fun ψ => ⟨P2.dsubst ψ, .refl, by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst ψ hP2A0⟩)
        r r' φ1 φ2 _ _ rb1 rb2 hφ ?_ hrb ?_
      · intro m τ hτ
        have h0 := (hRecTubeT τ (P1.dsubst (DSub.lift τ)) (P2.dsubst (DSub.lift τ)) hτ).1
        exact ⟨n, by simpa only [Tm.dsubst, Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm] using h0⟩
      · intro m τ hτ
        have h0 := (hRecTubeT τ (P1.dsubst (DSub.lift τ)) (P2.dsubst (DSub.lift τ)) hτ).2
        exact ⟨n, by simpa only [Tm.dsubst, Ty.dsubst, Tm.dsubst1_dsubst, Tm.dsubst1, Ty.tshift,
          Ty.dsubst_tren_comm, Ty.dsubst_comp, Tm.dsubst_comp, dsub_single_comp_lift, DSub.comp_assoc] using h0⟩
    refine ⟨.cons w1H w1T, .cons w2H w2T, hConsOk hwH hwT, ?_, ?_, ?_⟩
    · -- Refl boundary `r.subst τ = r'.subst τ`
      intro m τ hrrτ
      have hd : DSub.comp τ (DSub.single r) = DSub.comp τ (DSub.single r') := by
        rw [dsub_comp_single, dsub_comp_single, hrrτ]
      have hhbτ := hAv0.res τ hhb; rw [hd] at hhbτ
      have hrbτ := hTnV0.res τ hrb; rw [hd] at hrbτ
      have hw1H_r := com_refl_eq hAv0 (A := P1.dsubst (DSub.lift τ)) (φ := φ1.dsubst τ)
        (t := (Tm.listRec P1.tshift .abort (.var 2) t1).dsubst (DSub.lift τ)) hrrτ (hAv0.refl_left hhbτ)
      have hw2H_r := com_refl_eq hAv0 (A := P2.dsubst (DSub.lift τ)) (φ := φ2.dsubst τ)
        (t := (Tm.listRec P2.tshift .abort (.var 2) t2).dsubst (DSub.lift τ)) hrrτ (hAv0.refl_right hhbτ)
      have hw1T_r := com_refl_eq hTnV0 (A := (Ty.list P1).dsubst (DSub.lift τ)) (φ := φ1.dsubst τ)
        (t := (Tm.listRec (Ty.list P1).tshift .nil (.var 1) t1).dsubst (DSub.lift τ)) hrrτ (hTnV0.refl_left hrbτ)
      have hw2T_r := com_refl_eq hTnV0 (A := (Ty.list P2).dsubst (DSub.lift τ)) (φ := φ2.dsubst τ)
        (t := (Tm.listRec (Ty.list P2).tshift .nil (.var 1) t2).dsubst (DSub.lift τ)) hrrτ (hTnV0.refl_right hrbτ)
      refine ⟨⟨hb1.dsubst τ, w1H.dsubst τ, rb1.dsubst τ, w1T.dsubst τ,
                hAv0.sym hw1H_r, hTnV0.sym hw1T_r, fun η => ?_⟩,
              ⟨hb2.dsubst τ, w2H.dsubst τ, rb2.dsubst τ, w2T.dsubst τ,
                hAv0.sym hw2H_r, hTnV0.sym hw2T_r, fun η => ?_⟩⟩
      · obtain ⟨vh1, _, vr1, _, hs1, _, hvh1, _, hvr1, _⟩ := hstepb (DSub.comp η τ)
        rw [← Tm.dsubst_comp] at hs1; rw [← DSub.comp_assoc, hd, ← Tm.dsubst_comp] at hvh1 hvr1
        exact ⟨vh1, (w1H.dsubst τ).dsubst η, vr1, (w1T.dsubst τ).dsubst η, hs1, .refl,
          hvh1, hAv0.res η (hAv0.refl_left hw1H_r), hvr1, hTnV0.res η (hTnV0.refl_left hw1T_r)⟩
      · obtain ⟨_, vh2, _, vr2, _, hs2, _, hvh2, _, hvr2⟩ := hstepb (DSub.comp η τ)
        rw [← Tm.dsubst_comp] at hs2; rw [← DSub.comp_assoc, hd, ← Tm.dsubst_comp] at hvh2 hvr2
        exact ⟨vh2, (w2H.dsubst τ).dsubst η, vr2, (w2T.dsubst τ).dsubst η, hs2, .refl,
          hvh2, hAv0.res η (hAv0.refl_left hw2H_r), hvr2, hTnV0.res η (hTnV0.refl_left hw2T_r)⟩
    · -- Face boundary `CofSat τ φ1`
      intro m τ hτ
      obtain ⟨ht1, ht2, rt1, rt2, hht, hrt, hstept, _, _⟩ := hTube τ hτ
      have ⟨h12H, h1h⟩ := hExtractH (C1 := P1.dsubst (DSub.lift τ)) (C2 := P2.dsubst (DSub.lift τ)) (r1 := rt1) (r2 := rt2) hht hstept
      have ⟨h12T, h1r⟩ := hExtractT (C1 := P1.dsubst (DSub.lift τ)) (C2 := P2.dsubst (DSub.lift τ)) (h1 := ht1) (h2 := ht2) hrt hstept
      have hw1H_f : (RA.res σ).rel (DSub.comp τ (DSub.single r')) (w1H.dsubst τ) (ht1.dsubst1 (r'.subst τ)) := by
        have htr1 := hAv0.res (DSub.single (r'.subst τ)) (hAv0.refl_left h12H)
        rw [dsub_single_comp_lift] at htr1
        have hface : (RA.res σ).rel (DSub.comp τ (DSub.single r')) (w1H.dsubst τ)
            ((Tm.listRec P1.tshift .abort (.var 2) t1).dsubst (DSub.lift τ) |>.dsubst1 (r'.subst τ)) := by
          refine com_face_eq hAv0 ((cofEvalId_iff _).mp ((cofEvalId_dsubst_iff τ φ1).mpr hτ))
            (by simpa only [Tm.dsubst, Tm.dsubst1, Ty.tshift, Ty.dsubst_tren_comm] using htr1) fun ρ hrrρ => ?_
          have hρτ := cofSat_mono ρ τ φ1 hτ
          have hrr_eq : r.subst (DSub.comp ρ τ) = r'.subst (DSub.comp ρ τ) := by
            rw [← Dim.subst_comp, ← Dim.subst_comp]; exact hrrρ
          have hrt0 := (hRecTubeH (DSub.comp ρ τ) (P1.dsubst (DSub.lift (DSub.comp ρ τ)))
            (P2.dsubst (DSub.lift (DSub.comp ρ τ))) hρτ).2
          have hd' : DSub.comp (DSub.comp ρ τ) (DSub.single r) =
              DSub.comp ρ (DSub.comp τ (DSub.single r')) := by
            rw [dsub_comp_single, hrr_eq, ← dsub_comp_single, DSub.comp_assoc]
          rw [hd', hrr_eq] at hrt0
          have hsym := hAv0.sym hrt0
          simpa only [Tm.dsubst, Tm.dsubst1_dsubst, Tm.dsubst1, Tm.dsubst_comp, DSub.lift_comp,
            Ty.tshift, Ty.dsubst_tren_comm, Ty.dsubst_comp, Dim.subst_comp, dsub_single_comp_lift,
            DSub.comp_assoc] using hsym
        have h1hr' := hAv0.res (DSub.single (r'.subst τ)) h1h
        rw [dsub_single_comp_lift] at h1hr'
        have hface' : (RA.res σ).rel (DSub.comp τ (DSub.single r')) (w1H.dsubst τ)
            ((Tm.listRec (P1.dsubst (DSub.lift τ)).tshift .abort (.var 2) (t1.dsubst (DSub.lift τ))).dsubst1 (r'.subst τ)) := by
          simpa only [Tm.dsubst, Tm.dsubst1, Ty.tshift, Ty.dsubst_tren_comm] using hface
        exact hAv0.trans hface' h1hr'
      have hw2H_f : (RA.res σ).rel (DSub.comp τ (DSub.single r')) (w2H.dsubst τ) (ht2.dsubst1 (r'.subst τ)) := by
        have h12' := hAv0.res (DSub.single (r'.subst τ)) hht
        rw [dsub_single_comp_lift] at h12'
        exact hAv0.trans (hAv0.sym (hAv0.res τ hwH)) (hAv0.trans hw1H_f h12')
      have hw1T_f : (ListPerN S n (RA.res σ)).rel (DSub.comp τ (DSub.single r')) (w1T.dsubst τ) (rt1.dsubst1 (r'.subst τ)) := by
        have htr1 := hTnV0.res (DSub.single (r'.subst τ)) (hTnV0.refl_left h12T)
        rw [dsub_single_comp_lift] at htr1
        have hface : (ListPerN S n (RA.res σ)).rel (DSub.comp τ (DSub.single r')) (w1T.dsubst τ)
            ((Tm.listRec (Ty.list P1).tshift .nil (.var 1) t1).dsubst (DSub.lift τ) |>.dsubst1 (r'.subst τ)) := by
          refine com_face_eq hTnV0 ((cofEvalId_iff _).mp ((cofEvalId_dsubst_iff τ φ1).mpr hτ))
            (by simpa only [Tm.dsubst, Ty.dsubst, Tm.dsubst1, Ty.tshift, Ty.dsubst_tren_comm] using htr1) fun ρ hrrρ => ?_
          have hρτ := cofSat_mono ρ τ φ1 hτ
          have hrr_eq : r.subst (DSub.comp ρ τ) = r'.subst (DSub.comp ρ τ) := by
            rw [← Dim.subst_comp, ← Dim.subst_comp]; exact hrrρ
          have hrt0 := (hRecTubeT (DSub.comp ρ τ) (P1.dsubst (DSub.lift (DSub.comp ρ τ)))
            (P2.dsubst (DSub.lift (DSub.comp ρ τ))) hρτ).2
          have hd' : DSub.comp (DSub.comp ρ τ) (DSub.single r) =
              DSub.comp ρ (DSub.comp τ (DSub.single r')) := by
            rw [dsub_comp_single, hrr_eq, ← dsub_comp_single, DSub.comp_assoc]
          rw [hd', hrr_eq] at hrt0
          have hsym := hTnV0.sym hrt0
          simpa only [Tm.dsubst, Ty.dsubst, Tm.dsubst1_dsubst, Tm.dsubst1, Tm.dsubst_comp, DSub.lift_comp,
            Ty.tshift, Ty.dsubst_tren_comm, Ty.dsubst_comp, Dim.subst_comp, dsub_single_comp_lift,
            DSub.comp_assoc] using hsym
        have h1rr' := hTnV0.res (DSub.single (r'.subst τ)) h1r
        rw [dsub_single_comp_lift] at h1rr'
        have hface' : (ListPerN S n (RA.res σ)).rel (DSub.comp τ (DSub.single r')) (w1T.dsubst τ)
            ((Tm.listRec (Ty.list (P1.dsubst (DSub.lift τ))).tshift .nil (.var 1) (t1.dsubst (DSub.lift τ))).dsubst1 (r'.subst τ)) := by
          simpa only [Tm.dsubst, Ty.dsubst, Tm.dsubst1, Ty.tshift, Ty.dsubst_tren_comm] using hface
        exact hTnV0.trans hface' h1rr'
      have hw2T_f : (ListPerN S n (RA.res σ)).rel (DSub.comp τ (DSub.single r')) (w2T.dsubst τ) (rt2.dsubst1 (r'.subst τ)) := by
        have h12' := hTnV0.res (DSub.single (r'.subst τ)) hrt
        rw [dsub_single_comp_lift] at h12'
        exact hTnV0.trans (hTnV0.sym (hTnV0.res τ hwT)) (hTnV0.trans hw1T_f h12')
      refine ⟨⟨ht1.dsubst1 (r'.subst τ), w1H.dsubst τ, rt1.dsubst1 (r'.subst τ), w1T.dsubst τ,
                hAv0.sym hw1H_f, hTnV0.sym hw1T_f, fun η => ?_⟩,
              ⟨ht2.dsubst1 (r'.subst τ), w2H.dsubst τ, rt2.dsubst1 (r'.subst τ), w2T.dsubst τ,
                hAv0.sym hw2H_f, hTnV0.sym hw2T_f, fun η => ?_⟩⟩
      · obtain ⟨vh1, _, vr1, _, hs1, _, hvh1, _, hvr1, _⟩ := hstept (DSub.comp η (DSub.single (r'.subst τ)))
        rw [← Tm.dsubst_comp, ← Tm.dsubst1, ← Tm.dsubst1_dsubst] at hs1
        rw [← DSub.comp_assoc, dsub_single_comp_lift, ← Tm.dsubst_comp, ← Tm.dsubst1] at hvh1 hvr1
        exact ⟨vh1, (w1H.dsubst τ).dsubst η, vr1, (w1T.dsubst τ).dsubst η, hs1, .refl,
          hvh1, hAv0.res η (hAv0.refl_left hw1H_f), hvr1, hTnV0.res η (hTnV0.refl_left hw1T_f)⟩
      · obtain ⟨_, vh2, _, vr2, _, hs2, _, hvh2, _, hvr2⟩ := hstept (DSub.comp η (DSub.single (r'.subst τ)))
        rw [← Tm.dsubst_comp, ← Tm.dsubst1, ← Tm.dsubst1_dsubst] at hs2
        rw [← DSub.comp_assoc, dsub_single_comp_lift, ← Tm.dsubst_comp, ← Tm.dsubst1] at hvh2 hvr2
        exact ⟨vh2, (w2H.dsubst τ).dsubst η, vr2, (w2T.dsubst τ).dsubst η, hs2, .refl,
          hvh2, hAv0.res η (hAv0.refl_left hw2H_f), hvr2, hTnV0.res η (hTnV0.refl_left hw2T_f)⟩
    · -- Open step `r.subst τ ≠ r'.subst τ ∧ ¬ CofSat τ φ1`
      intro m τ hrrτ hφτ
      have hφτ2 : ¬ CofSat τ φ2 := fun hc => hφτ ((hφ τ).mpr hc)
      have hf1 := (cofEvalId_dsubst_false_iff τ φ1).mpr hφτ
      have hf2 := (cofEvalId_dsubst_false_iff τ φ2).mpr hφτ2
      obtain ⟨P1', hP1's, hP1'_A1⟩ := hA1 (DSub.lift τ)
      obtain ⟨P2', hP2's, hP2'_A2⟩ := hA2 (DSub.lift τ)
      obtain ⟨vhb1, vhb2, vrb1, vrb2, hsb1, hsb2, hvhb1, hvhb2, hvrb1, hvrb2⟩ := hstepb τ
      have hP1τ_A2 : SemTyAt S l (P1.dsubst (DSub.lift τ)) (A20.dsubst (DSub.comp (DSub.lift τ) σ))
          (RA.res (DSub.comp (DSub.lift τ) σ)) := by
        have h0 := semTyAt_dsubst (DSub.lift τ) hP1A0
        rw [Ty.dsubst_comp, CubPer.res_comp] at h0
        exact semTyAt_trans h0 (semTyAt_dsubst (DSub.comp (DSub.lift τ) σ) hA0)
      have hP2τ_A1 : SemTyAt S l (P2.dsubst (DSub.lift τ)) (A10.dsubst (DSub.comp (DSub.lift τ) σ))
          (RA.res (DSub.comp (DSub.lift τ) σ)) := by
        have h0 := semTyAt_dsubst (DSub.lift τ) hP2A0
        rw [Ty.dsubst_comp, CubPer.res_comp] at h0
        exact semTyAt_trans h0 (semTyAt_sym (semTyAt_dsubst (DSub.comp (DSub.lift τ) σ) hA0))
      have hStep1 : Steps S ((Tm.com A1 r r' φ1 t1 b1).dsubst τ)
          (.cons (.com P1' (r.subst τ) (r'.subst τ) (φ1.dsubst τ)
                    (.listRec P1'.tshift .abort (.var 2) (t1.dsubst (DSub.lift τ))) vhb1)
                 (.com (.list P1') (r.subst τ) (r'.subst τ) (φ1.dsubst τ)
                    (.listRec (Ty.list P1').tshift .nil (.var 1) (t1.dsubst (DSub.lift τ))) vrb1)) :=
        ((steps_com_ty hrrτ hf1 hP1's).trans (steps_com_list hrrτ hf1 hsb1)).trans
          (Steps.single (Step.com_list_cons _ _ _ _ _ _ _ hrrτ hf1))
      have hStep2 : Steps S ((Tm.com A2 r r' φ2 t2 b2).dsubst τ)
          (.cons (.com P2' (r.subst τ) (r'.subst τ) (φ2.dsubst τ)
                    (.listRec P2'.tshift .abort (.var 2) (t2.dsubst (DSub.lift τ))) vhb2)
                 (.com (.list P2') (r.subst τ) (r'.subst τ) (φ2.dsubst τ)
                    (.listRec (Ty.list P2').tshift .nil (.var 1) (t2.dsubst (DSub.lift τ))) vrb2)) :=
        ((steps_com_ty hrrτ hf2 hP2's).trans (steps_com_list hrrτ hf2 hsb2)).trans
          (Steps.single (Step.com_list_cons _ _ _ _ _ _ _ hrrτ hf2))
      have hEq1H : (RA.res σ).rel (DSub.comp τ (DSub.single r'))
          (.com P1' (r.subst τ) (r'.subst τ) (φ1.dsubst τ)
            (.listRec P1'.tshift .abort (.var 2) (t1.dsubst (DSub.lift τ))) vhb1)
          (w1H.dsubst τ) := by
        have h0 := hKanA0 (DSub.comp (DSub.lift τ) σ) hP1'_A1 hP1τ_A2
          (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (φ1.dsubst τ)
          (.listRec P1'.tshift .abort (.var 2) (t1.dsubst (DSub.lift τ)))
          (.listRec (P1.dsubst (DSub.lift τ)).tshift .abort (.var 2) (t1.dsubst (DSub.lift τ)))
          vhb1 (hb1.dsubst τ)
          (fun _ => Iff.rfl)
          (fun ρ hρ => by
            rw [cofSat_dsubst] at hρ
            have hrt1 := (hRecTubeH (DSub.comp ρ τ) (P1'.dsubst (DSub.lift ρ))
              (P2.dsubst (DSub.lift (DSub.comp ρ τ))) hρ).1
            have hrt2 := (hRecTubeH (DSub.comp ρ τ) ((P1.dsubst (DSub.lift τ)).dsubst (DSub.lift ρ))
              (P2.dsubst (DSub.lift (DSub.comp ρ τ))) hρ).1
            have h11 := hAv0.trans hrt1 (hAv0.sym hrt2)
            simpa only [Tm.dsubst, Tm.dsubst_comp, DSub.lift_comp, Ty.tshift, Ty.dsubst_tren_comm,
              CubPer.res_rel, DSub.comp_assoc] using h11)
          (by simpa only [CubPer.res_rel, DSub.comp_assoc, dsub_single_comp_lift] using hvhb1)
          (fun ρ hρ => by
            rw [cofSat_dsubst] at hρ
            have hrt := (hRecTubeH (DSub.comp ρ τ) (P1'.dsubst (DSub.lift ρ))
              (P2.dsubst (DSub.lift (DSub.comp ρ τ))) hρ).2
            have hvbr := hAv0.res ρ hvhb1
            rw [DSub.comp_assoc, Tm.dsubst_comp] at hvbr
            have hfin := hAv0.trans hrt (hAv0.sym hvbr)
            simp only [Tm.dsubst, Tm.dsubst1, Tm.dsubst_comp,
              Ty.tshift, Ty.dsubst_tren_comm, Ty.dsubst_comp, CubPer.res_rel,
              DSub.comp_assoc, dsub_single_comp_lift] at hfin ⊢
            rw [← Dim.subst_comp, dsub_single_comp_lift] at hfin
            exact hfin)
        simpa only [w1H, Tm.dsubst, Ty.tshift, Ty.dsubst_tren_comm, CubPer.res_rel, DSub.comp_assoc,
          dsub_single_comp_lift] using h0
      have hEq2H : (RA.res σ).rel (DSub.comp τ (DSub.single r'))
          (.com P2' (r.subst τ) (r'.subst τ) (φ2.dsubst τ)
            (.listRec P2'.tshift .abort (.var 2) (t2.dsubst (DSub.lift τ))) vhb2)
          (w2H.dsubst τ) := by
        have h0 := hKanA0 (DSub.comp (DSub.lift τ) σ) hP2τ_A1 hP2'_A2
          (r.subst τ) (r'.subst τ) (φ2.dsubst τ) (φ2.dsubst τ)
          (.listRec (P2.dsubst (DSub.lift τ)).tshift .abort (.var 2) (t2.dsubst (DSub.lift τ)))
          (.listRec P2'.tshift .abort (.var 2) (t2.dsubst (DSub.lift τ)))
          (hb2.dsubst τ) vhb2
          (fun _ => Iff.rfl)
          (fun ρ hρ => by
            have hρ1 : CofSat (DSub.comp ρ τ) φ1 := (hφ _).mpr ((cofSat_dsubst ..).mp hρ)
            have hrt1 := (hRecTubeH (DSub.comp ρ τ) (P1.dsubst (DSub.lift (DSub.comp ρ τ)))
              ((P2.dsubst (DSub.lift τ)).dsubst (DSub.lift ρ)) hρ1).1
            have hrt2 := (hRecTubeH (DSub.comp ρ τ) (P1.dsubst (DSub.lift (DSub.comp ρ τ)))
              (P2'.dsubst (DSub.lift ρ)) hρ1).1
            have h22 := hAv0.trans (hAv0.sym hrt1) hrt2
            simpa only [Tm.dsubst, Tm.dsubst_comp, DSub.lift_comp, Ty.tshift, Ty.dsubst_tren_comm,
              CubPer.res_rel, DSub.comp_assoc] using h22)
          (by simpa only [CubPer.res_rel, DSub.comp_assoc, dsub_single_comp_lift] using hAv0.sym hvhb2)
          (fun ρ hρ => by
            have hρ1 : CofSat (DSub.comp ρ τ) φ1 := (hφ _).mpr ((cofSat_dsubst ..).mp hρ)
            have hrt1 := (hRecTubeH (DSub.comp ρ τ) (P1.dsubst (DSub.lift (DSub.comp ρ τ)))
              ((P2.dsubst (DSub.lift τ)).dsubst (DSub.lift ρ)) hρ1)
            have hrt1r := hAv0.res (DSub.single (r.subst (DSub.comp ρ τ))) hrt1.1
            rw [dsub_single_comp_lift] at hrt1r
            have hhbr := hAv0.res (DSub.comp ρ τ) hhb
            have hfin := hAv0.trans (hAv0.sym hrt1r) (hAv0.trans hrt1.2 hhbr)
            simpa only [Tm.dsubst, Tm.dsubst1_dsubst, Tm.dsubst1, Tm.dsubst_comp, DSub.lift_comp,
              Ty.tshift, Ty.dsubst_tren_comm, Ty.dsubst_comp, Dim.subst_comp, CubPer.res_rel,
              DSub.comp_assoc, dsub_single_comp_lift] using hfin)
        have h0' : (RA.res σ).rel (DSub.comp τ (DSub.single r')) (w2H.dsubst τ)
            (.com P2' (r.subst τ) (r'.subst τ) (φ2.dsubst τ)
              (.listRec P2'.tshift .abort (.var 2) (t2.dsubst (DSub.lift τ))) vhb2) := by
          simpa only [w2H, Tm.dsubst, Ty.tshift, Ty.dsubst_tren_comm, CubPer.res_rel, DSub.comp_assoc,
            dsub_single_comp_lift] using h0
        exact hAv0.sym h0'
      have hEq1T : (ListPerN S n (RA.res σ)).rel (DSub.comp τ (DSub.single r'))
          (.com (.list P1') (r.subst τ) (r'.subst τ) (φ1.dsubst τ)
            (.listRec (Ty.list P1').tshift .nil (.var 1) (t1.dsubst (DSub.lift τ))) vrb1)
          (w1T.dsubst τ) := by
        have h0 := ih (DSub.comp (DSub.lift τ) σ) (A1 := .list P1') (A2 := .list (P1.dsubst (DSub.lift τ)))
          (fun ψ => ⟨P1'.dsubst ψ, .refl, by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst ψ hP1'_A1⟩)
          (fun ψ => ⟨(P1.dsubst (DSub.lift τ)).dsubst ψ, .refl, by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst ψ hP1τ_A2⟩)
          (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (φ1.dsubst τ)
          (.listRec (Ty.list P1').tshift .nil (.var 1) (t1.dsubst (DSub.lift τ)))
          (.listRec (Ty.list (P1.dsubst (DSub.lift τ))).tshift .nil (.var 1) (t1.dsubst (DSub.lift τ)))
          vrb1 (rb1.dsubst τ)
          (fun _ => Iff.rfl)
          (fun ρ hρ => by
            rw [cofSat_dsubst] at hρ
            have hrt1 := (hRecTubeT (DSub.comp ρ τ) (P1'.dsubst (DSub.lift ρ))
              (P2.dsubst (DSub.lift (DSub.comp ρ τ))) hρ).1
            have hrt2 := (hRecTubeT (DSub.comp ρ τ) ((P1.dsubst (DSub.lift τ)).dsubst (DSub.lift ρ))
              (P2.dsubst (DSub.lift (DSub.comp ρ τ))) hρ).1
            have h11 := hTnV0.trans hrt1 (hTnV0.sym hrt2)
            refine ⟨n, ?_⟩
            rw [← CubPer.res_comp, ← listPerN_res]
            simpa only [Tm.dsubst, Ty.dsubst, Tm.dsubst_comp, DSub.lift_comp, Ty.tshift, Ty.dsubst_tren_comm,
              CubPer.res_rel, DSub.comp_assoc] using h11)
          (by
            rw [← CubPer.res_comp, ← listPerN_res]
            simpa only [CubPer.res_rel, DSub.comp_assoc, dsub_single_comp_lift] using hvrb1)
          (fun ρ hρ => by
            rw [cofSat_dsubst] at hρ
            have hrt := (hRecTubeT (DSub.comp ρ τ) (P1'.dsubst (DSub.lift ρ))
              (P2.dsubst (DSub.lift (DSub.comp ρ τ))) hρ).2
            have hvbr := hTnV0.res ρ hvrb1
            rw [DSub.comp_assoc, Tm.dsubst_comp] at hvbr
            have hfin := hTnV0.trans hrt (hTnV0.sym hvbr)
            refine ⟨n, ?_⟩
            rw [← CubPer.res_comp, ← listPerN_res]
            simp only [Tm.dsubst, Ty.dsubst, Tm.dsubst1, Tm.dsubst_comp,
              Ty.tshift, Ty.dsubst_tren_comm, Ty.dsubst_comp, CubPer.res_rel,
              DSub.comp_assoc, dsub_single_comp_lift] at hfin ⊢
            rw [← Dim.subst_comp, dsub_single_comp_lift] at hfin
            rw [← DSub.comp_assoc, dsub_single_comp_lift, DSub.comp_assoc]
            exact hfin)
        rw [← CubPer.res_comp, ← listPerN_res] at h0
        simpa only [w1T, Tm.dsubst, Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm, CubPer.res_rel, DSub.comp_assoc,
          dsub_single_comp_lift] using h0
      have hEq2T : (ListPerN S n (RA.res σ)).rel (DSub.comp τ (DSub.single r'))
          (.com (.list P2') (r.subst τ) (r'.subst τ) (φ2.dsubst τ)
            (.listRec (Ty.list P2').tshift .nil (.var 1) (t2.dsubst (DSub.lift τ))) vrb2)
          (w2T.dsubst τ) := by
        have h0 := ih (DSub.comp (DSub.lift τ) σ) (A1 := .list (P2.dsubst (DSub.lift τ))) (A2 := .list P2')
          (fun ψ => ⟨(P2.dsubst (DSub.lift τ)).dsubst ψ, .refl, by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst ψ hP2τ_A1⟩)
          (fun ψ => ⟨P2'.dsubst ψ, .refl, by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst ψ hP2'_A2⟩)
          (r.subst τ) (r'.subst τ) (φ2.dsubst τ) (φ2.dsubst τ)
          (.listRec (Ty.list (P2.dsubst (DSub.lift τ))).tshift .nil (.var 1) (t2.dsubst (DSub.lift τ)))
          (.listRec (Ty.list P2').tshift .nil (.var 1) (t2.dsubst (DSub.lift τ)))
          (rb2.dsubst τ) vrb2
          (fun _ => Iff.rfl)
          (fun ρ hρ => by
            have hρ1 : CofSat (DSub.comp ρ τ) φ1 := (hφ _).mpr ((cofSat_dsubst ..).mp hρ)
            have hrt1 := (hRecTubeT (DSub.comp ρ τ) (P1.dsubst (DSub.lift (DSub.comp ρ τ)))
              ((P2.dsubst (DSub.lift τ)).dsubst (DSub.lift ρ)) hρ1).1
            have hrt2 := (hRecTubeT (DSub.comp ρ τ) (P1.dsubst (DSub.lift (DSub.comp ρ τ)))
              (P2'.dsubst (DSub.lift ρ)) hρ1).1
            have h22 := hTnV0.trans (hTnV0.sym hrt1) hrt2
            refine ⟨n, ?_⟩
            rw [← CubPer.res_comp, ← listPerN_res]
            simpa only [Tm.dsubst, Ty.dsubst, Tm.dsubst_comp, DSub.lift_comp, Ty.tshift, Ty.dsubst_tren_comm,
              CubPer.res_rel, DSub.comp_assoc] using h22)
          (by
            rw [← CubPer.res_comp, ← listPerN_res]
            simpa only [CubPer.res_rel, DSub.comp_assoc, dsub_single_comp_lift] using hTnV0.sym hvrb2)
          (fun ρ hρ => by
            have hρ1 : CofSat (DSub.comp ρ τ) φ1 := (hφ _).mpr ((cofSat_dsubst ..).mp hρ)
            have hrt1 := (hRecTubeT (DSub.comp ρ τ) (P1.dsubst (DSub.lift (DSub.comp ρ τ)))
              ((P2.dsubst (DSub.lift τ)).dsubst (DSub.lift ρ)) hρ1)
            have hrt1r := hTnV0.res (DSub.single (r.subst (DSub.comp ρ τ))) hrt1.1
            rw [dsub_single_comp_lift] at hrt1r
            have hrbr := hTnV0.res (DSub.comp ρ τ) hrb
            have hfin := hTnV0.trans (hTnV0.sym hrt1r) (hTnV0.trans hrt1.2 hrbr)
            refine ⟨n, ?_⟩
            rw [← CubPer.res_comp, ← listPerN_res]
            simp only [Tm.dsubst, Ty.dsubst, Tm.dsubst1, Tm.dsubst_comp, DSub.lift_comp,
              Ty.tshift, Ty.dsubst_tren_comm, Ty.dsubst_comp, CubPer.res_rel,
              DSub.comp_assoc, dsub_single_comp_lift] at hfin ⊢
            rw [← DSub.comp_assoc, dsub_single_comp_lift, DSub.comp_assoc]
            exact hfin)
        rw [← CubPer.res_comp, ← listPerN_res] at h0
        have h0' : (ListPerN S n (RA.res σ)).rel (DSub.comp τ (DSub.single r')) (w2T.dsubst τ)
            (.com (.list P2') (r.subst τ) (r'.subst τ) (φ2.dsubst τ)
              (.listRec (Ty.list P2').tshift .nil (.var 1) (t2.dsubst (DSub.lift τ))) vrb2) := by
          simpa only [w2T, Tm.dsubst, Ty.dsubst, Ty.tshift, Ty.dsubst_tren_comm, CubPer.res_rel, DSub.comp_assoc,
            dsub_single_comp_lift] using h0
        exact hTnV0.sym h0'
      exact ⟨_, _, hStep1, hStep2, hConsOk hEq1H hEq1T, hConsOk hEq2H hEq2T⟩

/-- `List A` is `KanTy` given `KanTy` on the element type `A`. -/
theorem kanTy_list {S : Sig} {l d : Nat} {T1 T2 A10 A20 : Ty d 0} {RA : CubPer d}
    (hA0 : SemTyAt S l A10 A20 RA) (hKanA0 : KanTy S l A10 A20 RA)
    (hBr : ∀ {k : Nat} (ψ : DSub k d), ∃ X1 X2,
      TySteps S (T1.dsubst ψ) (.list X1) ∧ TySteps S (T2.dsubst ψ) (.list X2) ∧
      SemTyAt S l X1 (A10.dsubst ψ) (RA.res ψ) ∧ SemTyAt S l X2 (A20.dsubst ψ) (RA.res ψ)) :
    KanTy S l T1 T2 (ListPer S RA) := by
  intro k σ A1 A2 hA1 hA2 r r' φ1 φ2 t1 t2 b1 b2 hφ ht hb hbd
  rw [listPer_res] at hA1 hA2
  have hHead1 : ∀ {m : Nat} (ψ : DSub m (k + 1)), ∃ P1, TySteps S (A1.dsubst ψ) (.list P1) ∧
      SemTyAt S l P1 (A10.dsubst (DSub.comp ψ σ)) (RA.res (DSub.comp ψ σ)) := by
    intro m ψ
    obtain ⟨X1, _, hT1, _, hX1, _⟩ := hBr (DSub.comp ψ σ)
    have hA1ψ : SemTyAt S l (A1.dsubst ψ) (T1.dsubst (DSub.comp ψ σ)) (ListPer S (RA.res (DSub.comp ψ σ))) := by
      simpa only [listPer_res, Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst ψ hA1
    obtain ⟨P1, hP1s, hP1X⟩ := semTyAt_head_list hA1ψ hT1 (semTyAt_refl_left hX1)
    exact ⟨P1, hP1s, semTyAt_trans hP1X hX1⟩
  have hHead2 : ∀ {m : Nat} (ψ : DSub m (k + 1)), ∃ P2, TySteps S (A2.dsubst ψ) (.list P2) ∧
      SemTyAt S l P2 (A20.dsubst (DSub.comp ψ σ)) (RA.res (DSub.comp ψ σ)) := by
    intro m ψ
    obtain ⟨_, X2, _, hT2, _, hX2⟩ := hBr (DSub.comp ψ σ)
    have hA2ψ : SemTyAt S l (A2.dsubst ψ) (T2.dsubst (DSub.comp ψ σ)) (ListPer S (RA.res (DSub.comp ψ σ))) := by
      simpa only [listPer_res, Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst ψ hA2
    obtain ⟨P2, hP2s, hP2X⟩ := semTyAt_head_list hA2ψ hT2 (semTyAt_refl_left hX2)
    exact ⟨P2, hP2s, semTyAt_trans hP2X hX2⟩
  have hb' : (ListPer S (RA.res σ)).rel (DSub.single r) b1 b2 := by rw [← listPer_res]; exact hb
  obtain ⟨n, hbn⟩ := hb'
  have hFinal : (ListPerN S n (RA.res σ)).rel (DSub.single r') (.com A1 r r' φ1 t1 b1) (.com A2 r r' φ2 t2 b2) :=
    kanClosed_listPerN hA0 hKanA0 n σ hHead1 hHead2 r r' φ1 φ2 t1 t2 b1 b2 hφ
      (fun τ hτ => by rw [← listPer_res]; exact ht τ hτ)
      hbn
      (fun τ hτ => by rw [← listPer_res, CubPer.res_rel, ← DSub.comp_assoc]; exact hbd τ hτ)
  have hFinal' : (ListPer S (RA.res σ)).rel (DSub.single r') (.com A1 r r' φ1 t1 b1) (.com A2 r r' φ2 t2 b2) :=
    ⟨n, hFinal⟩
  rw [← listPer_res] at hFinal'; exact hFinal'

/-- Circle `S1` is `KanTy`. -/
theorem kanTy_s1 {S : Sig} {l d : Nat} {T1 T2 : Ty d 0}
    (h : ∀ {k : Nat} (ψ : DSub k d), TySteps S (T1.dsubst ψ) .s1 ∧ TySteps S (T2.dsubst ψ) .s1) :
    KanTy S l T1 T2 (S1Per S) := by
  intro k σ A1 A2 hA1 hA2 r r' φ1 φ2 t1 t2 b1 b2 hφ ht hb hbd
  refine com_from_reduct (RA := S1Per S (d := k + 1)) (perValid_s1 (d := k + 1)) hφ
    (fun τ hτ => ht τ hτ) hb (fun τ hτ => hbd τ hτ) fun hrr hφ0 => ?_
  have hf1 : cofEvalId φ1 = false := by
    cases hc : cofEvalId φ1 with
    | false => rfl
    | true => exact absurd ((cofEvalId_iff φ1).mp hc) hφ0
  have hbd2 : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
      S1Rel S ((t2.dsubst1 r).dsubst τ) (b2.dsubst τ) := fun τ hτ => by
    have ht12 : S1Rel S ((t1.dsubst1 r).dsubst τ) ((t2.dsubst1 r).dsubst τ) := by
      have h0 := (ht τ hτ).res (DSub.single (r.subst τ))
      simpa only [Tm.dsubst_comp, dsub_single_comp_lift, Tm.dsubst1] using h0
    exact ht12.sym.trans ((hbd τ hτ).trans (hb.res τ))
  have hw : S1Rel S (.com .s1 r r' φ1 t1 b1) (.com .s1 r r' φ2 t2 b2) :=
    S1Rel.com hrr hf1 hφ
      (fun τ s hτ => by
        have h0 := (ht τ hτ).res (DSub.single s)
        simpa only [Tm.dsubst_comp, ← dsubExt_id, dsubExt_comp_lift, DSub.id_comp] using h0)
      hb hbd hbd2
  refine ⟨.com .s1 r r' φ1 t1 b1, .com .s1 r r' φ2 t2 b2, hw, fun {m} τ hrrτ => ?_, fun {m} τ hφτ => ?_, fun {m} τ hrrτ hφτ => ?_⟩
  · have hb1_eq := com_refl_eq (perValid_s1 (d := m)) (A := .s1) (φ := φ1.dsubst τ)
      (t := t1.dsubst (DSub.lift τ)) (ψ := DSub.id) hrrτ (hb.res τ).refl_left
    have hb2_eq := com_refl_eq (perValid_s1 (d := m)) (A := .s1) (φ := φ2.dsubst τ)
      (t := t2.dsubst (DSub.lift τ)) (ψ := DSub.id) hrrτ (hb.res τ).refl_right
    exact ⟨hb1_eq.sym, hb2_eq.sym⟩
  · have hφτ2 := (hφ τ).mp hφτ
    have ht12τ : S1Rel S ((t1.dsubst1 r').dsubst τ) ((t2.dsubst1 r').dsubst τ) := by
      have h0 := (ht τ hφτ).res (DSub.single (r'.subst τ))
      simpa only [Tm.dsubst_comp, dsub_single_comp_lift, Tm.dsubst1] using h0
    have h1 := com_face_eq (perValid_s1 (d := m)) (A := .s1) (r := r.subst τ) (r' := r'.subst τ)
      (φ := φ1.dsubst τ) (t := t1.dsubst (DSub.lift τ)) (b := b1.dsubst τ) (ψ := DSub.id)
      ((cofSat_dsubst DSub.id τ φ1).mpr (by rwa [DSub.id_comp]))
      (by simpa only [S1Per, Tm.dsubst1_dsubst] using ht12τ.refl_left)
      (fun ρ hrrρ => by
        have hsatρ := cofSat_mono ρ τ φ1 hφτ
        have h0 := hbd (DSub.comp ρ τ) hsatρ
        have heqR : ((t1.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ)).dsubst ρ = (t1.dsubst1 r).dsubst (DSub.comp ρ τ) := by
          rw [Tm.dsubst1_dsubst, ← hrrρ, Tm.dsubst_comp, DSub.lift_comp, Dim.subst_comp, ← Tm.dsubst1_dsubst]
        rw [Tm.dsubst_comp, heqR]; exact h0.sym)
    have h2 := com_face_eq (perValid_s1 (d := m)) (A := .s1) (r := r.subst τ) (r' := r'.subst τ)
      (φ := φ2.dsubst τ) (t := t2.dsubst (DSub.lift τ)) (b := b2.dsubst τ) (ψ := DSub.id)
      ((cofSat_dsubst DSub.id τ φ2).mpr (by rwa [DSub.id_comp]))
      (by simpa only [S1Per, Tm.dsubst1_dsubst] using ht12τ.refl_right)
      (fun ρ hrrρ => by
        have hsatρ := cofSat_mono ρ τ φ1 hφτ
        have h0 := hbd2 (DSub.comp ρ τ) hsatρ
        have heqR : ((t2.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ)).dsubst ρ = (t2.dsubst1 r).dsubst (DSub.comp ρ τ) := by
          rw [Tm.dsubst1_dsubst, ← hrrρ, Tm.dsubst_comp, DSub.lift_comp, Dim.subst_comp, ← Tm.dsubst1_dsubst]
        rw [Tm.dsubst_comp, heqR]; exact h0.sym)
    simpa only [S1Per, Tm.dsubst, Ty.dsubst, Tm.dsubst1_dsubst] using And.intro h1.sym h2.sym
  · have hφτ2 : ¬ CofSat τ φ2 := fun hc => hφτ ((hφ τ).mpr hc)
    have hf1τ := (cofEvalId_dsubst_false_iff τ φ1).mpr hφτ
    have hf2τ := (cofEvalId_dsubst_false_iff τ φ2).mpr hφτ2
    exact ⟨(Tm.com .s1 r r' φ1 t1 b1).dsubst τ, (Tm.com .s1 r r' φ2 t2 b2).dsubst τ,
      steps_com_ty hrrτ hf1τ (semTyAt_head_s1 hA1 (h σ).1 (DSub.lift τ)),
      steps_com_ty hrrτ hf2τ (semTyAt_head_s1 hA2 (h σ).2 (DSub.lift τ)),
      (hw.res τ).refl_left, (hw.res τ).refl_right⟩

end Feijoa.Model
