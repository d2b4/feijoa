import Feijoa.Model.Universe

/-!
# Dependent Kan Composition (`com`, `fhcom`, `Glue`, `U l`) for the `F3` Cubical PER Model

Proves dependent Kan composition (`semTyAt_kanClosed` / `semTyAt_com`) across all 10 canonical
type formers of Fragment `F3` by outer induction on the universe level `l : Nat` and inner
structural induction (`SemTyStep.ind`) on the unified head-coherent semantic type relation
`SemTyAt S l A1 A2 RA`.

Strictly constructive (Mathlib-free, `[propext, Quot.sound]`, zero `Classical.choice`).
-/

namespace Feijoa.Model

open Feijoa.Syntax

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
    | (cases kan_det_nf_all_r (fun {_} => .u _) $h2 (by assumption) $hnf not_tyStep_u; done)
    | (cases tySteps_det_nf $h2 (by assumption) $hnf not_tyStep_sum; done)
    | (cases tySteps_det_nf $h2 (by assumption) $hnf not_tyStep_pi; done)
    | (cases tySteps_det_nf $h2 (by assumption) $hnf not_tyStep_sigma; done)
    | (cases tySteps_det_nf $h2 (by assumption) $hnf not_tyStep_pathP; done)
    | (cases kan_det_nf_glue $h2 (by assumption) $hnf (by assumption); done)
  ))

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

theorem semTyAt_head_u {S : Sig} {l d k j : Nat} {A T : Ty d 0} {R : CubPer d}
    (hAT : SemTyAt S l A T R) (hT : TySteps S T (.u j)) (ψ : DSub k d) :
    TySteps S (A.dsubst ψ) (.u j) := by
  cases hAT with
  | u j' _ h =>
    have h2 := (h DSub.id).2; rw [Ty.dsubst_id] at h2
    cases tySteps_det_nf hT h2 not_tyStep_u not_tyStep_u
    exact (h ψ).1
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
private theorem natPred_ok {S : Sig} {n d k : Nat} {ψ : DSub k d} {t1 t2 : Tm k 0}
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

/-! ## 4. Dependent Kan Composition for `Pi`, `Sigma`, and `PathP` -/

/-- Dimension substitution identity: `DSub.comp (DSub.single s.dshift) DSub.swap01 = DSub.lift (DSub.single s)`. -/
theorem dsub_single_dshift_swap01 {k : Nat} (s : Dim k) :
    DSub.comp (DSub.single s.dshift) DSub.swap01 = DSub.lift (DSub.single s) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · refine Fin.cases ?_ (fun l => ?_) j
    · rfl
    · rfl

/-- Dimension substitution identity: `DSub.comp (DSub.lift ρ) DSub.wk1 = DSub.lift (DSub.comp ρ DSub.shift)`. -/
theorem dsub_lift_comp_wk1 {m k : Nat} (ρ : DSub m (k + 1)) :
    DSub.comp (DSub.lift ρ) DSub.wk1 = DSub.lift (DSub.comp ρ DSub.shift) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · rfl

/-- `DSub.comp (DSub.single r) (DSub.comp (DSub.lift ρ) DSub.wk1) = DSub.comp (DSub.single r) (DSub.lift (DSub.comp ρ DSub.shift))`. -/
theorem dsub_single_lift_comp_wk1 {m k : Nat} (ρ : DSub m (k + 1)) (r : Dim m) :
    DSub.comp (DSub.single r) (DSub.comp (DSub.lift ρ) DSub.wk1) =
    DSub.comp (DSub.single r) (DSub.lift (DSub.comp ρ DSub.shift)) := by
  rw [dsub_lift_comp_wk1]

/-- `FamPer.at` commutes with restriction `CubPer.res`. -/
theorem famPer_at_res {d k m : Nat} (RB : FamPer d) (ψ : DSub k d) (τ : DSub m k) (a : Tm k 0) :
    (RB.at ψ a).res τ = RB.at (DSub.comp τ ψ) (a.dsubst τ) := by
  ext p ρ u1 u2
  simp only [CubPer.res_rel, FamPer.at_rel, DSub.comp_assoc, Tm.dsubst_comp]

/-- `Ty.tshift` cancelled by `TSub.single`. -/
theorem ty_tshift_tsubst_single {d : Nat} (A : Ty d 0) (u : Tm d 0) :
    A.tshift.tsubst (TSub.single u) = A :=
  Ty.tsubst1_tshift A u

/-- Substituting `s` into `Tm.coe (P.dsubst DSub.wk1) r.dshift (.var 0) u.dshift` yields `Tm.coe P r s u`. -/
theorem coe_wk1_dsubst1 {d : Nat} (P : Ty (d + 1) 0) (r s : Dim d) (u : Tm d 0) :
    (Tm.coe (P.dsubst DSub.wk1) r.dshift (.var 0) u.dshift).dsubst1 s =
    Tm.coe P r s u := by
  simp only [Tm.coe, Tm.dsubst1, Tm.dsubst, Ty.dsubst_comp, dsub_lift_single_wk1, Ty.dsubst_id,
    Dim.dshift, Dim.subst_comp, DSub.single_shift, Dim.subst_id, Dim.subst_var, Dim.subst_zero,
    Dim.subst_one, Cof.cbot, Cof.dsubst, Tm.dshift, Tm.dsubst_comp, Tm.dsubst_id]
  rfl

/-- Substituting `u` into the `lam`-body of `comPiReduct`. -/
theorem comPiReduct_body_tsubst1 {d : Nat} (P : Ty (d + 1) 0) (Q : Ty (d + 1) 1)
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) 0) (b u : Tm d 0) :
    (Tm.com (Q.tsubst (TSub.replace0 (Tm.coe (P.tshift.dsubst DSub.wk1) r'.dshift (.var 0) (.var 0))))
      r r' φ
      (.app t.tshift (Tm.coe (P.tshift.dsubst DSub.wk1) r'.dshift (.var 0) (.var 0)))
      (.app b.tshift (Tm.coe P.tshift r' r (.var 0)))).tsubst1 u =
    Tm.com (Q.tsubst1 (Tm.coe (P.dsubst DSub.wk1) r'.dshift (.var 0) u.dshift))
      r r' φ
      (.app t (Tm.coe (P.dsubst DSub.wk1) r'.dshift (.var 0) u.dshift))
      (.app b (Tm.coe P r' r u)) := by
  have h1 : (Tm.coe (P.tshift.dsubst DSub.wk1) r'.dshift (.var 0) (.var 0)).tsubst1 u.dshift =
      Tm.coe (P.dsubst DSub.wk1) r'.dshift (.var 0) u.dshift := by
    simp only [Tm.coe, Tm.tsubst1, Tm.tsubst, Ty.tshift, Ty.dsubst_tren_comm,
      tsub_dshift_single, TSub.single, Fin.cases_zero]
    rw [← Ty.tshift, ty_tshift_tsubst_single]
  have h2 : (Tm.coe P.tshift r' r (.var 0)).tsubst1 u = Tm.coe P r' r u := by
    simp only [Tm.coe, Tm.tsubst1, Tm.tsubst, tsub_dshift_single, TSub.single, Fin.cases_zero]
    rw [ty_tshift_tsubst_single]
  rw [Tm.tsubst1, Tm.tsubst, ty_tsubst_replace0_dshift_single, h1,
    Tm.tsubst, Tm.tsubst, tsub_dshift_single,
    ← Tm.tsubst1, ← Tm.tsubst1, Tm.tsubst1_tshift, h1,
    ← Tm.tsubst1, ← Tm.tsubst1, Tm.tsubst1_tshift, h2]

/-- Cast a `PiPer` relation along an equality of cube maps without unfolding `{m}`. -/
theorem piPer_rel_cast {d k : Nat} {RA : CubPer d} {RB : FamPer d} {ψ1 ψ2 : DSub k d}
    {f1 f2 : Tm k 0} (hψ : ψ1 = ψ2) (h : (PiPer RA RB).rel ψ1 f1 f2) :
    (PiPer RA RB).rel ψ2 f1 f2 :=
  hψ ▸ h

/-- `Pi` is `KanTy`. -/
theorem kanTy_pi {S : Sig} {l d : Nat} {T1 T2 A10 A20 : Ty d 0} {B10 B20 : Ty d 1}
    {RA : CubPer d} {RB : FamPer d}
    (hA0 : SemTyAt S l A10 A20 RA)
    (hB0 : ∀ {k : Nat} (ψ : DSub k d) {a1 a2 : Tm k 0}, RA.rel ψ a1 a2 →
      SemTyAt S l ((B10.dsubst ψ).tsubst1 a1) ((B20.dsubst ψ).tsubst1 a2) (RB.at ψ a1))
    (hKanA0 : KanTy S l A10 A20 RA)
    (hKanB0 : ∀ {k : Nat} (ψ : DSub k d) {a1 a2 : Tm k 0}, RA.rel ψ a1 a2 →
      KanTy S l ((B10.dsubst ψ).tsubst1 a1) ((B20.dsubst ψ).tsubst1 a2) (RB.at ψ a1))
    (hBr : ∀ {k : Nat} (ψ : DSub k d), ∃ (X1 X2 : Ty k 0) (Y1 Y2 : Ty k 1),
      TySteps S (T1.dsubst ψ) (.pi X1 Y1) ∧ TySteps S (T2.dsubst ψ) (.pi X2 Y2) ∧
      SemTyAt S l X1 (A10.dsubst ψ) (RA.res ψ) ∧ SemTyAt S l X2 (A20.dsubst ψ) (RA.res ψ) ∧
      (∀ {m : Nat} (τ : DSub m k) {a : Tm m 0}, (RA.res ψ).rel τ a a →
        SemTyAt S l ((Y1.dsubst τ).tsubst1 a) (((B10.dsubst ψ).dsubst τ).tsubst1 a) ((RB.res ψ).at τ a)) ∧
      (∀ {m : Nat} (τ : DSub m k) {a : Tm m 0}, (RA.res ψ).rel τ a a →
        SemTyAt S l ((Y2.dsubst τ).tsubst1 a) (((B20.dsubst ψ).dsubst τ).tsubst1 a) ((RB.res ψ).at τ a))) :
    KanTy S l T1 T2 (PiPer RA RB) := by
  have hAv0 : PerValid S RA := semTyAt_valid hA0
  have hBv0 : ∀ {k : Nat} {ψ : DSub k d} {a1 a2 : Tm k 0}, RA.rel ψ a1 a2 → PerValid S (RB.at ψ a1) :=
    fun ha => semTyAt_valid (hB0 _ ha)
  have hBeq0 : ∀ {k : Nat} {ψ : DSub k d} {a1 a2 : Tm k 0}, RA.rel ψ a1 a2 → RB.at ψ a1 = RB.at ψ a2 :=
    fun ha => semTyAt_unique_right (hB0 _ ha) (hB0 _ (hAv0.refl_right ha))
  have hPiv0 : PerValid S (PiPer RA RB) := perValid_pi hAv0 hBv0 hBeq0
  intro k σ A1 A2 hA1 hA2 r r' φ1 φ2 t1 t2 b1 b2 hφ ht hb hbd
  -- Helper: extract head decomposition of any `A ~ T1[ψ]` or `A ~ T2[ψ]`
  have hHead1Fn : ∀ {m : Nat} (ψ : DSub m d) {A : Ty m 0},
      SemTyAt S l A (T1.dsubst ψ) ((PiPer RA RB).res ψ) →
      ∃ (P : Ty m 0) (Q : Ty m 1), TySteps S A (.pi P Q) ∧
        SemTyAt S l P (A10.dsubst ψ) (RA.res ψ) ∧
        (∀ {p : Nat} (ρ : DSub p m) {a1 a2 : Tm p 0}, RA.rel (DSub.comp ρ ψ) a1 a2 →
          SemTyAt S l ((Q.dsubst ρ).tsubst1 a1) (((B10.dsubst ψ).dsubst ρ).tsubst1 a2)
            (RB.at (DSub.comp ρ ψ) a1)) := by
    intro m ψ A hA
    obtain ⟨X1, _, Y1, _, hT1s, _, hX1, _, hY1, _⟩ := hBr ψ
    obtain ⟨P, Q, hPs, hPX, hQY⟩ := semTyAt_head_pi hA hT1s (semTyAt_refl_left hX1)
      (fun {_} ρ {_} ha => semTyAt_refl_left (hY1 ρ ha))
    refine ⟨P, Q, hPs, semTyAt_trans hPX hX1, fun {_} ρ {a1 a2} ha => ?_⟩
    have h1 := hQY ρ (by simpa only [CubPer.res_rel] using ha)
    have h2 := hY1 ρ (by simpa only [CubPer.res_rel] using hAv0.refl_right ha)
    have hEq := hBeq0 ha
    have h1' : SemTyAt S l ((Q.dsubst ρ).tsubst1 a1) ((Y1.dsubst ρ).tsubst1 a2) (RB.at (DSub.comp ρ ψ) a1) := by
      simpa only [FamPer.res_at] using h1
    have h2' : SemTyAt S l ((Y1.dsubst ρ).tsubst1 a2) (((B10.dsubst ψ).dsubst ρ).tsubst1 a2) (RB.at (DSub.comp ρ ψ) a1) := by
      rw [hEq]; simpa only [FamPer.res_at] using h2
    exact semTyAt_trans h1' h2'
  have hHead2Fn : ∀ {m : Nat} (ψ : DSub m d) {A : Ty m 0},
      SemTyAt S l A (T2.dsubst ψ) ((PiPer RA RB).res ψ) →
      ∃ (P : Ty m 0) (Q : Ty m 1), TySteps S A (.pi P Q) ∧
        SemTyAt S l P (A20.dsubst ψ) (RA.res ψ) ∧
        (∀ {p : Nat} (ρ : DSub p m) {a1 a2 : Tm p 0}, RA.rel (DSub.comp ρ ψ) a1 a2 →
          SemTyAt S l ((Q.dsubst ρ).tsubst1 a1) (((B20.dsubst ψ).dsubst ρ).tsubst1 a2)
            (RB.at (DSub.comp ρ ψ) a1)) := by
    intro m ψ A hA
    obtain ⟨_, X2, _, Y2, _, hT2s, _, hX2, _, hY2⟩ := hBr ψ
    obtain ⟨P, Q, hPs, hPX, hQY⟩ := semTyAt_head_pi hA hT2s (semTyAt_refl_left hX2)
      (fun {_} ρ {_} ha => semTyAt_refl_left (hY2 ρ ha))
    refine ⟨P, Q, hPs, semTyAt_trans hPX hX2, fun {_} ρ {a1 a2} ha => ?_⟩
    have h1 := hQY ρ (by simpa only [CubPer.res_rel] using ha)
    have h2 := hY2 ρ (by simpa only [CubPer.res_rel] using hAv0.refl_right ha)
    have hEq := hBeq0 ha
    have h1' : SemTyAt S l ((Q.dsubst ρ).tsubst1 a1) ((Y2.dsubst ρ).tsubst1 a2) (RB.at (DSub.comp ρ ψ) a1) := by
      simpa only [FamPer.res_at] using h1
    have h2' : SemTyAt S l ((Y2.dsubst ρ).tsubst1 a2) (((B20.dsubst ψ).dsubst ρ).tsubst1 a2) (RB.at (DSub.comp ρ ψ) a1) := by
      rw [hEq]; simpa only [FamPer.res_at] using h2
    exact semTyAt_trans h1' h2'
  obtain ⟨P1, Q1, _, hP1, hQ1⟩ := hHead1Fn σ hA1
  obtain ⟨P2, Q2, _, hP2, hQ2⟩ := hHead2Fn σ hA2
  -- Core lemma: `comPiReduct` preserves `PiPer` for any semantically equal `(P1', Q1') ~ (P2', Q2')`
  have hReductOk :
      ∀ {m : Nat} (τ : DSub m k)
        (P1' P2' : Ty (m + 1) 0) (Q1' Q2' : Ty (m + 1) 1),
        SemTyAt S l P1' (A10.dsubst (DSub.comp (DSub.lift τ) σ)) (RA.res (DSub.comp (DSub.lift τ) σ)) →
        SemTyAt S l P2' (A20.dsubst (DSub.comp (DSub.lift τ) σ)) (RA.res (DSub.comp (DSub.lift τ) σ)) →
        (∀ {p : Nat} (ρ : DSub p (m + 1)) {a1 a2 : Tm p 0},
          RA.rel (DSub.comp ρ (DSub.comp (DSub.lift τ) σ)) a1 a2 →
          SemTyAt S l ((Q1'.dsubst ρ).tsubst1 a1)
            (((B10.dsubst (DSub.comp (DSub.lift τ) σ)).dsubst ρ).tsubst1 a2)
            (RB.at (DSub.comp ρ (DSub.comp (DSub.lift τ) σ)) a1)) →
        (∀ {p : Nat} (ρ : DSub p (m + 1)) {a1 a2 : Tm p 0},
          RA.rel (DSub.comp ρ (DSub.comp (DSub.lift τ) σ)) a1 a2 →
          SemTyAt S l ((Q2'.dsubst ρ).tsubst1 a1)
            (((B20.dsubst (DSub.comp (DSub.lift τ) σ)).dsubst ρ).tsubst1 a2)
            (RB.at (DSub.comp ρ (DSub.comp (DSub.lift τ) σ)) a1)) →
        (PiPer RA RB).rel (DSub.comp τ (DSub.comp (DSub.single r') σ))
          (comPiReduct P1' Q1' (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ))
          (comPiReduct P2' Q2' (r.subst τ) (r'.subst τ) (φ2.dsubst τ) (t2.dsubst (DSub.lift τ)) (b2.dsubst τ)) := by
    intro m τ P1' P2' Q1' Q2' hP1' hP2' hQ1' hQ2'
    refine lam_ok hBv0 ?_
    intro p ρ u1 u2 hu
    let τ' : DSub p k := DSub.comp ρ τ
    have hτ'_lift : DSub.comp (DSub.lift ρ) (DSub.lift τ) = DSub.lift τ' := DSub.lift_comp ρ τ
    have hσ' : DSub.comp (DSub.lift ρ) (DSub.comp (DSub.lift τ) σ) = DSub.comp (DSub.lift τ') σ := by
      rw [DSub.comp_assoc, hτ'_lift]
    have hP1ρ : SemTyAt S l (P1'.dsubst (DSub.lift ρ)) (A10.dsubst (DSub.comp (DSub.lift τ') σ))
        (RA.res (DSub.comp (DSub.lift τ') σ)) := by
      have h0 := semTyAt_dsubst (DSub.lift ρ) hP1'
      rwa [Ty.dsubst_comp, CubPer.res_comp, hσ'] at h0
    have hP2ρ : SemTyAt S l (P2'.dsubst (DSub.lift ρ)) (A20.dsubst (DSub.comp (DSub.lift τ') σ))
        (RA.res (DSub.comp (DSub.lift τ') σ)) := by
      have h0 := semTyAt_dsubst (DSub.lift ρ) hP2'
      rwa [Ty.dsubst_comp, CubPer.res_comp, hσ'] at h0
    let back1 : Tm (p + 1) 0 :=
      Tm.coe ((P1'.dsubst (DSub.lift ρ)).dsubst DSub.wk1) (r'.subst τ').dshift (.var 0) u1.dshift
    let back2 : Tm (p + 1) 0 :=
      Tm.coe ((P2'.dsubst (DSub.lift ρ)).dsubst DSub.wk1) (r'.subst τ').dshift (.var 0) u2.dshift
    let backAtR1 : Tm p 0 := Tm.coe (P1'.dsubst (DSub.lift ρ)) (r'.subst τ') (r.subst τ') u1
    let backAtR2 : Tm p 0 := Tm.coe (P2'.dsubst (DSub.lift ρ)) (r'.subst τ') (r.subst τ') u2
    have hBack : RA.rel (DSub.comp (DSub.lift τ') σ) back1 back2 := by
      have h0 := KanTy.coe (kanTy_dsubst (DSub.comp DSub.wk1 (DSub.comp (DSub.lift τ') σ)) hKanA0)
        (by
          have h1 := semTyAt_dsubst DSub.wk1 hP1ρ
          simp only [Ty.dsubst_comp, CubPer.res_comp] at h1
          exact h1)
        (by
          have h1 := semTyAt_dsubst DSub.wk1 hP2ρ
          simp only [Ty.dsubst_comp, CubPer.res_comp] at h1
          exact h1)
        (r'.subst τ').dshift (.var 0)
        (by
          have hu' : RA.rel (DSub.comp τ' (DSub.comp (DSub.single r') σ)) u1 u2 := by
            simpa only [τ', DSub.comp_assoc] using hu
          have h1 := hAv0.res DSub.shift hu'
          rw [CubPer.res_rel, DSub.comp_assoc, dsub_single_dshift_wk1, ← DSub.comp_assoc,
            DSub.comp_assoc (DSub.single _), dsub_single_comp_lift, ← DSub.comp_assoc]
          simpa only [Tm.dshift, DSub.comp_assoc] using h1)
      simpa only [back1, back2, Ty.dsubst_comp, Tm.dshift, CubPer.res_rel, DSub.comp_assoc,
        dsub_single_var0_wk1, DSub.id_comp] using h0
    have hBack_r : back1.dsubst1 (r.subst τ') = backAtR1 ∧ back2.dsubst1 (r.subst τ') = backAtR2 :=
      ⟨coe_wk1_dsubst1 _ _ _ _, coe_wk1_dsubst1 _ _ _ _⟩
    have hBackAtR : RA.rel (DSub.comp τ' (DSub.comp (DSub.single r) σ)) backAtR1 backAtR2 := by
      have h0 := hAv0.res (DSub.single (r.subst τ')) hBack
      rw [← Tm.dsubst1, ← Tm.dsubst1, hBack_r.1, hBack_r.2,
        DSub.comp_assoc, dsub_single_comp_lift, ← DSub.comp_assoc] at h0
      exact h0
    have hBack_r' : RA.rel (DSub.comp τ' (DSub.comp (DSub.single r') σ)) (back1.dsubst1 (r'.subst τ')) u1 := by
      rw [coe_wk1_dsubst1]
      exact com_refl_eq hAv0 rfl (hAv0.refl_left (by simpa only [τ', DSub.comp_assoc] using hu))
    have hCom : (RB.at (DSub.comp (DSub.lift τ') σ) back1).rel (DSub.single (r'.subst τ'))
        (.com ((Q1'.dsubst (DSub.lift ρ)).tsubst1 back1) (r.subst τ') (r'.subst τ') (φ1.dsubst τ')
          (.app (t1.dsubst (DSub.lift τ')) back1) (.app (b1.dsubst τ') backAtR1))
        (.com ((Q2'.dsubst (DSub.lift ρ)).tsubst1 back2) (r.subst τ') (r'.subst τ') (φ2.dsubst τ')
          (.app (t2.dsubst (DSub.lift τ')) back2) (.app (b2.dsubst τ') backAtR2)) := by
      refine KanTy.at_id (hKanB0 (DSub.comp (DSub.lift τ') σ) hBack)
        (by
          have h0 := hQ1' (DSub.lift ρ) (hAv0.refl_left (by rwa [hσ']))
          rwa [Ty.dsubst_comp, hσ'] at h0)
        (by
          have h0 := hQ2' (DSub.lift ρ) (hAv0.refl_right (by rwa [hσ']))
          rw [Ty.dsubst_comp, hσ'] at h0
          rw [hBeq0 hBack]; exact h0)
        (r.subst τ') (r'.subst τ') (φ1.dsubst τ') (φ2.dsubst τ')
        (.app (t1.dsubst (DSub.lift τ')) back1) (.app (t2.dsubst (DSub.lift τ')) back2)
        (.app (b1.dsubst τ') backAtR1) (.app (b2.dsubst τ') backAtR2)
        (fun η => by rw [cofSat_dsubst, cofSat_dsubst]; exact hφ (DSub.comp η τ'))
        (fun η hη => by
          rw [cofSat_dsubst] at hη
          have hbr := hAv0.res (DSub.lift η) hBack
          rw [DSub.comp_assoc, DSub.lift_comp] at hbr
          have happ := app_ok (ht (DSub.comp η τ') hη) hbr
          simpa only [Tm.dsubst, Tm.dsubst_comp, DSub.lift_comp, FamPer.at_rel,
            DSub.id_comp, Tm.dsubst_id, DSub.comp_assoc] using happ)
        (by
          have happ := app_ok (hPiv0.res τ' hb) hBackAtR
          have hEqR : (RB.at (DSub.comp (DSub.lift τ') σ) back1).rel (DSub.single (r.subst τ'))
              (.app (b1.dsubst τ') backAtR1) (.app (b2.dsubst τ') backAtR2) ↔
              (RB.at (DSub.comp τ' (DSub.comp (DSub.single r) σ)) backAtR1).rel DSub.id
              (.app (b1.dsubst τ') backAtR1) (.app (b2.dsubst τ') backAtR2) := by
            simp only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id, DSub.comp_assoc, dsub_single_comp_lift]
            rw [← Tm.dsubst1, hBack_r.1]
          exact hEqR.mpr happ)
        (fun η hη => by
          rw [cofSat_dsubst] at hη
          have hbr := hAv0.res η hBackAtR
          rw [DSub.comp_assoc] at hbr
          have happ := app_ok (hbd (DSub.comp η τ') hη) (hAv0.refl_left hbr)
          have hGoalSub : DSub.comp (DSub.comp η (DSub.single (r.subst τ'))) (DSub.comp (DSub.lift τ') σ) =
              DSub.comp (DSub.comp η τ') (DSub.comp (DSub.single r) σ) := by
            rw [← DSub.comp_assoc, DSub.comp_assoc (DSub.single _), dsub_single_comp_lift,
              ← DSub.comp_assoc, DSub.comp_assoc]
          have hback_eq : (back1.dsubst1 (r.subst τ')).dsubst η = backAtR1.dsubst η := by rw [hBack_r.1]
          have hback_eq2 : back1.dsubst (DSub.comp η (DSub.single (r.subst τ'))) = backAtR1.dsubst η := by
            rw [← Tm.dsubst_comp, ← Tm.dsubst1, hBack_r.1]
          simp only [Tm.dsubst, Tm.dsubst1, Tm.dsubst_comp, FamPer.at_rel, DSub.id_comp] at happ ⊢
          rw [hGoalSub, hback_eq2]
          simpa only [DSub.comp_assoc, dsub_single_comp_lift, hback_eq] using happ)
    -- Convert `RB.at ((lift τ') ∘ σ) back1` at `single (r'[τ'])` to `RB.at (ρ ∘ τ ∘ single r' ∘ σ) u1`
    have hCom' : (RB.at (DSub.comp τ' (DSub.comp (DSub.single r') σ)) (back1.dsubst1 (r'.subst τ'))).rel DSub.id
        (.com ((Q1'.dsubst (DSub.lift ρ)).tsubst1 back1) (r.subst τ') (r'.subst τ') (φ1.dsubst τ')
          (.app (t1.dsubst (DSub.lift τ')) back1) (.app (b1.dsubst τ') backAtR1))
        (.com ((Q2'.dsubst (DSub.lift ρ)).tsubst1 back2) (r.subst τ') (r'.subst τ') (φ2.dsubst τ')
          (.app (t2.dsubst (DSub.lift τ')) back2) (.app (b2.dsubst τ') backAtR2)) := by
      simp only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] at hCom ⊢
      rw [DSub.comp_assoc, dsub_single_comp_lift, ← DSub.comp_assoc, ← Tm.dsubst1] at hCom
      exact hCom
    rw [hBeq0 hBack_r'] at hCom'
    -- Match the exact substituted body of `comPiReduct`
    have hBody1 : ((Tm.com
          (Q1'.tsubst (TSub.replace0 (Tm.coe (P1'.tshift.dsubst DSub.wk1) (r'.subst τ).dshift (.var 0) (.var 0))))
          (r.subst τ) (r'.subst τ) (φ1.dsubst τ)
          (.app (t1.dsubst (DSub.lift τ)).tshift
            (Tm.coe (P1'.tshift.dsubst DSub.wk1) (r'.subst τ).dshift (.var 0) (.var 0)))
          (.app (b1.dsubst τ).tshift (Tm.coe P1'.tshift (r'.subst τ) (r.subst τ) (.var 0)))).dsubst ρ).tsubst1 u1 =
        .com ((Q1'.dsubst (DSub.lift ρ)).tsubst1 back1) (r.subst τ') (r'.subst τ') (φ1.dsubst τ')
          (.app (t1.dsubst (DSub.lift τ')) back1) (.app (b1.dsubst τ') backAtR1) := by
      have hd1 : (Tm.com
          (Q1'.tsubst (TSub.replace0 (Tm.coe (P1'.tshift.dsubst DSub.wk1) (r'.subst τ).dshift (.var 0) (.var 0))))
          (r.subst τ) (r'.subst τ) (φ1.dsubst τ)
          (.app (t1.dsubst (DSub.lift τ)).tshift
            (Tm.coe (P1'.tshift.dsubst DSub.wk1) (r'.subst τ).dshift (.var 0) (.var 0)))
          (.app (b1.dsubst τ).tshift (Tm.coe P1'.tshift (r'.subst τ) (r.subst τ) (.var 0)))).dsubst ρ =
        .com ((Q1'.dsubst (DSub.lift ρ)).tsubst
            (TSub.replace0 (Tm.coe ((P1'.dsubst (DSub.lift ρ)).tshift.dsubst DSub.wk1) (r'.subst τ').dshift (.var 0) (.var 0))))
          (r.subst τ') (r'.subst τ') (φ1.dsubst τ')
          (.app (t1.dsubst (DSub.lift τ')).tshift
            (Tm.coe ((P1'.dsubst (DSub.lift ρ)).tshift.dsubst DSub.wk1) (r'.subst τ').dshift (.var 0) (.var 0)))
          (.app (b1.dsubst τ').tshift (Tm.coe (P1'.dsubst (DSub.lift ρ)).tshift (r'.subst τ') (r.subst τ') (.var 0))) := by
        simp only [Tm.dsubst, Tm.coe, Ty.tshift, Tm.tshift, Ty.dsubst_tren_comm, Tm.dsubst_tren_comm,
          Ty.dsubst_comp, Tm.dsubst_comp, DSub.lift_wk1, DSub.lift_comp, Dim.subst_comp,
          Dim.subst_zero, Dim.subst_one, Dim.subst_var, Ty.tsubst_dsubst_comm, TSub.replace0_dsubst,
          Cof.cbot, Cof.dsubst, Cof.dsubst_comp, DSub.comp_assoc, dsub_lift_comp_shift, τ']
        rfl
      rw [hd1, comPiReduct_body_tsubst1]
    have hBody2 : ((Tm.com
          (Q2'.tsubst (TSub.replace0 (Tm.coe (P2'.tshift.dsubst DSub.wk1) (r'.subst τ).dshift (.var 0) (.var 0))))
          (r.subst τ) (r'.subst τ) (φ2.dsubst τ)
          (.app (t2.dsubst (DSub.lift τ)).tshift
            (Tm.coe (P2'.tshift.dsubst DSub.wk1) (r'.subst τ).dshift (.var 0) (.var 0)))
          (.app (b2.dsubst τ).tshift (Tm.coe P2'.tshift (r'.subst τ) (r.subst τ) (.var 0)))).dsubst ρ).tsubst1 u2 =
        .com ((Q2'.dsubst (DSub.lift ρ)).tsubst1 back2) (r.subst τ') (r'.subst τ') (φ2.dsubst τ')
          (.app (t2.dsubst (DSub.lift τ')) back2) (.app (b2.dsubst τ') backAtR2) := by
      have hd2 : (Tm.com
          (Q2'.tsubst (TSub.replace0 (Tm.coe (P2'.tshift.dsubst DSub.wk1) (r'.subst τ).dshift (.var 0) (.var 0))))
          (r.subst τ) (r'.subst τ) (φ2.dsubst τ)
          (.app (t2.dsubst (DSub.lift τ)).tshift
            (Tm.coe (P2'.tshift.dsubst DSub.wk1) (r'.subst τ).dshift (.var 0) (.var 0)))
          (.app (b2.dsubst τ).tshift (Tm.coe P2'.tshift (r'.subst τ) (r.subst τ) (.var 0)))).dsubst ρ =
        .com ((Q2'.dsubst (DSub.lift ρ)).tsubst
            (TSub.replace0 (Tm.coe ((P2'.dsubst (DSub.lift ρ)).tshift.dsubst DSub.wk1) (r'.subst τ').dshift (.var 0) (.var 0))))
          (r.subst τ') (r'.subst τ') (φ2.dsubst τ')
          (.app (t2.dsubst (DSub.lift τ')).tshift
            (Tm.coe ((P2'.dsubst (DSub.lift ρ)).tshift.dsubst DSub.wk1) (r'.subst τ').dshift (.var 0) (.var 0)))
          (.app (b2.dsubst τ').tshift (Tm.coe (P2'.dsubst (DSub.lift ρ)).tshift (r'.subst τ') (r.subst τ') (.var 0))) := by
        simp only [Tm.dsubst, Tm.coe, Ty.tshift, Tm.tshift, Ty.dsubst_tren_comm, Tm.dsubst_tren_comm,
          Ty.dsubst_comp, Tm.dsubst_comp, DSub.lift_wk1, DSub.lift_comp, Dim.subst_comp,
          Dim.subst_zero, Dim.subst_one, Dim.subst_var, Ty.tsubst_dsubst_comm, TSub.replace0_dsubst,
          Cof.cbot, Cof.dsubst, Cof.dsubst_comp, DSub.comp_assoc, dsub_lift_comp_shift, τ']
        rfl
      rw [hd2, comPiReduct_body_tsubst1]
    rw [hBody1, hBody2]
    simpa only [τ', DSub.comp_assoc] using hCom'
  -- Apply `com_from_reduct` with `w1 = comPiReduct P1 Q1 ...`, `w2 = comPiReduct P2 Q2 ...`
  have hFinal : ((PiPer RA RB).res σ).rel (DSub.single r')
      (.com A1 r r' φ1 t1 b1) (.com A2 r r' φ2 t2 b2) := by
    refine com_from_reduct (RA := (PiPer RA RB).res σ) (hPiv0.res_valid σ) hφ
      (fun τ hτ => ht τ hτ)
      hb
      (fun τ hτ => piPer_rel_cast (DSub.comp_assoc _ _ _) (hbd τ hτ))
      fun _ _ => ?_
    let w1 : Tm k 0 := comPiReduct P1 Q1 r r' φ1 t1 b1
    let w2 : Tm k 0 := comPiReduct P2 Q2 r r' φ2 t2 b2
    have hw12 : (PiPer RA RB).rel (DSub.comp (DSub.single r') σ) w1 w2 := by
      have h0 : (PiPer RA RB).rel (DSub.comp DSub.id (DSub.comp (DSub.single r') σ))
          (comPiReduct P1 Q1 (r.subst DSub.id) (r'.subst DSub.id) (φ1.dsubst DSub.id)
            (t1.dsubst (DSub.lift DSub.id)) (b1.dsubst DSub.id))
          (comPiReduct P2 Q2 (r.subst DSub.id) (r'.subst DSub.id) (φ2.dsubst DSub.id)
            (t2.dsubst (DSub.lift DSub.id)) (b2.dsubst DSub.id)) :=
        hReductOk DSub.id P1 P2 Q1 Q2
          (by simpa only [DSub.lift_id, DSub.id_comp] using hP1)
          (by simpa only [DSub.lift_id, DSub.id_comp] using hP2)
          (fun {_} ρ {_ _} ha => by
            have h1 := hQ1 ρ (by simpa only [DSub.lift_id, DSub.id_comp] using ha)
            simpa only [DSub.lift_id, DSub.id_comp] using h1)
          (fun {_} ρ {_ _} ha => by
            have h1 := hQ2 ρ (by simpa only [DSub.lift_id, DSub.id_comp] using ha)
            simpa only [DSub.lift_id, DSub.id_comp] using h1)
      simp only [DSub.id_comp, DSub.lift_id, Dim.subst_id, Cof.dsubst_id, Tm.dsubst_id] at h0
      exact fun {_} τ a1 a2 ha => h0 τ a1 a2 ha
    -- Helper for boundary equations of `comPiReduct` at any `(τ, b_side, t_side)`
    have hPiRefl : ∀ {m : Nat} (τ : DSub m k), r.subst τ = r'.subst τ →
        ∀ (P : Ty (k + 1) 0) (Q : Ty (k + 1) 1) (φ : Cof k) (t : Tm (k + 1) 0) (b : Tm k 0),
          (PiPer RA RB).rel (DSub.comp τ (DSub.comp (DSub.single r') σ)) (b.dsubst τ) (b.dsubst τ) →
          (PiPer RA RB).rel (DSub.comp τ (DSub.comp (DSub.single r') σ)) (b.dsubst τ)
            ((comPiReduct P Q r r' φ t b).dsubst τ) := by
      intro m τ hrrτ P Q φ t b hbSide
      intro p ρ u1 u2 hu
      let τ' : DSub p k := DSub.comp ρ τ
      have hrr' : r.subst τ' = r'.subst τ' := by
        simp only [τ', ← Dim.subst_comp, hrrτ]
      have hu' : RA.rel (DSub.comp τ' (DSub.comp (DSub.single r') σ)) u1 u2 := by
        simpa only [τ', DSub.comp_assoc] using hu
      have hBv := hBv0 hu'
      have hBackAtR : RA.rel (DSub.comp τ' (DSub.comp (DSub.single r') σ))
          (Tm.coe (P.dsubst (DSub.lift τ')) (r'.subst τ') (r.subst τ') u2) u2 :=
        com_refl_eq hAv0 hrr'.symm (hAv0.refl_right hu')
      have hApp : (RB.at (DSub.comp τ' (DSub.comp (DSub.single r') σ)) u1).rel DSub.id
          (.app (b.dsubst τ') u1)
          (.app (b.dsubst τ') (Tm.coe (P.dsubst (DSub.lift τ')) (r'.subst τ') (r.subst τ') u2)) := by
        have h0 := app_ok (hPiv0.res ρ hbSide)
          (by simpa only [τ', DSub.comp_assoc] using hAv0.trans hu' (hAv0.sym hBackAtR))
        simpa only [τ', Tm.dsubst_comp, DSub.comp_assoc] using h0
      have hComR : (RB.at (DSub.comp τ' (DSub.comp (DSub.single r') σ)) u1).rel DSub.id
          (.app (b.dsubst τ') (Tm.coe (P.dsubst (DSub.lift τ')) (r'.subst τ') (r.subst τ') u2))
          (.app ((comPiReduct P Q r r' φ t b).dsubst τ') u2) := by
        let back_u2 : Tm (p + 1) 0 :=
          Tm.coe ((P.dsubst (DSub.lift τ')).dsubst DSub.wk1) (r'.subst τ').dshift (.var 0) u2.dshift
        have h1 := com_refl_eq hBv (A := (Q.dsubst (DSub.lift τ')).tsubst1 back_u2)
          (r := r.subst τ') (r' := r'.subst τ') (φ := φ.dsubst τ')
          (t := .app (t.dsubst (DSub.lift τ')) back_u2)
          (b := .app (b.dsubst τ') (Tm.coe (P.dsubst (DSub.lift τ')) (r'.subst τ') (r.subst τ') u2))
          hrr' (hBv.refl_right hApp)
        have h2 := app_lam_eq hBv (A := (P.dsubst (DSub.lift τ')).dsubst1 (r'.subst τ'))
          (t := .com ((Q.dsubst (DSub.lift τ')).tsubst
            (TSub.replace0 (Tm.coe ((P.dsubst (DSub.lift τ')).tshift.dsubst DSub.wk1) (r'.subst τ').dshift (.var 0) (.var 0))))
            (r.subst τ') (r'.subst τ') (φ.dsubst τ')
            (.app (t.dsubst (DSub.lift τ')).tshift
              (Tm.coe ((P.dsubst (DSub.lift τ')).tshift.dsubst DSub.wk1) (r'.subst τ').dshift (.var 0) (.var 0)))
            (.app (b.dsubst τ').tshift (Tm.coe (P.dsubst (DSub.lift τ')).tshift (r'.subst τ') (r.subst τ') (.var 0))))
          (a := u2) (by rw [comPiReduct_body_tsubst1]; exact hBv.refl_left h1)
        rw [comPiReduct_body_tsubst1] at h2
        rw [comPiReduct_dsubst]
        exact hBv.sym (hBv.trans h2 h1)
      have hRes := hBv.trans hApp hComR
      simpa only [τ', Tm.dsubst_comp, FamPer.at_rel, DSub.id_comp, Tm.dsubst_id, DSub.comp_assoc] using hRes
    have hPiFace : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
        ∀ (P : Ty (k + 1) 0) (Q : Ty (k + 1) 1) (φ : Cof k) (t : Tm (k + 1) 0) (b : Tm k 0),
          CofSat τ φ →
          (PiPer RA RB).rel (DSub.comp τ (DSub.comp (DSub.single r') σ)) ((t.dsubst1 r').dsubst τ) ((t.dsubst1 r').dsubst τ) →
          (∀ {p : Nat} (ρ : DSub p m),
            (PiPer RA RB).rel (DSub.comp ρ (DSub.comp τ (DSub.comp (DSub.single r) σ)))
              (((t.dsubst1 r).dsubst τ).dsubst ρ) ((b.dsubst τ).dsubst ρ)) →
          (PiPer RA RB).rel (DSub.comp τ (DSub.comp (DSub.single r') σ)) ((t.dsubst1 r').dsubst τ)
            ((comPiReduct P Q r r' φ t b).dsubst τ) := by
      intro m τ _ P Q φ t b hφτ htSide hbdSide
      intro p ρ u1 u2 hu
      let τ' : DSub p k := DSub.comp ρ τ
      have hφτ' : CofSat DSub.id (φ.dsubst τ') := by
        rw [cofSat_dsubst, DSub.id_comp]
        exact cofSat_mono ρ τ φ hφτ
      have hu' : RA.rel (DSub.comp τ' (DSub.comp (DSub.single r') σ)) u1 u2 := by
        simpa only [τ', DSub.comp_assoc] using hu
      have hBv := hBv0 hu'
      have hBackR' : RA.rel (DSub.comp τ' (DSub.comp (DSub.single r') σ))
          (Tm.coe (P.dsubst (DSub.lift τ')) (r'.subst τ') (r'.subst τ') u2) u2 :=
        com_refl_eq hAv0 rfl (hAv0.refl_right hu')
      have hApp : (RB.at (DSub.comp τ' (DSub.comp (DSub.single r') σ)) u1).rel DSub.id
          (.app ((t.dsubst1 r').dsubst τ') u1)
          (.app ((t.dsubst1 r').dsubst τ') (Tm.coe (P.dsubst (DSub.lift τ')) (r'.subst τ') (r'.subst τ') u2)) := by
        have h0 := app_ok (hPiv0.res ρ htSide)
          (by simpa only [τ', DSub.comp_assoc] using hAv0.trans hu' (hAv0.sym hBackR'))
        simpa only [τ', Tm.dsubst_comp, DSub.comp_assoc] using h0
      let back_u2 : Tm (p + 1) 0 :=
        Tm.coe ((P.dsubst (DSub.lift τ')).dsubst DSub.wk1) (r'.subst τ').dshift (.var 0) u2.dshift
      have hBack_r'eq : back_u2.dsubst1 (r'.subst τ') =
          Tm.coe (P.dsubst (DSub.lift τ')) (r'.subst τ') (r'.subst τ') u2 :=
        coe_wk1_dsubst1 _ _ _ _
      have hBack_req : back_u2.dsubst1 (r.subst τ') =
          Tm.coe (P.dsubst (DSub.lift τ')) (r'.subst τ') (r.subst τ') u2 :=
        coe_wk1_dsubst1 _ _ _ _
      have hComF : (RB.at (DSub.comp τ' (DSub.comp (DSub.single r') σ)) u1).rel DSub.id
          (.com ((Q.dsubst (DSub.lift τ')).tsubst1 back_u2) (r.subst τ') (r'.subst τ') (φ.dsubst τ')
            (.app (t.dsubst (DSub.lift τ')) back_u2)
            (.app (b.dsubst τ') (Tm.coe (P.dsubst (DSub.lift τ')) (r'.subst τ') (r.subst τ') u2)))
          (.app ((t.dsubst1 r').dsubst τ') (Tm.coe (P.dsubst (DSub.lift τ')) (r'.subst τ') (r'.subst τ') u2)) := by
        have h1 := com_face_eq hBv (A := (Q.dsubst (DSub.lift τ')).tsubst1 back_u2)
          (r := r.subst τ') (r' := r'.subst τ') (φ := φ.dsubst τ')
          (t := .app (t.dsubst (DSub.lift τ')) back_u2)
          (b := .app (b.dsubst τ') (Tm.coe (P.dsubst (DSub.lift τ')) (r'.subst τ') (r.subst τ') u2))
          hφτ'
          (by
            have h0 := hBv.refl_right hApp
            simpa only [Tm.dsubst1, Tm.dsubst, Tm.dsubst1_dsubst, hBack_r'eq] using h0)
          (fun η hrrη => by
            have hrr'' : r.subst (DSub.comp η τ') = r'.subst (DSub.comp η τ') := by
              simpa only [Dim.subst_comp] using hrrη
            have hbd_η : (PiPer RA RB).rel
                (DSub.comp (DSub.comp η ρ) (DSub.comp τ (DSub.comp (DSub.single r) σ)))
                (((t.dsubst1 r).dsubst τ).dsubst (DSub.comp η ρ))
                ((b.dsubst τ).dsubst (DSub.comp η ρ)) := hbdSide (DSub.comp η ρ)
            have hD : DSub.comp (DSub.comp η ρ) (DSub.comp τ (DSub.comp (DSub.single r) σ)) =
                DSub.comp η (DSub.comp τ' (DSub.comp (DSub.single r') σ)) := by
              rw [DSub.comp_assoc, DSub.comp_assoc, dsub_comp_single, ← DSub.comp_assoc η ρ τ]
              change DSub.comp (dsubExt (DSub.comp η τ') (r.subst (DSub.comp η τ'))) σ = _
              rw [hrr'', ← dsub_comp_single, ← DSub.comp_assoc, ← DSub.comp_assoc]
            rw [hD] at hbd_η
            have hCoeR : RA.rel (DSub.comp η (DSub.comp τ' (DSub.comp (DSub.single r') σ)))
                (Tm.coe (P.dsubst (DSub.lift (DSub.comp η τ'))) (r'.subst (DSub.comp η τ')) (r.subst (DSub.comp η τ')) (u2.dsubst η))
                (u2.dsubst η) :=
              com_refl_eq hAv0 hrr''.symm (hAv0.res η (hAv0.refl_right hu'))
            have hCoeR' : RA.rel (DSub.comp η (DSub.comp τ' (DSub.comp (DSub.single r') σ)))
                (Tm.coe (P.dsubst (DSub.lift (DSub.comp η τ'))) (r'.subst (DSub.comp η τ')) (r'.subst (DSub.comp η τ')) (u2.dsubst η))
                (u2.dsubst η) :=
              com_refl_eq hAv0 rfl (hAv0.res η (hAv0.refl_right hu'))
            have hCoeEq : RA.rel (DSub.comp η (DSub.comp τ' (DSub.comp (DSub.single r') σ)))
                ((Tm.coe (P.dsubst (DSub.lift τ')) (r'.subst τ') (r.subst τ') u2).dsubst η)
                ((Tm.coe (P.dsubst (DSub.lift τ')) (r'.subst τ') (r'.subst τ') u2).dsubst η) := by
              have hC1 : (Tm.coe (P.dsubst (DSub.lift τ')) (r'.subst τ') (r.subst τ') u2).dsubst η =
                  Tm.coe (P.dsubst (DSub.lift (DSub.comp η τ'))) (r'.subst (DSub.comp η τ')) (r.subst (DSub.comp η τ')) (u2.dsubst η) := by
                simp only [Tm.coe, Tm.dsubst, Ty.dsubst_comp, DSub.lift_comp, Dim.subst_comp, Cof.cbot, Cof.dsubst, Dim.subst_zero, Dim.subst_one]
              have hC2 : (Tm.coe (P.dsubst (DSub.lift τ')) (r'.subst τ') (r'.subst τ') u2).dsubst η =
                  Tm.coe (P.dsubst (DSub.lift (DSub.comp η τ'))) (r'.subst (DSub.comp η τ')) (r'.subst (DSub.comp η τ')) (u2.dsubst η) := by
                simp only [Tm.coe, Tm.dsubst, Ty.dsubst_comp, DSub.lift_comp, Dim.subst_comp, Cof.cbot, Cof.dsubst, Dim.subst_zero, Dim.subst_one]
              rw [hC1, hC2]
              exact hAv0.trans (by simpa only [DSub.comp_assoc] using hCoeR)
                (hAv0.sym (by simpa only [DSub.comp_assoc] using hCoeR'))
            have hbd_app := app_ok (hPiv0.sym hbd_η) hCoeEq
            have hEqT : (((t.dsubst1 r).dsubst τ).dsubst (DSub.comp η ρ)) =
                (((t.dsubst1 r').dsubst τ').dsubst η) := by
              simp only [Tm.dsubst1, Tm.dsubst_comp, DSub.comp_assoc]
              rw [← DSub.comp_assoc η ρ τ, dsub_comp_single, dsub_comp_single]
              change Tm.dsubst (dsubExt (DSub.comp η τ') (r.subst (DSub.comp η τ'))) t = _
              rw [hrr'']
            rw [hEqT] at hbd_app
            have hEqU : RA.rel (DSub.comp η (DSub.comp τ' (DSub.comp (DSub.single r') σ)))
                (u1.dsubst η) ((Tm.coe (P.dsubst (DSub.lift τ')) (r'.subst τ') (r.subst τ') u2).dsubst η) := by
              have hC1 : (Tm.coe (P.dsubst (DSub.lift τ')) (r'.subst τ') (r.subst τ') u2).dsubst η =
                  Tm.coe (P.dsubst (DSub.lift (DSub.comp η τ'))) (r'.subst (DSub.comp η τ')) (r.subst (DSub.comp η τ')) (u2.dsubst η) := by
                simp only [Tm.coe, Tm.dsubst, Ty.dsubst_comp, DSub.lift_comp, Dim.subst_comp, Cof.cbot, Cof.dsubst, Dim.subst_zero, Dim.subst_one]
              rw [hC1]
              exact hAv0.trans (hAv0.res η hu') (hAv0.sym (by simpa only [DSub.comp_assoc] using hCoeR))
            rw [← hBeq0 hEqU] at hbd_app
            have hSubEq : DSub.comp (DSub.comp η (DSub.single (r'.subst τ'))) (DSub.lift τ') =
                DSub.comp (DSub.comp η τ') (DSub.single r') := by
              rw [← DSub.comp_assoc, dsub_single_comp_lift, DSub.comp_assoc]
            have hBsub : DSub.comp (DSub.comp η ρ) τ = DSub.comp η τ' := (DSub.comp_assoc η ρ τ).symm
            simpa only [Tm.dsubst, Tm.dsubst1, Tm.dsubst1_dsubst, Tm.dsubst_comp, DSub.comp_assoc,
              DSub.comp_id, FamPer.at_rel, DSub.id_comp, Tm.dsubst_id, hBack_r'eq, hSubEq, hBsub] using hbd_app)
        simpa only [Tm.dsubst1, Tm.dsubst, Tm.dsubst1_dsubst, hBack_r'eq] using h1
      have hAppLam : (RB.at (DSub.comp τ' (DSub.comp (DSub.single r') σ)) u1).rel DSub.id
          (.app ((comPiReduct P Q r r' φ t b).dsubst τ') u2)
          (.com ((Q.dsubst (DSub.lift τ')).tsubst1 back_u2) (r.subst τ') (r'.subst τ') (φ.dsubst τ')
            (.app (t.dsubst (DSub.lift τ')) back_u2)
            (.app (b.dsubst τ') (Tm.coe (P.dsubst (DSub.lift τ')) (r'.subst τ') (r.subst τ') u2))) := by
        rw [comPiReduct_dsubst]
        have h0 := app_lam_eq hBv (A := (P.dsubst (DSub.lift τ')).dsubst1 (r'.subst τ'))
          (t := .com ((Q.dsubst (DSub.lift τ')).tsubst
            (TSub.replace0 (Tm.coe ((P.dsubst (DSub.lift τ')).tshift.dsubst DSub.wk1) (r'.subst τ').dshift (.var 0) (.var 0))))
            (r.subst τ') (r'.subst τ') (φ.dsubst τ')
            (.app (t.dsubst (DSub.lift τ')).tshift
              (Tm.coe ((P.dsubst (DSub.lift τ')).tshift.dsubst DSub.wk1) (r'.subst τ').dshift (.var 0) (.var 0)))
            (.app (b.dsubst τ').tshift (Tm.coe (P.dsubst (DSub.lift τ')).tshift (r'.subst τ') (r.subst τ') (.var 0))))
          (a := u2) (by rw [comPiReduct_body_tsubst1]; exact hBv.refl_left hComF)
        rw [comPiReduct_body_tsubst1] at h0
        exact h0
      have hRes := hBv.trans hApp (hBv.sym (hBv.trans hAppLam hComF))
      simpa only [τ', Tm.dsubst_comp, FamPer.at_rel, DSub.id_comp, Tm.dsubst_id, DSub.comp_assoc] using hRes
    refine ⟨w1, w2, hw12, fun τ hrrτ => ?_, fun τ hφτ => ?_,
      fun τ hrrτ hφτ => ?_⟩
    · have hbτ : (PiPer RA RB).rel (DSub.comp τ (DSub.comp (DSub.single r') σ)) (b1.dsubst τ) (b2.dsubst τ) := by
        have h0 : (PiPer RA RB).rel (DSub.comp τ (DSub.comp (DSub.single r) σ)) (b1.dsubst τ) (b2.dsubst τ) :=
          hPiv0.res τ hb
        rw [DSub.comp_assoc, dsub_comp_single, hrrτ, ← dsub_comp_single, ← DSub.comp_assoc] at h0
        exact fun {_} η a1 a2 ha => h0 η a1 a2 ha
      exact ⟨piPer_rel_cast (DSub.comp_assoc _ _ _) (hPiRefl τ hrrτ P1 Q1 φ1 t1 b1 (hPiv0.refl_left hbτ)),
             piPer_rel_cast (DSub.comp_assoc _ _ _) (hPiRefl τ hrrτ P2 Q2 φ2 t2 b2 (hPiv0.refl_right hbτ))⟩
    · have hφτ2 := (hφ τ).mp hφτ
      have htτ : (PiPer RA RB).rel (DSub.comp τ (DSub.comp (DSub.single r') σ))
          ((t1.dsubst1 r').dsubst τ) ((t2.dsubst1 r').dsubst τ) := by
        have h0 : (PiPer RA RB).rel (DSub.comp (DSub.single (r'.subst τ)) (DSub.comp (DSub.lift τ) σ))
            ((t1.dsubst (DSub.lift τ)).dsubst (DSub.single (r'.subst τ)))
            ((t2.dsubst (DSub.lift τ)).dsubst (DSub.single (r'.subst τ))) :=
          hPiv0.res (DSub.single (r'.subst τ)) (ht τ hφτ)
        rw [DSub.comp_assoc, dsub_single_comp_lift, ← DSub.comp_assoc, ← Tm.dsubst1, ← Tm.dsubst1,
          ← Tm.dsubst1_dsubst, ← Tm.dsubst1_dsubst] at h0
        exact fun {_} η a1 a2 ha => h0 η a1 a2 ha
      have hbd1 : ∀ {p : Nat} (ρ : DSub p _),
          (PiPer RA RB).rel (DSub.comp ρ (DSub.comp τ (DSub.comp (DSub.single r) σ)))
            (((t1.dsubst1 r).dsubst τ).dsubst ρ) ((b1.dsubst τ).dsubst ρ) := fun ρ => by
        have h0 : (PiPer RA RB).rel (DSub.comp (DSub.comp ρ τ) (DSub.comp (DSub.single r) σ))
            ((t1.dsubst1 r).dsubst (DSub.comp ρ τ)) (b1.dsubst (DSub.comp ρ τ)) :=
          hbd (DSub.comp ρ τ) (cofSat_mono ρ τ φ1 hφτ)
        rw [← Tm.dsubst_comp, ← Tm.dsubst_comp, ← DSub.comp_assoc] at h0
        exact fun {_} η a1 a2 ha => h0 η a1 a2 ha
      have hbd2 : ∀ {p : Nat} (ρ : DSub p _),
          (PiPer RA RB).rel (DSub.comp ρ (DSub.comp τ (DSub.comp (DSub.single r) σ)))
            (((t2.dsubst1 r).dsubst τ).dsubst ρ) ((b2.dsubst τ).dsubst ρ) := fun ρ => by
        have h0 : (PiPer RA RB).rel (DSub.comp ρ (DSub.comp τ (DSub.comp (DSub.single r) σ)))
            (((t1.dsubst1 r).dsubst τ).dsubst ρ) ((b1.dsubst τ).dsubst ρ) := hbd1 ρ
        have ht_r : (PiPer RA RB).rel (DSub.comp ρ (DSub.comp τ (DSub.comp (DSub.single r) σ)))
            (((t1.dsubst1 r).dsubst τ).dsubst ρ) (((t2.dsubst1 r).dsubst τ).dsubst ρ) := by
          have h1 : (PiPer RA RB).rel (DSub.comp (DSub.single (r.subst (DSub.comp ρ τ))) (DSub.comp (DSub.lift (DSub.comp ρ τ)) σ))
              ((t1.dsubst (DSub.lift (DSub.comp ρ τ))).dsubst (DSub.single (r.subst (DSub.comp ρ τ))))
              ((t2.dsubst (DSub.lift (DSub.comp ρ τ))).dsubst (DSub.single (r.subst (DSub.comp ρ τ)))) :=
            hPiv0.res (DSub.single (r.subst (DSub.comp ρ τ))) (ht (DSub.comp ρ τ) (cofSat_mono ρ τ φ1 hφτ))
          rw [DSub.comp_assoc, dsub_single_comp_lift, ← DSub.comp_assoc, ← Tm.dsubst1, ← Tm.dsubst1,
            ← Tm.dsubst1_dsubst, ← Tm.dsubst1_dsubst, ← Tm.dsubst_comp, ← Tm.dsubst_comp, ← DSub.comp_assoc] at h1
          exact fun {_} η a1 a2 ha => h1 η a1 a2 ha
        have hb_r : (PiPer RA RB).rel (DSub.comp ρ (DSub.comp τ (DSub.comp (DSub.single r) σ)))
            ((b1.dsubst τ).dsubst ρ) ((b2.dsubst τ).dsubst ρ) := by
          have h1 : (PiPer RA RB).rel (DSub.comp (DSub.comp ρ τ) (DSub.comp (DSub.single r) σ))
              (b1.dsubst (DSub.comp ρ τ)) (b2.dsubst (DSub.comp ρ τ)) :=
            hPiv0.res (DSub.comp ρ τ) hb
          rw [← Tm.dsubst_comp, ← Tm.dsubst_comp, ← DSub.comp_assoc] at h1
          exact fun {_} η a1 a2 ha => h1 η a1 a2 ha
        exact fun {_} η a1 a2 ha =>
          (hPiv0.trans (hPiv0.sym ht_r) (hPiv0.trans h0 hb_r)) η a1 a2 ha
      exact ⟨piPer_rel_cast (DSub.comp_assoc _ _ _)
               (hPiFace τ hφτ P1 Q1 φ1 t1 b1 hφτ (hPiv0.refl_left htτ) hbd1),
             piPer_rel_cast (DSub.comp_assoc _ _ _)
               (hPiFace τ hφτ P2 Q2 φ2 t2 b2 hφτ2 (hPiv0.refl_right htτ) hbd2)⟩
    · have hφτ2 : ¬ CofSat τ φ2 := fun hc => hφτ ((hφ τ).mpr hc)
      have hf1 := (cofEvalId_dsubst_false_iff τ φ1).mpr hφτ
      have hf2 := (cofEvalId_dsubst_false_iff τ φ2).mpr hφτ2
      have hH1 := hHead1Fn (DSub.comp (DSub.lift τ) σ)
        (by
          have h0 := semTyAt_dsubst (DSub.lift τ) hA1
          rwa [Ty.dsubst_comp, CubPer.res_comp] at h0)
      have hH2 := hHead2Fn (DSub.comp (DSub.lift τ) σ)
        (by
          have h0 := semTyAt_dsubst (DSub.lift τ) hA2
          rwa [Ty.dsubst_comp, CubPer.res_comp] at h0)
      obtain ⟨P1', Q1', hsP1', hP1', hQ1'⟩ := hH1
      obtain ⟨P2', Q2', hsP2', hP2', hQ2'⟩ := hH2
      have hStep1 : Steps S (.com (A1.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ)
          (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ))
          (comPiReduct P1' Q1' (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ)) :=
        (steps_com_ty hrrτ hf1 hsP1').trans (Steps.single (Step.com_pi _ _ _ _ _ _ _ hrrτ hf1))
      have hStep2 : Steps S (.com (A2.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ)
          (φ2.dsubst τ) (t2.dsubst (DSub.lift τ)) (b2.dsubst τ))
          (comPiReduct P2' Q2' (r.subst τ) (r'.subst τ) (φ2.dsubst τ) (t2.dsubst (DSub.lift τ)) (b2.dsubst τ)) :=
        (steps_com_ty hrrτ hf2 hsP2').trans (Steps.single (Step.com_pi _ _ _ _ _ _ _ hrrτ hf2))
      have hRed12 : (PiPer RA RB).rel (DSub.comp τ (DSub.comp (DSub.single r') σ))
          (comPiReduct P1' Q1' (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ))
          (comPiReduct P2' Q2' (r.subst τ) (r'.subst τ) (φ2.dsubst τ) (t2.dsubst (DSub.lift τ)) (b2.dsubst τ)) :=
        hReductOk τ P1' P2' Q1' Q2' hP1' hP2' hQ1' hQ2'
      have hRed1w : (PiPer RA RB).rel (DSub.comp τ (DSub.comp (DSub.single r') σ))
          (comPiReduct P1' Q1' (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ))
          (comPiReduct (P2.dsubst (DSub.lift τ)) (Q2.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ)
            (φ2.dsubst τ) (t2.dsubst (DSub.lift τ)) (b2.dsubst τ)) :=
        hReductOk τ P1' (P2.dsubst (DSub.lift τ)) Q1' (Q2.dsubst (DSub.lift τ))
          hP1'
          (by have h0 := semTyAt_dsubst (DSub.lift τ) hP2; rwa [Ty.dsubst_comp, CubPer.res_comp] at h0)
          hQ1'
          (fun {_} ρ {_ _} ha => by
            have h0 := hQ2 (DSub.comp ρ (DSub.lift τ)) (by simpa only [DSub.comp_assoc] using ha)
            simpa only [Ty.dsubst_comp, DSub.comp_assoc] using h0)
      have hW12 : (PiPer RA RB).rel (DSub.comp τ (DSub.comp (DSub.single r') σ)) (w1.dsubst τ) (w2.dsubst τ) :=
        hPiv0.res τ hw12
      simp only [w1, w2, comPiReduct_dsubst] at hW12
      have hEq1 : (PiPer RA RB).rel (DSub.comp τ (DSub.comp (DSub.single r') σ))
          (comPiReduct P1' Q1' (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ))
          (w1.dsubst τ) := by
        simp only [w1, comPiReduct_dsubst]
        exact hPiv0.trans hRed1w (hPiv0.sym hW12)
      have hEq2 : (PiPer RA RB).rel (DSub.comp τ (DSub.comp (DSub.single r') σ))
          (comPiReduct P2' Q2' (r.subst τ) (r'.subst τ) (φ2.dsubst τ) (t2.dsubst (DSub.lift τ)) (b2.dsubst τ))
          (w2.dsubst τ) := by
        simp only [w2, comPiReduct_dsubst]
        exact hPiv0.trans (hPiv0.sym hRed12) hRed1w
      exact ⟨_, _, hStep1, hStep2,
        piPer_rel_cast (DSub.comp_assoc _ _ _) hEq1,
        piPer_rel_cast (DSub.comp_assoc _ _ _) hEq2⟩
  exact fun {_} τ a1 a2 ha => hFinal τ a1 a2 ha

/-- `Sigma` is `KanTy`. -/
theorem kanTy_sigma {S : Sig} {l d : Nat} {T1 T2 A10 A20 : Ty d 0} {B10 B20 : Ty d 1}
    {RA : CubPer d} {RB : FamPer d}
    (hA0 : SemTyAt S l A10 A20 RA)
    (hB0 : ∀ {k : Nat} (ψ : DSub k d) {a1 a2 : Tm k 0}, RA.rel ψ a1 a2 →
      SemTyAt S l ((B10.dsubst ψ).tsubst1 a1) ((B20.dsubst ψ).tsubst1 a2) (RB.at ψ a1))
    (hKanA0 : KanTy S l A10 A20 RA)
    (hKanB0 : ∀ {k : Nat} (ψ : DSub k d) {a1 a2 : Tm k 0}, RA.rel ψ a1 a2 →
      KanTy S l ((B10.dsubst ψ).tsubst1 a1) ((B20.dsubst ψ).tsubst1 a2) (RB.at ψ a1))
    (hBr : ∀ {k : Nat} (ψ : DSub k d), ∃ (X1 X2 : Ty k 0) (Y1 Y2 : Ty k 1),
      TySteps S (T1.dsubst ψ) (.sigma X1 Y1) ∧ TySteps S (T2.dsubst ψ) (.sigma X2 Y2) ∧
      SemTyAt S l X1 (A10.dsubst ψ) (RA.res ψ) ∧ SemTyAt S l X2 (A20.dsubst ψ) (RA.res ψ) ∧
      (∀ {m : Nat} (τ : DSub m k) {a : Tm m 0}, (RA.res ψ).rel τ a a →
        SemTyAt S l ((Y1.dsubst τ).tsubst1 a) (((B10.dsubst ψ).dsubst τ).tsubst1 a) ((RB.res ψ).at τ a)) ∧
      (∀ {m : Nat} (τ : DSub m k) {a : Tm m 0}, (RA.res ψ).rel τ a a →
        SemTyAt S l ((Y2.dsubst τ).tsubst1 a) (((B20.dsubst ψ).dsubst τ).tsubst1 a) ((RB.res ψ).at τ a))) :
    KanTy S l T1 T2 (SigmaPer RA RB) := by
  have hAv0 : PerValid S RA := semTyAt_valid hA0
  have hBv0 : ∀ {k : Nat} {ψ : DSub k d} {a1 a2 : Tm k 0}, RA.rel ψ a1 a2 → PerValid S (RB.at ψ a1) :=
    fun ha => semTyAt_valid (hB0 _ ha)
  have hBeq0 : ∀ {k : Nat} {ψ : DSub k d} {a1 a2 : Tm k 0}, RA.rel ψ a1 a2 → RB.at ψ a1 = RB.at ψ a2 :=
    fun ha => semTyAt_unique_right (hB0 _ ha) (hB0 _ (hAv0.refl_right ha))
  have hSigv0 : PerValid S (SigmaPer RA RB) := perValid_sigma hAv0 hBv0 hBeq0
  intro k σ A1 A2 hA1 hA2 r r' φ1 φ2 t1 t2 b1 b2 hφ ht hb hbd
  have hHead1Fn : ∀ {m : Nat} (ψ : DSub m d) {A : Ty m 0},
      SemTyAt S l A (T1.dsubst ψ) ((SigmaPer RA RB).res ψ) →
      ∃ (P : Ty m 0) (Q : Ty m 1), TySteps S A (.sigma P Q) ∧
        SemTyAt S l P (A10.dsubst ψ) (RA.res ψ) ∧
        (∀ {p : Nat} (ρ : DSub p m) {a1 a2 : Tm p 0}, RA.rel (DSub.comp ρ ψ) a1 a2 →
          SemTyAt S l ((Q.dsubst ρ).tsubst1 a1) (((B10.dsubst ψ).dsubst ρ).tsubst1 a2)
            (RB.at (DSub.comp ρ ψ) a1)) := by
    intro m ψ A hA
    obtain ⟨X1, _, Y1, _, hT1s, _, hX1, _, hY1, _⟩ := hBr ψ
    obtain ⟨P, Q, hPs, hPX, hQY⟩ := semTyAt_head_sigma hA hT1s (semTyAt_refl_left hX1)
      (fun {_} ρ {_} ha => semTyAt_refl_left (hY1 ρ ha))
    refine ⟨P, Q, hPs, semTyAt_trans hPX hX1, fun {_} ρ {a1 a2} ha => ?_⟩
    have h1 := hQY ρ (by simpa only [CubPer.res_rel] using ha)
    have h2 := hY1 ρ (by simpa only [CubPer.res_rel] using hAv0.refl_right ha)
    have hEq := hBeq0 ha
    have h1' : SemTyAt S l ((Q.dsubst ρ).tsubst1 a1) ((Y1.dsubst ρ).tsubst1 a2) (RB.at (DSub.comp ρ ψ) a1) := by
      simpa only [FamPer.res_at] using h1
    have h2' : SemTyAt S l ((Y1.dsubst ρ).tsubst1 a2) (((B10.dsubst ψ).dsubst ρ).tsubst1 a2) (RB.at (DSub.comp ρ ψ) a1) := by
      rw [hEq]; simpa only [FamPer.res_at] using h2
    exact semTyAt_trans h1' h2'
  have hHead2Fn : ∀ {m : Nat} (ψ : DSub m d) {A : Ty m 0},
      SemTyAt S l A (T2.dsubst ψ) ((SigmaPer RA RB).res ψ) →
      ∃ (P : Ty m 0) (Q : Ty m 1), TySteps S A (.sigma P Q) ∧
        SemTyAt S l P (A20.dsubst ψ) (RA.res ψ) ∧
        (∀ {p : Nat} (ρ : DSub p m) {a1 a2 : Tm p 0}, RA.rel (DSub.comp ρ ψ) a1 a2 →
          SemTyAt S l ((Q.dsubst ρ).tsubst1 a1) (((B20.dsubst ψ).dsubst ρ).tsubst1 a2)
            (RB.at (DSub.comp ρ ψ) a1)) := by
    intro m ψ A hA
    obtain ⟨_, X2, _, Y2, _, hT2s, _, hX2, _, hY2⟩ := hBr ψ
    obtain ⟨P, Q, hPs, hPX, hQY⟩ := semTyAt_head_sigma hA hT2s (semTyAt_refl_left hX2)
      (fun {_} ρ {_} ha => semTyAt_refl_left (hY2 ρ ha))
    refine ⟨P, Q, hPs, semTyAt_trans hPX hX2, fun {_} ρ {a1 a2} ha => ?_⟩
    have h1 := hQY ρ (by simpa only [CubPer.res_rel] using ha)
    have h2 := hY2 ρ (by simpa only [CubPer.res_rel] using hAv0.refl_right ha)
    have hEq := hBeq0 ha
    have h1' : SemTyAt S l ((Q.dsubst ρ).tsubst1 a1) ((Y2.dsubst ρ).tsubst1 a2) (RB.at (DSub.comp ρ ψ) a1) := by
      simpa only [FamPer.res_at] using h1
    have h2' : SemTyAt S l ((Y2.dsubst ρ).tsubst1 a2) (((B20.dsubst ψ).dsubst ρ).tsubst1 a2) (RB.at (DSub.comp ρ ψ) a1) := by
      rw [hEq]; simpa only [FamPer.res_at] using h2
    exact semTyAt_trans h1' h2'
  obtain ⟨P1, Q1, _, hP1, hQ1⟩ := hHead1Fn σ hA1
  obtain ⟨P2, Q2, _, hP2, hQ2⟩ := hHead2Fn σ hA2
  -- Core lemma: `comSigmaReduct` preserves `SigmaPer` for any semantically equal `(P1', Q1') ~ (P2', Q2')`
  have hReductOk :
      ∀ {m : Nat} (τ : DSub m k)
        (P1' P2' : Ty (m + 1) 0) (Q1' Q2' : Ty (m + 1) 1),
        SemTyAt S l P1' (A10.dsubst (DSub.comp (DSub.lift τ) σ)) (RA.res (DSub.comp (DSub.lift τ) σ)) →
        SemTyAt S l P2' (A20.dsubst (DSub.comp (DSub.lift τ) σ)) (RA.res (DSub.comp (DSub.lift τ) σ)) →
        (∀ {p : Nat} (ρ : DSub p (m + 1)) {a1 a2 : Tm p 0},
          RA.rel (DSub.comp ρ (DSub.comp (DSub.lift τ) σ)) a1 a2 →
          SemTyAt S l ((Q1'.dsubst ρ).tsubst1 a1)
            (((B10.dsubst (DSub.comp (DSub.lift τ) σ)).dsubst ρ).tsubst1 a2)
            (RB.at (DSub.comp ρ (DSub.comp (DSub.lift τ) σ)) a1)) →
        (∀ {p : Nat} (ρ : DSub p (m + 1)) {a1 a2 : Tm p 0},
          RA.rel (DSub.comp ρ (DSub.comp (DSub.lift τ) σ)) a1 a2 →
          SemTyAt S l ((Q2'.dsubst ρ).tsubst1 a1)
            (((B20.dsubst (DSub.comp (DSub.lift τ) σ)).dsubst ρ).tsubst1 a2)
            (RB.at (DSub.comp ρ (DSub.comp (DSub.lift τ) σ)) a1)) →
        (SigmaPer RA RB).rel (DSub.comp τ (DSub.comp (DSub.single r') σ))
          (comSigmaReduct P1' Q1' (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ))
          (comSigmaReduct P2' Q2' (r.subst τ) (r'.subst τ) (φ2.dsubst τ) (t2.dsubst (DSub.lift τ)) (b2.dsubst τ)) := by
    intro m τ P1' P2' Q1' Q2' hP1' hP2' hQ1' hQ2'
    let fstFill1 : Tm (m + 1) 0 :=
      .com (P1'.dsubst DSub.wk1) (r.subst τ).dshift (.var 0) (φ1.dsubst τ).dshift
        (.fst ((t1.dsubst (DSub.lift τ)).dsubst DSub.wk1)) (.fst (b1.dsubst τ).dshift)
    let fstFill2 : Tm (m + 1) 0 :=
      .com (P2'.dsubst DSub.wk1) (r.subst τ).dshift (.var 0) (φ2.dsubst τ).dshift
        (.fst ((t2.dsubst (DSub.lift τ)).dsubst DSub.wk1)) (.fst (b2.dsubst τ).dshift)
    let p1_1 : Tm m 0 :=
      .com P1' (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (.fst (t1.dsubst (DSub.lift τ))) (.fst (b1.dsubst τ))
    let p1_2 : Tm m 0 :=
      .com P2' (r.subst τ) (r'.subst τ) (φ2.dsubst τ) (.fst (t2.dsubst (DSub.lift τ))) (.fst (b2.dsubst τ))
    -- 1. `fstFill1 ~ fstFill2` along `DSub.comp (DSub.lift τ) σ`
    have hFill : RA.rel (DSub.comp (DSub.lift τ) σ) fstFill1 fstFill2 := by
      have h0 := hKanA0 (DSub.comp DSub.wk1 (DSub.comp (DSub.lift τ) σ))
        (by have h1 := semTyAt_dsubst DSub.wk1 hP1'; rwa [Ty.dsubst_comp, CubPer.res_comp] at h1)
        (by have h1 := semTyAt_dsubst DSub.wk1 hP2'; rwa [Ty.dsubst_comp, CubPer.res_comp] at h1)
        (r.subst τ).dshift (.var 0) (φ1.dsubst τ).dshift (φ2.dsubst τ).dshift
        (.fst ((t1.dsubst (DSub.lift τ)).dsubst DSub.wk1))
        (.fst ((t2.dsubst (DSub.lift τ)).dsubst DSub.wk1))
        (.fst (b1.dsubst τ).dshift) (.fst (b2.dsubst τ).dshift)
        (fun ρ => by
          simp only [Cof.dshift, cofSat_dsubst]
          exact hφ (DSub.comp (DSub.comp ρ DSub.shift) τ))
        (fun ρ hρ => by
          simp only [Cof.dshift, cofSat_dsubst] at hρ
          have h1 := fst_ok (ht (DSub.comp (DSub.comp ρ DSub.shift) τ) hρ)
          have hd : DSub.comp (DSub.lift ρ) (DSub.comp DSub.wk1 (DSub.comp (DSub.lift τ) σ)) =
              DSub.comp (DSub.lift (DSub.comp (DSub.comp ρ DSub.shift) τ)) σ := by
            rw [DSub.comp_assoc, dsub_lift_comp_wk1, DSub.comp_assoc, DSub.lift_comp]
          have htm1 : ((Tm.fst ((t1.dsubst (DSub.lift τ)).dsubst DSub.wk1)).dsubst (DSub.lift ρ)) =
              .fst (t1.dsubst (DSub.lift (DSub.comp (DSub.comp ρ DSub.shift) τ))) := by
            simp only [Tm.dsubst, Tm.dsubst_comp, DSub.comp_assoc, dsub_lift_comp_wk1, DSub.lift_comp]
          have htm2 : ((Tm.fst ((t2.dsubst (DSub.lift τ)).dsubst DSub.wk1)).dsubst (DSub.lift ρ)) =
              .fst (t2.dsubst (DSub.lift (DSub.comp (DSub.comp ρ DSub.shift) τ))) := by
            simp only [Tm.dsubst, Tm.dsubst_comp, DSub.comp_assoc, dsub_lift_comp_wk1, DSub.lift_comp]
          rw [hd, htm1, htm2]; exact h1)
        (by
          have h1 := hAv0.res (DSub.comp DSub.shift τ) (fst_ok hb)
          rw [DSub.comp_assoc, dsub_single_dshift_wk1, ← DSub.comp_assoc,
            DSub.comp_assoc (DSub.single (r.subst τ)), dsub_single_comp_lift,
            ← DSub.comp_assoc, DSub.comp_assoc]
          simpa only [Tm.dshift, Tm.dsubst, Tm.dsubst_comp, DSub.comp_assoc] using h1)
        (fun ρ hρ => by
          simp only [Cof.dshift, cofSat_dsubst] at hρ
          have h1 := fst_ok (hbd (DSub.comp (DSub.comp ρ DSub.shift) τ) hρ)
          have hd : DSub.comp ρ (DSub.comp (DSub.single (r.subst τ).dshift) (DSub.comp DSub.wk1 (DSub.comp (DSub.lift τ) σ))) =
              DSub.comp (DSub.comp (DSub.comp ρ DSub.shift) τ) (DSub.comp (DSub.single r) σ) := by
            rw [DSub.comp_assoc (DSub.single _), dsub_single_dshift_wk1, ← DSub.comp_assoc,
              DSub.comp_assoc (DSub.single _), dsub_single_comp_lift, ← DSub.comp_assoc,
              DSub.comp_assoc, DSub.comp_assoc]
          have htm1 : ((Tm.fst ((t1.dsubst (DSub.lift τ)).dsubst DSub.wk1)).dsubst1 (r.subst τ).dshift).dsubst ρ =
              (Tm.fst (t1.dsubst1 r)).dsubst (DSub.comp (DSub.comp ρ DSub.shift) τ) := by
            simp only [Tm.dsubst1, Tm.dsubst, Tm.dsubst_comp]
            congr 2
            rw [DSub.comp_assoc (DSub.single _), dsub_single_dshift_wk1, ← DSub.comp_assoc,
              dsub_single_comp_lift, DSub.comp_assoc, DSub.comp_assoc]
          have htm2 : (Tm.fst (b1.dsubst τ).dshift).dsubst ρ =
              (Tm.fst b1).dsubst (DSub.comp (DSub.comp ρ DSub.shift) τ) := by
            simp only [Tm.dshift, Tm.dsubst, Tm.dsubst_comp, DSub.comp_assoc]
          rw [hd, htm1, htm2]; exact h1)
      simpa only [DSub.comp_assoc, dsub_single_var0_wk1, DSub.id_comp] using h0
    -- 2. `fstFill1.dsubst1 r' = p1_1` and `fstFill2.dsubst1 r' = p1_2`
    have hFill_r' : fstFill1.dsubst1 (r'.subst τ) = p1_1 ∧ fstFill2.dsubst1 (r'.subst τ) = p1_2 := by
      constructor <;> (simp only [fstFill1, fstFill2, p1_1, p1_2, Tm.dsubst1, Tm.dsubst,
        Ty.dsubst_comp, Tm.dsubst_comp, DSub.comp_assoc, dsub_lift_single_wk1, Ty.dsubst_id,
        Dim.dshift, Dim.subst_comp, DSub.single_shift, Dim.subst_var,
        Cof.dshift, Cof.dsubst_comp, Tm.dshift, DSub.id_comp]; rfl)
    have hP1eq : RA.rel (DSub.comp τ (DSub.comp (DSub.single r') σ)) p1_1 p1_2 := by
      have h0 := hAv0.res (DSub.single (r'.subst τ)) hFill
      rw [← Tm.dsubst1, ← Tm.dsubst1, hFill_r'.1, hFill_r'.2, DSub.comp_assoc,
        dsub_single_comp_lift, ← DSub.comp_assoc] at h0
      exact h0
    -- 3. `fstFill1.dsubst1 r ~ fst b1[τ]` and on `φ1`: `fstFill1[ρ.lift] ~ fst t1[(ρ∘τ).lift]`
    have hFill_r : RA.rel (DSub.comp τ (DSub.comp (DSub.single r) σ))
        (fstFill1.dsubst1 (r.subst τ)) (.fst (b1.dsubst τ)) := by
      have hEq : fstFill1.dsubst1 (r.subst τ) =
          .com P1' (r.subst τ) (r.subst τ) (φ1.dsubst τ) (.fst (t1.dsubst (DSub.lift τ))) (.fst (b1.dsubst τ)) := by
        simp only [fstFill1, Tm.dsubst1, Tm.dsubst, Ty.dsubst_comp, Tm.dsubst_comp, DSub.comp_assoc,
          dsub_lift_single_wk1, Ty.dsubst_id, Dim.dshift, Dim.subst_comp,
          DSub.single_shift, Dim.subst_var, Cof.dshift, Cof.dsubst_comp, Tm.dshift, DSub.id_comp]
        rfl
      rw [hEq]
      exact com_refl_eq hAv0 rfl (hAv0.refl_left (hAv0.res τ (fst_ok hb)))
    have hFill_face : ∀ {p : Nat} (ρ : DSub p m), CofSat ρ (φ1.dsubst τ) →
        RA.rel (DSub.comp (DSub.lift (DSub.comp ρ τ)) σ)
          (fstFill1.dsubst (DSub.lift ρ)) (.fst (t1.dsubst (DSub.lift (DSub.comp ρ τ)))) := by
      intro p ρ hρ
      rw [cofSat_dsubst] at hρ
      have hφ' : CofSat DSub.id ((φ1.dsubst τ).dshift.dsubst (DSub.lift ρ)) := by
        simp only [Cof.dshift, cofSat_dsubst, DSub.id_comp, dsub_lift_comp_shift, ← DSub.comp_assoc]
        exact cofSat_mono DSub.shift (DSub.comp ρ τ) φ1 hρ
      have hFt := hAv0.refl_left (fst_ok (ht (DSub.comp ρ τ) hρ))
      have hEqT : (((Tm.fst ((t1.dsubst (DSub.lift τ)).dsubst DSub.wk1)).dsubst (DSub.lift (DSub.lift ρ))).dsubst1
          ((.var 0 : Dim (m + 1)).subst (DSub.lift ρ))) =
          .fst (t1.dsubst (DSub.lift (DSub.comp ρ τ))) := by
        have hvar0 : (.var 0 : Dim (m + 1)).subst (DSub.lift ρ) = .var 0 := rfl
        rw [hvar0]
        simp only [Tm.dsubst1, Tm.dsubst, Tm.dsubst_comp]
        congr 2
        rw [DSub.comp_assoc (DSub.lift (DSub.lift ρ)), dsub_lift_lift_wk1,
          DSub.comp_assoc (DSub.single _), DSub.comp_assoc (DSub.single _),
          dsub_single_var0_wk1, DSub.id_comp, DSub.lift_comp]
      have h0 := com_face_eq hAv0
        (A := (P1'.dsubst DSub.wk1).dsubst (DSub.lift (DSub.lift ρ)))
        (r := (r.subst τ).dshift.subst (DSub.lift ρ)) (r' := (.var 0 : Dim (m + 1)).subst (DSub.lift ρ))
        (φ := (φ1.dsubst τ).dshift.dsubst (DSub.lift ρ))
        (t := (Tm.fst ((t1.dsubst (DSub.lift τ)).dsubst DSub.wk1)).dsubst (DSub.lift (DSub.lift ρ)))
        (b := (Tm.fst (b1.dsubst τ).dshift).dsubst (DSub.lift ρ))
        hφ'
        (by rw [hEqT]; exact hFt)
        (fun η hrrη => by
          have hrr' : Dim.subst (DSub.comp (DSub.comp η DSub.shift) (DSub.comp ρ τ)) r = η 0 := by
            have hvar0 : (.var 0 : Dim (m + 1)).subst (DSub.lift ρ) = .var 0 := rfl
            rw [hvar0] at hrrη
            simpa only [Dim.dshift, Dim.subst_var, Dim.subst_comp, dsub_lift_comp_shift,
              DSub.comp_assoc] using hrrη
          have hρ' : CofSat (DSub.comp (DSub.comp η DSub.shift) (DSub.comp ρ τ)) φ1 :=
            cofSat_mono (DSub.comp η DSub.shift) (DSub.comp ρ τ) φ1 hρ
          have hbd1 := fst_ok (hbd (DSub.comp (DSub.comp η DSub.shift) (DSub.comp ρ τ)) hρ')
          have hSubEq : DSub.comp (DSub.comp (DSub.comp η DSub.shift) (DSub.comp ρ τ)) (DSub.single r) =
              DSub.comp η (DSub.lift (DSub.comp ρ τ)) := by
            rw [dsub_comp_single, hrr', ← dsubExt_comp_lift, dsub_eta_ext]
          have hd : DSub.comp (DSub.comp (DSub.comp η DSub.shift) (DSub.comp ρ τ)) (DSub.comp (DSub.single r) σ) =
              DSub.comp η (DSub.comp (DSub.lift (DSub.comp ρ τ)) σ) := by
            rw [DSub.comp_assoc, hSubEq, ← DSub.comp_assoc]
          have htm1 : ((Tm.fst (t1.dsubst1 r)).dsubst (DSub.comp (DSub.comp η DSub.shift) (DSub.comp ρ τ))) =
              ((((Tm.fst ((t1.dsubst (DSub.lift τ)).dsubst DSub.wk1)).dsubst (DSub.lift (DSub.lift ρ))).dsubst1
                ((.var 0 : Dim (m + 1)).subst (DSub.lift ρ))).dsubst η) := by
            rw [hEqT]
            simp only [Tm.dsubst, Tm.dsubst1, Tm.dsubst_comp, hSubEq]
          have htm2 : ((Tm.fst b1).dsubst (DSub.comp (DSub.comp η DSub.shift) (DSub.comp ρ τ))) =
              (((Tm.fst (b1.dsubst τ).dshift).dsubst (DSub.lift ρ)).dsubst η) := by
            simp only [Tm.dshift, Tm.dsubst, Tm.dsubst_comp, dsub_lift_comp_shift, DSub.comp_assoc]
          rw [hd] at hbd1
          simp only [Tm.dsubst] at htm1 htm2
          rw [htm1, htm2] at hbd1
          exact hAv0.sym hbd1)
      have hEqL : fstFill1.dsubst (DSub.lift ρ) =
          .com ((P1'.dsubst DSub.wk1).dsubst (DSub.lift (DSub.lift ρ)))
            ((r.subst τ).dshift.subst (DSub.lift ρ)) ((.var 0 : Dim (m + 1)).subst (DSub.lift ρ))
            ((φ1.dsubst τ).dshift.dsubst (DSub.lift ρ))
            ((Tm.fst ((t1.dsubst (DSub.lift τ)).dsubst DSub.wk1)).dsubst (DSub.lift (DSub.lift ρ)))
            ((Tm.fst (b1.dsubst τ).dshift).dsubst (DSub.lift ρ)) := rfl
      rw [hEqL, ← hEqT]; exact h0
    -- 4. Second projection `p2_1 ~ p2_2` via `hKanB0 (DSub.comp (DSub.lift τ) σ) hFill`
    have hP2eq : (RB.at (DSub.comp (DSub.lift τ) σ) fstFill1).rel (DSub.single (r'.subst τ))
        (.com (Q1'.tsubst1 fstFill1) (r.subst τ) (r'.subst τ) (φ1.dsubst τ)
          (.snd (t1.dsubst (DSub.lift τ))) (.snd (b1.dsubst τ)))
        (.com (Q2'.tsubst1 fstFill2) (r.subst τ) (r'.subst τ) (φ2.dsubst τ)
          (.snd (t2.dsubst (DSub.lift τ))) (.snd (b2.dsubst τ))) := by
      refine KanTy.at_id (hKanB0 (DSub.comp (DSub.lift τ) σ) hFill)
        (by
          have h0 := hQ1' DSub.id (hAv0.refl_left (by simpa only [DSub.id_comp] using hFill))
          simpa only [Ty.dsubst_id, DSub.id_comp] using h0)
        (by
          have h0 := hQ2' DSub.id (hAv0.refl_right (by simpa only [DSub.id_comp] using hFill))
          simp only [Ty.dsubst_id, DSub.id_comp] at h0
          rw [hBeq0 hFill]; exact h0)
        (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (φ2.dsubst τ)
        (.snd (t1.dsubst (DSub.lift τ))) (.snd (t2.dsubst (DSub.lift τ)))
        (.snd (b1.dsubst τ)) (.snd (b2.dsubst τ))
        (fun ρ => by rw [cofSat_dsubst, cofSat_dsubst]; exact hφ (DSub.comp ρ τ))
        (fun ρ hρ => by
          have hρ' := (cofSat_dsubst ..).mp hρ
          have hsnd := snd_ok (ht (DSub.comp ρ τ) hρ')
          have hEqF := hBeq0 (hFill_face ρ hρ)
          have hsnd' : (RB.at (DSub.comp (DSub.lift (DSub.comp ρ τ)) σ) (fstFill1.dsubst (DSub.lift ρ))).rel DSub.id
              (.snd (t1.dsubst (DSub.lift (DSub.comp ρ τ)))) (.snd (t2.dsubst (DSub.lift (DSub.comp ρ τ)))) := by
            rw [hEqF]; exact hsnd
          simpa only [Tm.dsubst, Tm.dsubst_comp, DSub.lift_comp, FamPer.at_rel,
            DSub.id_comp, Tm.dsubst_id, DSub.comp_assoc] using hsnd')
        (by
          have hsnd := snd_ok (hSigv0.res τ hb)
          rw [← hBeq0 hFill_r] at hsnd
          simp only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] at hsnd ⊢
          rw [DSub.comp_assoc, dsub_single_comp_lift, ← DSub.comp_assoc, ← Tm.dsubst1]
          exact hsnd)
        (fun ρ hρ => by
          have hρ' := (cofSat_dsubst ..).mp hρ
          have hsnd := snd_ok (hbd (DSub.comp ρ τ) hρ')
          have hFr := hAv0.res ρ hFill_r
          have hFbd := fst_ok (hbd (DSub.comp ρ τ) hρ')
          rw [DSub.comp_assoc] at hFr
          have hEq := hBeq0 (hAv0.trans hFr
            (hAv0.sym (by simpa only [Tm.dsubst, Tm.dsubst_comp] using hFbd)))
          have hsnd' : (RB.at (DSub.comp (DSub.comp ρ τ) (DSub.comp (DSub.single r) σ))
              ((fstFill1.dsubst1 (r.subst τ)).dsubst ρ)).rel DSub.id
              (.snd ((t1.dsubst1 r).dsubst (DSub.comp ρ τ))) (.snd (b1.dsubst (DSub.comp ρ τ))) := by
            rw [hEq]
            simpa only [Tm.dsubst1, Tm.dsubst_comp] using hsnd
          have hGoalSub : DSub.comp (DSub.comp ρ (DSub.single (r.subst τ))) (DSub.comp (DSub.lift τ) σ) =
              DSub.comp (DSub.comp ρ τ) (DSub.comp (DSub.single r) σ) := by
            rw [← DSub.comp_assoc, DSub.comp_assoc (DSub.single _), dsub_single_comp_lift,
              ← DSub.comp_assoc, DSub.comp_assoc]
          simp only [Tm.dsubst, Tm.dsubst1, Tm.dsubst_comp, FamPer.at_rel, DSub.id_comp] at hsnd' ⊢
          rw [hGoalSub]
          simpa only [DSub.comp_assoc, dsub_single_comp_lift] using hsnd')
    have hP2eq' : (RB.at (DSub.comp τ (DSub.comp (DSub.single r') σ)) p1_1).rel DSub.id
        (.com (Q1'.tsubst1 fstFill1) (r.subst τ) (r'.subst τ) (φ1.dsubst τ)
          (.snd (t1.dsubst (DSub.lift τ))) (.snd (b1.dsubst τ)))
        (.com (Q2'.tsubst1 fstFill2) (r.subst τ) (r'.subst τ) (φ2.dsubst τ)
          (.snd (t2.dsubst (DSub.lift τ))) (.snd (b2.dsubst τ))) := by
      simp only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] at hP2eq ⊢
      rw [DSub.comp_assoc, dsub_single_comp_lift, ← DSub.comp_assoc, ← Tm.dsubst1, hFill_r'.1] at hP2eq
      exact hP2eq
    exact pair_ok hAv0 hBv0 hBeq0 hP1eq hP2eq'
  -- Apply `com_from_reduct` with `w1 = comSigmaReduct P1 Q1 ...`, `w2 = comSigmaReduct P2 Q2 ...`
  have hFinal : ((SigmaPer RA RB).res σ).rel (DSub.single r')
      (.com A1 r r' φ1 t1 b1) (.com A2 r r' φ2 t2 b2) := by
    refine com_from_reduct (RA := (SigmaPer RA RB).res σ) (hSigv0.res_valid σ) hφ
      (fun τ hτ => by simpa only [CubPer.res_rel] using ht τ hτ)
      (by simpa only [CubPer.res_rel] using hb)
      (fun τ hτ => by simpa only [CubPer.res_rel, DSub.comp_assoc] using hbd τ hτ)
      fun _ _ => ?_
    let w1 : Tm k 0 := comSigmaReduct P1 Q1 r r' φ1 t1 b1
    let w2 : Tm k 0 := comSigmaReduct P2 Q2 r r' φ2 t2 b2
    have hw12 : (SigmaPer RA RB).rel (DSub.comp (DSub.single r') σ) w1 w2 := by
      have h0 := hReductOk DSub.id P1 P2 Q1 Q2
        (by simpa only [DSub.lift_id, DSub.id_comp] using hP1)
        (by simpa only [DSub.lift_id, DSub.id_comp] using hP2)
        (fun {_} ρ {_ _} ha => by
          have h1 := hQ1 ρ (by simpa only [DSub.lift_id, DSub.id_comp] using ha)
          simpa only [DSub.lift_id, DSub.id_comp] using h1)
        (fun {_} ρ {_ _} ha => by
          have h1 := hQ2 ρ (by simpa only [DSub.lift_id, DSub.id_comp] using ha)
          simpa only [DSub.lift_id, DSub.id_comp] using h1)
      simpa only [DSub.id_comp, DSub.lift_id, Dim.subst_id, Cof.dsubst_id, Tm.dsubst_id] using h0
    have hSigRefl : ∀ {m : Nat} (τ : DSub m k), r.subst τ = r'.subst τ →
        ∀ (P : Ty (k + 1) 0) (Q : Ty (k + 1) 1) (φ : Cof k) (t : Tm (k + 1) 0) (b : Tm k 0),
          (SigmaPer RA RB).rel (DSub.comp τ (DSub.comp (DSub.single r') σ)) (b.dsubst τ) (b.dsubst τ) →
          (SigmaPer RA RB).rel (DSub.comp τ (DSub.comp (DSub.single r') σ)) (b.dsubst τ)
            ((comSigmaReduct P Q r r' φ t b).dsubst τ) := by
      intro m τ hrrτ P Q φ t b hbSide
      rw [comSigmaReduct_dsubst]
      have hFstB := fst_ok hbSide
      have hSndB := snd_ok hbSide
      have hBv := hBv0 hFstB
      have hFstC := com_refl_eq hAv0 (A := P.dsubst (DSub.lift τ)) (φ := φ.dsubst τ)
        (t := .fst (t.dsubst (DSub.lift τ))) hrrτ hFstB
      have hSndC := com_refl_eq hBv
        (A := (Q.dsubst (DSub.lift τ)).tsubst1
          (.com ((P.dsubst (DSub.lift τ)).dsubst DSub.wk1) (r.subst τ).dshift (.var 0) (φ.dsubst τ).dshift
            (.fst ((t.dsubst (DSub.lift τ)).dsubst DSub.wk1)) (.fst (b.dsubst τ).dshift)))
        (φ := φ.dsubst τ) (t := .snd (t.dsubst (DSub.lift τ))) hrrτ hSndB
      have hFstPair := fst_pair_eq hAv0 (b := .com ((Q.dsubst (DSub.lift τ)).tsubst1
          (.com ((P.dsubst (DSub.lift τ)).dsubst DSub.wk1) (r.subst τ).dshift (.var 0) (φ.dsubst τ).dshift
            (.fst ((t.dsubst (DSub.lift τ)).dsubst DSub.wk1)) (.fst (b.dsubst τ).dshift)))
          (r.subst τ) (r'.subst τ) (φ.dsubst τ) (.snd (t.dsubst (DSub.lift τ))) (.snd (b.dsubst τ)))
        (hAv0.refl_left hFstC)
      have hSndPair := snd_pair_eq hBv (a := .com (P.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (φ.dsubst τ)
          (.fst (t.dsubst (DSub.lift τ))) (.fst (b.dsubst τ)))
        (hBv.refl_left hSndC)
      exact ⟨hAv0.sym (hAv0.trans hFstPair hFstC),
        by simpa only [comSigmaReduct, FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using hBv.sym (hBv.trans hSndPair hSndC)⟩
    have hSigFace : ∀ {m : Nat} (τ : DSub m k),
        ∀ (P : Ty (k + 1) 0) (Q : Ty (k + 1) 1) (φ : Cof k) (t : Tm (k + 1) 0) (b : Tm k 0),
          CofSat τ φ →
          (SigmaPer RA RB).rel (DSub.comp τ (DSub.comp (DSub.single r') σ)) ((t.dsubst1 r').dsubst τ) ((t.dsubst1 r').dsubst τ) →
          (∀ {p : Nat} (ρ : DSub p m),
            (SigmaPer RA RB).rel (DSub.comp ρ (DSub.comp τ (DSub.comp (DSub.single r) σ)))
              (((t.dsubst1 r).dsubst τ).dsubst ρ) ((b.dsubst τ).dsubst ρ)) →
          (SigmaPer RA RB).rel (DSub.comp τ (DSub.comp (DSub.single r') σ)) ((t.dsubst1 r').dsubst τ)
            ((comSigmaReduct P Q r r' φ t b).dsubst τ) := by
      intro m τ P Q φ t b hφτ htSide hbdSide
      rw [comSigmaReduct_dsubst]
      have hφτ0 : CofSat DSub.id (φ.dsubst τ) := by rwa [cofSat_dsubst, DSub.id_comp]
      have hFstT := fst_ok htSide
      have hSndT := snd_ok htSide
      have hBv := hBv0 hFstT
      have hFstC := com_face_eq hAv0 (A := P.dsubst (DSub.lift τ))
        (r := r.subst τ) (r' := r'.subst τ) (φ := φ.dsubst τ)
        (t := .fst (t.dsubst (DSub.lift τ))) (b := .fst (b.dsubst τ)) hφτ0
        (by simpa only [Tm.dsubst1, Tm.dsubst, Tm.dsubst1_dsubst] using hFstT)
        (fun ρ hrrρ => by
          have hrr'' : r.subst (DSub.comp ρ τ) = r'.subst (DSub.comp ρ τ) := by
            simpa only [Dim.subst_comp] using hrrρ
          have h0 := fst_ok (hbdSide ρ)
          have hD : DSub.comp ρ (DSub.comp τ (DSub.comp (DSub.single r) σ)) =
              DSub.comp ρ (DSub.comp τ (DSub.comp (DSub.single r') σ)) := by
            rw [DSub.comp_assoc, DSub.comp_assoc, dsub_comp_single, hrr'', ← dsub_comp_single,
              ← DSub.comp_assoc, ← DSub.comp_assoc]
          rw [hD] at h0
          have hEqT : (((t.dsubst1 r).dsubst τ).dsubst ρ) = (((t.dsubst1 r').dsubst τ).dsubst ρ) := by
            rw [Tm.dsubst1_dsubst, Tm.dsubst1_dsubst, Tm.dsubst1_dsubst, Tm.dsubst1_dsubst, hrrρ]
          rw [hEqT] at h0
          simpa only [Tm.dsubst, Tm.dsubst1, Tm.dsubst1_dsubst] using hAv0.sym h0)
      have hSndC := com_face_eq hBv
        (A := (Q.dsubst (DSub.lift τ)).tsubst1
          (.com ((P.dsubst (DSub.lift τ)).dsubst DSub.wk1) (r.subst τ).dshift (.var 0) (φ.dsubst τ).dshift
            (.fst ((t.dsubst (DSub.lift τ)).dsubst DSub.wk1)) (.fst (b.dsubst τ).dshift)))
        (r := r.subst τ) (r' := r'.subst τ) (φ := φ.dsubst τ)
        (t := .snd (t.dsubst (DSub.lift τ))) (b := .snd (b.dsubst τ)) hφτ0
        (by simpa only [Tm.dsubst1, Tm.dsubst, Tm.dsubst1_dsubst] using hSndT)
        (fun ρ hrrρ => by
          have hrr'' : r.subst (DSub.comp ρ τ) = r'.subst (DSub.comp ρ τ) := by
            simpa only [Dim.subst_comp] using hrrρ
          have h0 := snd_ok (hbdSide ρ)
          have hD : DSub.comp ρ (DSub.comp τ (DSub.comp (DSub.single r) σ)) =
              DSub.comp ρ (DSub.comp τ (DSub.comp (DSub.single r') σ)) := by
            rw [DSub.comp_assoc, DSub.comp_assoc, dsub_comp_single, hrr'', ← dsub_comp_single,
              ← DSub.comp_assoc, ← DSub.comp_assoc]
          rw [hD] at h0
          have hEqT : (((t.dsubst1 r).dsubst τ).dsubst ρ) = (((t.dsubst1 r').dsubst τ).dsubst ρ) := by
            rw [Tm.dsubst1_dsubst, Tm.dsubst1_dsubst, Tm.dsubst1_dsubst, Tm.dsubst1_dsubst, hrrρ]
          rw [hEqT] at h0
          have h0' : (RB.at (DSub.comp τ (DSub.comp (DSub.single r') σ)) (.fst ((t.dsubst1 r').dsubst τ))).rel
              (DSub.comp ρ DSub.id) (((Tm.snd ((t.dsubst1 r').dsubst τ)).dsubst ρ)) ((Tm.snd (b.dsubst τ)).dsubst ρ) := by
            simpa only [Tm.dsubst, FamPer.at_rel, DSub.id_comp, DSub.comp_id, Tm.dsubst_id, DSub.comp_assoc] using h0
          simpa only [Tm.dsubst, Tm.dsubst1, Tm.dsubst1_dsubst] using hBv.sym h0')
      have hFstPair := fst_pair_eq hAv0
        (b := .com ((Q.dsubst (DSub.lift τ)).tsubst1
          (.com ((P.dsubst (DSub.lift τ)).dsubst DSub.wk1) (r.subst τ).dshift (.var 0) (φ.dsubst τ).dshift
            (.fst ((t.dsubst (DSub.lift τ)).dsubst DSub.wk1)) (.fst (b.dsubst τ).dshift)))
          (r.subst τ) (r'.subst τ) (φ.dsubst τ) (.snd (t.dsubst (DSub.lift τ))) (.snd (b.dsubst τ)))
        (hAv0.refl_left hFstC)
      have hSndPair := snd_pair_eq hBv
        (a := .com (P.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (φ.dsubst τ)
          (.fst (t.dsubst (DSub.lift τ))) (.fst (b.dsubst τ)))
        (hBv.refl_left hSndC)
      exact ⟨by simpa only [comSigmaReduct, Tm.dsubst1, Tm.dsubst, Tm.dsubst1_dsubst] using
               hAv0.sym (hAv0.trans hFstPair hFstC),
        by
          have hSnd := hBv.sym (hBv.trans hSndPair hSndC)
          simp only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] at hSnd
          simpa only [comSigmaReduct, Tm.dsubst, Tm.dsubst1, Tm.dsubst1_dsubst] using hSnd⟩
    refine ⟨w1, w2, by simpa only [CubPer.res_rel] using hw12, fun τ hrrτ => ?_, fun τ hφτ => ?_,
      fun τ hrrτ hφτ => ?_⟩
    · have hbτ : (SigmaPer RA RB).rel (DSub.comp τ (DSub.comp (DSub.single r') σ)) (b1.dsubst τ) (b2.dsubst τ) := by
        have h0 := hSigv0.res τ hb
        rwa [DSub.comp_assoc, dsub_comp_single, hrrτ, ← dsub_comp_single, ← DSub.comp_assoc] at h0
      exact ⟨by simpa only [CubPer.res_rel, DSub.comp_assoc] using hSigRefl τ hrrτ P1 Q1 φ1 t1 b1 (hSigv0.refl_left hbτ),
             by simpa only [CubPer.res_rel, DSub.comp_assoc] using hSigRefl τ hrrτ P2 Q2 φ2 t2 b2 (hSigv0.refl_right hbτ)⟩
    · have hφτ2 := (hφ τ).mp hφτ
      have htτ := hSigv0.res (DSub.single (r'.subst τ)) (ht τ hφτ)
      rw [DSub.comp_assoc, dsub_single_comp_lift, ← DSub.comp_assoc, ← Tm.dsubst1, ← Tm.dsubst1,
        ← Tm.dsubst1_dsubst, ← Tm.dsubst1_dsubst] at htτ
      have hbd1 : ∀ {p : Nat} (ρ : DSub p _),
          (SigmaPer RA RB).rel (DSub.comp ρ (DSub.comp τ (DSub.comp (DSub.single r) σ)))
            (((t1.dsubst1 r).dsubst τ).dsubst ρ) ((b1.dsubst τ).dsubst ρ) := fun ρ => by
        have h0 := hbd (DSub.comp ρ τ) (cofSat_mono ρ τ φ1 hφτ)
        simpa only [Tm.dsubst_comp, DSub.comp_assoc] using h0
      have hbd2 : ∀ {p : Nat} (ρ : DSub p _),
          (SigmaPer RA RB).rel (DSub.comp ρ (DSub.comp τ (DSub.comp (DSub.single r) σ)))
            (((t2.dsubst1 r).dsubst τ).dsubst ρ) ((b2.dsubst τ).dsubst ρ) := fun ρ => by
        have h0 := hbd1 ρ
        have ht_r := hSigv0.res (DSub.single (r.subst (DSub.comp ρ τ))) (ht (DSub.comp ρ τ) (cofSat_mono ρ τ φ1 hφτ))
        rw [DSub.comp_assoc, dsub_single_comp_lift, ← DSub.comp_assoc, ← Tm.dsubst1, ← Tm.dsubst1,
          ← Tm.dsubst1_dsubst, ← Tm.dsubst1_dsubst] at ht_r
        have hb_r := hSigv0.res (DSub.comp ρ τ) hb
        simpa only [Tm.dsubst_comp, DSub.comp_assoc] using
          hSigv0.trans (hSigv0.sym ht_r) (hSigv0.trans (by simpa only [Tm.dsubst_comp, DSub.comp_assoc] using h0) hb_r)
      exact ⟨by simpa only [CubPer.res_rel, DSub.comp_assoc] using
               hSigFace τ P1 Q1 φ1 t1 b1 hφτ (hSigv0.refl_left htτ) hbd1,
             by simpa only [CubPer.res_rel, DSub.comp_assoc] using
               hSigFace τ P2 Q2 φ2 t2 b2 hφτ2 (hSigv0.refl_right htτ) hbd2⟩
    · have hφτ2 : ¬ CofSat τ φ2 := fun hc => hφτ ((hφ τ).mpr hc)
      have hf1 := (cofEvalId_dsubst_false_iff τ φ1).mpr hφτ
      have hf2 := (cofEvalId_dsubst_false_iff τ φ2).mpr hφτ2
      have hH1 := hHead1Fn (DSub.comp (DSub.lift τ) σ)
        (by
          have h0 := semTyAt_dsubst (DSub.lift τ) hA1
          rwa [Ty.dsubst_comp, CubPer.res_comp] at h0)
      have hH2 := hHead2Fn (DSub.comp (DSub.lift τ) σ)
        (by
          have h0 := semTyAt_dsubst (DSub.lift τ) hA2
          rwa [Ty.dsubst_comp, CubPer.res_comp] at h0)
      obtain ⟨P1', Q1', hsP1', hP1', hQ1'⟩ := hH1
      obtain ⟨P2', Q2', hsP2', hP2', hQ2'⟩ := hH2
      have hStep1 : Steps S (.com (A1.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ)
          (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ))
          (comSigmaReduct P1' Q1' (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ)) :=
        (steps_com_ty hrrτ hf1 hsP1').trans (Steps.single (Step.com_sigma _ _ _ _ _ _ _ hrrτ hf1))
      have hStep2 : Steps S (.com (A2.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ)
          (φ2.dsubst τ) (t2.dsubst (DSub.lift τ)) (b2.dsubst τ))
          (comSigmaReduct P2' Q2' (r.subst τ) (r'.subst τ) (φ2.dsubst τ) (t2.dsubst (DSub.lift τ)) (b2.dsubst τ)) :=
        (steps_com_ty hrrτ hf2 hsP2').trans (Steps.single (Step.com_sigma _ _ _ _ _ _ _ hrrτ hf2))
      have hRed12 := hReductOk τ P1' P2' Q1' Q2' hP1' hP2' hQ1' hQ2'
      have hRed1w := hReductOk τ P1' (P2.dsubst (DSub.lift τ)) Q1' (Q2.dsubst (DSub.lift τ))
        hP1'
        (by have h0 := semTyAt_dsubst (DSub.lift τ) hP2; rwa [Ty.dsubst_comp, CubPer.res_comp] at h0)
        hQ1'
        (fun {_} ρ {_ _} ha => by
          have h0 := hQ2 (DSub.comp ρ (DSub.lift τ)) (by simpa only [DSub.comp_assoc] using ha)
          simpa only [Ty.dsubst_comp, DSub.comp_assoc] using h0)
      have hW12 : (SigmaPer RA RB).rel (DSub.comp τ (DSub.comp (DSub.single r') σ)) (w1.dsubst τ) (w2.dsubst τ) :=
        hSigv0.res τ hw12
      simp only [w1, w2, comSigmaReduct_dsubst] at hW12
      have hEq1 : (SigmaPer RA RB).rel (DSub.comp τ (DSub.comp (DSub.single r') σ))
          (comSigmaReduct P1' Q1' (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ))
          (w1.dsubst τ) := by
        simp only [w1, comSigmaReduct_dsubst]
        exact hSigv0.trans hRed1w (hSigv0.sym hW12)
      have hEq2 : (SigmaPer RA RB).rel (DSub.comp τ (DSub.comp (DSub.single r') σ))
          (comSigmaReduct P2' Q2' (r.subst τ) (r'.subst τ) (φ2.dsubst τ) (t2.dsubst (DSub.lift τ)) (b2.dsubst τ))
          (w2.dsubst τ) := by
        simp only [w2, comSigmaReduct_dsubst]
        exact hSigv0.trans (hSigv0.sym hRed12) hRed1w
      exact ⟨_, _, hStep1, hStep2,
        by simpa only [CubPer.res_rel, DSub.comp_assoc] using hEq1,
        by simpa only [CubPer.res_rel, DSub.comp_assoc] using hEq2⟩
  simpa only [CubPer.res_rel] using hFinal

/-- Dimension substitution identity:
    `DSub.comp (DSub.lift ρ) DSub.swap01 = dsubExt (DSub.lift (DSub.comp ρ DSub.shift)) (ρ 0).dshift`. -/
theorem dsub_lift_comp_swap01 {p m : Nat} (ρ : DSub p (m + 1)) :
    DSub.comp (DSub.lift ρ) DSub.swap01 = dsubExt (DSub.lift (DSub.comp ρ DSub.shift)) (ρ 0).dshift := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · refine Fin.cases ?_ (fun l => ?_) j
    · rfl
    · simp only [DSub.comp, DSub.lift, DSub.swap01, dsubExt, DSub.shift, Fin.cases_succ, Dim.subst]
      cases ρ l.succ <;> rfl

/-- Core lemma: `comPathPReduct` preserves `PathPPer` for any semantically equal `(P1', u0', u1') ~ (P2', v0', v1')`. -/
private theorem comPathPReduct_ok {S : Sig} {l d k : Nat} {A10 A20 : Ty (d + 1) 0}
    {a0 a1 : Tm d 0} {RA : CubPer (d + 1)}
    (hA0 : SemTyAt S l A10 A20 RA)
    (hKanA0 : KanTy S l A10 A20 RA)
    {σ : DSub (k + 1) d} {r r' : Dim k} {φ1 φ2 : Cof k}
    {t1 t2 : Tm (k + 1) 0} {b1 b2 : Tm k 0}
    (hφ : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 ↔ CofSat τ φ2)
    (ht : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
      (PathPPer RA a0 a1).rel (DSub.comp (DSub.lift τ) σ) (t1.dsubst (DSub.lift τ)) (t2.dsubst (DSub.lift τ)))
    (hb : (PathPPer RA a0 a1).rel (DSub.comp (DSub.single r) σ) b1 b2)
    (hbd : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
      (PathPPer RA a0 a1).rel (DSub.comp τ (DSub.comp (DSub.single r) σ)) ((t1.dsubst1 r).dsubst τ) (b1.dsubst τ)) :
    ∀ {m : Nat} (τ : DSub m k)
      (P1' P2' : Ty (m + 2) 0) (u0' u1' v0' v1' : Tm (m + 1) 0),
      SemTyAt S l P1' (A10.dsubst (DSub.lift (DSub.comp (DSub.lift τ) σ)))
        (RA.res (DSub.lift (DSub.comp (DSub.lift τ) σ))) →
      SemTyAt S l P2' (A20.dsubst (DSub.lift (DSub.comp (DSub.lift τ) σ)))
        (RA.res (DSub.lift (DSub.comp (DSub.lift τ) σ))) →
      RA.rel (dsubExt (DSub.comp (DSub.lift τ) σ) .zero) u0' (a0.dsubst (DSub.comp (DSub.lift τ) σ)) →
      RA.rel (dsubExt (DSub.comp (DSub.lift τ) σ) .zero) v0' (a0.dsubst (DSub.comp (DSub.lift τ) σ)) →
      RA.rel (dsubExt (DSub.comp (DSub.lift τ) σ) .one) u1' (a1.dsubst (DSub.comp (DSub.lift τ) σ)) →
      RA.rel (dsubExt (DSub.comp (DSub.lift τ) σ) .one) v1' (a1.dsubst (DSub.comp (DSub.lift τ) σ)) →
      (PathPPer RA a0 a1).rel (DSub.comp τ (DSub.comp (DSub.single r') σ))
        (comPathPReduct P1' u0' u1' (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ))
        (comPathPReduct P2' v0' v1' (r.subst τ) (r'.subst τ) (φ2.dsubst τ) (t2.dsubst (DSub.lift τ)) (b2.dsubst τ)) := by
    have hAv0 : PerValid S RA := semTyAt_valid hA0
    have hPathV0 : PerValid S (PathPPer RA a0 a1) := perValid_pathP hAv0
    intro m τ P1' P2' u0' u1' v0' v1' hP1' hP2' hu0' hv0' hu1' hv1'
    let φ_ext1 : Cof (m + 1) := .cor (φ1.dsubst τ).dshift (.cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one))
    let φ_ext2 : Cof (m + 1) := .cor (φ2.dsubst τ).dshift (.cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one))
    let tube1 : Tm (m + 2) 0 :=
      .split (φ1.dsubst τ).dshift.dshift (.papp ((t1.dsubst (DSub.lift τ)).dsubst DSub.wk1) (.var 1))
        (.cor (.ceq (.var 1) .zero) (.ceq (.var 1) .one))
        (.split (.ceq (.var 1) .zero) (u0'.dsubst DSub.wk1)
                (.ceq (.var 1) .one) (u1'.dsubst DSub.wk1))
    let tube2 : Tm (m + 2) 0 :=
      .split (φ2.dsubst τ).dshift.dshift (.papp ((t2.dsubst (DSub.lift τ)).dsubst DSub.wk1) (.var 1))
        (.cor (.ceq (.var 1) .zero) (.ceq (.var 1) .one))
        (.split (.ceq (.var 1) .zero) (v0'.dsubst DSub.wk1)
                (.ceq (.var 1) .one) (v1'.dsubst DSub.wk1))
    let cap1 : Tm (m + 1) 0 := .papp (b1.dsubst τ).dshift (.var 0)
    let cap2 : Tm (m + 1) 0 := .papp (b2.dsubst τ).dshift (.var 0)
    let σ_sw : DSub (m + 2) (d + 1) := DSub.comp DSub.swap01 (DSub.lift (DSub.comp (DSub.lift τ) σ))
    -- 1. Key cube-map identities along `σ_sw`
    have hSubR' : DSub.comp (DSub.single (r'.subst τ).dshift) σ_sw =
        DSub.lift (DSub.comp τ (DSub.comp (DSub.single r') σ)) := by
      simp only [σ_sw]
      rw [DSub.comp_assoc, dsub_single_dshift_swap01, DSub.lift_comp, DSub.comp_assoc,
        dsub_single_comp_lift, ← DSub.comp_assoc]
    have hSubR : DSub.comp (DSub.single (r.subst τ).dshift) σ_sw =
        DSub.lift (DSub.comp τ (DSub.comp (DSub.single r) σ)) := by
      simp only [σ_sw]
      rw [DSub.comp_assoc, dsub_single_dshift_swap01, DSub.lift_comp, DSub.comp_assoc,
        dsub_single_comp_lift, ← DSub.comp_assoc]
    have hSubLift : ∀ {p : Nat} (ρ : DSub p (m + 1)),
        DSub.comp (DSub.lift ρ) σ_sw =
        dsubExt (DSub.comp (DSub.lift (DSub.comp (DSub.comp ρ DSub.shift) τ)) σ) (ρ 0).dshift := by
      intro p ρ
      simp only [σ_sw]
      rw [DSub.comp_assoc, dsub_lift_comp_swap01, dsubExt_comp_lift, DSub.comp_assoc, DSub.lift_comp]
    -- 2. Equivalence of `φ_ext1` and `φ_ext2`
    have hφext : ∀ {p : Nat} (ρ : DSub p (m + 1)), CofSat ρ φ_ext1 ↔ CofSat ρ φ_ext2 := by
      intro p ρ
      simp only [φ_ext1, φ_ext2, Cof.dshift, CofSat, cofSat_dsubst]
      exact or_congr (hφ (DSub.comp (DSub.comp ρ DSub.shift) τ)) Iff.rfl
    -- 3. `tube1[ρ.lift] ~ tube2[ρ.lift]` on `CofSat ρ φ_ext1`
    have hTube : ∀ {p : Nat} (ρ : DSub p (m + 1)), CofSat ρ φ_ext1 →
        RA.rel (DSub.comp (DSub.lift ρ) σ_sw) (tube1.dsubst (DSub.lift ρ)) (tube2.dsubst (DSub.lift ρ)) := by
      intro p ρ hρ
      have hcov : CofSat DSub.id (.cor ((φ1.dsubst τ).dshift.dshift.dsubst (DSub.lift ρ))
          ((Cof.cor (.ceq (.var 1) .zero) (.ceq (.var 1) .one)).dsubst (DSub.lift ρ))) := by
        simp only [Cof.dshift, CofSat, cofSat_dsubst, DSub.id_comp, dsub_lift_comp_shift,
          Cof.dsubst, Dim.subst_var, Dim.subst_zero, Dim.subst_one, Dim.subst_id]
        rcases hρ with h1 | h2 | h3
        · left
          simp only [Cof.dshift, cofSat_dsubst] at h1
          simpa only [DSub.comp_assoc] using cofSat_mono DSub.shift (DSub.comp (DSub.comp ρ DSub.shift) τ) φ1 h1
        · right; left; have h2' : ρ 0 = .zero := h2; change (ρ 0).dshift = .zero; rw [h2']; rfl
        · right; right; have h3' : ρ 0 = .one := h3; change (ρ 0).dshift = .one; rw [h3']; rfl
      have hSubZero : ∀ {q : Nat} (η : DSub q (p + 1)),
          CofSat η ((Cof.ceq (.var 1) .zero).dsubst (DSub.lift ρ)) ↔ (ρ 0).dshift.subst η = .zero := by
        intro q η
        simp only [Cof.dsubst, CofSat, Dim.subst_var, Dim.subst_zero]
        rfl
      have hSubOne : ∀ {q : Nat} (η : DSub q (p + 1)),
          CofSat η ((Cof.ceq (.var 1) .one).dsubst (DSub.lift ρ)) ↔ (ρ 0).dshift.subst η = .one := by
        intro q η
        simp only [Cof.dsubst, CofSat, Dim.subst_var, Dim.subst_one]
        rfl
      -- Helper: on `CofSat η ((φ1[τ]).dshift.dshift[ρ.lift])`, `papp (t1[τ.lift][wk1]) (var 1)` relates to `papp (t2...)`
      have hLeftOk : ∀ {q : Nat} (η : DSub q (p + 1)),
          CofSat η ((φ1.dsubst τ).dshift.dshift.dsubst (DSub.lift ρ)) →
          RA.rel (DSub.comp η (DSub.comp (DSub.lift ρ) σ_sw))
            (((Tm.papp ((t1.dsubst (DSub.lift τ)).dsubst DSub.wk1) (.var 1)).dsubst (DSub.lift ρ)).dsubst η)
            (((Tm.papp ((t2.dsubst (DSub.lift τ)).dsubst DSub.wk1) (.var 1)).dsubst (DSub.lift ρ)).dsubst η) := by
        intro q η hη
        have hη1 : CofSat (DSub.comp (DSub.comp η DSub.shift) (DSub.comp (DSub.comp ρ DSub.shift) τ)) φ1 := by
          simp only [Cof.dshift, cofSat_dsubst] at hη
          rw [← DSub.comp_assoc η (DSub.lift ρ) DSub.shift, dsub_lift_comp_shift] at hη
          simpa only [DSub.comp_assoc] using hη
        have ht0 := ht (DSub.comp (DSub.comp η DSub.shift) (DSub.comp (DSub.comp ρ DSub.shift) τ)) hη1
        have hpapp := papp_ok (hPathV0.res (DSub.single (η 0)) ht0) ((ρ 0).dshift.subst η)
        have hSubEq : DSub.comp (DSub.single (η 0)) (DSub.lift (DSub.comp (DSub.comp η DSub.shift) (DSub.comp (DSub.comp ρ DSub.shift) τ))) =
            DSub.comp η (DSub.lift (DSub.comp (DSub.comp ρ DSub.shift) τ)) := by
          rw [← DSub.lift_comp, DSub.comp_assoc, dsub_factor_lift]
        have hd : dsubExt (DSub.comp (DSub.single (η 0)) (DSub.comp (DSub.lift (DSub.comp (DSub.comp η DSub.shift) (DSub.comp (DSub.comp ρ DSub.shift) τ))) σ))
            ((ρ 0).dshift.subst η) =
            DSub.comp η (DSub.comp (DSub.lift ρ) σ_sw) := by
          rw [hSubLift, dsubExt_comp, DSub.comp_assoc, hSubEq, ← DSub.comp_assoc]
        have htm1 : ((t1.dsubst (DSub.lift (DSub.comp (DSub.comp η DSub.shift) (DSub.comp (DSub.comp ρ DSub.shift) τ)))).dsubst (DSub.single (η 0))) =
            (((t1.dsubst (DSub.lift τ)).dsubst DSub.wk1).dsubst (DSub.lift ρ)).dsubst η := by
          rw [Tm.dsubst_comp, hSubEq, Tm.dsubst_comp, Tm.dsubst_comp, Tm.dsubst_comp,
            ← DSub.comp_assoc η (DSub.lift ρ) DSub.wk1, dsub_lift_comp_wk1,
            ← DSub.comp_assoc η (DSub.lift (DSub.comp ρ DSub.shift)) (DSub.lift τ), DSub.lift_comp]
        have htm2 : ((t2.dsubst (DSub.lift (DSub.comp (DSub.comp η DSub.shift) (DSub.comp (DSub.comp ρ DSub.shift) τ)))).dsubst (DSub.single (η 0))) =
            (((t2.dsubst (DSub.lift τ)).dsubst DSub.wk1).dsubst (DSub.lift ρ)).dsubst η := by
          rw [Tm.dsubst_comp, hSubEq, Tm.dsubst_comp, Tm.dsubst_comp, Tm.dsubst_comp,
            ← DSub.comp_assoc η (DSub.lift ρ) DSub.wk1, dsub_lift_comp_wk1,
            ← DSub.comp_assoc η (DSub.lift (DSub.comp ρ DSub.shift)) (DSub.lift τ), DSub.lift_comp]
        rw [hd, htm1, htm2] at hpapp
        have hv1 : Dim.subst η (Dim.subst (DSub.lift ρ) (.var 1)) = (ρ 0).dshift.subst η := rfl
        simp only [Tm.dsubst, hv1]
        exact hpapp
      -- Helper: on `(ρ 0).dshift.subst η = .zero`, `u0'[wk1][ρ.lift][η] ~ v0'[wk1][ρ.lift][η]` and agrees with `papp t1` on `φ1`
      have hZeroOk : ∀ {q : Nat} (η : DSub q (p + 1)),
          (ρ 0).dshift.subst η = .zero →
          RA.rel (DSub.comp η (DSub.comp (DSub.lift ρ) σ_sw))
            (((u0'.dsubst DSub.wk1).dsubst (DSub.lift ρ)).dsubst η)
            (((v0'.dsubst DSub.wk1).dsubst (DSub.lift ρ)).dsubst η) ∧
          RA.rel (DSub.comp η (DSub.comp (DSub.lift ρ) σ_sw))
            (((u0'.dsubst DSub.wk1).dsubst (DSub.lift ρ)).dsubst η)
            (a0.dsubst (DSub.comp (DSub.comp η (DSub.lift (DSub.comp (DSub.comp ρ DSub.shift) τ))) σ)) := by
        intro q η h0
        have hu := hAv0.res (DSub.comp η (DSub.lift (DSub.comp ρ DSub.shift))) hu0'
        have hv := hAv0.res (DSub.comp η (DSub.lift (DSub.comp ρ DSub.shift))) hv0'
        have hd : DSub.comp (DSub.comp η (DSub.lift (DSub.comp ρ DSub.shift))) (dsubExt (DSub.comp (DSub.lift τ) σ) .zero) =
            DSub.comp η (DSub.comp (DSub.lift ρ) σ_sw) := by
          rw [hSubLift, dsubExt_comp, dsubExt_comp, h0, Dim.subst_zero]
          congr 1
          rw [DSub.comp_assoc (DSub.comp η _), ← DSub.comp_assoc η (DSub.lift _), DSub.lift_comp,
            ← DSub.comp_assoc η]
        rw [hd] at hu hv
        have htmU : u0'.dsubst (DSub.comp η (DSub.lift (DSub.comp ρ DSub.shift))) =
            ((u0'.dsubst DSub.wk1).dsubst (DSub.lift ρ)).dsubst η := by
          simp only [Tm.dsubst_comp, dsub_lift_comp_wk1]
        have htmV : v0'.dsubst (DSub.comp η (DSub.lift (DSub.comp ρ DSub.shift))) =
            ((v0'.dsubst DSub.wk1).dsubst (DSub.lift ρ)).dsubst η := by
          simp only [Tm.dsubst_comp, dsub_lift_comp_wk1]
        have htmA : (a0.dsubst (DSub.comp (DSub.lift τ) σ)).dsubst (DSub.comp η (DSub.lift (DSub.comp ρ DSub.shift))) =
            a0.dsubst (DSub.comp (DSub.comp η (DSub.lift (DSub.comp (DSub.comp ρ DSub.shift) τ))) σ) := by
          rw [Tm.dsubst_comp, DSub.comp_assoc (DSub.comp η _), ← DSub.comp_assoc η (DSub.lift _), DSub.lift_comp]
        rw [htmU, htmA] at hu
        rw [htmV, htmA] at hv
        exact ⟨hAv0.trans hu (hAv0.sym hv), hu⟩
      have hOneOk : ∀ {q : Nat} (η : DSub q (p + 1)),
          (ρ 0).dshift.subst η = .one →
          RA.rel (DSub.comp η (DSub.comp (DSub.lift ρ) σ_sw))
            (((u1'.dsubst DSub.wk1).dsubst (DSub.lift ρ)).dsubst η)
            (((v1'.dsubst DSub.wk1).dsubst (DSub.lift ρ)).dsubst η) ∧
          RA.rel (DSub.comp η (DSub.comp (DSub.lift ρ) σ_sw))
            (((u1'.dsubst DSub.wk1).dsubst (DSub.lift ρ)).dsubst η)
            (a1.dsubst (DSub.comp (DSub.comp η (DSub.lift (DSub.comp (DSub.comp ρ DSub.shift) τ))) σ)) := by
        intro q η h1
        have hu := hAv0.res (DSub.comp η (DSub.lift (DSub.comp ρ DSub.shift))) hu1'
        have hv := hAv0.res (DSub.comp η (DSub.lift (DSub.comp ρ DSub.shift))) hv1'
        have hd : DSub.comp (DSub.comp η (DSub.lift (DSub.comp ρ DSub.shift))) (dsubExt (DSub.comp (DSub.lift τ) σ) .one) =
            DSub.comp η (DSub.comp (DSub.lift ρ) σ_sw) := by
          rw [hSubLift, dsubExt_comp, dsubExt_comp, h1, Dim.subst_one]
          congr 1
          rw [DSub.comp_assoc (DSub.comp η _), ← DSub.comp_assoc η (DSub.lift _), DSub.lift_comp,
            ← DSub.comp_assoc η]
        rw [hd] at hu hv
        have htmU : u1'.dsubst (DSub.comp η (DSub.lift (DSub.comp ρ DSub.shift))) =
            ((u1'.dsubst DSub.wk1).dsubst (DSub.lift ρ)).dsubst η := by
          simp only [Tm.dsubst_comp, dsub_lift_comp_wk1]
        have htmV : v1'.dsubst (DSub.comp η (DSub.lift (DSub.comp ρ DSub.shift))) =
            ((v1'.dsubst DSub.wk1).dsubst (DSub.lift ρ)).dsubst η := by
          simp only [Tm.dsubst_comp, dsub_lift_comp_wk1]
        have htmA : (a1.dsubst (DSub.comp (DSub.lift τ) σ)).dsubst (DSub.comp η (DSub.lift (DSub.comp ρ DSub.shift))) =
            a1.dsubst (DSub.comp (DSub.comp η (DSub.lift (DSub.comp (DSub.comp ρ DSub.shift) τ))) σ) := by
          rw [Tm.dsubst_comp, DSub.comp_assoc (DSub.comp η _), ← DSub.comp_assoc η (DSub.lift _), DSub.lift_comp]
        rw [htmU, htmA] at hu
        rw [htmV, htmA] at hv
        exact ⟨hAv0.trans hu (hAv0.sym hv), hu⟩
      -- Assemble outer `split` over `φ1` vs `var 1 = 0 ∨ var 1 = 1`
      refine split_ok hAv0
        (fun η => by
          simp only [Cof.dshift, cofSat_dsubst]
          rw [← DSub.comp_assoc η (DSub.lift ρ) DSub.shift, dsub_lift_comp_shift]
          simp only [DSub.comp_assoc]
          exact hφ (DSub.comp (DSub.comp (DSub.comp η DSub.shift) (DSub.comp ρ DSub.shift)) τ))
        (fun _ => Iff.rfl) hcov hLeftOk ?_ ?_
      · intro q η hη
        have hcov2 : CofSat DSub.id (.cor (((Cof.ceq (.var 1) .zero).dsubst (DSub.lift ρ)).dsubst η)
            (((Cof.ceq (.var 1) .one).dsubst (DSub.lift ρ)).dsubst η)) := by
          rcases hη with h0 | h1
          · left; exact (cofSat_dsubst DSub.id η _).mpr (by rwa [DSub.id_comp])
          · right; exact (cofSat_dsubst DSub.id η _).mpr (by rwa [DSub.id_comp])
        refine split_ok hAv0 (fun _ => Iff.rfl) (fun _ => Iff.rfl) hcov2 ?_ ?_ ?_
        · intro s ζ hζ
          rw [cofSat_dsubst] at hζ
          have h0 := (hSubZero (DSub.comp ζ η)).mp hζ
          have hk := (hZeroOk (DSub.comp ζ η) h0).1
          simpa only [Tm.dsubst_comp, DSub.comp_assoc] using hk
        · intro s ζ hζ
          rw [cofSat_dsubst] at hζ
          have h1 := (hSubOne (DSub.comp ζ η)).mp hζ
          have hk := (hOneOk (DSub.comp ζ η) h1).1
          simpa only [Tm.dsubst_comp, DSub.comp_assoc] using hk
        · intro s ζ hζ0 hζ1
          rw [cofSat_dsubst] at hζ0 hζ1
          have h0 := (hSubZero (DSub.comp ζ η)).mp hζ0
          have h1 := (hSubOne (DSub.comp ζ η)).mp hζ1
          exact absurd (h0.symm.trans h1) (fun hc => by cases hc)
      · intro q η hηφ hη01
        have hη1 : CofSat (DSub.comp (DSub.comp η DSub.shift) (DSub.comp (DSub.comp ρ DSub.shift) τ)) φ1 := by
          simp only [Cof.dshift, cofSat_dsubst] at hηφ
          rw [← DSub.comp_assoc η (DSub.lift ρ) DSub.shift, dsub_lift_comp_shift] at hηφ
          simpa only [DSub.comp_assoc] using hηφ
        have ht0 := hPathV0.res (DSub.single (η 0))
          (ht (DSub.comp (DSub.comp η DSub.shift) (DSub.comp (DSub.comp ρ DSub.shift) τ)) hη1)
        have hSubEq : DSub.comp (DSub.single (η 0)) (DSub.lift (DSub.comp (DSub.comp η DSub.shift) (DSub.comp (DSub.comp ρ DSub.shift) τ))) =
            DSub.comp η (DSub.lift (DSub.comp (DSub.comp ρ DSub.shift) τ)) := by
          rw [← DSub.lift_comp, DSub.comp_assoc, dsub_factor_lift]
        have htm1 : ((t1.dsubst (DSub.lift (DSub.comp (DSub.comp η DSub.shift) (DSub.comp (DSub.comp ρ DSub.shift) τ)))).dsubst (DSub.single (η 0))) =
            (((t1.dsubst (DSub.lift τ)).dsubst DSub.wk1).dsubst (DSub.lift ρ)).dsubst η := by
          rw [Tm.dsubst_comp, hSubEq, Tm.dsubst_comp, Tm.dsubst_comp, Tm.dsubst_comp,
            ← DSub.comp_assoc η (DSub.lift ρ) DSub.wk1, dsub_lift_comp_wk1,
            ← DSub.comp_assoc η (DSub.lift (DSub.comp ρ DSub.shift)) (DSub.lift τ), DSub.lift_comp]
        rcases hη01 with hη0 | hη1'
        · have h0 := (hSubZero η).mp hη0
          have hEnd0 := ht0.2.1
          rw [DSub.comp_assoc, hSubEq, htm1] at hEnd0
          have hd0 : dsubExt (DSub.comp (DSub.comp η (DSub.lift (DSub.comp (DSub.comp ρ DSub.shift) τ))) σ) .zero =
              DSub.comp η (DSub.comp (DSub.lift ρ) σ_sw) := by
            rw [hSubLift, dsubExt_comp, h0, DSub.comp_assoc]
          rw [hd0] at hEnd0
          have hU0 := (hZeroOk η h0).2
          have hEqU := hAv0.trans hEnd0 (hAv0.sym hU0)
          have hSp := split_l_eq hAv0 (φ1 := ((Cof.ceq (.var 1) .zero).dsubst (DSub.lift ρ)).dsubst η)
            (ψ1 := ((Cof.ceq (.var 1) .one).dsubst (DSub.lift ρ)).dsubst η)
            (u1 := ((u1'.dsubst DSub.wk1).dsubst (DSub.lift ρ)).dsubst η)
            ((cofSat_dsubst DSub.id η _).mpr (by rwa [DSub.id_comp])) (hAv0.refl_right hEqU)
          have hLhs : (((Tm.papp ((t1.dsubst (DSub.lift τ)).dsubst DSub.wk1) (.var 1)).dsubst (DSub.lift ρ)).dsubst η) =
              .papp ((((t1.dsubst (DSub.lift τ)).dsubst DSub.wk1).dsubst (DSub.lift ρ)).dsubst η) .zero := by
            have hv1 : Dim.subst η (Dim.subst (DSub.lift ρ) (.var 1)) = (ρ 0).dshift.subst η := rfl
            simp only [Tm.dsubst, hv1, h0]
          rw [hLhs]
          exact hAv0.trans hEqU (hAv0.sym hSp)
        · have h1 := (hSubOne η).mp hη1'
          have hEnd1 := ht0.2.2
          rw [DSub.comp_assoc, hSubEq, htm1] at hEnd1
          have hd1 : dsubExt (DSub.comp (DSub.comp η (DSub.lift (DSub.comp (DSub.comp ρ DSub.shift) τ))) σ) .one =
              DSub.comp η (DSub.comp (DSub.lift ρ) σ_sw) := by
            rw [hSubLift, dsubExt_comp, h1, DSub.comp_assoc]
          rw [hd1] at hEnd1
          have hU1 := (hOneOk η h1).2
          have hEqU := hAv0.trans hEnd1 (hAv0.sym hU1)
          have hSp := split_r_eq hAv0 (φ1 := ((Cof.ceq (.var 1) .zero).dsubst (DSub.lift ρ)).dsubst η)
            (ψ1 := ((Cof.ceq (.var 1) .one).dsubst (DSub.lift ρ)).dsubst η)
            (t1 := ((u0'.dsubst DSub.wk1).dsubst (DSub.lift ρ)).dsubst η)
            ((cofSat_dsubst DSub.id η _).mpr (by rwa [DSub.id_comp])) (hAv0.refl_right hEqU)
            (fun ζ hζ0 => by
              rw [cofSat_dsubst] at hζ0
              have hz := (hSubZero (DSub.comp ζ η)).mp hζ0
              have ho : (ρ 0).dshift.subst (DSub.comp ζ η) = .one := by
                rw [← Dim.subst_comp, h1]; rfl
              exact absurd (hz.symm.trans ho) (fun hc => by cases hc))
          have hLhs : (((Tm.papp ((t1.dsubst (DSub.lift τ)).dsubst DSub.wk1) (.var 1)).dsubst (DSub.lift ρ)).dsubst η) =
              .papp ((((t1.dsubst (DSub.lift τ)).dsubst DSub.wk1).dsubst (DSub.lift ρ)).dsubst η) .one := by
            have hv1 : Dim.subst η (Dim.subst (DSub.lift ρ) (.var 1)) = (ρ 0).dshift.subst η := rfl
            simp only [Tm.dsubst, hv1, h1]
          rw [hLhs]
          exact hAv0.trans hEqU (hAv0.sym hSp)
    -- 4. Base cap `cap1 ~ cap2` at `DSub.single (r[τ]).dshift ∘ σ_sw`
    have hCap : RA.rel (DSub.comp (DSub.single (r.subst τ).dshift) σ_sw) cap1 cap2 := by
      rw [hSubR]
      have hb0 := papp_ok (hPathV0.res (DSub.comp DSub.shift τ) hb) (.var 0)
      have hd : dsubExt (DSub.comp (DSub.comp DSub.shift τ) (DSub.comp (DSub.single r) σ)) (.var 0) =
          DSub.lift (DSub.comp τ (DSub.comp (DSub.single r) σ)) := by
        funext i
        refine Fin.cases rfl (fun j => ?_) i
        simp only [dsubExt, DSub.comp, DSub.lift, Fin.cases_succ, Dim.subst_comp,
          DSub.comp_assoc, DSub.single_shift, DSub.id_comp]
      rw [hd] at hb0
      simpa only [cap1, cap2, Tm.dshift, Tm.dsubst_comp] using hb0
    -- 5. Boundary agreement `tube1[r[τ].dshift][ρ] ~ cap1[ρ]` on `CofSat ρ φ_ext1`
    have hBd : ∀ {p : Nat} (ρ : DSub p (m + 1)), CofSat ρ φ_ext1 →
        RA.rel (DSub.comp ρ (DSub.comp (DSub.single (r.subst τ).dshift) σ_sw))
          ((tube1.dsubst1 (r.subst τ).dshift).dsubst ρ) (cap1.dsubst ρ) := by
      intro p ρ hρ
      rw [hSubR]
      have hSubRρ : DSub.comp ρ (DSub.lift (DSub.comp τ (DSub.comp (DSub.single r) σ))) =
          dsubExt (DSub.comp (DSub.comp (DSub.comp ρ DSub.shift) τ) (DSub.comp (DSub.single r) σ)) (ρ 0) := by
        funext i
        refine Fin.cases rfl (fun j => ?_) i
        simp only [dsubExt, DSub.comp, DSub.lift, Fin.cases_succ, Dim.subst_comp,
          DSub.comp_assoc, DSub.single_shift, DSub.id_comp]
      have hCapρ : cap1.dsubst ρ = .papp (b1.dsubst (DSub.comp (DSub.comp ρ DSub.shift) τ)) (ρ 0) := by
        simp only [cap1, Tm.dshift, Tm.dsubst, Tm.dsubst_comp, Dim.subst_var, DSub.comp_assoc]
      have hSubT1 : DSub.comp (DSub.comp ρ (DSub.single (r.subst τ).dshift)) (DSub.comp DSub.wk1 (DSub.lift τ)) =
          DSub.comp (DSub.comp (DSub.comp ρ DSub.shift) τ) (DSub.single r) := by
        rw [← DSub.comp_assoc, DSub.comp_assoc (DSub.single _), dsub_single_dshift_wk1,
          ← DSub.comp_assoc, dsub_single_comp_lift, DSub.comp_assoc, DSub.comp_assoc]
      have hSubU : DSub.comp (DSub.comp ρ (DSub.single (r.subst τ).dshift)) DSub.wk1 =
          DSub.comp (DSub.comp ρ DSub.shift) (DSub.single (r.subst τ)) := by
        rw [← DSub.comp_assoc, dsub_single_dshift_wk1, DSub.comp_assoc]
      have hVar1 : Dim.subst ρ (Dim.subst (DSub.single (r.subst τ).dshift) (.var 1)) = ρ 0 := rfl
      have hCofL : (((φ1.dsubst τ).dshift.dshift.dsubst (DSub.single (r.subst τ).dshift)).dsubst ρ) =
          φ1.dsubst (DSub.comp (DSub.comp ρ DSub.shift) τ) := by
        simp only [Cof.dshift, Cof.dsubst_comp, DSub.single_shift, DSub.comp_id, DSub.comp_assoc]
      have hT1L : ((((Tm.papp ((t1.dsubst (DSub.lift τ)).dsubst DSub.wk1) (.var 1)).dsubst (DSub.single (r.subst τ).dshift)).dsubst ρ)) =
          .papp ((t1.dsubst1 r).dsubst (DSub.comp (DSub.comp ρ DSub.shift) τ)) (ρ 0) := by
        simp only [Tm.dsubst, Tm.dsubst1, Tm.dsubst_comp, hVar1]
        congr 2
        rw [DSub.comp_assoc ρ, hSubT1]
      have hU0L : (((u0'.dsubst DSub.wk1).dsubst (DSub.single (r.subst τ).dshift)).dsubst ρ) =
          (u0'.dsubst1 (r.subst τ)).dsubst (DSub.comp ρ DSub.shift) := by
        simp only [Tm.dsubst1, Tm.dsubst_comp]
        congr 1
        rw [DSub.comp_assoc ρ, hSubU]
      have hU1L : (((u1'.dsubst DSub.wk1).dsubst (DSub.single (r.subst τ).dshift)).dsubst ρ) =
          (u1'.dsubst1 (r.subst τ)).dsubst (DSub.comp ρ DSub.shift) := by
        simp only [Tm.dsubst1, Tm.dsubst_comp]
        congr 1
        rw [DSub.comp_assoc ρ, hSubU]
      have hTubeEq : (tube1.dsubst1 (r.subst τ).dshift).dsubst ρ =
          .split (φ1.dsubst (DSub.comp (DSub.comp ρ DSub.shift) τ))
            (.papp ((t1.dsubst1 r).dsubst (DSub.comp (DSub.comp ρ DSub.shift) τ)) (ρ 0))
            (.cor (.ceq (ρ 0) .zero) (.ceq (ρ 0) .one))
            (.split (.ceq (ρ 0) .zero) ((u0'.dsubst1 (r.subst τ)).dsubst (DSub.comp ρ DSub.shift))
                    (.ceq (ρ 0) .one) ((u1'.dsubst1 (r.subst τ)).dsubst (DSub.comp ρ DSub.shift))) := by
        change Tm.split (((φ1.dsubst τ).dshift.dshift.dsubst (DSub.single (r.subst τ).dshift)).dsubst ρ)
          ((((Tm.papp ((t1.dsubst (DSub.lift τ)).dsubst DSub.wk1) (.var 1)).dsubst (DSub.single (r.subst τ).dshift)).dsubst ρ))
          (.cor (.ceq (Dim.subst ρ (Dim.subst (DSub.single (r.subst τ).dshift) (.var 1))) .zero)
                (.ceq (Dim.subst ρ (Dim.subst (DSub.single (r.subst τ).dshift) (.var 1))) .one))
          (.split (.ceq (Dim.subst ρ (Dim.subst (DSub.single (r.subst τ).dshift) (.var 1))) .zero)
                  (((u0'.dsubst DSub.wk1).dsubst (DSub.single (r.subst τ).dshift)).dsubst ρ)
                  (.ceq (Dim.subst ρ (Dim.subst (DSub.single (r.subst τ).dshift) (.var 1))) .one)
                  (((u1'.dsubst DSub.wk1).dsubst (DSub.single (r.subst τ).dshift)).dsubst ρ)) = _
        rw [hCofL, hT1L, hU0L, hU1L, hVar1]
      rw [hTubeEq, hCapρ, hSubRρ]
      rcases hρ with h1 | h2 | h3
      · simp only [Cof.dshift, cofSat_dsubst] at h1
        have hbd0 := papp_ok (hbd (DSub.comp (DSub.comp ρ DSub.shift) τ) h1) (ρ 0)
        have hSp := split_l_eq hAv0 (φ1 := φ1.dsubst (DSub.comp (DSub.comp ρ DSub.shift) τ))
          (ψ1 := .cor (.ceq (ρ 0) .zero) (.ceq (ρ 0) .one))
          (u1 := .split (.ceq (ρ 0) .zero) ((u0'.dsubst1 (r.subst τ)).dsubst (DSub.comp ρ DSub.shift))
                        (.ceq (ρ 0) .one) ((u1'.dsubst1 (r.subst τ)).dsubst (DSub.comp ρ DSub.shift)))
          (by rwa [cofSat_dsubst, DSub.id_comp]) (hAv0.refl_left hbd0)
        exact hAv0.trans hSp hbd0
      · have h0 : ρ 0 = .zero := h2
        rw [h0]
        have hu0r := hAv0.res (DSub.comp (DSub.comp ρ DSub.shift) (DSub.single (r.subst τ))) hu0'
        have hd0 : DSub.comp (DSub.comp (DSub.comp ρ DSub.shift) (DSub.single (r.subst τ))) (dsubExt (DSub.comp (DSub.lift τ) σ) .zero) =
            dsubExt (DSub.comp (DSub.comp (DSub.comp ρ DSub.shift) τ) (DSub.comp (DSub.single r) σ)) .zero := by
          rw [dsubExt_comp, Dim.subst_zero]
          congr 1
          rw [← DSub.comp_assoc, DSub.comp_assoc (DSub.single _), dsub_single_comp_lift]
          simp only [DSub.comp_assoc]
        rw [hd0] at hu0r
        have hA0 : (a0.dsubst (DSub.comp (DSub.lift τ) σ)).dsubst (DSub.comp (DSub.comp ρ DSub.shift) (DSub.single (r.subst τ))) =
            a0.dsubst (DSub.comp (DSub.comp (DSub.comp ρ DSub.shift) τ) (DSub.comp (DSub.single r) σ)) := by
          rw [Tm.dsubst_comp]
          congr 1
          rw [← DSub.comp_assoc, DSub.comp_assoc (DSub.single _), dsub_single_comp_lift]
          simp only [DSub.comp_assoc]
        rw [hA0, ← Tm.dsubst_comp, ← Tm.dsubst1] at hu0r
        have hb0 := (hPathV0.res (DSub.comp (DSub.comp ρ DSub.shift) τ) hb).2.1
        have hU0B : RA.rel (dsubExt (DSub.comp (DSub.comp (DSub.comp ρ DSub.shift) τ) (DSub.comp (DSub.single r) σ)) .zero)
            ((u0'.dsubst1 (r.subst τ)).dsubst (DSub.comp ρ DSub.shift))
            (.papp (b1.dsubst (DSub.comp (DSub.comp ρ DSub.shift) τ)) .zero) :=
          hAv0.trans hu0r (hAv0.sym hb0)
        have hSpIn := split_l_eq hAv0 (φ1 := .ceq .zero .zero) (ψ1 := .ceq .zero .one)
          (u1 := (u1'.dsubst1 (r.subst τ)).dsubst (DSub.comp ρ DSub.shift))
          rfl (hAv0.refl_left hU0B)
        have hSpOut := split_r_eq hAv0
          (φ1 := φ1.dsubst (DSub.comp (DSub.comp ρ DSub.shift) τ))
          (ψ1 := .cor (.ceq .zero .zero) (.ceq .zero .one))
          (t1 := .papp ((t1.dsubst1 r).dsubst (DSub.comp (DSub.comp ρ DSub.shift) τ)) .zero)
          (Or.inl rfl) (hAv0.refl_left hSpIn)
          (fun η hηφ => by
            rw [cofSat_dsubst] at hηφ
            have hbd0 := papp_ok (hbd (DSub.comp η (DSub.comp (DSub.comp ρ DSub.shift) τ)) hηφ) .zero
            have hU0Bη := hAv0.res η hU0B
            have hSpInη := hAv0.res η hSpIn
            have hbd0' : RA.rel (DSub.comp η (dsubExt (DSub.comp (DSub.comp (DSub.comp ρ DSub.shift) τ) (DSub.comp (DSub.single r) σ)) .zero))
                (.papp (((t1.dsubst1 r).dsubst (DSub.comp (DSub.comp ρ DSub.shift) τ)).dsubst η) .zero)
                (.papp ((b1.dsubst (DSub.comp (DSub.comp ρ DSub.shift) τ)).dsubst η) .zero) := by
              rw [dsubExt_comp, Dim.subst_zero]
              simpa only [Tm.dsubst_comp, DSub.comp_assoc] using hbd0
            have hFin := hAv0.trans hbd0' (hAv0.trans (hAv0.sym hU0Bη) (hAv0.sym hSpInη))
            simpa only [Tm.dsubst, Dim.subst_zero] using hFin)
        exact hAv0.trans hSpOut (hAv0.trans hSpIn hU0B)
      · have h1 : ρ 0 = .one := h3
        rw [h1]
        have hu1r := hAv0.res (DSub.comp (DSub.comp ρ DSub.shift) (DSub.single (r.subst τ))) hu1'
        have hd1 : DSub.comp (DSub.comp (DSub.comp ρ DSub.shift) (DSub.single (r.subst τ))) (dsubExt (DSub.comp (DSub.lift τ) σ) .one) =
            dsubExt (DSub.comp (DSub.comp (DSub.comp ρ DSub.shift) τ) (DSub.comp (DSub.single r) σ)) .one := by
          rw [dsubExt_comp, Dim.subst_one]
          congr 1
          rw [← DSub.comp_assoc, DSub.comp_assoc (DSub.single _), dsub_single_comp_lift]
          simp only [DSub.comp_assoc]
        rw [hd1] at hu1r
        have hA1 : (a1.dsubst (DSub.comp (DSub.lift τ) σ)).dsubst (DSub.comp (DSub.comp ρ DSub.shift) (DSub.single (r.subst τ))) =
            a1.dsubst (DSub.comp (DSub.comp (DSub.comp ρ DSub.shift) τ) (DSub.comp (DSub.single r) σ)) := by
          rw [Tm.dsubst_comp]
          congr 1
          rw [← DSub.comp_assoc, DSub.comp_assoc (DSub.single _), dsub_single_comp_lift]
          simp only [DSub.comp_assoc]
        rw [hA1, ← Tm.dsubst_comp, ← Tm.dsubst1] at hu1r
        have hb1 := (hPathV0.res (DSub.comp (DSub.comp ρ DSub.shift) τ) hb).2.2
        have hU1B : RA.rel (dsubExt (DSub.comp (DSub.comp (DSub.comp ρ DSub.shift) τ) (DSub.comp (DSub.single r) σ)) .one)
            ((u1'.dsubst1 (r.subst τ)).dsubst (DSub.comp ρ DSub.shift))
            (.papp (b1.dsubst (DSub.comp (DSub.comp ρ DSub.shift) τ)) .one) :=
          hAv0.trans hu1r (hAv0.sym hb1)
        have hSpIn := split_r_eq hAv0 (φ1 := .ceq .one .zero) (ψ1 := .ceq .one .one)
          (t1 := (u0'.dsubst1 (r.subst τ)).dsubst (DSub.comp ρ DSub.shift))
          rfl (hAv0.refl_left hU1B) (fun _ h0 => absurd h0 (by simp [CofSat]))
        have hSpOut := split_r_eq hAv0
          (φ1 := φ1.dsubst (DSub.comp (DSub.comp ρ DSub.shift) τ))
          (ψ1 := .cor (.ceq .one .zero) (.ceq .one .one))
          (t1 := .papp ((t1.dsubst1 r).dsubst (DSub.comp (DSub.comp ρ DSub.shift) τ)) .one)
          (Or.inr rfl) (hAv0.refl_left hSpIn)
          (fun η hηφ => by
            rw [cofSat_dsubst] at hηφ
            have hbd1 := papp_ok (hbd (DSub.comp η (DSub.comp (DSub.comp ρ DSub.shift) τ)) hηφ) .one
            have hU1Bη := hAv0.res η hU1B
            have hSpInη := hAv0.res η hSpIn
            have hbd1' : RA.rel (DSub.comp η (dsubExt (DSub.comp (DSub.comp (DSub.comp ρ DSub.shift) τ) (DSub.comp (DSub.single r) σ)) .one))
                (.papp (((t1.dsubst1 r).dsubst (DSub.comp (DSub.comp ρ DSub.shift) τ)).dsubst η) .one)
                (.papp ((b1.dsubst (DSub.comp (DSub.comp ρ DSub.shift) τ)).dsubst η) .one) := by
              rw [dsubExt_comp, Dim.subst_one]
              simpa only [Tm.dsubst_comp, DSub.comp_assoc] using hbd1
            have hFin := hAv0.trans hbd1' (hAv0.trans (hAv0.sym hU1Bη) (hAv0.sym hSpInη))
            simpa only [Tm.dsubst, Dim.subst_one] using hFin)
        exact hAv0.trans hSpOut (hAv0.trans hSpIn hU1B)
    -- 6. Apply `hKanA0 σ_sw` to get the inner `com` relation along `DSub.lift (τ ∘ single r' ∘ σ)`
    have hInner : RA.rel (DSub.lift (DSub.comp τ (DSub.comp (DSub.single r') σ)))
        (.com (P1'.dsubst DSub.swap01) (r.subst τ).dshift (r'.subst τ).dshift φ_ext1 tube1 cap1)
        (.com (P2'.dsubst DSub.swap01) (r.subst τ).dshift (r'.subst τ).dshift φ_ext2 tube2 cap2) := by
      have h0 := hKanA0 σ_sw
        (by
          have h1 := semTyAt_dsubst DSub.swap01 hP1'
          simp only [Ty.dsubst_comp, CubPer.res_comp] at h1
          exact h1)
        (by
          have h1 := semTyAt_dsubst DSub.swap01 hP2'
          simp only [Ty.dsubst_comp, CubPer.res_comp] at h1
          exact h1)
        (r.subst τ).dshift (r'.subst τ).dshift φ_ext1 φ_ext2 tube1 tube2 cap1 cap2
        hφext hTube hCap hBd
      rwa [hSubR'] at h0
    -- 7. Endpoints of the inner `com` at `j = 0` and `j = 1`
    have hEnd0 : RA.rel (dsubExt (DSub.comp τ (DSub.comp (DSub.single r') σ)) .zero)
        ((Tm.com (P1'.dsubst DSub.swap01) (r.subst τ).dshift (r'.subst τ).dshift φ_ext1 tube1 cap1).dsubst1 .zero)
        (a0.dsubst (DSub.comp τ (DSub.comp (DSub.single r') σ))) := by
      have hSubZ : DSub.comp (DSub.single .zero) (DSub.lift (DSub.comp τ (DSub.comp (DSub.single r') σ))) =
          dsubExt (DSub.comp τ (DSub.comp (DSub.single r') σ)) .zero := by
        rw [← dsubExt_id, dsubExt_comp_lift, DSub.id_comp]
      have hU0r' : RA.rel (dsubExt (DSub.comp τ (DSub.comp (DSub.single r') σ)) .zero)
          (u0'.dsubst1 (r'.subst τ)) (a0.dsubst (DSub.comp τ (DSub.comp (DSub.single r') σ))) := by
        have h0 := hAv0.res (DSub.single (r'.subst τ)) hu0'
        have hd : DSub.comp (DSub.single (r'.subst τ)) (dsubExt (DSub.comp (DSub.lift τ) σ) .zero) =
            dsubExt (DSub.comp τ (DSub.comp (DSub.single r') σ)) .zero := by
          rw [dsubExt_comp, Dim.subst_zero, DSub.comp_assoc, dsub_single_comp_lift, ← DSub.comp_assoc]
        have ha : (a0.dsubst (DSub.comp (DSub.lift τ) σ)).dsubst (DSub.single (r'.subst τ)) =
            a0.dsubst (DSub.comp τ (DSub.comp (DSub.single r') σ)) := by
          simp only [Tm.dsubst_comp, DSub.comp_assoc, dsub_single_comp_lift]
        rw [hd, ha, ← Tm.dsubst1] at h0; exact h0
      have hT1Z : ((tube1.dsubst (DSub.lift (DSub.single .zero))).dsubst1 (r'.subst τ)) =
          .split (φ1.dsubst τ) (.papp ((t1.dsubst1 r').dsubst τ) .zero)
            (.cor (.ceq .zero .zero) (.ceq .zero .one))
            (.split (.ceq .zero .zero) (u0'.dsubst1 (r'.subst τ))
                    (.ceq .zero .one) (u1'.dsubst1 (r'.subst τ))) := by
        have hvar1 : Dim.subst (DSub.single (r'.subst τ)) (Dim.subst (DSub.lift (DSub.single .zero)) (.var 1)) = .zero := rfl
        have hsubC : DSub.comp (DSub.single (r'.subst τ))
            (DSub.comp (DSub.lift (DSub.single .zero)) (DSub.comp DSub.shift (DSub.comp DSub.shift τ))) = τ := by
          rw [DSub.comp_assoc (DSub.lift _), dsub_lift_comp_shift,
            DSub.comp_assoc (DSub.single (r'.subst τ)), DSub.comp_assoc (DSub.single (r'.subst τ)),
            DSub.single_shift, DSub.id_comp, DSub.comp_assoc, DSub.single_shift, DSub.id_comp]
        have hsubT : DSub.comp (DSub.single (r'.subst τ))
            (DSub.comp (DSub.lift (DSub.single .zero)) (DSub.comp DSub.wk1 (DSub.lift τ))) =
            DSub.comp τ (DSub.single r') := by
          rw [DSub.comp_assoc (DSub.lift _), dsub_lift_single_wk1, DSub.id_comp, dsub_single_comp_lift]
        have hsubU : DSub.comp (DSub.single (r'.subst τ))
            (DSub.comp (DSub.lift (DSub.single .zero)) DSub.wk1) = DSub.single (r'.subst τ) := by
          rw [dsub_lift_single_wk1, DSub.comp_id]
        simp only [tube1, Tm.dsubst1, Tm.dsubst, Cof.dshift, Cof.dsubst, Cof.dsubst_comp,
          Tm.dsubst_comp, Dim.subst_zero, Dim.subst_one, hvar1, hsubC, hsubT, hsubU]
      have hSpZ : RA.rel (dsubExt (DSub.comp τ (DSub.comp (DSub.single r') σ)) .zero)
          ((tube1.dsubst (DSub.lift (DSub.single .zero))).dsubst1 (r'.subst τ))
          (u0'.dsubst1 (r'.subst τ)) := by
        rw [hT1Z]
        have hIn := split_l_eq hAv0 (φ1 := .ceq .zero .zero) (ψ1 := .ceq .zero .one)
          (u1 := u1'.dsubst1 (r'.subst τ)) rfl (hAv0.refl_left hU0r')
        have hOut := split_r_eq hAv0 (φ1 := φ1.dsubst τ) (ψ1 := .cor (.ceq .zero .zero) (.ceq .zero .one))
          (t1 := .papp ((t1.dsubst1 r').dsubst τ) .zero) (Or.inl rfl) (hAv0.refl_left hIn)
          (fun η hη => by
            rw [cofSat_dsubst] at hη
            have ht0 := hPathV0.res (DSub.single (r'.subst (DSub.comp η τ))) (ht (DSub.comp η τ) hη)
            have htEnd := ht0.2.1
            have hd : dsubExt (DSub.comp (DSub.single (r'.subst (DSub.comp η τ))) (DSub.comp (DSub.lift (DSub.comp η τ)) σ)) .zero =
                DSub.comp η (dsubExt (DSub.comp τ (DSub.comp (DSub.single r') σ)) .zero) := by
              rw [dsubExt_comp, Dim.subst_zero]
              congr 1
              rw [DSub.comp_assoc, dsub_single_comp_lift]
              simp only [DSub.comp_assoc]
            rw [hd] at htEnd
            have htm : (t1.dsubst (DSub.lift (DSub.comp η τ))).dsubst (DSub.single (r'.subst (DSub.comp η τ))) =
                ((t1.dsubst1 r').dsubst τ).dsubst η := by
              simp only [Tm.dsubst1, Tm.dsubst_comp, dsub_single_comp_lift, DSub.comp_assoc]
            have ha : a0.dsubst (DSub.comp (DSub.single (r'.subst (DSub.comp η τ))) (DSub.comp (DSub.lift (DSub.comp η τ)) σ)) =
                (a0.dsubst (DSub.comp τ (DSub.comp (DSub.single r') σ))).dsubst η := by
              simp only [Tm.dsubst_comp, DSub.comp_assoc, dsub_single_comp_lift]
            rw [htm, ha] at htEnd
            have hFin := hAv0.trans htEnd (hAv0.trans (hAv0.sym (hAv0.res η hU0r')) (hAv0.sym (hAv0.res η hIn)))
            simpa only [Tm.dsubst, Dim.subst_zero] using hFin)
        exact hAv0.trans hOut hIn
      have hComZ := com_face_eq hAv0
        (A := (P1'.dsubst DSub.swap01).dsubst (DSub.lift (DSub.single .zero)))
        (r := r.subst τ) (r' := r'.subst τ) (φ := φ_ext1.dsubst (DSub.single .zero))
        (t := tube1.dsubst (DSub.lift (DSub.single .zero))) (b := cap1.dsubst (DSub.single .zero))
        (Or.inr (Or.inl rfl)) (hAv0.refl_left hSpZ)
        (fun η hrrη => by
          have hrr'' : r.subst (DSub.comp η τ) = r'.subst (DSub.comp η τ) := by
            simpa only [Dim.subst_comp] using hrrη
          have hbdZ := hBd (DSub.comp η (DSub.single .zero)) (Or.inr (Or.inl rfl))
          have hd : DSub.comp (DSub.comp η (DSub.single .zero)) (DSub.comp (DSub.single (r.subst τ).dshift) σ_sw) =
              DSub.comp η (dsubExt (DSub.comp τ (DSub.comp (DSub.single r') σ)) .zero) := by
            rw [hSubR, ← DSub.comp_assoc, ← dsubExt_id, dsubExt_comp_lift, DSub.id_comp,
              dsubExt_comp, Dim.subst_zero, DSub.comp_assoc, DSub.comp_assoc, dsub_comp_single,
              hrr'', ← dsub_comp_single, ← DSub.comp_assoc, ← DSub.comp_assoc, dsubExt_comp, Dim.subst_zero]
          rw [hd] at hbdZ
          have hT1Eq : ((tube1.dsubst1 (r.subst τ).dshift).dsubst (DSub.comp η (DSub.single .zero))) =
              (((tube1.dsubst (DSub.lift (DSub.single .zero))).dsubst1 (r'.subst τ)).dsubst η) := by
            simp only [Tm.dsubst1, Tm.dsubst_comp]
            congr 1
            funext i
            refine Fin.cases ?_ (fun j => ?_) i
            · change Dim.subst (DSub.comp η (DSub.single .zero)) (r.subst τ).dshift =
                Dim.subst η (r'.subst τ)
              rw [Dim.dshift, Dim.subst_comp, ← DSub.comp_assoc, DSub.single_shift, DSub.comp_id]
              exact hrrη
            · refine Fin.cases rfl (fun l => ?_) j
              simp only [DSub.comp, DSub.single, DSub.lift, DSub.shift, Fin.cases_succ, Dim.subst]
          rw [hT1Eq, ← Tm.dsubst_comp] at hbdZ
          exact hAv0.sym hbdZ)
      have hComZ' : ((Tm.com (P1'.dsubst DSub.swap01) (r.subst τ).dshift (r'.subst τ).dshift φ_ext1 tube1 cap1).dsubst1 .zero) =
          .com ((P1'.dsubst DSub.swap01).dsubst (DSub.lift (DSub.single .zero)))
            (r.subst τ) (r'.subst τ) (φ_ext1.dsubst (DSub.single .zero))
            (tube1.dsubst (DSub.lift (DSub.single .zero))) (cap1.dsubst (DSub.single .zero)) := by
        simp only [Tm.dsubst1, Tm.dsubst, Dim.dshift, Dim.subst_comp, DSub.comp_assoc,
          DSub.single_shift, DSub.id_comp]
      rw [hComZ']
      exact hAv0.trans hComZ (hAv0.trans hSpZ hU0r')
    have hEnd1 : RA.rel (dsubExt (DSub.comp τ (DSub.comp (DSub.single r') σ)) .one)
        ((Tm.com (P1'.dsubst DSub.swap01) (r.subst τ).dshift (r'.subst τ).dshift φ_ext1 tube1 cap1).dsubst1 .one)
        (a1.dsubst (DSub.comp τ (DSub.comp (DSub.single r') σ))) := by
      have hU1r' : RA.rel (dsubExt (DSub.comp τ (DSub.comp (DSub.single r') σ)) .one)
          (u1'.dsubst1 (r'.subst τ)) (a1.dsubst (DSub.comp τ (DSub.comp (DSub.single r') σ))) := by
        have h0 := hAv0.res (DSub.single (r'.subst τ)) hu1'
        have hd : DSub.comp (DSub.single (r'.subst τ)) (dsubExt (DSub.comp (DSub.lift τ) σ) .one) =
            dsubExt (DSub.comp τ (DSub.comp (DSub.single r') σ)) .one := by
          rw [dsubExt_comp, Dim.subst_one, DSub.comp_assoc, dsub_single_comp_lift, ← DSub.comp_assoc]
        have ha : (a1.dsubst (DSub.comp (DSub.lift τ) σ)).dsubst (DSub.single (r'.subst τ)) =
            a1.dsubst (DSub.comp τ (DSub.comp (DSub.single r') σ)) := by
          simp only [Tm.dsubst_comp, DSub.comp_assoc, dsub_single_comp_lift]
        rw [hd, ha, ← Tm.dsubst1] at h0; exact h0
      have hT1O : ((tube1.dsubst (DSub.lift (DSub.single .one))).dsubst1 (r'.subst τ)) =
          .split (φ1.dsubst τ) (.papp ((t1.dsubst1 r').dsubst τ) .one)
            (.cor (.ceq .one .zero) (.ceq .one .one))
            (.split (.ceq .one .zero) (u0'.dsubst1 (r'.subst τ))
                    (.ceq .one .one) (u1'.dsubst1 (r'.subst τ))) := by
        have hvar1 : Dim.subst (DSub.single (r'.subst τ)) (Dim.subst (DSub.lift (DSub.single .one)) (.var 1)) = .one := rfl
        have hsubC : DSub.comp (DSub.single (r'.subst τ))
            (DSub.comp (DSub.lift (DSub.single .one)) (DSub.comp DSub.shift (DSub.comp DSub.shift τ))) = τ := by
          rw [DSub.comp_assoc (DSub.lift _), dsub_lift_comp_shift,
            DSub.comp_assoc (DSub.single (r'.subst τ)), DSub.comp_assoc (DSub.single (r'.subst τ)),
            DSub.single_shift, DSub.id_comp, DSub.comp_assoc, DSub.single_shift, DSub.id_comp]
        have hsubT : DSub.comp (DSub.single (r'.subst τ))
            (DSub.comp (DSub.lift (DSub.single .one)) (DSub.comp DSub.wk1 (DSub.lift τ))) =
            DSub.comp τ (DSub.single r') := by
          rw [DSub.comp_assoc (DSub.lift _), dsub_lift_single_wk1, DSub.id_comp, dsub_single_comp_lift]
        have hsubU : DSub.comp (DSub.single (r'.subst τ))
            (DSub.comp (DSub.lift (DSub.single .one)) DSub.wk1) = DSub.single (r'.subst τ) := by
          rw [dsub_lift_single_wk1, DSub.comp_id]
        simp only [tube1, Tm.dsubst1, Tm.dsubst, Cof.dshift, Cof.dsubst, Cof.dsubst_comp,
          Tm.dsubst_comp, Dim.subst_zero, Dim.subst_one, hvar1, hsubC, hsubT, hsubU]
      have hSpO : RA.rel (dsubExt (DSub.comp τ (DSub.comp (DSub.single r') σ)) .one)
          ((tube1.dsubst (DSub.lift (DSub.single .one))).dsubst1 (r'.subst τ))
          (u1'.dsubst1 (r'.subst τ)) := by
        rw [hT1O]
        have hIn := split_r_eq hAv0 (φ1 := .ceq .one .zero) (ψ1 := .ceq .one .one)
          (t1 := u0'.dsubst1 (r'.subst τ)) rfl (hAv0.refl_left hU1r')
          (fun _ h0 => absurd h0 (by simp [CofSat]))
        have hOut := split_r_eq hAv0 (φ1 := φ1.dsubst τ) (ψ1 := .cor (.ceq .one .zero) (.ceq .one .one))
          (t1 := .papp ((t1.dsubst1 r').dsubst τ) .one) (Or.inr rfl) (hAv0.refl_left hIn)
          (fun η hη => by
            rw [cofSat_dsubst] at hη
            have ht0 := hPathV0.res (DSub.single (r'.subst (DSub.comp η τ))) (ht (DSub.comp η τ) hη)
            have htEnd := ht0.2.2
            have hd : dsubExt (DSub.comp (DSub.single (r'.subst (DSub.comp η τ))) (DSub.comp (DSub.lift (DSub.comp η τ)) σ)) .one =
                DSub.comp η (dsubExt (DSub.comp τ (DSub.comp (DSub.single r') σ)) .one) := by
              rw [dsubExt_comp, Dim.subst_one]
              congr 1
              rw [DSub.comp_assoc, dsub_single_comp_lift]
              simp only [DSub.comp_assoc]
            rw [hd] at htEnd
            have htm : (t1.dsubst (DSub.lift (DSub.comp η τ))).dsubst (DSub.single (r'.subst (DSub.comp η τ))) =
                ((t1.dsubst1 r').dsubst τ).dsubst η := by
              simp only [Tm.dsubst1, Tm.dsubst_comp, dsub_single_comp_lift, DSub.comp_assoc]
            have ha : a1.dsubst (DSub.comp (DSub.single (r'.subst (DSub.comp η τ))) (DSub.comp (DSub.lift (DSub.comp η τ)) σ)) =
                (a1.dsubst (DSub.comp τ (DSub.comp (DSub.single r') σ))).dsubst η := by
              simp only [Tm.dsubst_comp, DSub.comp_assoc, dsub_single_comp_lift]
            rw [htm, ha] at htEnd
            have hFin := hAv0.trans htEnd (hAv0.trans (hAv0.sym (hAv0.res η hU1r')) (hAv0.sym (hAv0.res η hIn)))
            simpa only [Tm.dsubst, Dim.subst_one] using hFin)
        exact hAv0.trans hOut hIn
      have hComO := com_face_eq hAv0
        (A := (P1'.dsubst DSub.swap01).dsubst (DSub.lift (DSub.single .one)))
        (r := r.subst τ) (r' := r'.subst τ) (φ := φ_ext1.dsubst (DSub.single .one))
        (t := tube1.dsubst (DSub.lift (DSub.single .one))) (b := cap1.dsubst (DSub.single .one))
        (Or.inr (Or.inr rfl)) (hAv0.refl_left hSpO)
        (fun η hrrη => by
          have hrr'' : r.subst (DSub.comp η τ) = r'.subst (DSub.comp η τ) := by
            simpa only [Dim.subst_comp] using hrrη
          have hbdO := hBd (DSub.comp η (DSub.single .one)) (Or.inr (Or.inr rfl))
          have hd : DSub.comp (DSub.comp η (DSub.single .one)) (DSub.comp (DSub.single (r.subst τ).dshift) σ_sw) =
              DSub.comp η (dsubExt (DSub.comp τ (DSub.comp (DSub.single r') σ)) .one) := by
            rw [hSubR, ← DSub.comp_assoc, ← dsubExt_id, dsubExt_comp_lift, DSub.id_comp,
              dsubExt_comp, Dim.subst_one, DSub.comp_assoc, DSub.comp_assoc, dsub_comp_single,
              hrr'', ← dsub_comp_single, ← DSub.comp_assoc, ← DSub.comp_assoc, dsubExt_comp, Dim.subst_one]
          rw [hd] at hbdO
          have hT1Eq : ((tube1.dsubst1 (r.subst τ).dshift).dsubst (DSub.comp η (DSub.single .one))) =
              (((tube1.dsubst (DSub.lift (DSub.single .one))).dsubst1 (r'.subst τ)).dsubst η) := by
            simp only [Tm.dsubst1, Tm.dsubst_comp]
            congr 1
            funext i
            refine Fin.cases ?_ (fun j => ?_) i
            · change Dim.subst (DSub.comp η (DSub.single .one)) (r.subst τ).dshift =
                Dim.subst η (r'.subst τ)
              rw [Dim.dshift, Dim.subst_comp, ← DSub.comp_assoc, DSub.single_shift, DSub.comp_id]
              exact hrrη
            · refine Fin.cases rfl (fun l => ?_) j
              simp only [DSub.comp, DSub.single, DSub.lift, DSub.shift, Fin.cases_succ, Dim.subst]
          rw [hT1Eq, ← Tm.dsubst_comp] at hbdO
          exact hAv0.sym hbdO)
      have hComO' : ((Tm.com (P1'.dsubst DSub.swap01) (r.subst τ).dshift (r'.subst τ).dshift φ_ext1 tube1 cap1).dsubst1 .one) =
          .com ((P1'.dsubst DSub.swap01).dsubst (DSub.lift (DSub.single .one)))
            (r.subst τ) (r'.subst τ) (φ_ext1.dsubst (DSub.single .one))
            (tube1.dsubst (DSub.lift (DSub.single .one))) (cap1.dsubst (DSub.single .one)) := by
        simp only [Tm.dsubst1, Tm.dsubst, Dim.dshift, Dim.subst_comp, DSub.comp_assoc,
          DSub.single_shift, DSub.id_comp]
      rw [hComO']
      exact hAv0.trans hComO (hAv0.trans hSpO hU1r')
    exact plam_ok hAv0 hInner hEnd0 hEnd1

private theorem comPathPReduct_refl_eq {S : Sig} {d k : Nat} {a0 a1 : Tm d 0} {RA : CubPer (d + 1)}
    (hAv0 : PerValid S RA) {σ : DSub (k + 1) d} {r r' : Dim k} :
    ∀ {m : Nat} (τ : DSub m k), r.subst τ = r'.subst τ →
      ∀ (P : Ty (k + 2) 0) (w0 w1' : Tm (k + 1) 0) (φ : Cof k) (t : Tm (k + 1) 0) (b : Tm k 0),
        (PathPPer RA a0 a1).rel (DSub.comp τ (DSub.comp (DSub.single r') σ)) (b.dsubst τ) (b.dsubst τ) →
        (PathPPer RA a0 a1).rel (DSub.comp τ (DSub.comp (DSub.single r') σ)) (b.dsubst τ)
          ((comPathPReduct P w0 w1' r r' φ t b).dsubst τ) := by
      intro m τ hrrτ P w0 w1' φ t b hbSide
      refine ⟨fun ρ s => ?_, hbSide.2.1, hbSide.2.2⟩
      let τ' : DSub _ k := DSub.comp ρ τ
      have hrr' : r.subst τ' = r'.subst τ' := by simp only [τ', ← Dim.subst_comp, hrrτ]
      have hB : RA.rel (dsubExt (DSub.comp τ' (DSub.comp (DSub.single r') σ)) s)
          (.papp (b.dsubst τ') s) (.papp (b.dsubst τ') s) := by
        simpa only [τ', Tm.dsubst_comp, DSub.comp_assoc] using hbSide.1 ρ s
      rw [Tm.dsubst_comp (t := comPathPReduct P w0 w1' r r' φ t b), comPathPReduct_dsubst]
      let inner : Tm (_ + 1) 0 :=
        .com ((P.dsubst (DSub.lift (DSub.lift τ'))).dsubst DSub.swap01)
          (r.subst τ').dshift (r'.subst τ').dshift
          (.cor (φ.dsubst τ').dshift (.cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one)))
          (.split (φ.dsubst τ').dshift.dshift (.papp ((t.dsubst (DSub.lift τ')).dsubst DSub.wk1) (.var 1))
            (.cor (.ceq (.var 1) .zero) (.ceq (.var 1) .one))
            (.split (.ceq (.var 1) .zero) ((w0.dsubst (DSub.lift τ')).dsubst DSub.wk1)
                    (.ceq (.var 1) .one) ((w1'.dsubst (DSub.lift τ')).dsubst DSub.wk1)))
          (.papp (b.dsubst τ').dshift (.var 0))
      have hComR : RA.rel (dsubExt (DSub.comp τ' (DSub.comp (DSub.single r') σ)) s)
          (inner.dsubst1 s) (.papp (b.dsubst τ') s) := by
        have hEq : inner.dsubst1 s =
            .com (((P.dsubst (DSub.lift (DSub.lift τ'))).dsubst DSub.swap01).dsubst (DSub.lift (DSub.single s)))
              (r.subst τ') (r'.subst τ')
              ((Cof.cor (φ.dsubst τ').dshift (.cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one))).dsubst (DSub.single s))
              ((Tm.split (φ.dsubst τ').dshift.dshift (.papp ((t.dsubst (DSub.lift τ')).dsubst DSub.wk1) (.var 1))
                (.cor (.ceq (.var 1) .zero) (.ceq (.var 1) .one))
                (.split (.ceq (.var 1) .zero) ((w0.dsubst (DSub.lift τ')).dsubst DSub.wk1)
                        (.ceq (.var 1) .one) ((w1'.dsubst (DSub.lift τ')).dsubst DSub.wk1))).dsubst (DSub.lift (DSub.single s)))
              (.papp (b.dsubst τ') s) := by
          simp only [inner, Tm.dsubst1, Tm.dsubst, Dim.dshift, Dim.subst_comp, DSub.comp_assoc,
            DSub.single_shift, DSub.id_comp, Tm.dshift, Tm.dsubst_comp, Dim.subst_var]
          rfl
        rw [hEq]
        exact com_refl_eq hAv0 hrr' hB
      have hPapp := papp_plam_eq hAv0 (t := inner) (r := s) (hAv0.refl_left hComR)
      simpa only [comPathPReduct, inner, τ', Tm.dsubst_comp, DSub.comp_assoc] using
        hAv0.sym (hAv0.trans hPapp hComR)

private theorem comPathPReduct_face_eq {S : Sig} {d k : Nat} {a0 a1 : Tm d 0} {RA : CubPer (d + 1)}
    (hAv0 : PerValid S RA) {σ : DSub (k + 1) d} {r r' : Dim k} :
    ∀ {m : Nat} (τ : DSub m k),
      ∀ (P : Ty (k + 2) 0) (w0 w1' : Tm (k + 1) 0) (φ : Cof k) (t : Tm (k + 1) 0) (b : Tm k 0),
        CofSat τ φ →
        (PathPPer RA a0 a1).rel (DSub.comp τ (DSub.comp (DSub.single r') σ)) ((t.dsubst1 r').dsubst τ) ((t.dsubst1 r').dsubst τ) →
        (∀ {p : Nat} (ρ : DSub p m),
          (PathPPer RA a0 a1).rel (DSub.comp ρ (DSub.comp τ (DSub.comp (DSub.single r) σ)))
            (((t.dsubst1 r).dsubst τ).dsubst ρ) ((b.dsubst τ).dsubst ρ)) →
        (PathPPer RA a0 a1).rel (DSub.comp τ (DSub.comp (DSub.single r') σ)) ((t.dsubst1 r').dsubst τ)
          ((comPathPReduct P w0 w1' r r' φ t b).dsubst τ) := by
      intro m τ P w0 w1' φ t b hφτ htSide hbdSide
      refine ⟨fun ρ s => ?_, htSide.2.1, htSide.2.2⟩
      let τ' : DSub _ k := DSub.comp ρ τ
      have hφτ' : CofSat τ' φ := cofSat_mono ρ τ φ hφτ
      have hT : RA.rel (dsubExt (DSub.comp τ' (DSub.comp (DSub.single r') σ)) s)
          (.papp ((t.dsubst1 r').dsubst τ') s) (.papp ((t.dsubst1 r').dsubst τ') s) := by
        simpa only [τ', Tm.dsubst_comp, DSub.comp_assoc] using htSide.1 ρ s
      rw [Tm.dsubst_comp (t := comPathPReduct P w0 w1' r r' φ t b), comPathPReduct_dsubst]
      let inner : Tm (_ + 1) 0 :=
        .com ((P.dsubst (DSub.lift (DSub.lift τ'))).dsubst DSub.swap01)
          (r.subst τ').dshift (r'.subst τ').dshift
          (.cor (φ.dsubst τ').dshift (.cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one)))
          (.split (φ.dsubst τ').dshift.dshift (.papp ((t.dsubst (DSub.lift τ')).dsubst DSub.wk1) (.var 1))
            (.cor (.ceq (.var 1) .zero) (.ceq (.var 1) .one))
            (.split (.ceq (.var 1) .zero) ((w0.dsubst (DSub.lift τ')).dsubst DSub.wk1)
                    (.ceq (.var 1) .one) ((w1'.dsubst (DSub.lift τ')).dsubst DSub.wk1)))
          (.papp (b.dsubst τ').dshift (.var 0))
      let tubeS : Tm (_ + 1) 0 :=
        (Tm.split (φ.dsubst τ').dshift.dshift (.papp ((t.dsubst (DSub.lift τ')).dsubst DSub.wk1) (.var 1))
          (.cor (.ceq (.var 1) .zero) (.ceq (.var 1) .one))
          (.split (.ceq (.var 1) .zero) ((w0.dsubst (DSub.lift τ')).dsubst DSub.wk1)
                  (.ceq (.var 1) .one) ((w1'.dsubst (DSub.lift τ')).dsubst DSub.wk1))).dsubst (DSub.lift (DSub.single s))
      have hTubeSr' : tubeS.dsubst1 (r'.subst τ') =
          .split (φ.dsubst τ') (.papp ((t.dsubst1 r').dsubst τ') s)
            (.cor (.ceq s .zero) (.ceq s .one))
            (.split (.ceq s .zero) ((w0.dsubst (DSub.lift τ')).dsubst1 (r'.subst τ'))
                    (.ceq s .one) ((w1'.dsubst (DSub.lift τ')).dsubst1 (r'.subst τ'))) := by
        have hvar1 : Dim.subst (DSub.single (r'.subst τ')) (Dim.subst (DSub.lift (DSub.single s)) (.var 1)) = s := by
          change Dim.subst (DSub.single (r'.subst τ')) s.dshift = s
          rw [Dim.dshift, Dim.subst_comp, DSub.single_shift, Dim.subst_id]
        have hsubC : DSub.comp (DSub.single (r'.subst τ'))
            (DSub.comp (DSub.lift (DSub.single s)) (DSub.comp DSub.shift (DSub.comp DSub.shift τ'))) = τ' := by
          rw [DSub.comp_assoc (DSub.lift _), dsub_lift_comp_shift,
            DSub.comp_assoc (DSub.single (r'.subst τ')), DSub.comp_assoc (DSub.single (r'.subst τ')),
            DSub.single_shift, DSub.id_comp, DSub.comp_assoc, DSub.single_shift, DSub.id_comp]
        have hsubT : DSub.comp (DSub.single (r'.subst τ'))
            (DSub.comp (DSub.lift (DSub.single s)) (DSub.comp DSub.wk1 (DSub.lift τ'))) =
            DSub.comp τ' (DSub.single r') := by
          rw [DSub.comp_assoc (DSub.lift _), dsub_lift_single_wk1, DSub.id_comp, dsub_single_comp_lift]
        simp only [tubeS, Tm.dsubst1, Tm.dsubst, Cof.dshift, Cof.dsubst, Cof.dsubst_comp,
          Tm.dsubst_comp, Dim.subst_zero, Dim.subst_one, hvar1, hsubC, hsubT,
          dsub_single_comp_lift]
      have hSpL : RA.rel (dsubExt (DSub.comp τ' (DSub.comp (DSub.single r') σ)) s)
          (tubeS.dsubst1 (r'.subst τ')) (.papp ((t.dsubst1 r').dsubst τ') s) := by
        rw [hTubeSr']
        exact split_l_eq hAv0 (φ1 := φ.dsubst τ') (by rwa [cofSat_dsubst, DSub.id_comp]) hT
      have hComF : RA.rel (dsubExt (DSub.comp τ' (DSub.comp (DSub.single r') σ)) s)
          (inner.dsubst1 s) (tubeS.dsubst1 (r'.subst τ')) := by
        have hEq : inner.dsubst1 s =
            .com (((P.dsubst (DSub.lift (DSub.lift τ'))).dsubst DSub.swap01).dsubst (DSub.lift (DSub.single s)))
              (r.subst τ') (r'.subst τ')
              ((Cof.cor (φ.dsubst τ').dshift (.cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one))).dsubst (DSub.single s))
              tubeS (.papp (b.dsubst τ') s) := by
          simp only [inner, tubeS, Tm.dsubst1, Tm.dsubst, Dim.dshift, Dim.subst_comp, DSub.comp_assoc,
            DSub.single_shift, DSub.id_comp, Tm.dshift, Tm.dsubst_comp, Dim.subst_var]
          rfl
        rw [hEq]
        refine com_face_eq hAv0
          (Or.inl (by simp only [Cof.dshift, cofSat_dsubst, DSub.single_shift, DSub.id_comp]; exact hφτ'))
          (hAv0.refl_left hSpL) (fun η hrrη => ?_)
        have hrr'' : r.subst (DSub.comp η τ') = r'.subst (DSub.comp η τ') := by
          simpa only [Dim.subst_comp] using hrrη
        have hbd0 := papp_ok (hbdSide (DSub.comp η ρ)) (s.subst η)
        have hd : dsubExt (DSub.comp (DSub.comp η ρ) (DSub.comp τ (DSub.comp (DSub.single r) σ))) (s.subst η) =
            DSub.comp η (dsubExt (DSub.comp τ' (DSub.comp (DSub.single r') σ)) s) := by
          rw [dsubExt_comp, DSub.comp_assoc, DSub.comp_assoc, dsub_comp_single, ← DSub.comp_assoc η ρ τ]
          change dsubExt (DSub.comp (dsubExt (DSub.comp η τ') (r.subst (DSub.comp η τ'))) σ) (s.subst η) = _
          rw [hrr'', ← dsub_comp_single, ← DSub.comp_assoc, ← DSub.comp_assoc]
        rw [hd] at hbd0
        have hEqT : (((t.dsubst1 r).dsubst τ).dsubst (DSub.comp η ρ)) = (((t.dsubst1 r').dsubst τ').dsubst η) := by
          simp only [Tm.dsubst1, Tm.dsubst_comp, DSub.comp_assoc]
          rw [← DSub.comp_assoc η ρ τ, dsub_comp_single, dsub_comp_single]
          change Tm.dsubst (dsubExt (DSub.comp η τ') (r.subst (DSub.comp η τ'))) t = _
          rw [hrr'']
        have hEqB : ((b.dsubst τ).dsubst (DSub.comp η ρ)) = ((b.dsubst τ').dsubst η) := by
          simp only [τ', Tm.dsubst_comp, DSub.comp_assoc]
        rw [hEqT, hEqB] at hbd0
        exact hAv0.trans (hAv0.sym (by simpa only [Tm.dsubst] using hbd0)) (hAv0.sym (hAv0.res η hSpL))
      have hPapp := papp_plam_eq hAv0 (t := inner) (r := s) (hAv0.refl_left hComF)
      simpa only [comPathPReduct, inner, τ', Tm.dsubst_comp, DSub.comp_assoc] using
        hAv0.sym (hAv0.trans hPapp (hAv0.trans hComF hSpL))

/-- `PathP` is `KanTy`. -/
theorem kanTy_pathP {S : Sig} {l d : Nat} {T1 T2 : Ty d 0} {A10 A20 : Ty (d + 1) 0}
    {a0 a1 : Tm d 0} {RA : CubPer (d + 1)}
    (hA0 : SemTyAt S l A10 A20 RA)
    (hKanA0 : KanTy S l A10 A20 RA)
    (hBr : ∀ {k : Nat} (ψ : DSub k d), ∃ (X1 X2 : Ty (k + 1) 0) (u0 u1 v0 v1 : Tm k 0),
      TySteps S (T1.dsubst ψ) (.pathP X1 u0 u1) ∧ TySteps S (T2.dsubst ψ) (.pathP X2 v0 v1) ∧
      SemTyAt S l X1 (A10.dsubst (DSub.lift ψ)) (RA.res (DSub.lift ψ)) ∧
      SemTyAt S l X2 (A20.dsubst (DSub.lift ψ)) (RA.res (DSub.lift ψ)) ∧
      RA.rel (dsubExt ψ .zero) u0 (a0.dsubst ψ) ∧ RA.rel (dsubExt ψ .zero) v0 (a0.dsubst ψ) ∧
      RA.rel (dsubExt ψ .one) u1 (a1.dsubst ψ) ∧ RA.rel (dsubExt ψ .one) v1 (a1.dsubst ψ)) :
    KanTy S l T1 T2 (PathPPer RA a0 a1) := by
  have hAv0 : PerValid S RA := semTyAt_valid hA0
  have hPathV0 : PerValid S (PathPPer RA a0 a1) := perValid_pathP hAv0
  intro k σ A1 A2 hA1 hA2 r r' φ1 φ2 t1 t2 b1 b2 hφ ht hb hbd
  have hHead1Fn : ∀ {m : Nat} (ψ : DSub m d) {A : Ty m 0},
      SemTyAt S l A (T1.dsubst ψ) ((PathPPer RA a0 a1).res ψ) →
      ∃ (P : Ty (m + 1) 0) (u0 u1 : Tm m 0),
        TySteps S A (.pathP P u0 u1) ∧
        SemTyAt S l P (A10.dsubst (DSub.lift ψ)) (RA.res (DSub.lift ψ)) ∧
        RA.rel (dsubExt ψ .zero) u0 (a0.dsubst ψ) ∧
        RA.rel (dsubExt ψ .one) u1 (a1.dsubst ψ) := by
    intro m ψ A hA
    obtain ⟨X1, _, x0, x1, _, _, hT1s, _, hX1, _, hx0, _, hx1, _⟩ := hBr ψ
    obtain ⟨P, u0, u1, hPs, hPX, hu0x, hu1x⟩ :=
      semTyAt_head_pathP hA hT1s (semTyAt_refl_left hX1)
    have hu0 : RA.rel (dsubExt ψ .zero) u0 x0 := by
      simpa only [CubPer.res_rel, ← dsubExt_id, dsubExt_comp_lift, DSub.id_comp] using hu0x
    have hu1 : RA.rel (dsubExt ψ .one) u1 x1 := by
      simpa only [CubPer.res_rel, ← dsubExt_id, dsubExt_comp_lift, DSub.id_comp] using hu1x
    exact ⟨P, u0, u1, hPs, semTyAt_trans hPX hX1, hAv0.trans hu0 hx0, hAv0.trans hu1 hx1⟩
  have hHead2Fn : ∀ {m : Nat} (ψ : DSub m d) {A : Ty m 0},
      SemTyAt S l A (T2.dsubst ψ) ((PathPPer RA a0 a1).res ψ) →
      ∃ (P : Ty (m + 1) 0) (v0 v1 : Tm m 0),
        TySteps S A (.pathP P v0 v1) ∧
        SemTyAt S l P (A20.dsubst (DSub.lift ψ)) (RA.res (DSub.lift ψ)) ∧
        RA.rel (dsubExt ψ .zero) v0 (a0.dsubst ψ) ∧
        RA.rel (dsubExt ψ .one) v1 (a1.dsubst ψ) := by
    intro m ψ A hA
    obtain ⟨_, X2, _, _, y0, y1, _, hT2s, _, hX2, _, hy0, _, hy1⟩ := hBr ψ
    obtain ⟨P, v0, v1, hPs, hPX, hv0y, hv1y⟩ :=
      semTyAt_head_pathP hA hT2s (semTyAt_refl_left hX2)
    have hv0 : RA.rel (dsubExt ψ .zero) v0 y0 := by
      simpa only [CubPer.res_rel, ← dsubExt_id, dsubExt_comp_lift, DSub.id_comp] using hv0y
    have hv1 : RA.rel (dsubExt ψ .one) v1 y1 := by
      simpa only [CubPer.res_rel, ← dsubExt_id, dsubExt_comp_lift, DSub.id_comp] using hv1y
    exact ⟨P, v0, v1, hPs, semTyAt_trans hPX hX2, hAv0.trans hv0 hy0, hAv0.trans hv1 hy1⟩
  obtain ⟨P1, u0, u1, _, hP1, hu0, hu1⟩ := hHead1Fn σ hA1
  obtain ⟨P2, v0, v1, _, hP2, hv0, hv1⟩ := hHead2Fn σ hA2
  have hReductOk := fun {m} => comPathPReduct_ok hA0 hKanA0 (r' := r') hφ ht hb hbd (m := m)
  have hPathRefl := fun {m} => comPathPReduct_refl_eq (a0 := a0) (a1 := a1) hAv0 (σ := σ) (r := r) (r' := r') (m := m)
  have hPathFace := fun {m} => comPathPReduct_face_eq (a0 := a0) (a1 := a1) hAv0 (σ := σ) (r := r) (r' := r') (m := m)
  have hFinal : ((PathPPer RA a0 a1).res σ).rel (DSub.single r')
      (.com A1 r r' φ1 t1 b1) (.com A2 r r' φ2 t2 b2) := by
    refine com_from_reduct (RA := (PathPPer RA a0 a1).res σ) (hPathV0.res_valid σ) hφ
      (fun τ hτ => by simpa only [CubPer.res_rel] using ht τ hτ)
      (by simpa only [CubPer.res_rel] using hb)
      (fun τ hτ => by simpa only [CubPer.res_rel, DSub.comp_assoc] using hbd τ hτ)
      fun _ _ => ?_
    let w1 : Tm k 0 := comPathPReduct P1 u0 u1 r r' φ1 t1 b1
    let w2 : Tm k 0 := comPathPReduct P2 v0 v1 r r' φ2 t2 b2
    have hw12 : (PathPPer RA a0 a1).rel (DSub.comp (DSub.single r') σ) w1 w2 := by
      have h0 := hReductOk DSub.id P1 P2 u0 u1 v0 v1
        (by simpa only [DSub.lift_id, DSub.id_comp] using hP1)
        (by simpa only [DSub.lift_id, DSub.id_comp] using hP2)
        (by simpa only [DSub.lift_id, DSub.id_comp] using hu0)
        (by simpa only [DSub.lift_id, DSub.id_comp] using hv0)
        (by simpa only [DSub.lift_id, DSub.id_comp] using hu1)
        (by simpa only [DSub.lift_id, DSub.id_comp] using hv1)
      simpa only [DSub.id_comp, DSub.lift_id, Dim.subst_id, Cof.dsubst_id, Tm.dsubst_id] using h0
    refine ⟨w1, w2, by simpa only [CubPer.res_rel] using hw12, fun τ hrrτ => ?_, fun τ hφτ => ?_,
      fun τ hrrτ hφτ => ?_⟩
    · have hbτ : (PathPPer RA a0 a1).rel (DSub.comp τ (DSub.comp (DSub.single r') σ)) (b1.dsubst τ) (b2.dsubst τ) := by
        have h0 := hPathV0.res τ hb
        rwa [DSub.comp_assoc, dsub_comp_single, hrrτ, ← dsub_comp_single, ← DSub.comp_assoc] at h0
      exact ⟨by simpa only [CubPer.res_rel, DSub.comp_assoc] using hPathRefl τ hrrτ P1 u0 u1 φ1 t1 b1 (hPathV0.refl_left hbτ),
             by simpa only [CubPer.res_rel, DSub.comp_assoc] using hPathRefl τ hrrτ P2 v0 v1 φ2 t2 b2 (hPathV0.refl_right hbτ)⟩
    · have hφτ2 := (hφ τ).mp hφτ
      have htτ := hPathV0.res (DSub.single (r'.subst τ)) (ht τ hφτ)
      rw [DSub.comp_assoc, dsub_single_comp_lift, ← DSub.comp_assoc, ← Tm.dsubst1, ← Tm.dsubst1,
        ← Tm.dsubst1_dsubst, ← Tm.dsubst1_dsubst] at htτ
      have hbd1 : ∀ {p : Nat} (ρ : DSub p _),
          (PathPPer RA a0 a1).rel (DSub.comp ρ (DSub.comp τ (DSub.comp (DSub.single r) σ)))
            (((t1.dsubst1 r).dsubst τ).dsubst ρ) ((b1.dsubst τ).dsubst ρ) := fun ρ => by
        have h0 := hbd (DSub.comp ρ τ) (cofSat_mono ρ τ φ1 hφτ)
        simpa only [Tm.dsubst_comp, DSub.comp_assoc] using h0
      have hbd2 : ∀ {p : Nat} (ρ : DSub p _),
          (PathPPer RA a0 a1).rel (DSub.comp ρ (DSub.comp τ (DSub.comp (DSub.single r) σ)))
            (((t2.dsubst1 r).dsubst τ).dsubst ρ) ((b2.dsubst τ).dsubst ρ) := fun ρ => by
        have h0 := hbd1 ρ
        have ht_r := hPathV0.res (DSub.single (r.subst (DSub.comp ρ τ))) (ht (DSub.comp ρ τ) (cofSat_mono ρ τ φ1 hφτ))
        rw [DSub.comp_assoc, dsub_single_comp_lift, ← DSub.comp_assoc, ← Tm.dsubst1, ← Tm.dsubst1,
          ← Tm.dsubst1_dsubst, ← Tm.dsubst1_dsubst] at ht_r
        have hb_r := hPathV0.res (DSub.comp ρ τ) hb
        simpa only [Tm.dsubst_comp, DSub.comp_assoc] using
          hPathV0.trans (hPathV0.sym ht_r) (hPathV0.trans (by simpa only [Tm.dsubst_comp, DSub.comp_assoc] using h0) hb_r)
      exact ⟨by simpa only [CubPer.res_rel, DSub.comp_assoc] using
               hPathFace τ P1 u0 u1 φ1 t1 b1 hφτ (hPathV0.refl_left htτ) hbd1,
             by simpa only [CubPer.res_rel, DSub.comp_assoc] using
               hPathFace τ P2 v0 v1 φ2 t2 b2 hφτ2 (hPathV0.refl_right htτ) hbd2⟩
    · have hφτ2 : ¬ CofSat τ φ2 := fun hc => hφτ ((hφ τ).mpr hc)
      have hf1 := (cofEvalId_dsubst_false_iff τ φ1).mpr hφτ
      have hf2 := (cofEvalId_dsubst_false_iff τ φ2).mpr hφτ2
      have hH1 := hHead1Fn (DSub.comp (DSub.lift τ) σ)
        (by have h0 := semTyAt_dsubst (DSub.lift τ) hA1; rwa [Ty.dsubst_comp, CubPer.res_comp] at h0)
      have hH2 := hHead2Fn (DSub.comp (DSub.lift τ) σ)
        (by have h0 := semTyAt_dsubst (DSub.lift τ) hA2; rwa [Ty.dsubst_comp, CubPer.res_comp] at h0)
      obtain ⟨P1', u0', u1', hsP1', hP1', hu0', hu1'⟩ := hH1
      obtain ⟨P2', v0', v1', hsP2', hP2', hv0', hv1'⟩ := hH2
      have hStep1 : Steps S (.com (A1.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ)
          (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ))
          (comPathPReduct P1' u0' u1' (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ)) :=
        (steps_com_ty hrrτ hf1 hsP1').trans (Steps.single (Step.com_pathP _ _ _ _ _ _ _ _ hrrτ hf1))
      have hStep2 : Steps S (.com (A2.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ)
          (φ2.dsubst τ) (t2.dsubst (DSub.lift τ)) (b2.dsubst τ))
          (comPathPReduct P2' v0' v1' (r.subst τ) (r'.subst τ) (φ2.dsubst τ) (t2.dsubst (DSub.lift τ)) (b2.dsubst τ)) :=
        (steps_com_ty hrrτ hf2 hsP2').trans (Steps.single (Step.com_pathP _ _ _ _ _ _ _ _ hrrτ hf2))
      have hRed12 := hReductOk τ P1' P2' u0' u1' v0' v1' hP1' hP2' hu0' hv0' hu1' hv1'
      have hRed1w := hReductOk τ P1' (P2.dsubst (DSub.lift (DSub.lift τ))) u0' u1'
        (v0.dsubst (DSub.lift τ)) (v1.dsubst (DSub.lift τ))
        hP1'
        (by
          have h0 := semTyAt_dsubst (DSub.lift (DSub.lift τ)) hP2
          simpa only [Ty.dsubst_comp, CubPer.res_comp, DSub.lift_comp] using h0)
        hu0'
        (by
          have h0 := hAv0.res (DSub.lift τ) hv0
          simpa only [dsubExt_comp, Dim.subst_zero, Tm.dsubst_comp] using h0)
        hu1'
        (by
          have h0 := hAv0.res (DSub.lift τ) hv1
          simpa only [dsubExt_comp, Dim.subst_one, Tm.dsubst_comp] using h0)
      have hW12 : (PathPPer RA a0 a1).rel (DSub.comp τ (DSub.comp (DSub.single r') σ)) (w1.dsubst τ) (w2.dsubst τ) :=
        hPathV0.res τ hw12
      simp only [w1, w2, comPathPReduct_dsubst] at hW12
      have hEq1 : (PathPPer RA a0 a1).rel (DSub.comp τ (DSub.comp (DSub.single r') σ))
          (comPathPReduct P1' u0' u1' (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ))
          (w1.dsubst τ) := by
        simp only [w1, comPathPReduct_dsubst]
        exact hPathV0.trans hRed1w (hPathV0.sym hW12)
      have hEq2 : (PathPPer RA a0 a1).rel (DSub.comp τ (DSub.comp (DSub.single r') σ))
          (comPathPReduct P2' v0' v1' (r.subst τ) (r'.subst τ) (φ2.dsubst τ) (t2.dsubst (DSub.lift τ)) (b2.dsubst τ))
          (w2.dsubst τ) := by
        simp only [w2, comPathPReduct_dsubst]
        exact hPathV0.trans (hPathV0.sym hRed12) hRed1w
      exact ⟨_, _, hStep1, hStep2,
        by simpa only [CubPer.res_rel, DSub.comp_assoc] using hEq1,
        by simpa only [CubPer.res_rel, DSub.comp_assoc] using hEq2⟩
  simpa only [CubPer.res_rel] using hFinal

/-! ## 5. Kan Composition for `Glue` (Angiuli et al. §2.11) -/

/-- Direct `KanTy` wrapper for `.pathP A1 a0 a1 ~ .pathP A2 b0 b1`. -/
theorem kanTy_pathP_direct {S : Sig} {l d : Nat} {A1 A2 : Ty (d + 1) 0} {a0 a1 b0 b1 : Tm d 0}
    {RA : CubPer (d + 1)}
    (hA : SemTyAt S l A1 A2 RA) (hKanA : KanTy S l A1 A2 RA)
    (h0 : RA.rel (DSub.single .zero) a0 b0) (h1 : RA.rel (DSub.single .one) a1 b1) :
    KanTy S l (.pathP A1 a0 a1) (.pathP A2 b0 b1) (PathPPer RA a0 a1) := by
  have hAv := semTyAt_valid hA
  exact fun {_} => kanTy_pathP hA hKanA fun ψ => by
    have hd0 : DSub.comp ψ (DSub.single .zero) = dsubExt ψ .zero := by
      have := dsubExt_comp ψ DSub.id .zero
      simpa only [dsubExt_id, DSub.comp_id, Dim.subst] using this
    have hd1 : DSub.comp ψ (DSub.single .one) = dsubExt ψ .one := by
      have := dsubExt_comp ψ DSub.id .one
      simpa only [dsubExt_id, DSub.comp_id, Dim.subst] using this
    have h0ψ : RA.rel (dsubExt ψ .zero) (a0.dsubst ψ) (b0.dsubst ψ) := by
      have hr := hAv.res ψ h0; rwa [hd0] at hr
    have h1ψ : RA.rel (dsubExt ψ .one) (a1.dsubst ψ) (b1.dsubst ψ) := by
      have hr := hAv.res ψ h1; rwa [hd1] at hr
    exact ⟨A1.dsubst (DSub.lift ψ), A2.dsubst (DSub.lift ψ),
      a0.dsubst ψ, a1.dsubst ψ, b0.dsubst ψ, b1.dsubst ψ,
      .refl, .refl,
      semTyAt_dsubst (DSub.lift ψ) (semTyAt_refl_left hA),
      semTyAt_dsubst (DSub.lift ψ) (semTyAt_refl_right hA),
      hAv.refl_left h0ψ, hAv.sym h0ψ, hAv.refl_left h1ψ, hAv.sym h1ψ⟩

/-- Direct `KanTy` wrapper for `.sigma A1 B1 ~ .sigma A2 B2`. -/
theorem kanTy_sigma_direct {S : Sig} {l d : Nat} {A1 A2 : Ty d 0} {B1 B2 : Ty d 1}
    {RA : CubPer d} {RB : FamPer d}
    (hA : SemTyAt S l A1 A2 RA)
    (hB : ∀ {k : Nat} (ψ : DSub k d) {a1 a2 : Tm k 0}, RA.rel ψ a1 a2 →
      SemTyAt S l ((B1.dsubst ψ).tsubst1 a1) ((B2.dsubst ψ).tsubst1 a2) (RB.at ψ a1))
    (hKanA : KanTy S l A1 A2 RA)
    (hKanB : ∀ {k : Nat} (ψ : DSub k d) {a1 a2 : Tm k 0}, RA.rel ψ a1 a2 →
      KanTy S l ((B1.dsubst ψ).tsubst1 a1) ((B2.dsubst ψ).tsubst1 a2) (RB.at ψ a1)) :
    KanTy S l (.sigma A1 B1) (.sigma A2 B2) (SigmaPer RA RB) :=
  kanTy_sigma hA hB hKanA hKanB fun ψ =>
    ⟨A1.dsubst ψ, A2.dsubst ψ, B1.dsubst ψ, B2.dsubst ψ, .refl, .refl,
      semTyAt_dsubst ψ (semTyAt_refl_left hA), semTyAt_dsubst ψ (semTyAt_refl_right hA),
      fun {_} τ {a} ha => by
        rw [CubPer.res_rel] at ha
        simpa only [Ty.dsubst_comp, FamPer.res_at] using semTyAt_refl_left (hB (DSub.comp τ ψ) ha),
      fun {_} τ {a} ha => by
        rw [CubPer.res_rel] at ha
        simpa only [Ty.dsubst_comp, FamPer.res_at] using semTyAt_refl_right (hB (DSub.comp τ ψ) ha)⟩

private theorem ty_dshift_tshift_tsubst1_k {k d : Nat} (ψ : DSub k d) (A : Ty d 0) (u : Tm k 0) :
    (A.dshift.tshift.dsubst (DSub.lift ψ)).tsubst (TSub.dshift (TSub.single u)) = (A.dsubst ψ).dshift := by
  rw [Ty.tshift, Ty.dsubst_tren_comm, Ty.tsubst_tren]
  have h0 : (fun x : Fin 0 => TSub.dshift (TSub.single u) (TRen.shift x)) = TSub.id := by
    funext x; exact Fin.elim0 x
  rw [h0, Ty.tsubst_id, ← Ty.dshift_dsubst]

private theorem tm_tshift_dsubst_tsubst1_k {k d : Nat} (ψ : DSub k d) (t : Tm d 0) (u : Tm k 0) :
    (t.tshift.dsubst ψ).tsubst1 u = t.dsubst ψ := by
  rw [Tm.tshift, Tm.dsubst_tren_comm, ← Tm.tshift, Tm.tsubst1_tshift]

/-- `hfiber T B fn b` is `KanTy` whenever `T` and `B` are `KanTy`. -/
theorem kanTy_hfiber {S : Sig} {l d : Nat} {T1 T2 B1 B2 : Ty d 0} {fn1 fn2 b1 b2 : Tm d 0}
    {RT RB : CubPer d}
    (hT : SemTyAt S l T1 T2 RT) (hB : SemTyAt S l B1 B2 RB)
    (hKanT : KanTy S l T1 T2 RT) (hKanB : KanTy S l B1 B2 RB)
    (hfn : (PiPer RT ⟨fun {_} ψ _ t1 t2 => RB.rel ψ t1 t2⟩).rel DSub.id fn1 fn2)
    (hb : RB.rel DSub.id b1 b2) :
    KanTy S l (hfiber T1 B1 fn1 b1) (hfiber T2 B2 fn2 b2) (HfiberPer RT RB fn1 b1) := by
  have hBv := semTyAt_valid hB
  have hAt : ∀ {k : Nat} (ψ : DSub k d) (a1 : Tm k 0),
      (FamPer.mk fun {_} ψ x t1 t2 =>
        (PathPPer (RB.res ψ).dshift (.app (fn1.dsubst ψ) x) (b1.dsubst ψ)).rel DSub.id t1 t2).at ψ a1 =
      PathPPer (RB.res ψ).dshift (.app (fn1.dsubst ψ) a1) (b1.dsubst ψ) := by
    intro k ψ a1
    ext m τ p1 p2
    simp only [FamPer.at_rel, PathPPer, CubPer.res_rel, DSub.comp_assoc, dsubExt_shift,
      Tm.dsubst_comp, DSub.comp_id, DSub.id_comp, Tm.dsubst_id, Tm.dsubst]
  have hsub : ∀ {k : Nat} (ψ : DSub k d) (B : Ty d 0) (fn b : Tm d 0) (a : Tm k 0),
      ((Ty.pathP B.dshift.tshift (.app fn.tshift (.var 0)) b.tshift).dsubst ψ).tsubst1 a =
      .pathP (B.dsubst ψ).dshift (.app (fn.dsubst ψ) a) (b.dsubst ψ) := by
    intro k ψ B fn b a
    simp only [Ty.dsubst, Tm.dsubst, Ty.tsubst1, Ty.tsubst, Tm.tsubst, TSub.single, Fin.cases_zero]
    rw [ty_dshift_tshift_tsubst1_k, ← Tm.tsubst1, ← Tm.tsubst1,
      tm_tshift_dsubst_tsubst1_k, tm_tshift_dsubst_tsubst1_k]
  exact fun {_} => kanTy_sigma_direct hT (fun {k} ψ {a1 a2} ha => by
    rw [hAt, hsub ψ B1 fn1 b1 a1, hsub ψ B2 fn2 b2 a2]
    have happ : RB.rel ψ (.app (fn1.dsubst ψ) a1) (.app (fn2.dsubst ψ) a2) := by
      have h := hfn ψ a1 a2 (by rwa [DSub.comp_id]); rwa [DSub.comp_id] at h
    have hbψ : RB.rel ψ (b1.dsubst ψ) (b2.dsubst ψ) := by
      simpa only [DSub.comp_id] using hBv.res ψ hb
    exact semTyAt_pathP (semTyAt_dsubst DSub.shift (semTyAt_dsubst ψ hB))
      (by simpa only [CubPer.res_rel, DSub.single_shift, DSub.id_comp] using happ)
      (by simpa only [CubPer.res_rel, DSub.single_shift, DSub.id_comp] using hbψ))
    hKanT (fun {k} ψ {a1 a2} ha => by
    rw [hAt, hsub ψ B1 fn1 b1 a1, hsub ψ B2 fn2 b2 a2]
    have happ : RB.rel ψ (.app (fn1.dsubst ψ) a1) (.app (fn2.dsubst ψ) a2) := by
      have h := hfn ψ a1 a2 (by rwa [DSub.comp_id]); rwa [DSub.comp_id] at h
    have hbψ : RB.rel ψ (b1.dsubst ψ) (b2.dsubst ψ) := by
      simpa only [DSub.comp_id] using hBv.res ψ hb
    exact fun {_} => kanTy_pathP_direct (semTyAt_dsubst DSub.shift (semTyAt_dsubst ψ hB))
      (kanTy_dsubst DSub.shift (kanTy_dsubst ψ hKanB))
      (by simpa only [CubPer.res_rel, DSub.single_shift, DSub.id_comp] using happ)
      (by simpa only [CubPer.res_rel, DSub.single_shift, DSub.id_comp] using hbψ))

/-- Semantic `glueToFiber`: on a face where `α1` holds and `unglue g ~ b`,
    `glueToFiber α f B g` lands in `HfiberPer RT RB fn b`. -/
theorem glueToFiber_ok {S : Sig} {k : Nat} {RT RB : CubPer k}
    (hTv : PerValid S RT) (hBv : PerValid S RB)
    {α1 α2 : Cof k} {f1 f2 g1 g2 b1 b2 : Tm k 0} {B1 B2 : Ty k 0}
    (hα1 : CofSat DSub.id α1)
    (hfn : (PiPer RT ⟨fun {_} ψ _ t1 t2 => RB.rel ψ t1 t2⟩).rel DSub.id (.fst f1) (.fst f2))
    (hg : RT.rel DSub.id g1 g2)
    (hu1 : RB.rel DSub.id (.unglue α1 f1 B1 g1) b1)
    (hu2 : RB.rel DSub.id (.unglue α2 f2 B2 g2) b2)
    (hb : RB.rel DSub.id b1 b2) :
    (HfiberPer RT RB (.fst f1) b1).rel DSub.id (glueToFiber α1 f1 B1 g1) (glueToFiber α2 f2 B2 g2) := by
  have hAt : ∀ {m : Nat} (ψ : DSub m k) (a1 : Tm m 0),
      (FamPer.mk fun {_} ψ x t1 t2 =>
        (PathPPer (RB.res ψ).dshift (.app ((Tm.fst f1).dsubst ψ) x) (b1.dsubst ψ)).rel DSub.id t1 t2).at ψ a1 =
      PathPPer (RB.res ψ).dshift (.app ((Tm.fst f1).dsubst ψ) a1) (b1.dsubst ψ) := by
    intro m ψ a1
    ext p τ p1 p2
    simp only [FamPer.at_rel, PathPPer, CubPer.res_rel, DSub.comp_assoc, dsubExt_shift,
      Tm.dsubst_comp, DSub.comp_id, DSub.id_comp, Tm.dsubst_id, Tm.dsubst]
  have hBeq : ∀ {m : Nat} {ψ : DSub m k} {a1 a2 : Tm m 0}, RT.rel ψ a1 a2 →
      (FamPer.mk fun {_} ψ x t1 t2 =>
        (PathPPer (RB.res ψ).dshift (.app ((Tm.fst f1).dsubst ψ) x) (b1.dsubst ψ)).rel DSub.id t1 t2).at ψ a1 =
      (FamPer.mk fun {_} ψ x t1 t2 =>
        (PathPPer (RB.res ψ).dshift (.app ((Tm.fst f1).dsubst ψ) x) (b1.dsubst ψ)).rel DSub.id t1 t2).at ψ a2 := by
    intro m ψ a1 a2 ha
    rw [hAt, hAt]
    have h1 := hfn ψ a1 a1 (by simpa only [DSub.comp_id] using hTv.refl_left ha)
    have h2 := hfn ψ a2 a1 (by simpa only [DSub.comp_id] using hTv.sym ha)
    rw [DSub.comp_id] at h1 h2
    exact pathPPer_eq_left ((hBv.res_valid ψ).res_valid DSub.shift)
      (by simpa only [CubPer.res_rel, DSub.single_shift, DSub.id_comp, Tm.dsubst] using hBv.trans h1 (hBv.sym h2))
  have hBv' : ∀ {m : Nat} {ψ : DSub m k} {a1 a2 : Tm m 0}, RT.rel ψ a1 a2 →
      PerValid S ((FamPer.mk fun {_} ψ x t1 t2 =>
        (PathPPer (RB.res ψ).dshift (.app ((Tm.fst f1).dsubst ψ) x) (b1.dsubst ψ)).rel DSub.id t1 t2).at ψ a1) := by
    intro m ψ a1 _ _
    rw [hAt]
    exact perValid_pathP ((hBv.res_valid ψ).res_valid DSub.shift)
  refine pair_ok hTv hBv' hBeq hg ?_
  have hu12 : RB.rel DSub.id (.unglue α1 f1 B1 g1) (.unglue α2 f2 B2 g2) :=
    hBv.trans hu1 (hBv.trans hb (hBv.sym hu2))
  have happ1 : RB.rel DSub.id (.app (.fst f1) g1) (.app (.fst f1) g1) := by
    have h1 := hfn DSub.id g1 g2 (by simpa only [DSub.comp_id] using hg)
    rw [DSub.comp_id, Tm.dsubst_id] at h1
    exact hBv.refl_left h1
  have huFace : RB.rel DSub.id (.unglue α1 f1 B1 g1) (.app (.fst f1) g1) :=
    unglue_face_eq hBv hα1 happ1
  have hPath : (PathPPer (RB.res DSub.id).dshift (.app (.fst f1) g1) b1).rel DSub.id
      (.plam (Tm.unglue α1 f1 B1 g1).dshift) (.plam (Tm.unglue α2 f2 B2 g2).dshift) := by
    refine plam_ok ((hBv.res_valid DSub.id).res_valid DSub.shift) ?_ ?_ ?_
    · simpa only [CubPer.res_rel, DSub.lift_id, DSub.comp_id, DSub.id_comp, Tm.dshift] using hBv.res DSub.shift hu12
    · simpa only [CubPer.res_rel, dsubExt_id, DSub.single_shift, DSub.id_comp, Tm.dsubst1_dshift,
        Tm.dsubst_id] using huFace
    · simpa only [CubPer.res_rel, dsubExt_id, DSub.single_shift, DSub.id_comp, Tm.dsubst1_dshift,
        Tm.dsubst_id] using hu1
  rw [hAt]
  simpa only [Tm.dsubst_id] using hPath

/-- Semantic `contrExtend`: extending a partial element in a contractible Kan type. -/
theorem contrExtend_ok {S : Sig} {l k : Nat} {A1 A2 : Ty k 0} {RA : CubPer k}
    (hA : SemTyAt S l A1 A2 RA) (hKanA : KanTy S l A1 A2 RA)
    {contr1 contr2 x1 x2 : Tm k 0} {β1 β2 : Cof k}
    (hcontr : (IsContrPer RA).rel DSub.id contr1 contr2)
    (hβ : ∀ {m : Nat} (τ : DSub m k), CofSat τ β1 ↔ CofSat τ β2)
    (hx : ∀ {m : Nat} (τ : DSub m k), CofSat τ β1 → RA.rel τ (x1.dsubst τ) (x2.dsubst τ)) :
    RA.rel DSub.id (contrExtend A1 contr1 β1 x1) (contrExtend A2 contr2 β2 x2) := by
  have hAv := semTyAt_valid hA
  have h0 := hKanA DSub.shift
    (semTyAt_dsubst DSub.shift (semTyAt_refl_left hA))
    (semTyAt_dsubst DSub.shift (semTyAt_refl_right hA))
    .zero .one β1 β2
    (.papp (.app (Tm.snd contr1).dshift x1.dshift) (.var 0))
    (.papp (.app (Tm.snd contr2).dshift x2.dshift) (.var 0))
    (.fst contr1) (.fst contr2)
    hβ ?_ ?_ ?_
  · simpa only [contrExtend, DSub.single_shift] using h0
  · intro m τ hτ
    have hxp := hx τ hτ
    have hp := hcontr.2 τ (x1.dsubst τ) (x2.dsubst τ) (by simpa only [CubPer.res_rel, DSub.comp_id] using hxp)
    have hpa := hp.1 DSub.shift (.var 0)
    simp only [CubPer.res_rel, DSub.comp_id, dsubExt_shift] at hpa
    rw [← dsub_lift_comp_shift] at hpa
    simpa only [Tm.dsubst, Tm.dshift, Tm.dsubst_comp, dsub_lift_comp_shift, Dim.subst_var,
      DSub.lift, Fin.cases_zero] using hpa
  · simpa only [DSub.single_shift] using hcontr.1
  · intro m τ hτ
    have hxp := hx τ hτ
    have hp := hcontr.2 τ (x1.dsubst τ) (x2.dsubst τ) (by simpa only [CubPer.res_rel, DSub.comp_id] using hxp)
    have hp0 := hp.2.1
    simp only [CubPer.res_rel, dsubExt_id, DSub.comp_id, DSub.id_comp, DSub.single_shift,
      Tm.dsubst_id] at hp0
    have hsub : DSub.comp τ (DSub.comp (DSub.single .zero) DSub.shift) = τ := by
      rw [DSub.single_shift, DSub.comp_id]
    rw [hsub]
    simpa only [Tm.dsubst1, Tm.dsubst, Tm.dshift, Tm.dsubst_comp, DSub.single_shift, Tm.dsubst_id,
      Dim.subst_var, DSub.single, Fin.cases_zero, Dim.subst_zero] using hp0

/-- Boundary equation for `contrExtend`: when `CofSat DSub.id β1`, `contrExtend A1 contr1 β1 x1 ~ x1`. -/
theorem contrExtend_face_eq {S : Sig} {k : Nat} {RA : CubPer k} (hAv : PerValid S RA)
    {A1 : Ty k 0} {contr1 x1 : Tm k 0} {β1 : Cof k}
    (hβ : CofSat DSub.id β1)
    (hcontr : (IsContrPer RA).rel DSub.id contr1 contr1)
    (hx : RA.rel DSub.id x1 x1) :
    RA.rel DSub.id (contrExtend A1 contr1 β1 x1) x1 := by
  have hp := hcontr.2 DSub.id x1 x1 (by simpa only [CubPer.res_rel, DSub.comp_id] using hx)
  have hp1 := hp.2.2
  simp only [CubPer.res_rel, dsubExt_id, DSub.comp_id, DSub.single_shift, Tm.dsubst_id] at hp1
  have h1 : ((Tm.papp (.app (Tm.snd contr1).dshift x1.dshift) (.var 0)).dsubst1 .one) =
      .papp (.app (.snd contr1) x1) .one := by
    simp only [Tm.dsubst1, Tm.dsubst, Tm.dshift, Tm.dsubst_comp, DSub.single_shift,
      Tm.dsubst_id, Dim.subst_var, DSub.single, Fin.cases_zero]
  have hCom := com_face_eq (hAv.res_valid DSub.shift)
    (A := A1.dshift) (r := .zero) (r' := .one) (φ := β1)
    (t := .papp (.app (Tm.snd contr1).dshift x1.dshift) (.var 0)) (b := .fst contr1)
    hβ
    (by
      rw [h1]
      show RA.rel (DSub.comp (DSub.single .one) DSub.shift) _ _
      rw [DSub.single_shift]
      exact hAv.refl_left hp1)
    (fun _ h01 => by cases h01)
  rw [h1] at hCom
  simp only [CubPer.res_rel, DSub.single_shift] at hCom
  exact hAv.trans hCom hp1

/-- Semantic `wglue`: constructs an adjusted `Glue` element agreeing on `α` and `β`. -/
theorem wglue_ok {S : Sig} {l k : Nat} {φ_ref : Cof k} {e_ref : Tm k 0} {RT RB : CubPer k}
    (hTv : ∀ {m : Nat} {τ : DSub m k}, CofSat τ φ_ref → PerValid S (RT.res τ))
    {B1 B2 : Ty k 0} (hB : SemTyAt S l B1 B2 RB) (hKanB : KanTy S l B1 B2 RB)
    {α1 α2 β1 β2 : Cof k} {T1 T2 : Ty k 0} {f1 f2 h1 h2 b1 b2 g1 g2 : Tm k 0}
    (hφ1 : ∀ {m : Nat} (τ : DSub m k), CofSat τ α1 ↔ CofSat τ φ_ref)
    (hφ2 : ∀ {m : Nat} (τ : DSub m k), CofSat τ α2 ↔ CofSat τ φ_ref)
    (he1 : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ_ref →
      (EquivPer (RT.res τ) (RB.res τ)).rel DSub.id (f1.dsubst τ) (e_ref.dsubst τ))
    (hh : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ_ref →
      (HfiberPer (RT.res τ) (RB.res τ) (.fst (e_ref.dsubst τ)) (b1.dsubst τ)).rel DSub.id
        (h1.dsubst τ) (h2.dsubst τ))
    (hb : RB.rel DSub.id b1 b2)
    (hβ : ∀ {m : Nat} (τ : DSub m k), CofSat τ β1 ↔ CofSat τ β2)
    (hOverlap1 : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ_ref → CofSat τ β1 →
      (HfiberPer (RT.res τ) (RB.res τ) (.fst (e_ref.dsubst τ)) (b1.dsubst τ)).rel DSub.id
        (h1.dsubst τ) (glueToFiber (α1.dsubst τ) (f1.dsubst τ) (B1.dsubst τ) (g1.dsubst τ)))
    (hgb1 : ∀ {m : Nat} (τ : DSub m k), CofSat τ β1 →
      RB.rel τ ((Tm.unglue α1 f1 B1 g1).dsubst τ) (b1.dsubst τ))
    (hgb2 : ∀ {m : Nat} (τ : DSub m k), CofSat τ β1 →
      RB.rel τ ((Tm.unglue α2 f2 B2 g2).dsubst τ) (b2.dsubst τ)) :
    (GluePer φ_ref e_ref RT RB).rel DSub.id
      (wglue α1 T1 f1 B1 h1 b1 β1 g1) (wglue α2 T2 f2 B2 h2 b2 β2 g2) := by
  have hBv := semTyAt_valid hB
  let tube1 : Tm (k + 1) 0 :=
    .split α1.dshift (.papp (Tm.snd h1).dshift (.var 0)) β1.dshift (Tm.unglue α1 f1 B1 g1).dshift
  let tube2 : Tm (k + 1) 0 :=
    .split α2.dshift (.papp (Tm.snd h2).dshift (.var 0)) β2.dshift (Tm.unglue α2 f2 B2 g2).dshift
  let base1 : Tm k 0 := .com B1.dshift .one .zero (.cor α1 β1) tube1 b1
  let base2 : Tm k 0 := .com B2.dshift .one .zero (.cor α2 β2) tube2 b2
  -- Helper: overlap between `papp (snd h1) r` and `unglue α1 f1 B1 g1` on `α1 ∧ β1`
  have hOvPath : ∀ {m : Nat} (τ : DSub m k) (r : Dim m),
      CofSat τ φ_ref → CofSat τ β1 →
      RB.rel τ (.papp (.snd (h1.dsubst τ)) r) ((Tm.unglue α1 f1 B1 g1).dsubst τ) := by
    intro m τ r hτα hτβ
    have hov := hOverlap1 τ hτα hτβ
    have hp := hov.2.1 DSub.id r
    simp only [CubPer.res_rel, dsubExt_shift, DSub.comp_id, DSub.id_comp, Tm.dsubst_id,
      glueToFiber] at hp
    have hSnd : RB.rel τ (.papp (.snd (.pair (g1.dsubst τ) (.plam ((Tm.unglue α1 f1 B1 g1).dsubst τ).dshift))) r)
        ((Tm.unglue α1 f1 B1 g1).dsubst τ) := by
      have huR : RB.rel τ ((Tm.unglue α1 f1 B1 g1).dsubst τ) ((Tm.unglue α1 f1 B1 g1).dsubst τ) :=
        hBv.refl_left (hgb1 τ hτβ)
      refine hBv.coh_exp_step_left huR (fun ρ => ?_)
      simp only [Tm.dsubst]
      have hs1 : Steps S (.papp (.snd (.pair ((g1.dsubst τ).dsubst ρ) (.plam (((Tm.unglue α1 f1 B1 g1).dsubst τ).dshift.dsubst (DSub.lift ρ))))) (r.subst ρ))
          (.papp (.plam (((Tm.unglue α1 f1 B1 g1).dsubst τ).dshift.dsubst (DSub.lift ρ))) (r.subst ρ)) :=
        Steps.single (Step.papp_step (Step.snd_pair _ _))
      have hs2 : Steps S (.papp (.plam (((Tm.unglue α1 f1 B1 g1).dsubst τ).dshift.dsubst (DSub.lift ρ))) (r.subst ρ))
          ((((Tm.unglue α1 f1 B1 g1).dsubst τ).dshift.dsubst (DSub.lift ρ)).dsubst1 (r.subst ρ)) :=
        Steps.single (Step.papp_plam _ _)
      have heq : ((((Tm.unglue α1 f1 B1 g1).dsubst τ).dshift.dsubst (DSub.lift ρ)).dsubst1 (r.subst ρ)) =
          ((Tm.unglue α1 f1 B1 g1).dsubst τ).dsubst ρ := by
        simp only [Tm.dsubst1, Tm.dshift, Tm.dsubst_comp, dsub_lift_comp_shift, DSub.comp_assoc,
          DSub.single_shift, DSub.id_comp]
      rw [heq] at hs2
      exact hs1.trans hs2
    exact hBv.trans hp hSnd
  -- Step 1: `base1 ~ base2` in `RB` via `hKanB DSub.shift`
  have hBase : RB.rel DSub.id base1 base2 := by
    have h0 := hKanB DSub.shift
      (semTyAt_dsubst DSub.shift (semTyAt_refl_left hB))
      (semTyAt_dsubst DSub.shift (semTyAt_refl_right hB))
      .one .zero (.cor α1 β1) (.cor α2 β2) tube1 tube2 b1 b2
      (fun τ => or_congr ((hφ1 τ).trans (hφ2 τ).symm) (hβ τ))
      (fun {m} τ hτ => by
        have hcov : CofSat DSub.id (.cor (α1.dshift.dsubst (DSub.lift τ)) (β1.dshift.dsubst (DSub.lift τ))) := by
          simp only [Cof.dshift, CofSat, cofSat_dsubst, DSub.id_comp, dsub_lift_comp_shift]
          rcases hτ with h1 | h2
          · exact Or.inl (cofSat_mono DSub.shift τ α1 h1)
          · exact Or.inr (cofSat_mono DSub.shift τ β1 h2)
        refine split_ok hBv
          (fun η => by
            simp only [Cof.dshift, cofSat_dsubst]
            rw [← DSub.comp_assoc η (DSub.lift τ) DSub.shift, dsub_lift_comp_shift]
            exact (hφ1 _).trans (hφ2 _).symm)
          (fun η => by
            simp only [Cof.dshift, cofSat_dsubst]
            rw [← DSub.comp_assoc η (DSub.lift τ) DSub.shift, dsub_lift_comp_shift]
            exact hβ _)
          hcov
          (fun {p} η hη => by
            simp only [Cof.dshift, cofSat_dsubst] at hη
            rw [← DSub.comp_assoc η (DSub.lift τ) DSub.shift, dsub_lift_comp_shift, DSub.comp_assoc] at hη
            have hηφ := (hφ1 _).mp hη
            have hhf := hh (DSub.comp (DSub.comp η DSub.shift) τ) hηφ
            have hp := hhf.2.1 DSub.id (η 0)
            simp only [CubPer.res_rel, dsubExt_shift, DSub.comp_id, DSub.id_comp, Tm.dsubst_id] at hp
            have hsub : DSub.comp η (DSub.comp (DSub.lift τ) DSub.shift) =
                DSub.comp (DSub.comp η DSub.shift) τ := by
              rw [dsub_lift_comp_shift, DSub.comp_assoc]
            rw [hsub]
            simpa only [Tm.dsubst, Tm.dshift, Tm.dsubst_comp, dsub_lift_comp_shift, DSub.comp_assoc,
              Dim.subst_var, DSub.lift, Fin.cases_zero] using hp)
          (fun {p} η hη => by
            simp only [Cof.dshift, cofSat_dsubst] at hη
            rw [← DSub.comp_assoc η (DSub.lift τ) DSub.shift, dsub_lift_comp_shift, DSub.comp_assoc] at hη
            have hsub : DSub.comp η (DSub.comp (DSub.lift τ) DSub.shift) =
                DSub.comp (DSub.comp η DSub.shift) τ := by
              rw [dsub_lift_comp_shift, DSub.comp_assoc]
            rw [hsub]
            have h1 := hgb1 (DSub.comp (DSub.comp η DSub.shift) τ) hη
            have h2 := hgb2 (DSub.comp (DSub.comp η DSub.shift) τ) hη
            have hbm := hBv.res (DSub.comp (DSub.comp η DSub.shift) τ) hb
            rw [DSub.comp_id] at hbm
            have h12 := hBv.trans h1 (hBv.trans hbm (hBv.sym h2))
            simpa only [Tm.dshift, Tm.dsubst_comp, dsub_lift_comp_shift, DSub.comp_assoc] using h12)
          (fun {p} η hη1 hη2 => by
            simp only [Cof.dshift, cofSat_dsubst] at hη1 hη2
            rw [← DSub.comp_assoc η (DSub.lift τ) DSub.shift, dsub_lift_comp_shift, DSub.comp_assoc] at hη1 hη2
            have hsub : DSub.comp η (DSub.comp (DSub.lift τ) DSub.shift) =
                DSub.comp (DSub.comp η DSub.shift) τ := by
              rw [dsub_lift_comp_shift, DSub.comp_assoc]
            rw [hsub]
            have hov := hOvPath (DSub.comp (DSub.comp η DSub.shift) τ) (η 0) ((hφ1 _).mp hη1) hη2
            simpa only [Tm.dsubst, Tm.dshift, Tm.dsubst_comp, Cof.dsubst_comp, Ty.dsubst_comp,
              dsub_lift_comp_shift, DSub.comp_assoc, Dim.subst_var, DSub.lift, Fin.cases_zero] using hov))
      (by simpa only [DSub.single_shift] using hb)
      (fun {m} τ hτ => by
        have hsub : DSub.comp τ (DSub.comp (DSub.single .one) DSub.shift) = τ := by
          rw [DSub.single_shift, DSub.comp_id]
        rw [hsub]
        have hTube1 : (tube1.dsubst1 .one).dsubst τ =
            .split (α1.dsubst τ) (.papp (.snd (h1.dsubst τ)) .one)
              (β1.dsubst τ) ((Tm.unglue α1 f1 B1 g1).dsubst τ) := by
          simp only [tube1, Tm.dsubst1, Tm.dsubst, Cof.dshift, Cof.dsubst_comp, Tm.dshift,
            Tm.dsubst_comp, Ty.dsubst_comp, DSub.single_shift, Cof.dsubst_id, Tm.dsubst_id,
            Ty.dsubst_id, Dim.subst_var, DSub.single, Fin.cases_zero, Dim.subst_one]
        rw [hTube1]
        rcases hτ with hα | hβτ
        · have hhf := hh τ ((hφ1 τ).mp hα)
          have hp1 := hhf.2.2.2
          simp only [CubPer.res_rel, dsubExt_shift, DSub.comp_id, DSub.id_comp, Tm.dsubst_id] at hp1
          have hSp := split_l_eq hBv (φ1 := α1.dsubst τ) (ψ1 := β1.dsubst τ)
            (u1 := (Tm.unglue α1 f1 B1 g1).dsubst τ)
            ((cofSat_dsubst DSub.id τ α1).mpr (by rwa [DSub.id_comp])) (hBv.refl_left hp1)
          exact hBv.trans hSp hp1
        · have hgb := hgb1 τ hβτ
          have hSp := split_r_eq hBv (φ1 := α1.dsubst τ) (ψ1 := β1.dsubst τ)
            (t1 := .papp (.snd (h1.dsubst τ)) .one)
            ((cofSat_dsubst DSub.id τ β1).mpr (by rwa [DSub.id_comp])) (hBv.refl_left hgb)
            (fun η hηα => by
              rw [cofSat_dsubst] at hηα
              have hov := hOvPath (DSub.comp η τ) .one ((hφ1 _).mp hηα) (cofSat_mono η τ β1 hβτ)
              simpa only [Tm.dsubst, Tm.dsubst_comp, Cof.dsubst_comp, Ty.dsubst_comp, Dim.subst_one] using hov)
          exact hBv.trans hSp hgb)
    simpa only [DSub.single_shift] using h0
  -- Step 2: coherence `e_ref.1 (fst h1) ~ base1` and `e_ref.1 (fst h2) ~ base2` on `φ_ref`
  have hCoh1 : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ_ref →
      RB.rel τ (.app (.fst (e_ref.dsubst τ)) ((Tm.fst h1).dsubst τ)) (base1.dsubst τ) := by
    intro m τ hτ
    have hhf := hh τ hτ
    have hp0 := hhf.2.2.1
    simp only [CubPer.res_rel, dsubExt_shift, DSub.comp_id, DSub.id_comp, Tm.dsubst_id] at hp0
    have hTube0 : (tube1.dsubst (DSub.lift τ)).dsubst1 .zero =
        .split (α1.dsubst τ) (.papp (.snd (h1.dsubst τ)) .zero)
          (β1.dsubst τ) ((Tm.unglue α1 f1 B1 g1).dsubst τ) := by
      simp only [tube1, Tm.dsubst1, Tm.dsubst, Cof.dshift, Cof.dsubst_comp, Tm.dshift,
        Tm.dsubst_comp, Ty.dsubst_comp, dsub_lift_comp_shift, DSub.comp_assoc, DSub.single_shift,
        DSub.id_comp, Dim.subst_var, DSub.lift, DSub.single, Fin.cases_zero]
    have hSp : RB.rel τ ((tube1.dsubst (DSub.lift τ)).dsubst1 .zero) (.papp (.snd (h1.dsubst τ)) .zero) := by
      rw [hTube0]
      exact split_l_eq hBv ((cofSat_dsubst DSub.id τ α1).mpr (by rw [DSub.id_comp]; exact (hφ1 τ).mpr hτ))
        (hBv.refl_left hp0)
    have hCom : RB.rel τ (base1.dsubst τ) ((tube1.dsubst (DSub.lift τ)).dsubst1 .zero) := by
      have h0 := com_face_eq (hBv.res_valid (DSub.comp (DSub.lift τ) DSub.shift))
        (A := B1.dshift.dsubst (DSub.lift τ)) (r := .one) (r' := .zero)
        (φ := (Cof.cor α1 β1).dsubst τ) (t := tube1.dsubst (DSub.lift τ)) (b := b1.dsubst τ)
        (Or.inl ((cofSat_dsubst DSub.id τ α1).mpr (by rw [DSub.id_comp]; exact (hφ1 τ).mpr hτ)))
        (by
          show RB.rel (DSub.comp (DSub.single .zero) (DSub.comp (DSub.lift τ) DSub.shift)) _ _
          rw [dsub_lift_comp_shift, DSub.comp_assoc, DSub.single_shift, DSub.id_comp]
          exact hBv.refl_left hSp)
        (fun _ h10 => by cases h10)
      simpa only [base1, Tm.dsubst, Dim.subst_one, Dim.subst_zero, CubPer.res_rel,
        dsub_lift_comp_shift, DSub.comp_assoc, DSub.single_shift, DSub.id_comp] using h0
    exact hBv.trans (hBv.sym hp0) (hBv.trans (hBv.sym hSp) (hBv.sym hCom))
  have hCoh2 : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ_ref →
      RB.rel τ (.app (.fst (e_ref.dsubst τ)) ((Tm.fst h2).dsubst τ)) (base2.dsubst τ) := by
    intro m τ hτ
    have hhf := hh τ hτ
    have hEv := perValid_equiv (hTv hτ) (hBv.res_valid τ)
    have heRef := hEv.refl_right (he1 τ hτ)
    have hFst : RB.rel τ (.app (.fst (e_ref.dsubst τ)) ((Tm.fst h1).dsubst τ))
        (.app (.fst (e_ref.dsubst τ)) ((Tm.fst h2).dsubst τ)) := by
      have h0 := heRef.1 DSub.id _ _ hhf.1
      simpa only [CubPer.res_rel, DSub.id_comp, Tm.dsubst_id, Tm.dsubst] using h0
    have hB12 : RB.rel τ (base1.dsubst τ) (base2.dsubst τ) := by
      simpa only [DSub.comp_id] using hBv.res τ hBase
    exact hBv.trans (hBv.sym hFst) (hBv.trans (hCoh1 τ hτ) hB12)
  -- Step 3: assemble via `glueTm_ok`
  refine glueTm_ok hTv hBv
    (fun τ => by rw [DSub.comp_id]; exact hφ1 τ)
    (fun τ => by rw [DSub.comp_id]; exact hφ2 τ)
    (fun τ hτ => by
      rw [DSub.comp_id] at hτ ⊢
      have h0 := (hh τ hτ).1
      simpa only [CubPer.res_rel, DSub.id_comp, Tm.dsubst] using h0)
    hBase
    (fun τ hτ => by rw [DSub.comp_id] at hτ ⊢; exact hCoh1 τ hτ)
    (fun τ hτ => by rw [DSub.comp_id] at hτ ⊢; exact hCoh2 τ hτ)

/-- Boundary equation for `wglue`: when `CofSat DSub.id β1`, `wglue α1 T1 f1 B1 h1 b1 β1 g1 ~ g1`. -/
theorem wglue_face_β_eq {S : Sig} {k : Nat} {φ_ref : Cof k} {e_ref : Tm k 0} {RT RB : CubPer k}
    (hTv : ∀ {m : Nat} {τ : DSub m k}, CofSat τ φ_ref → PerValid S (RT.res τ))
    (hBv : PerValid S RB)
    {α1 β1 : Cof k} {T1 B1 : Ty k 0} {f1 h1 b1 g1 : Tm k 0}
    (hβ : CofSat DSub.id β1)
    (hφ1 : ∀ {m : Nat} (τ : DSub m k), CofSat τ α1 ↔ CofSat τ φ_ref)
    (he1 : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ_ref →
      (EquivPer (RT.res τ) (RB.res τ)).rel DSub.id (f1.dsubst τ) (e_ref.dsubst τ))
    (hg : (GluePer φ_ref e_ref RT RB).rel DSub.id g1 g1)
    (hOverlap1 : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ_ref →
      (HfiberPer (RT.res τ) (RB.res τ) (.fst (e_ref.dsubst τ)) (b1.dsubst τ)).rel DSub.id
        (h1.dsubst τ) (glueToFiber (α1.dsubst τ) (f1.dsubst τ) (B1.dsubst τ) (g1.dsubst τ)))
    (hgb1 : ∀ {m : Nat} (τ : DSub m k),
      RB.rel τ ((Tm.unglue α1 f1 B1 g1).dsubst τ) (b1.dsubst τ)) :
    (GluePer φ_ref e_ref RT RB).rel DSub.id (wglue α1 T1 f1 B1 h1 b1 β1 g1) g1 := by
  let tube1 : Tm (k + 1) 0 :=
    .split α1.dshift (.papp (Tm.snd h1).dshift (.var 0)) β1.dshift (Tm.unglue α1 f1 B1 g1).dshift
  let base1 : Tm k 0 := .com B1.dshift .one .zero (.cor α1 β1) tube1 b1
  have hOvPath : ∀ {m : Nat} (τ : DSub m k) (r : Dim m), CofSat τ φ_ref →
      RB.rel τ (.papp (.snd (h1.dsubst τ)) r) ((Tm.unglue α1 f1 B1 g1).dsubst τ) := by
    intro m τ r hτα
    have hov := hOverlap1 τ hτα
    have hp := hov.2.1 DSub.id r
    simp only [CubPer.res_rel, dsubExt_shift, DSub.comp_id, DSub.id_comp, Tm.dsubst_id,
      glueToFiber] at hp
    have huR : RB.rel τ ((Tm.unglue α1 f1 B1 g1).dsubst τ) ((Tm.unglue α1 f1 B1 g1).dsubst τ) :=
      hBv.refl_left (hgb1 τ)
    have hSnd : RB.rel τ (.papp (.snd (.pair (g1.dsubst τ) (.plam ((Tm.unglue α1 f1 B1 g1).dsubst τ).dshift))) r)
        ((Tm.unglue α1 f1 B1 g1).dsubst τ) := by
      refine hBv.coh_exp_step_left huR (fun ρ => ?_)
      simp only [Tm.dsubst]
      have hs1 : Steps S (.papp (.snd (.pair ((g1.dsubst τ).dsubst ρ) (.plam (((Tm.unglue α1 f1 B1 g1).dsubst τ).dshift.dsubst (DSub.lift ρ))))) (r.subst ρ))
          (.papp (.plam (((Tm.unglue α1 f1 B1 g1).dsubst τ).dshift.dsubst (DSub.lift ρ))) (r.subst ρ)) :=
        Steps.single (Step.papp_step (Step.snd_pair _ _))
      have hs2 : Steps S (.papp (.plam (((Tm.unglue α1 f1 B1 g1).dsubst τ).dshift.dsubst (DSub.lift ρ))) (r.subst ρ))
          ((((Tm.unglue α1 f1 B1 g1).dsubst τ).dshift.dsubst (DSub.lift ρ)).dsubst1 (r.subst ρ)) :=
        Steps.single (Step.papp_plam _ _)
      have heq : ((((Tm.unglue α1 f1 B1 g1).dsubst τ).dshift.dsubst (DSub.lift ρ)).dsubst1 (r.subst ρ)) =
          ((Tm.unglue α1 f1 B1 g1).dsubst τ).dsubst ρ := by
        simp only [Tm.dsubst1, Tm.dshift, Tm.dsubst_comp, dsub_lift_comp_shift, DSub.comp_assoc,
          DSub.single_shift, DSub.id_comp]
      rw [heq] at hs2
      exact hs1.trans hs2
    exact hBv.trans hp hSnd
  have hFstG : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ_ref →
      RT.rel τ ((Tm.fst h1).dsubst τ) (g1.dsubst τ) := by
    intro m τ hτ
    have hov := (hOverlap1 τ hτ).1
    have hT := hTv hτ
    have hgR : (RT.res τ).rel DSub.id (g1.dsubst τ) (g1.dsubst τ) := by
      have h0 := (perValid_glue (fun h => hTv h) hBv (fun h => (perValid_equiv (hTv h) (hBv.res_valid _)).refl_right (he1 _ h))).res τ hg
      simp only [GluePer, DSub.comp_id, hτ, ↓reduceIte] at h0
      simpa only [CubPer.res_rel, DSub.id_comp] using h0
    have hFstPair : (RT.res τ).rel DSub.id
        (.fst (glueToFiber (α1.dsubst τ) (f1.dsubst τ) (B1.dsubst τ) (g1.dsubst τ))) (g1.dsubst τ) :=
      hT.coh_exp_step_left hgR (fun _ => Steps.single (Step.fst_pair _ _))
    simpa only [CubPer.res_rel, DSub.id_comp, Tm.dsubst] using hT.trans hov hFstPair
  have hBaseEq : ∀ {m : Nat} (σ : DSub m k),
      RB.rel σ (base1.dsubst σ) ((Tm.unglue α1 f1 B1 g1).dsubst σ) := by
    intro m σ
    have hβσ : CofSat DSub.id (β1.dsubst σ) :=
      (cofSat_dsubst DSub.id σ β1).mpr (by rw [DSub.id_comp]; exact cofSat_id_mono σ hβ)
    have hTube0 : (tube1.dsubst (DSub.lift σ)).dsubst1 .zero =
        .split (α1.dsubst σ) (.papp (.snd (h1.dsubst σ)) .zero)
          (β1.dsubst σ) ((Tm.unglue α1 f1 B1 g1).dsubst σ) := by
      simp only [tube1, Tm.dsubst1, Tm.dsubst, Cof.dshift, Cof.dsubst_comp, Tm.dshift,
        Tm.dsubst_comp, Ty.dsubst_comp, dsub_lift_comp_shift, DSub.comp_assoc, DSub.single_shift,
        DSub.id_comp, Dim.subst_var, DSub.lift, DSub.single, Fin.cases_zero]
    have hSp : RB.rel σ ((tube1.dsubst (DSub.lift σ)).dsubst1 .zero) ((Tm.unglue α1 f1 B1 g1).dsubst σ) := by
      rw [hTube0]
      exact split_r_eq hBv hβσ (hBv.refl_left (hgb1 σ)) (fun η hηα => by
        rw [cofSat_dsubst] at hηα
        have hov := hOvPath (DSub.comp η σ) .zero ((hφ1 _).mp hηα)
        simpa only [Tm.dsubst, Tm.dsubst_comp, Cof.dsubst_comp, Ty.dsubst_comp, Dim.subst_zero] using hov)
    have hCom : RB.rel σ (base1.dsubst σ) ((tube1.dsubst (DSub.lift σ)).dsubst1 .zero) := by
      have h0 := com_face_eq (hBv.res_valid (DSub.comp (DSub.lift σ) DSub.shift))
        (A := B1.dshift.dsubst (DSub.lift σ)) (r := .one) (r' := .zero)
        (φ := (Cof.cor α1 β1).dsubst σ) (t := tube1.dsubst (DSub.lift σ)) (b := b1.dsubst σ)
        (Or.inr hβσ)
        (by
          show RB.rel (DSub.comp (DSub.single .zero) (DSub.comp (DSub.lift σ) DSub.shift)) _ _
          rw [dsub_lift_comp_shift, DSub.comp_assoc, DSub.single_shift, DSub.id_comp]
          exact hBv.refl_left hSp)
        (fun _ h10 => by cases h10)
      simpa only [base1, Tm.dsubst, Dim.subst_one, Dim.subst_zero, CubPer.res_rel,
        dsub_lift_comp_shift, DSub.comp_assoc, DSub.single_shift, DSub.id_comp] using h0
    exact hBv.trans hCom hSp
  refine gluePer_ext (fun {m} τ hτ => ?_) (fun {m} σ hσ φa φb ea eb Ba Bb hφa hφb hea heb => ?_)
  · rw [DSub.comp_id] at hτ ⊢
    have hT := hTv hτ
    have hfg0 : (RT.res τ).rel DSub.id ((Tm.fst h1).dsubst τ) (g1.dsubst τ) := by
      simpa only [CubPer.res_rel, DSub.id_comp] using hFstG τ hτ
    have hFace : (RT.res τ).rel DSub.id ((wglue α1 T1 f1 B1 h1 b1 β1 g1).dsubst τ) ((Tm.fst h1).dsubst τ) :=
      glueTm_face_eq hT
        ((cofSat_dsubst DSub.id τ α1).mpr (by rw [DSub.id_comp]; exact (hφ1 τ).mpr hτ))
        (hT.refl_left hfg0)
    simpa only [CubPer.res_rel, DSub.id_comp] using hT.trans hFace hfg0
  · rw [DSub.comp_id] at hσ ⊢
    have hUbeta : RB.rel σ (.unglue φa ea Ba ((wglue α1 T1 f1 B1 h1 b1 β1 g1).dsubst σ)) (base1.dsubst σ) := by
      refine unglue_beta_eq
        (fun hτ => by rw [DSub.comp_id] at hφa; exact hTv ((hφa _).mp hτ)) hBv
        (fun τ => (hφa τ).trans (by rw [DSub.comp_id, cofSat_dsubst]; exact (hφ1 (DSub.comp τ σ)).symm))
        (fun τ hτ => by
          have hτ0 : CofSat (DSub.comp τ σ) φ_ref := by
            have h0 := (hφa τ).mp hτ; rwa [DSub.comp_id] at h0
          have hT := hTv hτ0
          rw [Tm.dsubst_comp]
          have h0 : (RT.res (DSub.comp τ σ)).rel DSub.id ((Tm.fst h1).dsubst (DSub.comp τ σ)) (g1.dsubst (DSub.comp τ σ)) := by
            simpa only [CubPer.res_rel, DSub.id_comp] using hFstG (DSub.comp τ σ) hτ0
          simpa only [CubPer.res_rel, DSub.id_comp] using hT.refl_left h0)
        (fun τ hτ => by
          have hτ0 : CofSat (DSub.comp τ σ) φ_ref := by
            have h0 := (hφa τ).mp hτ; rwa [DSub.comp_id] at h0
          have hEv := perValid_equiv (hTv hτ0) (hBv.res_valid (DSub.comp τ σ))
          have h0 := hea τ (by rwa [DSub.comp_id])
          rw [DSub.comp_id] at h0
          exact hEv.refl_left h0)
        (hBv.refl_left (hBaseEq σ))
        (fun τ hτ => by
          have hτ0 : CofSat (DSub.comp τ σ) φ_ref := by
            have h0 := (hφa τ).mp hτ; rwa [DSub.comp_id] at h0
          have hEv := perValid_equiv (hTv hτ0) (hBv.res_valid (DSub.comp τ σ))
          have hea0 := hea τ (by rwa [DSub.comp_id]); rw [DSub.comp_id] at hea0
          have he10 := he1 (DSub.comp τ σ) hτ0
          have heae1 := hEv.trans hea0 (hEv.sym he10)
          have hfg : (RT.res (DSub.comp τ σ)).rel DSub.id
              (((Tm.fst h1).dsubst σ).dsubst τ) (g1.dsubst (DSub.comp τ σ)) := by
            rw [Tm.dsubst_comp]
            simpa only [CubPer.res_rel, DSub.id_comp] using hFstG (DSub.comp τ σ) hτ0
          have hApp : RB.rel (DSub.comp τ σ)
              (.app (.fst (ea.dsubst τ)) (((Tm.fst h1).dsubst σ).dsubst τ))
              (.app (.fst (f1.dsubst (DSub.comp τ σ))) (g1.dsubst (DSub.comp τ σ))) := by
            have h0 := heae1.1 DSub.id _ _ hfg
            simpa only [CubPer.res_rel, DSub.id_comp, Tm.dsubst_id] using h0
          have hUface : RB.rel (DSub.comp τ σ)
              ((Tm.unglue α1 f1 B1 g1).dsubst (DSub.comp τ σ))
              (.app (.fst (f1.dsubst (DSub.comp τ σ))) (g1.dsubst (DSub.comp τ σ))) :=
            unglue_face_eq hBv
              ((cofSat_dsubst DSub.id (DSub.comp τ σ) α1).mpr (by rw [DSub.id_comp]; exact (hφ1 _).mpr hτ0))
              (hBv.refl_right hApp)
          have hBE := hBaseEq (DSub.comp τ σ)
          rw [← Tm.dsubst_comp τ σ base1] at hBE
          exact hBv.trans hApp (hBv.trans (hBv.sym hUface) (hBv.sym hBE)))
    have hUG : RB.rel σ ((Tm.unglue α1 f1 B1 g1).dsubst σ) (.unglue φb eb Bb (g1.dsubst σ)) := by
      have hgσ := (perValid_glue (fun h => hTv h) hBv
        (fun h => (perValid_equiv (hTv h) (hBv.res_valid _)).refl_right (he1 _ h))).res σ hg
      rw [DSub.comp_id] at hgσ
      exact unglue_ok hTv hBv
        (fun τ => by rw [cofSat_dsubst]; exact hφ1 (DSub.comp τ σ))
        (fun τ => by simpa only [DSub.comp_id] using hφb τ)
        (fun τ hτ => by rw [Tm.dsubst_comp]; exact he1 (DSub.comp τ σ) hτ)
        (fun τ hτ => by have h0 := heb τ (by rwa [DSub.comp_id]); rwa [DSub.comp_id] at h0)
        hgσ
    exact hBv.trans hUbeta (hBv.trans (hBaseEq σ) hUG)

/-- `HfiberPer` depends only on the equivalence class of `fn`. -/
theorem hfiberPer_eq_fn {S : Sig} {k : Nat} {RT RB : CubPer k}
    (hTv : PerValid S RT) (hBv : PerValid S RB)
    {fn1 fn2 b : Tm k 0}
    (hfn : (PiPer RT ⟨fun {_} ψ _ t1 t2 => RB.rel ψ t1 t2⟩).rel DSub.id fn1 fn2) :
    HfiberPer RT RB fn1 b = HfiberPer RT RB fn2 b := by
  apply CubPer.eq_of_iff
  intro m ψ p1 p2
  simp only [HfiberPer, SigmaPer]
  constructor <;> rintro ⟨hx, hs⟩
  · have hxr := hTv.refl_left hx
    have happ : RB.rel ψ (.app (fn1.dsubst ψ) (.fst p1)) (.app (fn2.dsubst ψ) (.fst p1)) := by
      have h0 := hfn ψ (.fst p1) (.fst p1) (by rwa [DSub.comp_id])
      rwa [DSub.comp_id] at h0
    have hpeq := pathPPer_eq_left (a1 := b.dsubst ψ) ((hBv.res_valid ψ).res_valid DSub.shift)
      (by simpa only [CubPer.res_rel, DSub.single_shift, DSub.id_comp] using happ)
    exact ⟨hx, by rw [← hpeq]; exact hs⟩
  · have hxr := hTv.refl_left hx
    have happ : RB.rel ψ (.app (fn1.dsubst ψ) (.fst p1)) (.app (fn2.dsubst ψ) (.fst p1)) := by
      have h0 := hfn ψ (.fst p1) (.fst p1) (by rwa [DSub.comp_id])
      rwa [DSub.comp_id] at h0
    have hpeq := pathPPer_eq_left (a1 := b.dsubst ψ) ((hBv.res_valid ψ).res_valid DSub.shift)
      (by simpa only [CubPer.res_rel, DSub.single_shift, DSub.id_comp] using happ)
    exact ⟨hx, by rw [hpeq]; exact hs⟩

/-- Helper: `unglue` respects `dsubst1` into `α[r]`, `f[r]`, `B[r]`. -/
private theorem unglue_dsubst1 {k : Nat} (α : Cof (k + 1)) (f t : Tm (k + 1) 0) (B : Ty (k + 1) 0) (r : Dim k) :
    (Tm.unglue α f B t).dsubst1 r = .unglue (α.dsubst1 r) (f.dsubst1 r) (B.dsubst1 r) (t.dsubst1 r) := rfl

/-- Semantic `icomGlue`: intermediate `Glue` composition + boundary equation on `c ∨ (r = r')`. -/
theorem icomGlue_ok_and_face {S : Sig} {l k : Nat}
    {φ_ref : Cof (k + 1)} {e_ref : Tm (k + 1) 0} {RT RB : CubPer (k + 1)}
    {α1 α2 : Cof (k + 1)} {T1 T2 B1 B2 : Ty (k + 1) 0} {f1 f2 : Tm (k + 1) 0}
    (hG : ∀ {m : Nat} (ψ : DSub m (k + 1)), CofSat ψ φ_ref →
      SemTyAt S l (T1.dsubst ψ) (T2.dsubst ψ) (RT.res ψ))
    (hKanG : ∀ {m : Nat} (ψ : DSub m (k + 1)), CofSat ψ φ_ref →
      KanTy S l (T1.dsubst ψ) (T2.dsubst ψ) (RT.res ψ))
    (hB : SemTyAt S l B1 B2 RB) (hKanB : KanTy S l B1 B2 RB)
    (hα1 : ∀ {m : Nat} (ψ : DSub m (k + 1)), CofSat ψ α1 ↔ CofSat ψ φ_ref)
    (hα2 : ∀ {m : Nat} (ψ : DSub m (k + 1)), CofSat ψ α2 ↔ CofSat ψ φ_ref)
    (he1 : ∀ {m : Nat} (ψ : DSub m (k + 1)), CofSat ψ φ_ref →
      (EquivPer (RT.res ψ) (RB.res ψ)).rel DSub.id (f1.dsubst ψ) (e_ref.dsubst ψ))
    (he2 : ∀ {m : Nat} (ψ : DSub m (k + 1)), CofSat ψ φ_ref →
      (EquivPer (RT.res ψ) (RB.res ψ)).rel DSub.id (f2.dsubst ψ) (e_ref.dsubst ψ))
    {r r' : Dim k} {c1 c2 : Cof k} {t1 t2 : Tm (k + 1) 0} {b1 b2 : Tm k 0}
    (hc : ∀ {m : Nat} (τ : DSub m k), CofSat τ c1 ↔ CofSat τ c2)
    (ht : ∀ {m : Nat} (τ : DSub m k), CofSat τ c1 →
      (GluePer φ_ref e_ref RT RB).rel (DSub.lift τ) (t1.dsubst (DSub.lift τ)) (t2.dsubst (DSub.lift τ)))
    (hb : (GluePer φ_ref e_ref RT RB).rel (DSub.single r) b1 b2)
    (hbd : ∀ {m : Nat} (τ : DSub m k), CofSat τ c1 →
      (GluePer φ_ref e_ref RT RB).rel (DSub.comp τ (DSub.single r)) ((t1.dsubst1 r).dsubst τ) (b1.dsubst τ)) :
    (GluePer φ_ref e_ref RT RB).rel (DSub.single r')
      (icomGlue α1 T1 f1 B1 r r' c1 t1 b1) (icomGlue α2 T2 f2 B2 r r' c2 t2 b2) ∧
    (CofSat DSub.id (.cor c1 (.ceq r r')) →
      (GluePer φ_ref e_ref RT RB).rel (DSub.single r')
        (icomGlue α1 T1 f1 B1 r r' c1 t1 b1) (.split c1 (t1.dsubst1 r') (.ceq r r') b1)) := by
  have hBv := semTyAt_valid hB
  have hTv : ∀ {m : Nat} {ψ : DSub m (k + 1)}, CofSat ψ φ_ref → PerValid S (RT.res ψ) :=
    fun h => semTyAt_valid (hG _ h)
  have heRef : ∀ {m : Nat} {ψ : DSub m (k + 1)}, CofSat ψ φ_ref →
      (EquivPer (RT.res ψ) (RB.res ψ)).rel DSub.id (e_ref.dsubst ψ) (e_ref.dsubst ψ) :=
    fun h => (perValid_equiv (hTv h) (hBv.res_valid _)).refl_right (he1 _ h)
  have hGv := perValid_glue hTv hBv heRef
  let α1' := α1.dsubst1 r'; let α2' := α2.dsubst1 r'
  let T1' := T1.dsubst1 r'; let T2' := T2.dsubst1 r'
  let f1' := f1.dsubst1 r'; let f2' := f2.dsubst1 r'
  let B1' := B1.dsubst1 r'; let B2' := B2.dsubst1 r'
  let b1' := Tm.com B1 r r' c1 (.unglue α1 f1 B1 t1) (.unglue (α1.dsubst1 r) (f1.dsubst1 r) (B1.dsubst1 r) b1)
  let b2' := Tm.com B2 r r' c2 (.unglue α2 f2 B2 t2) (.unglue (α2.dsubst1 r) (f2.dsubst1 r) (B2.dsubst1 r) b2)
  let δ1 := Cof.cor c1 (.ceq r r')
  let δ2 := Cof.cor c2 (.ceq r r')
  let g1 := Tm.split c1 (t1.dsubst1 r') (.ceq r r') b1
  let g2 := Tm.split c2 (t2.dsubst1 r') (.ceq r r') b2
  let Afib1 := hfiber T1' B1' (.fst f1') b1'
  let Afib2 := hfiber T2' B2' (.fst f2') b2'
  let h1 := contrExtend Afib1 (.app (.snd f1') b1') δ1 (glueToFiber α1' f1' B1' g1)
  let h2 := contrExtend Afib2 (.app (.snd f2') b2') δ2 (glueToFiber α2' f2' B2' g2)
  -- Step 1: `b1' ~ b2'` in `RB` at `DSub.single r'`
  have hTubeU : ∀ {m : Nat} (τ : DSub m k), CofSat τ c1 →
      RB.rel (DSub.lift τ) ((Tm.unglue α1 f1 B1 t1).dsubst (DSub.lift τ))
        ((Tm.unglue α2 f2 B2 t2).dsubst (DSub.lift τ)) := by
    intro m τ hτ
    exact unglue_ok hTv hBv
      (fun ρ => by rw [cofSat_dsubst]; exact hα1 _)
      (fun ρ => by rw [cofSat_dsubst]; exact hα2 _)
      (fun ρ hρ => by rw [Tm.dsubst_comp]; exact he1 _ hρ)
      (fun ρ hρ => by rw [Tm.dsubst_comp]; exact he2 _ hρ)
      (ht τ hτ)
  have hCapU : RB.rel (DSub.single r)
      (.unglue (α1.dsubst1 r) (f1.dsubst1 r) (B1.dsubst1 r) b1)
      (.unglue (α2.dsubst1 r) (f2.dsubst1 r) (B2.dsubst1 r) b2) :=
    unglue_ok hTv hBv
      (fun ρ => by rw [Cof.dsubst1, cofSat_dsubst]; exact hα1 _)
      (fun ρ => by rw [Cof.dsubst1, cofSat_dsubst]; exact hα2 _)
      (fun ρ hρ => by rw [Tm.dsubst1, Tm.dsubst_comp]; exact he1 _ hρ)
      (fun ρ hρ => by rw [Tm.dsubst1, Tm.dsubst_comp]; exact he2 _ hρ)
      hb
  have hBdU : ∀ {m : Nat} (τ : DSub m k), CofSat τ c1 →
      RB.rel (DSub.comp τ (DSub.single r))
        (((Tm.unglue α1 f1 B1 t1).dsubst1 r).dsubst τ)
        ((Tm.unglue (α1.dsubst1 r) (f1.dsubst1 r) (B1.dsubst1 r) b1).dsubst τ) := by
    intro m τ hτ
    exact unglue_ok hTv hBv
      (fun ρ => by simp only [cofSat_dsubst, DSub.comp_assoc]; exact hα1 _)
      (fun ρ => by simp only [Cof.dsubst1, cofSat_dsubst, DSub.comp_assoc]; exact hα1 _)
      (fun ρ hρ => by
        simp only [Tm.dsubst_comp, DSub.comp_assoc]
        exact he1 _ (by rwa [DSub.comp_assoc] at hρ))
      (fun ρ hρ => by
        simp only [Tm.dsubst1, Tm.dsubst_comp, DSub.comp_assoc]
        exact he1 _ (by rwa [DSub.comp_assoc] at hρ))
      (hbd τ hτ)
  have hb' : RB.rel (DSub.single r') b1' b2' :=
    KanTy.at_id hKanB (semTyAt_refl_left hB) (semTyAt_refl_right hB) r r' c1 c2
      (.unglue α1 f1 B1 t1) (.unglue α2 f2 B2 t2)
      (.unglue (α1.dsubst1 r) (f1.dsubst1 r) (B1.dsubst1 r) b1)
      (.unglue (α2.dsubst1 r) (f2.dsubst1 r) (B2.dsubst1 r) b2)
      hc hTubeU hCapU hBdU
  -- Step 2: `δ1 ↔ δ2`, `g1 ~ g2` on `δ1`, and `unglue α' f' B' g ~ b'` on `δ1`
  have hδ : ∀ {m : Nat} (τ : DSub m k), CofSat τ δ1 ↔ CofSat τ δ2 :=
    fun τ => or_congr (hc τ) Iff.rfl
  have hg_ok : ∀ {m : Nat} (τ : DSub m k), CofSat τ δ1 →
      (GluePer φ_ref e_ref RT RB).rel (DSub.comp τ (DSub.single r')) (g1.dsubst τ) (g2.dsubst τ) := by
    intro m τ hτ
    have hcov : CofSat DSub.id (.cor (c1.dsubst τ) ((Cof.ceq r r').dsubst τ)) := by
      rcases hτ with h1 | h2
      · exact Or.inl ((cofSat_dsubst DSub.id τ c1).mpr (by rwa [DSub.id_comp]))
      · exact Or.inr ((cofSat_dsubst DSub.id τ (.ceq r r')).mpr (by rwa [DSub.id_comp]))
    refine split_ok hGv
      (fun η => by rw [cofSat_dsubst, cofSat_dsubst]; exact hc _)
      (fun _ => Iff.rfl) hcov
      (fun η hη => by
        rw [cofSat_dsubst] at hη
        have h0 := hGv.res (DSub.single (r'.subst (DSub.comp η τ))) (ht (DSub.comp η τ) hη)
        rw [dsub_single_comp_lift, ← Tm.dsubst1, ← Tm.dsubst1,
          ← Tm.dsubst1_dsubst, ← Tm.dsubst1_dsubst] at h0
        simpa only [Tm.dsubst_comp, DSub.comp_assoc] using h0)
      (fun η hη => by
        rw [cofSat_dsubst] at hη
        have hrr : r.subst (DSub.comp η τ) = r'.subst (DSub.comp η τ) := hη
        have h0 := hGv.res (DSub.comp η τ) hb
        rw [dsub_comp_single, hrr, ← dsub_comp_single] at h0
        simpa only [Tm.dsubst_comp, DSub.comp_assoc] using h0)
      (fun η hη1 hη2 => by
        rw [cofSat_dsubst] at hη1 hη2
        have hrr : r.subst (DSub.comp η τ) = r'.subst (DSub.comp η τ) := hη2
        have h0 := hbd (DSub.comp η τ) hη1
        rw [dsub_comp_single, hrr, ← dsub_comp_single] at h0
        have heq : (t1.dsubst1 r).dsubst (DSub.comp η τ) = (t1.dsubst1 r').dsubst (DSub.comp η τ) := by
          rw [Tm.dsubst1_dsubst, Tm.dsubst1_dsubst, hrr]
        rw [heq] at h0
        simpa only [Tm.dsubst_comp, DSub.comp_assoc] using h0)
  have hgb1 : ∀ {m : Nat} (τ : DSub m k), CofSat τ δ1 →
      RB.rel (DSub.comp τ (DSub.single r')) ((Tm.unglue α1' f1' B1' g1).dsubst τ) (b1'.dsubst τ) := by
    intro m τ hτ
    have hg1r := hGv.refl_left (hg_ok τ hτ)
    rcases hτ with hcτ | hrrτ
    · have ht1r : (GluePer φ_ref e_ref RT RB).rel (DSub.comp τ (DSub.single r'))
          ((t1.dsubst1 r').dsubst τ) ((t1.dsubst1 r').dsubst τ) := by
        have h0 := hGv.res (DSub.single (r'.subst τ)) (ht τ hcτ)
        rw [dsub_single_comp_lift, ← Tm.dsubst1, ← Tm.dsubst1_dsubst] at h0
        exact hGv.refl_left h0
      have hSp : (GluePer φ_ref e_ref RT RB).rel (DSub.comp τ (DSub.single r'))
          (g1.dsubst τ) ((t1.dsubst1 r').dsubst τ) :=
        split_l_eq hGv ((cofSat_dsubst DSub.id τ c1).mpr (by rwa [DSub.id_comp])) ht1r
      have hUg : RB.rel (DSub.comp τ (DSub.single r'))
          ((Tm.unglue α1' f1' B1' g1).dsubst τ) (((Tm.unglue α1 f1 B1 t1).dsubst1 r').dsubst τ) :=
        unglue_ok hTv hBv
          (fun ρ => by simp only [α1', Cof.dsubst1, cofSat_dsubst, DSub.comp_assoc]; exact hα1 _)
          (fun ρ => by simp only [cofSat_dsubst, DSub.comp_assoc]; exact hα1 _)
          (fun ρ hρ => by
            simp only [f1', Tm.dsubst1, Tm.dsubst_comp, DSub.comp_assoc]
            exact he1 _ (by rwa [DSub.comp_assoc] at hρ))
          (fun ρ hρ => by
            simp only [Tm.dsubst_comp, DSub.comp_assoc]
            exact he1 _ (by rwa [DSub.comp_assoc] at hρ))
          hSp
      have hComF : RB.rel (DSub.comp τ (DSub.single r'))
          (b1'.dsubst τ) (((Tm.unglue α1 f1 B1 t1).dsubst1 r').dsubst τ) := by
        have h0 := com_face_eq (hBv.res_valid (DSub.lift τ))
          (A := B1.dsubst (DSub.lift τ)) (r := r.subst τ) (r' := r'.subst τ) (φ := c1.dsubst τ)
          (t := (Tm.unglue α1 f1 B1 t1).dsubst (DSub.lift τ))
          (b := (Tm.unglue (α1.dsubst1 r) (f1.dsubst1 r) (B1.dsubst1 r) b1).dsubst τ)
          ((cofSat_dsubst DSub.id τ c1).mpr (by rwa [DSub.id_comp]))
          (by
            show RB.rel (DSub.comp (DSub.single (r'.subst τ)) (DSub.lift τ)) _ _
            rw [dsub_single_comp_lift, ← Tm.dsubst1_dsubst]
            exact hBv.refl_right hUg)
          (fun η hrrη => by
            have hrr'' : r.subst (DSub.comp η τ) = r'.subst (DSub.comp η τ) := by
              simpa only [Dim.subst_comp] using hrrη
            have hbd0 := hBdU (DSub.comp η τ) (cofSat_mono η τ c1 hcτ)
            have heq : ((Tm.unglue α1 f1 B1 t1).dsubst1 r).dsubst (DSub.comp η τ) =
                ((Tm.unglue α1 f1 B1 t1).dsubst1 r').dsubst (DSub.comp η τ) := by
              rw [Tm.dsubst1_dsubst, Tm.dsubst1_dsubst, hrr'']
            rw [heq] at hbd0
            rw [CubPer.res_rel, ← DSub.comp_assoc η (DSub.single (r'.subst τ)) (DSub.lift τ),
              dsub_single_comp_lift, DSub.comp_assoc, dsub_comp_single, ← hrr'', ← dsub_comp_single,
              ← Tm.dsubst1_dsubst]
            simpa only [Tm.dsubst_comp, DSub.comp_assoc] using hBv.sym hbd0)
        rw [CubPer.res_rel, dsub_single_comp_lift, ← Tm.dsubst1_dsubst] at h0
        simpa only [b1', Tm.dsubst] using h0
      exact hBv.trans hUg (hBv.sym hComF)
    · have hrr : r.subst τ = r'.subst τ := hrrτ
      have hbτ : (GluePer φ_ref e_ref RT RB).rel (DSub.comp τ (DSub.single r')) (b1.dsubst τ) (b1.dsubst τ) := by
        have h0 := hGv.res τ (hGv.refl_left hb)
        rwa [dsub_comp_single, hrr, ← dsub_comp_single] at h0
      have hSp : (GluePer φ_ref e_ref RT RB).rel (DSub.comp τ (DSub.single r')) (g1.dsubst τ) (b1.dsubst τ) :=
        split_r_eq hGv ((cofSat_dsubst DSub.id τ (.ceq r r')).mpr (by rw [DSub.id_comp]; exact hrr)) hbτ
          (fun η hη => by
            rw [cofSat_dsubst] at hη
            have hrr' : r.subst (DSub.comp η τ) = r'.subst (DSub.comp η τ) := by
              rw [← Dim.subst_comp, ← Dim.subst_comp, hrr]
            have h0 := hbd (DSub.comp η τ) hη
            rw [dsub_comp_single, hrr', ← dsub_comp_single] at h0
            have heq : (t1.dsubst1 r).dsubst (DSub.comp η τ) = (t1.dsubst1 r').dsubst (DSub.comp η τ) := by
              rw [Tm.dsubst1_dsubst, Tm.dsubst1_dsubst, hrr']
            rw [heq] at h0
            simpa only [Tm.dsubst_comp, DSub.comp_assoc] using h0)
      have hUg : RB.rel (DSub.comp τ (DSub.single r'))
          ((Tm.unglue α1' f1' B1' g1).dsubst τ)
          ((Tm.unglue (α1.dsubst1 r) (f1.dsubst1 r) (B1.dsubst1 r) b1).dsubst τ) :=
        unglue_ok hTv hBv
          (fun ρ => by simp only [α1', Cof.dsubst1, cofSat_dsubst, DSub.comp_assoc]; exact hα1 _)
          (fun ρ => by
            have hrr' : r.subst (DSub.comp ρ τ) = r'.subst (DSub.comp ρ τ) := by
              rw [← Dim.subst_comp, ← Dim.subst_comp, hrr]
            simp only [Cof.dsubst1, cofSat_dsubst, DSub.comp_assoc]
            rw [dsub_comp_single, hrr', ← dsub_comp_single]
            exact hα1 _)
          (fun ρ hρ => by
            simp only [f1', Tm.dsubst1, Tm.dsubst_comp, DSub.comp_assoc]
            exact he1 _ (by rwa [DSub.comp_assoc] at hρ))
          (fun ρ hρ => by
            have hrr' : r.subst (DSub.comp ρ τ) = r'.subst (DSub.comp ρ τ) := by
              rw [← Dim.subst_comp, ← Dim.subst_comp, hrr]
            have hrEq : DSub.comp (DSub.comp ρ τ) (DSub.single r) = DSub.comp (DSub.comp ρ τ) (DSub.single r') := by
              rw [dsub_comp_single, dsub_comp_single, hrr']
            simp only [Tm.dsubst1, Tm.dsubst_comp, DSub.comp_assoc]
            rw [hrEq]
            exact he1 _ (by rwa [DSub.comp_assoc] at hρ))
          hSp
      have hComR : RB.rel (DSub.comp τ (DSub.single r'))
          (b1'.dsubst τ) ((Tm.unglue (α1.dsubst1 r) (f1.dsubst1 r) (B1.dsubst1 r) b1).dsubst τ) := by
        have h0 := com_refl_eq (hBv.res_valid (DSub.lift τ))
          (A := B1.dsubst (DSub.lift τ)) (φ := c1.dsubst τ)
          (t := (Tm.unglue α1 f1 B1 t1).dsubst (DSub.lift τ))
          (b := (Tm.unglue (α1.dsubst1 r) (f1.dsubst1 r) (B1.dsubst1 r) b1).dsubst τ)
          hrr
          (by
            show RB.rel (DSub.comp (DSub.single (r'.subst τ)) (DSub.lift τ)) _ _
            rw [dsub_single_comp_lift]
            exact hBv.refl_right hUg)
        simpa only [b1', Tm.dsubst, CubPer.res_rel, dsub_single_comp_lift] using h0
      exact hBv.trans hUg (hBv.sym hComR)
  have hgb2 : ∀ {m : Nat} (τ : DSub m k), CofSat τ δ1 →
      RB.rel (DSub.comp τ (DSub.single r')) ((Tm.unglue α2' f2' B2' g2).dsubst τ) (b2'.dsubst τ) := by
    intro m τ hτ
    have hU12 : RB.rel (DSub.comp τ (DSub.single r'))
        ((Tm.unglue α1' f1' B1' g1).dsubst τ) ((Tm.unglue α2' f2' B2' g2).dsubst τ) :=
      unglue_ok hTv hBv
        (fun ρ => by simp only [α1', Cof.dsubst1, cofSat_dsubst, DSub.comp_assoc]; exact hα1 _)
        (fun ρ => by simp only [α2', Cof.dsubst1, cofSat_dsubst, DSub.comp_assoc]; exact hα2 _)
        (fun ρ hρ => by
          simp only [f1', Tm.dsubst1, Tm.dsubst_comp, DSub.comp_assoc]
          exact he1 _ (by rwa [DSub.comp_assoc] at hρ))
        (fun ρ hρ => by
          simp only [f2', Tm.dsubst1, Tm.dsubst_comp, DSub.comp_assoc]
          exact he2 _ (by rwa [DSub.comp_assoc] at hρ))
        (hg_ok τ hτ)
    exact hBv.trans (hBv.sym hU12) (hBv.trans (hgb1 τ hτ) (hBv.res τ hb'))
  -- Step 3: `h1[τ] ~ h2[τ]` and `h1[τ] ~ glueToFiber ... (g1[τ])` on `CofSat τ (φ_ref.dsubst1 r')`
  have hH_ok : ∀ {m : Nat} (τ : DSub m k), CofSat τ (φ_ref.dsubst1 r') →
      (HfiberPer ((RT.res (DSub.single r')).res τ) ((RB.res (DSub.single r')).res τ)
        (.fst ((e_ref.dsubst1 r').dsubst τ)) ((b1').dsubst τ)).rel DSub.id
        (h1.dsubst τ) (h2.dsubst τ) ∧
      (CofSat τ δ1 →
        (HfiberPer ((RT.res (DSub.single r')).res τ) ((RB.res (DSub.single r')).res τ)
          (.fst ((e_ref.dsubst1 r').dsubst τ)) ((b1').dsubst τ)).rel DSub.id
          (h1.dsubst τ) (glueToFiber (α1'.dsubst τ) (f1'.dsubst τ) (B1'.dsubst τ) (g1.dsubst τ))) := by
    intro m τ hτφ'
    have hτφ : CofSat (DSub.comp τ (DSub.single r')) φ_ref := by
      rwa [Cof.dsubst1, cofSat_dsubst] at hτφ'
    let ψ : DSub m (k + 1) := DSub.comp τ (DSub.single r')
    have hGψ := hG ψ hτφ
    have hKanGψ : KanTy S l (T1.dsubst ψ) (T2.dsubst ψ) (RT.res ψ) := hKanG ψ hτφ
    have hBψ := semTyAt_dsubst ψ hB
    have hKanBψ : KanTy S l (B1.dsubst ψ) (B2.dsubst ψ) (RB.res ψ) := kanTy_dsubst ψ hKanB
    have hTvψ := hTv hτφ
    have hBvψ := hBv.res_valid ψ
    have hEvψ := perValid_equiv hTvψ hBvψ
    have hf1e : (EquivPer (RT.res ψ) (RB.res ψ)).rel DSub.id (f1'.dsubst τ) ((e_ref.dsubst1 r').dsubst τ) := by
      simpa only [f1', Tm.dsubst1, Tm.dsubst_comp, ψ] using he1 ψ hτφ
    have hf2e : (EquivPer (RT.res ψ) (RB.res ψ)).rel DSub.id (f2'.dsubst τ) ((e_ref.dsubst1 r').dsubst τ) := by
      simpa only [f2', Tm.dsubst1, Tm.dsubst_comp, ψ] using he2 ψ hτφ
    have hf12 := hEvψ.trans hf1e (hEvψ.sym hf2e)
    have hfn12 : (PiPer (RT.res ψ) ⟨fun {_} ρ _ u1 u2 => (RB.res ψ).rel ρ u1 u2⟩).rel DSub.id
        (.fst (f1'.dsubst τ)) (.fst (f2'.dsubst τ)) := hf12.1
    have hfn1e : (PiPer (RT.res ψ) ⟨fun {_} ρ _ u1 u2 => (RB.res ψ).rel ρ u1 u2⟩).rel DSub.id
        (.fst (f1'.dsubst τ)) (.fst ((e_ref.dsubst1 r').dsubst τ)) := hf1e.1
    have hb'ψ : (RB.res ψ).rel DSub.id (b1'.dsubst τ) (b2'.dsubst τ) := by
      simpa only [CubPer.res_rel, DSub.id_comp, ψ] using hBv.res τ hb'
    have hAfib : SemTyAt S l (Afib1.dsubst τ) (Afib2.dsubst τ)
        (HfiberPer (RT.res ψ) (RB.res ψ) (.fst (f1'.dsubst τ)) (b1'.dsubst τ)) := by
      simpa only [Afib1, Afib2, hfiber_dsubst, T1', T2', B1', B2', f1', f2', Ty.dsubst1,
        Ty.dsubst_comp, Tm.dsubst, ψ] using semTyAt_hfiber hGψ hBψ hfn12 hb'ψ
    have hKanAfib : KanTy S l (Afib1.dsubst τ) (Afib2.dsubst τ)
        (HfiberPer (RT.res ψ) (RB.res ψ) (.fst (f1'.dsubst τ)) (b1'.dsubst τ)) := by
      intro p
      simpa only [Afib1, Afib2, hfiber_dsubst, T1', T2', B1', B2', f1', f2', Ty.dsubst1,
        Ty.dsubst_comp, Tm.dsubst, ψ] using kanTy_hfiber hGψ hBψ hKanGψ hKanBψ hfn12 hb'ψ (k := p)
    have hContr : (IsContrPer (HfiberPer (RT.res ψ) (RB.res ψ) (.fst (f1'.dsubst τ)) (b1'.dsubst τ))).rel DSub.id
        (.app (.snd (f1'.dsubst τ)) (b1'.dsubst τ)) (.app (.snd (f2'.dsubst τ)) (b2'.dsubst τ)) := by
      have h0 := hf12.2 DSub.id (b1'.dsubst τ) (b2'.dsubst τ) (by simpa only [CubPer.res_rel, DSub.comp_id] using hb'ψ)
      simpa only [CubPer.res_rel, CubPer.res_id, DSub.comp_id, Tm.dsubst_id] using h0
    have hFibEq : HfiberPer (RT.res ψ) (RB.res ψ) (.fst (f1'.dsubst τ)) (b1'.dsubst τ) =
        HfiberPer ((RT.res (DSub.single r')).res τ) ((RB.res (DSub.single r')).res τ)
          (.fst ((e_ref.dsubst1 r').dsubst τ)) (b1'.dsubst τ) := by
      rw [CubPer.res_comp, CubPer.res_comp]
      exact hfiberPer_eq_fn hTvψ hBvψ hfn1e
    have hGTF : ∀ {p : Nat} (ρ : DSub p m), CofSat ρ (δ1.dsubst τ) →
        (HfiberPer (RT.res ψ) (RB.res ψ) (.fst (f1'.dsubst τ)) (b1'.dsubst τ)).rel ρ
          (((glueToFiber α1' f1' B1' g1).dsubst τ).dsubst ρ)
          (((glueToFiber α2' f2' B2' g2).dsubst τ).dsubst ρ) := by
      intro p ρ hρ
      rw [cofSat_dsubst] at hρ
      have hρψφ : CofSat (DSub.comp ρ ψ) φ_ref := cofSat_mono ρ ψ φ_ref hτφ
      have hgρ := hg_ok (DSub.comp ρ τ) hρ
      have hρψφ' : CofSat (DSub.comp (DSub.comp ρ τ) (DSub.single r')) φ_ref := by
        rwa [← DSub.comp_assoc]
      simp only [GluePer, hρψφ', ↓reduceIte] at hgρ
      have hα1ρ : CofSat DSub.id ((α1'.dsubst τ).dsubst ρ) := by
        rw [Cof.dsubst_comp]
        exact (cofSat_dsubst DSub.id _ α1').mpr (by
          simp only [α1', DSub.id_comp, Cof.dsubst1, cofSat_dsubst]
          exact (hα1 _).mpr hρψφ')
      have hgt : (HfiberPer (RT.res (DSub.comp ρ ψ)) (RB.res (DSub.comp ρ ψ))
          (.fst ((f1'.dsubst τ).dsubst ρ)) ((b1'.dsubst τ).dsubst ρ)).rel DSub.id
          (glueToFiber ((α1'.dsubst τ).dsubst ρ) ((f1'.dsubst τ).dsubst ρ) ((B1'.dsubst τ).dsubst ρ) ((g1.dsubst τ).dsubst ρ))
          (glueToFiber ((α2'.dsubst τ).dsubst ρ) ((f2'.dsubst τ).dsubst ρ) ((B2'.dsubst τ).dsubst ρ) ((g2.dsubst τ).dsubst ρ)) :=
        glueToFiber_ok (hTv hρψφ) (hBv.res_valid (DSub.comp ρ ψ)) hα1ρ
          (by
            intro q η a1 a2 ha
            have h0 := hfn12 (DSub.comp η ρ) a1 a2 (by simpa only [CubPer.res_rel, DSub.comp_id, DSub.comp_assoc] using ha)
            simpa only [CubPer.res_rel, DSub.comp_id, DSub.comp_assoc, Tm.dsubst_comp, Tm.dsubst] using h0)
          (by simpa only [CubPer.res_rel, DSub.id_comp, Tm.dsubst_comp, ψ, DSub.comp_assoc] using hgρ)
          (by
            have h0 := hgb1 (DSub.comp ρ τ) hρ
            simpa only [CubPer.res_rel, DSub.id_comp, DSub.comp_assoc, Tm.dsubst_comp, Tm.dsubst,
              Cof.dsubst_comp, Ty.dsubst_comp, ψ] using h0)
          (by
            have h0 := hgb2 (DSub.comp ρ τ) hρ
            simpa only [CubPer.res_rel, DSub.id_comp, DSub.comp_assoc, Tm.dsubst_comp, Tm.dsubst,
              Cof.dsubst_comp, Ty.dsubst_comp, ψ] using h0)
          (by
            have h0 := hBv.res (DSub.comp ρ τ) hb'
            simpa only [CubPer.res_rel, DSub.id_comp, DSub.comp_assoc, Tm.dsubst_comp, ψ] using h0)
      rw [← CubPer.res_rel_id, hfiberPer_res, CubPer.res_comp, CubPer.res_comp, Tm.dsubst]
      simpa only [glueToFiber_dsubst] using hgt
    have hCE := contrExtend_ok (β2 := δ2.dsubst τ) hAfib hKanAfib hContr
      (fun ρ => by rw [cofSat_dsubst, cofSat_dsubst]; exact hδ _) hGTF
    have h12 : (HfiberPer ((RT.res (DSub.single r')).res τ) ((RB.res (DSub.single r')).res τ)
        (.fst ((e_ref.dsubst1 r').dsubst τ)) (b1'.dsubst τ)).rel DSub.id (h1.dsubst τ) (h2.dsubst τ) := by
      rw [← hFibEq]
      simpa only [h1, h2, contrExtend_dsubst, Tm.dsubst] using hCE
    refine ⟨h12, fun hτδ => ?_⟩
    rw [← hFibEq]
    have hAfv := semTyAt_valid hAfib
    have hC1 := (perValid_isContr hAfv).refl_left hContr
    have hG1 := hAfv.refl_left (by
      simpa only [Tm.dsubst_id] using hGTF DSub.id
        ((cofSat_dsubst DSub.id τ δ1).mpr (by rwa [DSub.id_comp])))
    have hFace := contrExtend_face_eq (A1 := Afib1.dsubst τ) hAfv
      ((cofSat_dsubst DSub.id τ δ1).mpr (by rwa [DSub.id_comp])) hC1 hG1
    simpa only [h1, contrExtend_dsubst, glueToFiber_dsubst, Tm.dsubst] using hFace
  -- Step 4: assemble `wglue_ok` and `wglue_face_β_eq`
  have hB' : SemTyAt S l B1' B2' (RB.res (DSub.single r')) := semTyAt_dsubst (DSub.single r') hB
  have hKanB' : KanTy S l B1' B2' (RB.res (DSub.single r')) := kanTy_dsubst (DSub.single r') hKanB
  have hTv' : ∀ {m : Nat} {τ : DSub m k}, CofSat τ (φ_ref.dsubst1 r') →
      PerValid S ((RT.res (DSub.single r')).res τ) := fun h => by
    rw [CubPer.res_comp]; exact hTv ((cofSat_dsubst _ _ _).mp h)
  have hφ1' : ∀ {m : Nat} (τ : DSub m k), CofSat τ α1' ↔ CofSat τ (φ_ref.dsubst1 r') :=
    fun τ => by simp only [α1', Cof.dsubst1, cofSat_dsubst]; exact hα1 _
  have hφ2' : ∀ {m : Nat} (τ : DSub m k), CofSat τ α2' ↔ CofSat τ (φ_ref.dsubst1 r') :=
    fun τ => by simp only [α2', Cof.dsubst1, cofSat_dsubst]; exact hα2 _
  have he1' : ∀ {m : Nat} (τ : DSub m k), CofSat τ (φ_ref.dsubst1 r') →
      (EquivPer ((RT.res (DSub.single r')).res τ) ((RB.res (DSub.single r')).res τ)).rel DSub.id
        (f1'.dsubst τ) ((e_ref.dsubst1 r').dsubst τ) := fun τ hτ => by
    simp only [f1', CubPer.res_comp, Tm.dsubst1, Tm.dsubst_comp]
    exact he1 _ ((cofSat_dsubst _ _ _).mp hτ)
  have hWok := wglue_ok (T1 := T1') (T2 := T2') hTv' hB' hKanB' hφ1' hφ2' he1'
    (fun τ hτ => (hH_ok τ hτ).1)
    (by simpa only [CubPer.res_rel, DSub.id_comp] using hb')
    hδ
    (fun τ hτφ hτδ => (hH_ok τ hτφ).2 hτδ)
    (fun τ hτ => by simpa only [CubPer.res_rel] using hgb1 τ hτ)
    (fun τ hτ => by simpa only [CubPer.res_rel] using hgb2 τ hτ)
  have hResEq : GluePer (φ_ref.dsubst1 r') (e_ref.dsubst1 r') (RT.res (DSub.single r')) (RB.res (DSub.single r')) =
      (GluePer φ_ref e_ref RT RB).res (DSub.single r') :=
    (gluePer_res_false φ_ref e_ref RT RB (DSub.single r')).symm
  rw [hResEq, CubPer.res_rel, DSub.id_comp] at hWok
  refine ⟨hWok, fun hδ0 => ?_⟩
  have hWface := wglue_face_β_eq (T1 := T1') hTv' (hBv.res_valid (DSub.single r')) hδ0 hφ1' he1'
    (by
      rw [hResEq, CubPer.res_rel, DSub.id_comp]
      simpa only [Tm.dsubst_id, DSub.id_comp] using hGv.refl_left (hg_ok DSub.id hδ0))
    (fun τ hτ => (hH_ok τ hτ).2 (cofSat_id_mono τ hδ0))
    (fun τ => by simpa only [CubPer.res_rel] using hgb1 τ (cofSat_id_mono τ hδ0))
  rw [hResEq, CubPer.res_rel, DSub.id_comp] at hWface
  exact hWface

/-- Semantic `comGlueReduct` + boundary equations on `r = r'`, `c`, and `∀i. α`. -/
theorem comGlueReduct_ok_and_faces {S : Sig} {l k : Nat}
    {φ_ref : Cof (k + 1)} {e_ref : Tm (k + 1) 0} {RT RB : CubPer (k + 1)}
    {α1 α2 : Cof (k + 1)} {T1 T2 B1 B2 : Ty (k + 1) 0} {f1 f2 : Tm (k + 1) 0}
    (hG : ∀ {m : Nat} (ψ : DSub m (k + 1)), CofSat ψ φ_ref →
      SemTyAt S l (T1.dsubst ψ) (T2.dsubst ψ) (RT.res ψ))
    (hKanG : ∀ {m : Nat} (ψ : DSub m (k + 1)), CofSat ψ φ_ref →
      KanTy S l (T1.dsubst ψ) (T2.dsubst ψ) (RT.res ψ))
    (hB : SemTyAt S l B1 B2 RB) (hKanB : KanTy S l B1 B2 RB)
    (hα1 : ∀ {m : Nat} (ψ : DSub m (k + 1)), CofSat ψ α1 ↔ CofSat ψ φ_ref)
    (hα2 : ∀ {m : Nat} (ψ : DSub m (k + 1)), CofSat ψ α2 ↔ CofSat ψ φ_ref)
    (he1 : ∀ {m : Nat} (ψ : DSub m (k + 1)), CofSat ψ φ_ref →
      (EquivPer (RT.res ψ) (RB.res ψ)).rel DSub.id (f1.dsubst ψ) (e_ref.dsubst ψ))
    (he2 : ∀ {m : Nat} (ψ : DSub m (k + 1)), CofSat ψ φ_ref →
      (EquivPer (RT.res ψ) (RB.res ψ)).rel DSub.id (f2.dsubst ψ) (e_ref.dsubst ψ))
    {r r' : Dim k} {c1 c2 : Cof k} {t1 t2 : Tm (k + 1) 0} {b1 b2 : Tm k 0}
    (hc : ∀ {m : Nat} (τ : DSub m k), CofSat τ c1 ↔ CofSat τ c2)
    (ht : ∀ {m : Nat} (τ : DSub m k), CofSat τ c1 →
      (GluePer φ_ref e_ref RT RB).rel (DSub.lift τ) (t1.dsubst (DSub.lift τ)) (t2.dsubst (DSub.lift τ)))
    (hb : (GluePer φ_ref e_ref RT RB).rel (DSub.single r) b1 b2)
    (hbd : ∀ {m : Nat} (τ : DSub m k), CofSat τ c1 →
      (GluePer φ_ref e_ref RT RB).rel (DSub.comp τ (DSub.single r)) ((t1.dsubst1 r).dsubst τ) (b1.dsubst τ)) :
    (GluePer φ_ref e_ref RT RB).rel (DSub.single r')
      (comGlueReduct α1 T1 f1 B1 r r' c1 t1 b1) (comGlueReduct α2 T2 f2 B2 r r' c2 t2 b2) ∧
    (r = r' →
      (GluePer φ_ref e_ref RT RB).rel (DSub.single r')
        (comGlueReduct α1 T1 f1 B1 r r' c1 t1 b1) b1) ∧
    (CofSat DSub.id c1 →
      (GluePer φ_ref e_ref RT RB).rel (DSub.single r')
        (comGlueReduct α1 T1 f1 B1 r r' c1 t1 b1) (t1.dsubst1 r')) ∧
    (CofSat DSub.id (.call α1) →
      (GluePer φ_ref e_ref RT RB).rel (DSub.single r')
        (comGlueReduct α1 T1 f1 B1 r r' c1 t1 b1) (.com T1 r r' c1 t1 b1)) := by
  have hBv := semTyAt_valid hB
  have hTv : ∀ {m : Nat} {ψ : DSub m (k + 1)}, CofSat ψ φ_ref → PerValid S (RT.res ψ) :=
    fun h => semTyAt_valid (hG _ h)
  have heRef : ∀ {m : Nat} {ψ : DSub m (k + 1)}, CofSat ψ φ_ref →
      (EquivPer (RT.res ψ) (RB.res ψ)).rel DSub.id (e_ref.dsubst ψ) (e_ref.dsubst ψ) :=
    fun h => (perValid_equiv (hTv h) (hBv.res_valid _)).refl_right (he1 _ h)
  have hGv := perValid_glue hTv hBv heRef
  let fillT1 : Tm (k + 1) 0 := .com (T1.dsubst DSub.wk1) r.dshift (.var 0) c1.dshift (t1.dsubst DSub.wk1) b1.dshift
  let fillT2 : Tm (k + 1) 0 := .com (T2.dsubst DSub.wk1) r.dshift (.var 0) c2.dshift (t2.dsubst DSub.wk1) b2.dshift
  let c1_ext : Cof k := .cor c1 (.call α1)
  let c2_ext : Cof k := .cor c2 (.call α2)
  let t1_ext : Tm (k + 1) 0 := .split c1.dshift t1 (Cof.call α1).dshift fillT1
  let t2_ext : Tm (k + 1) 0 := .split c2.dshift t2 (Cof.call α2).dshift fillT2
  -- Helper: on `CofSat τ (.call α1)`, `fillT1[τ.lift] ~ fillT2[τ.lift]` and agrees with `t1` on `c1` and `b1` at `r`
  have hFillAt : ∀ {p : Nat} (η : DSub p (k + 1)), CofSat (DSub.comp η DSub.shift) (.call α1) →
      RT.rel η (fillT1.dsubst η) (fillT2.dsubst η) ∧
      (CofSat (DSub.comp η DSub.shift) c1 → RT.rel η (fillT1.dsubst η) (t1.dsubst η)) ∧
      (r.subst (DSub.comp η DSub.shift) = η 0 → RT.rel η (fillT1.dsubst η) (b1.dsubst (DSub.comp η DSub.shift))) := by
    intro p η hηall
    let ρ : DSub p k := DSub.comp η DSub.shift
    have hρall : CofSat (DSub.lift ρ) φ_ref := (hα1 (DSub.lift ρ)).mp hηall
    have hSub : DSub.comp (DSub.single (η 0)) (DSub.lift ρ) = η := dsub_factor_lift η
    have hηφ : CofSat η φ_ref := by rw [← hSub]; exact cofSat_mono (DSub.single (η 0)) (DSub.lift ρ) φ_ref hρall
    have hGρ := hG (DSub.lift ρ) hρall
    have hKanGρ : KanTy S l (T1.dsubst (DSub.lift ρ)) (T2.dsubst (DSub.lift ρ)) (RT.res (DSub.lift ρ)) :=
      hKanG (DSub.lift ρ) hρall
    have hFillEq : ∀ (T : Ty (k + 1) 0) (c : Cof k) (t : Tm (k + 1) 0) (b : Tm k 0),
        (Tm.com (T.dsubst DSub.wk1) r.dshift (.var 0) c.dshift (t.dsubst DSub.wk1) b.dshift).dsubst η =
        .com (T.dsubst (DSub.lift ρ)) (r.subst ρ) (η 0) (c.dsubst ρ) (t.dsubst (DSub.lift ρ)) (b.dsubst ρ) := by
      intro T c t b
      have h1 : DSub.comp (DSub.lift η) DSub.wk1 = DSub.lift ρ := dsub_lift_comp_wk1 η
      simp only [Tm.dsubst, Ty.dsubst_comp, Tm.dsubst_comp, Cof.dshift, Cof.dsubst_comp,
        Dim.dshift, Dim.subst_comp, Tm.dshift, Dim.subst_var, h1, ρ]
    have hFill12 : RT.rel η (fillT1.dsubst η) (fillT2.dsubst η) := by
      rw [hFillEq T1 c1 t1 b1, hFillEq T2 c2 t2 b2]
      have h0 := KanTy.at_id hKanGρ (semTyAt_refl_left hGρ) (semTyAt_refl_right hGρ)
        (r.subst ρ) (η 0) (c1.dsubst ρ) (c2.dsubst ρ)
        (t1.dsubst (DSub.lift ρ)) (t2.dsubst (DSub.lift ρ)) (b1.dsubst ρ) (b2.dsubst ρ)
        (fun ξ => by rw [cofSat_dsubst, cofSat_dsubst]; exact hc _)
        (fun ξ hξ => by
          rw [cofSat_dsubst] at hξ
          have h1 := ht (DSub.comp ξ ρ) hξ
          have hξφ : CofSat (DSub.lift (DSub.comp ξ ρ)) φ_ref := by
            rw [← DSub.lift_comp]; exact cofSat_mono (DSub.lift ξ) (DSub.lift ρ) φ_ref hρall
          simp only [GluePer, hξφ, ↓reduceIte] at h1
          simpa only [CubPer.res_rel, Tm.dsubst_comp, DSub.lift_comp] using h1)
        (by
          have h1 := hGv.res ρ hb
          have hρrφ : CofSat (DSub.comp ρ (DSub.single r)) φ_ref := by
            rw [← dsub_single_comp_lift]; exact cofSat_mono (DSub.single (r.subst ρ)) (DSub.lift ρ) φ_ref hρall
          simp only [GluePer, hρrφ, ↓reduceIte] at h1
          simpa only [CubPer.res_rel, dsub_single_comp_lift] using h1)
        (fun ξ hξ => by
          rw [cofSat_dsubst] at hξ
          have h1 := hbd (DSub.comp ξ ρ) hξ
          have hξrφ : CofSat (DSub.comp (DSub.comp ξ ρ) (DSub.single r)) φ_ref := by
            rw [← dsub_single_comp_lift, ← DSub.lift_comp, DSub.comp_assoc (DSub.single _)]
            exact cofSat_mono (DSub.comp (DSub.single (r.subst (DSub.comp ξ ρ))) (DSub.lift ξ)) (DSub.lift ρ) φ_ref hρall
          simp only [GluePer, hξrφ, ↓reduceIte] at h1
          rw [CubPer.res_rel, ← DSub.comp_assoc ξ, dsub_single_comp_lift, DSub.comp_assoc,
            ← Tm.dsubst1_dsubst, Tm.dsubst_comp, Tm.dsubst_comp]
          simpa only [Tm.dsubst1, Tm.dsubst_comp] using h1)
      simpa only [CubPer.res_rel, hSub] using h0
    refine ⟨hFill12, fun hηc => ?_, fun hηr => ?_⟩
    · rw [hFillEq T1 c1 t1 b1]
      have hTvρ := hTv hρall
      have htη : RT.rel η (t1.dsubst η) (t1.dsubst η) := by
        have h1 := hGv.res (DSub.single (η 0)) (ht ρ hηc)
        rw [hSub] at h1
        simp only [GluePer, hηφ, ↓reduceIte] at h1
        rw [Tm.dsubst_comp, Tm.dsubst_comp, hSub] at h1
        have h1' : (RT.res η).rel DSub.id (t1.dsubst η) (t2.dsubst η) := by
          simpa only [CubPer.res_rel, DSub.id_comp] using h1
        simpa only [CubPer.res_rel, DSub.id_comp] using (hTv hηφ).refl_left h1'
      have h0 := com_face_eq hTvρ
        (A := T1.dsubst (DSub.lift ρ)) (r := r.subst ρ) (r' := η 0) (φ := c1.dsubst ρ)
        (t := t1.dsubst (DSub.lift ρ)) (b := b1.dsubst ρ)
        ((cofSat_dsubst DSub.id ρ c1).mpr (by rwa [DSub.id_comp]))
        (by
          show RT.rel (DSub.comp (DSub.single (η 0)) (DSub.lift ρ)) _ _
          rw [hSub, Tm.dsubst1, Tm.dsubst_comp, hSub]
          exact htη)
        (fun ξ hrrξ => by
          have hbd1 := hbd (DSub.comp ξ ρ) (cofSat_mono ξ ρ c1 hηc)
          have hrr'' : r.subst (DSub.comp ξ ρ) = (η 0).subst ξ := by
            simpa only [Dim.subst_comp] using hrrξ
          have hξrφ : CofSat (DSub.comp (DSub.comp ξ ρ) (DSub.single r)) φ_ref := by
            rw [← dsub_single_comp_lift, ← DSub.lift_comp, DSub.comp_assoc (DSub.single _)]
            exact cofSat_mono (DSub.comp (DSub.single (r.subst (DSub.comp ξ ρ))) (DSub.lift ξ)) (DSub.lift ρ) φ_ref hρall
          simp only [GluePer, hξrφ, ↓reduceIte] at hbd1
          have hd : DSub.comp (DSub.comp ξ (DSub.single (η 0))) (DSub.lift ρ) =
              DSub.comp (DSub.comp ξ ρ) (DSub.single r) := by
            rw [dsub_comp_single, ← hrr'', ← Dim.subst_comp, ← dsub_comp_single,
              ← DSub.comp_assoc, dsub_single_comp_lift, DSub.comp_assoc]
          have htm : ((t1.dsubst (DSub.lift ρ)).dsubst1 (η 0)).dsubst ξ =
              (t1.dsubst1 r).dsubst (DSub.comp ξ ρ) := by
            rw [Tm.dsubst1, Tm.dsubst_comp, Tm.dsubst_comp, DSub.comp_assoc, hd, Tm.dsubst1, Tm.dsubst_comp]
            simp only [ρ, DSub.comp_assoc]
          rw [CubPer.res_rel, hd, htm]
          have hbd1' : (RT.res (DSub.comp (DSub.comp ξ ρ) (DSub.single r))).rel DSub.id
              ((t1.dsubst1 r).dsubst (DSub.comp ξ ρ)) ((b1.dsubst ρ).dsubst ξ) := by
            simpa only [CubPer.res_rel, DSub.id_comp, Tm.dsubst_comp] using hbd1
          have hsym := (hTv hξrφ).sym hbd1'
          simpa only [CubPer.res_rel, DSub.id_comp, Tm.dsubst_comp, DSub.comp_assoc, ρ] using hsym)
      rw [Tm.dsubst1, Tm.dsubst_comp, hSub] at h0
      simpa only [CubPer.res_rel, hSub] using h0
    · rw [hFillEq T1 c1 t1 b1]
      have hTvρ := hTv hρall
      have hbρ : RT.rel η (b1.dsubst ρ) (b1.dsubst ρ) := by
        have h1 := hGv.res ρ (hGv.refl_left hb)
        have hd : DSub.comp ρ (DSub.single r) = η := by
          rw [← dsub_single_comp_lift, hηr, hSub]
        rw [hd] at h1
        simp only [GluePer, hηφ, ↓reduceIte] at h1
        exact h1
      have h0 := com_refl_eq hTvρ
        (A := T1.dsubst (DSub.lift ρ)) (φ := c1.dsubst ρ)
        (t := t1.dsubst (DSub.lift ρ)) (b := b1.dsubst ρ)
        hηr
        (by
          show RT.rel (DSub.comp (DSub.single (η 0)) (DSub.lift ρ)) _ _
          rw [hSub]; exact hbρ)
      simpa only [CubPer.res_rel, hSub] using h0
  -- Check premises of `icomGlue_ok_and_face` for `c1_ext`, `c2_ext`, `t1_ext`, `t2_ext`
  have hcExt : ∀ {m : Nat} (τ : DSub m k), CofSat τ c1_ext ↔ CofSat τ c2_ext := fun τ =>
    or_congr (hc τ) ((hα1 (DSub.lift τ)).trans (hα2 (DSub.lift τ)).symm)
  have htExt : ∀ {m : Nat} (τ : DSub m k), CofSat τ c1_ext →
      (GluePer φ_ref e_ref RT RB).rel (DSub.lift τ)
        (t1_ext.dsubst (DSub.lift τ)) (t2_ext.dsubst (DSub.lift τ)) := by
    intro m τ hτ
    have hcov : CofSat DSub.id (.cor (c1.dshift.dsubst (DSub.lift τ)) ((Cof.call α1).dshift.dsubst (DSub.lift τ))) := by
      simp only [Cof.dshift, CofSat, cofSat_dsubst, DSub.id_comp, dsub_lift_comp_shift]
      rcases hτ with h1 | h2
      · exact Or.inl (cofSat_mono DSub.shift τ c1 h1)
      · exact Or.inr (cofSat_mono DSub.shift τ (.call α1) h2)
    refine split_ok hGv
      (fun η => by
        simp only [Cof.dshift, cofSat_dsubst]
        rw [← DSub.comp_assoc η (DSub.lift τ) DSub.shift, dsub_lift_comp_shift, DSub.comp_assoc]
        exact hc _)
      (fun η => by
        simp only [Cof.dshift, cofSat_dsubst]
        rw [← DSub.comp_assoc η (DSub.lift τ) DSub.shift, dsub_lift_comp_shift, DSub.comp_assoc]
        exact (hα1 _).trans (hα2 _).symm)
      hcov
      (fun η hη => by
        simp only [Cof.dshift, cofSat_dsubst] at hη
        rw [← DSub.comp_assoc η (DSub.lift τ) DSub.shift, dsub_lift_comp_shift, DSub.comp_assoc] at hη
        have h0 := hGv.res (DSub.single (η 0)) (ht (DSub.comp (DSub.comp η DSub.shift) τ) hη)
        have hsub : DSub.comp (DSub.single (η 0)) (DSub.lift (DSub.comp (DSub.comp η DSub.shift) τ)) =
            DSub.comp η (DSub.lift τ) := by
          rw [← DSub.lift_comp, DSub.comp_assoc, dsub_factor_lift]
        rw [Tm.dsubst_comp, Tm.dsubst_comp, hsub] at h0
        simpa only [Tm.dsubst_comp] using h0)
      (fun η hη => by
        simp only [Cof.dshift, cofSat_dsubst] at hη
        rw [← DSub.comp_assoc η (DSub.lift τ) DSub.shift, dsub_lift_comp_shift, DSub.comp_assoc] at hη
        have hηall : CofSat (DSub.comp (DSub.comp η (DSub.lift τ)) DSub.shift) (.call α1) := by
          rwa [← DSub.comp_assoc, dsub_lift_comp_shift, DSub.comp_assoc]
        have hηφ : CofSat (DSub.comp η (DSub.lift τ)) φ_ref := by
          rw [← dsub_factor_lift (DSub.comp η (DSub.lift τ))]
          exact cofSat_mono (DSub.single _) _ φ_ref ((hα1 _).mp hηall)
        simp only [GluePer, hηφ, ↓reduceIte, Tm.dsubst_comp]
        exact (hFillAt (DSub.comp η (DSub.lift τ)) hηall).1)
      (fun η hηc hηa => by
        simp only [Cof.dshift, cofSat_dsubst] at hηc hηa
        rw [← DSub.comp_assoc η (DSub.lift τ) DSub.shift, dsub_lift_comp_shift, DSub.comp_assoc] at hηc hηa
        have hηall : CofSat (DSub.comp (DSub.comp η (DSub.lift τ)) DSub.shift) (.call α1) := by
          rwa [← DSub.comp_assoc, dsub_lift_comp_shift, DSub.comp_assoc]
        have hηc' : CofSat (DSub.comp (DSub.comp η (DSub.lift τ)) DSub.shift) c1 := by
          rwa [← DSub.comp_assoc, dsub_lift_comp_shift, DSub.comp_assoc]
        have hηφ : CofSat (DSub.comp η (DSub.lift τ)) φ_ref := by
          rw [← dsub_factor_lift (DSub.comp η (DSub.lift τ))]
          exact cofSat_mono (DSub.single _) _ φ_ref ((hα1 _).mp hηall)
        simp only [GluePer, hηφ, ↓reduceIte, Tm.dsubst_comp]
        have h0 : (RT.res (DSub.comp η (DSub.lift τ))).rel DSub.id
            (fillT1.dsubst (DSub.comp η (DSub.lift τ))) (t1.dsubst (DSub.comp η (DSub.lift τ))) := by
          simpa only [CubPer.res_rel, DSub.id_comp] using (hFillAt (DSub.comp η (DSub.lift τ)) hηall).2.1 hηc'
        simpa only [CubPer.res_rel, DSub.id_comp] using (hTv hηφ).sym h0)
  have hbdExt : ∀ {m : Nat} (τ : DSub m k), CofSat τ c1_ext →
      (GluePer φ_ref e_ref RT RB).rel (DSub.comp τ (DSub.single r))
        ((t1_ext.dsubst1 r).dsubst τ) (b1.dsubst τ) := by
    intro m τ hτ
    have hEq : (t1_ext.dsubst1 r).dsubst τ =
        .split (c1.dsubst τ) ((t1.dsubst1 r).dsubst τ) ((Cof.call α1).dsubst τ) ((fillT1.dsubst1 r).dsubst τ) := by
      simp only [t1_ext, Tm.dsubst1, Tm.dsubst, Cof.dshift, Cof.dsubst_comp, DSub.single_shift,
        Cof.dsubst_id, Tm.dsubst_comp]
    rw [hEq]
    rcases hτ with hcτ | hallτ
    · have h0 := hbd τ hcτ
      exact hGv.trans (split_l_eq hGv ((cofSat_dsubst DSub.id τ c1).mpr (by rwa [DSub.id_comp])) (hGv.refl_left h0)) h0
    · have hηall : CofSat (DSub.comp (DSub.comp τ (DSub.single r)) DSub.shift) (.call α1) := by
        rw [← DSub.comp_assoc, DSub.single_shift, DSub.comp_id]; exact hallτ
      have hηr : r.subst (DSub.comp (DSub.comp τ (DSub.single r)) DSub.shift) = (DSub.comp τ (DSub.single r)) 0 := by
        rw [← DSub.comp_assoc, DSub.single_shift, DSub.comp_id]; rfl
      have hηφ : CofSat (DSub.comp τ (DSub.single r)) φ_ref := by
        rw [← dsub_single_comp_lift]; exact cofSat_mono (DSub.single (r.subst τ)) (DSub.lift τ) φ_ref ((hα1 _).mp hallτ)
      have hFillB : (GluePer φ_ref e_ref RT RB).rel (DSub.comp τ (DSub.single r))
          ((fillT1.dsubst1 r).dsubst τ) (b1.dsubst τ) := by
        simp only [GluePer, hηφ, ↓reduceIte, Tm.dsubst1, Tm.dsubst_comp]
        have h0 := (hFillAt (DSub.comp τ (DSub.single r)) hηall).2.2 hηr
        rwa [← DSub.comp_assoc, DSub.single_shift, DSub.comp_id] at h0
      have hSp := split_r_eq hGv ((cofSat_dsubst DSub.id τ (.call α1)).mpr (by rwa [DSub.id_comp]))
        (hGv.refl_left hFillB)
        (fun ξ hξ => by
          rw [cofSat_dsubst] at hξ
          have h0 := hbd (DSub.comp ξ τ) hξ
          have hfb := hGv.res ξ hFillB
          rw [← Tm.dsubst_comp, ← Tm.dsubst_comp, ← DSub.comp_assoc] at h0
          exact hGv.trans h0 (hGv.sym hfb))
      exact hGv.trans hSp hFillB
  obtain ⟨hIcom, hIface⟩ := icomGlue_ok_and_face hG hKanG hB hKanB hα1 hα2 he1 he2 hcExt htExt hb hbdExt
  refine ⟨hIcom, fun hrr => ?_, fun hc0 => ?_, fun hall0 => ?_⟩
  · subst hrr
    have h1 := hIface (Or.inr rfl)
    have hSp := split_r_eq hGv (φ1 := c1_ext) (ψ1 := .ceq r r) (t1 := t1_ext.dsubst1 r) (u1 := b1)
      rfl (hGv.refl_left hb) (fun τ hτ => by
        have h0 := hbdExt τ (by simpa only [DSub.comp_id] using hτ)
        simpa only [DSub.comp_id] using h0)
    exact hGv.trans h1 hSp
  · have h1 := hIface (Or.inl (Or.inl hc0))
    have ht1_ext_r' : (GluePer φ_ref e_ref RT RB).rel (DSub.single r') (t1_ext.dsubst1 r') (t1_ext.dsubst1 r') := by
      have h0 := hGv.res (DSub.single r') (htExt DSub.id (Or.inl hc0))
      rw [DSub.lift_id, Tm.dsubst_id, Tm.dsubst_id, DSub.comp_id, ← Tm.dsubst1] at h0
      exact hGv.refl_left h0
    have hSp1 := split_l_eq hGv (φ1 := c1_ext) (ψ1 := .ceq r r') (u1 := b1) (Or.inl hc0) ht1_ext_r'
    have ht1_r' : (GluePer φ_ref e_ref RT RB).rel (DSub.single r') (t1.dsubst1 r') (t1.dsubst1 r') := by
      have h0 := hGv.res (DSub.single r') (ht DSub.id hc0)
      rw [DSub.lift_id, Tm.dsubst_id, Tm.dsubst_id, DSub.comp_id, ← Tm.dsubst1] at h0
      exact hGv.refl_left h0
    have hEqT : t1_ext.dsubst1 r' = .split c1 (t1.dsubst1 r') (.call α1) (fillT1.dsubst1 r') := by
      simp only [t1_ext, Tm.dsubst1, Tm.dsubst, Cof.dshift, Cof.dsubst_comp, DSub.single_shift, Cof.dsubst_id]
    have hSp2 : (GluePer φ_ref e_ref RT RB).rel (DSub.single r') (t1_ext.dsubst1 r') (t1.dsubst1 r') := by
      rw [hEqT]; exact split_l_eq hGv hc0 ht1_r'
    exact hGv.trans h1 (hGv.trans hSp1 hSp2)
  · have h1 := hIface (Or.inl (Or.inr hall0))
    have ht1_ext_r' : (GluePer φ_ref e_ref RT RB).rel (DSub.single r') (t1_ext.dsubst1 r') (t1_ext.dsubst1 r') := by
      have h0 := hGv.res (DSub.single r') (htExt DSub.id (Or.inr hall0))
      rw [DSub.lift_id, Tm.dsubst_id, Tm.dsubst_id, DSub.comp_id, ← Tm.dsubst1] at h0
      exact hGv.refl_left h0
    have hSp1 := split_l_eq hGv (φ1 := c1_ext) (ψ1 := .ceq r r') (u1 := b1) (Or.inr hall0) ht1_ext_r'
    have hFillEq : fillT1.dsubst1 r' = .com T1 r r' c1 t1 b1 := by
      simp only [fillT1, Tm.dsubst1, Tm.dsubst, Ty.dsubst_comp, Tm.dsubst_comp,
        Cof.dshift, Cof.dsubst_comp, Dim.dshift, Dim.subst_comp, Tm.dshift,
        DSub.single_shift, DSub.lift_single_wk1, Ty.dsubst_id, Tm.dsubst_id,
        Cof.dsubst_id, Dim.subst_id, Dim.subst_var, DSub.single, Fin.cases_zero]
    have hηall : CofSat (DSub.comp (DSub.single r') DSub.shift) (.call α1) := by
      rw [DSub.single_shift]; exact hall0
    have hηφ : CofSat (DSub.single r') φ_ref := by
      have hall0' : CofSat DSub.id α1 := by simpa only [CofSat, DSub.lift_id] using hall0
      have h0 := (hα1 DSub.id).mp hall0'
      simpa only [DSub.comp_id] using cofSat_mono (DSub.single r') DSub.id φ_ref h0
    have hFillR : (GluePer φ_ref e_ref RT RB).rel (DSub.single r') (fillT1.dsubst1 r') (fillT1.dsubst1 r') := by
      simp only [GluePer, hηφ, ↓reduceIte, Tm.dsubst1]
      have h0 : (RT.res (DSub.single r')).rel DSub.id (fillT1.dsubst (DSub.single r')) (fillT2.dsubst (DSub.single r')) := by
        simpa only [CubPer.res_rel, DSub.id_comp] using (hFillAt (DSub.single r') hηall).1
      simpa only [CubPer.res_rel, DSub.id_comp] using (hTv hηφ).refl_left h0
    have hEqT : t1_ext.dsubst1 r' = .split c1 (t1.dsubst1 r') (.call α1) (fillT1.dsubst1 r') := by
      simp only [t1_ext, Tm.dsubst1, Tm.dsubst, Cof.dshift, Cof.dsubst_comp, DSub.single_shift, Cof.dsubst_id]
    have hSp2 : (GluePer φ_ref e_ref RT RB).rel (DSub.single r') (t1_ext.dsubst1 r') (fillT1.dsubst1 r') := by
      rw [hEqT]
      refine split_r_eq hGv hall0 hFillR (fun τ hτ => ?_)
      have hτall : CofSat (DSub.comp (DSub.comp τ (DSub.single r')) DSub.shift) (.call α1) := by
        rw [← DSub.comp_assoc, DSub.single_shift, DSub.comp_id]
        exact cofSat_id_mono τ hall0
      have hτc : CofSat (DSub.comp (DSub.comp τ (DSub.single r')) DSub.shift) c1 := by
        rwa [← DSub.comp_assoc, DSub.single_shift, DSub.comp_id]
      have hτφ : CofSat (DSub.comp τ (DSub.single r')) φ_ref := cofSat_mono τ (DSub.single r') φ_ref hηφ
      simp only [GluePer, hτφ, ↓reduceIte, Tm.dsubst1, Tm.dsubst_comp]
      have h0 : (RT.res (DSub.comp τ (DSub.single r'))).rel DSub.id
          (fillT1.dsubst (DSub.comp τ (DSub.single r'))) (t1.dsubst (DSub.comp τ (DSub.single r'))) := by
        simpa only [CubPer.res_rel, DSub.id_comp] using (hFillAt (DSub.comp τ (DSub.single r')) hτall).2.1 hτc
      simpa only [CubPer.res_rel, DSub.id_comp] using (hTv hτφ).sym h0
    rw [← hFillEq]
    exact hGv.trans h1 (hGv.trans hSp1 hSp2)

/-- `Glue` is `KanTy` (Angiuli et al. §2.11). -/
theorem kanTy_glue {S : Sig} {l d : Nat} {T1 T2 G10 G20 B10 B20 : Ty d 0}
    {φ : Cof d} {e : Tm d 0} {RT RB : CubPer d}
    (hG0 : ∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ →
      SemTyAt S l (G10.dsubst ψ) (G20.dsubst ψ) (RT.res ψ))
    (hB0 : SemTyAt S l B10 B20 RB)
    (he0 : ∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ →
      (EquivPer (RT.res ψ) (RB.res ψ)).rel DSub.id (e.dsubst ψ) (e.dsubst ψ))
    (hKanG0 : ∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ →
      KanTy S l (G10.dsubst ψ) (G20.dsubst ψ) (RT.res ψ))
    (hKanB0 : KanTy S l B10 B20 RB)
    (hKanFace : ∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ →
      KanTy S l (T1.dsubst ψ) (T2.dsubst ψ) (RT.res ψ))
    (hFace1 : ∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ →
      SemTyAt S l (T1.dsubst ψ) (G10.dsubst ψ) (RT.res ψ))
    (hFace2 : ∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ →
      SemTyAt S l (T2.dsubst ψ) (G20.dsubst ψ) (RT.res ψ))
    (hBr : ∀ {k : Nat} (ψ : DSub k d), ¬ CofSat ψ φ →
      ∃ (φ1 φ2 : Cof k) (G1 G2 B1 B2 : Ty k 0) (e1 e2 : Tm k 0),
        cofEvalId φ1 = false ∧ cofEvalId φ2 = false ∧
        TySteps S (T1.dsubst ψ) (.glue φ1 G1 e1 B1) ∧ TySteps S (T2.dsubst ψ) (.glue φ2 G2 e2 B2) ∧
        (∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 ↔ CofSat τ (φ.dsubst ψ)) ∧
        (∀ {m : Nat} (τ : DSub m k), CofSat τ φ2 ↔ CofSat τ (φ.dsubst ψ)) ∧
        (∀ {m : Nat} (τ : DSub m k), CofSat τ (φ.dsubst ψ) →
          SemTyAt S l (G1.dsubst τ) ((G10.dsubst ψ).dsubst τ) ((RT.res ψ).res τ)) ∧
        (∀ {m : Nat} (τ : DSub m k), CofSat τ (φ.dsubst ψ) →
          SemTyAt S l (G2.dsubst τ) ((G20.dsubst ψ).dsubst τ) ((RT.res ψ).res τ)) ∧
        SemTyAt S l B1 (B10.dsubst ψ) (RB.res ψ) ∧ SemTyAt S l B2 (B20.dsubst ψ) (RB.res ψ) ∧
        (∀ {m : Nat} (τ : DSub m k), CofSat τ (φ.dsubst ψ) →
          (EquivPer ((RT.res ψ).res τ) ((RB.res ψ).res τ)).rel DSub.id (e1.dsubst τ) ((e.dsubst ψ).dsubst τ) ∧
          (EquivPer ((RT.res ψ).res τ) ((RB.res ψ).res τ)).rel DSub.id (e2.dsubst τ) ((e.dsubst ψ).dsubst τ))) :
    KanTy S l T1 T2 (GluePer φ e RT RB) := by
  have hBv0 := semTyAt_valid hB0
  have hTv0 : ∀ {k : Nat} {ψ : DSub k d}, CofSat ψ φ → PerValid S (RT.res ψ) :=
    fun h => semTyAt_valid (hG0 _ h)
  have hGv0 := perValid_glue hTv0 hBv0 (fun h => he0 _ h)
  intro k σ A1 A2 hA1 hA2 r r' φ1 φ2 t1 t2 b1 b2 hφ ht hb hbd
  by_cases hσφ : CofSat σ φ
  · have hRes : (GluePer φ e RT RB).res σ = RT.res σ := gluePer_res_true hσφ
    rw [hRes] at hA1 hA2
    have h0 := KanTy.at_id (hKanFace σ hσφ) hA1 hA2 r r' φ1 φ2 t1 t2 b1 b2 hφ
      (fun τ hτ => by
        have h1 := ht τ hτ
        have hτφ : CofSat (DSub.comp (DSub.lift τ) σ) φ := cofSat_mono (DSub.lift τ) σ φ hσφ
        simp only [GluePer, hτφ, ↓reduceIte] at h1
        simpa only [CubPer.res_rel] using h1)
      (by
        have h1 := hb
        have hrφ : CofSat (DSub.comp (DSub.single r) σ) φ := cofSat_mono (DSub.single r) σ φ hσφ
        simp only [GluePer, hrφ, ↓reduceIte] at h1
        simpa only [CubPer.res_rel] using h1)
      (fun τ hτ => by
        have h1 := hbd τ hτ
        have hτrφ : CofSat (DSub.comp τ (DSub.comp (DSub.single r) σ)) φ := by
          rw [DSub.comp_assoc]
          exact cofSat_mono (DSub.comp τ (DSub.single r)) σ φ hσφ
        simp only [GluePer, hτrφ, ↓reduceIte] at h1
        simpa only [CubPer.res_rel, DSub.comp_assoc] using h1)
    have hr'φ : CofSat (DSub.comp (DSub.single r') σ) φ := cofSat_mono (DSub.single r') σ φ hσφ
    simp only [GluePer, hr'φ, ↓reduceIte]
    simpa only [CubPer.res_rel] using h0
  · -- Off the face `φ`: extract heads at any `ψ` with `¬ CofSat ψ φ`
    have hHead1Fn : ∀ {m : Nat} (ψ : DSub m d), ¬ CofSat ψ φ → ∀ {A : Ty m 0},
        SemTyAt S l A (T1.dsubst ψ) ((GluePer φ e RT RB).res ψ) →
        ∃ (α : Cof m) (G B : Ty m 0) (e' : Tm m 0),
          cofEvalId α = false ∧ TySteps S A (.glue α G e' B) ∧
          (∀ {p : Nat} (ρ : DSub p m), CofSat ρ α ↔ CofSat ρ (φ.dsubst ψ)) ∧
          (∀ {p : Nat} (ρ : DSub p m), CofSat ρ (φ.dsubst ψ) →
            SemTyAt S l (G.dsubst ρ) (G10.dsubst (DSub.comp ρ ψ)) (RT.res (DSub.comp ρ ψ))) ∧
          SemTyAt S l B (B10.dsubst ψ) (RB.res ψ) ∧
          (∀ {p : Nat} (ρ : DSub p m), CofSat ρ (φ.dsubst ψ) →
            (EquivPer (RT.res (DSub.comp ρ ψ)) (RB.res (DSub.comp ρ ψ))).rel DSub.id
              (e'.dsubst ρ) (e.dsubst (DSub.comp ρ ψ))) := by
      intro m ψ hψ A hA
      obtain ⟨φ1', _, G1', _, B1', _, e1', _, hf1', _, hs1', _, hφ1', _, hG1', _, hB1', _, he1'⟩ := hBr ψ hψ
      obtain ⟨α, G, B, e', hfα, hsA, hφα, hGG, hBB, hee⟩ := semTyAt_head_glue hA hf1' hs1' hφ1'
        (fun ρ hρ => semTyAt_refl_left (hG1' ρ hρ)) (semTyAt_refl_left hB1')
        (fun ρ hρ => (he1' ρ hρ).1)
      refine ⟨α, G, B, e', hfα, hsA, hφα, fun ρ hρ => ?_, semTyAt_trans hBB hB1', fun ρ hρ => ?_⟩
      · have h0 := semTyAt_trans (hGG ρ hρ) (hG1' ρ hρ)
        simpa only [Ty.dsubst_comp, CubPer.res_comp] using h0
      · have h0 := hee ρ hρ
        simpa only [CubPer.res_comp, Tm.dsubst_comp] using h0
    have hHead2Fn : ∀ {m : Nat} (ψ : DSub m d), ¬ CofSat ψ φ → ∀ {A : Ty m 0},
        SemTyAt S l A (T2.dsubst ψ) ((GluePer φ e RT RB).res ψ) →
        ∃ (α : Cof m) (G B : Ty m 0) (e' : Tm m 0),
          cofEvalId α = false ∧ TySteps S A (.glue α G e' B) ∧
          (∀ {p : Nat} (ρ : DSub p m), CofSat ρ α ↔ CofSat ρ (φ.dsubst ψ)) ∧
          (∀ {p : Nat} (ρ : DSub p m), CofSat ρ (φ.dsubst ψ) →
            SemTyAt S l (G.dsubst ρ) (G20.dsubst (DSub.comp ρ ψ)) (RT.res (DSub.comp ρ ψ))) ∧
          SemTyAt S l B (B20.dsubst ψ) (RB.res ψ) ∧
          (∀ {p : Nat} (ρ : DSub p m), CofSat ρ (φ.dsubst ψ) →
            (EquivPer (RT.res (DSub.comp ρ ψ)) (RB.res (DSub.comp ρ ψ))).rel DSub.id
              (e'.dsubst ρ) (e.dsubst (DSub.comp ρ ψ))) := by
      intro m ψ hψ A hA
      obtain ⟨_, φ2', _, G2', _, B2', _, e2', _, hf2', _, hs2', _, hφ2', _, hG2', _, hB2', he2'⟩ := hBr ψ hψ
      obtain ⟨α, G, B, e', hfα, hsA, hφα, hGG, hBB, hee⟩ := semTyAt_head_glue hA hf2' hs2' hφ2'
        (fun ρ hρ => semTyAt_refl_left (hG2' ρ hρ)) (semTyAt_refl_left hB2')
        (fun ρ hρ => (he2' ρ hρ).2)
      refine ⟨α, G, B, e', hfα, hsA, hφα, fun ρ hρ => ?_, semTyAt_trans hBB hB2', fun ρ hρ => ?_⟩
      · have h0 := semTyAt_trans (hGG ρ hρ) (hG2' ρ hρ)
        simpa only [Ty.dsubst_comp, CubPer.res_comp] using h0
      · have h0 := hee ρ hρ
        simpa only [CubPer.res_comp, Tm.dsubst_comp] using h0
    obtain ⟨α1, G1, B1, e1, _, _, hα1, hG1, hB1, he1⟩ := hHead1Fn σ hσφ hA1
    obtain ⟨α2, G2, B2, e2, _, _, hα2, hG2, hB2, he2⟩ := hHead2Fn σ hσφ hA2
    -- Helper: `comGlueReduct` well-typedness & boundaries at any restriction `τ : DSub m k`
    have hReductOk : ∀ {m : Nat} (τ : DSub m k)
        (α1' α2' : Cof (m + 1)) (G1' G2' B1' B2' : Ty (m + 1) 0) (e1' e2' : Tm (m + 1) 0),
        (∀ {p : Nat} (ρ : DSub p (m + 1)), CofSat ρ α1' ↔ CofSat ρ (φ.dsubst (DSub.comp (DSub.lift τ) σ))) →
        (∀ {p : Nat} (ρ : DSub p (m + 1)), CofSat ρ α2' ↔ CofSat ρ (φ.dsubst (DSub.comp (DSub.lift τ) σ))) →
        (∀ {p : Nat} (ρ : DSub p (m + 1)), CofSat ρ (φ.dsubst (DSub.comp (DSub.lift τ) σ)) →
          SemTyAt S l (G1'.dsubst ρ) (G10.dsubst (DSub.comp ρ (DSub.comp (DSub.lift τ) σ))) (RT.res (DSub.comp ρ (DSub.comp (DSub.lift τ) σ)))) →
        (∀ {p : Nat} (ρ : DSub p (m + 1)), CofSat ρ (φ.dsubst (DSub.comp (DSub.lift τ) σ)) →
          SemTyAt S l (G2'.dsubst ρ) (G20.dsubst (DSub.comp ρ (DSub.comp (DSub.lift τ) σ))) (RT.res (DSub.comp ρ (DSub.comp (DSub.lift τ) σ)))) →
        SemTyAt S l B1' (B10.dsubst (DSub.comp (DSub.lift τ) σ)) (RB.res (DSub.comp (DSub.lift τ) σ)) →
        SemTyAt S l B2' (B20.dsubst (DSub.comp (DSub.lift τ) σ)) (RB.res (DSub.comp (DSub.lift τ) σ)) →
        (∀ {p : Nat} (ρ : DSub p (m + 1)), CofSat ρ (φ.dsubst (DSub.comp (DSub.lift τ) σ)) →
          (EquivPer (RT.res (DSub.comp ρ (DSub.comp (DSub.lift τ) σ))) (RB.res (DSub.comp ρ (DSub.comp (DSub.lift τ) σ)))).rel DSub.id
            (e1'.dsubst ρ) (e.dsubst (DSub.comp ρ (DSub.comp (DSub.lift τ) σ)))) →
        (∀ {p : Nat} (ρ : DSub p (m + 1)), CofSat ρ (φ.dsubst (DSub.comp (DSub.lift τ) σ)) →
          (EquivPer (RT.res (DSub.comp ρ (DSub.comp (DSub.lift τ) σ))) (RB.res (DSub.comp ρ (DSub.comp (DSub.lift τ) σ)))).rel DSub.id
            (e2'.dsubst ρ) (e.dsubst (DSub.comp ρ (DSub.comp (DSub.lift τ) σ)))) →
        (GluePer φ e RT RB).rel (DSub.comp τ (DSub.comp (DSub.single r') σ))
          (comGlueReduct α1' G1' e1' B1' (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ))
          (comGlueReduct α2' G2' e2' B2' (r.subst τ) (r'.subst τ) (φ2.dsubst τ) (t2.dsubst (DSub.lift τ)) (b2.dsubst τ)) ∧
        (r.subst τ = r'.subst τ →
          (GluePer φ e RT RB).rel (DSub.comp τ (DSub.comp (DSub.single r') σ))
            (comGlueReduct α1' G1' e1' B1' (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ))
            (b1.dsubst τ)) ∧
        (CofSat τ φ1 →
          (GluePer φ e RT RB).rel (DSub.comp τ (DSub.comp (DSub.single r') σ))
            (comGlueReduct α1' G1' e1' B1' (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ))
            ((t1.dsubst1 r').dsubst τ)) ∧
        (CofSat (DSub.comp (DSub.lift τ) σ) φ →
          (GluePer φ e RT RB).rel (DSub.comp τ (DSub.comp (DSub.single r') σ))
            (comGlueReduct α1' G1' e1' B1' (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ))
            (.com G1' (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ))) := by
      intro m τ α1' α2' G1' G2' B1' B2' e1' e2' hα1' hα2' hG1' hG2' hB1' hB2' he1' he2'
      let ψ0 : DSub (m + 1) d := DSub.comp (DSub.lift τ) σ
      have hResG : GluePer (φ.dsubst ψ0) (e.dsubst ψ0) (RT.res ψ0) (RB.res ψ0) =
          (GluePer φ e RT RB).res ψ0 := (gluePer_res_false φ e RT RB ψ0).symm
      have hG12 : ∀ {p : Nat} (ρ : DSub p (m + 1)), CofSat ρ (φ.dsubst ψ0) →
          SemTyAt S l (G1'.dsubst ρ) (G2'.dsubst ρ) ((RT.res ψ0).res ρ) := fun ρ hρ => by
        rw [CubPer.res_comp]
        have hρ0 : CofSat (DSub.comp ρ ψ0) φ := (cofSat_dsubst ρ ψ0 φ).mp hρ
        exact semTyAt_trans (hG1' ρ hρ) (semTyAt_trans (hG0 _ hρ0) (semTyAt_sym (hG2' ρ hρ)))
      have hKanG12 : ∀ {p : Nat} (ρ : DSub p (m + 1)), CofSat ρ (φ.dsubst ψ0) →
          KanTy S l (G1'.dsubst ρ) (G2'.dsubst ρ) ((RT.res ψ0).res ρ) := fun ρ hρ => by
        rw [CubPer.res_comp]
        have hρ0 : CofSat (DSub.comp ρ ψ0) φ := (cofSat_dsubst ρ ψ0 φ).mp hρ
        exact fun {_} => kanTy_congr (hG1' ρ hρ) (hG2' ρ hρ) (hKanG0 _ hρ0)
      have hB12 : SemTyAt S l B1' B2' (RB.res ψ0) :=
        semTyAt_trans hB1' (semTyAt_trans (semTyAt_dsubst ψ0 hB0) (semTyAt_sym hB2'))
      have hKanB12 : KanTy S l B1' B2' (RB.res ψ0) :=
        kanTy_congr hB1' hB2' (kanTy_dsubst ψ0 hKanB0)
      have hRes := comGlueReduct_ok_and_faces (φ_ref := φ.dsubst ψ0) (e_ref := e.dsubst ψ0)
        (f1 := e1') (f2 := e2') hG12 hKanG12 hB12 hKanB12 hα1' hα2'
        (fun ρ hρ => by
          have h0 := he1' ρ hρ
          simpa only [CubPer.res_comp, Tm.dsubst_comp] using h0)
        (fun ρ hρ => by
          have h0 := he2' ρ hρ
          simpa only [CubPer.res_comp, Tm.dsubst_comp] using h0)
        (r := r.subst τ) (r' := r'.subst τ) (c1 := φ1.dsubst τ) (c2 := φ2.dsubst τ)
        (t1 := t1.dsubst (DSub.lift τ)) (t2 := t2.dsubst (DSub.lift τ))
        (b1 := b1.dsubst τ) (b2 := b2.dsubst τ)
        (fun ξ => by rw [cofSat_dsubst, cofSat_dsubst]; exact hφ _)
        (fun ξ hξ => by
          rw [cofSat_dsubst] at hξ
          rw [hResG, CubPer.res_rel, Tm.dsubst_comp, Tm.dsubst_comp, DSub.comp_assoc, DSub.lift_comp]
          exact ht (DSub.comp ξ τ) hξ)
        (by
          rw [hResG, CubPer.res_rel, DSub.comp_assoc, dsub_single_comp_lift, ← DSub.comp_assoc]
          exact hGv0.res τ hb)
        (fun ξ hξ => by
          rw [cofSat_dsubst] at hξ
          rw [hResG, CubPer.res_rel, ← DSub.comp_assoc ξ, DSub.comp_assoc (DSub.single _),
            dsub_single_comp_lift, ← DSub.comp_assoc, DSub.comp_assoc,
            ← Tm.dsubst1_dsubst, Tm.dsubst_comp, Tm.dsubst_comp]
          simpa only [Tm.dsubst1, Tm.dsubst_comp] using hbd (DSub.comp ξ τ) hξ)
      simp only [hResG, CubPer.res_rel, ψ0, DSub.comp_assoc, dsub_single_comp_lift] at hRes
      refine ⟨by simpa only [DSub.comp_assoc] using hRes.1,
        fun hrr => by simpa only [DSub.comp_assoc] using hRes.2.1 hrr,
        fun hφτ => ?_, fun hall => ?_⟩
      · have h0 := hRes.2.2.1 ((cofSat_dsubst DSub.id τ φ1).mpr (by rwa [DSub.id_comp]))
        rw [← Tm.dsubst1_dsubst] at h0
        simpa only [DSub.comp_assoc] using h0
      · have h0 := hRes.2.2.2 (by rw [CofSat, DSub.lift_id, hα1', cofSat_dsubst, DSub.id_comp]; exact hall)
        simpa only [DSub.comp_assoc] using h0
    -- Apply `com_from_reduct` with `w1`, `w2`
    have hFinal : ((GluePer φ e RT RB).res σ).rel (DSub.single r')
        (.com A1 r r' φ1 t1 b1) (.com A2 r r' φ2 t2 b2) := by
      refine com_from_reduct (RA := (GluePer φ e RT RB).res σ) (hGv0.res_valid σ) hφ
        (fun τ hτ => by simpa only [CubPer.res_rel] using ht τ hτ)
        (by simpa only [CubPer.res_rel] using hb)
        (fun τ hτ => by simpa only [CubPer.res_rel, DSub.comp_assoc] using hbd τ hτ)
        fun _ _ => ?_
      let w1 : Tm k 0 := comGlueReduct α1 G1 e1 B1 r r' φ1 t1 b1
      let w2 : Tm k 0 := comGlueReduct α2 G2 e2 B2 r r' φ2 t2 b2
      have hTop := hReductOk DSub.id α1 α2 G1 G2 B1 B2 e1 e2
        (fun {_} ρ => by simpa only [DSub.lift_id, DSub.id_comp] using hα1 ρ)
        (fun {_} ρ => by simpa only [DSub.lift_id, DSub.id_comp] using hα2 ρ)
        (fun {_} ρ hρ => by
          rw [DSub.lift_id, DSub.id_comp] at hρ ⊢
          exact hG1 ρ hρ)
        (fun {_} ρ hρ => by
          rw [DSub.lift_id, DSub.id_comp] at hρ ⊢
          exact hG2 ρ hρ)
        (by simpa only [DSub.lift_id, DSub.id_comp] using hB1)
        (by simpa only [DSub.lift_id, DSub.id_comp] using hB2)
        (fun {_} ρ hρ => by
          rw [DSub.lift_id, DSub.id_comp] at hρ ⊢
          exact he1 ρ hρ)
        (fun {_} ρ hρ => by
          rw [DSub.lift_id, DSub.id_comp] at hρ ⊢
          exact he2 ρ hρ)
      simp only [DSub.id_comp, DSub.lift_id, Dim.subst_id, Cof.dsubst_id, Tm.dsubst_id] at hTop
      have hRes1 := fun {m : Nat} (τ : DSub m k) =>
        hReductOk τ (α1.dsubst (DSub.lift τ)) (α2.dsubst (DSub.lift τ))
          (G1.dsubst (DSub.lift τ)) (G2.dsubst (DSub.lift τ))
          (B1.dsubst (DSub.lift τ)) (B2.dsubst (DSub.lift τ))
          (e1.dsubst (DSub.lift τ)) (e2.dsubst (DSub.lift τ))
          (fun ρ => by rw [cofSat_dsubst, hα1, cofSat_dsubst, cofSat_dsubst, DSub.comp_assoc])
          (fun ρ => by rw [cofSat_dsubst, hα2, cofSat_dsubst, cofSat_dsubst, DSub.comp_assoc])
          (fun ρ hρ => by
            rw [Ty.dsubst_comp, DSub.comp_assoc]
            rw [cofSat_dsubst, DSub.comp_assoc] at hρ
            exact hG1 (DSub.comp ρ (DSub.lift τ)) ((cofSat_dsubst _ _ _).mpr hρ))
          (fun ρ hρ => by
            rw [Ty.dsubst_comp, DSub.comp_assoc]
            rw [cofSat_dsubst, DSub.comp_assoc] at hρ
            exact hG2 (DSub.comp ρ (DSub.lift τ)) ((cofSat_dsubst _ _ _).mpr hρ))
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hB1)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hB2)
          (fun ρ hρ => by
            rw [Tm.dsubst_comp, DSub.comp_assoc]
            rw [cofSat_dsubst, DSub.comp_assoc] at hρ
            exact he1 (DSub.comp ρ (DSub.lift τ)) ((cofSat_dsubst _ _ _).mpr hρ))
          (fun ρ hρ => by
            rw [Tm.dsubst_comp, DSub.comp_assoc]
            rw [cofSat_dsubst, DSub.comp_assoc] at hρ
            exact he2 (DSub.comp ρ (DSub.lift τ)) ((cofSat_dsubst _ _ _).mpr hρ))
      refine ⟨w1, w2, by simpa only [CubPer.res_rel] using hTop.1, fun τ hrrτ => ?_, fun τ hφτ => ?_,
        fun τ hrrτ hφτ => ?_⟩
      · have h1 := (hRes1 τ).2.1 hrrτ
        have hW12 := hGv0.res τ hTop.1
        have hbτ : (GluePer φ e RT RB).rel (DSub.comp τ (DSub.comp (DSub.single r') σ)) (b1.dsubst τ) (b2.dsubst τ) := by
          have h0 := hGv0.res τ hb
          rwa [DSub.comp_assoc, dsub_comp_single, hrrτ, ← dsub_comp_single, ← DSub.comp_assoc] at h0
        simp only [w1, w2, comGlueReduct_dsubst] at hW12 ⊢
        exact ⟨by simpa only [CubPer.res_rel, DSub.comp_assoc] using hGv0.sym h1,
               by simpa only [CubPer.res_rel, DSub.comp_assoc] using hGv0.trans (hGv0.sym hbτ) (hGv0.trans (hGv0.sym h1) hW12)⟩
      · have h1 := (hRes1 τ).2.2.1 hφτ
        have hW12 := hGv0.res τ hTop.1
        have htτ : (GluePer φ e RT RB).rel (DSub.comp τ (DSub.comp (DSub.single r') σ))
            ((t1.dsubst1 r').dsubst τ) ((t2.dsubst1 r').dsubst τ) := by
          have h0 := hGv0.res (DSub.single (r'.subst τ)) (ht τ hφτ)
          rwa [DSub.comp_assoc, dsub_single_comp_lift, ← DSub.comp_assoc,
            ← Tm.dsubst1, ← Tm.dsubst1, ← Tm.dsubst1_dsubst, ← Tm.dsubst1_dsubst] at h0
        simp only [w1, w2, comGlueReduct_dsubst] at hW12 ⊢
        exact ⟨by simpa only [CubPer.res_rel, DSub.comp_assoc] using hGv0.sym h1,
               by simpa only [CubPer.res_rel, DSub.comp_assoc] using hGv0.trans (hGv0.sym htτ) (hGv0.trans (hGv0.sym h1) hW12)⟩
      · by_cases hτall : CofSat (DSub.comp (DSub.lift τ) σ) φ
        · -- Face `∀i. φ` holds: `A1[τ.lift] ~ G1[τ.lift]` and `w1[τ] ~ com G1[τ.lift] ...`, use `Steps.refl`!
          have hW1G := (hRes1 τ).2.2.2 hτall
          have hW12 := hGv0.res τ hTop.1
          simp only [comGlueReduct_dsubst] at hW12
          have hA1G : SemTyAt S l (A1.dsubst (DSub.lift τ)) (G10.dsubst (DSub.comp (DSub.lift τ) σ))
              (RT.res (DSub.comp (DSub.lift τ) σ)) := by
            have h0 := semTyAt_dsubst (DSub.lift τ) hA1
            rw [Ty.dsubst_comp, CubPer.res_comp, gluePer_res_true hτall] at h0
            exact semTyAt_trans h0 (hFace1 _ hτall)
          have hA2G : SemTyAt S l (A2.dsubst (DSub.lift τ)) (G20.dsubst (DSub.comp (DSub.lift τ) σ))
              (RT.res (DSub.comp (DSub.lift τ) σ)) := by
            have h0 := semTyAt_dsubst (DSub.lift τ) hA2
            rw [Ty.dsubst_comp, CubPer.res_comp, gluePer_res_true hτall] at h0
            exact semTyAt_trans h0 (hFace2 _ hτall)
          have hG1' : SemTyAt S l (G1.dsubst (DSub.lift τ)) (G10.dsubst (DSub.comp (DSub.lift τ) σ))
              (RT.res (DSub.comp (DSub.lift τ) σ)) := by
            have h0 := hG1 (DSub.lift τ) ((cofSat_dsubst (DSub.lift τ) σ φ).mpr hτall)
            exact h0
          have hG1G2 : SemTyAt S l (G1.dsubst (DSub.lift τ)) (G20.dsubst (DSub.comp (DSub.lift τ) σ))
              (RT.res (DSub.comp (DSub.lift τ) σ)) :=
            semTyAt_trans hG1' (hG0 _ hτall)
          have hCom1 : RT.rel (DSub.comp τ (DSub.comp (DSub.single r') σ))
              (.com (A1.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ))
              (.com (G1.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ)) := by
            have h0 := KanTy.at_id (hKanG0 _ hτall) hA1G hG1G2
              (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (φ1.dsubst τ)
              (t1.dsubst (DSub.lift τ)) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ) (b1.dsubst τ)
              (fun _ => Iff.rfl)
              (fun ξ hξ => by
                rw [cofSat_dsubst] at hξ
                have h1 := hGv0.refl_left (ht (DSub.comp ξ τ) hξ)
                have hξφ : CofSat (DSub.comp (DSub.lift (DSub.comp ξ τ)) σ) φ := by
                  rw [← DSub.lift_comp, ← DSub.comp_assoc]; exact cofSat_mono (DSub.lift ξ) _ φ hτall
                simp only [GluePer, hξφ, ↓reduceIte] at h1
                simpa only [CubPer.res_rel, Tm.dsubst_comp, DSub.lift_comp, DSub.comp_assoc] using h1)
              (by
                have h1 := hGv0.res τ (hGv0.refl_left hb)
                have hrφ : CofSat (DSub.comp τ (DSub.comp (DSub.single r) σ)) φ := by
                  rw [DSub.comp_assoc, ← dsub_single_comp_lift, ← DSub.comp_assoc]
                  exact cofSat_mono (DSub.single (r.subst τ)) _ φ hτall
                simp only [GluePer, hrφ, ↓reduceIte] at h1
                simpa only [CubPer.res_rel, DSub.comp_assoc, dsub_single_comp_lift] using h1)
              (fun ξ hξ => by
                rw [cofSat_dsubst] at hξ
                have h1 := hbd (DSub.comp ξ τ) hξ
                have hξrφ : CofSat (DSub.comp (DSub.comp ξ τ) (DSub.comp (DSub.single r) σ)) φ := by
                  rw [DSub.comp_assoc, ← dsub_single_comp_lift, ← DSub.lift_comp,
                    DSub.comp_assoc (DSub.single _), ← DSub.comp_assoc _ (DSub.lift τ) σ]
                  exact cofSat_mono (DSub.comp (DSub.single (r.subst (DSub.comp ξ τ))) (DSub.lift ξ)) _ φ hτall
                simp only [GluePer, hξrφ, ↓reduceIte] at h1
                rw [CubPer.res_rel, ← DSub.comp_assoc ξ, DSub.comp_assoc (DSub.single _),
                  dsub_single_comp_lift, ← DSub.comp_assoc, DSub.comp_assoc,
                  ← Tm.dsubst1_dsubst, Tm.dsubst_comp, Tm.dsubst_comp]
                simpa only [Tm.dsubst1, Tm.dsubst_comp] using h1)
            simpa only [CubPer.res_rel, DSub.comp_assoc, dsub_single_comp_lift] using h0
          have hCom2 : RT.rel (DSub.comp τ (DSub.comp (DSub.single r') σ))
              (.com (A1.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ))
              (.com (A2.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (φ2.dsubst τ) (t2.dsubst (DSub.lift τ)) (b2.dsubst τ)) := by
            have h0 := KanTy.at_id (hKanG0 _ hτall) hA1G hA2G
              (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (φ2.dsubst τ)
              (t1.dsubst (DSub.lift τ)) (t2.dsubst (DSub.lift τ)) (b1.dsubst τ) (b2.dsubst τ)
              (fun ξ => by rw [cofSat_dsubst, cofSat_dsubst]; exact hφ _)
              (fun ξ hξ => by
                rw [cofSat_dsubst] at hξ
                have h1 := ht (DSub.comp ξ τ) hξ
                have hξφ : CofSat (DSub.comp (DSub.lift (DSub.comp ξ τ)) σ) φ := by
                  rw [← DSub.lift_comp, ← DSub.comp_assoc]; exact cofSat_mono (DSub.lift ξ) _ φ hτall
                simp only [GluePer, hξφ, ↓reduceIte] at h1
                simpa only [CubPer.res_rel, Tm.dsubst_comp, DSub.lift_comp, DSub.comp_assoc] using h1)
              (by
                have h1 := hGv0.res τ hb
                have hrφ : CofSat (DSub.comp τ (DSub.comp (DSub.single r) σ)) φ := by
                  rw [DSub.comp_assoc, ← dsub_single_comp_lift, ← DSub.comp_assoc]
                  exact cofSat_mono (DSub.single (r.subst τ)) _ φ hτall
                simp only [GluePer, hrφ, ↓reduceIte] at h1
                simpa only [CubPer.res_rel, DSub.comp_assoc, dsub_single_comp_lift] using h1)
              (fun ξ hξ => by
                rw [cofSat_dsubst] at hξ
                have h1 := hbd (DSub.comp ξ τ) hξ
                have hξrφ : CofSat (DSub.comp (DSub.comp ξ τ) (DSub.comp (DSub.single r) σ)) φ := by
                  rw [DSub.comp_assoc, ← dsub_single_comp_lift, ← DSub.lift_comp,
                    DSub.comp_assoc (DSub.single _), ← DSub.comp_assoc _ (DSub.lift τ) σ]
                  exact cofSat_mono (DSub.comp (DSub.single (r.subst (DSub.comp ξ τ))) (DSub.lift ξ)) _ φ hτall
                simp only [GluePer, hξrφ, ↓reduceIte] at h1
                rw [CubPer.res_rel, ← DSub.comp_assoc ξ, DSub.comp_assoc (DSub.single _),
                  dsub_single_comp_lift, ← DSub.comp_assoc, DSub.comp_assoc,
                  ← Tm.dsubst1_dsubst, Tm.dsubst_comp, Tm.dsubst_comp]
                simpa only [Tm.dsubst1, Tm.dsubst_comp] using h1)
            simpa only [CubPer.res_rel, DSub.comp_assoc, dsub_single_comp_lift] using h0
          have hr'φ : CofSat (DSub.comp τ (DSub.comp (DSub.single r') σ)) φ := by
            rw [DSub.comp_assoc, ← dsub_single_comp_lift, ← DSub.comp_assoc]
            exact cofSat_mono (DSub.single (r'.subst τ)) _ φ hτall
          have hCom1G : (GluePer φ e RT RB).rel (DSub.comp τ (DSub.comp (DSub.single r') σ))
              (.com (A1.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ))
              (.com (G1.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ)) := by
            simp only [GluePer, hr'φ, ↓reduceIte]; exact hCom1
          have hCom2G : (GluePer φ e RT RB).rel (DSub.comp τ (DSub.comp (DSub.single r') σ))
              (.com (A1.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ))
              (.com (A2.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (φ2.dsubst τ) (t2.dsubst (DSub.lift τ)) (b2.dsubst τ)) := by
            simp only [GluePer, hr'φ, ↓reduceIte]; exact hCom2
          have hEq1 : (GluePer φ e RT RB).rel (DSub.comp τ (DSub.comp (DSub.single r') σ))
              (.com (A1.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ))
              (w1.dsubst τ) := by
            simp only [w1, comGlueReduct_dsubst]
            exact hGv0.trans hCom1G (hGv0.sym hW1G)
          have hEq2 : (GluePer φ e RT RB).rel (DSub.comp τ (DSub.comp (DSub.single r') σ))
              (.com (A2.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (φ2.dsubst τ) (t2.dsubst (DSub.lift τ)) (b2.dsubst τ))
              (w2.dsubst τ) := by
            simp only [w2, comGlueReduct_dsubst]
            exact hGv0.trans (hGv0.sym hCom2G) (hGv0.trans (by simpa only [w1, comGlueReduct_dsubst] using hEq1) hW12)
          exact ⟨_, _, .refl, .refl,
            by simpa only [CubPer.res_rel, DSub.comp_assoc] using hEq1,
            by simpa only [CubPer.res_rel, DSub.comp_assoc] using hEq2⟩
        · -- Off `∀i. φ`: both `A1[τ.lift]` and `A2[τ.lift]` step to `.glue` with `cofEvalId α = false`!
          have hφτ2 : ¬ CofSat τ φ2 := fun hc => hφτ ((hφ τ).mpr hc)
          have hf1 := (cofEvalId_dsubst_false_iff τ φ1).mpr hφτ
          have hf2 := (cofEvalId_dsubst_false_iff τ φ2).mpr hφτ2
          obtain ⟨α1', G1', B1', e1', hfα1', hs1', hα1', hG1', hB1', he1'⟩ :=
            hHead1Fn (DSub.comp (DSub.lift τ) σ) hτall
              (by have h0 := semTyAt_dsubst (DSub.lift τ) hA1; rwa [Ty.dsubst_comp, CubPer.res_comp] at h0)
          obtain ⟨α2', G2', B2', e2', hfα2', hs2', hα2', hG2', hB2', he2'⟩ :=
            hHead2Fn (DSub.comp (DSub.lift τ) σ) hτall
              (by have h0 := semTyAt_dsubst (DSub.lift τ) hA2; rwa [Ty.dsubst_comp, CubPer.res_comp] at h0)
          have hStep1 : Steps S (.com (A1.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ)
              (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ))
              (comGlueReduct α1' G1' e1' B1' (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ)) :=
            (steps_com_ty hrrτ hf1 hs1').trans (Steps.single (Step.com_glue _ _ _ _ _ _ _ _ _ hrrτ hf1 hfα1'))
          have hStep2 : Steps S (.com (A2.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ)
              (φ2.dsubst τ) (t2.dsubst (DSub.lift τ)) (b2.dsubst τ))
              (comGlueReduct α2' G2' e2' B2' (r.subst τ) (r'.subst τ) (φ2.dsubst τ) (t2.dsubst (DSub.lift τ)) (b2.dsubst τ)) :=
            (steps_com_ty hrrτ hf2 hs2').trans (Steps.single (Step.com_glue _ _ _ _ _ _ _ _ _ hrrτ hf2 hfα2'))
          have hRed12 := (hReductOk τ α1' α2' G1' G2' B1' B2' e1' e2' hα1' hα2' hG1' hG2' hB1' hB2' he1' he2').1
          have hRed1w := (hReductOk τ α1' (α2.dsubst (DSub.lift τ)) G1' (G2.dsubst (DSub.lift τ))
            B1' (B2.dsubst (DSub.lift τ)) e1' (e2.dsubst (DSub.lift τ))
            hα1'
            (fun ρ => by rw [cofSat_dsubst, hα2, cofSat_dsubst, cofSat_dsubst, DSub.comp_assoc])
            hG1'
            (fun ρ hρ => by
              rw [Ty.dsubst_comp, DSub.comp_assoc]
              rw [cofSat_dsubst, DSub.comp_assoc] at hρ
              exact hG2 (DSub.comp ρ (DSub.lift τ)) ((cofSat_dsubst _ _ _).mpr hρ))
            hB1'
            (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hB2)
            he1'
            (fun ρ hρ => by
              rw [Tm.dsubst_comp, DSub.comp_assoc]
              rw [cofSat_dsubst, DSub.comp_assoc] at hρ
              exact he2 (DSub.comp ρ (DSub.lift τ)) ((cofSat_dsubst _ _ _).mpr hρ))).1
          have hW12 := hGv0.res τ hTop.1
          simp only [comGlueReduct_dsubst] at hW12
          have hEq1 : (GluePer φ e RT RB).rel (DSub.comp τ (DSub.comp (DSub.single r') σ))
              (comGlueReduct α1' G1' e1' B1' (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ))
              (w1.dsubst τ) := by
            simp only [w1, comGlueReduct_dsubst]
            exact hGv0.trans hRed1w (hGv0.sym hW12)
          have hEq2 : (GluePer φ e RT RB).rel (DSub.comp τ (DSub.comp (DSub.single r') σ))
              (comGlueReduct α2' G2' e2' B2' (r.subst τ) (r'.subst τ) (φ2.dsubst τ) (t2.dsubst (DSub.lift τ)) (b2.dsubst τ))
              (w2.dsubst τ) := by
            simp only [w2, comGlueReduct_dsubst]
            exact hGv0.trans (hGv0.sym hRed12) hRed1w
          exact ⟨_, _, hStep1, hStep2,
            by simpa only [CubPer.res_rel, DSub.comp_assoc] using hEq1,
            by simpa only [CubPer.res_rel, DSub.comp_assoc] using hEq2⟩
    simpa only [CubPer.res_rel] using hFinal

/-! ## 6. `idEquiv` and Kan Composition for Universes `U l` (Angiuli et al. §2.12) -/

private theorem idEquiv_tsubst_helper {m d : Nat} (A : Ty d 0) (ψ : DSub m d)
    (y : Tm m 0) (p : Tm m 0) :
    let idFn : Tm d 0 := .lam A (.var 0)
    let fib : Ty d 1 := hfiber A.tshift A.tshift idFn.tshift (.var 0)
    let A2 : Ty d 2 := A.tshift.tshift
    let φi : Cof (d + 1) := .cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one)
    let tubeX : Tm (d + 2) 2 :=
      .split (.ceq (.var 1) .zero) (Tm.var 1).dshift.dshift
             (.ceq (.var 1) .one) (.papp (Tm.snd (.var 0)).dshift.dshift (.var 0))
    let xLine : Tm (d + 1) 2 := Tm.hcom A2.dshift .one .zero φi tubeX (Tm.var 1).dshift
    let tubeQ : Tm (d + 3) 2 :=
      .split (.ceq (.var 2) .zero) (Tm.var 1).dshift.dshift.dshift
             (.ceq (.var 2) .one) (.papp (Tm.snd (.var 0)).dshift.dshift.dshift (.var 0))
    let qSq : Tm (d + 2) 2 := Tm.hcom A2.dshift.dshift .one (.var 0) φi.dshift tubeQ (Tm.var 1).dshift.dshift
    let body : Tm d 1 :=
      .pair (.pair (.var 0) (.plam (Tm.var 0).dshift)) (.lam fib (.plam (.pair xLine (.plam qSq))))
    let φi' : Cof (m + 1) := .cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one)
    let tubeX' : Tm (m + 2) 0 :=
      .split (.ceq (.var 1) .zero) y.dshift.dshift
             (.ceq (.var 1) .one) (.papp (Tm.snd p).dshift.dshift (.var 0))
    let xLine' : Tm (m + 1) 0 := Tm.hcom (A.dsubst ψ).dshift .one .zero φi' tubeX' y.dshift
    let tubeQ' : Tm (m + 3) 0 :=
      .split (.ceq (.var 2) .zero) y.dshift.dshift.dshift
             (.ceq (.var 2) .one) (.papp (Tm.snd p).dshift.dshift.dshift (.var 0))
    let qSq' : Tm (m + 2) 0 := Tm.hcom (A.dsubst ψ).dshift.dshift .one (.var 0) φi'.dshift tubeQ' y.dshift.dshift
    (((body.dsubst ψ).tsubst1 y) =
      .pair (.pair y (.plam y.dshift))
        (.lam (hfiber (A.dsubst ψ) (A.dsubst ψ) ((Tm.lam A (.var 0)).dsubst ψ) y)
          ((Tm.plam (.pair xLine (.plam qSq))).dsubst ψ |>.tsubst (TSub.lift (TSub.single y))))) ∧
    ((((Tm.plam (.pair xLine (.plam qSq))).dsubst ψ).tsubst (TSub.lift (TSub.single y))).tsubst1 p =
      .plam (.pair xLine' (.plam qSq'))) := by
  have hTy2 : ∀ (k : Nat) (σ : DSub k d) (γ : TSub k 0 2),
      ((A.tshift.tshift).dsubst σ).tsubst γ = A.dsubst σ := by
    intro k σ γ
    rw [Ty.tshift, Ty.tshift, Ty.dsubst_tren_comm, Ty.dsubst_tren_comm, Ty.tsubst_tren, Ty.tsubst_tren]
    have h0 : (fun x : Fin 0 => γ (TRen.shift (TRen.shift x))) = TSub.id := by funext x; exact Fin.elim0 x
    rw [h0, Ty.tsubst_id]
  have hPair : ∀ (k : Nat) (σ : DSub k m),
      TSub.dsubst σ (TSub.comp (TSub.single p) (TSub.lift (TSub.single y))) =
      TSub.pair2 (y.dsubst σ) (p.dsubst σ) := by
    intro k σ
    funext x
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun z => Fin.elim0 z) j) x
    · rfl
    · simp only [TSub.dsubst, TSub.comp, TSub.lift, TSub.single, TSub.pair2,
        Fin.cases_succ, Fin.cases_zero]
      change Tm.dsubst σ (y.tshift.tsubst1 p) = Tm.dsubst σ y
      rw [Tm.tsubst1_tshift]
  have hFib : ((hfiber A.tshift A.tshift (Tm.lam A (.var 0)).tshift (.var 0)).dsubst ψ).tsubst1 y =
      hfiber (A.dsubst ψ) (A.dsubst ψ) ((Tm.lam A (.var 0)).dsubst ψ) y := by
    simp only [hfiber_dsubst, Ty.tsubst1, hfiber_tsubst, Tm.dsubst, Tm.tsubst, TSub.single, Fin.cases_zero]
    rw [← Ty.tsubst1, ← Tm.tsubst1, tm_tshift_dsubst_tsubst1_k,
      Ty.tshift, Ty.dsubst_tren_comm, ← Ty.tshift, Ty.tsubst1_tshift]
    rfl
  refine ⟨?_, ?_⟩
  · simp only [Tm.dsubst, Tm.tsubst1, Tm.tsubst, TSub.single, Fin.cases_zero, hFib]
    rfl
  · rw [Tm.tsubst1, Tm.tsubst_comp]
    have h0 : TSub.dshift (TSub.comp (TSub.single p) (TSub.lift (TSub.single y))) =
        TSub.pair2 y.dshift p.dshift := hPair (m + 1) DSub.shift
    have h1 : (TSub.pair2 y.dshift p.dshift).dshift = TSub.pair2 y.dshift.dshift p.dshift.dshift := by
      funext x; refine Fin.cases rfl (fun j => Fin.cases rfl (fun z => Fin.elim0 z) j) x
    have h2 : (TSub.pair2 y.dshift.dshift p.dshift.dshift).dshift =
        TSub.pair2 y.dshift.dshift.dshift p.dshift.dshift.dshift := by
      funext x; refine Fin.cases rfl (fun j => Fin.cases rfl (fun z => Fin.elim0 z) j) x
    have hTyX : ((((A.tshift.tshift).dshift).dshift).dsubst (DSub.lift (DSub.lift ψ))).tsubst
        (TSub.pair2 y.dshift.dshift p.dshift.dshift) = (A.dsubst ψ).dshift.dshift := by
      rw [Ty.dshift, Ty.dshift, Ty.dsubst_comp, Ty.dsubst_comp, hTy2,
        ← Ty.dsubst_comp, ← Ty.dsubst_comp, ← Ty.dshift, ← Ty.dshift,
        ← Ty.dshift_dsubst, ← Ty.dshift_dsubst]
    have hTyQ : (((((A.tshift.tshift).dshift).dshift).dshift).dsubst (DSub.lift (DSub.lift (DSub.lift ψ)))).tsubst
        (TSub.pair2 y.dshift.dshift.dshift p.dshift.dshift.dshift) = (A.dsubst ψ).dshift.dshift.dshift := by
      rw [Ty.dshift, Ty.dshift, Ty.dshift, Ty.dsubst_comp, Ty.dsubst_comp, Ty.dsubst_comp, hTy2,
        ← Ty.dsubst_comp, ← Ty.dsubst_comp, ← Ty.dsubst_comp, ← Ty.dshift, ← Ty.dshift, ← Ty.dshift,
        ← Ty.dshift_dsubst, ← Ty.dshift_dsubst, ← Ty.dshift_dsubst]
    have hv1 : Dim.subst (DSub.lift (DSub.lift ψ)) (.var 1) = .var 1 := rfl
    have hv1s : Dim.subst (DSub.lift (DSub.lift ψ)) (Dim.subst DSub.shift (.var 0)) =
        Dim.subst DSub.shift (.var 0) := rfl
    have hv2 : Dim.subst (DSub.lift (DSub.lift (DSub.lift ψ))) (.var 2) = .var 2 := rfl
    have hv0a : Dim.subst (DSub.lift ψ) (.var 0) = .var 0 := rfl
    have hv0b : Dim.subst (DSub.lift (DSub.lift ψ)) (.var 0) = .var 0 := rfl
    have hv0c : Dim.subst (DSub.lift (DSub.lift (DSub.lift ψ))) (.var 0) = .var 0 := rfl
    simp only [Tm.hcom, Tm.dsubst, Cof.dsubst, Cof.dshift, Tm.tsubst, Dim.subst_zero, Dim.subst_one,
      hv1, hv1s, hv2, hv0a, hv0b, hv0c, h0, h1, h2, hTyX, hTyQ]
    rfl

/-- Semantic `idEquiv`: for any Kan type `A1 ~ A2`, `idEquiv A1 ~ idEquiv A2` in `EquivPer RA RA`. -/
theorem idEquiv_ok {S : Sig} {l d : Nat} {A1 A2 : Ty d 0} {RA : CubPer d}
    (hA : SemTyAt S l A1 A2 RA) (hKanA : KanTy S l A1 A2 RA) :
    (EquivPer RA RA).rel DSub.id (idEquiv A1) (idEquiv A2) := by
  have hAv := semTyAt_valid hA
  let idFn1 : Tm d 0 := .lam A1 (.var 0)
  let idFn2 : Tm d 0 := .lam A2 (.var 0)
  have hPiV : PerValid S (PiPer RA ⟨fun {_} ψ _ t1 t2 => RA.rel ψ t1 t2⟩) := perValid_arrow hAv hAv
  have hIdFn : (PiPer RA ⟨fun {_} ψ _ t1 t2 => RA.rel ψ t1 t2⟩).rel DSub.id idFn1 idFn2 := by
    refine lam_ok (fun {_} ρ {a1 _} _ => by
      have hEq : (FamPer.mk fun {_} ψ _ t1 t2 => RA.rel ψ t1 t2).at ρ a1 = RA.res ρ := rfl
      rw [hEq]; exact hAv.res_valid ρ) fun {_} ψ {a1 a2} ha => ?_
    simpa only [FamPer.at_rel, Tm.dsubst, Tm.tsubst1, Tm.tsubst, TSub.single, Fin.cases_zero,
      DSub.comp_id, DSub.id_comp] using ha
  have hIdBeta : ∀ {k : Nat} (ψ : DSub k d) {a : Tm k 0}, RA.rel ψ a a →
      RA.rel ψ (.app (idFn1.dsubst ψ) a) a := fun {_} ψ {a} ha => by
    have h0 := app_lam_eq (hAv.res_valid ψ) (ψ := DSub.id) (A := A1.dsubst ψ) (t := .var 0) (a := a)
      (by simpa only [CubPer.res_rel, DSub.id_comp, Tm.tsubst1, Tm.tsubst, TSub.single, Fin.cases_zero] using ha)
    simpa only [idFn1, Tm.dsubst, Tm.tsubst1, Tm.tsubst, TSub.single, Fin.cases_zero,
      CubPer.res_rel, DSub.id_comp] using h0
  have hAtEq : ∀ {k : Nat} (ψ : DSub k d) (f : Tm k 0),
      (FamPer.mk fun {_} ψ fn t1 t2 =>
        (IsEquivPer (RA.res ψ) (RA.res ψ) fn).rel DSub.id t1 t2).at ψ f =
      IsEquivPer (RA.res ψ) (RA.res ψ) f := by
    intro k ψ f; ext m τ u1 u2
    rw [FamPer.at_rel, ← CubPer.res_rel_id, isEquivPer_res, CubPer.res_comp]
  have hAtContr : ∀ {k : Nat} (ψ : DSub k d) (b : Tm k 0),
      (FamPer.mk fun {_} ψ b t1 t2 =>
        (IsContrPer (HfiberPer (RA.res ψ) (RA.res ψ) (idFn1.dsubst ψ) b)).rel DSub.id t1 t2).at ψ b =
      IsContrPer (HfiberPer (RA.res ψ) (RA.res ψ) (idFn1.dsubst ψ) b) := by
    intro k ψ b; ext m τ u1 u2
    rw [FamPer.at_rel, ← CubPer.res_rel_id, isContrPer_res, hfiberPer_res, CubPer.res_comp, Tm.dsubst_comp]
  have hEqValid : ∀ {k : Nat} {ψ : DSub k d} {f1 f2 : Tm k 0},
      (PiPer RA ⟨fun {_} ψ _ t1 t2 => RA.rel ψ t1 t2⟩).rel ψ f1 f2 →
      PerValid S ((FamPer.mk fun {_} ψ fn t1 t2 =>
        (IsEquivPer (RA.res ψ) (RA.res ψ) fn).rel DSub.id t1 t2).at ψ f1) := by
    intro k ψ f1 f2 hf
    rw [hAtEq]
    refine perValid_isEquiv (hAv.res_valid ψ) (hAv.res_valid ψ) fun τ a1 a2 ha => ?_
    have h1 := hf τ a1 a1 (hAv.refl_left (by simpa only [CubPer.res_rel, DSub.comp_id] using ha))
    have h2 := hf τ a2 a1 (hAv.sym (by simpa only [CubPer.res_rel, DSub.comp_id] using ha))
    simpa only [CubPer.res_rel, DSub.comp_id] using hAv.trans h1 (hAv.sym h2)
  have hEqCongr : ∀ {k : Nat} {ψ : DSub k d} {f1 f2 : Tm k 0},
      (PiPer RA ⟨fun {_} ψ _ t1 t2 => RA.rel ψ t1 t2⟩).rel ψ f1 f2 →
      (FamPer.mk fun {_} ψ fn t1 t2 =>
        (IsEquivPer (RA.res ψ) (RA.res ψ) fn).rel DSub.id t1 t2).at ψ f1 =
      (FamPer.mk fun {_} ψ fn t1 t2 =>
        (IsEquivPer (RA.res ψ) (RA.res ψ) fn).rel DSub.id t1 t2).at ψ f2 := by
    intro k ψ f1 f2 hf
    rw [hAtEq, hAtEq]
    apply CubPer.eq_of_iff; intro m τ e1 e2; simp only [IsEquivPer, PiPer]
    have hfib : ∀ {p : Nat} (ρ : DSub p m) (b : Tm p 0),
        HfiberPer ((RA.res ψ).res (DSub.comp ρ τ)) ((RA.res ψ).res (DSub.comp ρ τ)) (f1.dsubst (DSub.comp ρ τ)) b =
        HfiberPer ((RA.res ψ).res (DSub.comp ρ τ)) ((RA.res ψ).res (DSub.comp ρ τ)) (f2.dsubst (DSub.comp ρ τ)) b := by
      intro p ρ b
      refine hfiberPer_eq_fn ((hAv.res_valid ψ).res_valid _) ((hAv.res_valid ψ).res_valid _) fun η a1 a2 ha => ?_
      have h0 := hf (DSub.comp η (DSub.comp ρ τ)) a1 a2 (by simpa only [CubPer.res_rel, DSub.comp_id, DSub.comp_assoc] using ha)
      simpa only [CubPer.res_rel, DSub.comp_id, DSub.comp_assoc, Tm.dsubst_comp] using h0
    constructor <;> intro h p ρ b1 b2 hb
    · rw [← hfib ρ b1]; exact h ρ b1 b2 hb
    · rw [hfib ρ b1]; exact h ρ b1 b2 hb
  refine pair_ok hPiV hEqValid hEqCongr hIdFn ?_
  rw [hAtEq, CubPer.res_id]
  -- Now prove `IsEquivPer RA RA idFn1` for the second component `.lam A1 ... ~ .lam A2 ...`
  have hContrV : ∀ {k : Nat} {ψ : DSub k d} {b1 b2 : Tm k 0}, RA.rel ψ b1 b2 →
      PerValid S ((FamPer.mk fun {_} ψ b t1 t2 =>
        (IsContrPer (HfiberPer (RA.res ψ) (RA.res ψ) (idFn1.dsubst ψ) b)).rel DSub.id t1 t2).at ψ b1) := by
    intro k ψ b1 _ _
    rw [hAtContr]
    refine perValid_isContr (perValid_hfiber (hAv.res_valid ψ) (hAv.res_valid ψ) fun τ a1 a2 ha => ?_)
    have ha' : RA.rel (DSub.comp τ ψ) a1 a2 := by simpa only [CubPer.res_rel, DSub.comp_id] using ha
    have h1 := hAv.trans (hIdBeta _ (hAv.refl_left ha')) (hAv.trans ha' (hAv.sym (hIdBeta _ (hAv.refl_right ha'))))
    simpa only [CubPer.res_rel, DSub.comp_id, Tm.dsubst_comp] using h1
  intro k0
  refine lam_ok hContrV (fun {k} ψ {y1 y2} hy => ?_) (m := k0)
  rw [DSub.comp_id] at hy
  rw [hAtContr]
  have hSub1 := (idEquiv_tsubst_helper A1 ψ y1 y1).1
  have hSub2 := (idEquiv_tsubst_helper A2 ψ y2 y2).1
  rw [hSub1, hSub2]
  let RF : CubPer k := HfiberPer (RA.res ψ) (RA.res ψ) (idFn1.dsubst ψ) y1
  have hIdFnψ : (PiPer (RA.res ψ) ⟨fun {_} τ _ t1 t2 => (RA.res ψ).rel τ t1 t2⟩).rel DSub.id
      (idFn1.dsubst ψ) (idFn1.dsubst ψ) := fun τ a1 a2 ha => by
    have h0 := hIdFn (DSub.comp τ ψ) a1 a2 (by simpa only [CubPer.res_rel, DSub.comp_id, DSub.comp_assoc] using ha)
    have h1 := hAv.trans (hIdBeta (DSub.comp τ ψ) (hAv.refl_left (by simpa only [CubPer.res_rel, DSub.comp_id, DSub.comp_assoc] using ha)))
      (hAv.trans (by simpa only [CubPer.res_rel, DSub.comp_id, DSub.comp_assoc] using ha)
        (hAv.sym (hIdBeta (DSub.comp τ ψ) (hAv.refl_right (by simpa only [CubPer.res_rel, DSub.comp_id, DSub.comp_assoc] using ha)))))
    simpa only [CubPer.res_rel, DSub.comp_id, DSub.comp_assoc, Tm.dsubst_comp] using h1
  have hRFv : PerValid S RF := perValid_hfiber (hAv.res_valid ψ) (hAv.res_valid ψ) hIdFnψ
  -- Center of contraction: `.pair y1 (.plam y1.dshift) ~ .pair y2 (.plam y2.dshift)` in `RF`
  have hRFAt : ∀ {m : Nat} (τ : DSub m k) (x : Tm m 0),
      (FamPer.mk fun {_} τ x t1 t2 =>
        (PathPPer ((RA.res ψ).res τ).dshift (.app ((idFn1.dsubst ψ).dsubst τ) x) (y1.dsubst τ)).rel DSub.id t1 t2).at τ x =
      PathPPer ((RA.res ψ).res τ).dshift (.app ((idFn1.dsubst ψ).dsubst τ) x) (y1.dsubst τ) := by
    intro m τ x; ext p ρ u1 u2
    simp only [FamPer.at_rel, PathPPer, CubPer.res_rel, DSub.comp_assoc, dsubExt_shift,
      Tm.dsubst_comp, DSub.comp_id, DSub.id_comp, Tm.dsubst_id, Tm.dsubst]
  have hRFBv : ∀ {m : Nat} {τ : DSub m k} {x1 x2 : Tm m 0}, (RA.res ψ).rel τ x1 x2 →
      PerValid S ((FamPer.mk fun {_} τ x t1 t2 =>
        (PathPPer ((RA.res ψ).res τ).dshift (.app ((idFn1.dsubst ψ).dsubst τ) x) (y1.dsubst τ)).rel DSub.id t1 t2).at τ x1) :=
    fun {_ _ _ _} _ => by rw [hRFAt]; exact perValid_pathP (((hAv.res_valid ψ).res_valid _).res_valid DSub.shift)
  have hRFBeq : ∀ {m : Nat} {τ : DSub m k} {x1 x2 : Tm m 0}, (RA.res ψ).rel τ x1 x2 →
      (FamPer.mk fun {_} τ x t1 t2 =>
        (PathPPer ((RA.res ψ).res τ).dshift (.app ((idFn1.dsubst ψ).dsubst τ) x) (y1.dsubst τ)).rel DSub.id t1 t2).at τ x1 =
      (FamPer.mk fun {_} τ x t1 t2 =>
        (PathPPer ((RA.res ψ).res τ).dshift (.app ((idFn1.dsubst ψ).dsubst τ) x) (y1.dsubst τ)).rel DSub.id t1 t2).at τ x2 := by
    intro m τ x1 x2 hx
    rw [hRFAt, hRFAt]
    have h0 := hIdFnψ τ x1 x2 (by rwa [DSub.comp_id])
    exact pathPPer_eq_left (((hAv.res_valid ψ).res_valid τ).res_valid DSub.shift)
      (by simpa only [CubPer.res_rel, DSub.single_shift, DSub.id_comp, DSub.comp_id] using h0)
  have hCenter : RF.rel DSub.id (.pair y1 (.plam y1.dshift)) (.pair y2 (.plam y2.dshift)) := by
    refine pair_ok (hAv.res_valid ψ) hRFBv hRFBeq (by simpa only [CubPer.res_rel, DSub.id_comp] using hy) ?_
    rw [hRFAt]
    refine plam_ok (((hAv.res_valid ψ).res_valid DSub.id).res_valid DSub.shift) ?_ ?_ ?_
    · simpa only [CubPer.res_rel, DSub.lift_id, DSub.id_comp, DSub.comp_id, Tm.dshift] using hAv.res DSub.shift hy
    · have h0 := hIdBeta ψ (hAv.refl_left hy)
      simpa only [CubPer.res_rel, dsubExt_id, DSub.single_shift, DSub.id_comp, Tm.dsubst1_dshift,
        Tm.dsubst_id] using hAv.sym h0
    · simpa only [CubPer.res_rel, dsubExt_id, DSub.single_shift, DSub.id_comp, Tm.dsubst1_dshift,
        Tm.dsubst_id] using hAv.refl_left hy
  -- Pair with the contraction homotopy `.lam (hfiber ...) ...`
  have hICAt : ∀ {m : Nat} (τ : DSub m k) (c : Tm m 0),
      (FamPer.mk fun {_} τ c t1 t2 =>
        (PiPer (RF.res τ) ⟨fun {_} ρ x u1 u2 =>
          (PathPPer ((RF.res τ).res ρ).dshift (c.dsubst ρ) x).rel DSub.id u1 u2⟩).rel DSub.id t1 t2).at τ c =
      PiPer (RF.res τ) ⟨fun {_} ρ x u1 u2 =>
        (PathPPer ((RF.res τ).res ρ).dshift (c.dsubst ρ) x).rel DSub.id u1 u2⟩ := by
    intro m τ c; ext p ρ f1 f2
    simp only [FamPer.at_rel, PiPer, PathPPer, CubPer.res_rel, DSub.comp_assoc, dsubExt_shift,
      Tm.dsubst_comp, DSub.comp_id, DSub.id_comp, Tm.dsubst_id]
  have hICBv : ∀ {m : Nat} {τ : DSub m k} {c1 c2 : Tm m 0}, RF.rel τ c1 c2 →
      PerValid S ((FamPer.mk fun {_} τ c t1 t2 =>
        (PiPer (RF.res τ) ⟨fun {_} ρ x u1 u2 =>
          (PathPPer ((RF.res τ).res ρ).dshift (c.dsubst ρ) x).rel DSub.id u1 u2⟩).rel DSub.id t1 t2).at τ c1) := by
    intro m τ c1 _ _
    rw [hICAt]
    refine perValid_pi (hRFv.res_valid τ) (fun {_} ρ {x1 _} _ => ?_) (fun {_} ρ {x1 x2} hx => ?_)
    · have hEqP : (FamPer.mk fun {_} ρ x u1 u2 =>
          (PathPPer ((RF.res τ).res ρ).dshift (c1.dsubst ρ) x).rel DSub.id u1 u2).at ρ x1 =
          PathPPer ((RF.res τ).res ρ).dshift (c1.dsubst ρ) x1 := by
        ext q η u1 u2; simp only [FamPer.at_rel, PathPPer, CubPer.res_rel, DSub.comp_assoc, dsubExt_shift,
          Tm.dsubst_comp, DSub.comp_id, DSub.id_comp, Tm.dsubst_id]
      rw [hEqP]; exact perValid_pathP (((hRFv.res_valid τ).res_valid ρ).res_valid DSub.shift)
    · have hEqP : ∀ x, (FamPer.mk fun {_} ρ x u1 u2 =>
          (PathPPer ((RF.res τ).res ρ).dshift (c1.dsubst ρ) x).rel DSub.id u1 u2).at ρ x =
          PathPPer ((RF.res τ).res ρ).dshift (c1.dsubst ρ) x := fun x => by
        ext q η u1 u2; simp only [FamPer.at_rel, PathPPer, CubPer.res_rel, DSub.comp_assoc, dsubExt_shift,
          Tm.dsubst_comp, DSub.comp_id, DSub.id_comp, Tm.dsubst_id]
      rw [hEqP x1, hEqP x2]
      exact pathPPer_eq_right (((hRFv.res_valid τ).res_valid ρ).res_valid DSub.shift)
        (by simpa only [CubPer.res_rel, DSub.single_shift, DSub.id_comp] using hx)
  have hICBeq : ∀ {m : Nat} {τ : DSub m k} {c1 c2 : Tm m 0}, RF.rel τ c1 c2 →
      (FamPer.mk fun {_} τ c t1 t2 =>
        (PiPer (RF.res τ) ⟨fun {_} ρ x u1 u2 =>
          (PathPPer ((RF.res τ).res ρ).dshift (c.dsubst ρ) x).rel DSub.id u1 u2⟩).rel DSub.id t1 t2).at τ c1 =
      (FamPer.mk fun {_} τ c t1 t2 =>
        (PiPer (RF.res τ) ⟨fun {_} ρ x u1 u2 =>
          (PathPPer ((RF.res τ).res ρ).dshift (c.dsubst ρ) x).rel DSub.id u1 u2⟩).rel DSub.id t1 t2).at τ c2 := by
    intro m τ c1 c2 hc
    rw [hICAt, hICAt]
    apply CubPer.eq_of_iff; intro p ρ f1 f2; simp only [PiPer]
    have hpeq : ∀ {q : Nat} (η : DSub q p) (x : Tm q 0),
        PathPPer ((RF.res τ).res (DSub.comp η ρ)).dshift (c1.dsubst (DSub.comp η ρ)) x =
        PathPPer ((RF.res τ).res (DSub.comp η ρ)).dshift (c2.dsubst (DSub.comp η ρ)) x := fun η x =>
      pathPPer_eq_left (((hRFv.res_valid τ).res_valid (DSub.comp η ρ)).res_valid DSub.shift)
        (by simpa only [CubPer.res_rel, DSub.single_shift, DSub.id_comp, DSub.comp_assoc] using hRFv.res (DSub.comp η ρ) hc)
    constructor <;> intro h q η x1 x2 hx
    · rw [← hpeq η x1]; exact h η x1 x2 hx
    · rw [hpeq η x1]; exact h η x1 x2 hx
  refine pair_ok hRFv hICBv hICBeq hCenter ?_
  rw [hICAt, CubPer.res_id]
  have hEqP : ∀ {m : Nat} (τ : DSub m k) (x : Tm m 0),
      (FamPer.mk fun {_} τ x u1 u2 =>
        (PathPPer (RF.res τ).dshift ((Tm.pair y1 (.plam y1.dshift)).dsubst τ) x).rel DSub.id u1 u2).at τ x =
      PathPPer (RF.res τ).dshift ((Tm.pair y1 (.plam y1.dshift)).dsubst τ) x := by
    intro m τ x; ext p ρ u1 u2
    simp only [FamPer.at_rel, PathPPer, CubPer.res_rel, DSub.comp_assoc, dsubExt_shift,
      Tm.dsubst_comp, DSub.comp_id, DSub.id_comp, Tm.dsubst_id]
  intro m0
  refine lam_ok
    (fun {_} τ {x1 _} _ => by rw [hEqP]; exact perValid_pathP ((hRFv.res_valid τ).res_valid DSub.shift))
    (fun {m} τ {p1 p2} hp => ?_) (m := m0)
  rw [DSub.comp_id] at hp
  rw [hEqP]
  let ψ' : DSub m d := DSub.comp τ ψ
  let y1' : Tm m 0 := y1.dsubst τ
  let y2' : Tm m 0 := y2.dsubst τ
  have hy' : RA.rel ψ' y1' y2' := hAv.res τ hy
  -- Rewrite the substituted `lam` bodies into `plam (.pair xLine' (.plam qSq'))`
  have hLamSub : ∀ (A : Ty d 0) (y : Tm k 0) (p : Tm m 0),
      let idFn : Tm d 0 := .lam A (.var 0)
      let A2 : Ty d 2 := A.tshift.tshift
      let φi : Cof (d + 1) := .cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one)
      let tubeX : Tm (d + 2) 2 :=
        .split (.ceq (.var 1) .zero) (Tm.var 1).dshift.dshift
               (.ceq (.var 1) .one) (.papp (Tm.snd (.var 0)).dshift.dshift (.var 0))
      let xLine : Tm (d + 1) 2 := Tm.hcom A2.dshift .one .zero φi tubeX (Tm.var 1).dshift
      let tubeQ : Tm (d + 3) 2 :=
        .split (.ceq (.var 2) .zero) (Tm.var 1).dshift.dshift.dshift
               (.ceq (.var 2) .one) (.papp (Tm.snd (.var 0)).dshift.dshift.dshift (.var 0))
      let qSq : Tm (d + 2) 2 := Tm.hcom A2.dshift.dshift .one (.var 0) φi.dshift tubeQ (Tm.var 1).dshift.dshift
      let φi' : Cof (m + 1) := .cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one)
      let tubeX' : Tm (m + 2) 0 :=
        .split (.ceq (.var 1) .zero) (y.dsubst τ).dshift.dshift
               (.ceq (.var 1) .one) (.papp (Tm.snd p).dshift.dshift (.var 0))
      let xLine' : Tm (m + 1) 0 := Tm.hcom (A.dsubst ψ').dshift .one .zero φi' tubeX' (y.dsubst τ).dshift
      let tubeQ' : Tm (m + 3) 0 :=
        .split (.ceq (.var 2) .zero) (y.dsubst τ).dshift.dshift.dshift
               (.ceq (.var 2) .one) (.papp (Tm.snd p).dshift.dshift.dshift (.var 0))
      let qSq' : Tm (m + 2) 0 := Tm.hcom (A.dsubst ψ').dshift.dshift .one (.var 0) φi'.dshift tubeQ' (y.dsubst τ).dshift.dshift
      (((((Tm.plam (.pair xLine (.plam qSq))).dsubst ψ).tsubst (TSub.lift (TSub.single y))).dsubst τ).tsubst1 p) =
      .plam (.pair xLine' (.plam qSq')) := by
    intro A y p
    dsimp only
    rw [Tm.tsubst_dsubst_comm, Tm.dsubst_comp]
    have hL : TSub.dsubst τ (TSub.lift (TSub.single y)) = TSub.lift (TSub.single (y.dsubst τ)) := by
      funext x; refine Fin.cases rfl (fun j => Fin.cases ?_ (fun z => Fin.elim0 z) j) x
      simp only [TSub.dsubst, TSub.lift, TSub.single, Fin.cases_succ, Fin.cases_zero,
        Tm.dsubst_tren_comm]
    rw [hL]
    exact (idEquiv_tsubst_helper A ψ' (y.dsubst τ) p).2
  rw [hLamSub A1 y1 p1, hLamSub A2 y2 p2]
  -- Define `qSq1`, `qSq2`, `xLine1`, `xLine2`
  let φi : Cof (m + 1) := .cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one)
  let tubeX1 : Tm (m + 2) 0 :=
    .split (.ceq (.var 1) .zero) y1'.dshift.dshift
           (.ceq (.var 1) .one) (.papp (Tm.snd p1).dshift.dshift (.var 0))
  let tubeX2 : Tm (m + 2) 0 :=
    .split (.ceq (.var 1) .zero) y2'.dshift.dshift
           (.ceq (.var 1) .one) (.papp (Tm.snd p2).dshift.dshift (.var 0))
  let xLine1 : Tm (m + 1) 0 := Tm.hcom (A1.dsubst ψ').dshift .one .zero φi tubeX1 y1'.dshift
  let xLine2 : Tm (m + 1) 0 := Tm.hcom (A2.dsubst ψ').dshift .one .zero φi tubeX2 y2'.dshift
  let tubeQ1 : Tm (m + 3) 0 :=
    .split (.ceq (.var 2) .zero) y1'.dshift.dshift.dshift
           (.ceq (.var 2) .one) (.papp (Tm.snd p1).dshift.dshift.dshift (.var 0))
  let tubeQ2 : Tm (m + 3) 0 :=
    .split (.ceq (.var 2) .zero) y2'.dshift.dshift.dshift
           (.ceq (.var 2) .one) (.papp (Tm.snd p2).dshift.dshift.dshift (.var 0))
  let qSq1 : Tm (m + 2) 0 := Tm.hcom (A1.dsubst ψ').dshift.dshift .one (.var 0) φi.dshift tubeQ1 y1'.dshift.dshift
  let qSq2 : Tm (m + 2) 0 := Tm.hcom (A2.dsubst ψ').dshift.dshift .one (.var 0) φi.dshift tubeQ2 y2'.dshift.dshift
  -- Notice `qSq_i.dsubst1 .zero = xLine_i`!
  have hQ0 : ∀ (A : Ty d 0) (y' p : Tm m 0),
      (Tm.hcom (A.dsubst ψ').dshift.dshift .one (.var 0) φi.dshift
        (.split (.ceq (.var 2) .zero) y'.dshift.dshift.dshift
                (.ceq (.var 2) .one) (.papp (Tm.snd p).dshift.dshift.dshift (.var 0)))
        y'.dshift.dshift).dsubst1 .zero =
      Tm.hcom (A.dsubst ψ').dshift .one .zero φi
        (.split (.ceq (.var 1) .zero) y'.dshift.dshift
                (.ceq (.var 1) .one) (.papp (Tm.snd p).dshift.dshift (.var 0)))
        y'.dshift := by
    intro A y' p
    have hD3 : (DSub.comp (DSub.lift (DSub.single .zero))
        (DSub.comp DSub.shift (DSub.comp DSub.shift DSub.shift)) : DSub (m + 2) m) =
        DSub.comp DSub.shift DSub.shift := by
      funext i; rfl
    have hD2 : (DSub.comp (DSub.single .zero) (DSub.comp DSub.shift DSub.shift) : DSub (m + 1) m) = DSub.shift := by
      rw [DSub.comp_assoc, DSub.single_shift, DSub.id_comp]
    have hA' : (((A.dsubst ψ').dshift.dshift.dshift).dsubst (DSub.lift (DSub.single .zero))) =
        (A.dsubst ψ').dshift.dshift := by
      generalize A.dsubst ψ' = B
      simp only [Ty.dshift, Ty.dsubst_comp, hD3]
    have hT' : ∀ t : Tm m 0, (t.dshift.dshift.dshift).dsubst (DSub.lift (DSub.single .zero)) = t.dshift.dshift := by
      intro t; simp only [Tm.dshift, Tm.dsubst_comp, hD3]
    have hY' : (y'.dshift.dshift).dsubst (DSub.single .zero) = y'.dshift := by
      simp only [Tm.dshift, Tm.dsubst_comp, hD2]
    have hC' : φi.dshift.dsubst (DSub.single .zero) = φi := by
      simp only [Cof.dshift, Cof.dsubst_comp, DSub.single_shift, Cof.dsubst_id]
    have hv0 : Dim.subst (DSub.single (.zero : Dim (m + 1))) (.var 0) = .zero := rfl
    have hv2 : Dim.subst (DSub.lift (DSub.single (.zero : Dim (m + 1)))) (.var 2) = .var 1 := rfl
    have hv0l : Dim.subst (DSub.lift (DSub.single (.zero : Dim (m + 1)))) (.var 0) = .var 0 := rfl
    simp only [Tm.hcom, Tm.dsubst1, Tm.dsubst, Cof.dsubst, Dim.subst_zero, Dim.subst_one,
      hv0, hv2, hv0l, hA', hT', hY', hC']
  -- Step A: `qSq1 ~ qSq2` in `RA` at `DSub.comp DSub.shift (DSub.comp DSub.shift ψ')` via `hKanA`!
  let σQ : DSub (m + 3) d := DSub.comp DSub.shift (DSub.comp DSub.shift (DSub.comp DSub.shift ψ'))
  have hQ12 : RA.rel (DSub.comp DSub.shift (DSub.comp DSub.shift ψ')) qSq1 qSq2 := by
    have h0 := hKanA σQ
      (by
        have h1 := semTyAt_dsubst σQ (semTyAt_refl_left hA)
        simpa only [Ty.dshift, Ty.dsubst_comp, σQ] using h1)
      (by
        have h1 := semTyAt_dsubst σQ (semTyAt_refl_right hA)
        simpa only [Ty.dshift, Ty.dsubst_comp, σQ] using h1)
      .one (.var 0) φi.dshift φi.dshift tubeQ1 tubeQ2 y1'.dshift.dshift y2'.dshift.dshift
      (fun _ => Iff.rfl)
      (fun {p} ρ hρ => by
        have hcov : CofSat DSub.id (.cor ((Cof.ceq (.var 2) .zero).dsubst (DSub.lift ρ))
            ((Cof.ceq (.var 2) .one).dsubst (DSub.lift ρ))) := by
          simp only [CofSat, Cof.dsubst, Dim.subst_var, Dim.subst_zero, Dim.subst_one, Dim.subst_id]
          rcases hρ with h0 | h1
          · left; have h0' : ρ 1 = .zero := h0; change (ρ 1).dshift = .zero; rw [h0']; rfl
          · right; have h1' : ρ 1 = .one := h1; change (ρ 1).dshift = .one; rw [h1']; rfl
        refine split_ok hAv (fun _ => Iff.rfl) (fun _ => Iff.rfl) hcov
          (fun {q} η _ => by
            have hsub : DSub.comp η (DSub.comp (DSub.lift ρ) σQ) =
                DSub.comp (DSub.comp (DSub.comp (DSub.comp η DSub.shift) ρ) (DSub.comp DSub.shift DSub.shift)) ψ' := by
              simp only [σQ, dsub_lift_comp_shift, DSub.comp_assoc]
            rw [hsub]
            simpa only [Tm.dshift, Tm.dsubst_comp, dsub_lift_comp_shift, DSub.comp_assoc] using
              hAv.res (DSub.comp (DSub.comp (DSub.comp η DSub.shift) ρ) (DSub.comp DSub.shift DSub.shift)) hy')
          (fun {q} η _ => by
            let ζ : DSub q m := DSub.comp (DSub.comp (DSub.comp η DSub.shift) ρ) (DSub.comp DSub.shift DSub.shift)
            have hsub : DSub.comp η (DSub.comp (DSub.lift ρ) σQ) = DSub.comp ζ ψ' := by
              simp only [σQ, ζ, dsub_lift_comp_shift, DSub.comp_assoc]
            rw [hsub]
            have hp0 := hp.2.1 ζ (η 0)
            simp only [CubPer.res_rel, dsubExt_shift, DSub.comp_id] at hp0
            simpa only [Tm.dsubst, Tm.dshift, Tm.dsubst_comp, dsub_lift_comp_shift, DSub.comp_assoc,
              Dim.subst_var, DSub.lift, Fin.cases_zero, ζ, ψ'] using hp0)
          (fun {q} η h0 h1 => by
            simp only [Cof.dsubst, CofSat, Dim.subst_var, Dim.subst_zero, Dim.subst_one] at h0 h1
            exact absurd (h0.symm.trans h1) (fun hc => by cases hc)))
      (by
        have hsub : DSub.comp (DSub.single .one) σQ = DSub.comp DSub.shift (DSub.comp DSub.shift ψ') := by
          simp only [σQ, DSub.comp_assoc, DSub.single_shift, DSub.id_comp]
        rw [hsub]
        simpa only [Tm.dshift, Tm.dsubst_comp, DSub.comp_assoc] using hAv.res (DSub.comp DSub.shift DSub.shift) hy')
      (fun {p} ρ hρ => by
        have hsub : DSub.comp ρ (DSub.comp (DSub.single .one) σQ) =
            DSub.comp (DSub.comp ρ (DSub.comp DSub.shift DSub.shift)) ψ' := by
          simp only [σQ, DSub.comp_assoc, DSub.single_shift, DSub.id_comp]
        rw [hsub]
        have hT1 : (tubeQ1.dsubst1 .one).dsubst ρ =
            .split (.ceq (ρ 1) .zero) (y1'.dsubst (DSub.comp ρ (DSub.comp DSub.shift DSub.shift)))
              (.ceq (ρ 1) .one) (.papp ((Tm.snd p1).dsubst (DSub.comp ρ (DSub.comp DSub.shift DSub.shift))) .one) := by
          have hv2 : Dim.subst ρ (Dim.subst (DSub.single .one) (.var 2)) = ρ 1 := rfl
          have hv0 : Dim.subst ρ (Dim.subst (DSub.single .one) (.var 0)) = .one := rfl
          simp only [tubeQ1, Tm.dsubst1, Tm.dsubst, Cof.dsubst, Tm.dshift, Tm.dsubst_comp,
            DSub.comp_assoc, DSub.single_shift, DSub.id_comp, Dim.subst_zero, Dim.subst_one, hv2, hv0]
        have hB1 : (y1'.dshift.dshift).dsubst ρ = y1'.dsubst (DSub.comp ρ (DSub.comp DSub.shift DSub.shift)) := by
          simp only [Tm.dshift, Tm.dsubst_comp, DSub.comp_assoc]
        rw [hT1, hB1]
        rcases hρ with h0 | h1
        · have h0' : ρ 1 = .zero := h0
          rw [h0']
          exact split_l_eq hAv rfl (hAv.res _ (hAv.refl_left hy'))
        · have h1' : ρ 1 = .one := h1
          rw [h1']
          have hp1 := hp.2.2.2
          simp only [CubPer.res_rel, dsubExt_shift, DSub.id_comp, Tm.dsubst_id] at hp1
          have hp1ρ := hAv.res (DSub.comp ρ (DSub.comp DSub.shift DSub.shift)) hp1
          simp only [Tm.dsubst, Dim.subst_one, DSub.comp_assoc] at hp1ρ
          have hSp := split_r_eq hAv (φ1 := .ceq .one .zero) (ψ1 := .ceq .one .one)
            (t1 := y1'.dsubst (DSub.comp ρ (DSub.comp DSub.shift DSub.shift)))
            rfl (hAv.refl_left hp1ρ) (fun _ hc => absurd hc (by simp [CofSat]))
          simpa only [Tm.dsubst, DSub.comp_assoc, ψ'] using hAv.trans hSp hp1ρ)
    have hsub : DSub.comp (DSub.single (.var 0)) σQ = DSub.comp DSub.shift (DSub.comp DSub.shift ψ') := by
      simp only [σQ, DSub.comp_assoc, DSub.single_shift, DSub.id_comp]
    rw [hsub] at h0
    simpa only [qSq1, qSq2, Tm.hcom, Ty.dshift, Ty.dsubst_comp, σQ] using h0
  -- Step B: `xLine1 ~ xLine2` immediately from `hQ12` at `j = 0`!
  have hX12 : RA.rel (DSub.comp DSub.shift ψ') xLine1 xLine2 := by
    have h0 := hAv.res (DSub.single .zero) hQ12
    rw [DSub.comp_assoc, DSub.single_shift, DSub.id_comp, ← Tm.dsubst1, ← Tm.dsubst1, hQ0, hQ0] at h0
    exact h0
  -- Step C: `qSq1` at `j = 1` equals `y1'↑`
  have hQ1At1 : RA.rel (DSub.comp DSub.shift ψ') (qSq1.dsubst1 .one) y1'.dshift := by
    have hEq : qSq1.dsubst1 .one =
        .com ((A1.dsubst ψ').dshift.dshift.dshift.dsubst (DSub.lift (DSub.single .one))) .one .one
          (φi.dshift.dsubst (DSub.single .one)) (tubeQ1.dsubst (DSub.lift (DSub.single .one)))
          (y1'.dshift.dshift.dsubst (DSub.single .one)) := by
      simp only [qSq1, Tm.hcom, Tm.dsubst1, Tm.dsubst, Dim.subst_one, Dim.subst_var,
        DSub.single, Fin.cases_zero]
    rw [hEq]
    have hY' : y1'.dshift.dshift.dsubst (DSub.single .one) = y1'.dshift := by
      simp only [Tm.dshift, Tm.dsubst_comp, DSub.comp_assoc, DSub.single_shift, DSub.id_comp]
    rw [hY']
    have h0 := com_refl_eq (hAv.res_valid (DSub.comp DSub.shift (DSub.comp DSub.shift ψ')))
      (A := (A1.dsubst ψ').dshift.dshift.dshift.dsubst (DSub.lift (DSub.single .one)))
      (r := .one) (φ := φi.dshift.dsubst (DSub.single .one))
      (t := tubeQ1.dsubst (DSub.lift (DSub.single .one))) (b := y1'.dshift) rfl
      (by
        show RA.rel (DSub.comp (DSub.single .one) (DSub.comp DSub.shift (DSub.comp DSub.shift ψ'))) _ _
        rw [DSub.comp_assoc, DSub.single_shift, DSub.id_comp]
        simpa only [Tm.dshift] using hAv.res DSub.shift (hAv.refl_left hy'))
    simpa only [CubPer.res_rel, DSub.comp_assoc, DSub.single_shift, DSub.id_comp] using h0
  -- Step D: For the outer path body: `.pair xLine1 (.plam qSq1) ~ .pair xLine2 (.plam qSq2)` in `RF.res τ |>.dshift`!
  have hBody : (RF.res τ).dshift.rel DSub.id (.pair xLine1 (.plam qSq1)) (.pair xLine2 (.plam qSq2)) := by
    have hResRF : (RF.res τ).dshift =
        HfiberPer ((RA.res ψ').dshift) ((RA.res ψ').dshift) (idFn1.dsubst (DSub.comp DSub.shift ψ')) y1'.dshift := by
      simp only [RF, hfiberPer_res, CubPer.res_comp, Tm.dsubst_comp, ψ', y1', DSub.comp_assoc]
    rw [hResRF]
    have hIdFn' : (PiPer (RA.res ψ').dshift ⟨fun {_} ρ _ u1 u2 => (RA.res ψ').dshift.rel ρ u1 u2⟩).rel DSub.id
        (idFn1.dsubst (DSub.comp DSub.shift ψ')) (idFn1.dsubst (DSub.comp DSub.shift ψ')) := fun ρ a1 a2 ha => by
      have ha' : RA.rel (DSub.comp ρ (DSub.comp DSub.shift ψ')) a1 a2 := by
        simpa only [CubPer.res_rel, DSub.comp_id, DSub.comp_assoc] using ha
      have h1 := hAv.trans (hIdBeta _ (hAv.refl_left ha')) (hAv.trans ha' (hAv.sym (hIdBeta _ (hAv.refl_right ha'))))
      simpa only [CubPer.res_rel, DSub.comp_id, DSub.comp_assoc, Tm.dsubst_comp] using h1
    have hAvS : PerValid S (RA.res ψ').dshift := (hAv.res_valid ψ').res_valid DSub.shift
    have hBAt : ∀ {p : Nat} (ρ : DSub p (m + 1)) (x : Tm p 0),
        (FamPer.mk fun {_} ρ x u1 u2 =>
          (PathPPer ((RA.res ψ').dshift.res ρ).dshift
            (.app ((idFn1.dsubst (DSub.comp DSub.shift ψ')).dsubst ρ) x) (y1'.dshift.dsubst ρ)).rel DSub.id u1 u2).at ρ x =
        PathPPer ((RA.res ψ').dshift.res ρ).dshift
          (.app ((idFn1.dsubst (DSub.comp DSub.shift ψ')).dsubst ρ) x) (y1'.dshift.dsubst ρ) := by
      intro p ρ x; ext q η u1 u2
      simp only [FamPer.at_rel, PathPPer, CubPer.res_rel, DSub.comp_assoc, dsubExt_shift,
        Tm.dsubst_comp, DSub.comp_id, DSub.id_comp, Tm.dsubst_id, Tm.dsubst]
    refine pair_ok hAvS
      (fun {_ _ _ _} _ => by rw [hBAt]; exact perValid_pathP ((hAvS.res_valid _).res_valid DSub.shift))
      (fun {_} ρ {a1 a2} ha => by
        rw [hBAt, hBAt]
        have h0 := hIdFn' ρ a1 a2 (by rwa [DSub.comp_id])
        exact pathPPer_eq_left ((hAvS.res_valid ρ).res_valid DSub.shift)
          (by simpa only [CubPer.res_rel, DSub.single_shift, DSub.id_comp, DSub.comp_id] using h0))
      (by simpa only [CubPer.res_rel, DSub.id_comp] using hX12) ?_
    rw [hBAt]
    refine plam_ok ((hAvS.res_valid DSub.id).res_valid DSub.shift) ?_ ?_ ?_
    · simpa only [CubPer.res_rel, DSub.lift_id, DSub.id_comp, DSub.comp_id, DSub.comp_assoc] using hQ12
    · have h0 := hIdBeta (DSub.comp DSub.shift ψ') (hAv.refl_left hX12)
      have hQ0' : qSq1.dsubst1 .zero = xLine1 := hQ0 A1 y1' p1
      simpa only [CubPer.res_rel, dsubExt_id, DSub.comp_id, DSub.comp_assoc, DSub.single_shift,
        DSub.id_comp, Tm.dsubst_id, hQ0', ψ'] using hAv.sym h0
    · simpa only [CubPer.res_rel, dsubExt_id, DSub.comp_id, DSub.comp_assoc, DSub.single_shift,
        DSub.id_comp, Tm.dsubst_id] using hQ1At1
  -- Step E: Outer path endpoints at `i = 0` and `i = 1`!
  -- Endpoint `i = 0`: `qSq1[lift (single 0)] ~ y1'↑` (and hence `xLine1[0] ~ y1'`)
  have hQAtI0 : RA.rel (DSub.comp DSub.shift ψ') (qSq1.dsubst (DSub.lift (DSub.single .zero))) y1'.dshift := by
    have hTube0 : ∀ r : Dim (m + 1),
        (tubeQ1.dsubst (DSub.lift (DSub.lift (DSub.single .zero)))).dsubst1 r =
        .split (.ceq .zero .zero) y1'.dshift (.ceq .zero .one) (.papp (Tm.snd p1).dshift r) := by
      intro r
      have h1 : DSub.comp (DSub.single r) (DSub.comp (DSub.lift (DSub.lift (DSub.single .zero))) (DSub.comp DSub.shift (DSub.comp DSub.shift DSub.shift))) = DSub.shift := by
        funext i; simp only [DSub.comp, DSub.single, DSub.lift, DSub.shift, Fin.cases_succ, Dim.subst]
      have h2 : Dim.subst (DSub.single r) (Dim.subst (DSub.lift (DSub.lift (DSub.single .zero))) (.var 2)) = .zero := rfl
      have h3 : Dim.subst (DSub.single r) (Dim.subst (DSub.lift (DSub.lift (DSub.single .zero))) (.var 0)) = r := rfl
      simp only [tubeQ1, Tm.dsubst1, Tm.dsubst, Cof.dsubst, Tm.dshift, Tm.dsubst_comp,
        Dim.subst_zero, Dim.subst_one, h1, h2, h3]
    have hSp : ∀ (r : Dim (m + 1)),
        RA.rel (DSub.comp DSub.shift ψ')
          ((tubeQ1.dsubst (DSub.lift (DSub.lift (DSub.single .zero)))).dsubst1 r) y1'.dshift := fun r => by
      rw [hTube0 r]
      exact split_l_eq hAv rfl (hAv.res DSub.shift (hAv.refl_left hy'))
    have hCom := com_face_eq (hAv.res_valid (DSub.comp DSub.shift (DSub.comp DSub.shift ψ')))
      (A := (A1.dsubst ψ').dshift.dshift.dshift.dsubst (DSub.lift (DSub.lift (DSub.single .zero))))
      (r := .one) (r' := .var 0) (φ := φi.dshift.dsubst (DSub.lift (DSub.single .zero)))
      (t := tubeQ1.dsubst (DSub.lift (DSub.lift (DSub.single .zero))))
      (b := y1'.dshift.dshift.dsubst (DSub.lift (DSub.single .zero)))
      (Or.inl rfl)
      (by
        show RA.rel (DSub.comp (DSub.single (.var 0)) (DSub.comp DSub.shift (DSub.comp DSub.shift ψ'))) _ _
        rw [DSub.comp_assoc, DSub.single_shift, DSub.id_comp]
        exact hAv.refl_left (hSp (.var 0)))
      (fun η _ => by
        rw [CubPer.res_rel, ← DSub.comp_assoc η, DSub.comp_assoc (DSub.single _), DSub.single_shift, DSub.id_comp]
        have hY : y1'.dshift.dshift.dsubst (DSub.lift (DSub.single .zero)) = y1'.dshift := by
          have hSub : (DSub.comp (DSub.lift (DSub.single .zero)) (DSub.comp DSub.shift DSub.shift) : DSub (m + 1) m) = DSub.shift := by
            funext i; rfl
          simp only [Tm.dshift, Tm.dsubst_comp, hSub]
        rw [hY]
        exact hAv.sym (hAv.res η (hSp (.var 0))))
    have hEq : qSq1.dsubst (DSub.lift (DSub.single .zero)) =
        .com ((A1.dsubst ψ').dshift.dshift.dshift.dsubst (DSub.lift (DSub.lift (DSub.single .zero))))
          .one (.var 0) (φi.dshift.dsubst (DSub.lift (DSub.single .zero)))
          (tubeQ1.dsubst (DSub.lift (DSub.lift (DSub.single .zero))))
          (y1'.dshift.dshift.dsubst (DSub.lift (DSub.single .zero))) := by
      simp only [qSq1, Tm.hcom, Tm.dsubst, Dim.subst_one, Dim.subst_var, DSub.lift, Fin.cases_zero]
    rw [hEq]
    simp only [CubPer.res_rel, DSub.comp_assoc, DSub.single_shift, DSub.id_comp] at hCom
    exact hAv.trans hCom (hSp (.var 0))
  -- Endpoint `i = 1`: `qSq1[lift (single 1)] ~ .papp (Tm.snd p1).dshift (.var 0)`
  have hQAtI1 : RA.rel (DSub.comp DSub.shift ψ') (qSq1.dsubst (DSub.lift (DSub.single .one)))
      (.papp (Tm.snd p1).dshift (.var 0)) := by
    have hTube1 : ∀ r : Dim (m + 1),
        (tubeQ1.dsubst (DSub.lift (DSub.lift (DSub.single .one)))).dsubst1 r =
        .split (.ceq .one .zero) y1'.dshift (.ceq .one .one) (.papp (Tm.snd p1).dshift r) := by
      intro r
      have h1 : DSub.comp (DSub.single r) (DSub.comp (DSub.lift (DSub.lift (DSub.single .one))) (DSub.comp DSub.shift (DSub.comp DSub.shift DSub.shift))) = DSub.shift := by
        funext i; simp only [DSub.comp, DSub.single, DSub.lift, DSub.shift, Fin.cases_succ, Dim.subst]
      have h2 : Dim.subst (DSub.single r) (Dim.subst (DSub.lift (DSub.lift (DSub.single .one))) (.var 2)) = .one := rfl
      have h3 : Dim.subst (DSub.single r) (Dim.subst (DSub.lift (DSub.lift (DSub.single .one))) (.var 0)) = r := rfl
      simp only [tubeQ1, Tm.dsubst1, Tm.dsubst, Cof.dsubst, Tm.dshift, Tm.dsubst_comp,
        Dim.subst_zero, Dim.subst_one, h1, h2, h3]
    have hSp : ∀ (r : Dim (m + 1)),
        RA.rel (DSub.comp DSub.shift ψ')
          ((tubeQ1.dsubst (DSub.lift (DSub.lift (DSub.single .one)))).dsubst1 r)
          (.papp (Tm.snd p1).dshift r) := fun r => by
      rw [hTube1 r]
      have hpR : RA.rel (DSub.comp DSub.shift ψ') (.papp (Tm.snd p1).dshift r) (.papp (Tm.snd p1).dshift r) := by
        have h0 := hp.2.1 DSub.shift r
        simp only [CubPer.res_rel, dsubExt_shift, DSub.comp_id] at h0
        simpa only [ψ', DSub.comp_assoc] using hAv.refl_left h0
      exact split_r_eq hAv rfl hpR (fun _ hc => absurd hc (by simp [CofSat]))
    have hCom := com_face_eq (hAv.res_valid (DSub.comp DSub.shift (DSub.comp DSub.shift ψ')))
      (A := (A1.dsubst ψ').dshift.dshift.dshift.dsubst (DSub.lift (DSub.lift (DSub.single .one))))
      (r := .one) (r' := .var 0) (φ := φi.dshift.dsubst (DSub.lift (DSub.single .one)))
      (t := tubeQ1.dsubst (DSub.lift (DSub.lift (DSub.single .one))))
      (b := y1'.dshift.dshift.dsubst (DSub.lift (DSub.single .one)))
      (Or.inr rfl)
      (by
        show RA.rel (DSub.comp (DSub.single (.var 0)) (DSub.comp DSub.shift (DSub.comp DSub.shift ψ'))) _ _
        rw [DSub.comp_assoc, DSub.single_shift, DSub.id_comp]
        exact hAv.refl_left (hSp (.var 0)))
      (fun η h1η => by
        rw [CubPer.res_rel, ← DSub.comp_assoc η, DSub.comp_assoc (DSub.single _), DSub.single_shift, DSub.id_comp]
        have hY : y1'.dshift.dshift.dsubst (DSub.lift (DSub.single .one)) = y1'.dshift := by
          have hSub : (DSub.comp (DSub.lift (DSub.single .one)) (DSub.comp DSub.shift DSub.shift) : DSub (m + 1) m) = DSub.shift := by
            funext i; rfl
          simp only [Tm.dshift, Tm.dsubst_comp, hSub]
        rw [hY]
        have hη0 : η 0 = .one := by simpa only [Dim.subst_one, Dim.subst_var] using h1η.symm
        have hp1 := hp.2.2.2
        simp only [CubPer.res_rel, dsubExt_shift, DSub.id_comp, Tm.dsubst_id] at hp1
        have hp1η := hAv.res (DSub.comp η DSub.shift) hp1
        simp only [Tm.dsubst, Dim.subst_one, DSub.comp_assoc] at hp1η
        have hSpη := hAv.res η (hSp (.var 0))
        simp only [Tm.dsubst, Tm.dshift, Tm.dsubst_comp, Dim.subst_var, hη0, DSub.comp_assoc] at hSpη
        have hYη : y1'.dshift.dsubst η = y1'.dsubst (DSub.comp η DSub.shift) := by
          simp only [Tm.dshift, Tm.dsubst_comp]
        rw [hYη]
        simp only [Tm.dsubst1, Tm.dsubst_comp, ψ', DSub.comp_assoc]
        exact hAv.trans (hAv.sym (by simpa only [ψ', DSub.comp_assoc] using hp1η))
          (hAv.sym (by simpa only [Tm.dsubst1, Tm.dsubst_comp, ψ', DSub.comp_assoc] using hSpη)))
    have hEq : qSq1.dsubst (DSub.lift (DSub.single .one)) =
        .com ((A1.dsubst ψ').dshift.dshift.dshift.dsubst (DSub.lift (DSub.lift (DSub.single .one))))
          .one (.var 0) (φi.dshift.dsubst (DSub.lift (DSub.single .one)))
          (tubeQ1.dsubst (DSub.lift (DSub.lift (DSub.single .one))))
          (y1'.dshift.dshift.dsubst (DSub.lift (DSub.single .one))) := by
      simp only [qSq1, Tm.hcom, Tm.dsubst, Dim.subst_one, Dim.subst_var, DSub.lift, Fin.cases_zero]
    rw [hEq]
    simp only [CubPer.res_rel, DSub.comp_assoc, DSub.single_shift, DSub.id_comp] at hCom
    exact hAv.trans hCom (hSp (.var 0))
  -- Assemble the outer `plam_ok`!
  have hQ0' : qSq1.dsubst1 .zero = xLine1 := hQ0 A1 y1' p1
  refine plam_ok ((hRFv.res_valid τ).res_valid DSub.shift) hBody ?_ ?_
  · -- At `i = 0`: `(.pair xLine1 (.plam qSq1)).dsubst1 .zero ~ .pair y1' (.plam y1'.dshift)` in `RF.res τ`
    have hX0 : RA.rel ψ' (xLine1.dsubst1 .zero) y1' := by
      have h0 := hAv.res (DSub.single .zero) hQAtI0
      rw [DSub.comp_assoc, DSub.single_shift, DSub.id_comp, Tm.dsubst_comp] at h0
      have h1 : (DSub.comp (DSub.single .zero) (DSub.lift (DSub.single .zero)) : DSub m (m + 2)) =
          DSub.comp (DSub.single .zero) (DSub.single .zero) := by
        funext i; refine Fin.cases rfl (fun j => Fin.cases rfl (fun z => rfl) j) i
      rw [h1, ← Tm.dsubst_comp, ← Tm.dsubst1, ← Tm.dsubst1, hQ0'] at h0
      simpa only [Tm.dshift, Tm.dsubst_comp, DSub.single_shift, Tm.dsubst_id] using h0
    have hRes0 : (RF.res τ).dshift.rel (dsubExt DSub.id .zero)
        ((Tm.pair xLine1 (.plam qSq1)).dsubst1 .zero) ((Tm.pair y1 (.plam y1.dshift)).dsubst τ) := by
      have hEq : (RF.res τ).dshift.rel (dsubExt DSub.id .zero) = (RF.res τ).rel DSub.id := by
        funext u1 u2; simp only [CubPer.res_rel, dsubExt_id, DSub.single_shift]
      rw [hEq, ← CubPer.res_rel_id, CubPer.res_id]
      rw [hfiberPer_res, CubPer.res_comp, Tm.dsubst_comp]
      have hAv' := hAv.res_valid ψ'
      have hIdFn' : (PiPer (RA.res ψ') ⟨fun {_} ρ _ u1 u2 => (RA.res ψ').rel ρ u1 u2⟩).rel DSub.id
          (idFn1.dsubst ψ') (idFn1.dsubst ψ') := fun ρ a1 a2 ha => by
        have ha' : RA.rel (DSub.comp ρ ψ') a1 a2 := by simpa only [CubPer.res_rel, DSub.comp_id] using ha
        have h1 := hAv.trans (hIdBeta _ (hAv.refl_left ha')) (hAv.trans ha' (hAv.sym (hIdBeta _ (hAv.refl_right ha'))))
        simpa only [CubPer.res_rel, DSub.comp_id, Tm.dsubst_comp] using h1
      have hBAt : ∀ {p : Nat} (ρ : DSub p m) (x : Tm p 0),
          (FamPer.mk fun {_} ρ x u1 u2 =>
            (PathPPer ((RA.res ψ').res ρ).dshift (.app ((idFn1.dsubst ψ').dsubst ρ) x) (y1'.dsubst ρ)).rel DSub.id u1 u2).at ρ x =
          PathPPer ((RA.res ψ').res ρ).dshift (.app ((idFn1.dsubst ψ').dsubst ρ) x) (y1'.dsubst ρ) := by
        intro p ρ x; ext q η u1 u2
        simp only [FamPer.at_rel, PathPPer, CubPer.res_rel, DSub.comp_assoc, dsubExt_shift,
          Tm.dsubst_comp, DSub.comp_id, DSub.id_comp, Tm.dsubst_id, Tm.dsubst]
      refine pair_ok hAv'
        (fun {_ _ _ _} _ => by rw [hBAt]; exact perValid_pathP ((hAv'.res_valid _).res_valid DSub.shift))
        (fun {_} ρ {a1 a2} ha => by
          rw [hBAt, hBAt]
          have h0 := hIdFn' ρ a1 a2 (by rwa [DSub.comp_id])
          exact pathPPer_eq_left ((hAv'.res_valid ρ).res_valid DSub.shift)
            (by simpa only [CubPer.res_rel, DSub.single_shift, DSub.id_comp, DSub.comp_id] using h0))
        (by simpa only [CubPer.res_rel, DSub.id_comp] using hX0) ?_
      rw [hBAt]
      refine plam_ok ((hAv'.res_valid DSub.id).res_valid DSub.shift) ?_ ?_ ?_
      · simpa only [CubPer.res_rel, DSub.lift_id, DSub.id_comp, DSub.comp_id, y1', Tm.dshift_dsubst] using hQAtI0
      · have h0 := hIdBeta ψ' (hAv.refl_left hX0)
        have hQ00 : (qSq1.dsubst (DSub.lift (DSub.single .zero))).dsubst1 .zero = xLine1.dsubst1 .zero := by
          rw [Tm.dsubst1, Tm.dsubst_comp]
          have h1 : (DSub.comp (DSub.single .zero) (DSub.lift (DSub.single .zero)) : DSub m (m + 2)) =
              DSub.comp (DSub.single .zero) (DSub.single .zero) := by
            funext i; refine Fin.cases rfl (fun j => Fin.cases rfl (fun z => rfl) j) i
          rw [h1, ← Tm.dsubst_comp, ← Tm.dsubst1, ← Tm.dsubst1, hQ0']
        simpa only [CubPer.res_rel, dsubExt_id, DSub.comp_id, DSub.comp_assoc, DSub.single_shift,
          DSub.id_comp, Tm.dsubst_id, hQ00, Tm.dsubst1, ψ'] using hAv.sym h0
      · have h1 := hAv.res (DSub.single .one) hQAtI0
        rw [DSub.comp_assoc, DSub.single_shift, DSub.id_comp] at h1
        have h1' : RA.rel ψ' ((qSq1.dsubst (DSub.lift (DSub.single .zero))).dsubst1 .one) y1' := by
          rw [Tm.dsubst1]; simpa only [Tm.dshift, Tm.dsubst_comp, DSub.single_shift, Tm.dsubst_id] using h1
        simpa only [CubPer.res_rel, dsubExt_id, DSub.comp_id, DSub.comp_assoc, DSub.single_shift,
          DSub.id_comp, Tm.dsubst_id] using h1'
    simpa only [Tm.dsubst_id, DSub.comp_id] using hRes0
  · -- At `i = 1`: `(.pair xLine1 (.plam qSq1)).dsubst1 .one ~ p1` in `RF.res τ`
    have hX1 : RA.rel ψ' (xLine1.dsubst1 .one) (.fst p1) := by
      have h0 := hAv.res (DSub.single .zero) hQAtI1
      rw [DSub.comp_assoc, DSub.single_shift, DSub.id_comp, Tm.dsubst_comp] at h0
      have h1 : (DSub.comp (DSub.single .zero) (DSub.lift (DSub.single .one)) : DSub m (m + 2)) =
          DSub.comp (DSub.single .one) (DSub.single .zero) := by
        funext i; refine Fin.cases rfl (fun j => Fin.cases rfl (fun z => rfl) j) i
      rw [h1, ← Tm.dsubst_comp, ← Tm.dsubst1, ← Tm.dsubst1, hQ0'] at h0
      simp only [Tm.dsubst, Tm.dshift, Tm.dsubst_comp, DSub.single_shift, Tm.dsubst_id, Dim.subst_var,
        DSub.single, Fin.cases_zero] at h0
      have hp0 := hp.2.2.1
      simp only [CubPer.res_rel, dsubExt_shift, DSub.id_comp, Tm.dsubst_id, Tm.dsubst_comp] at hp0
      have hbeta := hIdBeta ψ' (hAv.refl_left (by simpa only [CubPer.res_rel, DSub.comp_assoc] using hp.1))
      exact hAv.trans h0 (hAv.trans hp0 hbeta)
    have hRes1 : (RF.res τ).dshift.rel (dsubExt DSub.id .one)
        ((Tm.pair xLine1 (.plam qSq1)).dsubst1 .one) p1 := by
      have hEq : (RF.res τ).dshift.rel (dsubExt DSub.id .one) = (RF.res τ).rel DSub.id := by
        funext u1 u2; simp only [CubPer.res_rel, dsubExt_id, DSub.single_shift]
      rw [hEq, ← CubPer.res_rel_id, CubPer.res_id]
      rw [hfiberPer_res, CubPer.res_comp, Tm.dsubst_comp]
      have hAv' := hAv.res_valid ψ'
      have hIdFn' : (PiPer (RA.res ψ') ⟨fun {_} ρ _ u1 u2 => (RA.res ψ').rel ρ u1 u2⟩).rel DSub.id
          (idFn1.dsubst ψ') (idFn1.dsubst ψ') := fun ρ a1 a2 ha => by
        have ha' : RA.rel (DSub.comp ρ ψ') a1 a2 := by simpa only [CubPer.res_rel, DSub.comp_id] using ha
        have h1 := hAv.trans (hIdBeta _ (hAv.refl_left ha')) (hAv.trans ha' (hAv.sym (hIdBeta _ (hAv.refl_right ha'))))
        simpa only [CubPer.res_rel, DSub.comp_id, Tm.dsubst_comp] using h1
      have hFst1 : (RA.res ψ').rel DSub.id (.fst ((Tm.pair xLine1 (.plam qSq1)).dsubst1 .one)) (.fst p1) := by
        exact hAv'.coh_exp_step_left (ψ := DSub.id) (by simpa only [CubPer.res_rel, DSub.id_comp] using hX1)
          (fun _ => Steps.single (Step.fst_pair _ _))
      have hSnd1 : (PathPPer ((RA.res ψ').res DSub.id).dshift
          (.app ((idFn1.dsubst ψ').dsubst DSub.id) (.fst ((Tm.pair xLine1 (.plam qSq1)).dsubst1 .one)))
          (y1'.dsubst DSub.id)).rel DSub.id
          (.snd ((Tm.pair xLine1 (.plam qSq1)).dsubst1 .one)) (.snd p1) := by
        have hFstEq := pathPPer_eq_left (a1 := y1'.dsubst DSub.id)
          (((hAv'.res_valid DSub.id).res_valid DSub.shift))
          (by
            have h0 := hIdFn' DSub.id _ _ (by simpa only [DSub.comp_id] using hFst1)
            simpa only [CubPer.res_rel, DSub.single_shift, DSub.id_comp, DSub.comp_id] using h0)
        rw [hFstEq]
        refine (perValid_pathP ((hAv'.res_valid DSub.id).res_valid DSub.shift)).coh_exp_step_left
          (ψ := DSub.id) ?_ (fun _ => Steps.single (Step.snd_pair _ _))
        have hQPlam : (PathPPer ((RA.res ψ').res DSub.id).dshift
            (.app ((idFn1.dsubst ψ').dsubst DSub.id) (.fst p1)) (y1'.dsubst DSub.id)).rel DSub.id
            (.plam (qSq1.dsubst (DSub.lift (DSub.single .one)))) (.snd p1) := by
          refine ⟨fun ρ s => ?_, ?_, ?_⟩
          · have hq := hAv.res (DSub.comp (DSub.single s) (DSub.lift ρ)) hQAtI1
            have hSub : (DSub.comp (DSub.comp (DSub.single s) (DSub.lift ρ)) DSub.shift) = ρ := by
              funext i; simp only [DSub.comp, DSub.single, DSub.lift, DSub.shift, Fin.cases_succ, Dim.subst]
              cases ρ i <;> rfl
            rw [DSub.comp_assoc, hSub] at hq
            have hPapp := papp_plam_eq hAv (t := (qSq1.dsubst (DSub.lift (DSub.single .one))).dsubst (DSub.lift ρ)) (r := s)
              (by rw [Tm.dsubst1, Tm.dsubst_comp]; exact hAv.refl_left hq)
            rw [Tm.dsubst1, Tm.dsubst_comp, Tm.dsubst_comp] at hPapp
            have hRhs : ((Tm.papp (Tm.snd p1).dshift (.var 0)).dsubst (DSub.comp (DSub.single s) (DSub.lift ρ))) =
                .papp ((Tm.snd p1).dsubst ρ) s := by
              simp only [Tm.dsubst, Tm.dshift, Tm.dsubst_comp, hSub, Dim.subst_var, DSub.comp,
                DSub.lift, DSub.single, Fin.cases_zero]
            rw [hRhs, Tm.dsubst_comp, DSub.comp_assoc] at hq
            simpa only [CubPer.res_rel, dsubExt_shift, DSub.comp_id, DSub.id_comp, Tm.dsubst,
              Tm.dsubst_comp, ψ', DSub.comp_assoc] using hAv.trans hPapp (by simpa only [Tm.dsubst, ψ', DSub.comp_assoc] using hq)
          · have hq := hAv.res (DSub.single .zero) hQAtI1
            rw [DSub.comp_assoc, DSub.single_shift, DSub.id_comp] at hq
            have hPapp := papp_plam_eq hAv (t := qSq1.dsubst (DSub.lift (DSub.single .one))) (r := .zero)
              (by rw [Tm.dsubst1]; exact hAv.refl_left hq)
            rw [Tm.dsubst1, Tm.dsubst_comp] at hPapp
            simp only [Tm.dsubst, Tm.dshift, Tm.dsubst_comp, DSub.single_shift, Tm.dsubst_id,
              Dim.subst_var, DSub.single, Fin.cases_zero] at hq
            have hp0 := hp.2.2.1
            simp only [CubPer.res_rel, dsubExt_shift, DSub.id_comp, Tm.dsubst_id, Tm.dsubst_comp] at hp0
            simpa only [CubPer.res_rel, dsubExt_id, DSub.comp_id, DSub.comp_assoc, DSub.single_shift,
              DSub.id_comp, Tm.dsubst_id] using hAv.trans hPapp (hAv.trans hq hp0)
          · have hq := hAv.res (DSub.single .one) hQAtI1
            rw [DSub.comp_assoc, DSub.single_shift, DSub.id_comp] at hq
            have hPapp := papp_plam_eq hAv (t := qSq1.dsubst (DSub.lift (DSub.single .one))) (r := .one)
              (by rw [Tm.dsubst1]; exact hAv.refl_left hq)
            rw [Tm.dsubst1, Tm.dsubst_comp] at hPapp
            simp only [Tm.dsubst, Tm.dshift, Tm.dsubst_comp, DSub.single_shift, Tm.dsubst_id,
              Dim.subst_var, DSub.single, Fin.cases_zero] at hq
            have hp1 := hp.2.2.2
            simp only [CubPer.res_rel, dsubExt_shift, DSub.id_comp, Tm.dsubst_id] at hp1
            simpa only [CubPer.res_rel, dsubExt_id, DSub.comp_id, DSub.comp_assoc, DSub.single_shift,
              DSub.id_comp, Tm.dsubst_id] using hAv.trans hPapp (hAv.trans hq hp1)
        exact hQPlam
      exact ⟨hFst1, hSnd1⟩
    simpa only [Tm.dsubst_id] using hRes1

/-! ### 6B. Constructive `SplitElPer`, `cGlue` Decoding, `comUReduct_ok`, and `kanTy_u` -/

/-- Constructive PER extraction for a partial universe code `t : Tm d 0` at level `j`
    (no `Classical.choice`). At any restriction `ψ` where `El (t[ψ])` is a semantic type
    at level `j`, `(SplitElPer S j t).res ψ` equals its unique PER. -/
def SplitElPer (S : Sig) (j : Nat) {d : Nat} (t : Tm d 0) : CubPer d where
  rel {_} ψ u1 u2 :=
    ∃ R : CubPer _, SemTyAt S j (.el (t.dsubst ψ)) (.el (t.dsubst ψ)) R ∧ R.rel DSub.id u1 u2

theorem splitElPer_res_eq {S : Sig} {j k d : Nat} {t1 : Tm d 0} {T2 : Ty k 0}
    {ψ : DSub k d} {R : CubPer k}
    (h : SemTyAt S j (.el (t1.dsubst ψ)) T2 R) :
    (SplitElPer S j t1).res ψ = R := by
  have h1 := semTyAt_refl_left h
  ext m τ u1 u2
  simp only [SplitElPer, CubPer.res_rel]
  constructor
  · rintro ⟨R', hR', hu⟩
    have hD := semTyAt_dsubst τ h1
    simp only [Ty.dsubst, Tm.dsubst_comp] at hD
    rw [semTyAt_unique_left hR' hD] at hu
    simpa only [CubPer.res_rel, DSub.id_comp] using hu
  · intro hu
    have hD := semTyAt_dsubst τ h1
    simp only [Ty.dsubst, Tm.dsubst_comp] at hD
    exact ⟨R.res τ, hD, by simpa only [CubPer.res_rel, DSub.id_comp] using hu⟩

/-- Decoding of `cGlue` at level `j`: `El (cGlue φ1 t1 e1 b1) = El (cGlue φ2 t2 e2 b2)`
    with PER `GluePer φ1 e1 (SplitElPer S j t1) RB`. Handles both `CofSat DSub.id φ1`
    and `¬ CofSat DSub.id φ1` uniformly via coherent expansion. -/
theorem semTyAt_el_cGlue {S : Sig} {j d : Nat} {φ1 φ2 : Cof d}
    {t1 t2 e1 e2 b1 b2 : Tm d 0} {RB : CubPer d}
    (hφ : ∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ1 ↔ CofSat ψ φ2)
    (ht : ∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ1 →
      (UnivPer S j).rel ψ (t1.dsubst ψ) (t2.dsubst ψ))
    (hb : SemTyAt S j (.el b1) (.el b2) RB)
    (he : ∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ1 →
      (EquivPer ((SplitElPer S j t1).res ψ) (RB.res ψ)).rel DSub.id (e1.dsubst ψ) (e2.dsubst ψ)) :
    SemTyAt S j (.el (.cGlue φ1 t1 e1 b1)) (.el (.cGlue φ2 t2 e2 b2))
      (GluePer φ1 e1 (SplitElPer S j t1) RB) := by
  have hGlue : SemTyAt S j (.glue φ1 (.el t1) e1 (.el b1)) (.glue φ2 (.el t2) e2 (.el b2))
      (GluePer φ1 e1 (SplitElPer S j t1) RB) :=
    semTyAt_glue hφ
      (fun ψ hψ => by
        obtain ⟨R, hR⟩ := ht ψ hψ
        rw [splitElPer_res_eq hR]
        exact hR)
      hb he
  refine semTyAt_coh_exp hGlue fun ψ => ?_
  by_cases hψ : CofSat ψ φ1
  · have hψ2 := (hφ ψ).mp hψ
    have ht1 : cofEvalId (φ1.dsubst ψ) = true := (cofEvalId_dsubst_iff ψ φ1).mpr hψ
    have ht2 : cofEvalId (φ2.dsubst ψ) = true := (cofEvalId_dsubst_iff ψ φ2).mpr hψ2
    obtain ⟨R, hR⟩ := ht ψ hψ
    have hG1 := semTyAt_glue_face (S := S) (l := j) (φ := φ1.dsubst ψ) (G := .el (t1.dsubst ψ))
      (e := e1.dsubst ψ) (B := .el (b1.dsubst ψ))
      ((cofSat_dsubst DSub.id ψ φ1).mpr (by simpa only [DSub.id_comp] using hψ))
      (semTyAt_refl_left hR)
    have hG2 := semTyAt_glue_face (S := S) (l := j) (φ := φ2.dsubst ψ) (G := .el (t2.dsubst ψ))
      (e := e2.dsubst ψ) (B := .el (b2.dsubst ψ))
      ((cofSat_dsubst DSub.id ψ φ2).mpr (by simpa only [DSub.id_comp] using hψ2))
      (semTyAt_refl_right hR)
    exact ⟨.el (t1.dsubst ψ), .el (t2.dsubst ψ), R, R,
      TySteps.head (.el_step (.cGlue_face _ _ _ _ ht1)) .refl,
      TySteps.head (.el_step (.cGlue_face _ _ _ _ ht2)) .refl,
      semTyAt_sym hG1, semTyAt_sym hG2⟩
  · have hψ2 : ¬ CofSat ψ φ2 := fun h => hψ ((hφ ψ).mpr h)
    have hf1 : cofEvalId (φ1.dsubst ψ) = false := (cofEvalId_dsubst_false_iff ψ φ1).mpr hψ
    have hf2 : cofEvalId (φ2.dsubst ψ) = false := (cofEvalId_dsubst_false_iff ψ φ2).mpr hψ2
    exact ⟨(Ty.glue φ1 (.el t1) e1 (.el b1)).dsubst ψ, (Ty.glue φ2 (.el t2) e2 (.el b2)).dsubst ψ,
      (GluePer φ1 e1 (SplitElPer S j t1) RB).res ψ, (GluePer φ1 e1 (SplitElPer S j t1) RB).res ψ,
      TySteps.head (.el_cGlue _ _ _ _ hf1) .refl,
      TySteps.head (.el_cGlue _ _ _ _ hf2) .refl,
      semTyAt_dsubst ψ (semTyAt_refl_left hGlue),
      semTyAt_dsubst ψ (semTyAt_refl_right hGlue)⟩

/-- `cGlue` code equality in `UnivPer S j`. -/
theorem cGlue_ok {S : Sig} {j d : Nat} {φ1 φ2 : Cof d}
    {t1 t2 e1 e2 b1 b2 : Tm d 0} {RB : CubPer d}
    (hφ : ∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ1 ↔ CofSat ψ φ2)
    (ht : ∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ1 →
      (UnivPer S j).rel ψ (t1.dsubst ψ) (t2.dsubst ψ))
    (hb : SemTyAt S j (.el b1) (.el b2) RB)
    (he : ∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ1 →
      (EquivPer ((SplitElPer S j t1).res ψ) (RB.res ψ)).rel DSub.id (e1.dsubst ψ) (e2.dsubst ψ)) :
    (UnivPer S j).rel DSub.id (.cGlue φ1 t1 e1 b1) (.cGlue φ2 t2 e2 b2) :=
  ⟨_, semTyAt_el_cGlue hφ ht hb he⟩

/-- `cGlue` face equation in `UnivPer S j`: when `CofSat DSub.id φ`, `cGlue φ t e b ~ t`. -/
theorem cGlue_face_ok {S : Sig} {j d : Nat} {φ : Cof d} {t e b : Tm d 0}
    (hφ : CofSat DSub.id φ) (ht : (UnivPer S j).rel DSub.id t t) :
    (UnivPer S j).rel DSub.id (.cGlue φ t e b) t := by
  refine (perValid_univ (S := S) (j := j)).coh_exp_step_left (ψ := DSub.id) ht fun τ => ?_
  have hτ : CofSat τ φ := by simpa only [DSub.comp_id] using cofSat_mono τ DSub.id φ hφ
  have htrue : cofEvalId (φ.dsubst τ) = true := (cofEvalId_dsubst_iff τ φ).mpr hτ
  exact Steps.single (.cGlue_face _ _ _ _ htrue)

/-- `IsEquivPer` is invariant under equivalent functions. -/
theorem isEquivPer_eq_fn {S : Sig} {k : Nat} {RT RB : CubPer k}
    (hTv : PerValid S RT) (hBv : PerValid S RB)
    {fn1 fn2 : Tm k 0}
    (hfn : (PiPer RT ⟨fun {_} ψ _ t1 t2 => RB.rel ψ t1 t2⟩).rel DSub.id fn1 fn2) :
    IsEquivPer RT RB fn1 = IsEquivPer RT RB fn2 := by
  apply CubPer.eq_of_iff
  intro m ψ u1 u2
  simp only [IsEquivPer, PiPer]
  have hfib : ∀ {p : Nat} (ρ : DSub p m) (b : Tm p 0),
      HfiberPer (RT.res (DSub.comp ρ ψ)) (RB.res (DSub.comp ρ ψ))
        (fn1.dsubst (DSub.comp ρ ψ)) b =
      HfiberPer (RT.res (DSub.comp ρ ψ)) (RB.res (DSub.comp ρ ψ))
        (fn2.dsubst (DSub.comp ρ ψ)) b := fun ρ b =>
    hfiberPer_eq_fn (hTv.res_valid _) (hBv.res_valid _) fun σ a1 a2 ha => by
      have h0 := hfn (DSub.comp σ (DSub.comp ρ ψ)) a1 a2
        (by simpa only [CubPer.res_rel, DSub.comp_id, DSub.comp_assoc] using ha)
      simpa only [CubPer.res_rel, DSub.comp_id, DSub.comp_assoc, Tm.dsubst_comp] using h0
  constructor <;> intro h p ρ b1 b2 hb
  · rw [← hfib ρ b1]; exact h ρ b1 b2 hb
  · rw [hfib ρ b1]; exact h ρ b1 b2 hb

/-- Equivalence half of `comUReduct` on face `α` (Angiuli et al. §2.12). -/
private def uEquiv {d : Nat} (r r' : Dim d) (t : Tm (d + 1) 0) : Tm d 0 :=
  let A_line : Ty (d + 1) 0 := .el t
  let A_r' : Ty d 0 := .el (t.dsubst1 r')
  let f_j : Tm (d + 1) 0 :=
    .lam A_r'.dshift (Tm.coe (A_line.tshift.dsubst DSub.wk1) r'.dshift (.var 0) (.var 0))
  let f_r : Tm d 0 :=
    .lam A_r' (Tm.coe A_line.tshift r' r (.var 0))
  let E_line : Ty (d + 1) 0 := isEquivTy A_r'.dshift A_line f_j
  .pair f_r (Tm.coe E_line r' r (.snd (idEquiv A_r')))

private theorem uEquiv_dsubst {k d : Nat} (σ : DSub k d) (r r' : Dim d) (t : Tm (d + 1) 0) :
    (uEquiv r r' t).dsubst σ = uEquiv (r.subst σ) (r'.subst σ) (t.dsubst (DSub.lift σ)) := by
  simp only [uEquiv, Tm.coe, Tm.dsubst, Ty.dsubst, Cof.dsubst, isEquivTy_dsubst,
    idEquiv_dsubst, Ty.tshift, Ty.dsubst_tren_comm, Dim.dshift_subst,
    Tm.dsubst_comp, DSub.single_lift, DSub.lift_wk1,
    Dim.subst_zero, Dim.subst_one, Dim.subst_var]
  simp only [DSub.comp_assoc]
  rfl

/-- Semantic soundness and reflexivity of `uEquiv r r' t` at level `j < l`, given
    `KanTy` for all semantic types at level `j`. -/
private theorem uEquiv_ok {S : Sig} {l j p : Nat} (hj : j < l)
    (ihBelow : ∀ {j' : Nat}, j' < l → ∀ {d' : Nat} {T1 T2 : Ty d' 0} {R : CubPer d'},
      SemTyAt S j' T1 T2 R → KanTy S j' T1 T2 R)
    {t1 t2 : Tm (p + 1) 0} {R_line : CubPer (p + 1)}
    (hLine : SemTyAt S j (.el t1) (.el t2) R_line)
    (r r' : Dim p) :
    (EquivPer (R_line.res (DSub.single r')) (R_line.res (DSub.single r))).rel DSub.id
      (uEquiv r r' t1) (uEquiv r r' t2) ∧
    (r = r' →
      (EquivPer (R_line.res (DSub.single r')) (R_line.res (DSub.single r'))).rel DSub.id
        (uEquiv r' r' t1) (idEquiv (.el (t1.dsubst1 r')))) := by
  have hLv := semTyAt_valid hLine
  have hKanLine : KanTy S j (.el t1) (.el t2) R_line := ihBelow hj hLine
  let A_line1 : Ty (p + 1) 0 := .el t1
  let A_line2 : Ty (p + 1) 0 := .el t2
  let A_r'1 : Ty p 0 := .el (t1.dsubst1 r')
  let A_r'2 : Ty p 0 := .el (t2.dsubst1 r')
  let R_r' : CubPer p := R_line.res (DSub.single r')
  let R_r : CubPer p := R_line.res (DSub.single r)
  have hA_r' : SemTyAt S j A_r'1 A_r'2 R_r' := semTyAt_dsubst (DSub.single r') hLine
  have hKanA_r' : KanTy S j A_r'1 A_r'2 R_r' := ihBelow hj hA_r'
  have hRv' : PerValid S R_r' := semTyAt_valid hA_r'
  have hRv : PerValid S R_r := hLv.res_valid (DSub.single r)
  let f_j1 : Tm (p + 1) 0 :=
    .lam A_r'1.dshift (Tm.coe (A_line1.tshift.dsubst DSub.wk1) r'.dshift (.var 0) (.var 0))
  let f_j2 : Tm (p + 1) 0 :=
    .lam A_r'2.dshift (Tm.coe (A_line2.tshift.dsubst DSub.wk1) r'.dshift (.var 0) (.var 0))
  let f_r1 : Tm p 0 := .lam A_r'1 (Tm.coe A_line1.tshift r' r (.var 0))
  let f_r2 : Tm p 0 := .lam A_r'2 (Tm.coe A_line2.tshift r' r (.var 0))
  let E_line1 : Ty (p + 1) 0 := isEquivTy A_r'1.dshift A_line1 f_j1
  let E_line2 : Ty (p + 1) 0 := isEquivTy A_r'2.dshift A_line2 f_j2
  -- Helper: substitution of `f_j` body at `ν : DSub q (p + 1)` and `a : Tm q 0`
  have hCoeSub : ∀ {q : Nat} (ν : DSub q (p + 1)) (A : Ty (p + 1) 0) (a : Tm q 0),
      ((Tm.coe (A.tshift.dsubst DSub.wk1) r'.dshift (.var 0) (.var 0)).dsubst ν).tsubst1 a =
      Tm.coe (A.dsubst (DSub.comp (DSub.lift ν) DSub.wk1)) (r'.dshift.subst ν) (ν 0) a := by
    intro q ν A a
    simp only [Tm.coe, Tm.dsubst, Cof.dsubst, Tm.tsubst1, Tm.tsubst, TSub.single, Fin.cases_zero,
      Dim.subst_var, Dim.subst_zero, Dim.subst_one, Ty.dsubst_comp]
    congr 1
    rw [Ty.tshift, Ty.dsubst_tren_comm, ← Ty.tshift, tsub_dshift_single, ← Ty.tsubst1, Ty.tsubst1_tshift]
  -- Step 1: `f_j1 ~ f_j2` in `PiPer R_r'.dshift R_line`
  have hf_j : (PiPer R_r'.dshift ⟨fun {_} ν _ u1 u2 => R_line.rel ν u1 u2⟩).rel DSub.id f_j1 f_j2 := by
    refine lam_ok (fun {_ _ _ _} _ => hLv.res_valid _) fun {q} ν {a1 a2} ha => ?_
    rw [DSub.comp_id] at ha
    have hσ0 : DSub.comp (DSub.single (r'.dshift.subst ν)) (DSub.comp (DSub.lift ν) DSub.wk1) =
        DSub.comp (DSub.comp ν DSub.shift) (DSub.single r') := by
      funext i
      refine Fin.cases ?_ (fun y => ?_) i
      · simp only [DSub.comp, DSub.single, DSub.lift, DSub.wk1, DSub.shift, Fin.cases_zero,
          Dim.dshift, Dim.subst]
        cases r' <;> rfl
      · simp only [DSub.comp, DSub.single, DSub.lift, DSub.wk1, DSub.shift, Fin.cases_succ,
          Dim.dshift, Dim.subst]
        cases ν y.succ <;> rfl
    have hσ1 : DSub.comp (DSub.single (ν 0)) (DSub.comp (DSub.lift ν) DSub.wk1) = ν := by
      funext i
      refine Fin.cases ?_ (fun y => ?_) i
      · rfl
      · simp only [DSub.comp, DSub.single, DSub.lift, DSub.wk1, DSub.shift, Fin.cases_succ,
          Dim.subst]
        cases ν y.succ <;> rfl
    have hCoe := hKanLine (DSub.comp (DSub.lift ν) DSub.wk1)
      (semTyAt_dsubst _ (semTyAt_refl_left hLine))
      (semTyAt_dsubst _ (semTyAt_refl_right hLine))
      (r'.dshift.subst ν) (ν 0) .cbot .cbot .abort .abort a1 a2
      (fun _ => Iff.rfl)
      (fun _ hbot => absurd hbot (by simp [CofSat]))
      (by rw [hσ0]; simpa only [CubPer.res_rel, R_r', DSub.comp_assoc] using ha)
      (fun _ hbot => absurd hbot (by simp [CofSat]))
    rw [hσ1] at hCoe
    rw [hCoeSub ν A_line1 a1, hCoeSub ν A_line2 a2]
    simpa only [FamPer.at_rel, DSub.id_comp, DSub.comp_id, Tm.coe] using hCoe
  -- Step 2: `f_j.dsubst1 s = .lam A_r' (Tm.coe A_line.tshift r' s (.var 0))` for any `s : Dim p`
  have hf_j_at : ∀ (A_l : Ty (p + 1) 0) (A_0 : Ty p 0) (s : Dim p),
      (Tm.lam A_0.dshift (Tm.coe (A_l.tshift.dsubst DSub.wk1) r'.dshift (.var 0) (.var 0))).dsubst1 s =
      .lam A_0 (Tm.coe A_l.tshift r' s (.var 0)) := by
    intro A_l A_0 s
    simp only [Tm.dsubst1, Tm.coe, Tm.dsubst, Cof.dsubst, Ty.dshift, Ty.dsubst_comp,
      DSub.single_shift, Ty.dsubst_id, dsub_lift_single_wk1, Dim.dshift, Dim.subst_comp,
      Dim.subst_id, Dim.subst_var, Dim.subst_zero, Dim.subst_one, DSub.single, Fin.cases_zero]
  have hf_r1_eq : f_j1.dsubst1 r = f_r1 := hf_j_at A_line1 A_r'1 r
  have hf_r2_eq : f_j2.dsubst1 r = f_r2 := hf_j_at A_line2 A_r'2 r
  -- Step 3: `f_j1.dsubst1 r' ~ .fst (idEquiv A_r'1)` in `PiPer R_r' R_r'`
  have hPiR'v : PerValid S (PiPer R_r' ⟨fun {_} ν _ u1 u2 => R_r'.rel ν u1 u2⟩) :=
    perValid_arrow hRv' hRv'
  have hIdOk := idEquiv_ok hA_r' hKanA_r'
  have hF_r'_id : (PiPer R_r' ⟨fun {_} ν _ u1 u2 => R_r'.rel ν u1 u2⟩).rel DSub.id
      (f_j1.dsubst1 r') (.fst (idEquiv A_r'1)) := by
    rw [hf_j_at A_line1 A_r'1 r']
    have hIdLam : (PiPer R_r' ⟨fun {_} ν _ u1 u2 => R_r'.rel ν u1 u2⟩).rel DSub.id
        (.lam A_r'1 (.var 0)) (.fst (idEquiv A_r'1)) := by
      have hIdRefl : (PiPer R_r' ⟨fun {_} ν _ u1 u2 => R_r'.rel ν u1 u2⟩).rel DSub.id
          (.lam A_r'1 (.var 0)) (.lam A_r'1 (.var 0)) :=
        lam_ok (fun {_ _ _ _} _ => hRv'.res_valid _)
          (fun {_} ν {a1 a2} ha => by
            simpa only [FamPer.at_rel, DSub.id_comp, DSub.comp_id, Tm.dsubst, Tm.tsubst1,
              Tm.tsubst, TSub.single, Fin.cases_zero] using ha)
      have hStep : (PiPer R_r' ⟨fun {_} ν _ u1 u2 => R_r'.rel ν u1 u2⟩).rel DSub.id
          (.fst (idEquiv A_r'1)) (.lam A_r'1 (.var 0)) :=
        hPiR'v.coh_exp_step_left (ψ := DSub.id) hIdRefl
          (fun τ => Steps.single (Step.fst_pair _ _))
      exact fun {_} => hPiR'v.sym hStep
    have hMid : (PiPer R_r' ⟨fun {_} ν _ u1 u2 => R_r'.rel ν u1 u2⟩).rel DSub.id
        (.lam A_r'1 (Tm.coe A_line1.tshift r' r' (.var 0))) (.lam A_r'1 (.var 0)) := by
      refine lam_ok (fun {_ _ _ _} _ => hRv'.res_valid _) fun {q} ν {a1 a2} ha => ?_
      rw [DSub.comp_id] at ha
      have hSub : ((Tm.coe A_line1.tshift r' r' (.var 0)).dsubst ν).tsubst1 a1 =
          Tm.coe (A_line1.dsubst (DSub.lift ν)) (r'.subst ν) (r'.subst ν) a1 := by
        simp only [Tm.coe, Tm.dsubst, Cof.dsubst, Tm.tsubst1, Tm.tsubst, TSub.single, Fin.cases_zero,
          Dim.subst_zero, Dim.subst_one]
        congr 1
        rw [Ty.tshift, Ty.dsubst_tren_comm, ← Ty.tshift, tsub_dshift_single, ← Ty.tsubst1, Ty.tsubst1_tshift]
      rw [hSub]
      have hRefl := com_refl_eq (hLv.res_valid (DSub.lift ν)) (A := A_line1.dsubst (DSub.lift ν))
        (r := r'.subst ν) (r' := r'.subst ν) (φ := .cbot) (t := .abort) (b := a1) rfl
        (by
          rw [CubPer.res_rel, dsub_single_comp_lift]
          exact hRv'.refl_left ha)
      rw [CubPer.res_rel, dsub_single_comp_lift] at hRefl
      simpa only [FamPer.at_rel, DSub.id_comp, DSub.comp_id, Tm.coe, R_r', Tm.dsubst, Tm.tsubst1,
        Tm.tsubst, TSub.single, Fin.cases_zero] using hRv'.trans hRefl ha
    exact fun {_} => hPiR'v.trans hMid hIdLam
  -- Step 4: `E_line1 ~ E_line2` at level `j` and hence `KanTy` by `ihBelow hj`!
  have hE_line : SemTyAt S j E_line1 E_line2 (IsEquivPer R_r'.dshift R_line f_j1) :=
    semTyAt_isEquivTy (semTyAt_dsubst DSub.shift hA_r') hLine hf_j
  have hKanE : KanTy S j E_line1 E_line2 (IsEquivPer R_r'.dshift R_line f_j1) := ihBelow hj hE_line
  -- Step 5: `Tm.coe E_line1 r' r (.snd (idEquiv A_r'1)) ~ Tm.coe E_line2 r' r (.snd (idEquiv A_r'2))`
  have hResE_r' : (IsEquivPer R_r'.dshift R_line f_j1).res (DSub.single r') =
      IsEquivPer R_r' R_r' (.fst (idEquiv A_r'1)) := by
    rw [isEquivPer_res, CubPer.res_comp, DSub.single_shift, CubPer.res_id]
    exact isEquivPer_eq_fn hRv' hRv' hF_r'_id
  have hResE_r : (IsEquivPer R_r'.dshift R_line f_j1).res (DSub.single r) =
      IsEquivPer R_r' R_r f_r1 := by
    rw [isEquivPer_res, CubPer.res_comp, DSub.single_shift, CubPer.res_id, ← Tm.dsubst1, hf_r1_eq]
  have hSndBase : (IsEquivPer R_r'.dshift R_line f_j1).rel (DSub.single r')
      (.snd (idEquiv A_r'1)) (.snd (idEquiv A_r'2)) := by
    rw [← CubPer.res_rel_id, hResE_r']
    have hs : (IsEquivPer (R_r'.res DSub.id) (R_r'.res DSub.id) (.fst (idEquiv A_r'1))).rel DSub.id
        (.snd (idEquiv A_r'1)) (.snd (idEquiv A_r'2)) := hIdOk.2
    rw [CubPer.res_id] at hs
    exact fun {_} => hs
  have hCoeE : (IsEquivPer R_r'.dshift R_line f_j1).rel (DSub.single r)
      (Tm.coe E_line1 r' r (.snd (idEquiv A_r'1)))
      (Tm.coe E_line2 r' r (.snd (idEquiv A_r'2))) :=
    hKanE.coe (semTyAt_refl_left hE_line) (semTyAt_refl_right hE_line) r' r hSndBase
  -- Step 6: `f_r1 ~ f_r2` in `PiPer R_r' R_r`
  have hf_r : (PiPer R_r' ⟨fun {_} ν _ u1 u2 => R_r.rel ν u1 u2⟩).rel DSub.id f_r1 f_r2 := by
    rw [← hf_r1_eq, ← hf_r2_eq]
    intro q ν a1 a2 ha
    have hS : DSub.comp (DSub.comp ν (DSub.single r)) DSub.shift = ν := by
      rw [← DSub.comp_assoc, DSub.single_shift, DSub.comp_id]
    have h1 := hf_j (DSub.comp ν (DSub.single r)) a1 a2 (by
      simpa only [CubPer.res_rel, R_r', DSub.comp_id, hS] using ha)
    simpa only [CubPer.res_rel, R_r, DSub.comp_id, Tm.dsubst1, Tm.dsubst_comp] using h1
  -- Helper: `EquivPer` family `.at` simplification
  have hEqAt : ∀ {q : Nat} (ν : DSub q p) (f : Tm q 0),
      (FamPer.mk fun {_} ν fn t1 t2 =>
        (IsEquivPer (R_r'.res ν) (R_r.res ν) fn).rel DSub.id t1 t2).at ν f =
      IsEquivPer (R_r'.res ν) (R_r.res ν) f := by
    intro q ν f; ext m τ u1 u2
    rw [FamPer.at_rel, ← CubPer.res_rel_id, isEquivPer_res]
    rw [CubPer.res_comp (R := R_r'), CubPer.res_comp (R := R_r)]
  have hPiV := perValid_arrow hRv' hRv
  -- Assemble Part 1: `uEquiv r r' t1 ~ uEquiv r r' t2`
  have hPart1 : (EquivPer R_r' R_r).rel DSub.id (uEquiv r r' t1) (uEquiv r r' t2) := by
    refine pair_ok hPiV
      (fun {q ν fn1 fn2} hfn => by
        rw [hEqAt]
        refine perValid_isEquiv (hRv'.res_valid ν) (hRv.res_valid ν) fun σ a1 a2 ha => ?_
        have ha' : R_r'.rel (DSub.comp σ ν) a1 a2 := by
          simpa only [CubPer.res_rel, DSub.comp_id] using ha
        have h1' := hfn σ a1 a1 (hRv'.refl_left ha')
        have h2' := hfn σ a2 a1 (hRv'.sym ha')
        simpa only [CubPer.res_rel, DSub.comp_id] using hRv.trans h1' (hRv.sym h2'))
      (fun {q ν fn1 fn2} hfn => by
        rw [hEqAt, hEqAt]
        exact isEquivPer_eq_fn (hRv'.res_valid ν) (hRv.res_valid ν) fun σ a1 a2 ha => by
          have ha' : R_r'.rel (DSub.comp σ ν) a1 a2 := by
            simpa only [CubPer.res_rel, DSub.comp_id] using ha
          simpa only [CubPer.res_rel, DSub.comp_id] using hfn σ a1 a2 ha')
      hf_r ?_
    rw [hEqAt, CubPer.res_id, CubPer.res_id, ← hResE_r, CubPer.res_rel_id]
    exact hCoeE
  refine ⟨hPart1, ?_⟩
  -- Part 2: When `r = r'`, `uEquiv r' r' t1 ~ idEquiv A_r'1`
  intro hrr
  subst hrr
  have hFst : (PiPer R_r' ⟨fun {_} ν _ u1 u2 => R_r'.rel ν u1 u2⟩).rel DSub.id
      (.fst (uEquiv r r t1)) (.fst (idEquiv A_r'1)) := by
    refine hPiR'v.trans (fst_pair_eq hPiR'v (hPiR'v.refl_left hf_r)) ?_
    rw [← hf_r1_eq]; exact hF_r'_id
  have hSnd : (FamPer.mk fun {_} ν fn t1 t2 =>
        (IsEquivPer (R_r'.res ν) (R_r'.res ν) fn).rel DSub.id t1 t2).rel DSub.id
      (.fst (uEquiv r r t1)) (.snd (uEquiv r r t1)) (.snd (idEquiv A_r'1)) := by
    change (IsEquivPer (R_r'.res DSub.id) (R_r'.res DSub.id) (.fst (uEquiv r r t1))).rel DSub.id _ _
    rw [CubPer.res_id]
    have hEqFn := isEquivPer_eq_fn hRv' hRv' hFst
    rw [hEqFn, ← hResE_r']
    have hEv := semTyAt_valid hE_line
    have hEvR' := hEv.res_valid (DSub.single r)
    have hSndStep : ((IsEquivPer R_r'.dshift R_line f_j1).res (DSub.single r)).rel DSub.id
        (.snd (uEquiv r r t1)) (Tm.coe E_line1 r r (.snd (idEquiv A_r'1))) :=
      snd_pair_eq hEvR' (a := f_r1) (by
        rw [CubPer.res_rel, DSub.id_comp]; exact fun {_} => hEv.refl_left hCoeE)
    have hReflCoe : ((IsEquivPer R_r'.dshift R_line f_j1).res (DSub.single r)).rel DSub.id
        (Tm.coe E_line1 r r (.snd (idEquiv A_r'1))) (.snd (idEquiv A_r'1)) := by
      rw [CubPer.res_rel, DSub.id_comp]
      exact fun {_} => com_refl_eq hEv (A := E_line1) (r := r) (r' := r) (φ := .cbot)
        (t := .abort) (b := .snd (idEquiv A_r'1)) rfl (hEv.refl_left hSndBase)
    exact fun {_} => hEvR'.trans hSndStep hReflCoe
  exact ⟨hFst, hSnd⟩

/-- Semantic soundness of `comUReduct` in `UnivPer S j` (Angiuli et al. §2.12). -/
theorem comUReduct_ok {S : Sig} {l j k : Nat} (hj : j < l)
    (ihBelow : ∀ {j' : Nat}, j' < l → ∀ {d' : Nat} {T1 T2 : Ty d' 0} {R : CubPer d'},
      SemTyAt S j' T1 T2 R → KanTy S j' T1 T2 R)
    {r r' : Dim k} {φ1 φ2 : Cof k} {t1 t2 : Tm (k + 1) 0} {b1 b2 : Tm k 0}
    (hφ : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 ↔ CofSat τ φ2)
    (ht : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
      (UnivPer S j).rel (DSub.lift τ) (t1.dsubst (DSub.lift τ)) (t2.dsubst (DSub.lift τ)))
    (hb : (UnivPer S j).rel (DSub.single r) b1 b2)
    (hbd : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
      (UnivPer S j).rel (DSub.comp τ (DSub.single r)) ((t1.dsubst1 r).dsubst τ) (b1.dsubst τ)) :
    (UnivPer S j).rel DSub.id (comUReduct r r' φ1 t1 b1) (comUReduct r r' φ2 t2 b2) := by
  obtain ⟨RB, hB⟩ := hb
  have hBv := semTyAt_valid hB
  have hKanB : KanTy S j (.el b1) (.el b2) RB := ihBelow hj hB
  have hUv : PerValid S (UnivPer S j (d := k)) := perValid_univ
  let δ1 : Cof k := .cor φ1 (.ceq r r')
  let δ2 : Cof k := .cor φ2 (.ceq r r')
  let T_code1 : Tm k 0 := .split φ1 (t1.dsubst1 r') (.ceq r r') b1
  let T_code2 : Tm k 0 := .split φ2 (t2.dsubst1 r') (.ceq r r') b2
  let E_code1 : Tm k 0 := .split φ1 (uEquiv r r' t1) (.ceq r r') (idEquiv (.el b1))
  let E_code2 : Tm k 0 := .split φ2 (uEquiv r r' t2) (.ceq r r') (idEquiv (.el b2))
  -- Check `comUReduct` equals `.cGlue δ T_code E_code b` definitionally
  change (UnivPer S j).rel DSub.id (.cGlue δ1 T_code1 E_code1 b1) (.cGlue δ2 T_code2 E_code2 b2)
  -- Helper 1: `δ1 ↔ δ2`
  have hδ : ∀ {m : Nat} (τ : DSub m k), CofSat τ δ1 ↔ CofSat τ δ2 := fun τ => by
    simp only [δ1, δ2, CofSat, hφ τ]
  -- Helper 2: `t1[r'][ρ] ~ t2[r'][ρ]` when `CofSat ρ φ1`
  have ht_at : ∀ {p : Nat} (ρ : DSub p k), CofSat ρ φ1 →
      (UnivPer S j).rel ρ ((t1.dsubst1 r').dsubst ρ) ((t2.dsubst1 r').dsubst ρ) := fun ρ hρ => by
    obtain ⟨R_l, hL⟩ := ht ρ hρ
    have hD := semTyAt_dsubst (DSub.single (r'.subst ρ)) hL
    rw [Ty.dsubst, Ty.dsubst, ← Tm.dsubst1, ← Tm.dsubst1, ← Tm.dsubst1_dsubst, ← Tm.dsubst1_dsubst] at hD
    exact ⟨_, hD⟩
  -- Helper 3: `T_code1[τ] ~ T_code2[τ]` when `CofSat τ δ1`
  have hT_code : ∀ {m : Nat} (τ : DSub m k), CofSat τ δ1 →
      (UnivPer S j).rel τ (T_code1.dsubst τ) (T_code2.dsubst τ) := fun {m} τ hτ => by
    simp only [T_code1, T_code2, Tm.dsubst, Cof.dsubst]
    refine split_ok (perValid_univ (S := S) (j := j) (d := m)) (ψ := DSub.id)
      (fun η => by rw [cofSat_dsubst, cofSat_dsubst]; exact hφ _)
      (fun _ => Iff.rfl)
      ((cofSat_dsubst DSub.id τ δ1).mpr (by simpa only [DSub.id_comp] using hτ))
      (fun η hη => by
        rw [cofSat_dsubst] at hη
        obtain ⟨R, hR⟩ := ht_at (DSub.comp η τ) hη
        exact ⟨R, by simpa only [Tm.dsubst_comp, DSub.comp_assoc] using hR⟩)
      (fun η _ => ⟨RB.res (DSub.comp η τ), by
        simpa only [Ty.dsubst, Tm.dsubst_comp] using semTyAt_dsubst (DSub.comp η τ) hB⟩)
      (fun η hη1 hη2 => by
        rw [cofSat_dsubst] at hη1
        simp only [CofSat, Dim.subst_comp] at hη2
        have hrr : r.subst (DSub.comp η τ) = r'.subst (DSub.comp η τ) := hη2
        have heq : (t1.dsubst1 r).dsubst (DSub.comp η τ) = (t1.dsubst1 r').dsubst (DSub.comp η τ) := by
          rw [Tm.dsubst1_dsubst, Tm.dsubst1_dsubst, hrr]
        obtain ⟨R, hR⟩ := hbd (DSub.comp η τ) hη1
        rw [heq] at hR
        exact ⟨R, by simpa only [Tm.dsubst_comp, DSub.comp_assoc] using hR⟩)
  -- Helper 4: `(SplitElPer S j T_code1).res ρ` on face `φ1` and face `r = r'`
  have hSplit_l : ∀ {p : Nat} (ρ : DSub p k), CofSat ρ φ1 →
      ∀ {R_l : CubPer (p + 1)},
        SemTyAt S j (.el (t1.dsubst (DSub.lift ρ))) (.el (t2.dsubst (DSub.lift ρ))) R_l →
        (SplitElPer S j T_code1).res ρ = R_l.res (DSub.single (r'.subst ρ)) := by
    intro p ρ hρ R_l hL
    have hD : SemTyAt S j (.el ((t1.dsubst1 r').dsubst ρ)) (.el ((t2.dsubst1 r').dsubst ρ))
        (R_l.res (DSub.single (r'.subst ρ))) := by
      have h0 := semTyAt_dsubst (DSub.single (r'.subst ρ)) hL
      rw [Ty.dsubst, Ty.dsubst, ← Tm.dsubst1, ← Tm.dsubst1, ← Tm.dsubst1_dsubst, ← Tm.dsubst1_dsubst] at h0
      exact h0
    have hSp : (UnivPer S j).rel DSub.id (T_code1.dsubst ρ) ((t1.dsubst1 r').dsubst ρ) := by
      simp only [T_code1, Tm.dsubst, Cof.dsubst]
      exact split_l_eq (perValid_univ (S := S) (j := j) (d := p))
        ((cofSat_dsubst DSub.id ρ φ1).mpr (by simpa only [DSub.id_comp] using hρ))
        ⟨_, semTyAt_refl_left hD⟩
    obtain ⟨R', hR'⟩ := hSp
    have hEq := semTyAt_unique_right hR' (semTyAt_refl_left hD)
    rw [hEq] at hR'
    exact splitElPer_res_eq hR'
  have hSplit_r : ∀ {p : Nat} (ρ : DSub p k), r.subst ρ = r'.subst ρ →
      (SplitElPer S j T_code1).res ρ = RB.res ρ := by
    intro p ρ hrr
    have hSp : (UnivPer S j).rel DSub.id (T_code1.dsubst ρ) (b1.dsubst ρ) := by
      simp only [T_code1, Tm.dsubst, Cof.dsubst]
      refine split_r_eq (perValid_univ (S := S) (j := j) (d := p))
        (by simp only [CofSat, Dim.subst_id]; exact hrr)
        ⟨RB.res ρ, semTyAt_dsubst ρ (semTyAt_refl_left hB)⟩ fun ν hν => ?_
      rw [cofSat_dsubst] at hν
      have hrrν : r.subst (DSub.comp ν ρ) = r'.subst (DSub.comp ν ρ) := by
        rw [← Dim.subst_comp, ← Dim.subst_comp, hrr]
      have heq : (t1.dsubst1 r).dsubst (DSub.comp ν ρ) = (t1.dsubst1 r').dsubst (DSub.comp ν ρ) := by
        rw [Tm.dsubst1_dsubst, Tm.dsubst1_dsubst, hrrν]
      obtain ⟨R, hR⟩ := hbd (DSub.comp ν ρ) hν
      rw [heq] at hR
      exact ⟨R, by simpa only [Tm.dsubst_comp, DSub.comp_assoc] using hR⟩
    obtain ⟨R', hR'⟩ := hSp
    have hEq := semTyAt_unique_right hR' (semTyAt_dsubst ρ (semTyAt_refl_left hB))
    rw [hEq] at hR'
    exact splitElPer_res_eq hR'
  -- Apply `cGlue_ok`!
  refine cGlue_ok hδ hT_code hB fun {m} τ hτ => ?_
  obtain ⟨R_τ, hT_τ⟩ := hT_code τ hτ
  have hRT_eq : (SplitElPer S j T_code1).res τ = R_τ := splitElPer_res_eq hT_τ
  have hTv_τ : PerValid S ((SplitElPer S j T_code1).res τ) := by rw [hRT_eq]; exact semTyAt_valid hT_τ
  have hEv_τ := perValid_equiv hTv_τ (hBv.res_valid τ)
  simp only [E_code1, E_code2, Tm.dsubst, Cof.dsubst]
  refine split_ok hEv_τ (ψ := DSub.id)
    (fun η => by rw [cofSat_dsubst, cofSat_dsubst]; exact hφ _)
    (fun _ => Iff.rfl)
    ((cofSat_dsubst DSub.id τ δ1).mpr (by simpa only [DSub.id_comp] using hτ))
    ?_ ?_ ?_
  · -- Left branch (`φ1` holds at `ρ = η.comp τ`): use `uEquiv_ok`!
    intro p η hη
    rw [cofSat_dsubst] at hη
    let ρ : DSub p k := DSub.comp η τ
    obtain ⟨R_l, hL⟩ := ht ρ hη
    have hRT_ρ : ((SplitElPer S j T_code1).res τ).res η = R_l.res (DSub.single (r'.subst ρ)) := by
      rw [CubPer.res_comp]; exact hSplit_l ρ hη hL
    have hRB_ρ : (RB.res τ).res η = R_l.res (DSub.single (r.subst ρ)) := by
      rw [CubPer.res_comp]
      obtain ⟨R', hR'⟩ := hbd ρ hη
      have hDr : SemTyAt S j (.el ((t1.dsubst1 r).dsubst ρ)) (.el ((t2.dsubst1 r).dsubst ρ))
          (R_l.res (DSub.single (r.subst ρ))) := by
        have h0 := semTyAt_dsubst (DSub.single (r.subst ρ)) hL
        rw [Ty.dsubst, Ty.dsubst, ← Tm.dsubst1, ← Tm.dsubst1, ← Tm.dsubst1_dsubst, ← Tm.dsubst1_dsubst] at h0
        exact h0
      have h1 := semTyAt_unique_left hR' hDr
      have h2 := semTyAt_unique_right hR' (semTyAt_dsubst ρ (semTyAt_refl_left hB))
      rw [← h2, h1]
    rw [DSub.comp_id, ← CubPer.res_rel_id, equivPer_res, hRT_ρ, hRB_ρ, Tm.dsubst_comp, Tm.dsubst_comp,
      uEquiv_dsubst, uEquiv_dsubst]
    exact (uEquiv_ok hj ihBelow hL (r.subst ρ) (r'.subst ρ)).1
  · -- Right branch (`r = r'` holds at `ρ = η.comp τ`): use `idEquiv_ok`!
    intro p η hη
    simp only [CofSat, Dim.subst_comp] at hη
    let ρ : DSub p k := DSub.comp η τ
    have hRT_ρ : ((SplitElPer S j T_code1).res τ).res η = RB.res ρ := by
      rw [CubPer.res_comp]; exact hSplit_r ρ hη
    rw [DSub.comp_id, ← CubPer.res_rel_id, equivPer_res, hRT_ρ, CubPer.res_comp,
      Tm.dsubst_comp, Tm.dsubst_comp, idEquiv_dsubst, idEquiv_dsubst]
    exact idEquiv_ok (semTyAt_dsubst ρ hB) (kanTy_dsubst ρ hKanB)
  · -- Overlap (`φ1` and `r = r'` both hold at `ρ = η.comp τ`): `uEquiv ~ idEquiv (El t1[r']) ~ idEquiv (El b1)`!
    intro p η hη1 hη2
    rw [cofSat_dsubst] at hη1
    simp only [CofSat, Dim.subst_comp] at hη2
    let ρ : DSub p k := DSub.comp η τ
    have hrr : r.subst ρ = r'.subst ρ := hη2
    obtain ⟨R_l, hL⟩ := ht ρ hη1
    have hRT_ρ : ((SplitElPer S j T_code1).res τ).res η = RB.res ρ := by
      rw [CubPer.res_comp]; exact hSplit_r ρ hrr
    have hRB_eq : R_l.res (DSub.single (r'.subst ρ)) = RB.res ρ := by
      rw [← hSplit_l ρ hη1 hL, hSplit_r ρ hrr]
    rw [DSub.comp_id, ← CubPer.res_rel_id, equivPer_res, hRT_ρ, CubPer.res_comp,
      Tm.dsubst_comp, Tm.dsubst_comp, uEquiv_dsubst, idEquiv_dsubst]
    have hU := (uEquiv_ok hj ihBelow hL (r'.subst ρ) (r'.subst ρ)).2 rfl
    rw [hRB_eq] at hU
    rw [hrr]
    have hEqB : SemTyAt S j (.el ((t1.dsubst (DSub.lift ρ)).dsubst1 (r'.subst ρ)))
        (.el (b1.dsubst ρ)) (RB.res ρ) := by
      obtain ⟨R', hR'⟩ := hbd ρ hη1
      rw [Tm.dsubst1_dsubst, hrr] at hR'
      have hEq := semTyAt_unique_right hR' (semTyAt_dsubst ρ (semTyAt_refl_left hB))
      rwa [hEq] at hR'
    have hIdEq := idEquiv_ok hEqB (ihBelow hj hEqB)
    exact (perValid_equiv (hBv.res_valid ρ) (hBv.res_valid ρ)).trans hU hIdEq

/-- `U j` (`j < l`) is `KanTy` (Angiuli et al. §2.12), parameterized by outer strong IH `ihBelow`. -/
theorem kanTy_u {S : Sig} {l j d : Nat} (hj : j < l) {T1 T2 : Ty d 0}
    (hSteps : ∀ {k : Nat} (ψ : DSub k d), TySteps S (T1.dsubst ψ) (.u j) ∧ TySteps S (T2.dsubst ψ) (.u j))
    (ihBelow : ∀ {j' : Nat}, j' < l → ∀ {d' : Nat} {A1 A2 : Ty d' 0} {R : CubPer d'},
      SemTyAt S j' A1 A2 R → KanTy S j' A1 A2 R) :
    KanTy S l T1 T2 (UnivPer S j) := by
  intro k σ A1 A2 hA1 hA2 r r' φ1 φ2 t1 t2 b1 b2 hφ ht hb hbd
  have hUv : PerValid S (UnivPer S j (d := k + 1)) := perValid_univ
  rw [univPer_res] at hA1 hA2
  refine com_from_reduct (RA := UnivPer S j (d := k + 1)) hUv hφ
    (fun τ hτ => ht τ hτ) hb (fun τ hτ => hbd τ hτ) fun _ _ => ?_
  let w1 := comUReduct r r' φ1 t1 b1
  let w2 := comUReduct r r' φ2 t2 b2
  have hw12 : (UnivPer S j).rel (DSub.single r') w1 w2 :=
    comUReduct_ok hj ihBelow hφ ht hb hbd
  -- Derive `hbd2 : (t2.dsubst1 r)[τ] ~ b2[τ]` from `hbd`, `ht`, `hb`
  have hbd2 : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
      (UnivPer S j).rel (DSub.comp τ (DSub.single r)) ((t2.dsubst1 r).dsubst τ) (b2.dsubst τ) := fun τ hτ => by
    obtain ⟨R_l, hL⟩ := ht τ hτ
    have hDr : SemTyAt S j (.el ((t1.dsubst1 r).dsubst τ)) (.el ((t2.dsubst1 r).dsubst τ))
        (R_l.res (DSub.single (r.subst τ))) := by
      have h0 := semTyAt_dsubst (DSub.single (r.subst τ)) hL
      rw [Ty.dsubst, Ty.dsubst, ← Tm.dsubst1, ← Tm.dsubst1, ← Tm.dsubst1_dsubst, ← Tm.dsubst1_dsubst] at h0
      exact h0
    have h12 : (UnivPer S j).rel (DSub.comp τ (DSub.single r))
        ((t1.dsubst1 r).dsubst τ) ((t2.dsubst1 r).dsubst τ) := ⟨_, hDr⟩
    have hbτ : (UnivPer S j).rel (DSub.comp τ (DSub.single r)) (b1.dsubst τ) (b2.dsubst τ) :=
      hUv.res τ hb
    exact hUv.trans (hUv.sym h12) (hUv.trans (hbd τ hτ) hbτ)
  refine ⟨w1, w2, hw12, ?_, ?_, ?_⟩
  · -- Face `r[τ] = r'[τ]`: `b1[τ] ~ w1[τ]` and `b2[τ] ~ w2[τ]`
    intro m τ hrr
    have hUvm : PerValid S (UnivPer S j (d := m)) := perValid_univ
    have hFace : ∀ (φ : Cof k) (t : Tm (k + 1) 0) (b : Tm k 0),
        (UnivPer S j).rel DSub.id (b.dsubst τ) (b.dsubst τ) →
        (∀ {p : Nat} (ν : DSub p m), CofSat ν (φ.dsubst τ) →
          (UnivPer S j).rel DSub.id (((t.dsubst1 r').dsubst τ).dsubst ν) ((b.dsubst τ).dsubst ν)) →
        (UnivPer S j).rel (DSub.comp τ (DSub.single r')) (b.dsubst τ) ((comUReduct r r' φ t b).dsubst τ) := by
      intro φ t b hbτ hov
      rw [comUReduct_dsubst]
      have hrrId : CofSat DSub.id (.ceq (r.subst τ) (r'.subst τ)) := by
        simp only [CofSat, Dim.subst_id]; exact hrr
      have hCov : CofSat DSub.id (.cor (φ.dsubst τ) (.ceq (r.subst τ) (r'.subst τ))) :=
        Or.inr hrrId
      have hSp : (UnivPer S j).rel DSub.id
          (.split (φ.dsubst τ) ((t.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ)) (.ceq (r.subst τ) (r'.subst τ)) (b.dsubst τ))
          (b.dsubst τ) := by
        refine split_r_eq hUvm hrrId hbτ fun ν hν => ?_
        obtain ⟨R, hR⟩ := hov ν hν
        exact ⟨R, by simpa only [Tm.dsubst1_dsubst] using hR⟩
      exact hUvm.sym (hUvm.trans (cGlue_face_ok hCov (hUvm.refl_left hSp)) hSp)
    obtain ⟨RB, hB⟩ := hb
    refine ⟨hFace φ1 t1 b1 ⟨RB.res τ, semTyAt_dsubst τ (semTyAt_refl_left hB)⟩ (fun ν hν => ?_),
            hFace φ2 t2 b2 ⟨RB.res τ, semTyAt_dsubst τ (semTyAt_refl_right hB)⟩ (fun ν hν => ?_)⟩
    · rw [cofSat_dsubst] at hν
      have hrrν : r.subst (DSub.comp ν τ) = r'.subst (DSub.comp ν τ) := by
        rw [← Dim.subst_comp, ← Dim.subst_comp, hrr]
      have heq : (t1.dsubst1 r).dsubst (DSub.comp ν τ) = (t1.dsubst1 r').dsubst (DSub.comp ν τ) := by
        rw [Tm.dsubst1_dsubst, Tm.dsubst1_dsubst, hrrν]
      obtain ⟨R, hR⟩ := hbd (DSub.comp ν τ) hν
      rw [heq] at hR
      exact ⟨R, by simpa only [Tm.dsubst_comp, DSub.comp_assoc] using hR⟩
    · rw [cofSat_dsubst] at hν
      have hν1 := (hφ _).mpr hν
      have hrrν : r.subst (DSub.comp ν τ) = r'.subst (DSub.comp ν τ) := by
        rw [← Dim.subst_comp, ← Dim.subst_comp, hrr]
      have heq : (t2.dsubst1 r).dsubst (DSub.comp ν τ) = (t2.dsubst1 r').dsubst (DSub.comp ν τ) := by
        rw [Tm.dsubst1_dsubst, Tm.dsubst1_dsubst, hrrν]
      obtain ⟨R, hR⟩ := hbd2 (DSub.comp ν τ) hν1
      rw [heq] at hR
      exact ⟨R, by simpa only [Tm.dsubst_comp, DSub.comp_assoc] using hR⟩
  · -- Face `CofSat τ φ1`: `(t1[r'])[τ] ~ w1[τ]` and `(t2[r'])[τ] ~ w2[τ]`
    intro m τ hτ
    have hUvm : PerValid S (UnivPer S j (d := m)) := perValid_univ
    obtain ⟨R_l, hL⟩ := ht τ hτ
    have hDr' : SemTyAt S j (.el ((t1.dsubst1 r').dsubst τ)) (.el ((t2.dsubst1 r').dsubst τ))
        (R_l.res (DSub.single (r'.subst τ))) := by
      have h0 := semTyAt_dsubst (DSub.single (r'.subst τ)) hL
      rw [Ty.dsubst, Ty.dsubst, ← Tm.dsubst1, ← Tm.dsubst1, ← Tm.dsubst1_dsubst, ← Tm.dsubst1_dsubst] at h0
      exact h0
    have hFace : ∀ (φ : Cof k) (t : Tm (k + 1) 0) (b : Tm k 0),
        CofSat τ φ →
        (UnivPer S j).rel DSub.id ((t.dsubst1 r').dsubst τ) ((t.dsubst1 r').dsubst τ) →
        (UnivPer S j).rel (DSub.comp τ (DSub.single r')) ((t.dsubst1 r').dsubst τ) ((comUReduct r r' φ t b).dsubst τ) := by
      intro φ t b hφτ htτ
      rw [comUReduct_dsubst]
      have hφId : CofSat DSub.id (φ.dsubst τ) :=
        (cofSat_dsubst DSub.id τ φ).mpr (by simpa only [DSub.id_comp] using hφτ)
      have hCov : CofSat DSub.id (.cor (φ.dsubst τ) (.ceq (r.subst τ) (r'.subst τ))) :=
        Or.inl hφId
      have hSp : (UnivPer S j).rel DSub.id
          (.split (φ.dsubst τ) ((t.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ)) (.ceq (r.subst τ) (r'.subst τ)) (b.dsubst τ))
          ((t.dsubst1 r').dsubst τ) := by
        rw [← Tm.dsubst1_dsubst]
        exact split_l_eq hUvm hφId htτ
      exact hUvm.sym (hUvm.trans (cGlue_face_ok hCov (hUvm.refl_left hSp)) hSp)
    exact ⟨hFace φ1 t1 b1 hτ ⟨_, semTyAt_refl_left hDr'⟩,
           hFace φ2 t2 b2 ((hφ τ).mp hτ) ⟨_, semTyAt_refl_right hDr'⟩⟩
  · -- Open face (`r[τ] ≠ r'[τ]` and `¬ CofSat τ φ1`): step via `Step.com_u`!
    intro m τ hrrτ hφτ
    have hφτ2 : ¬ CofSat τ φ2 := fun h => hφτ ((hφ τ).mpr h)
    have hf1 := (cofEvalId_dsubst_false_iff τ φ1).mpr hφτ
    have hf2 := (cofEvalId_dsubst_false_iff τ φ2).mpr hφτ2
    have hs1 := semTyAt_head_u hA1 (hSteps σ).1 (DSub.lift τ)
    have hs2 := semTyAt_head_u hA2 (hSteps σ).2 (DSub.lift τ)
    refine ⟨w1.dsubst τ, w2.dsubst τ, ?_, ?_,
      hUv.refl_left (hUv.res τ hw12), hUv.refl_right (hUv.res τ hw12)⟩
    · rw [comUReduct_dsubst]
      exact (steps_com_ty hrrτ hf1 hs1).trans (Steps.single (.com_u j _ _ _ _ _ hrrτ hf1))
    · rw [comUReduct_dsubst]
      exact (steps_com_ty hrrτ hf2 hs2).trans (Steps.single (.com_u j _ _ _ _ _ hrrτ hf2))

/-! ## 7. Main Theorem (`semTyAt_kanTy`) and Corollaries for `Interp.lean` -/

/-- Every semantic type at any finite universe level `l : Nat` supports dependent Kan
    composition (`KanTy`). Proved by outer strong induction on `l` and inner structural
    induction (`SemTyStep.ind`) over all 10 canonical type formers of `F3`. -/
theorem semTyAt_kanTy {S : Sig} :
    ∀ (l : Nat) {d : Nat} {T1 T2 : Ty d 0} {R : CubPer d},
      SemTyAt S l T1 T2 R → KanTy S l T1 T2 R := by
  intro l
  refine Nat.strongRecOn (motive := fun l =>
    ∀ {d : Nat} {T1 T2 : Ty d 0} {R : CubPer d}, SemTyAt S l T1 T2 R → KanTy S l T1 T2 R) l
    fun l ihBelow => ?_
  intro d T1 T2 R h
  have hBelow' : ∀ {j : Nat}, j < l → ∀ {d' : Nat} {A1 A2 : Ty d' 0} {R' : CubPer d'},
      SemTyAt S j A1 A2 R' → KanTy S j A1 A2 R' :=
    fun {_} hj {_ _ _ _} => ihBelow _ hj
  exact fun {_} => SemTyStep.ind (S := S) (l := l) (Below := SemTyBelow S l)
    (P := fun {d} T1 T2 R => KanTy S l T1 T2 R)
    (fun _ => kanTy_empty)
    (fun hs => kanTy_unit hs)
    (fun hs => kanTy_bool hs)
    (fun hs => kanTy_nat hs)
    (fun j hj hs => by
      rw [univPerBelow_eq_univPer hj]
      exact kanTy_u hj hs hBelow')
    (fun _ _ hA0 ihA0 hB0 ihB0 hBr =>
      kanTy_sum hA0 ihA0 hB0 ihB0 fun ψ => by
        obtain ⟨X1, Y1, X2, Y2, hs1, hs2, hX1, _, hY1, _, hX2, _, hY2, _⟩ := hBr ψ
        exact ⟨X1, Y1, X2, Y2, hs1, hs2, hX1, hY1, hX2, hY2⟩)
    (fun _ _ hA0 ihA0 hB0 hBr =>
      kanTy_pi hA0 (fun {_} ψ {_ _} ha => (hB0 ψ ha).1) ihA0 (fun {_} ψ {_ _} ha => (hB0 ψ ha).2) fun ψ => by
        obtain ⟨X1, X2, Y1, Y2, hs1, hs2, hX1, _, hX2, _, hY1, hY2⟩ := hBr ψ
        exact ⟨X1, X2, Y1, Y2, hs1, hs2, hX1, hX2,
          fun {_} τ {_} ha => (hY1 τ ha).1, fun {_} τ {_} ha => (hY2 τ ha).1⟩)
    (fun _ _ hA0 ihA0 hB0 hBr =>
      kanTy_sigma hA0 (fun {_} ψ {_ _} ha => (hB0 ψ ha).1) ihA0 (fun {_} ψ {_ _} ha => (hB0 ψ ha).2) fun ψ => by
        obtain ⟨X1, X2, Y1, Y2, hs1, hs2, hX1, _, hX2, _, hY1, hY2⟩ := hBr ψ
        exact ⟨X1, X2, Y1, Y2, hs1, hs2, hX1, hX2,
          fun {_} τ {_} ha => (hY1 τ ha).1, fun {_} τ {_} ha => (hY2 τ ha).1⟩)
    (fun _ _ hA0 ihA0 _ _ _ _ hBr =>
      kanTy_pathP hA0 ihA0 fun ψ => by
        obtain ⟨X1, X2, u0, u1, v0, v1, hs1, hs2, hX1, _, hX2, _, hu0, hv0, hu1, hv1⟩ := hBr ψ
        exact ⟨X1, X2, u0, u1, v0, v1, hs1, hs2, hX1, hX2, hu0, hv0, hu1, hv1⟩)
    (fun _ _ _ _ _ _ _ hG0 hB0 ihB0 he0 hTface hF1 hF2 hBr =>
      kanTy_glue
        (fun ψ hψ => (hG0 ψ hψ).1) hB0
        (fun ψ hψ => by
          have hEv := perValid_equiv (semTyAt_valid (hG0 ψ hψ).1) ((semTyAt_valid hB0).res_valid ψ)
          exact hEv.refl_right (he0 ψ hψ).1)
        (fun ψ hψ => (hG0 ψ hψ).2) ihB0
        (fun ψ hψ => (hTface ψ hψ).2)
        (fun ψ hψ => (hF1 ψ hψ).1)
        (fun ψ hψ => (hF2 ψ hψ).1)
        (fun ψ hψ => by
          obtain ⟨φ1, G1, e1, B1, φ2, G2, e2, B2, hf1, hf2, hs1, hs2, hφ1, hφ2,
            hG1, hG2, hB1, _, hB2, _, he⟩ := hBr ψ hψ
          exact ⟨φ1, φ2, G1, G2, B1, B2, e1, e2, hf1, hf2, hs1, hs2, hφ1, hφ2,
            fun τ hτ => (hG1 τ hτ).1, fun τ hτ => (hG2 τ hτ).1, hB1, hB2, he⟩))
    h

/-- Dependent Kan composition (`com`) soundness at `DSub.id` for any semantic type line. -/
theorem semTyAt_com {S : Sig} {l d : Nat} {A1 A2 : Ty (d + 1) 0} {RA : CubPer (d + 1)}
    (hA : SemTyAt S l A1 A2 RA)
    (r r' : Dim d) (φ1 φ2 : Cof d) (t1 t2 : Tm (d + 1) 0) (b1 b2 : Tm d 0)
    (hφ : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ1 ↔ CofSat τ φ2)
    (ht : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ1 →
      RA.rel (DSub.lift τ) (t1.dsubst (DSub.lift τ)) (t2.dsubst (DSub.lift τ)))
    (hb : RA.rel (DSub.single r) b1 b2)
    (hbd : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ1 →
      RA.rel (DSub.comp τ (DSub.single r)) ((t1.dsubst1 r).dsubst τ) (b1.dsubst τ)) :
    RA.rel (DSub.single r') (.com A1 r r' φ1 t1 b1) (.com A2 r r' φ2 t2 b2) :=
  KanTy.com hA (semTyAt_kanTy l hA) r r' φ1 φ2 t1 t2 b1 b2 hφ ht hb hbd

/-- Homogeneous composition (`fhcom`) soundness at `DSub.id` for any semantic type. -/
theorem semTyAt_fhcom {S : Sig} {l d : Nat} {A1 A2 : Ty d 0} {RA : CubPer d}
    (hA : SemTyAt S l A1 A2 RA)
    (r r' : Dim d) (φ1 φ2 : Cof d) (t1 t2 : Tm (d + 1) 0) (b1 b2 : Tm d 0)
    (hφ : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ1 ↔ CofSat τ φ2)
    (ht : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ1 →
      RA.rel (DSub.comp DSub.shift τ) (t1.dsubst (DSub.lift τ)) (t2.dsubst (DSub.lift τ)))
    (hb : RA.rel DSub.id b1 b2)
    (hbd : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ1 →
      RA.rel τ ((t1.dsubst1 r).dsubst τ) (b1.dsubst τ)) :
    RA.rel DSub.id (.fhcom A1 r r' φ1 t1 b1) (.fhcom A2 r r' φ2 t2 b2) := by
  have hHcom := KanTy.hcom (semTyAt_kanTy l hA) (semTyAt_refl_left hA) (semTyAt_refl_right hA)
    r r' φ1 φ2 t1 t2 b1 b2 hφ ht hb hbd
  refine (semTyAt_valid hA).coh_exp_step_both (ψ := DSub.id) hHcom
    (fun τ => by
      simp only [Tm.dsubst, Tm.hcom]
      rw [← Ty.dshift_dsubst]
      exact Steps.single (.fhcom_to_com _ _ _ _ _ _))
    (fun τ => by
      simp only [Tm.dsubst, Tm.hcom]
      rw [← Ty.dshift_dsubst]
      exact Steps.single (.fhcom_to_com _ _ _ _ _ _))

/-- `com A↑ r r' φ t b ~ fhcom A r r' φ t b` in any semantic type `A`. -/
theorem semTyAt_com_fhcom_eq {S : Sig} {l d : Nat} {A : Ty d 0} {RA : CubPer d}
    (hA : SemTyAt S l A A RA)
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) 0) (b : Tm d 0)
    (ht : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      RA.rel (DSub.comp DSub.shift τ) (t.dsubst (DSub.lift τ)) (t.dsubst (DSub.lift τ)))
    (hb : RA.rel DSub.id b b)
    (hbd : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      RA.rel τ ((t.dsubst1 r).dsubst τ) (b.dsubst τ)) :
    RA.rel DSub.id (.com A.dshift r r' φ t b) (.fhcom A r r' φ t b) := by
  have hHcom := KanTy.hcom (semTyAt_kanTy l hA) hA hA r r' φ φ t t b b (fun _ => Iff.rfl) ht hb hbd
  refine (semTyAt_valid hA).sym ((semTyAt_valid hA).coh_exp_step_left (ψ := DSub.id) hHcom fun τ => ?_)
  simp only [Tm.dsubst, Tm.hcom]
  rw [← Ty.dshift_dsubst]
  exact Steps.single (.fhcom_to_com _ _ _ _ _ _)

/-- `idEquiv A` soundness for any semantic type `A1 ~ A2`. -/
theorem semTyAt_idEquiv {S : Sig} {l d : Nat} {A1 A2 : Ty d 0} {RA : CubPer d}
    (hA : SemTyAt S l A1 A2 RA) :
    (EquivPer RA RA).rel DSub.id (idEquiv A1) (idEquiv A2) :=
  idEquiv_ok hA (semTyAt_kanTy l hA)

/-! ### 7B. Constructive `SplitTyPer` and Type-Directed `com` / `fhcom` Computation Equations -/

/-- Constructive PER extraction for a partial type `T : Ty d 0` at level `l`
    (no `Classical.choice`). At any restriction `ψ` where `T[ψ]` is a semantic type
    at level `l`, `(SplitTyPer S l T).res ψ` equals its unique PER. -/
def SplitTyPer (S : Sig) (l : Nat) {d : Nat} (T : Ty d 0) : CubPer d where
  rel {_} ψ u1 u2 :=
    ∃ R : CubPer _, SemTyAt S l (T.dsubst ψ) (T.dsubst ψ) R ∧ R.rel DSub.id u1 u2

theorem splitTyPer_res_eq {S : Sig} {l k d : Nat} {T1 : Ty d 0} {T2 : Ty k 0}
    {ψ : DSub k d} {R : CubPer k}
    (h : SemTyAt S l (T1.dsubst ψ) T2 R) :
    (SplitTyPer S l T1).res ψ = R := by
  have h1 := semTyAt_refl_left h
  ext m τ u1 u2
  simp only [SplitTyPer, CubPer.res_rel]
  constructor
  · rintro ⟨R', hR', hu⟩
    have hD := semTyAt_dsubst τ h1
    rw [Ty.dsubst_comp] at hD
    rw [semTyAt_unique_left hR' hD] at hu
    simpa only [CubPer.res_rel, DSub.id_comp] using hu
  · intro hu
    have hD := semTyAt_dsubst τ h1
    rw [Ty.dsubst_comp] at hD
    exact ⟨R.res τ, hD, by simpa only [CubPer.res_rel, DSub.id_comp] using hu⟩

/-- Universal `com` computation-equation lemma: equates `.com A r r' φ t b` with a
    target reduct `w` once `w` agrees with `b` on `r = r'`, `t[r']` on `φ`, and the
    weak-head reduct on open faces `r ≠ r' ∧ ¬ φ`. -/
theorem com_eq_reduct {S : Sig} {k : Nat} {RA : CubPer (k + 1)} (hRA : PerValid S RA)
    {A : Ty (k + 1) 0} {r r' : Dim k} {φ : Cof k}
    {t : Tm (k + 1) 0} {b w : Tm k 0}
    (hw : RA.rel (DSub.single r') w w)
    (hRefl : ∀ {m : Nat} (τ : DSub m k), r.subst τ = r'.subst τ →
      RA.rel (DSub.comp τ (DSub.single r')) (b.dsubst τ) (w.dsubst τ))
    (hFace : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ →
      RA.rel (DSub.comp τ (DSub.single r')) ((t.dsubst1 r').dsubst τ) (w.dsubst τ))
    (hOpen : ∀ {m : Nat} (τ : DSub m k), r.subst τ ≠ r'.subst τ → ¬ CofSat τ φ →
      ∃ u : Tm m 0,
        Steps S (.com (A.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ)
                  (φ.dsubst τ) (t.dsubst (DSub.lift τ)) (b.dsubst τ)) u ∧
        RA.rel (DSub.comp τ (DSub.single r')) u (w.dsubst τ)) :
    RA.rel (DSub.single r') (.com A r r' φ t b) w := by
  refine hRA.coh_exp_left hw fun {m} τ => ?_
  by_cases hrrτ : r.subst τ = r'.subst τ
  · refine ⟨b.dsubst τ, ?_, hRefl τ hrrτ⟩
    simp only [Tm.dsubst]
    exact Steps.single (.com_refl _ _ _ _ _ _ hrrτ)
  · by_cases hφτ : CofSat τ φ
    · refine ⟨(t.dsubst1 r').dsubst τ, ?_, hFace τ hφτ⟩
      simp only [Tm.dsubst, Tm.dsubst1_dsubst]
      exact Steps.single (.com_face _ _ _ _ _ _ hrrτ ((cofEvalId_dsubst_iff τ φ).mpr hφτ))
    · obtain ⟨u, hsu, huw⟩ := hOpen τ hrrτ hφτ
      exact ⟨u, by simpa only [Tm.dsubst] using hsu, huw⟩

/-- `com .bool r r' φ t b ~ .true` when `t ~ .true` on `φ` and `b ~ .true`. -/
theorem semTyAt_com_bool_true_eq {S : Sig} {d : Nat}
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) 0) (b : Tm d 0)
    (ht : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (BoolPer S).rel (DSub.lift τ) (t.dsubst (DSub.lift τ)) .true)
    (hb : (BoolPer S).rel (DSub.single r) b .true) :
    (BoolPer S).rel (DSub.single r') (.com .bool r r' φ t b) .true := by
  have hBv : PerValid S (BoolPer S (d := d + 1)) := perValid_bool
  refine com_eq_reduct hBv (Or.inl fun _ => ⟨.refl, .refl⟩)
    (fun τ hrr => by
      have h0 := hBv.res τ hb
      rw [dsub_comp_single, hrr, ← dsub_comp_single] at h0
      simpa only [Tm.dsubst] using h0)
    (fun τ hτ => by
      have h0 := hBv.res (DSub.single (r'.subst τ)) (ht τ hτ)
      rw [dsub_single_comp_lift, Tm.dsubst, ← Tm.dsubst1, ← Tm.dsubst1_dsubst] at h0
      exact h0)
    (fun τ hrrτ hφτ => ?_)
  have hf := (cofEvalId_dsubst_false_iff τ φ).mpr hφτ
  have hbt : ∀ {p : Nat} (ν : DSub p _), Steps S (b.dsubst ν) .true := by
    rcases hb with h1 | h2
    · intro p ν; exact (h1 ν).1
    · exfalso; cases steps_nf_eq (h2 DSub.id).2 not_step_true
  exact ⟨.true, (steps_com_bool hrrτ hf (hbt τ)).trans (Steps.single (.com_bool_true _ _ _ _ hrrτ hf)),
    Or.inl fun _ => ⟨.refl, .refl⟩⟩

/-- `com .bool r r' φ t b ~ .false` when `t ~ .false` on `φ` and `b ~ .false`. -/
theorem semTyAt_com_bool_false_eq {S : Sig} {d : Nat}
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) 0) (b : Tm d 0)
    (ht : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (BoolPer S).rel (DSub.lift τ) (t.dsubst (DSub.lift τ)) .false)
    (hb : (BoolPer S).rel (DSub.single r) b .false) :
    (BoolPer S).rel (DSub.single r') (.com .bool r r' φ t b) .false := by
  have hBv : PerValid S (BoolPer S (d := d + 1)) := perValid_bool
  refine com_eq_reduct hBv (Or.inr fun _ => ⟨.refl, .refl⟩)
    (fun τ hrr => by
      have h0 := hBv.res τ hb
      rw [dsub_comp_single, hrr, ← dsub_comp_single] at h0
      simpa only [Tm.dsubst] using h0)
    (fun τ hτ => by
      have h0 := hBv.res (DSub.single (r'.subst τ)) (ht τ hτ)
      rw [dsub_single_comp_lift, Tm.dsubst, ← Tm.dsubst1, ← Tm.dsubst1_dsubst] at h0
      exact h0)
    (fun τ hrrτ hφτ => ?_)
  have hf := (cofEvalId_dsubst_false_iff τ φ).mpr hφτ
  have hbf : ∀ {p : Nat} (ν : DSub p _), Steps S (b.dsubst ν) .false := by
    rcases hb with h1 | h2
    · exfalso; cases steps_nf_eq (h1 DSub.id).2 not_step_false
    · intro p ν; exact (h2 ν).1
  exact ⟨.false, (steps_com_bool hrrτ hf (hbf τ)).trans (Steps.single (.com_bool_false _ _ _ _ hrrτ hf)),
    Or.inr fun _ => ⟨.refl, .refl⟩⟩

/-- `com .nat r r' φ t b ~ .zero` when `t ~ .zero` on `φ` and `b ~ .zero`. -/
theorem semTyAt_com_nat_zero_eq {S : Sig} {d : Nat}
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) 0) (b : Tm d 0)
    (ht : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (NatPer S).rel (DSub.lift τ) (t.dsubst (DSub.lift τ)) .zero)
    (hb : (NatPer S).rel (DSub.single r) b .zero) :
    (NatPer S).rel (DSub.single r') (.com .nat r r' φ t b) .zero := by
  have hNv : PerValid S (NatPer S (d := d + 1)) := perValid_nat
  refine com_eq_reduct hNv ⟨0, fun _ => ⟨.refl, .refl⟩⟩
    (fun τ hrr => by
      have h0 := hNv.res τ hb
      rw [dsub_comp_single, hrr, ← dsub_comp_single] at h0
      simpa only [Tm.dsubst] using h0)
    (fun τ hτ => by
      have h0 := hNv.res (DSub.single (r'.subst τ)) (ht τ hτ)
      rw [dsub_single_comp_lift, Tm.dsubst, ← Tm.dsubst1, ← Tm.dsubst1_dsubst] at h0
      exact h0)
    (fun τ hrrτ hφτ => ?_)
  have hf := (cofEvalId_dsubst_false_iff τ φ).mpr hφτ
  have hbz : Steps S (b.dsubst τ) .zero := by
    obtain ⟨n, hbn⟩ := hb
    cases n with
    | zero => exact (hbn τ).1
    | succ _ =>
      obtain ⟨_, _, _, hs2, _⟩ := hbn DSub.id
      cases steps_nf_eq hs2 not_step_zero
  exact ⟨.zero, (steps_com_nat hrrτ hf hbz).trans (Steps.single (.com_nat_zero _ _ _ _ hrrτ hf)),
    ⟨0, fun _ => ⟨.refl, .refl⟩⟩⟩

/-- `com .nat r r' φ t b ~ .succ (.com .nat r r' φ t0 b0)` when `t ~ .succ t0` and `b ~ .succ b0`. -/
theorem semTyAt_com_nat_succ_eq {S : Sig} {d : Nat}
    (r r' : Dim d) (φ : Cof d) (t t0 : Tm (d + 1) 0) (b b0 : Tm d 0)
    (ht0 : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (NatPer S).rel (DSub.lift τ) (t0.dsubst (DSub.lift τ)) (t0.dsubst (DSub.lift τ)))
    (hteq : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (NatPer S).rel (DSub.lift τ) (t.dsubst (DSub.lift τ)) (.succ (t0.dsubst (DSub.lift τ))))
    (hb0 : (NatPer S).rel (DSub.single r) b0 b0)
    (hbeq : (NatPer S).rel (DSub.single r) b (.succ b0))
    (hbd0 : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (NatPer S).rel (DSub.comp τ (DSub.single r)) ((t0.dsubst1 r).dsubst τ) (b0.dsubst τ)) :
    (NatPer S).rel (DSub.single r') (.com .nat r r' φ t b) (.succ (.com .nat r r' φ t0 b0)) := by
  have hNv : PerValid S (NatPer S (d := d + 1)) := perValid_nat
  have hCom0 : (NatPer S).rel (DSub.single r') (.com .nat r r' φ t0 b0) (.com .nat r r' φ t0 b0) :=
    semTyAt_com (semTyAt_nat (l := 0)) r r' φ φ t0 t0 b0 b0 (fun _ => Iff.rfl) ht0 hb0 hbd0
  have hSucc : ∀ {m : Nat} {ψ : DSub m (d + 1)} {u1 u2 : Tm m 0},
      (NatPer S).rel ψ u1 u2 → (NatPer S).rel ψ (.succ u1) (.succ u2) := by
    intro m ψ u1 u2 ⟨n, hn⟩
    refine ⟨n + 1, fun ρ => ⟨u1.dsubst ρ, u2.dsubst ρ, .refl, .refl, ?_⟩⟩
    have hres := (perValid_natPerN (S := S) n (d := d + 1)).res ρ hn
    cases n <;> exact fun {_} => hres
  refine com_eq_reduct hNv (hSucc hCom0) ?_ ?_ ?_
  · intro m τ hrr
    have hd : DSub.comp τ (DSub.single r) = DSub.comp τ (DSub.single r') := by
      rw [dsub_comp_single, dsub_comp_single, hrr]
    have hRefl0 := com_refl_eq (hNv.res_valid (DSub.lift τ)) (A := .nat) (r := r.subst τ) (r' := r'.subst τ)
      (φ := φ.dsubst τ) (t := t0.dsubst (DSub.lift τ)) (b := b0.dsubst τ) hrr
      (by rw [CubPer.res_rel, dsub_single_comp_lift]; exact hNv.res τ hb0)
    rw [CubPer.res_rel, dsub_single_comp_lift, hd] at hRefl0
    have hbτ := hNv.res τ hbeq
    rw [hd] at hbτ
    have hSuccR : (NatPer S).rel (DSub.comp τ (DSub.single r'))
        (.succ (b0.dsubst τ)) (.succ ((Tm.com .nat r r' φ t0 b0).dsubst τ)) :=
      hSucc (hNv.sym (by simpa only [Tm.dsubst, Ty.dsubst] using hRefl0))
    exact hNv.trans (by simpa only [Tm.dsubst] using hbτ) hSuccR
  · intro m τ hτ
    have ht0r' : (NatPer S).rel (DSub.comp τ (DSub.single r'))
        ((t0.dsubst1 r').dsubst τ) ((t0.dsubst1 r').dsubst τ) := by
      have h0 := hNv.res (DSub.single (r'.subst τ)) (ht0 τ hτ)
      rw [dsub_single_comp_lift, ← Tm.dsubst1, ← Tm.dsubst1_dsubst] at h0
      exact h0
    have hFace0 := com_face_eq (hNv.res_valid (DSub.lift τ)) (A := .nat) (r := r.subst τ) (r' := r'.subst τ)
      (φ := φ.dsubst τ) (t := t0.dsubst (DSub.lift τ)) (b := b0.dsubst τ)
      ((cofSat_dsubst DSub.id τ φ).mpr (by simpa only [DSub.id_comp] using hτ))
      (by rw [CubPer.res_rel, dsub_single_comp_lift]; simpa only [Tm.dsubst1_dsubst] using ht0r')
      (fun η hrrη => by
        have hη : CofSat (DSub.comp η τ) φ := cofSat_mono η τ φ hτ
        have hbdη := hbd0 (DSub.comp η τ) hη
        have hrr' : r.subst (DSub.comp η τ) = r'.subst (DSub.comp η τ) := by
          simpa only [Dim.subst_comp] using hrrη
        have hd : DSub.comp (DSub.comp η τ) (DSub.single r) = DSub.comp (DSub.comp η τ) (DSub.single r') := by
          rw [dsub_comp_single, dsub_comp_single, hrr']
        have heq : (t0.dsubst1 r).dsubst (DSub.comp η τ) = (t0.dsubst1 r').dsubst (DSub.comp η τ) := by
          rw [Tm.dsubst1_dsubst, Tm.dsubst1_dsubst, hrr']
        rw [hd, heq] at hbdη
        rw [CubPer.res_rel, ← DSub.comp_assoc η, dsub_single_comp_lift, DSub.comp_assoc]
        simpa only [Tm.dsubst1_dsubst, Tm.dsubst_comp, dsub_single_comp_lift, DSub.comp_assoc] using hNv.sym hbdη)
    rw [CubPer.res_rel, dsub_single_comp_lift] at hFace0
    have hteq' : (NatPer S).rel (DSub.comp τ (DSub.single r'))
        ((t.dsubst1 r').dsubst τ) (.succ ((t0.dsubst1 r').dsubst τ)) := by
      have h0 := hNv.res (DSub.single (r'.subst τ)) (hteq τ hτ)
      rw [dsub_single_comp_lift] at h0
      simp only [Tm.dsubst] at h0
      rw [← Tm.dsubst1, ← Tm.dsubst1, ← Tm.dsubst1_dsubst, ← Tm.dsubst1_dsubst] at h0
      exact h0
    exact hNv.trans hteq' (hSucc (hNv.sym (by simpa only [Tm.dsubst, Ty.dsubst, Tm.dsubst1_dsubst] using hFace0)))
  · intro m τ hrrτ hφτ
    have hf := (cofEvalId_dsubst_false_iff τ φ).mpr hφτ
    -- Extract `b.dsubst τ →* .succ b0'` with `b0' ~ b0.dsubst τ`
    obtain ⟨n, hbn⟩ := hbeq
    cases n with
    | zero =>
      exfalso; cases steps_nf_eq (hbn DSub.id).2 not_step_succ
    | succ n' =>
      obtain ⟨b0', sb0', hs1, hs2, hsub⟩ := hbn τ
      have hsb0' : sb0' = b0.dsubst τ := by
        have h := steps_nf_eq hs2 not_step_succ
        cases h; rfl
      subst hsb0'
      have hb0'eq : (NatPer S).rel (DSub.single (r.subst τ)) b0' (b0.dsubst τ) :=
        ⟨n', by cases n' <;> exact hsub⟩
      have hStep : Steps S
          (.com .nat (r.subst τ) (r'.subst τ) (φ.dsubst τ) (t.dsubst (DSub.lift τ)) (b.dsubst τ))
          (.succ (.com .nat (r.subst τ) (r'.subst τ) (φ.dsubst τ)
            (.natRec .nat .zero (.var 1) (t.dsubst (DSub.lift τ))) b0')) :=
        (steps_com_nat hrrτ hf hs1).trans (Steps.single (.com_nat_succ _ _ _ _ _ hrrτ hf))
      refine ⟨.succ (.com .nat (r.subst τ) (r'.subst τ) (φ.dsubst τ)
          (.natRec .nat .zero (.var 1) (t.dsubst (DSub.lift τ))) b0'), hStep, ?_⟩
      -- Show `.natRec .nat .zero (.var 1) (t[τ.lift]) ~ t0[τ.lift]` on `φ[τ]`
      have hPredEq : ∀ {p : Nat} (η : DSub p m), CofSat η (φ.dsubst τ) →
          (NatPer S).rel (DSub.lift η)
            ((Tm.natRec .nat .zero (.var 1) (t.dsubst (DSub.lift τ))).dsubst (DSub.lift η))
            ((t0.dsubst (DSub.lift τ)).dsubst (DSub.lift η)) := fun η hη => by
        rw [cofSat_dsubst] at hη
        have htη := hteq (DSub.comp η τ) hη
        rw [← DSub.lift_comp, ← Tm.dsubst_comp, ← Tm.dsubst_comp] at htη
        have hNatV : PerValid S (NatPer S (d := m + 1)) := perValid_nat
        obtain ⟨k0, hk0⟩ := htη
        cases k0 with
        | zero => exfalso; cases steps_nf_eq (hk0 DSub.id).2 not_step_succ
        | succ k' =>
          have hP : (NatPer S).rel (DSub.lift η)
              (.natRec .nat .zero (.var 1) ((t.dsubst (DSub.lift τ)).dsubst (DSub.lift η)))
              (.natRec .nat .zero (.var 1) (.succ ((t0.dsubst (DSub.lift τ)).dsubst (DSub.lift η)))) := by
            have hp0 := natPred_ok (d := d + 1) (ψ := DSub.comp (DSub.lift η) (DSub.lift τ)) hk0
            exact ⟨k', by cases k' <;> exact fun {_} => hp0⟩
          have ht0ok : (NatPer S).rel (DSub.lift η)
              ((t0.dsubst (DSub.lift τ)).dsubst (DSub.lift η))
              ((t0.dsubst (DSub.lift τ)).dsubst (DSub.lift η)) := by
            have h0 := ht0 (DSub.comp η τ) hη
            rw [← DSub.lift_comp, ← Tm.dsubst_comp] at h0
            obtain ⟨j0, hj0⟩ := h0
            exact ⟨j0, by cases j0 <;> exact hj0⟩
          have h1 : (NatPer S).rel (DSub.lift η)
              (.natRec .nat .zero (.var 1) (.succ ((t0.dsubst (DSub.lift τ)).dsubst (DSub.lift η))))
              ((t0.dsubst (DSub.lift τ)).dsubst (DSub.lift η)) :=
            hNatV.coh_exp_step_left ht0ok fun ν => by
              have hs := Step.natRec_succ (S := S) .nat .zero (.var 1) (((t0.dsubst (DSub.lift τ)).dsubst (DSub.lift η)).dsubst ν)
              exact Steps.single hs
          simpa only [Tm.dsubst, Ty.dsubst] using hNatV.trans hP h1
      have hComEq := semTyAt_com (semTyAt_nat (l := 0)) (r.subst τ) (r'.subst τ) (φ.dsubst τ) (φ.dsubst τ)
        (.natRec .nat .zero (.var 1) (t.dsubst (DSub.lift τ))) (t0.dsubst (DSub.lift τ))
        b0' (b0.dsubst τ) (fun _ => Iff.rfl) hPredEq hb0'eq (fun η hη => by
          have h1 := (perValid_nat (S := S) (d := m + 1)).res (DSub.single ((r.subst τ).subst η)) (hPredEq η hη)
          rw [dsub_single_comp_lift] at h1
          rw [cofSat_dsubst] at hη
          have h2 := hbd0 (DSub.comp η τ) hη
          have h3 := (perValid_nat (S := S) (d := m + 1)).res η hb0'eq
          have h1' : (NatPer S).rel (DSub.comp η (DSub.single (r.subst τ)))
              (((Tm.natRec .nat .zero (.var 1) (t.dsubst (DSub.lift τ))).dsubst1 (r.subst τ)).dsubst η)
              (((t0.dsubst (DSub.lift τ)).dsubst1 (r.subst τ)).dsubst η) := by
            rw [← Tm.dsubst1, ← Tm.dsubst1, ← Tm.dsubst1_dsubst, ← Tm.dsubst1_dsubst] at h1
            exact h1
          have h2' : (NatPer S).rel (DSub.comp η (DSub.single (r.subst τ)))
              (((t0.dsubst (DSub.lift τ)).dsubst1 (r.subst τ)).dsubst η)
              ((b0.dsubst τ).dsubst η) := by
            rw [← Tm.dsubst1_dsubst, Tm.dsubst_comp (t := t0.dsubst1 r), Tm.dsubst_comp (t := b0)]
            obtain ⟨k0, hk0⟩ := h2
            exact ⟨k0, by cases k0 <;> exact fun {_} => hk0⟩
          have hNatVm : PerValid S (NatPer S (d := m + 1)) := perValid_nat
          exact hNatVm.trans h1' (hNatVm.trans h2' (hNatVm.sym h3)))
      have hComEq' : (NatPer S).rel (DSub.comp τ (DSub.single r'))
          (.com .nat (r.subst τ) (r'.subst τ) (φ.dsubst τ)
            (.natRec .nat .zero (.var 1) (t.dsubst (DSub.lift τ))) b0')
          ((Tm.com .nat r r' φ t0 b0).dsubst τ) := by
        obtain ⟨k0, hk0⟩ := hComEq
        exact ⟨k0, by cases k0 <;> exact fun {_} => by simpa only [Tm.dsubst, Ty.dsubst] using hk0⟩
      exact hSucc hComEq'

/-- `com (.sum A B) r r' φ t b ~ .inl (.com A r r' φ t0 b0)` when `t ~ .inl t0` and `b ~ .inl b0`. -/
theorem semTyAt_com_sum_inl_eq {S : Sig} {l d : Nat} {A B : Ty (d + 1) 0} {RA RB : CubPer (d + 1)}
    (hA : SemTyAt S l A A RA) (hB : SemTyAt S l B B RB)
    (r r' : Dim d) (φ : Cof d) (t t0 : Tm (d + 1) 0) (b b0 : Tm d 0)
    (ht0 : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      RA.rel (DSub.lift τ) (t0.dsubst (DSub.lift τ)) (t0.dsubst (DSub.lift τ)))
    (hteq : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (SumPer S RA RB).rel (DSub.lift τ) (t.dsubst (DSub.lift τ)) (.inl (t0.dsubst (DSub.lift τ))))
    (hb0 : RA.rel (DSub.single r) b0 b0)
    (hbeq : (SumPer S RA RB).rel (DSub.single r) b (.inl b0))
    (hbd0 : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      RA.rel (DSub.comp τ (DSub.single r)) ((t0.dsubst1 r).dsubst τ) (b0.dsubst τ)) :
    (SumPer S RA RB).rel (DSub.single r') (.com (.sum A B) r r' φ t b) (.inl (.com A r r' φ t0 b0)) := by
  have hAv := semTyAt_valid hA
  have hBv := semTyAt_valid hB
  have hSv := perValid_sum hAv hBv
  have hCom0 : RA.rel (DSub.single r') (.com A r r' φ t0 b0) (.com A r r' φ t0 b0) :=
    semTyAt_com hA r r' φ φ t0 t0 b0 b0 (fun _ => Iff.rfl) ht0 hb0 hbd0
  have hInl : ∀ {m : Nat} {ψ : DSub m (d + 1)} {u1 u2 : Tm m 0},
      RA.rel ψ u1 u2 → (SumPer S RA RB).rel ψ (.inl u1) (.inl u2) := fun {m ψ u1 u2} hu =>
    Or.inl ⟨u1, u2, hu, fun ρ => ⟨u1.dsubst ρ, u2.dsubst ρ, .refl, .refl,
      hAv.res ρ (hAv.refl_left hu), hAv.res ρ (hAv.refl_right hu)⟩⟩
  refine com_eq_reduct hSv (hInl hCom0) ?_ ?_ ?_
  · intro m τ hrr
    have hRefl0 := com_refl_eq (hAv.res_valid (DSub.lift τ))
      (A := A.dsubst (DSub.lift τ)) (r := r.subst τ) (r' := r'.subst τ)
      (φ := φ.dsubst τ) (t := t0.dsubst (DSub.lift τ)) (b := b0.dsubst τ) hrr
      (by rw [CubPer.res_rel, dsub_single_comp_lift]; exact hAv.res τ hb0)
    rw [CubPer.res_rel, dsub_single_comp_lift] at hRefl0
    have hd : DSub.comp τ (DSub.single r) = DSub.comp τ (DSub.single r') := by
      rw [dsub_comp_single, dsub_comp_single, hrr]
    rw [hd] at hRefl0
    have hbτ := hSv.res τ hbeq
    rw [hd] at hbτ
    exact hSv.trans (by simpa only [Tm.dsubst] using hbτ)
      (hInl (hAv.sym (by simpa only [Tm.dsubst] using hRefl0)))
  · intro m τ hτ
    have ht0r' : RA.rel (DSub.comp τ (DSub.single r'))
        ((t0.dsubst1 r').dsubst τ) ((t0.dsubst1 r').dsubst τ) := by
      have h0 := hAv.res (DSub.single (r'.subst τ)) (ht0 τ hτ)
      rw [dsub_single_comp_lift, ← Tm.dsubst1, ← Tm.dsubst1_dsubst] at h0
      exact h0
    have hFace0 := com_face_eq (hAv.res_valid (DSub.lift τ))
      (A := A.dsubst (DSub.lift τ)) (r := r.subst τ) (r' := r'.subst τ)
      (φ := φ.dsubst τ) (t := t0.dsubst (DSub.lift τ)) (b := b0.dsubst τ)
      ((cofSat_dsubst DSub.id τ φ).mpr (by simpa only [DSub.id_comp] using hτ))
      (by rw [CubPer.res_rel, dsub_single_comp_lift]; simpa only [Tm.dsubst1_dsubst] using ht0r')
      (fun η hrrη => by
        have hη : CofSat (DSub.comp η τ) φ := cofSat_mono η τ φ hτ
        have hbdη := hbd0 (DSub.comp η τ) hη
        have hrr' : r.subst (DSub.comp η τ) = r'.subst (DSub.comp η τ) := by
          simpa only [Dim.subst_comp] using hrrη
        have hd : DSub.comp (DSub.comp η τ) (DSub.single r) = DSub.comp (DSub.comp η τ) (DSub.single r') := by
          rw [dsub_comp_single, dsub_comp_single, hrr']
        have heq : (t0.dsubst1 r).dsubst (DSub.comp η τ) = (t0.dsubst1 r').dsubst (DSub.comp η τ) := by
          rw [Tm.dsubst1_dsubst, Tm.dsubst1_dsubst, hrr']
        rw [hd, heq] at hbdη
        rw [CubPer.res_rel, ← DSub.comp_assoc η, dsub_single_comp_lift, DSub.comp_assoc]
        simpa only [Tm.dsubst1_dsubst, Tm.dsubst_comp, dsub_single_comp_lift, DSub.comp_assoc] using hAv.sym hbdη)
    rw [CubPer.res_rel, dsub_single_comp_lift] at hFace0
    have hteq' : (SumPer S RA RB).rel (DSub.comp τ (DSub.single r'))
        ((t.dsubst1 r').dsubst τ) (.inl ((t0.dsubst1 r').dsubst τ)) := by
      have h0 := hSv.res (DSub.single (r'.subst τ)) (hteq τ hτ)
      rw [dsub_single_comp_lift] at h0
      simp only [Tm.dsubst] at h0
      rw [← Tm.dsubst1, ← Tm.dsubst1, ← Tm.dsubst1_dsubst, ← Tm.dsubst1_dsubst] at h0
      exact h0
    exact hSv.trans hteq' (hInl (hAv.sym (by simpa only [Tm.dsubst, Tm.dsubst1_dsubst] using hFace0)))
  · intro m τ hrrτ hφτ
    have hf := (cofEvalId_dsubst_false_iff τ φ).mpr hφτ
    rcases hbeq with ⟨a1, a2, ha, hs⟩ | ⟨_, _, _, hs⟩
    · obtain ⟨v1, v2, hs1, hs2, hv1, hv2⟩ := hs τ
      have hv2eq : v2 = b0.dsubst τ := by
        have h := steps_nf_eq hs2 not_step_inl
        cases h; rfl
      subst hv2eq
      have hv1b0 : RA.rel (DSub.comp τ (DSub.single r)) v1 (b0.dsubst τ) :=
        hAv.trans hv1 (hAv.trans (hAv.res τ ha) (hAv.sym hv2))
      have hStep : Steps S
          (.com (.sum (A.dsubst (DSub.lift τ)) (B.dsubst (DSub.lift τ))) (r.subst τ) (r'.subst τ)
            (φ.dsubst τ) (t.dsubst (DSub.lift τ)) (b.dsubst τ))
          (.inl (.com (A.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (φ.dsubst τ)
            (.sumRec (A.dsubst (DSub.lift τ)).tshift (.var 0) .abort (t.dsubst (DSub.lift τ))) v1)) :=
        (steps_com_sum hrrτ hf hs1).trans (Steps.single (.com_sum_inl _ _ _ _ _ _ _ hrrτ hf))
      refine ⟨.inl (.com (A.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (φ.dsubst τ)
          (.sumRec (A.dsubst (DSub.lift τ)).tshift (.var 0) .abort (t.dsubst (DSub.lift τ))) v1),
        by simpa only [Ty.dsubst] using hStep, ?_⟩
      -- Show `.sumRec (A[τ.lift])↑ (.var 0) .abort (t[τ.lift]) ~ t0[τ.lift]` on `φ[τ]`
      have hUnInl : ∀ {p : Nat} (η : DSub p m), CofSat η (φ.dsubst τ) →
          (RA.res (DSub.lift τ)).rel (DSub.lift η)
            ((Tm.sumRec (A.dsubst (DSub.lift τ)).tshift (.var 0) .abort (t.dsubst (DSub.lift τ))).dsubst (DSub.lift η))
            ((t0.dsubst (DSub.lift τ)).dsubst (DSub.lift η)) := fun η hη => by
        rw [cofSat_dsubst] at hη
        have htη := hteq (DSub.comp η τ) hη
        rw [← DSub.lift_comp, ← Tm.dsubst_comp, ← Tm.dsubst_comp] at htη
        rcases htη with ⟨c1, c2, hc, hsc⟩ | ⟨_, _, _, hsc⟩
        · rw [CubPer.res_rel]
          have ht0ok : RA.rel (DSub.comp (DSub.lift η) (DSub.lift τ))
              ((t0.dsubst (DSub.lift τ)).dsubst (DSub.lift η))
              ((t0.dsubst (DSub.lift τ)).dsubst (DSub.lift η)) := by
            have := ht0 (DSub.comp η τ) hη; rwa [← DSub.lift_comp, ← Tm.dsubst_comp] at this
          refine hAv.coh_exp_left ht0ok fun ν => ?_
          obtain ⟨w1, w2, hsw1, hsw2, hw1, hw2⟩ := hsc ν
          have hw2eq : w2 = ((t0.dsubst (DSub.lift τ)).dsubst (DSub.lift η)).dsubst ν := by
            have h := steps_nf_eq hsw2 not_step_inl
            cases h; rfl
          subst hw2eq
          refine ⟨w1, ?_, hAv.trans hw1 (hAv.trans (hAv.res ν hc) (hAv.sym hw2))⟩
          simp only [Tm.dsubst]
          have hstep1 := steps_sumRec (C := ((A.dsubst (DSub.lift τ)).tshift.dsubst (DSub.lift η)).dsubst ν)
            (u := .var 0) (v := .abort) hsw1
          have hstep2 : Step S (.sumRec (((A.dsubst (DSub.lift τ)).tshift.dsubst (DSub.lift η)).dsubst ν) (.var 0) .abort (.inl w1)) w1 := by
            have := Step.sumRec_inl (S := S)
              (((A.dsubst (DSub.lift τ)).tshift.dsubst (DSub.lift η)).dsubst ν) (.var 0) .abort w1
            simpa only [Tm.tsubst1, Tm.tsubst, TSub.single, Fin.cases_zero] using this
          exact hstep1.trans (Steps.single hstep2)
        · exfalso
          obtain ⟨_, _, _, hsw2, _, _⟩ := hsc DSub.id
          cases steps_nf_eq hsw2 not_step_inl
      have hComEq := semTyAt_com (semTyAt_dsubst (DSub.lift τ) hA) (r.subst τ) (r'.subst τ) (φ.dsubst τ) (φ.dsubst τ)
        (.sumRec (A.dsubst (DSub.lift τ)).tshift (.var 0) .abort (t.dsubst (DSub.lift τ)))
        (t0.dsubst (DSub.lift τ)) v1 (b0.dsubst τ)
        (fun _ => Iff.rfl) hUnInl
        (by rw [CubPer.res_rel, dsub_single_comp_lift]; exact hv1b0)
        (fun η hη => by
          have h1 := (hAv.res_valid (DSub.lift τ)).res (DSub.single (r.subst (DSub.comp η τ))) (hUnInl η hη)
          rw [cofSat_dsubst] at hη
          have h2 := hbd0 (DSub.comp η τ) hη
          have h3 := hAv.res η hv1b0
          rw [CubPer.res_rel, ← DSub.comp_assoc η, dsub_single_comp_lift, DSub.comp_assoc]
          rw [CubPer.res_rel, ← Dim.subst_comp, dsub_single_comp_lift, ← DSub.comp_assoc η,
            dsub_single_comp_lift, DSub.comp_assoc] at h1
          have h1' : RA.rel (DSub.comp (DSub.comp η τ) (DSub.single r))
              (((Tm.sumRec (A.dsubst (DSub.lift τ)).tshift (.var 0) .abort (t.dsubst (DSub.lift τ))).dsubst1 (r.subst τ)).dsubst η)
              ((t0.dsubst1 r).dsubst (DSub.comp η τ)) := by
            rw [← Tm.dsubst1, ← Tm.dsubst1, ← Tm.dsubst1_dsubst, ← Tm.dsubst1_dsubst] at h1
            simpa only [Tm.dsubst1_dsubst, Tm.dsubst_comp, Dim.subst_comp, dsub_single_comp_lift, DSub.comp_assoc] using h1
          exact hAv.trans h1' (hAv.trans h2 (hAv.sym (by simpa only [Tm.dsubst_comp, DSub.comp_assoc] using h3))))
      rw [CubPer.res_rel, dsub_single_comp_lift] at hComEq
      exact hInl (by simpa only [Tm.dsubst] using hComEq)
    · exfalso
      obtain ⟨_, _, _, hs2, _, _⟩ := hs DSub.id
      cases steps_nf_eq hs2 not_step_inl

/-- `com (.sum A B) r r' φ t b ~ .inr (.com B r r' φ t0 b0)` when `t ~ .inr t0` and `b ~ .inr b0`. -/
theorem semTyAt_com_sum_inr_eq {S : Sig} {l d : Nat} {A B : Ty (d + 1) 0} {RA RB : CubPer (d + 1)}
    (hA : SemTyAt S l A A RA) (hB : SemTyAt S l B B RB)
    (r r' : Dim d) (φ : Cof d) (t t0 : Tm (d + 1) 0) (b b0 : Tm d 0)
    (ht0 : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      RB.rel (DSub.lift τ) (t0.dsubst (DSub.lift τ)) (t0.dsubst (DSub.lift τ)))
    (hteq : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (SumPer S RA RB).rel (DSub.lift τ) (t.dsubst (DSub.lift τ)) (.inr (t0.dsubst (DSub.lift τ))))
    (hb0 : RB.rel (DSub.single r) b0 b0)
    (hbeq : (SumPer S RA RB).rel (DSub.single r) b (.inr b0))
    (hbd0 : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      RB.rel (DSub.comp τ (DSub.single r)) ((t0.dsubst1 r).dsubst τ) (b0.dsubst τ)) :
    (SumPer S RA RB).rel (DSub.single r') (.com (.sum A B) r r' φ t b) (.inr (.com B r r' φ t0 b0)) := by
  have hAv := semTyAt_valid hA
  have hBv := semTyAt_valid hB
  have hSv := perValid_sum hAv hBv
  have hCom0 : RB.rel (DSub.single r') (.com B r r' φ t0 b0) (.com B r r' φ t0 b0) :=
    semTyAt_com hB r r' φ φ t0 t0 b0 b0 (fun _ => Iff.rfl) ht0 hb0 hbd0
  have hInr : ∀ {m : Nat} {ψ : DSub m (d + 1)} {u1 u2 : Tm m 0},
      RB.rel ψ u1 u2 → (SumPer S RA RB).rel ψ (.inr u1) (.inr u2) := fun {m ψ u1 u2} hu =>
    Or.inr ⟨u1, u2, hu, fun ρ => ⟨u1.dsubst ρ, u2.dsubst ρ, .refl, .refl,
      hBv.res ρ (hBv.refl_left hu), hBv.res ρ (hBv.refl_right hu)⟩⟩
  refine com_eq_reduct hSv (hInr hCom0) ?_ ?_ ?_
  · intro m τ hrr
    have hRefl0 := com_refl_eq (hBv.res_valid (DSub.lift τ))
      (A := B.dsubst (DSub.lift τ)) (r := r.subst τ) (r' := r'.subst τ)
      (φ := φ.dsubst τ) (t := t0.dsubst (DSub.lift τ)) (b := b0.dsubst τ) hrr
      (by rw [CubPer.res_rel, dsub_single_comp_lift]; exact hBv.res τ hb0)
    rw [CubPer.res_rel, dsub_single_comp_lift] at hRefl0
    have hd : DSub.comp τ (DSub.single r) = DSub.comp τ (DSub.single r') := by
      rw [dsub_comp_single, dsub_comp_single, hrr]
    rw [hd] at hRefl0
    have hbτ := hSv.res τ hbeq
    rw [hd] at hbτ
    exact hSv.trans (by simpa only [Tm.dsubst] using hbτ)
      (hInr (hBv.sym (by simpa only [Tm.dsubst] using hRefl0)))
  · intro m τ hτ
    have ht0r' : RB.rel (DSub.comp τ (DSub.single r'))
        ((t0.dsubst1 r').dsubst τ) ((t0.dsubst1 r').dsubst τ) := by
      have h0 := hBv.res (DSub.single (r'.subst τ)) (ht0 τ hτ)
      rw [dsub_single_comp_lift, ← Tm.dsubst1, ← Tm.dsubst1_dsubst] at h0
      exact h0
    have hFace0 := com_face_eq (hBv.res_valid (DSub.lift τ))
      (A := B.dsubst (DSub.lift τ)) (r := r.subst τ) (r' := r'.subst τ)
      (φ := φ.dsubst τ) (t := t0.dsubst (DSub.lift τ)) (b := b0.dsubst τ)
      ((cofSat_dsubst DSub.id τ φ).mpr (by simpa only [DSub.id_comp] using hτ))
      (by rw [CubPer.res_rel, dsub_single_comp_lift]; simpa only [Tm.dsubst1_dsubst] using ht0r')
      (fun η hrrη => by
        have hη : CofSat (DSub.comp η τ) φ := cofSat_mono η τ φ hτ
        have hbdη := hbd0 (DSub.comp η τ) hη
        have hrr' : r.subst (DSub.comp η τ) = r'.subst (DSub.comp η τ) := by
          simpa only [Dim.subst_comp] using hrrη
        have hd : DSub.comp (DSub.comp η τ) (DSub.single r) = DSub.comp (DSub.comp η τ) (DSub.single r') := by
          rw [dsub_comp_single, dsub_comp_single, hrr']
        have heq : (t0.dsubst1 r).dsubst (DSub.comp η τ) = (t0.dsubst1 r').dsubst (DSub.comp η τ) := by
          rw [Tm.dsubst1_dsubst, Tm.dsubst1_dsubst, hrr']
        rw [hd, heq] at hbdη
        rw [CubPer.res_rel, ← DSub.comp_assoc η, dsub_single_comp_lift, DSub.comp_assoc]
        simpa only [Tm.dsubst1_dsubst, Tm.dsubst_comp, dsub_single_comp_lift, DSub.comp_assoc] using hBv.sym hbdη)
    rw [CubPer.res_rel, dsub_single_comp_lift] at hFace0
    have hteq' : (SumPer S RA RB).rel (DSub.comp τ (DSub.single r'))
        ((t.dsubst1 r').dsubst τ) (.inr ((t0.dsubst1 r').dsubst τ)) := by
      have h0 := hSv.res (DSub.single (r'.subst τ)) (hteq τ hτ)
      rw [dsub_single_comp_lift] at h0
      simp only [Tm.dsubst] at h0
      rw [← Tm.dsubst1, ← Tm.dsubst1, ← Tm.dsubst1_dsubst, ← Tm.dsubst1_dsubst] at h0
      exact h0
    exact hSv.trans hteq' (hInr (hBv.sym (by simpa only [Tm.dsubst, Tm.dsubst1_dsubst] using hFace0)))
  · intro m τ hrrτ hφτ
    have hf := (cofEvalId_dsubst_false_iff τ φ).mpr hφτ
    rcases hbeq with ⟨_, _, _, hs⟩ | ⟨a1, a2, ha, hs⟩
    · exfalso
      obtain ⟨_, _, _, hs2, _, _⟩ := hs DSub.id
      cases steps_nf_eq hs2 not_step_inr
    · obtain ⟨v1, v2, hs1, hs2, hv1, hv2⟩ := hs τ
      have hv2eq : v2 = b0.dsubst τ := by
        have h := steps_nf_eq hs2 not_step_inr
        cases h; rfl
      subst hv2eq
      have hv1b0 : RB.rel (DSub.comp τ (DSub.single r)) v1 (b0.dsubst τ) :=
        hBv.trans hv1 (hBv.trans (hBv.res τ ha) (hBv.sym hv2))
      have hStep : Steps S
          (.com (.sum (A.dsubst (DSub.lift τ)) (B.dsubst (DSub.lift τ))) (r.subst τ) (r'.subst τ)
            (φ.dsubst τ) (t.dsubst (DSub.lift τ)) (b.dsubst τ))
          (.inr (.com (B.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (φ.dsubst τ)
            (.sumRec (B.dsubst (DSub.lift τ)).tshift .abort (.var 0) (t.dsubst (DSub.lift τ))) v1)) :=
        (steps_com_sum hrrτ hf hs1).trans (Steps.single (.com_sum_inr _ _ _ _ _ _ _ hrrτ hf))
      refine ⟨.inr (.com (B.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (φ.dsubst τ)
          (.sumRec (B.dsubst (DSub.lift τ)).tshift .abort (.var 0) (t.dsubst (DSub.lift τ))) v1),
        by simpa only [Ty.dsubst] using hStep, ?_⟩
      have hUnInr : ∀ {p : Nat} (η : DSub p m), CofSat η (φ.dsubst τ) →
          (RB.res (DSub.lift τ)).rel (DSub.lift η)
            ((Tm.sumRec (B.dsubst (DSub.lift τ)).tshift .abort (.var 0) (t.dsubst (DSub.lift τ))).dsubst (DSub.lift η))
            ((t0.dsubst (DSub.lift τ)).dsubst (DSub.lift η)) := fun η hη => by
        rw [cofSat_dsubst] at hη
        have htη := hteq (DSub.comp η τ) hη
        rw [← DSub.lift_comp, ← Tm.dsubst_comp, ← Tm.dsubst_comp] at htη
        rcases htη with ⟨_, _, _, hsc⟩ | ⟨c1, c2, hc, hsc⟩
        · exfalso
          obtain ⟨_, _, _, hsw2, _, _⟩ := hsc DSub.id
          cases steps_nf_eq hsw2 not_step_inr
        · rw [CubPer.res_rel]
          have ht0ok : RB.rel (DSub.comp (DSub.lift η) (DSub.lift τ))
              ((t0.dsubst (DSub.lift τ)).dsubst (DSub.lift η))
              ((t0.dsubst (DSub.lift τ)).dsubst (DSub.lift η)) := by
            have := ht0 (DSub.comp η τ) hη; rwa [← DSub.lift_comp, ← Tm.dsubst_comp] at this
          refine hBv.coh_exp_left ht0ok fun ν => ?_
          obtain ⟨w1, w2, hsw1, hsw2, hw1, hw2⟩ := hsc ν
          have hw2eq : w2 = ((t0.dsubst (DSub.lift τ)).dsubst (DSub.lift η)).dsubst ν := by
            have h := steps_nf_eq hsw2 not_step_inr
            cases h; rfl
          subst hw2eq
          refine ⟨w1, ?_, hBv.trans hw1 (hBv.trans (hBv.res ν hc) (hBv.sym hw2))⟩
          simp only [Tm.dsubst]
          have hstep1 := steps_sumRec (C := ((B.dsubst (DSub.lift τ)).tshift.dsubst (DSub.lift η)).dsubst ν)
            (u := .abort) (v := .var 0) hsw1
          have hstep2 : Step S (.sumRec (((B.dsubst (DSub.lift τ)).tshift.dsubst (DSub.lift η)).dsubst ν) .abort (.var 0) (.inr w1)) w1 := by
            have := Step.sumRec_inr (S := S)
              (((B.dsubst (DSub.lift τ)).tshift.dsubst (DSub.lift η)).dsubst ν) .abort (.var 0) w1
            simpa only [Tm.tsubst1, Tm.tsubst, TSub.single, Fin.cases_zero] using this
          exact hstep1.trans (Steps.single hstep2)
      have hComEq := semTyAt_com (semTyAt_dsubst (DSub.lift τ) hB) (r.subst τ) (r'.subst τ) (φ.dsubst τ) (φ.dsubst τ)
        (.sumRec (B.dsubst (DSub.lift τ)).tshift .abort (.var 0) (t.dsubst (DSub.lift τ)))
        (t0.dsubst (DSub.lift τ)) v1 (b0.dsubst τ)
        (fun _ => Iff.rfl) hUnInr
        (by rw [CubPer.res_rel, dsub_single_comp_lift]; exact hv1b0)
        (fun η hη => by
          have h1 := (hBv.res_valid (DSub.lift τ)).res (DSub.single (r.subst (DSub.comp η τ))) (hUnInr η hη)
          rw [cofSat_dsubst] at hη
          have h2 := hbd0 (DSub.comp η τ) hη
          have h3 := hBv.res η hv1b0
          rw [CubPer.res_rel, ← DSub.comp_assoc η, dsub_single_comp_lift, DSub.comp_assoc]
          rw [CubPer.res_rel, ← Dim.subst_comp, dsub_single_comp_lift, ← DSub.comp_assoc η,
            dsub_single_comp_lift, DSub.comp_assoc] at h1
          have h1' : RB.rel (DSub.comp (DSub.comp η τ) (DSub.single r))
              (((Tm.sumRec (B.dsubst (DSub.lift τ)).tshift .abort (.var 0) (t.dsubst (DSub.lift τ))).dsubst1 (r.subst τ)).dsubst η)
              ((t0.dsubst1 r).dsubst (DSub.comp η τ)) := by
            rw [← Tm.dsubst1, ← Tm.dsubst1, ← Tm.dsubst1_dsubst, ← Tm.dsubst1_dsubst] at h1
            simpa only [Tm.dsubst1_dsubst, Tm.dsubst_comp, Dim.subst_comp, dsub_single_comp_lift, DSub.comp_assoc] using h1
          exact hBv.trans h1' (hBv.trans h2 (hBv.sym (by simpa only [Tm.dsubst_comp, DSub.comp_assoc] using h3))))
      rw [CubPer.res_rel, dsub_single_comp_lift] at hComEq
      exact hInr (by simpa only [Tm.dsubst] using hComEq)

/-- `com (.pi A B) r r' φ t b ~ comPiReduct A B r r' φ t b`. -/
theorem semTyAt_com_pi_eq {S : Sig} {l d : Nat} {A : Ty (d + 1) 0} {B : Ty (d + 1) 1}
    {RA : CubPer (d + 1)} {RB : FamPer (d + 1)}
    (hA : SemTyAt S l A A RA)
    (hB : ∀ {k : Nat} (ψ : DSub k (d + 1)) {a1 a2 : Tm k 0}, RA.rel ψ a1 a2 →
      SemTyAt S l ((B.dsubst ψ).tsubst1 a1) ((B.dsubst ψ).tsubst1 a2) (RB.at ψ a1))
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) 0) (b : Tm d 0)
    (ht : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (PiPer RA RB).rel (DSub.lift τ) (t.dsubst (DSub.lift τ)) (t.dsubst (DSub.lift τ)))
    (hb : (PiPer RA RB).rel (DSub.single r) b b)
    (hbd : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (PiPer RA RB).rel (DSub.comp τ (DSub.single r)) ((t.dsubst1 r).dsubst τ) (b.dsubst τ)) :
    (PiPer RA RB).rel (DSub.single r') (.com (.pi A B) r r' φ t b) (comPiReduct A B r r' φ t b) := by
  have hAv := semTyAt_valid hA
  have hBv : ∀ {k : Nat} {ψ : DSub k (d + 1)} {a1 a2 : Tm k 0}, RA.rel ψ a1 a2 → PerValid S (RB.at ψ a1) :=
    fun ha => semTyAt_valid (hB _ ha)
  have hBeq : ∀ {k : Nat} {ψ : DSub k (d + 1)} {a1 a2 : Tm k 0}, RA.rel ψ a1 a2 → RB.at ψ a1 = RB.at ψ a2 :=
    fun ha => semTyAt_unique_right (hB _ ha) (hB _ (hAv.refl_right ha))
  have hPiv := perValid_pi hAv hBv hBeq
  have hKanA : KanTy S l A A RA := semTyAt_kanTy l hA
  -- Helper: evaluate `comPiReduct` at any restriction `τ : DSub m d` and argument `a1 ~ a2`
  have hBodyAt : ∀ {m : Nat} (τ : DSub m d) {a1 a2 : Tm m 0},
      RA.rel (DSub.comp τ (DSub.single r')) a1 a2 →
      let P := A.dsubst (DSub.lift τ)
      let Q := B.dsubst (DSub.lift τ)
      let back (a : Tm m 0) := Tm.coe (P.dsubst DSub.wk1) (r'.subst τ).dshift (.var 0) a.dshift
      let body (a : Tm m 0) :=
        Tm.com (Q.tsubst1 (back a)) (r.subst τ) (r'.subst τ) (φ.dsubst τ)
          (.app (t.dsubst (DSub.lift τ)) (back a)) (.app (b.dsubst τ) (Tm.coe P (r'.subst τ) (r.subst τ) a))
      (RB.at (DSub.comp τ (DSub.single r')) a1).rel DSub.id (body a1) (body a2) ∧
      (r.subst τ = r'.subst τ →
        (RB.at (DSub.comp τ (DSub.single r')) a1).rel DSub.id (.app (b.dsubst τ) a1) (body a2)) ∧
      (CofSat τ φ →
        (RB.at (DSub.comp τ (DSub.single r')) a1).rel DSub.id (.app ((t.dsubst1 r').dsubst τ) a1) (body a2)) := by
    intro m τ a1 a2 ha P Q back body
    have hBack : RA.rel (DSub.lift τ) (back a1) (back a2) := by
      have h0 := hKanA (DSub.comp DSub.wk1 (DSub.lift τ))
        (by rw [← Ty.dsubst_comp, ← CubPer.res_comp]; exact semTyAt_dsubst _ (semTyAt_dsubst _ hA))
        (by rw [← Ty.dsubst_comp, ← CubPer.res_comp]; exact semTyAt_dsubst _ (semTyAt_dsubst _ hA))
        (r'.subst τ).dshift (.var 0) .cbot .cbot .abort .abort a1.dshift a2.dshift
        (fun _ => Iff.rfl) (fun _ hc => absurd hc (by simp [CofSat]))
        (by
          rw [DSub.comp_assoc, dsub_single_dshift_wk1, ← DSub.comp_assoc, dsub_single_comp_lift]
          exact hAv.res DSub.shift ha)
        (fun _ hc => absurd hc (by simp [CofSat]))
      rw [DSub.comp_assoc, dsub_single_var0_wk1, DSub.id_comp] at h0
      exact h0
    have hBackAt : ∀ s : Dim m, (back a1).dsubst1 s = Tm.coe P (r'.subst τ) s a1 :=
      fun s => coe_wk1_dsubst1 P (r'.subst τ) s a1
    have hBackR' : RA.rel (DSub.comp τ (DSub.single r')) ((back a1).dsubst1 (r'.subst τ)) a1 := by
      rw [hBackAt]
      have h0 := com_refl_eq (hAv.res_valid (DSub.lift τ)) (A := P) (r := r'.subst τ) (r' := r'.subst τ)
        (φ := .cbot) (t := .abort) (b := a1) rfl
        (by rw [CubPer.res_rel, dsub_single_comp_lift]; exact hAv.refl_left ha)
      rw [CubPer.res_rel, dsub_single_comp_lift] at h0; exact h0
    have hBackR12 : RA.rel (DSub.comp τ (DSub.single r))
        (Tm.coe P (r'.subst τ) (r.subst τ) a1) (Tm.coe P (r'.subst τ) (r.subst τ) a2) := by
      have h0 := hAv.res (DSub.single (r.subst τ)) hBack
      rw [dsub_single_comp_lift, ← Tm.dsubst1, ← Tm.dsubst1, hBackAt, coe_wk1_dsubst1] at h0
      exact h0
    have hLine : SemTyAt S l (Q.tsubst1 (back a1)) (Q.tsubst1 (back a2)) (RB.at (DSub.lift τ) (back a1)) :=
      hB (DSub.lift τ) hBack
    have hLineV := semTyAt_valid hLine
    have hResR' : (RB.at (DSub.lift τ) (back a1)).res (DSub.single (r'.subst τ)) =
        RB.at (DSub.comp τ (DSub.single r')) a1 := by
      rw [famPer_at_res, dsub_single_comp_lift, ← Tm.dsubst1]
      exact hBeq hBackR'
    have hResR : (RB.at (DSub.lift τ) (back a1)).res (DSub.single (r.subst τ)) =
        RB.at (DSub.comp τ (DSub.single r)) (Tm.coe P (r'.subst τ) (r.subst τ) a1) := by
      rw [famPer_at_res, dsub_single_comp_lift, ← Tm.dsubst1, hBackAt]
    have hTube : ∀ {p : Nat} (η : DSub p m), CofSat η (φ.dsubst τ) →
        (RB.at (DSub.lift τ) (back a1)).rel (DSub.lift η)
          ((Tm.app (t.dsubst (DSub.lift τ)) (back a1)).dsubst (DSub.lift η))
          ((Tm.app (t.dsubst (DSub.lift τ)) (back a2)).dsubst (DSub.lift η)) := fun η hη => by
      rw [cofSat_dsubst] at hη
      have htη := ht (DSub.comp η τ) hη DSub.id ((back a1).dsubst (DSub.lift η)) ((back a2).dsubst (DSub.lift η))
        (by rw [DSub.id_comp, ← DSub.lift_comp]; exact hAv.res (DSub.lift η) hBack)
      rw [DSub.id_comp, Tm.dsubst_id, ← DSub.lift_comp, ← Tm.dsubst_comp] at htη
      simpa only [FamPer.at_rel, Tm.dsubst] using htη
    have hCap : (RB.at (DSub.lift τ) (back a1)).rel (DSub.single (r.subst τ))
        (.app (b.dsubst τ) (Tm.coe P (r'.subst τ) (r.subst τ) a1))
        (.app (b.dsubst τ) (Tm.coe P (r'.subst τ) (r.subst τ) a2)) := by
      rw [← CubPer.res_rel_id, hResR, FamPer.at_rel, DSub.id_comp, Tm.dsubst_id]
      exact hb τ _ _ hBackR12
    have hCapBd : ∀ {p : Nat} (η : DSub p m), CofSat η (φ.dsubst τ) →
        (RB.at (DSub.lift τ) (back a1)).rel (DSub.comp η (DSub.single (r.subst τ)))
          (((Tm.app (t.dsubst (DSub.lift τ)) (back a1)).dsubst1 (r.subst τ)).dsubst η)
          ((Tm.app (b.dsubst τ) (Tm.coe P (r'.subst τ) (r.subst τ) a1)).dsubst η) := fun η hη => by
      rw [cofSat_dsubst] at hη
      have h0 := hbd (DSub.comp η τ) hη DSub.id ((Tm.coe P (r'.subst τ) (r.subst τ) a1).dsubst η)
        ((Tm.coe P (r'.subst τ) (r.subst τ) a1).dsubst η)
        (by rw [DSub.id_comp, ← DSub.comp_assoc]; exact hAv.res η (hAv.refl_left hBackR12))
      rw [DSub.id_comp, Tm.dsubst_id] at h0
      rw [FamPer.at_rel, ← DSub.comp_assoc, dsub_single_comp_lift, DSub.comp_assoc]
      have hBackη : (back a1).dsubst (DSub.comp η (DSub.single (r.subst τ))) =
          (Tm.coe P (r'.subst τ) (r.subst τ) a1).dsubst η := by
        rw [← Tm.dsubst_comp, ← Tm.dsubst1, hBackAt]
      have h1eq : ((Tm.app (t.dsubst (DSub.lift τ)) (back a1)).dsubst1 (r.subst τ)).dsubst η =
          .app ((t.dsubst1 r).dsubst (DSub.comp η τ)) ((Tm.coe P (r'.subst τ) (r.subst τ) a1).dsubst η) := by
        rw [Tm.dsubst1, Tm.dsubst, Tm.dsubst]
        congr 1
        · rw [Tm.dsubst_comp, Tm.dsubst_comp, ← DSub.comp_assoc, dsub_single_comp_lift, DSub.comp_assoc,
            Tm.dsubst1, Tm.dsubst_comp]
        · rw [← Tm.dsubst1, hBackAt]
      rw [hBackη, h1eq]
      simpa only [Tm.dsubst, Tm.dsubst_comp, DSub.id_comp] using h0
    have hCom := semTyAt_com hLine (r.subst τ) (r'.subst τ) (φ.dsubst τ) (φ.dsubst τ)
      (.app (t.dsubst (DSub.lift τ)) (back a1)) (.app (t.dsubst (DSub.lift τ)) (back a2))
      (.app (b.dsubst τ) (Tm.coe P (r'.subst τ) (r.subst τ) a1))
      (.app (b.dsubst τ) (Tm.coe P (r'.subst τ) (r.subst τ) a2))
      (fun _ => Iff.rfl) hTube hCap hCapBd
    have hCom' : (RB.at (DSub.comp τ (DSub.single r')) a1).rel DSub.id (body a1) (body a2) := by
      rw [← hResR', CubPer.res_rel_id]; exact hCom
    refine ⟨hCom', ?_, ?_⟩
    · intro hrr
      have hRefl := com_refl_eq hLineV (A := Q.tsubst1 (back a1))
        (r := r.subst τ) (r' := r'.subst τ) (φ := φ.dsubst τ)
        (t := .app (t.dsubst (DSub.lift τ)) (back a1))
        (b := .app (b.dsubst τ) (Tm.coe P (r'.subst τ) (r.subst τ) a1)) hrr (hLineV.refl_left hCap)
      have hdR : DSub.single (r.subst τ) = DSub.single (r'.subst τ) := by rw [hrr]
      rw [← CubPer.res_rel_id, hdR, hResR'] at hRefl
      have hCoeEq : RA.rel (DSub.comp τ (DSub.single r)) a1 (Tm.coe P (r'.subst τ) (r.subst τ) a1) := by
        have hd : DSub.comp τ (DSub.single r) = DSub.comp τ (DSub.single r') := by
          rw [dsub_comp_single, dsub_comp_single, hrr]
        rw [hd, hrr]; exact hAv.sym (by rw [← hBackAt]; exact hBackR')
      have hbApp := hb τ a1 (Tm.coe P (r'.subst τ) (r.subst τ) a1) hCoeEq
      have hd : DSub.comp τ (DSub.single r) = DSub.comp τ (DSub.single r') := by
        rw [dsub_comp_single, dsub_comp_single, hrr]
      rw [hd] at hbApp
      exact (hBv ha).trans (by simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using hbApp)
        ((hBv ha).trans ((hBv ha).sym hRefl) hCom')
    · intro hτ
      have hFace := com_face_eq hLineV (A := Q.tsubst1 (back a1))
        (r := r.subst τ) (r' := r'.subst τ) (φ := φ.dsubst τ)
        (t := .app (t.dsubst (DSub.lift τ)) (back a1))
        (b := .app (b.dsubst τ) (Tm.coe P (r'.subst τ) (r.subst τ) a1))
        ((cofSat_dsubst DSub.id τ φ).mpr (by simpa only [DSub.id_comp] using hτ))
        (by
          have h0 := hLineV.res (DSub.single (r'.subst τ)) (hLineV.refl_left (hTube DSub.id
            ((cofSat_dsubst DSub.id τ φ).mpr (by simpa only [DSub.id_comp] using hτ))))
          rw [DSub.lift_id, Tm.dsubst_id, DSub.comp_id, ← Tm.dsubst1] at h0
          exact h0)
        (fun η hrrη => by
          have hη := cofSat_mono η τ φ hτ
          have hCapη := hCapBd η ((cofSat_dsubst η τ φ).mpr hη)
          have hd : DSub.comp η (DSub.single (r.subst τ)) = DSub.comp η (DSub.single (r'.subst τ)) := by
            rw [dsub_comp_single, dsub_comp_single, hrrη]
          have heq : ((Tm.app (t.dsubst (DSub.lift τ)) (back a1)).dsubst1 (r.subst τ)).dsubst η =
              ((Tm.app (t.dsubst (DSub.lift τ)) (back a1)).dsubst1 (r'.subst τ)).dsubst η := by
            rw [Tm.dsubst1_dsubst, Tm.dsubst1_dsubst, hrrη]
          rw [hd, heq] at hCapη; exact hLineV.sym hCapη)
      rw [← CubPer.res_rel_id, hResR'] at hFace
      have htApp := ht τ hτ (DSub.single (r'.subst τ)) a1 ((back a1).dsubst1 (r'.subst τ))
        (by rw [dsub_single_comp_lift]; exact hAv.sym hBackR')
      rw [dsub_single_comp_lift] at htApp
      have hFace' : (RB.at (DSub.comp τ (DSub.single r')) a1).rel DSub.id
          (body a1)
          (.app ((t.dsubst1 r').dsubst τ) ((back a1).dsubst1 (r'.subst τ))) := by
        rw [Tm.dsubst1, Tm.dsubst, ← Tm.dsubst1, ← Tm.dsubst1, ← Tm.dsubst1_dsubst] at hFace
        exact hFace
      have htApp' : (RB.at (DSub.comp τ (DSub.single r')) a1).rel DSub.id
          (.app ((t.dsubst1 r').dsubst τ) a1)
          (.app ((t.dsubst1 r').dsubst τ) ((back a1).dsubst1 (r'.subst τ))) := by
        rw [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id]
        rw [← Tm.dsubst1, ← Tm.dsubst1_dsubst] at htApp
        exact htApp
      exact (hBv ha).trans htApp' ((hBv ha).trans ((hBv ha).sym hFace') hCom')
  have hBodySubst : ∀ {m : Nat} (τ : DSub m d) (a : Tm m 0),
      (((Tm.com (B.tsubst (TSub.replace0 (Tm.coe (A.tshift.dsubst DSub.wk1) r'.dshift (.var 0) (.var 0))))
        r r' φ
        (.app t.tshift (Tm.coe (A.tshift.dsubst DSub.wk1) r'.dshift (.var 0) (.var 0)))
        (.app b.tshift (Tm.coe A.tshift r' r (.var 0)))).dsubst τ).tsubst1 a) =
      Tm.com ((B.dsubst (DSub.lift τ)).tsubst1 (Tm.coe ((A.dsubst (DSub.lift τ)).dsubst DSub.wk1) (r'.subst τ).dshift (.var 0) a.dshift))
        (r.subst τ) (r'.subst τ) (φ.dsubst τ)
        (.app (t.dsubst (DSub.lift τ)) (Tm.coe ((A.dsubst (DSub.lift τ)).dsubst DSub.wk1) (r'.subst τ).dshift (.var 0) a.dshift))
        (.app (b.dsubst τ) (Tm.coe (A.dsubst (DSub.lift τ)) (r'.subst τ) (r.subst τ) a)) := fun τ a => by
    have h0 := comPiReduct_dsubst τ A B r r' φ t b
    simp only [comPiReduct, Tm.dsubst] at h0
    have hbody := congrArg (fun | Tm.lam _ body => body.tsubst1 a | _ => a) h0
    exact hbody.trans (comPiReduct_body_tsubst1 _ _ _ _ _ _ _ _)
  have hWok : (PiPer RA RB).rel (DSub.single r') (comPiReduct A B r r' φ t b) (comPiReduct A B r r' φ t b) :=
    lam_ok (fun {_ _ _ _} ha => hBv ha) fun {m} τ {a1 a2} ha => by
      rw [hBodySubst τ a1, hBodySubst τ a2]
      exact (hBodyAt τ ha).1
  have hRes : (PiPer RA RB).rel (DSub.single r') (.com (.pi A B) r r' φ t b) (comPiReduct A B r r' φ t b) := by
    refine com_eq_reduct (RA := PiPer RA RB) hPiv (fun {_} => hWok) ?_ ?_ ?_
    · intro m τ hrr p η a1 a2 ha
      rw [DSub.comp_assoc] at ha ⊢
      rw [Tm.dsubst_comp, Tm.dsubst_comp, comPiReduct_dsubst]
      have hrrη : r.subst (DSub.comp η τ) = r'.subst (DSub.comp η τ) := by
        rw [← Dim.subst_comp, ← Dim.subst_comp, hrr]
      have hBeta := app_lam_eq (hBv ha)
        (A := (A.dsubst (DSub.lift (DSub.comp η τ))).dsubst1 (r'.subst (DSub.comp η τ)))
        (a := a2)
        (t := (Tm.com (B.tsubst (TSub.replace0 (Tm.coe (A.tshift.dsubst DSub.wk1) r'.dshift (.var 0) (.var 0))))
          r r' φ
          (.app t.tshift (Tm.coe (A.tshift.dsubst DSub.wk1) r'.dshift (.var 0) (.var 0)))
          (.app b.tshift (Tm.coe A.tshift r' r (.var 0)))).dsubst (DSub.comp η τ))
        (by
          rw [hBodySubst (DSub.comp η τ) a2]
          have h0 := (hBodyAt (DSub.comp η τ) (hAv.refl_right ha)).1
          rwa [← hBeq ha] at h0)
      rw [hBodySubst (DSub.comp η τ) a2] at hBeta
      have hLamEq : comPiReduct (A.dsubst (DSub.lift (DSub.comp η τ))) (B.dsubst (DSub.lift (DSub.comp η τ)))
          (r.subst (DSub.comp η τ)) (r'.subst (DSub.comp η τ)) (φ.dsubst (DSub.comp η τ))
          (t.dsubst (DSub.lift (DSub.comp η τ))) (b.dsubst (DSub.comp η τ)) =
          .lam ((A.dsubst (DSub.lift (DSub.comp η τ))).dsubst1 (r'.subst (DSub.comp η τ)))
            ((Tm.com (B.tsubst (TSub.replace0 (Tm.coe (A.tshift.dsubst DSub.wk1) r'.dshift (.var 0) (.var 0))))
              r r' φ
              (.app t.tshift (Tm.coe (A.tshift.dsubst DSub.wk1) r'.dshift (.var 0) (.var 0)))
              (.app b.tshift (Tm.coe A.tshift r' r (.var 0)))).dsubst (DSub.comp η τ)) := by
        rw [← comPiReduct_dsubst]
        simp only [comPiReduct, Tm.dsubst, Ty.dsubst1_dsubst]
      rw [hLamEq]
      have h0 := (hBodyAt (DSub.comp η τ) ha).2.1 hrrη
      simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using (hBv ha).trans h0 ((hBv ha).sym hBeta)
    · intro m τ hτ p η a1 a2 ha
      rw [DSub.comp_assoc] at ha ⊢
      rw [Tm.dsubst_comp (t := comPiReduct A B r r' φ t b), Tm.dsubst_comp (t := t.dsubst1 r')]
      have hη := cofSat_mono η τ φ hτ
      have hBeta := app_lam_eq (hBv ha)
        (A := (A.dsubst (DSub.lift (DSub.comp η τ))).dsubst1 (r'.subst (DSub.comp η τ)))
        (a := a2)
        (t := (Tm.com (B.tsubst (TSub.replace0 (Tm.coe (A.tshift.dsubst DSub.wk1) r'.dshift (.var 0) (.var 0))))
          r r' φ
          (.app t.tshift (Tm.coe (A.tshift.dsubst DSub.wk1) r'.dshift (.var 0) (.var 0)))
          (.app b.tshift (Tm.coe A.tshift r' r (.var 0)))).dsubst (DSub.comp η τ))
        (by
          rw [hBodySubst (DSub.comp η τ) a2]
          have h0 := (hBodyAt (DSub.comp η τ) (hAv.refl_right ha)).1
          rwa [← hBeq ha] at h0)
      rw [hBodySubst (DSub.comp η τ) a2] at hBeta
      have hLamEq : (comPiReduct A B r r' φ t b).dsubst (DSub.comp η τ) =
          .lam ((A.dsubst (DSub.lift (DSub.comp η τ))).dsubst1 (r'.subst (DSub.comp η τ)))
            ((Tm.com (B.tsubst (TSub.replace0 (Tm.coe (A.tshift.dsubst DSub.wk1) r'.dshift (.var 0) (.var 0))))
              r r' φ
              (.app t.tshift (Tm.coe (A.tshift.dsubst DSub.wk1) r'.dshift (.var 0) (.var 0)))
              (.app b.tshift (Tm.coe A.tshift r' r (.var 0)))).dsubst (DSub.comp η τ)) := by
        simp only [comPiReduct, Tm.dsubst, Ty.dsubst1_dsubst]
      rw [hLamEq]
      have h0 := (hBodyAt (DSub.comp η τ) ha).2.2 hη
      simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using (hBv ha).trans h0 ((hBv ha).sym hBeta)
    · intro m τ hrrτ hφτ
      have hf := (cofEvalId_dsubst_false_iff τ φ).mpr hφτ
      exact ⟨(comPiReduct A B r r' φ t b).dsubst τ,
        by rw [comPiReduct_dsubst]; exact Steps.single (.com_pi _ _ _ _ _ _ _ hrrτ hf),
        hPiv.res τ (fun {_} => hWok)⟩
  exact fun {_} => hRes

/-- `com (.sigma A B) r r' φ t b ~ comSigmaReduct A B r r' φ t b`. -/
theorem semTyAt_com_sigma_eq {S : Sig} {l d : Nat} {A : Ty (d + 1) 0} {B : Ty (d + 1) 1}
    {RA : CubPer (d + 1)} {RB : FamPer (d + 1)}
    (hA : SemTyAt S l A A RA)
    (hB : ∀ {k : Nat} (ψ : DSub k (d + 1)) {a1 a2 : Tm k 0}, RA.rel ψ a1 a2 →
      SemTyAt S l ((B.dsubst ψ).tsubst1 a1) ((B.dsubst ψ).tsubst1 a2) (RB.at ψ a1))
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) 0) (b : Tm d 0)
    (ht : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (SigmaPer RA RB).rel (DSub.lift τ) (t.dsubst (DSub.lift τ)) (t.dsubst (DSub.lift τ)))
    (hb : (SigmaPer RA RB).rel (DSub.single r) b b)
    (hbd : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (SigmaPer RA RB).rel (DSub.comp τ (DSub.single r)) ((t.dsubst1 r).dsubst τ) (b.dsubst τ)) :
    (SigmaPer RA RB).rel (DSub.single r') (.com (.sigma A B) r r' φ t b) (comSigmaReduct A B r r' φ t b) := by
  have hAv := semTyAt_valid hA
  have hBv : ∀ {k : Nat} {ψ : DSub k (d + 1)} {a1 a2 : Tm k 0}, RA.rel ψ a1 a2 → PerValid S (RB.at ψ a1) :=
    fun ha => semTyAt_valid (hB _ ha)
  have hBeq : ∀ {k : Nat} {ψ : DSub k (d + 1)} {a1 a2 : Tm k 0}, RA.rel ψ a1 a2 → RB.at ψ a1 = RB.at ψ a2 :=
    fun ha => semTyAt_unique_right (hB _ ha) (hB _ (hAv.refl_right ha))
  have hSigv := perValid_sigma hAv hBv hBeq
  have hKanA : KanTy S l A A RA := semTyAt_kanTy l hA
  let fstFill : Tm (d + 1) 0 :=
    .com (A.dsubst DSub.wk1) r.dshift (.var 0) φ.dshift (.fst (t.dsubst DSub.wk1)) (.fst b.dshift)
  let p1 : Tm d 0 := .com A r r' φ (.fst t) (.fst b)
  let p2 : Tm d 0 := .com (B.tsubst1 fstFill) r r' φ (.snd t) (.snd b)
  have hFstFill : RA.rel DSub.id fstFill fstFill := by
    have h0 := hKanA DSub.wk1 (semTyAt_dsubst DSub.wk1 hA) (semTyAt_dsubst DSub.wk1 hA)
      r.dshift (.var 0) φ.dshift φ.dshift (.fst (t.dsubst DSub.wk1)) (.fst (t.dsubst DSub.wk1))
      (.fst b.dshift) (.fst b.dshift)
      (fun _ => Iff.rfl)
      (fun η hη => by
        rw [cofSat_dsubst] at hη
        have h1 := (ht (DSub.comp η DSub.shift) hη).1
        have hsub : DSub.comp (DSub.lift η) DSub.wk1 = DSub.lift (DSub.comp η DSub.shift) := dsub_lift_comp_wk1 η
        rw [Tm.dsubst, Tm.dsubst_comp, hsub]
        exact h1)
      (by
        rw [dsub_single_dshift_wk1]
        simpa only [Tm.dsubst, Tm.dshift] using hAv.res DSub.shift hb.1)
      (fun η hη => by
        rw [cofSat_dsubst] at hη
        have h1 := (hbd (DSub.comp η DSub.shift) hη).1
        have hsubT : DSub.comp η (DSub.comp (DSub.single r.dshift) DSub.wk1) =
            DSub.comp (DSub.comp η DSub.shift) (DSub.single r) := by
          rw [dsub_single_dshift_wk1, DSub.comp_assoc]
        rw [hsubT]
        simpa only [Tm.dsubst1, Tm.dsubst, Tm.dshift, Tm.dsubst_comp, hsubT] using h1)
    rwa [dsub_single_var0_wk1] at h0
  have hFstFill_at : ∀ s : Dim d, fstFill.dsubst1 s = .com A r s φ (.fst t) (.fst b) := fun s => by
    simp only [fstFill, Tm.dsubst1, Tm.dsubst, Ty.dsubst_comp, dsub_lift_single_wk1, Ty.dsubst_id,
      Tm.dsubst_comp, Dim.dshift, Dim.subst_comp, DSub.single_shift, Dim.subst_id, Dim.subst_var,
      Cof.dshift, Cof.dsubst_comp, Cof.dsubst_id, Tm.dshift, Tm.dsubst_id, DSub.single, Fin.cases_zero]
  have hP1 : RA.rel (DSub.single r') p1 p1 := by
    have h0 := hAv.res (DSub.single r') hFstFill
    rw [DSub.comp_id, ← Tm.dsubst1, hFstFill_at] at h0; exact h0
  have hFstFill_r : RA.rel (DSub.single r) (fstFill.dsubst1 r) (.fst b) := by
    rw [hFstFill_at]
    exact com_refl_eq hAv rfl hb.1
  have hFstFill_φ : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      RA.rel (DSub.lift τ) (fstFill.dsubst (DSub.lift τ)) (.fst (t.dsubst (DSub.lift τ))) := fun τ hτ => by
    have hSubWk : DSub.comp (DSub.single (Dim.var 0)) (DSub.comp (DSub.lift (DSub.lift τ)) DSub.wk1) = DSub.lift τ := by
      rw [dsub_lift_lift_wk1, DSub.comp_assoc, dsub_single_var0_wk1, DSub.id_comp]
    have hφL : CofSat DSub.id (φ.dshift.dsubst (DSub.lift τ)) := by
      rw [cofSat_dsubst, DSub.id_comp, Cof.dshift, cofSat_dsubst, dsub_lift_comp_shift]
      exact cofSat_mono DSub.shift τ φ hτ
    have h0 := com_face_eq hAv (ψ := DSub.lift τ)
      (A := (A.dsubst DSub.wk1).dsubst (DSub.lift (DSub.lift τ)))
      (r := (r.subst τ).dshift) (r' := .var 0) (φ := φ.dshift.dsubst (DSub.lift τ))
      (t := (Tm.fst (t.dsubst DSub.wk1)).dsubst (DSub.lift (DSub.lift τ)))
      (b := (Tm.fst b.dshift).dsubst (DSub.lift τ))
      hφL
      (by simpa only [Tm.dsubst1, Tm.dsubst, Tm.dsubst_comp, hSubWk] using (ht τ hτ).1)
      (fun η hrrη => by
        have hη : CofSat (DSub.comp (DSub.comp η DSub.shift) τ) φ :=
          cofSat_mono (DSub.comp η DSub.shift) τ φ hτ
        have h1 := (hbd (DSub.comp (DSub.comp η DSub.shift) τ) hη).1
        have hsub0 : DSub.comp η (DSub.lift τ) =
            DSub.comp (DSub.comp (DSub.comp η DSub.shift) τ) (DSub.single r) := by
          funext i
          refine Fin.cases ?_ (fun j => ?_) i
          · have hη0 : Dim.subst η (r.subst τ).dshift = η 0 := hrrη
            simpa only [DSub.comp, DSub.lift, DSub.single, Dim.dshift, Fin.cases_zero,
              Dim.subst_var, Dim.subst_comp, DSub.comp_assoc] using hη0.symm
          · simp only [DSub.comp, DSub.lift, DSub.single, Fin.cases_succ,
              Dim.subst_var, Dim.subst_comp]
        rw [hsub0]
        have htm : (((Tm.fst (t.dsubst DSub.wk1)).dsubst (DSub.lift (DSub.lift τ))).dsubst1 (.var 0)).dsubst η =
            (Tm.fst (t.dsubst1 r)).dsubst (DSub.comp (DSub.comp η DSub.shift) τ) := by
          simp only [Tm.dsubst1, Tm.dsubst, Tm.dsubst_comp, hSubWk, hsub0]
        rw [htm]
        have hbEq : ((Tm.fst b.dshift).dsubst (DSub.lift τ)).dsubst η =
            (Tm.fst b).dsubst (DSub.comp (DSub.comp η DSub.shift) τ) := by
          simp only [Tm.dsubst, Tm.dshift, Tm.dsubst_comp, DSub.comp_assoc, dsub_lift_comp_shift]
        rw [hbEq]
        exact hAv.sym h1)
    simpa only [fstFill, Tm.dsubst, Tm.dsubst1, Tm.dsubst_comp, Ty.dsubst_comp,
      Dim.dshift_subst, hSubWk, Dim.subst_var, DSub.lift, Fin.cases_zero] using h0
  have hBLine : SemTyAt S l (B.tsubst1 fstFill) (B.tsubst1 fstFill) (RB.at DSub.id fstFill) := by
    have h0 := hB DSub.id hFstFill; rwa [Ty.dsubst_id] at h0
  have hBLineV := semTyAt_valid hBLine
  have hResR : (RB.at DSub.id fstFill).res (DSub.single r) = RB.at (DSub.single r) (.fst b) := by
    rw [famPer_at_res, DSub.comp_id, ← Tm.dsubst1]; exact hBeq hFstFill_r
  have hResR' : (RB.at DSub.id fstFill).res (DSub.single r') = RB.at (DSub.single r') p1 := by
    rw [famPer_at_res, DSub.comp_id, ← Tm.dsubst1, hFstFill_at]
  have hSndTube : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (RB.at DSub.id fstFill).rel (DSub.lift τ) ((Tm.snd t).dsubst (DSub.lift τ)) ((Tm.snd t).dsubst (DSub.lift τ)) :=
    fun τ hτ => by
      rw [← CubPer.res_rel_id, famPer_at_res, DSub.comp_id, hBeq (hFstFill_φ τ hτ)]
      simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id, Tm.dsubst] using (ht τ hτ).2
  have hSndCap : (RB.at DSub.id fstFill).rel (DSub.single r) (.snd b) (.snd b) := by
    rw [← CubPer.res_rel_id, hResR]
    simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using hb.2
  have hSndBd : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (RB.at DSub.id fstFill).rel (DSub.comp τ (DSub.single r))
        (((Tm.snd t).dsubst1 r).dsubst τ) ((Tm.snd b).dsubst τ) := fun τ hτ => by
    rw [← CubPer.res_rel_id, famPer_at_res, DSub.comp_id]
    have hEq := hBeq (hAv.res (DSub.single (r.subst τ)) (hFstFill_φ τ hτ))
    rw [dsub_single_comp_lift, Tm.dsubst_comp, dsub_single_comp_lift] at hEq
    rw [hEq]
    have h0 := (hbd τ hτ).2
    simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id, Tm.dsubst1, Tm.dsubst, Tm.dsubst_comp,
      dsub_single_comp_lift] using h0
  have hP2 : (RB.at (DSub.single r') p1).rel DSub.id p2 p2 := by
    rw [← hResR', CubPer.res_rel_id]
    exact semTyAt_com hBLine r r' φ φ (.snd t) (.snd t) (.snd b) (.snd b)
      (fun _ => Iff.rfl) hSndTube hSndCap hSndBd
  have hWok : (SigmaPer RA RB).rel (DSub.single r') (comSigmaReduct A B r r' φ t b) (comSigmaReduct A B r r' φ t b) :=
    pair_ok hAv hBv hBeq hP1 hP2
  refine com_eq_reduct hSigv hWok ?_ ?_ ?_
  · intro m τ hrr
    have hd : DSub.comp τ (DSub.single r) = DSub.comp τ (DSub.single r') := by
      rw [dsub_comp_single, dsub_comp_single, hrr]
    have hb1τ : RA.rel (DSub.comp τ (DSub.single r')) (.fst (b.dsubst τ)) (.fst (b.dsubst τ)) := by
      have h := hAv.res τ hb.1; rw [hd] at h; exact h
    have hF1 : RA.rel (DSub.comp τ (DSub.single r')) (.fst (b.dsubst τ)) (p1.dsubst τ) := by
      have h0 := com_refl_eq hAv (ψ := DSub.comp τ (DSub.single r')) (A := A.dsubst (DSub.lift τ))
        (r := r.subst τ) (r' := r'.subst τ) (φ := φ.dsubst τ)
        (t := (Tm.fst t).dsubst (DSub.lift τ)) (b := (Tm.fst b).dsubst τ) hrr hb1τ
      exact hAv.sym (by simpa only [p1, Tm.dsubst] using h0)
    have hFst : RA.rel (DSub.comp τ (DSub.single r')) (.fst (b.dsubst τ)) (.fst ((comSigmaReduct A B r r' φ t b).dsubst τ)) := by
      have hStep := fst_pair_eq hAv (a := p1.dsubst τ) (b := p2.dsubst τ) (hAv.res τ hP1)
      exact hAv.trans hF1 (hAv.sym hStep)
    have hSnd : RB.rel (DSub.comp τ (DSub.single r')) (.fst (b.dsubst τ))
        (.snd (b.dsubst τ)) (.snd ((comSigmaReduct A B r r' φ t b).dsubst τ)) := by
      have hSndCapτ : (RB.at DSub.id fstFill).rel (DSub.comp τ (DSub.single r')) (.snd (b.dsubst τ)) (.snd (b.dsubst τ)) := by
        have h := hBLineV.res τ hSndCap; rw [hd] at h; exact h
      have h0 := com_refl_eq hBLineV (ψ := DSub.comp τ (DSub.single r'))
        (A := (B.tsubst1 fstFill).dsubst (DSub.lift τ))
        (r := r.subst τ) (r' := r'.subst τ) (φ := φ.dsubst τ)
        (t := (Tm.snd t).dsubst (DSub.lift τ)) (b := (Tm.snd b).dsubst τ) hrr hSndCapτ
      rw [← CubPer.res_rel_id, famPer_at_res, DSub.comp_id] at h0
      have hFstR : RA.rel (DSub.comp τ (DSub.single r')) (fstFill.dsubst (DSub.comp τ (DSub.single r'))) (.fst (b.dsubst τ)) := by
        have h := hAv.res τ hFstFill_r
        rw [hd] at h
        rw [Tm.dsubst1, Tm.dsubst_comp, hd] at h
        exact h
      rw [hBeq hFstR] at h0
      have hStep := snd_pair_eq (hBv (hAv.refl_left hFst)) (a := p1.dsubst τ) (b := p2.dsubst τ)
        (by
          rw [hBeq hF1]
          have hp2τ := hBLineV.res τ (by rw [← CubPer.res_rel_id, hResR']; exact hP2)
          rw [← CubPer.res_rel_id, famPer_at_res, DSub.comp_id] at hp2τ
          have hfillEq : fstFill.dsubst (DSub.comp τ (DSub.single r')) = p1.dsubst τ := by
            rw [← Tm.dsubst_comp, ← Tm.dsubst1, hFstFill_at]
          rw [hfillEq] at hp2τ
          exact hp2τ)
      have hres := (hBv (hAv.refl_left hFst)).trans
        ((hBv (hAv.refl_left hFst)).sym (by simpa only [p2, Tm.dsubst] using h0))
        ((hBv (hAv.refl_left hFst)).sym hStep)
      simpa only [comSigmaReduct, p1, p2, fstFill, FamPer.at_rel, DSub.id_comp, Tm.dsubst_id, Tm.dsubst] using hres
    exact ⟨hFst, hSnd⟩
  · intro m τ hτ
    have hF1 : RA.rel (DSub.comp τ (DSub.single r')) (.fst ((t.dsubst1 r').dsubst τ)) (p1.dsubst τ) := by
      have h0 := com_face_eq hAv (ψ := DSub.comp τ (DSub.single r')) (A := A.dsubst (DSub.lift τ))
        (r := r.subst τ) (r' := r'.subst τ) (φ := φ.dsubst τ)
        (t := (Tm.fst t).dsubst (DSub.lift τ)) (b := (Tm.fst b).dsubst τ)
        ((cofSat_dsubst DSub.id τ φ).mpr (by simpa only [DSub.id_comp] using hτ))
        (by
          have ht1 := hAv.res (DSub.single (r'.subst τ)) (ht τ hτ).1
          rw [dsub_single_comp_lift] at ht1
          simpa only [Tm.dsubst1, Tm.dsubst, Tm.dsubst_comp] using ht1)
        (fun η hrrη => by
          have hη := cofSat_mono η τ φ hτ
          have h1 := (hbd (DSub.comp η τ) hη).1
          have hd : DSub.comp (DSub.comp η τ) (DSub.single r) = DSub.comp (DSub.comp η τ) (DSub.single r') := by
            rw [dsub_comp_single, dsub_comp_single, ← Dim.subst_comp, ← Dim.subst_comp, hrrη]
          have heq : (t.dsubst1 r).dsubst (DSub.comp η τ) = (t.dsubst1 r').dsubst (DSub.comp η τ) := by
            rw [Tm.dsubst1_dsubst, Tm.dsubst1_dsubst, ← Dim.subst_comp, ← Dim.subst_comp, hrrη]
          rw [hd, heq] at h1
          rw [DSub.comp_assoc]
          simpa only [Tm.dsubst1_dsubst, Tm.dsubst, Tm.dsubst_comp, dsub_single_comp_lift, DSub.comp_assoc] using hAv.sym h1)
      exact hAv.sym (by simpa only [p1, Tm.dsubst, Tm.dsubst1_dsubst] using h0)
    have hFst : RA.rel (DSub.comp τ (DSub.single r')) (.fst ((t.dsubst1 r').dsubst τ))
        (.fst ((comSigmaReduct A B r r' φ t b).dsubst τ)) := by
      have hStep := fst_pair_eq hAv (a := p1.dsubst τ) (b := p2.dsubst τ) (hAv.res τ hP1)
      exact hAv.trans hF1 (hAv.sym hStep)
    have hSnd : RB.rel (DSub.comp τ (DSub.single r')) (.fst ((t.dsubst1 r').dsubst τ))
        (.snd ((t.dsubst1 r').dsubst τ)) (.snd ((comSigmaReduct A B r r' φ t b).dsubst τ)) := by
      have h0 := com_face_eq hBLineV (ψ := DSub.comp τ (DSub.single r'))
        (A := (B.tsubst1 fstFill).dsubst (DSub.lift τ))
        (r := r.subst τ) (r' := r'.subst τ) (φ := φ.dsubst τ)
        (t := (Tm.snd t).dsubst (DSub.lift τ)) (b := (Tm.snd b).dsubst τ)
        ((cofSat_dsubst DSub.id τ φ).mpr (by simpa only [DSub.id_comp] using hτ))
        (by
          have ht2 := hBLineV.res (DSub.single (r'.subst τ)) (hSndTube τ hτ)
          rw [dsub_single_comp_lift] at ht2
          simpa only [Tm.dsubst1, Tm.dsubst, Tm.dsubst_comp] using ht2)
        (fun η hrrη => by
          have hη := cofSat_mono η τ φ hτ
          have h1 := hSndBd (DSub.comp η τ) hη
          have hd : DSub.comp (DSub.comp η τ) (DSub.single r) = DSub.comp (DSub.comp η τ) (DSub.single r') := by
            rw [dsub_comp_single, dsub_comp_single, ← Dim.subst_comp, ← Dim.subst_comp, hrrη]
          have heq : ((Tm.snd t).dsubst1 r).dsubst (DSub.comp η τ) = ((Tm.snd t).dsubst1 r').dsubst (DSub.comp η τ) := by
            rw [Tm.dsubst1_dsubst, Tm.dsubst1_dsubst, ← Dim.subst_comp, ← Dim.subst_comp, hrrη]
          rw [hd, heq] at h1
          rw [DSub.comp_assoc]
          simpa only [Tm.dsubst1_dsubst, Tm.dsubst, Tm.dsubst_comp, dsub_single_comp_lift, DSub.comp_assoc] using hBLineV.sym h1)
      rw [← CubPer.res_rel_id, famPer_at_res, DSub.comp_id] at h0
      have hEq := hBeq (hAv.res (DSub.single (r'.subst τ)) (hFstFill_φ τ hτ))
      rw [dsub_single_comp_lift, Tm.dsubst_comp, dsub_single_comp_lift] at hEq
      have hFstEq : (Tm.fst (t.dsubst (DSub.lift τ))).dsubst (DSub.single (r'.subst τ)) =
          .fst ((t.dsubst1 r').dsubst τ) := by
        rw [Tm.dsubst, ← Tm.dsubst1, ← Tm.dsubst1_dsubst]
      rw [hFstEq] at hEq
      rw [hEq] at h0
      have hStep := snd_pair_eq (hBv (hAv.refl_left hFst)) (a := p1.dsubst τ) (b := p2.dsubst τ)
        (by
          rw [hBeq hF1]
          have hp2τ := hBLineV.res τ (by rw [← CubPer.res_rel_id, hResR']; exact hP2)
          rw [← CubPer.res_rel_id, famPer_at_res, DSub.comp_id] at hp2τ
          have hfillEq : fstFill.dsubst (DSub.comp τ (DSub.single r')) = p1.dsubst τ := by
            rw [← Tm.dsubst_comp, ← Tm.dsubst1, hFstFill_at]
          rw [hfillEq] at hp2τ
          exact hp2τ)
      have hres := (hBv (hAv.refl_left hFst)).trans
        ((hBv (hAv.refl_left hFst)).sym (by simpa only [p2, Tm.dsubst, Tm.dsubst1_dsubst] using h0))
        ((hBv (hAv.refl_left hFst)).sym hStep)
      simpa only [comSigmaReduct, p1, p2, fstFill, FamPer.at_rel, DSub.id_comp, DSub.lift_id,
        Dim.subst_id, Tm.dsubst_id, Tm.dsubst, Tm.dsubst1, Tm.dsubst1_dsubst] using hres
    exact ⟨hFst, hSnd⟩
  · intro m τ hrrτ hφτ
    have hf := (cofEvalId_dsubst_false_iff τ φ).mpr hφτ
    exact ⟨(comSigmaReduct A B r r' φ t b).dsubst τ,
      by rw [comSigmaReduct_dsubst]; exact Steps.single (.com_sigma _ _ _ _ _ _ _ hrrτ hf),
      hSigv.res τ hWok⟩

/-- `com (.pathP A a0 a1) r r' φ t b ~ comPathPReduct A a0 a1 r r' φ t b`. -/
theorem semTyAt_com_pathP_eq {S : Sig} {l d : Nat} {A : Ty (d + 2) 0} {a0 a1 : Tm (d + 1) 0}
    {RA : CubPer (d + 2)}
    (hA : SemTyAt S l A A RA)
    (ha0 : RA.rel (DSub.single .zero) a0 a0)
    (ha1 : RA.rel (DSub.single .one) a1 a1)
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) 0) (b : Tm d 0)
    (ht : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (PathPPer RA a0 a1).rel (DSub.lift τ) (t.dsubst (DSub.lift τ)) (t.dsubst (DSub.lift τ)))
    (hb : (PathPPer RA a0 a1).rel (DSub.single r) b b)
    (hbd : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (PathPPer RA a0 a1).rel (DSub.comp τ (DSub.single r)) ((t.dsubst1 r).dsubst τ) (b.dsubst τ)) :
    (PathPPer RA a0 a1).rel (DSub.single r') (.com (.pathP A a0 a1) r r' φ t b)
      (comPathPReduct A a0 a1 r r' φ t b) := by
  have hAv := semTyAt_valid hA
  have hPathV := perValid_pathP (a0 := a0) (a1 := a1) hAv
  have hKanA : KanTy S l A A RA := semTyAt_kanTy l hA
  have hWok : (PathPPer RA a0 a1).rel (DSub.single r')
      (comPathPReduct A a0 a1 r r' φ t b) (comPathPReduct A a0 a1 r r' φ t b) := by
    have h0 := comPathPReduct_ok hA hKanA (σ := DSub.id) (r := r) (r' := r') (φ1 := φ) (φ2 := φ)
      (t1 := t) (t2 := t) (b1 := b) (b2 := b) (fun _ => Iff.rfl)
      (fun τ hτ => by simpa only [DSub.comp_id] using ht τ hτ)
      (by simpa only [DSub.comp_id] using hb)
      (fun τ hτ => by simpa only [DSub.comp_id] using hbd τ hτ)
      DSub.id A A a0 a1 a0 a1
      (by simpa only [DSub.lift_id, DSub.comp_id, Ty.dsubst_id, CubPer.res_id] using hA)
      (by simpa only [DSub.lift_id, DSub.comp_id, Ty.dsubst_id, CubPer.res_id] using hA)
      (by simpa only [DSub.lift_id, DSub.comp_id, dsubExt_id, Tm.dsubst_id] using ha0)
      (by simpa only [DSub.lift_id, DSub.comp_id, dsubExt_id, Tm.dsubst_id] using ha0)
      (by simpa only [DSub.lift_id, DSub.comp_id, dsubExt_id, Tm.dsubst_id] using ha1)
      (by simpa only [DSub.lift_id, DSub.comp_id, dsubExt_id, Tm.dsubst_id] using ha1)
    simpa only [DSub.id_comp, DSub.comp_id, DSub.lift_id, Dim.subst_id, Cof.dsubst_id, Tm.dsubst_id] using h0
  refine com_eq_reduct hPathV hWok ?_ ?_ ?_
  · intro m τ hrr
    have hbτ : (PathPPer RA a0 a1).rel (DSub.comp τ (DSub.single r')) (b.dsubst τ) (b.dsubst τ) := by
      have h0 := hPathV.res τ hb
      rwa [dsub_comp_single, hrr, ← dsub_comp_single] at h0
    have h0 := comPathPReduct_refl_eq (a0 := a0) (a1 := a1) hAv (σ := DSub.id) (r := r) (r' := r')
      τ hrr A a0 a1 φ t b (by simpa only [DSub.comp_id] using hbτ)
    simpa only [DSub.comp_id] using h0
  · intro m τ hτ
    have htτ : (PathPPer RA a0 a1).rel (DSub.comp τ (DSub.single r'))
        ((t.dsubst1 r').dsubst τ) ((t.dsubst1 r').dsubst τ) := by
      have h0 := hPathV.res (DSub.single (r'.subst τ)) (ht τ hτ)
      rw [dsub_single_comp_lift, ← Tm.dsubst1, ← Tm.dsubst1_dsubst] at h0
      exact h0
    have h0 := comPathPReduct_face_eq (a0 := a0) (a1 := a1) hAv (σ := DSub.id) (r := r) (r' := r')
      τ A a0 a1 φ t b hτ (by simpa only [DSub.comp_id] using htτ)
      (fun ρ => by
        have h1 := hbd (DSub.comp ρ τ) (cofSat_mono ρ τ φ hτ)
        simpa only [DSub.comp_id, Tm.dsubst_comp, DSub.comp_assoc] using h1)
    simpa only [DSub.comp_id] using h0
  · intro m τ hrrτ hφτ
    have hf := (cofEvalId_dsubst_false_iff τ φ).mpr hφτ
    exact ⟨(comPathPReduct A a0 a1 r r' φ t b).dsubst τ,
      by rw [comPathPReduct_dsubst]; exact Steps.single (.com_pathP _ _ _ _ _ _ _ _ hrrτ hf),
      hPathV.res τ hWok⟩

/-- `com (.glue α T e B) r r' φ t b ~ comGlueReduct α T e B r r' φ t b` (Angiuli et al. §2.11). -/
theorem semTyAt_com_glue_eq {S : Sig} {l d : Nat} {α : Cof (d + 1)}
    {T B : Ty (d + 1) 0} {e : Tm (d + 1) 0} {RT RB : CubPer (d + 1)}
    (hG : ∀ {k : Nat} (ψ : DSub k (d + 1)), CofSat ψ α → SemTyAt S l (T.dsubst ψ) (T.dsubst ψ) (RT.res ψ))
    (hB : SemTyAt S l B B RB)
    (he : ∀ {k : Nat} (ψ : DSub k (d + 1)), CofSat ψ α →
      (EquivPer (RT.res ψ) (RB.res ψ)).rel DSub.id (e.dsubst ψ) (e.dsubst ψ))
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) 0) (b : Tm d 0)
    (ht : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (GluePer α e RT RB).rel (DSub.lift τ) (t.dsubst (DSub.lift τ)) (t.dsubst (DSub.lift τ)))
    (hb : (GluePer α e RT RB).rel (DSub.single r) b b)
    (hbd : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (GluePer α e RT RB).rel (DSub.comp τ (DSub.single r)) ((t.dsubst1 r).dsubst τ) (b.dsubst τ)) :
    (GluePer α e RT RB).rel (DSub.single r')
      (.com (.glue α T e B) r r' φ t b) (comGlueReduct α T e B r r' φ t b) := by
  have hBv := semTyAt_valid hB
  have hTv : ∀ {k : Nat} {ψ : DSub k (d + 1)}, CofSat ψ α → PerValid S (RT.res ψ) :=
    fun h => semTyAt_valid (hG _ h)
  have hGv := perValid_glue hTv hBv (fun h => he _ h)
  have hKanG : ∀ {k : Nat} (ψ : DSub k (d + 1)), CofSat ψ α → KanTy S l (T.dsubst ψ) (T.dsubst ψ) (RT.res ψ) :=
    fun ψ hψ => semTyAt_kanTy l (hG ψ hψ)
  have hKanB : KanTy S l B B RB := semTyAt_kanTy l hB
  have hAt : ∀ {m : Nat} (τ : DSub m d),
      (GluePer α e RT RB).rel (DSub.comp τ (DSub.single r'))
        ((comGlueReduct α T e B r r' φ t b).dsubst τ) ((comGlueReduct α T e B r r' φ t b).dsubst τ) ∧
      (r.subst τ = r'.subst τ →
        (GluePer α e RT RB).rel (DSub.comp τ (DSub.single r'))
          ((comGlueReduct α T e B r r' φ t b).dsubst τ) (b.dsubst τ)) ∧
      (CofSat τ φ →
        (GluePer α e RT RB).rel (DSub.comp τ (DSub.single r'))
          ((comGlueReduct α T e B r r' φ t b).dsubst τ) ((t.dsubst1 r').dsubst τ)) ∧
      (CofSat (DSub.lift τ) α →
        (GluePer α e RT RB).rel (DSub.comp τ (DSub.single r'))
          ((comGlueReduct α T e B r r' φ t b).dsubst τ)
          (.com (T.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (φ.dsubst τ)
            (t.dsubst (DSub.lift τ)) (b.dsubst τ))) := by
    intro m τ
    have h0 := comGlueReduct_ok_and_faces
      (φ_ref := α.dsubst (DSub.lift τ)) (e_ref := e.dsubst (DSub.lift τ))
      (RT := RT.res (DSub.lift τ)) (RB := RB.res (DSub.lift τ))
      (α1 := α.dsubst (DSub.lift τ)) (α2 := α.dsubst (DSub.lift τ))
      (T1 := T.dsubst (DSub.lift τ)) (T2 := T.dsubst (DSub.lift τ))
      (B1 := B.dsubst (DSub.lift τ)) (B2 := B.dsubst (DSub.lift τ))
      (f1 := e.dsubst (DSub.lift τ)) (f2 := e.dsubst (DSub.lift τ))
      (fun ψ hψ => by
        rw [cofSat_dsubst] at hψ
        simpa only [Ty.dsubst_comp, CubPer.res_comp] using hG (DSub.comp ψ (DSub.lift τ)) hψ)
      (fun ψ hψ => by
        rw [cofSat_dsubst] at hψ
        have h1 : KanTy S l ((T.dsubst (DSub.lift τ)).dsubst ψ) ((T.dsubst (DSub.lift τ)).dsubst ψ)
            ((RT.res (DSub.lift τ)).res ψ) := by
          rw [Ty.dsubst_comp, CubPer.res_comp]
          exact fun {_} => hKanG (DSub.comp ψ (DSub.lift τ)) hψ
        exact fun {_} => h1)
      (semTyAt_dsubst (DSub.lift τ) hB) (kanTy_dsubst (DSub.lift τ) hKanB)
      (fun _ => Iff.rfl) (fun _ => Iff.rfl)
      (fun ψ hψ => by
        rw [cofSat_dsubst] at hψ
        simpa only [Tm.dsubst_comp, CubPer.res_comp] using he (DSub.comp ψ (DSub.lift τ)) hψ)
      (fun ψ hψ => by
        rw [cofSat_dsubst] at hψ
        simpa only [Tm.dsubst_comp, CubPer.res_comp] using he (DSub.comp ψ (DSub.lift τ)) hψ)
      (r := r.subst τ) (r' := r'.subst τ) (c1 := φ.dsubst τ) (c2 := φ.dsubst τ)
      (t1 := t.dsubst (DSub.lift τ)) (t2 := t.dsubst (DSub.lift τ))
      (b1 := b.dsubst τ) (b2 := b.dsubst τ)
      (fun _ => Iff.rfl)
      (fun η hη => by
        rw [cofSat_dsubst] at hη
        rw [← gluePer_res_false, CubPer.res_rel, Tm.dsubst_comp, DSub.lift_comp]
        exact ht (DSub.comp η τ) hη)
      (by rw [← gluePer_res_false, CubPer.res_rel, dsub_single_comp_lift]; exact hGv.res τ hb)
      (fun η hη => by
        rw [cofSat_dsubst] at hη
        rw [← gluePer_res_false, CubPer.res_rel, ← DSub.comp_assoc η, dsub_single_comp_lift, DSub.comp_assoc]
        simpa only [Tm.dsubst1_dsubst, Tm.dsubst_comp, dsub_single_comp_lift, DSub.comp_assoc] using hbd (DSub.comp η τ) hη)
    simp only [← gluePer_res_false, CubPer.res_rel, dsub_single_comp_lift, ← comGlueReduct_dsubst] at h0
    refine ⟨h0.1, h0.2.1,
      fun hτ => by
        have h1 := h0.2.2.1 ((cofSat_dsubst DSub.id τ φ).mpr (by simpa only [DSub.id_comp] using hτ))
        simpa only [Tm.dsubst1_dsubst] using h1,
      fun hα => h0.2.2.2 ((cofSat_dsubst (DSub.lift DSub.id) (DSub.lift τ) α).mpr
        (by simpa only [DSub.lift_id, DSub.id_comp] using hα))⟩
  have hWok : (GluePer α e RT RB).rel (DSub.single r')
      (comGlueReduct α T e B r r' φ t b) (comGlueReduct α T e B r r' φ t b) := by
    have h0 := (hAt DSub.id).1
    simpa only [DSub.id_comp, Tm.dsubst_id] using h0
  refine com_eq_reduct hGv hWok
    (fun τ hrr => hGv.sym ((hAt τ).2.1 hrr))
    (fun τ hτ => hGv.sym ((hAt τ).2.2.1 hτ))
    (fun τ hrrτ hφτ => ?_)
  have hf := (cofEvalId_dsubst_false_iff τ φ).mpr hφτ
  by_cases hατ : CofSat (DSub.lift τ) α
  · have hαt : cofEvalId (α.dsubst (DSub.lift τ)) = true :=
      (cofEvalId_dsubst_iff (DSub.lift τ) α).mpr hατ
    refine ⟨.com (T.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (φ.dsubst τ)
        (t.dsubst (DSub.lift τ)) (b.dsubst τ), ?_, hGv.sym ((hAt τ).2.2.2 hατ)⟩
    simp only [Ty.dsubst]
    exact Steps.single (.com_ty_step hrrτ hf (.glue_face _ _ _ _ hαt))
  · have hαf : cofEvalId (α.dsubst (DSub.lift τ)) = false :=
      (cofEvalId_dsubst_false_iff (DSub.lift τ) α).mpr hατ
    refine ⟨(comGlueReduct α T e B r r' φ t b).dsubst τ, ?_, (hAt τ).1⟩
    rw [comGlueReduct_dsubst]
    exact Steps.single (.com_glue _ _ _ _ _ _ _ _ _ hrrτ hf hαf)

/-- `com (.u j) r r' φ t b ~ comUReduct r r' φ t b` (Angiuli et al. §2.12). -/
theorem semTyAt_com_u_eq {S : Sig} {j d : Nat}
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) 0) (b : Tm d 0)
    (ht : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (UnivPer S j).rel (DSub.lift τ) (t.dsubst (DSub.lift τ)) (t.dsubst (DSub.lift τ)))
    (hb : (UnivPer S j).rel (DSub.single r) b b)
    (hbd : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (UnivPer S j).rel (DSub.comp τ (DSub.single r)) ((t.dsubst1 r).dsubst τ) (b.dsubst τ)) :
    (UnivPer S j).rel (DSub.single r') (.com (.u j) r r' φ t b) (comUReduct r r' φ t b) := by
  have hUv : PerValid S (UnivPer S j (d := d + 1)) := perValid_univ
  have hWok : (UnivPer S j).rel (DSub.single r') (comUReduct r r' φ t b) (comUReduct r r' φ t b) :=
    comUReduct_ok (Nat.lt_succ_self j) (fun {_} _ => semTyAt_kanTy _) (fun _ => Iff.rfl) ht hb hbd
  refine com_eq_reduct hUv hWok ?_ ?_ ?_
  · intro m τ hrr
    have hUvm : PerValid S (UnivPer S j (d := m)) := perValid_univ
    rw [comUReduct_dsubst]
    have hrrId : CofSat DSub.id (.ceq (r.subst τ) (r'.subst τ)) := by
      simp only [CofSat, Dim.subst_id]; exact hrr
    have hCov : CofSat DSub.id (.cor (φ.dsubst τ) (.ceq (r.subst τ) (r'.subst τ))) := Or.inr hrrId
    obtain ⟨RB, hB⟩ := hb
    have hSp : (UnivPer S j).rel DSub.id
        (.split (φ.dsubst τ) ((t.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ))
          (.ceq (r.subst τ) (r'.subst τ)) (b.dsubst τ)) (b.dsubst τ) := by
      refine split_r_eq hUvm hrrId ⟨RB.res τ, semTyAt_dsubst τ hB⟩ fun ν hν => ?_
      rw [cofSat_dsubst] at hν
      have hrrν : r.subst (DSub.comp ν τ) = r'.subst (DSub.comp ν τ) := by
        rw [← Dim.subst_comp, ← Dim.subst_comp, hrr]
      have heq : (t.dsubst1 r).dsubst (DSub.comp ν τ) = (t.dsubst1 r').dsubst (DSub.comp ν τ) := by
        rw [Tm.dsubst1_dsubst, Tm.dsubst1_dsubst, hrrν]
      obtain ⟨R, hR⟩ := hbd (DSub.comp ν τ) hν
      rw [heq] at hR
      refine ⟨R, ?_⟩
      rw [Tm.dsubst1, Tm.dsubst_comp, Tm.dsubst_comp, ← DSub.comp_assoc ν, dsub_single_comp_lift,
        DSub.comp_assoc, Tm.dsubst_comp]
      rw [Tm.dsubst1, Tm.dsubst_comp] at hR
      exact hR
    exact hUvm.sym (hUvm.trans (cGlue_face_ok hCov (hUvm.refl_left hSp)) hSp)
  · intro m τ hτ
    have hUvm : PerValid S (UnivPer S j (d := m)) := perValid_univ
    rw [comUReduct_dsubst]
    have hφId : CofSat DSub.id (φ.dsubst τ) :=
      (cofSat_dsubst DSub.id τ φ).mpr (by simpa only [DSub.id_comp] using hτ)
    have hCov : CofSat DSub.id (.cor (φ.dsubst τ) (.ceq (r.subst τ) (r'.subst τ))) := Or.inl hφId
    obtain ⟨R_l, hL⟩ := ht τ hτ
    have hDr' := semTyAt_dsubst (DSub.single (r'.subst τ)) hL
    simp only [Ty.dsubst] at hDr'
    have hSp : (UnivPer S j).rel DSub.id
        (.split (φ.dsubst τ) ((t.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ))
          (.ceq (r.subst τ) (r'.subst τ)) (b.dsubst τ)) ((t.dsubst1 r').dsubst τ) := by
      rw [Tm.dsubst1_dsubst]
      exact split_l_eq hUvm hφId ⟨_, hDr'⟩
    exact hUvm.sym (hUvm.trans (cGlue_face_ok hCov (hUvm.refl_left hSp)) hSp)
  · intro m τ hrrτ hφτ
    have hf := (cofEvalId_dsubst_false_iff τ φ).mpr hφτ
    exact ⟨(comUReduct r r' φ t b).dsubst τ,
      by rw [comUReduct_dsubst]; exact Steps.single (.com_u j _ _ _ _ _ hrrτ hf),
      hUv.res τ hWok⟩

/-! ### 7C. Homogeneous Composition (`fhcom`) Computation Equations -/

theorem semTyAt_fhcom_refl_eq {S : Sig} {l d : Nat} {A : Ty d 0} {RA : CubPer d}
    (hA : SemTyAt S l A A RA)
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) 0) (b : Tm d 0)
    (hrr : r = r')
    (ht : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      RA.rel (DSub.comp DSub.shift τ) (t.dsubst (DSub.lift τ)) (t.dsubst (DSub.lift τ)))
    (hb : RA.rel DSub.id b b)
    (hbd : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      RA.rel τ ((t.dsubst1 r).dsubst τ) (b.dsubst τ)) :
    RA.rel DSub.id (.fhcom A r r' φ t b) b := by
  have hAv := semTyAt_valid hA
  have h1 := semTyAt_com_fhcom_eq hA r r' φ t b ht hb hbd
  have h2 := com_refl_eq hAv (ψ := DSub.id) (A := A.dshift) (r := r) (r' := r')
    (φ := φ) (t := t) (b := b) hrr hb
  exact hAv.trans (hAv.sym h1) h2

theorem semTyAt_fhcom_face_eq {S : Sig} {l d : Nat} {A : Ty d 0} {RA : CubPer d}
    (hA : SemTyAt S l A A RA)
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) 0) (b : Tm d 0)
    (hφ : CofSat DSub.id φ)
    (ht : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      RA.rel (DSub.comp DSub.shift τ) (t.dsubst (DSub.lift τ)) (t.dsubst (DSub.lift τ)))
    (hb : RA.rel DSub.id b b)
    (hbd : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      RA.rel τ ((t.dsubst1 r).dsubst τ) (b.dsubst τ)) :
    RA.rel DSub.id (.fhcom A r r' φ t b) (t.dsubst1 r') := by
  have hAv := semTyAt_valid hA
  have h1 := semTyAt_com_fhcom_eq hA r r' φ t b ht hb hbd
  have ht0 : RA.rel DSub.shift t t := by
    have h := ht DSub.id hφ; rwa [DSub.comp_id, DSub.lift_id, Tm.dsubst_id] at h
  have h2 := com_face_eq hAv (ψ := DSub.id) (A := A.dshift) (r := r) (r' := r')
    (φ := φ) (t := t) (b := b) hφ
    (by have h := hAv.res (DSub.single r') ht0; rwa [DSub.single_shift] at h)
    (fun τ hrrτ => by
      have hτ : CofSat τ φ := by simpa only [DSub.comp_id] using cofSat_mono τ DSub.id φ hφ
      have heq : (t.dsubst1 r).dsubst τ = (t.dsubst1 r').dsubst τ := by
        rw [Tm.dsubst1_dsubst, Tm.dsubst1_dsubst, hrrτ]
      rw [DSub.comp_id]
      have h := hbd τ hτ; rw [heq] at h; exact hAv.sym h)
  exact hAv.trans (hAv.sym h1) h2

theorem semTyAt_fhcom_true_eq {S : Sig} {d : Nat}
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) 0) (b : Tm d 0)
    (ht : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (BoolPer S).rel (DSub.comp DSub.shift τ) (t.dsubst (DSub.lift τ)) .true)
    (hb : (BoolPer S).rel DSub.id b .true) :
    (BoolPer S).rel DSub.id (.fhcom .bool r r' φ t b) .true := by
  have hBv : PerValid S (BoolPer S (d := d)) := perValid_bool
  have hCom := semTyAt_com_bool_true_eq r r' φ t b (fun τ hτ => ht τ hτ) hb
  have hStep : (BoolPer S).rel DSub.id (.fhcom .bool r r' φ t b) (.com .bool r r' φ t b) :=
    hBv.coh_exp_step_left (ψ := DSub.id) (hBv.refl_left hCom) fun τ => Steps.single (.fhcom_to_com .bool _ _ _ _ _)
  exact hBv.trans hStep hCom

theorem semTyAt_fhcom_false_eq {S : Sig} {d : Nat}
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) 0) (b : Tm d 0)
    (ht : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (BoolPer S).rel (DSub.comp DSub.shift τ) (t.dsubst (DSub.lift τ)) .false)
    (hb : (BoolPer S).rel DSub.id b .false) :
    (BoolPer S).rel DSub.id (.fhcom .bool r r' φ t b) .false := by
  have hBv : PerValid S (BoolPer S (d := d)) := perValid_bool
  have hCom := semTyAt_com_bool_false_eq r r' φ t b (fun τ hτ => ht τ hτ) hb
  have hStep : (BoolPer S).rel DSub.id (.fhcom .bool r r' φ t b) (.com .bool r r' φ t b) :=
    hBv.coh_exp_step_left (ψ := DSub.id) (hBv.refl_left hCom) fun τ => Steps.single (.fhcom_to_com .bool _ _ _ _ _)
  exact hBv.trans hStep hCom

theorem semTyAt_fhcom_zero_eq {S : Sig} {d : Nat}
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) 0) (b : Tm d 0)
    (ht : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (NatPer S).rel (DSub.comp DSub.shift τ) (t.dsubst (DSub.lift τ)) .zero)
    (hb : (NatPer S).rel DSub.id b .zero) :
    (NatPer S).rel DSub.id (.fhcom .nat r r' φ t b) .zero := by
  have hNv : PerValid S (NatPer S (d := d)) := perValid_nat
  have hCast : ∀ {d1 d2 m : Nat} {ψ1 : DSub m d1} {ψ2 : DSub m d2} {u1 u2 : Tm m 0},
      (NatPer S).rel ψ1 u1 u2 → (NatPer S).rel ψ2 u1 u2 := fun ⟨n, hn⟩ =>
    ⟨n, by cases n <;> exact hn⟩
  have hCom : (NatPer S).rel DSub.id (.com .nat r r' φ t b) .zero :=
    hCast (semTyAt_com_nat_zero_eq r r' φ t b (fun τ hτ => hCast (ht τ hτ)) (hCast hb))
  have hStep : (NatPer S).rel DSub.id (.fhcom .nat r r' φ t b) (.com .nat r r' φ t b) :=
    hNv.coh_exp_step_left (ψ := DSub.id) (hNv.refl_left hCom) fun τ => Steps.single (.fhcom_to_com .nat _ _ _ _ _)
  exact hNv.trans hStep hCom

theorem semTyAt_fhcom_succ_eq {S : Sig} {d : Nat}
    (r r' : Dim d) (φ : Cof d) (t t0 : Tm (d + 1) 0) (b b0 : Tm d 0)
    (ht0 : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (NatPer S).rel (DSub.comp DSub.shift τ) (t0.dsubst (DSub.lift τ)) (t0.dsubst (DSub.lift τ)))
    (hteq : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (NatPer S).rel (DSub.comp DSub.shift τ) (t.dsubst (DSub.lift τ)) (.succ (t0.dsubst (DSub.lift τ))))
    (hb0 : (NatPer S).rel DSub.id b0 b0)
    (hbeq : (NatPer S).rel DSub.id b (.succ b0))
    (hbd0 : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (NatPer S).rel τ ((t0.dsubst1 r).dsubst τ) (b0.dsubst τ)) :
    (NatPer S).rel DSub.id (.fhcom .nat r r' φ t b) (.succ (.fhcom .nat r r' φ t0 b0)) := by
  have hNv : PerValid S (NatPer S (d := d)) := perValid_nat
  have hCast : ∀ {d1 d2 m : Nat} {ψ1 : DSub m d1} {ψ2 : DSub m d2} {u1 u2 : Tm m 0},
      (NatPer S).rel ψ1 u1 u2 → (NatPer S).rel ψ2 u1 u2 := fun ⟨n, hn⟩ =>
    ⟨n, by cases n <;> exact hn⟩
  have hCom : (NatPer S).rel DSub.id (.com .nat r r' φ t b) (.succ (.com .nat r r' φ t0 b0)) :=
    hCast (semTyAt_com_nat_succ_eq r r' φ t t0 b b0
      (fun τ hτ => hCast (ht0 τ hτ)) (fun τ hτ => hCast (hteq τ hτ))
      (hCast hb0) (hCast hbeq) (fun τ hτ => hCast (hbd0 τ hτ)))
  have hStep : (NatPer S).rel DSub.id (.fhcom .nat r r' φ t b) (.com .nat r r' φ t b) :=
    hNv.coh_exp_step_left (ψ := DSub.id) (hNv.refl_left hCom) fun τ => Steps.single (.fhcom_to_com .nat _ _ _ _ _)
  have hSub := semTyAt_com_fhcom_eq (semTyAt_nat (l := 0)) r r' φ t0 b0 ht0 hb0 hbd0
  have hSuccSub : (NatPer S).rel DSub.id (.succ (.com .nat r r' φ t0 b0)) (.succ (.fhcom .nat r r' φ t0 b0)) := by
    obtain ⟨n, hn⟩ := hSub
    refine ⟨n + 1, fun ρ => ⟨_, _, .refl, .refl, ?_⟩⟩
    have hres := (perValid_natPerN (S := S) n (d := d)).res ρ hn
    cases n <;> exact fun {_} => hres
  exact hNv.trans (hNv.trans hStep hCom) hSuccSub

theorem semTyAt_fhcom_inl_eq {S : Sig} {l d : Nat} {A B : Ty d 0} {RA RB : CubPer d}
    (hA : SemTyAt S l A A RA) (hB : SemTyAt S l B B RB)
    (r r' : Dim d) (φ : Cof d) (t t0 : Tm (d + 1) 0) (b b0 : Tm d 0)
    (ht0 : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      RA.rel (DSub.comp DSub.shift τ) (t0.dsubst (DSub.lift τ)) (t0.dsubst (DSub.lift τ)))
    (hteq : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (SumPer S RA RB).rel (DSub.comp DSub.shift τ) (t.dsubst (DSub.lift τ)) (.inl (t0.dsubst (DSub.lift τ))))
    (hb0 : RA.rel DSub.id b0 b0)
    (hbeq : (SumPer S RA RB).rel DSub.id b (.inl b0))
    (hbd0 : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      RA.rel τ ((t0.dsubst1 r).dsubst τ) (b0.dsubst τ)) :
    (SumPer S RA RB).rel DSub.id (.fhcom (.sum A B) r r' φ t b) (.inl (.com A.dshift r r' φ t0 b0)) := by
  have hAv := semTyAt_valid hA
  have hBv := semTyAt_valid hB
  have hSv := perValid_sum hAv hBv
  have hCom := semTyAt_com_sum_inl_eq (semTyAt_dsubst DSub.shift hA) (semTyAt_dsubst DSub.shift hB)
    r r' φ t t0 b b0
    (fun τ hτ => by rw [CubPer.res_rel, dsub_lift_comp_shift]; exact ht0 τ hτ)
    (fun τ hτ => by rw [← sumPer_res, CubPer.res_rel, dsub_lift_comp_shift]; exact hteq τ hτ)
    (by rw [CubPer.res_rel, DSub.single_shift]; exact hb0)
    (by rw [← sumPer_res, CubPer.res_rel, DSub.single_shift]; exact hbeq)
    (fun τ hτ => by rw [CubPer.res_rel, ← DSub.comp_assoc, DSub.single_shift, DSub.comp_id]; exact hbd0 τ hτ)
  rw [← sumPer_res, CubPer.res_rel, DSub.single_shift] at hCom
  have hStep : (SumPer S RA RB).rel DSub.id (.fhcom (.sum A B) r r' φ t b) (.com (Ty.sum A B).dshift r r' φ t b) :=
    hSv.coh_exp_step_left (ψ := DSub.id) (hSv.refl_left hCom) fun τ => by
      simp only [Tm.dsubst]; rw [← Ty.dshift_dsubst]; exact Steps.single (.fhcom_to_com _ _ _ _ _ _)
  exact hSv.trans hStep hCom

theorem semTyAt_fhcom_inr_eq {S : Sig} {l d : Nat} {A B : Ty d 0} {RA RB : CubPer d}
    (hA : SemTyAt S l A A RA) (hB : SemTyAt S l B B RB)
    (r r' : Dim d) (φ : Cof d) (t t0 : Tm (d + 1) 0) (b b0 : Tm d 0)
    (ht0 : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      RB.rel (DSub.comp DSub.shift τ) (t0.dsubst (DSub.lift τ)) (t0.dsubst (DSub.lift τ)))
    (hteq : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      (SumPer S RA RB).rel (DSub.comp DSub.shift τ) (t.dsubst (DSub.lift τ)) (.inr (t0.dsubst (DSub.lift τ))))
    (hb0 : RB.rel DSub.id b0 b0)
    (hbeq : (SumPer S RA RB).rel DSub.id b (.inr b0))
    (hbd0 : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      RB.rel τ ((t0.dsubst1 r).dsubst τ) (b0.dsubst τ)) :
    (SumPer S RA RB).rel DSub.id (.fhcom (.sum A B) r r' φ t b) (.inr (.com B.dshift r r' φ t0 b0)) := by
  have hAv := semTyAt_valid hA
  have hBv := semTyAt_valid hB
  have hSv := perValid_sum hAv hBv
  have hCom := semTyAt_com_sum_inr_eq (semTyAt_dsubst DSub.shift hA) (semTyAt_dsubst DSub.shift hB)
    r r' φ t t0 b b0
    (fun τ hτ => by rw [CubPer.res_rel, dsub_lift_comp_shift]; exact ht0 τ hτ)
    (fun τ hτ => by rw [← sumPer_res, CubPer.res_rel, dsub_lift_comp_shift]; exact hteq τ hτ)
    (by rw [CubPer.res_rel, DSub.single_shift]; exact hb0)
    (by rw [← sumPer_res, CubPer.res_rel, DSub.single_shift]; exact hbeq)
    (fun τ hτ => by rw [CubPer.res_rel, ← DSub.comp_assoc, DSub.single_shift, DSub.comp_id]; exact hbd0 τ hτ)
  rw [← sumPer_res, CubPer.res_rel, DSub.single_shift] at hCom
  have hStep : (SumPer S RA RB).rel DSub.id (.fhcom (.sum A B) r r' φ t b) (.com (Ty.sum A B).dshift r r' φ t b) :=
    hSv.coh_exp_step_left (ψ := DSub.id) (hSv.refl_left hCom) fun τ => by
      simp only [Tm.dsubst]; rw [← Ty.dshift_dsubst]; exact Steps.single (.fhcom_to_com _ _ _ _ _ _)
  exact hSv.trans hStep hCom

end Feijoa.Model
