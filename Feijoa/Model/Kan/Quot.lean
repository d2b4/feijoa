import Feijoa.Model.Kan.Id

/-!
# Kan Fibrancy & Homogeneous Composition for Set Quotients (`Feijoa.Model.Kan.Quot`)

Proves:
- `quotEq_ok`, `quotEq_zero_eq`, `quotEq_one_eq`
- `quotTrunc_ok`, `quotTrunc_r0_eq`, `quotTrunc_r1_eq`, `quotTrunc_s0_eq`, `quotTrunc_s1_eq`
- `fhcom_quot_ok`, `fhcom_quot_refl_eq`, `fhcom_quot_face_eq`
- `fhcomFill_quot_ok`, `fhcomFill_quot_dsubst1`, `fhcomFill_quot_at_r`, `fhcomFill_quot_face`
- `coeQuot_refl_eq`, `coeQuot_refl_res`, `coeQuot_quotIn_eq`, `coeQuot_quotEq_eq`,
  `coeQuot_quotTrunc_eq`, `coeQuot_ok`, `coeQuot_fhcom_eq`
- `comQuotReduct_ok`, `kanTy_quot`
-/

namespace Feijoa.Model

open Feijoa.Syntax
open Feijoa.Rules

/-! ## 1. Quotient Constructors (`quotEq`, `quotTrunc`) & Boundary Equalities -/

theorem quotEq_ok {S : Sig} {d k : Nat} {RA : CubPer d} {RR : RelPer d}
    (hAv : PerValid S RA)
    (hRv : ∀ {m : Nat} {ψ : DSub m d} {a0 a1 : Tm m 0},
      RA.rel ψ a0 a0 → RA.rel ψ a1 a1 → PerValid S (RR.at ψ a0 a1))
    {ψ : DSub k d} {a01 a02 a11 a12 rel1 rel2 : Tm k 0} (r : Dim k)
    (ha0 : RA.rel ψ a01 a02) (ha1 : RA.rel ψ a11 a12) (hrel : RR.rel ψ a01 a11 rel1 rel2) :
    QuotRel S RA RR ψ (.quotEq a01 a11 rel1 r) (.quotEq a02 a12 rel2 r) := by
  cases r with
  | zero =>
    refine .coh_exp (.quotIn ha0) fun ρ =>
      .mk (.single (.quotEq_zero _ _ _)) (.single (.quotEq_zero _ _ _))
        ((QuotRel.quotIn ha0).res hAv hRv ρ).refl_left
        ((QuotRel.quotIn ha0).res hAv hRv ρ).refl_right
  | one =>
    refine .coh_exp (.quotIn ha1) fun ρ =>
      .mk (.single (.quotEq_one _ _ _)) (.single (.quotEq_one _ _ _))
        ((QuotRel.quotIn ha1).res hAv hRv ρ).refl_left
        ((QuotRel.quotIn ha1).res hAv hRv ρ).refl_right
  | var i => exact .quotEq i ha0 ha1 hrel

theorem quotEq_zero_eq {S : Sig} {d k : Nat} {RA : CubPer d} {RR : RelPer d}
    (hAv : PerValid S RA)
    (hRv : ∀ {m : Nat} {ψ : DSub m d} {a0 a1 : Tm m 0},
      RA.rel ψ a0 a0 → RA.rel ψ a1 a1 → PerValid S (RR.at ψ a0 a1))
    {ψ : DSub k d} {a0 a1 rel : Tm k 0} (ha0 : RA.rel ψ a0 a0) :
    QuotRel S RA RR ψ (.quotEq a0 a1 rel .zero) (.quotIn a0) :=
  .coh_exp (.quotIn ha0) fun ρ =>
    .mk (.single (.quotEq_zero _ _ _)) .refl
      ((QuotRel.quotIn ha0).res hAv hRv ρ) ((QuotRel.quotIn ha0).res hAv hRv ρ)

theorem quotEq_one_eq {S : Sig} {d k : Nat} {RA : CubPer d} {RR : RelPer d}
    (hAv : PerValid S RA)
    (hRv : ∀ {m : Nat} {ψ : DSub m d} {a0 a1 : Tm m 0},
      RA.rel ψ a0 a0 → RA.rel ψ a1 a1 → PerValid S (RR.at ψ a0 a1))
    {ψ : DSub k d} {a0 a1 rel : Tm k 0} (ha1 : RA.rel ψ a1 a1) :
    QuotRel S RA RR ψ (.quotEq a0 a1 rel .one) (.quotIn a1) :=
  .coh_exp (.quotIn ha1) fun ρ =>
    .mk (.single (.quotEq_one _ _ _)) .refl
      ((QuotRel.quotIn ha1).res hAv hRv ρ) ((QuotRel.quotIn ha1).res hAv hRv ρ)

theorem quotTrunc_ok {S : Sig} {d k : Nat} {RA : CubPer d} {RR : RelPer d}
    (hAv : PerValid S RA)
    (hRv : ∀ {m : Nat} {ψ : DSub m d} {a0 a1 : Tm m 0},
      RA.rel ψ a0 a0 → RA.rel ψ a1 a1 → PerValid S (RR.at ψ a0 a1))
    {ψ : DSub k d} {x1 x2 y1 y2 p1 p2 q1 q2 : Tm k 0} (r s : Dim k)
    (hx : QuotRel S RA RR ψ x1 x2) (hy : QuotRel S RA RR ψ y1 y2)
    (hp : ∀ {m : Nat} (τ : DSub m k) (u : Dim m),
      QuotRel S RA RR (DSub.comp τ ψ) (.papp (p1.dsubst τ) u) (.papp (p2.dsubst τ) u))
    (hp10 : ∀ {m : Nat} (τ : DSub m k),
      QuotRel S RA RR (DSub.comp τ ψ) (.papp (p1.dsubst τ) .zero) (x1.dsubst τ))
    (hp11 : ∀ {m : Nat} (τ : DSub m k),
      QuotRel S RA RR (DSub.comp τ ψ) (.papp (p1.dsubst τ) .one) (y1.dsubst τ))
    (hp20 : ∀ {m : Nat} (τ : DSub m k),
      QuotRel S RA RR (DSub.comp τ ψ) (.papp (p2.dsubst τ) .zero) (x2.dsubst τ))
    (hp21 : ∀ {m : Nat} (τ : DSub m k),
      QuotRel S RA RR (DSub.comp τ ψ) (.papp (p2.dsubst τ) .one) (y2.dsubst τ))
    (hq : ∀ {m : Nat} (τ : DSub m k) (u : Dim m),
      QuotRel S RA RR (DSub.comp τ ψ) (.papp (q1.dsubst τ) u) (.papp (q2.dsubst τ) u))
    (hq10 : ∀ {m : Nat} (τ : DSub m k),
      QuotRel S RA RR (DSub.comp τ ψ) (.papp (q1.dsubst τ) .zero) (x1.dsubst τ))
    (hq11 : ∀ {m : Nat} (τ : DSub m k),
      QuotRel S RA RR (DSub.comp τ ψ) (.papp (q1.dsubst τ) .one) (y1.dsubst τ))
    (hq20 : ∀ {m : Nat} (τ : DSub m k),
      QuotRel S RA RR (DSub.comp τ ψ) (.papp (q2.dsubst τ) .zero) (x2.dsubst τ))
    (hq21 : ∀ {m : Nat} (τ : DSub m k),
      QuotRel S RA RR (DSub.comp τ ψ) (.papp (q2.dsubst τ) .one) (y2.dsubst τ)) :
    QuotRel S RA RR ψ (.quotTrunc x1 y1 p1 q1 r s) (.quotTrunc x2 y2 p2 q2 r s) := by
  cases r with
  | zero =>
    have ht : QuotRel S RA RR ψ (.papp p1 s) (.papp p2 s) := by
      have h0 := hp DSub.id s
      simpa only [DSub.id_comp, Tm.dsubst_id] using h0
    refine .coh_exp ht fun ρ =>
      .mk (.single (.quotTrunc_r0 _ _ _ _ _)) (.single (.quotTrunc_r0 _ _ _ _ _))
        (ht.res hAv hRv ρ).refl_left (ht.res hAv hRv ρ).refl_right
  | one =>
    have ht : QuotRel S RA RR ψ (.papp q1 s) (.papp q2 s) := by
      have h0 := hq DSub.id s
      simpa only [DSub.id_comp, Tm.dsubst_id] using h0
    refine .coh_exp ht fun ρ =>
      .mk (.single (.quotTrunc_r1 _ _ _ _ _)) (.single (.quotTrunc_r1 _ _ _ _ _))
        (ht.res hAv hRv ρ).refl_left (ht.res hAv hRv ρ).refl_right
  | var i =>
    cases s with
    | zero =>
      refine .coh_exp hx fun ρ => ?_
      simp only [Tm.dsubst, Dim.subst]
      cases ρ i with
      | zero => exact .mk (.single (.quotTrunc_r0 _ _ _ _ _)) (.single (.quotTrunc_r0 _ _ _ _ _)) (hp10 ρ) (hp20 ρ)
      | one => exact .mk (.single (.quotTrunc_r1 _ _ _ _ _)) (.single (.quotTrunc_r1 _ _ _ _ _)) (hq10 ρ) (hq20 ρ)
      | var i' =>
        exact .mk (.single (.quotTrunc_s0 _ _ _ _ i')) (.single (.quotTrunc_s0 _ _ _ _ i'))
          (hx.res hAv hRv ρ).refl_left (hx.res hAv hRv ρ).refl_right
    | one =>
      refine .coh_exp hy fun ρ => ?_
      simp only [Tm.dsubst, Dim.subst]
      cases ρ i with
      | zero => exact .mk (.single (.quotTrunc_r0 _ _ _ _ _)) (.single (.quotTrunc_r0 _ _ _ _ _)) (hp11 ρ) (hp21 ρ)
      | one => exact .mk (.single (.quotTrunc_r1 _ _ _ _ _)) (.single (.quotTrunc_r1 _ _ _ _ _)) (hq11 ρ) (hq21 ρ)
      | var i' =>
        exact .mk (.single (.quotTrunc_s1 _ _ _ _ i')) (.single (.quotTrunc_s1 _ _ _ _ i'))
          (hy.res hAv hRv ρ).refl_left (hy.res hAv hRv ρ).refl_right
    | var j =>
      exact .quotTrunc i j hx hy hp hp10 hp11 hp20 hp21 hq hq10 hq11 hq20 hq21

theorem quotTrunc_r0_eq {S : Sig} {d k : Nat} {RA : CubPer d} {RR : RelPer d}
    (hAv : PerValid S RA)
    (hRv : ∀ {m : Nat} {ψ : DSub m d} {a0 a1 : Tm m 0},
      RA.rel ψ a0 a0 → RA.rel ψ a1 a1 → PerValid S (RR.at ψ a0 a1))
    {ψ : DSub k d} {x y p q : Tm k 0} {s : Dim k}
    (hp : QuotRel S RA RR ψ (.papp p s) (.papp p s)) :
    QuotRel S RA RR ψ (.quotTrunc x y p q .zero s) (.papp p s) :=
  .coh_exp hp fun ρ =>
    .mk (.single (.quotTrunc_r0 _ _ _ _ _)) .refl (hp.res hAv hRv ρ) (hp.res hAv hRv ρ)

theorem quotTrunc_r1_eq {S : Sig} {d k : Nat} {RA : CubPer d} {RR : RelPer d}
    (hAv : PerValid S RA)
    (hRv : ∀ {m : Nat} {ψ : DSub m d} {a0 a1 : Tm m 0},
      RA.rel ψ a0 a0 → RA.rel ψ a1 a1 → PerValid S (RR.at ψ a0 a1))
    {ψ : DSub k d} {x y p q : Tm k 0} {s : Dim k}
    (hq : QuotRel S RA RR ψ (.papp q s) (.papp q s)) :
    QuotRel S RA RR ψ (.quotTrunc x y p q .one s) (.papp q s) :=
  .coh_exp hq fun ρ =>
    .mk (.single (.quotTrunc_r1 _ _ _ _ _)) .refl (hq.res hAv hRv ρ) (hq.res hAv hRv ρ)

theorem quotTrunc_s0_eq {S : Sig} {d k : Nat} {RA : CubPer d} {RR : RelPer d}
    (hAv : PerValid S RA)
    (hRv : ∀ {m : Nat} {ψ : DSub m d} {a0 a1 : Tm m 0},
      RA.rel ψ a0 a0 → RA.rel ψ a1 a1 → PerValid S (RR.at ψ a0 a1))
    {ψ : DSub k d} {x y p q : Tm k 0} (r : Dim k)
    (hx : QuotRel S RA RR ψ x x)
    (hp0 : ∀ {m : Nat} (τ : DSub m k), QuotRel S RA RR (DSub.comp τ ψ) (.papp (p.dsubst τ) .zero) (x.dsubst τ))
    (hq0 : ∀ {m : Nat} (τ : DSub m k), QuotRel S RA RR (DSub.comp τ ψ) (.papp (q.dsubst τ) .zero) (x.dsubst τ)) :
    QuotRel S RA RR ψ (.quotTrunc x y p q r .zero) x := by
  refine .coh_exp hx fun ρ => ?_
  simp only [Tm.dsubst, Dim.subst_zero]
  cases r.subst ρ with
  | zero => exact .mk (.single (.quotTrunc_r0 _ _ _ _ _)) .refl (hp0 ρ) (hx.res hAv hRv ρ)
  | one => exact .mk (.single (.quotTrunc_r1 _ _ _ _ _)) .refl (hq0 ρ) (hx.res hAv hRv ρ)
  | var i' => exact .mk (.single (.quotTrunc_s0 _ _ _ _ i')) .refl (hx.res hAv hRv ρ) (hx.res hAv hRv ρ)

theorem quotTrunc_s1_eq {S : Sig} {d k : Nat} {RA : CubPer d} {RR : RelPer d}
    (hAv : PerValid S RA)
    (hRv : ∀ {m : Nat} {ψ : DSub m d} {a0 a1 : Tm m 0},
      RA.rel ψ a0 a0 → RA.rel ψ a1 a1 → PerValid S (RR.at ψ a0 a1))
    {ψ : DSub k d} {x y p q : Tm k 0} (r : Dim k)
    (hy : QuotRel S RA RR ψ y y)
    (hp1 : ∀ {m : Nat} (τ : DSub m k), QuotRel S RA RR (DSub.comp τ ψ) (.papp (p.dsubst τ) .one) (y.dsubst τ))
    (hq1 : ∀ {m : Nat} (τ : DSub m k), QuotRel S RA RR (DSub.comp τ ψ) (.papp (q.dsubst τ) .one) (y.dsubst τ)) :
    QuotRel S RA RR ψ (.quotTrunc x y p q r .one) y := by
  refine .coh_exp hy fun ρ => ?_
  simp only [Tm.dsubst, Dim.subst_one]
  cases r.subst ρ with
  | zero => exact .mk (.single (.quotTrunc_r0 _ _ _ _ _)) .refl (hp1 ρ) (hy.res hAv hRv ρ)
  | one => exact .mk (.single (.quotTrunc_r1 _ _ _ _ _)) .refl (hq1 ρ) (hy.res hAv hRv ρ)
  | var i' => exact .mk (.single (.quotTrunc_s1 _ _ _ _ i')) .refl (hy.res hAv hRv ρ) (hy.res hAv hRv ρ)

/-! ## 2. Formal Homogeneous Composition (`fhcom`) & Fillers in `Quot` -/

theorem fhcom_quot_ok {S : Sig} {d k : Nat} {RA : CubPer d} {RR : RelPer d}
    (hAv : PerValid S RA)
    (hRv : ∀ {m : Nat} {ψ : DSub m d} {a0 a1 : Tm m 0},
      RA.rel ψ a0 a0 → RA.rel ψ a1 a1 → PerValid S (RR.at ψ a0 a1))
    {ψ : DSub k d} {A1 A2 : Ty k 0} {R1 R2 : Ty k 2} {r r' : Dim k} {φ1 φ2 : Cof k}
    {t1 t2 : Tm (k + 1) 0} {a1 a2 : Tm k 0}
    (hφ : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 ↔ CofSat τ φ2)
    (ht : ∀ {m : Nat} (τ : DSub m k) (s : Dim m), CofSat τ φ1 →
      QuotRel S RA RR (DSub.comp τ ψ) (t1.dsubst (dsubExt τ s)) (t2.dsubst (dsubExt τ s)))
    (ha : QuotRel S RA RR ψ a1 a2)
    (hbd : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
      QuotRel S RA RR (DSub.comp τ ψ) ((t1.dsubst1 r).dsubst τ) (a1.dsubst τ)) :
    QuotRel S RA RR ψ (.fhcom (.quot A1 R1) r r' φ1 t1 a1) (.fhcom (.quot A2 R2) r r' φ2 t2 a2) := by
  have hbd2 : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
      QuotRel S RA RR (DSub.comp τ ψ) ((t2.dsubst1 r).dsubst τ) (a2.dsubst τ) := by
    intro m τ hτ
    have ht12 : QuotRel S RA RR (DSub.comp τ ψ) ((t1.dsubst1 r).dsubst τ) ((t2.dsubst1 r).dsubst τ) := by
      rw [Tm.dsubst1, Tm.dsubst_comp, dsub_comp_single, Tm.dsubst1, Tm.dsubst_comp, dsub_comp_single]
      exact ht τ (r.subst τ) hτ
    exact ht12.sym.trans ((hbd τ hτ).trans (ha.res hAv hRv τ))
  by_cases hrr : r = r'
  · refine .coh_exp ha fun ρ => ?_
    have hrrρ : r.subst ρ = r'.subst ρ := congrArg (Dim.subst ρ) hrr
    exact .mk (.single (.fhcom_quot_refl _ _ _ _ _ _ _ hrrρ))
      (.single (.fhcom_quot_refl _ _ _ _ _ _ _ hrrρ))
      (ha.res hAv hRv ρ).refl_left (ha.res hAv hRv ρ).refl_right
  · cases hc : cofEvalId φ1 with
    | false => exact .fhcom hrr hc hφ ht ha hbd hbd2
    | true =>
      have hsat1 : CofSat DSub.id φ1 := (cofEvalId_iff φ1).mp hc
      have ht12 : QuotRel S RA RR ψ (t1.dsubst1 r') (t2.dsubst1 r') := by
        have h0 := ht DSub.id r' hsat1
        rw [DSub.id_comp, dsubExt_id] at h0
        exact h0
      refine .coh_exp ht12 fun ρ => ?_
      have hsat1ρ : CofSat ρ φ1 := by simpa only [DSub.comp_id] using cofSat_mono ρ DSub.id φ1 hsat1
      have hsat2ρ : CofSat ρ φ2 := (hφ ρ).mp hsat1ρ
      by_cases hrrρ : r.subst ρ = r'.subst ρ
      · have h1eq : (t1.dsubst1 r').dsubst ρ = (t1.dsubst1 r).dsubst ρ := by
          rw [Tm.dsubst1_dsubst, Tm.dsubst1_dsubst, hrrρ]
        have h2eq : (t2.dsubst1 r').dsubst ρ = (t2.dsubst1 r).dsubst ρ := by
          rw [Tm.dsubst1_dsubst, Tm.dsubst1_dsubst, hrrρ]
        refine .mk (.single (.fhcom_quot_refl _ _ _ _ _ _ _ hrrρ))
          (.single (.fhcom_quot_refl _ _ _ _ _ _ _ hrrρ)) ?_ ?_
        · rw [h1eq]; exact (hbd ρ hsat1ρ).sym
        · rw [h2eq]; exact (hbd2 ρ hsat1ρ).sym
      · have hc1 : cofEvalId (φ1.dsubst ρ) = true := (cofEvalId_dsubst_iff ρ φ1).mpr hsat1ρ
        have hc2 : cofEvalId (φ2.dsubst ρ) = true := (cofEvalId_dsubst_iff ρ φ2).mpr hsat2ρ
        have hs1 : Steps S ((Tm.fhcom (.quot A1 R1) r r' φ1 t1 a1).dsubst ρ) ((t1.dsubst1 r').dsubst ρ) := by
          simp only [Tm.dsubst, Ty.dsubst, Tm.dsubst1_dsubst]
          exact .single (.fhcom_quot_face _ _ _ _ _ _ _ hrrρ hc1)
        have hs2 : Steps S ((Tm.fhcom (.quot A2 R2) r r' φ2 t2 a2).dsubst ρ) ((t2.dsubst1 r').dsubst ρ) := by
          simp only [Tm.dsubst, Ty.dsubst, Tm.dsubst1_dsubst]
          exact .single (.fhcom_quot_face _ _ _ _ _ _ _ hrrρ hc2)
        exact .mk hs1 hs2 (ht12.res hAv hRv ρ).refl_left (ht12.res hAv hRv ρ).refl_right

theorem fhcom_quot_refl_eq {S : Sig} {d k : Nat} {RA : CubPer d} {RR : RelPer d}
    (hAv : PerValid S RA)
    (hRv : ∀ {m : Nat} {ψ : DSub m d} {a0 a1 : Tm m 0},
      RA.rel ψ a0 a0 → RA.rel ψ a1 a1 → PerValid S (RR.at ψ a0 a1))
    {ψ : DSub k d} {A : Ty k 0} {R : Ty k 2} {r r' : Dim k} {φ : Cof k}
    {t : Tm (k + 1) 0} {a : Tm k 0}
    (hrr : r = r') (ha : QuotRel S RA RR ψ a a) :
    QuotRel S RA RR ψ (.fhcom (.quot A R) r r' φ t a) a :=
  .coh_exp ha fun ρ =>
    .mk (.single (.fhcom_quot_refl _ _ _ _ _ _ _ (congrArg (Dim.subst ρ) hrr))) .refl
      (ha.res hAv hRv ρ) (ha.res hAv hRv ρ)

theorem fhcom_quot_face_eq {S : Sig} {d k : Nat} {RA : CubPer d} {RR : RelPer d}
    (hAv : PerValid S RA)
    (hRv : ∀ {m : Nat} {ψ : DSub m d} {a0 a1 : Tm m 0},
      RA.rel ψ a0 a0 → RA.rel ψ a1 a1 → PerValid S (RR.at ψ a0 a1))
    {ψ : DSub k d} {A : Ty k 0} {R : Ty k 2} {r r' : Dim k} {φ : Cof k}
    {t : Tm (k + 1) 0} {a : Tm k 0}
    (hφ : CofSat DSub.id φ)
    (ht : QuotRel S RA RR ψ (t.dsubst1 r') (t.dsubst1 r'))
    (hbd : ∀ {m : Nat} (ρ : DSub m k), r.subst ρ = r'.subst ρ →
      QuotRel S RA RR (DSub.comp ρ ψ) (a.dsubst ρ) ((t.dsubst1 r').dsubst ρ)) :
    QuotRel S RA RR ψ (.fhcom (.quot A R) r r' φ t a) (t.dsubst1 r') := by
  refine .coh_exp ht fun ρ => ?_
  by_cases hrrρ : r.subst ρ = r'.subst ρ
  · exact .mk (.single (.fhcom_quot_refl _ _ _ _ _ _ _ hrrρ)) .refl
      (hbd ρ hrrρ) (ht.res hAv hRv ρ)
  · have hsatρ : CofSat ρ φ := by simpa only [DSub.comp_id] using cofSat_mono ρ DSub.id φ hφ
    have hc : cofEvalId (φ.dsubst ρ) = true := (cofEvalId_dsubst_iff ρ φ).mpr hsatρ
    have hs1 : Steps S ((Tm.fhcom (.quot A R) r r' φ t a).dsubst ρ) ((t.dsubst1 r').dsubst ρ) := by
      simp only [Tm.dsubst, Ty.dsubst, Tm.dsubst1_dsubst]
      exact .single (.fhcom_quot_face _ _ _ _ _ _ _ hrrρ hc)
    exact .mk hs1 .refl (ht.res hAv hRv ρ) (ht.res hAv hRv ρ)

theorem fhcomFill_quot_ok {S : Sig} {d k : Nat} {RA : CubPer d} {RR : RelPer d}
    (hAv : PerValid S RA)
    (hRv : ∀ {m : Nat} {ψ : DSub m d} {a0 a1 : Tm m 0},
      RA.rel ψ a0 a0 → RA.rel ψ a1 a1 → PerValid S (RR.at ψ a0 a1))
    {ψ : DSub k d} {A1 A2 : Ty k 0} {R1 R2 : Ty k 2} {r : Dim k} {φ1 φ2 : Cof k}
    {t1 t2 : Tm (k + 1) 0} {a1 a2 : Tm k 0}
    (hφ : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 ↔ CofSat τ φ2)
    (ht : ∀ {m : Nat} (τ : DSub m k) (s : Dim m), CofSat τ φ1 →
      QuotRel S RA RR (DSub.comp τ ψ) (t1.dsubst (dsubExt τ s)) (t2.dsubst (dsubExt τ s)))
    (ha : QuotRel S RA RR ψ a1 a2)
    (hbd : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
      QuotRel S RA RR (DSub.comp τ ψ) ((t1.dsubst1 r).dsubst τ) (a1.dsubst τ)) :
    QuotRel S RA RR (DSub.comp DSub.shift ψ)
      (fhcomFill (.quot A1 R1) r φ1 t1 a1) (fhcomFill (.quot A2 R2) r φ2 t2 a2) := by
  refine fhcom_quot_ok hAv hRv
    (fun τ => by simp only [Cof.dshift, cofSat_dsubst]; exact hφ (DSub.comp τ DSub.shift))
    (fun τ s hτ => by
      simp only [Cof.dshift, cofSat_dsubst] at hτ
      rw [Tm.dsubst_comp, Tm.dsubst_comp, dsub_dsubExt_comp_wk1, DSub.comp_assoc]
      exact ht (DSub.comp τ DSub.shift) s hτ)
    (ha.res hAv hRv DSub.shift)
    (fun τ hτ => by
      simp only [Cof.dshift, cofSat_dsubst] at hτ
      have h0 : ((t1.dsubst DSub.wk1).dsubst1 r.dshift).dsubst τ =
          (t1.dsubst1 r).dsubst (DSub.comp τ DSub.shift) := by
        simp only [Tm.dsubst1, Tm.dsubst_comp, dsub_single_dshift_wk1, DSub.comp_assoc]
      have h1 : (a1.dshift).dsubst τ = a1.dsubst (DSub.comp τ DSub.shift) := by
        rw [Tm.dshift, Tm.dsubst_comp]
      rw [h0, h1, DSub.comp_assoc]
      exact hbd (DSub.comp τ DSub.shift) hτ)

theorem fhcomFill_quot_dsubst1 {d n : Nat} (A : Ty d n) (R : Ty d (n + 2)) (r s : Dim d)
    (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) :
    (fhcomFill (.quot A R) r φ t a).dsubst1 s = .fhcom (.quot A R) r s φ t a := by
  simp only [fhcomFill, Tm.dsubst1, Tm.dsubst, Ty.dsubst, Ty.dshift, Dim.dshift, Cof.dshift, Tm.dshift,
    Ty.dsubst_comp, Dim.subst_comp, Cof.dsubst_comp, Tm.dsubst_comp, DSub.single_shift,
    dsub_lift_single_wk1, Ty.dsubst_id, Dim.subst_id, Cof.dsubst_id, Tm.dsubst_id]
  rfl

theorem fhcomFill_quot_at_r {S : Sig} {d k : Nat} {RA : CubPer d} {RR : RelPer d}
    (hAv : PerValid S RA)
    (hRv : ∀ {m : Nat} {ψ : DSub m d} {a0 a1 : Tm m 0},
      RA.rel ψ a0 a0 → RA.rel ψ a1 a1 → PerValid S (RR.at ψ a0 a1))
    {ψ : DSub k d} {A : Ty k 0} {R : Ty k 2} {r : Dim k} {φ : Cof k}
    {t : Tm (k + 1) 0} {a : Tm k 0} (ha : QuotRel S RA RR ψ a a) :
    QuotRel S RA RR ψ ((fhcomFill (.quot A R) r φ t a).dsubst1 r) a := by
  rw [fhcomFill_quot_dsubst1]
  exact fhcom_quot_refl_eq hAv hRv rfl ha

theorem fhcomFill_quot_face {S : Sig} {d m k : Nat} {RA : CubPer d} {RR : RelPer d}
    (hAv : PerValid S RA)
    (hRv : ∀ {p : Nat} {ψ : DSub p d} {a0 a1 : Tm p 0},
      RA.rel ψ a0 a0 → RA.rel ψ a1 a1 → PerValid S (RR.at ψ a0 a1))
    {ψ : DSub k d} (τ : DSub m k) {A : Ty k 0} {R : Ty k 2} {r : Dim k} {φ : Cof k}
    {t : Tm (k + 1) 0} {a : Tm k 0}
    (hφτ : CofSat τ φ)
    (ht : QuotRel S RA RR (DSub.comp DSub.shift (DSub.comp τ ψ)) (t.dsubst (DSub.lift τ)) (t.dsubst (DSub.lift τ)))
    (hbd : ∀ {p : Nat} (σ : DSub p k), CofSat σ φ →
      QuotRel S RA RR (DSub.comp σ ψ) ((t.dsubst1 r).dsubst σ) (a.dsubst σ)) :
    QuotRel S RA RR (DSub.comp DSub.shift (DSub.comp τ ψ))
      ((fhcomFill (.quot A R) r φ t a).dsubst (DSub.lift τ)) (t.dsubst (DSub.lift τ)) := by
  have hEq : (fhcomFill (.quot A R) r φ t a).dsubst (DSub.lift τ) =
      .fhcom (.quot (A.dsubst τ).dshift (R.dsubst τ).dshift) (r.subst τ).dshift (.var 0) (φ.dsubst τ).dshift
        ((t.dsubst DSub.wk1).dsubst (DSub.lift (DSub.lift τ))) (a.dsubst τ).dshift := by
    simp only [fhcomFill, Tm.dsubst, Ty.dsubst, Ty.dshift, Ty.dsubst_comp, Dim.dshift, Dim.subst_comp,
      DSub.shift_lift, Cof.dshift, Cof.dsubst_comp, Tm.dshift, Tm.dsubst_comp]
    rfl
  have hT_var0 : ((t.dsubst DSub.wk1).dsubst (DSub.lift (DSub.lift τ))).dsubst1 (.var 0) =
      t.dsubst (DSub.lift τ) := by
    rw [Tm.dsubst1, Tm.dsubst_comp, Tm.dsubst_comp, ← DSub.comp_assoc, dsub_lift_lift_wk1]
    congr 1
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    simp only [DSub.comp, DSub.single, DSub.wk1, DSub.lift, DSub.shift, Fin.cases_succ, Dim.subst]
    cases τ j <;> rfl
  rw [hEq, ← hT_var0]
  refine fhcom_quot_face_eq hAv hRv
    (by
      rw [Cof.dshift, cofSat_dsubst, DSub.id_comp, cofSat_dsubst]
      exact cofSat_mono DSub.shift τ φ hφτ)
    (by rwa [hT_var0])
    (fun {p} ρ hrrρ => ?_)
  rw [hT_var0]
  have hsatρ : CofSat (DSub.comp ρ (DSub.comp DSub.shift τ)) φ := by
    have h1 := cofSat_mono (DSub.comp ρ DSub.shift) τ φ hφτ
    rwa [← DSub.comp_assoc] at h1
  have h0 := hbd (DSub.comp ρ (DSub.comp DSub.shift τ)) hsatρ
  have hρ0 : ρ 0 = r.subst (DSub.comp ρ (DSub.comp DSub.shift τ)) := by
    have h1 : (r.subst τ).dshift.subst ρ = (.var 0 : Dim (m + 1)).subst ρ := hrrρ
    simpa only [Dim.dshift, Dim.subst_comp, Dim.subst_var, DSub.comp_assoc] using h1.symm
  have hL : (a.dsubst τ).dshift.dsubst ρ = a.dsubst (DSub.comp ρ (DSub.comp DSub.shift τ)) := by
    simp only [Tm.dshift, Tm.dsubst_comp, DSub.comp_assoc]
  have hR : (t.dsubst (DSub.lift τ)).dsubst ρ = (t.dsubst1 r).dsubst (DSub.comp ρ (DSub.comp DSub.shift τ)) := by
    simp only [Tm.dsubst1, Tm.dsubst_comp]
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [DSub.comp, DSub.lift, DSub.single, Fin.cases_zero, Dim.subst]
      exact hρ0
    · simp only [DSub.comp, DSub.lift, DSub.single, DSub.shift, Fin.cases_succ, Dim.subst]
  rw [hL, hR, DSub.comp_assoc, DSub.comp_assoc]
  simpa only [DSub.comp_assoc] using h0.sym

/-! ## 3. Coercion in Set Quotients (`coeQuot`) Soundness & Equations -/

theorem coeQuot_refl_eq {S : Sig} {d k : Nat} {RA : CubPer d} {RR : RelPer d}
    (hAv : PerValid S RA)
    (hRv : ∀ {m : Nat} {ψ : DSub m d} {a0 a1 : Tm m 0},
      RA.rel ψ a0 a0 → RA.rel ψ a1 a1 → PerValid S (RR.at ψ a0 a1))
    {σ : DSub (k + 1) d} {A : Ty (k + 1) 0} {R : Ty (k + 1) 2} {r r' : Dim k} {b : Tm k 0}
    (hrr : r = r') (hb : QuotRel S RA RR (DSub.comp (DSub.single r) σ) b b) :
    QuotRel S RA RR (DSub.comp (DSub.single r') σ) (.coeQuot A R r r' b) b := by
  subst hrr
  exact .coh_exp hb fun ρ =>
    .mk (.single (.coeQuot_refl _ _ _ _ _ rfl)) .refl (hb.res hAv hRv ρ) (hb.res hAv hRv ρ)

theorem coeQuot_refl_res {S : Sig} {d k m : Nat} {RA : CubPer d} {RR : RelPer d}
    (hAv : PerValid S RA)
    (hRv : ∀ {p : Nat} {ψ : DSub p d} {a0 a1 : Tm p 0},
      RA.rel ψ a0 a0 → RA.rel ψ a1 a1 → PerValid S (RR.at ψ a0 a1))
    {σ : DSub (k + 1) d} (ρ : DSub m k) {A : Ty (k + 1) 0} {R : Ty (k + 1) 2} {r r' : Dim k} {b : Tm k 0}
    (hrr : r.subst ρ = r'.subst ρ)
    (hb : QuotRel S RA RR (DSub.comp ρ (DSub.comp (DSub.single r') σ)) (b.dsubst ρ) (b.dsubst ρ)) :
    QuotRel S RA RR (DSub.comp ρ (DSub.comp (DSub.single r') σ))
      ((Tm.coeQuot A R r r' b).dsubst ρ) (b.dsubst ρ) := by
  simp only [Tm.dsubst]
  have h0 := coeQuot_refl_eq hAv hRv (σ := DSub.comp (DSub.lift ρ) σ)
    (A := A.dsubst (DSub.lift ρ)) (R := R.dsubst (DSub.lift ρ)) hrr
    (by rw [← dsub_comp_single_lift_eq, dsub_comp_single_lift_eq, hrr, ← dsub_comp_single_lift_eq]; exact hb)
  rwa [← dsub_comp_single_lift_eq] at h0

private theorem coe_of_kan_quot {S : Sig} {l d k : Nat} {A10 A20 : Ty d 0} {RA : CubPer d}
    (hKA0 : KanTy S l A10 A20 RA)
    {σ : DSub (k + 1) d} {A1 A2 : Ty (k + 1) 0}
    (hA1 : SemTyAt S l A1 (A10.dsubst σ) (RA.res σ))
    (hA2 : SemTyAt S l A2 (A20.dsubst σ) (RA.res σ))
    {r r' : Dim k} {a1 a2 : Tm k 0}
    (ha : RA.rel (DSub.comp (DSub.single r) σ) a1 a2) :
    RA.rel (DSub.comp (DSub.single r') σ) (Tm.coe A1 r r' a1) (Tm.coe A2 r r' a2) :=
  hKA0 σ hA1 hA2 r r' .cbot .cbot .abort .abort a1 a2
    (fun _ => Iff.rfl)
    (fun _ hbot => absurd hbot (by simp [CofSat]))
    ha
    (fun _ hbot => absurd hbot (by simp [CofSat]))

private theorem coe_line_ok {S : Sig} {l d k : Nat} {A10 A20 : Ty d 0} {RA : CubPer d}
    (hA0 : SemTyAt S l A10 A20 RA) (hKA0 : KanTy S l A10 A20 RA)
    {σ : DSub (k + 1) d} {A1 A2 : Ty (k + 1) 0}
    (hA1 : SemTyAt S l A1 (A10.dsubst σ) (RA.res σ))
    (hA2 : SemTyAt S l A2 (A20.dsubst σ) (RA.res σ))
    (r : Dim k) {a1 a2 : Tm k 0}
    (ha : RA.rel (DSub.comp (DSub.single r) σ) a1 a2) :
    RA.rel σ (Tm.coe (A1.dsubst DSub.wk1) r.dshift (.var 0) a1.dshift)
             (Tm.coe (A2.dsubst DSub.wk1) r.dshift (.var 0) a2.dshift) := by
  have hAv := semTyAt_valid hA0
  have h1 : SemTyAt S l (A1.dsubst DSub.wk1) (A10.dsubst (DSub.comp DSub.wk1 σ)) (RA.res (DSub.comp DSub.wk1 σ)) := by
    simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst DSub.wk1 hA1
  have h2 : SemTyAt S l (A2.dsubst DSub.wk1) (A20.dsubst (DSub.comp DSub.wk1 σ)) (RA.res (DSub.comp DSub.wk1 σ)) := by
    simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst DSub.wk1 hA2
  have ha' : RA.rel (DSub.comp (DSub.single r.dshift) (DSub.comp DSub.wk1 σ)) a1.dshift a2.dshift := by
    rw [DSub.comp_assoc, dsub_single_dshift_wk1, ← DSub.comp_assoc]
    exact hAv.res DSub.shift ha
  have hRes := coe_of_kan_quot hKA0 h1 h2 (r' := .var 0) ha'
  rwa [DSub.comp_assoc, dsub_single_var0_wk1, DSub.id_comp] at hRes

private theorem coe_line_dsubst1 {k : Nat} (A : Ty (k + 1) 0) (r s : Dim k) (a : Tm k 0) :
    (Tm.coe (A.dsubst DSub.wk1) r.dshift (.var 0) a.dshift).dsubst1 s = Tm.coe A r s a := by
  simp only [Tm.coe, Tm.dsubst1, Tm.dsubst, Ty.dsubst_comp, dsub_lift_single_wk1, Ty.dsubst_id,
    Dim.dshift, Dim.subst_comp, DSub.single_shift, Dim.subst_id, Dim.subst_var, DSub.single,
    Fin.cases_zero, Cof.dsubst, Tm.dshift, Tm.dsubst_comp, Tm.dsubst_id]
  rfl

theorem coeQuot_quotIn_eq {S : Sig} {l d k : Nat} {A10 A20 : Ty d 0} {R10 R20 : Ty d 2}
    {RA : CubPer d} {RR : RelPer d}
    (hA0 : SemTyAt S l A10 A20 RA) (hKA0 : KanTy S l A10 A20 RA)
    (hR0 : ∀ {m : Nat} (ψ : DSub m d) {a01 a02 a11 a12 : Tm m 0},
      RA.rel ψ a01 a02 → RA.rel ψ a11 a12 →
      SemTyAt S l ((R10.dsubst ψ).tsubst2 a01 a11) ((R20.dsubst ψ).tsubst2 a02 a12) (RR.at ψ a01 a11))
    {σ : DSub (k + 1) d} {A : Ty (k + 1) 0} {R : Ty (k + 1) 2}
    (hA : SemTyAt S l A (A10.dsubst σ) (RA.res σ))
    (r r' : Dim k) {a : Tm k 0}
    (ha : RA.rel (DSub.comp (DSub.single r) σ) a a) :
    QuotRel S RA RR (DSub.comp (DSub.single r') σ)
      (.coeQuot A R r r' (.quotIn a)) (.quotIn (Tm.coe A r r' a)) := by
  have hAv := semTyAt_valid hA0
  have hRv : ∀ {m : Nat} {ψ : DSub m d} {a0 a1 : Tm m 0},
      RA.rel ψ a0 a0 → RA.rel ψ a1 a1 → PerValid S (RR.at ψ a0 a1) :=
    fun ha0 ha1 => semTyAt_valid (hR0 _ ha0 ha1)
  have hA2 : SemTyAt S l A (A20.dsubst σ) (RA.res σ) := semTyAt_trans hA (semTyAt_dsubst σ hA0)
  have hCoe : RA.rel (DSub.comp (DSub.single r') σ) (Tm.coe A r r' a) (Tm.coe A r r' a) :=
    coe_of_kan_quot hKA0 hA hA2 ha
  have hRhs : QuotRel S RA RR (DSub.comp (DSub.single r') σ)
      (.quotIn (Tm.coe A r r' a)) (.quotIn (Tm.coe A r r' a)) := .quotIn hCoe
  refine .coh_exp hRhs fun ρ => ?_
  by_cases hrrρ : r.subst ρ = r'.subst ρ
  · have hEqSub : DSub.comp ρ (DSub.comp (DSub.single r) σ) = DSub.comp ρ (DSub.comp (DSub.single r') σ) := by
      rw [dsub_comp_single_lift_eq, dsub_comp_single_lift_eq, hrrρ]
    have haρ : RA.rel (DSub.comp ρ (DSub.comp (DSub.single r') σ)) (a.dsubst ρ) (a.dsubst ρ) := by
      rw [← hEqSub]; exact hAv.res ρ ha
    have hCoeRefl : RA.rel (DSub.comp ρ (DSub.comp (DSub.single r') σ))
        ((Tm.coe A r r' a).dsubst ρ) (a.dsubst ρ) := by
      have h0 := com_refl_eq (hAv.res_valid (DSub.comp (DSub.lift ρ) σ))
        (A := A.dsubst (DSub.lift ρ)) (r := r.subst ρ) (r' := r'.subst ρ)
        (φ := .cbot) (t := .abort) (b := a.dsubst ρ) hrrρ
        (by rw [CubPer.res_rel, ← dsub_comp_single_lift_eq, hEqSub]; exact haρ)
      rw [CubPer.res_rel, ← dsub_comp_single_lift_eq] at h0
      rw [← hEqSub]
      exact h0
    refine .mk (.single (.coeQuot_refl _ _ _ _ _ hrrρ)) .refl ?_ (hRhs.res hAv hRv ρ)
    simpa only [Tm.dsubst] using QuotRel.quotIn (hAv.sym hCoeRefl)
  · have hs1 : Steps S ((Tm.coeQuot A R r r' (.quotIn a)).dsubst ρ)
        ((Tm.quotIn (Tm.coe A r r' a)).dsubst ρ) := by
      simp only [Tm.dsubst, Tm.coe, Cof.dsubst]
      exact .single (.coeQuot_quotIn _ _ _ _ _ hrrρ)
    exact .mk hs1 .refl (hRhs.res hAv hRv ρ) (hRhs.res hAv hRv ρ)

private theorem coeQuotEq_rel_ok {S : Sig} {l d k : Nat} {A10 A20 : Ty d 0} {R10 R20 : Ty d 2}
    {RA : CubPer d} {RR : RelPer d}
    (hA0 : SemTyAt S l A10 A20 RA) (hKA0 : KanTy S l A10 A20 RA)
    (hR0 : ∀ {m : Nat} (ψ : DSub m d) {a01 a02 a11 a12 : Tm m 0},
      RA.rel ψ a01 a02 → RA.rel ψ a11 a12 →
      SemTyAt S l ((R10.dsubst ψ).tsubst2 a01 a11) ((R20.dsubst ψ).tsubst2 a02 a12) (RR.at ψ a01 a11))
    (hKR0 : ∀ {m : Nat} (ψ : DSub m d) {a01 a02 a11 a12 : Tm m 0},
      RA.rel ψ a01 a02 → RA.rel ψ a11 a12 →
      KanTy S l ((R10.dsubst ψ).tsubst2 a01 a11) ((R20.dsubst ψ).tsubst2 a02 a12) (RR.at ψ a01 a11))
    {σ : DSub (k + 1) d} {A1 A2 : Ty (k + 1) 0} {R1 R2 : Ty (k + 1) 2}
    (hA1 : SemTyAt S l A1 (A10.dsubst σ) (RA.res σ))
    (hA2 : SemTyAt S l A2 (A20.dsubst σ) (RA.res σ))
    (hR1 : ∀ {m : Nat} (ψ : DSub m (k + 1)) {a01 a02 a11 a12 : Tm m 0},
      RA.rel (DSub.comp ψ σ) a01 a02 → RA.rel (DSub.comp ψ σ) a11 a12 →
      SemTyAt S l ((R1.dsubst ψ).tsubst2 a01 a11) ((R10.dsubst (DSub.comp ψ σ)).tsubst2 a02 a12)
        (RR.at (DSub.comp ψ σ) a01 a11))
    (hR2 : ∀ {m : Nat} (ψ : DSub m (k + 1)) {a01 a02 a11 a12 : Tm m 0},
      RA.rel (DSub.comp ψ σ) a01 a02 → RA.rel (DSub.comp ψ σ) a11 a12 →
      SemTyAt S l ((R2.dsubst ψ).tsubst2 a01 a11) ((R20.dsubst (DSub.comp ψ σ)).tsubst2 a02 a12)
        (RR.at (DSub.comp ψ σ) a01 a11))
    (r r' : Dim k) {a01 a02 a11 a12 rel1 rel2 : Tm k 0}
    (ha0 : RA.rel (DSub.comp (DSub.single r) σ) a01 a02)
    (ha1 : RA.rel (DSub.comp (DSub.single r) σ) a11 a12)
    (hrel : RR.rel (DSub.comp (DSub.single r) σ) a01 a11 rel1 rel2) :
    RR.rel (DSub.comp (DSub.single r') σ) (Tm.coe A1 r r' a01) (Tm.coe A1 r r' a11)
      (Tm.coe (coeQuotEqRLine A1 R1 r a01 a11) r r' rel1)
      (Tm.coe (coeQuotEqRLine A2 R2 r a02 a12) r r' rel2) := by
  have hAv := semTyAt_valid hA0
  let u01 := Tm.coe (A1.dsubst DSub.wk1) r.dshift (.var 0) a01.dshift
  let u02 := Tm.coe (A2.dsubst DSub.wk1) r.dshift (.var 0) a02.dshift
  let u11 := Tm.coe (A1.dsubst DSub.wk1) r.dshift (.var 0) a11.dshift
  let u12 := Tm.coe (A2.dsubst DSub.wk1) r.dshift (.var 0) a12.dshift
  have hu0 : RA.rel σ u01 u02 := coe_line_ok hA0 hKA0 hA1 hA2 r ha0
  have hu1 : RA.rel σ u11 u12 := coe_line_ok hA0 hKA0 hA1 hA2 r ha1
  have hKLine : KanTy S l ((R10.dsubst σ).tsubst2 u01 u11) ((R20.dsubst σ).tsubst2 u02 u12)
      (RR.at σ u01 u11) := hKR0 σ hu0 hu1
  have hLine1 : SemTyAt S l (coeQuotEqRLine A1 R1 r a01 a11) ((R10.dsubst σ).tsubst2 u01 u11)
      ((RR.at σ u01 u11).res DSub.id) := by
    have h0 := hR1 DSub.id (by rw [DSub.id_comp]; exact hAv.refl_left hu0) (by rw [DSub.id_comp]; exact hAv.refl_left hu1)
    simpa only [coeQuotEqRLine, DSub.id_comp, Ty.dsubst_id, CubPer.res_id] using h0
  have hLine2 : SemTyAt S l (coeQuotEqRLine A2 R2 r a02 a12) ((R20.dsubst σ).tsubst2 u02 u12)
      ((RR.at σ u01 u11).res DSub.id) := by
    have h0 := hR2 DSub.id (by rw [DSub.id_comp]; exact hAv.refl_right hu0) (by rw [DSub.id_comp]; exact hAv.refl_right hu1)
    have hEqR : RR.at σ u02 u12 = RR.at σ u01 u11 :=
      (semTyAt_unique_right (hR0 σ hu0 hu1) (hR0 σ (hAv.refl_right hu0) (hAv.refl_right hu1))).symm
    simpa only [coeQuotEqRLine, DSub.id_comp, Ty.dsubst_id, CubPer.res_id, hEqR] using h0
  have hu0r : RA.rel (DSub.comp (DSub.single r) σ) (u01.dsubst (DSub.single r)) a01 := by
    rw [← Tm.dsubst1, coe_line_dsubst1]
    have h0 := com_refl_eq (hAv.res_valid σ) (A := A1) (r := r) (r' := r) (φ := .cbot) (t := .abort)
      (b := a01) rfl (by simpa only [CubPer.res_rel] using hAv.refl_left ha0)
    simpa only [CubPer.res_rel, Tm.coe] using h0
  have hu1r : RA.rel (DSub.comp (DSub.single r) σ) (u11.dsubst (DSub.single r)) a11 := by
    rw [← Tm.dsubst1, coe_line_dsubst1]
    have h0 := com_refl_eq (hAv.res_valid σ) (A := A1) (r := r) (r' := r) (φ := .cbot) (t := .abort)
      (b := a11) rfl (by simpa only [CubPer.res_rel] using hAv.refl_left ha1)
    simpa only [CubPer.res_rel, Tm.coe] using h0
  have hEqRR_r : RR.at (DSub.comp (DSub.single r) σ) (u01.dsubst (DSub.single r)) (u11.dsubst (DSub.single r)) =
      RR.at (DSub.comp (DSub.single r) σ) a01 a11 :=
    semTyAt_unique_right (hR0 _ hu0r hu1r) (hR0 _ (hAv.refl_left ha0) (hAv.refl_left ha1))
  have hrel' : (RR.at σ u01 u11).rel (DSub.comp (DSub.single r) DSub.id) rel1 rel2 := by
    rw [DSub.comp_id, RelPer.at_rel]
    have h1 : (RR.at (DSub.comp (DSub.single r) σ) (u01.dsubst (DSub.single r)) (u11.dsubst (DSub.single r))).rel
        DSub.id rel1 rel2 := by
      rw [hEqRR_r, RelPer.at_rel, DSub.id_comp, Tm.dsubst_id, Tm.dsubst_id]
      exact hrel
    simpa only [RelPer.at_rel, DSub.id_comp, Tm.dsubst_id] using h1
  have hRes := coe_of_kan_quot hKLine (σ := DSub.id) (r' := r')
    (by simpa only [Ty.dsubst_id] using hLine1)
    (by simpa only [Ty.dsubst_id] using hLine2)
    hrel'
  rw [DSub.comp_id, RelPer.at_rel] at hRes
  have hu0r' : u01.dsubst (DSub.single r') = Tm.coe A1 r r' a01 := by
    rw [← Tm.dsubst1, coe_line_dsubst1]
  have hu1r' : u11.dsubst (DSub.single r') = Tm.coe A1 r r' a11 := by
    rw [← Tm.dsubst1, coe_line_dsubst1]
  rwa [hu0r', hu1r'] at hRes

theorem coeQuot_quotEq_eq {S : Sig} {l d k : Nat} {A10 A20 : Ty d 0} {R10 R20 : Ty d 2}
    {RA : CubPer d} {RR : RelPer d}
    (hA0 : SemTyAt S l A10 A20 RA) (hKA0 : KanTy S l A10 A20 RA)
    (hR0 : ∀ {m : Nat} (ψ : DSub m d) {a01 a02 a11 a12 : Tm m 0},
      RA.rel ψ a01 a02 → RA.rel ψ a11 a12 →
      SemTyAt S l ((R10.dsubst ψ).tsubst2 a01 a11) ((R20.dsubst ψ).tsubst2 a02 a12) (RR.at ψ a01 a11))
    (hKR0 : ∀ {m : Nat} (ψ : DSub m d) {a01 a02 a11 a12 : Tm m 0},
      RA.rel ψ a01 a02 → RA.rel ψ a11 a12 →
      KanTy S l ((R10.dsubst ψ).tsubst2 a01 a11) ((R20.dsubst ψ).tsubst2 a02 a12) (RR.at ψ a01 a11))
    {σ : DSub (k + 1) d} {A : Ty (k + 1) 0} {R : Ty (k + 1) 2}
    (hA : SemTyAt S l A (A10.dsubst σ) (RA.res σ))
    (hR : ∀ {m : Nat} (ψ : DSub m (k + 1)) {a01 a02 a11 a12 : Tm m 0},
      RA.rel (DSub.comp ψ σ) a01 a02 → RA.rel (DSub.comp ψ σ) a11 a12 →
      SemTyAt S l ((R.dsubst ψ).tsubst2 a01 a11) ((R10.dsubst (DSub.comp ψ σ)).tsubst2 a02 a12)
        (RR.at (DSub.comp ψ σ) a01 a11))
    (r r' s : Dim k) {a0 a1 rel : Tm k 0}
    (ha0 : RA.rel (DSub.comp (DSub.single r) σ) a0 a0)
    (ha1 : RA.rel (DSub.comp (DSub.single r) σ) a1 a1)
    (hrel : RR.rel (DSub.comp (DSub.single r) σ) a0 a1 rel rel) :
    QuotRel S RA RR (DSub.comp (DSub.single r') σ)
      (.coeQuot A R r r' (.quotEq a0 a1 rel s))
      (coeQuotEqReduct A R r r' a0 a1 rel s) := by
  have hAv := semTyAt_valid hA0
  have hRv : ∀ {m : Nat} {ψ : DSub m d} {x y : Tm m 0},
      RA.rel ψ x x → RA.rel ψ y y → PerValid S (RR.at ψ x y) :=
    fun hx hy => semTyAt_valid (hR0 _ hx hy)
  have hA2 : SemTyAt S l A (A20.dsubst σ) (RA.res σ) := semTyAt_trans hA (semTyAt_dsubst σ hA0)
  have hR2 : ∀ {m : Nat} (ψ : DSub m (k + 1)) {a01 a02 a11 a12 : Tm m 0},
      RA.rel (DSub.comp ψ σ) a01 a02 → RA.rel (DSub.comp ψ σ) a11 a12 →
      SemTyAt S l ((R.dsubst ψ).tsubst2 a01 a11) ((R20.dsubst (DSub.comp ψ σ)).tsubst2 a02 a12)
        (RR.at (DSub.comp ψ σ) a01 a11) := fun {_} ψ {_ _ _ _} ha0' ha1' =>
    semTyAt_trans (hR ψ (hAv.refl_left ha0') (hAv.refl_left ha1')) (hR0 _ ha0' ha1')
  have hc0 : RA.rel (DSub.comp (DSub.single r') σ) (Tm.coe A r r' a0) (Tm.coe A r r' a0) :=
    coe_of_kan_quot hKA0 hA hA2 ha0
  have hc1 : RA.rel (DSub.comp (DSub.single r') σ) (Tm.coe A r r' a1) (Tm.coe A r r' a1) :=
    coe_of_kan_quot hKA0 hA hA2 ha1
  have hcr : RR.rel (DSub.comp (DSub.single r') σ) (Tm.coe A r r' a0) (Tm.coe A r r' a1)
      (Tm.coe (coeQuotEqRLine A R r a0 a1) r r' rel) (Tm.coe (coeQuotEqRLine A R r a0 a1) r r' rel) :=
    coeQuotEq_rel_ok hA0 hKA0 hR0 hKR0 hA hA2 hR hR2 r r' ha0 ha1 hrel
  have hRhs : QuotRel S RA RR (DSub.comp (DSub.single r') σ)
      (coeQuotEqReduct A R r r' a0 a1 rel s) (coeQuotEqReduct A R r r' a0 a1 rel s) :=
    quotEq_ok hAv hRv s hc0 hc1 hcr
  refine .coh_exp hRhs fun ρ => ?_
  by_cases hrrρ : r.subst ρ = r'.subst ρ
  · have hEqSub : DSub.comp ρ (DSub.comp (DSub.single r) σ) = DSub.comp ρ (DSub.comp (DSub.single r') σ) := by
      rw [dsub_comp_single_lift_eq, dsub_comp_single_lift_eq, hrrρ]
    have ha0ρ : RA.rel (DSub.comp ρ (DSub.comp (DSub.single r') σ)) (a0.dsubst ρ) (a0.dsubst ρ) := by
      rw [← hEqSub]; exact hAv.res ρ ha0
    have ha1ρ : RA.rel (DSub.comp ρ (DSub.comp (DSub.single r') σ)) (a1.dsubst ρ) (a1.dsubst ρ) := by
      rw [← hEqSub]; exact hAv.res ρ ha1
    have hrelρ : RR.rel (DSub.comp ρ (DSub.comp (DSub.single r') σ)) (a0.dsubst ρ) (a1.dsubst ρ)
        (rel.dsubst ρ) (rel.dsubst ρ) := by
      rw [← hEqSub]
      have hrelAt : (RR.at (DSub.comp (DSub.single r) σ) a0 a1).rel DSub.id rel rel := by
        simpa only [RelPer.at_rel, DSub.id_comp, Tm.dsubst_id] using hrel
      have h0 := (hRv ha0 ha1).res ρ hrelAt
      simpa only [RelPer.at_rel, DSub.comp_id] using h0
    have hCoe0 : RA.rel (DSub.comp ρ (DSub.comp (DSub.single r') σ)) ((Tm.coe A r r' a0).dsubst ρ) (a0.dsubst ρ) := by
      have h0 := com_refl_eq (hAv.res_valid (DSub.comp (DSub.lift ρ) σ))
        (A := A.dsubst (DSub.lift ρ)) (r := r.subst ρ) (r' := r'.subst ρ)
        (φ := .cbot) (t := .abort) (b := a0.dsubst ρ) hrrρ
        (by rw [CubPer.res_rel, ← dsub_comp_single_lift_eq, hEqSub]; exact ha0ρ)
      rw [CubPer.res_rel, ← dsub_comp_single_lift_eq] at h0
      rwa [← hEqSub]
    have hCoe1 : RA.rel (DSub.comp ρ (DSub.comp (DSub.single r') σ)) ((Tm.coe A r r' a1).dsubst ρ) (a1.dsubst ρ) := by
      have h0 := com_refl_eq (hAv.res_valid (DSub.comp (DSub.lift ρ) σ))
        (A := A.dsubst (DSub.lift ρ)) (r := r.subst ρ) (r' := r'.subst ρ)
        (φ := .cbot) (t := .abort) (b := a1.dsubst ρ) hrrρ
        (by rw [CubPer.res_rel, ← dsub_comp_single_lift_eq, hEqSub]; exact ha1ρ)
      rw [CubPer.res_rel, ← dsub_comp_single_lift_eq] at h0
      rwa [← hEqSub]
    have hCoeRel : RR.rel (DSub.comp ρ (DSub.comp (DSub.single r') σ))
        (a0.dsubst ρ) (a1.dsubst ρ) (rel.dsubst ρ)
        ((Tm.coe (coeQuotEqRLine A R r a0 a1) r r' rel).dsubst ρ) := by
      have hLineV : PerValid S (RR.at (DSub.comp (DSub.lift ρ) σ)
          ((Tm.coe (A.dsubst DSub.wk1) r.dshift (.var 0) a0.dshift).dsubst (DSub.lift ρ))
          ((Tm.coe (A.dsubst DSub.wk1) r.dshift (.var 0) a1.dshift).dsubst (DSub.lift ρ))) := by
        have hu0 := hAv.res (DSub.lift ρ) (coe_line_ok hA0 hKA0 hA hA2 r ha0)
        have hu1 := hAv.res (DSub.lift ρ) (coe_line_ok hA0 hKA0 hA hA2 r ha1)
        exact hRv hu0 hu1
      have hSub0 : ((Tm.coe (A.dsubst DSub.wk1) r.dshift (.var 0) a0.dshift).dsubst (DSub.lift ρ)).dsubst (DSub.single (r'.subst ρ)) =
          (Tm.coe A r r' a0).dsubst ρ := by
        rw [← Tm.dsubst1, ← Tm.dsubst1_dsubst, coe_line_dsubst1]
      have hSub1 : ((Tm.coe (A.dsubst DSub.wk1) r.dshift (.var 0) a1.dshift).dsubst (DSub.lift ρ)).dsubst (DSub.single (r'.subst ρ)) =
          (Tm.coe A r r' a1).dsubst ρ := by
        rw [← Tm.dsubst1, ← Tm.dsubst1_dsubst, coe_line_dsubst1]
      have hEqAt : RR.at (DSub.comp ρ (DSub.comp (DSub.single r') σ))
          (((Tm.coe (A.dsubst DSub.wk1) r.dshift (.var 0) a0.dshift).dsubst (DSub.lift ρ)).dsubst (DSub.single (r'.subst ρ)))
          (((Tm.coe (A.dsubst DSub.wk1) r.dshift (.var 0) a1.dshift).dsubst (DSub.lift ρ)).dsubst (DSub.single (r'.subst ρ))) =
          RR.at (DSub.comp ρ (DSub.comp (DSub.single r') σ)) (a0.dsubst ρ) (a1.dsubst ρ) := by
        rw [hSub0, hSub1]
        exact semTyAt_unique_right (hR0 _ hCoe0 hCoe1) (hR0 _ ha0ρ ha1ρ)
      have hReflR := com_refl_eq hLineV
        (A := (coeQuotEqRLine A R r a0 a1).dsubst (DSub.lift ρ))
        (r := r.subst ρ) (r' := r'.subst ρ) (φ := .cbot) (t := .abort) (b := rel.dsubst ρ) hrrρ
        (by
          rw [RelPer.at_rel, ← dsub_comp_single_lift_eq, hEqSub, hrrρ]
          have h1 : (RR.at (DSub.comp ρ (DSub.comp (DSub.single r') σ)) (a0.dsubst ρ) (a1.dsubst ρ)).rel
              DSub.id (rel.dsubst ρ) (rel.dsubst ρ) := by
            simpa only [RelPer.at_rel, DSub.id_comp, Tm.dsubst_id] using hrelρ
          rw [← hEqAt, RelPer.at_rel, DSub.id_comp, Tm.dsubst_id, Tm.dsubst_id] at h1
          exact h1)
      rw [RelPer.at_rel, ← dsub_comp_single_lift_eq, hEqSub, hrrρ] at hReflR
      have h2 : (RR.at (DSub.comp ρ (DSub.comp (DSub.single r') σ)) (a0.dsubst ρ) (a1.dsubst ρ)).rel
          DSub.id ((Tm.coe (coeQuotEqRLine A R r a0 a1) r r' rel).dsubst ρ) (rel.dsubst ρ) := by
        rw [← hEqAt, RelPer.at_rel, DSub.id_comp, Tm.dsubst_id, Tm.dsubst_id]
        simpa only [Tm.coe, Tm.dsubst, Cof.dsubst, Cof.cbot, Dim.subst_zero, Dim.subst_one, hrrρ] using hReflR
      have h3 := (hRv ha0ρ ha1ρ).sym h2
      simpa only [RelPer.at_rel, DSub.id_comp, Tm.dsubst_id] using h3
    refine .mk (.single (.coeQuot_refl _ _ _ _ _ hrrρ)) .refl ?_ (hRhs.res hAv hRv ρ)
    have hRhsSub : (coeQuotEqReduct A R r r' a0 a1 rel s).dsubst ρ =
        .quotEq ((Tm.coe A r r' a0).dsubst ρ) ((Tm.coe A r r' a1).dsubst ρ)
          ((Tm.coe (coeQuotEqRLine A R r a0 a1) r r' rel).dsubst ρ) (s.subst ρ) := rfl
    rw [hRhsSub]
    exact quotEq_ok hAv hRv (s.subst ρ) (hAv.sym hCoe0) (hAv.sym hCoe1) hCoeRel
  · cases hs : s.subst ρ with
    | zero =>
      have hs1 : Steps S ((Tm.coeQuot A R r r' (.quotEq a0 a1 rel s)).dsubst ρ)
          ((Tm.coeQuot A R r r' (.quotIn a0)).dsubst ρ) := by
        simp only [Tm.dsubst, hs]
        exact .single (.coeQuot_step hrrρ (.quotEq_zero _ _ _))
      have hIn := (coeQuot_quotIn_eq hA0 hKA0 hR0 (R := R) hA r r' ha0).res hAv hRv ρ
      have hEq0 : QuotRel S RA RR (DSub.comp ρ (DSub.comp (DSub.single r') σ))
          ((Tm.quotIn (Tm.coe A r r' a0)).dsubst ρ)
          ((coeQuotEqReduct A R r r' a0 a1 rel s).dsubst ρ) := by
        have hRhsSub : (coeQuotEqReduct A R r r' a0 a1 rel s).dsubst ρ =
            .quotEq ((Tm.coe A r r' a0).dsubst ρ) ((Tm.coe A r r' a1).dsubst ρ)
              ((Tm.coe (coeQuotEqRLine A R r a0 a1) r r' rel).dsubst ρ) .zero := by
          simp only [coeQuotEqReduct, Tm.dsubst, hs]
        rw [hRhsSub]
        exact (quotEq_zero_eq hAv hRv (hAv.res ρ hc0)).sym
      exact .mk hs1 .refl (hIn.trans hEq0) (hRhs.res hAv hRv ρ)
    | one =>
      have hs1 : Steps S ((Tm.coeQuot A R r r' (.quotEq a0 a1 rel s)).dsubst ρ)
          ((Tm.coeQuot A R r r' (.quotIn a1)).dsubst ρ) := by
        simp only [Tm.dsubst, hs]
        exact .single (.coeQuot_step hrrρ (.quotEq_one _ _ _))
      have hIn := (coeQuot_quotIn_eq hA0 hKA0 hR0 (R := R) hA r r' ha1).res hAv hRv ρ
      have hEq1 : QuotRel S RA RR (DSub.comp ρ (DSub.comp (DSub.single r') σ))
          ((Tm.quotIn (Tm.coe A r r' a1)).dsubst ρ)
          ((coeQuotEqReduct A R r r' a0 a1 rel s).dsubst ρ) := by
        have hRhsSub : (coeQuotEqReduct A R r r' a0 a1 rel s).dsubst ρ =
            .quotEq ((Tm.coe A r r' a0).dsubst ρ) ((Tm.coe A r r' a1).dsubst ρ)
              ((Tm.coe (coeQuotEqRLine A R r a0 a1) r r' rel).dsubst ρ) .one := by
          simp only [coeQuotEqReduct, Tm.dsubst, hs]
        rw [hRhsSub]
        exact (quotEq_one_eq hAv hRv (hAv.res ρ hc1)).sym
      exact .mk hs1 .refl (hIn.trans hEq1) (hRhs.res hAv hRv ρ)
    | var j =>
      have hs1 : Steps S ((Tm.coeQuot A R r r' (.quotEq a0 a1 rel s)).dsubst ρ)
          ((coeQuotEqReduct A R r r' a0 a1 rel s).dsubst ρ) := by
        rw [coeQuotEqReduct_dsubst]
        simp only [Tm.dsubst, hs]
        exact .single (.coeQuot_quotEq _ _ _ _ _ _ _ j hrrρ)
      exact .mk hs1 .refl (hRhs.res hAv hRv ρ) (hRhs.res hAv hRv ρ)

private theorem coeQuot_papp_dsubst_dsubst1 {m k : Nat} (A : Ty (k + 1) 0) (R : Ty (k + 1) 2)
    (t0 t1 : Dim k) (p : Tm k 0) (τ : DSub m k) (u : Dim m) :
    ((Tm.coeQuot (A.dsubst DSub.wk1) (R.dsubst DSub.wk1) t0.dshift t1.dshift
      (.papp p.dshift (.var 0))).dsubst (DSub.lift τ)).dsubst1 u =
    .coeQuot (A.dsubst (DSub.lift τ)) (R.dsubst (DSub.lift τ)) (t0.subst τ) (t1.subst τ)
      (.papp (p.dsubst τ) u) := by
  simp only [Tm.dsubst1, Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, dsub_lift_lift_wk1, dsub_lift_single_comp_wk1,
    Dim.dshift, Dim.subst_comp, DSub.shift_lift, dsub_single_comp_shift_comp,
    Tm.dshift, Tm.dsubst_comp, Dim.subst_var, DSub.lift, DSub.single, Fin.cases_zero]

/-- Helper for pushing `coeQuot` through `quotTrunc` on one side once coerced endpoints and paths
    are already known valid. Shared by `coeQuot_ok` and `coeQuot_quotTrunc_eq`. -/
private theorem coeQuot_quotTrunc_step_left {S : Sig} {d k : Nat} {RA : CubPer d} {RR : RelPer d}
    (hAv : PerValid S RA)
    (hRv : ∀ {m : Nat} {ψ : DSub m d} {a0 a1 : Tm m 0},
      RA.rel ψ a0 a0 → RA.rel ψ a1 a1 → PerValid S (RR.at ψ a0 a1))
    {σ : DSub (k + 1) d} {A : Ty (k + 1) 0} {R : Ty (k + 1) 2}
    (t0 t1 r s : Dim k) {x y p q : Tm k 0}
    (hx : QuotRel S RA RR (DSub.comp (DSub.single t0) σ) x x)
    (hy : QuotRel S RA RR (DSub.comp (DSub.single t0) σ) y y)
    (hp : ∀ {m : Nat} (τ : DSub m k) (u : Dim m),
      QuotRel S RA RR (DSub.comp τ (DSub.comp (DSub.single t0) σ)) (.papp (p.dsubst τ) u) (.papp (p.dsubst τ) u))
    (hp0 : ∀ {m : Nat} (τ : DSub m k),
      QuotRel S RA RR (DSub.comp τ (DSub.comp (DSub.single t0) σ)) (.papp (p.dsubst τ) .zero) (x.dsubst τ))
    (hp1 : ∀ {m : Nat} (τ : DSub m k),
      QuotRel S RA RR (DSub.comp τ (DSub.comp (DSub.single t0) σ)) (.papp (p.dsubst τ) .one) (y.dsubst τ))
    (hq : ∀ {m : Nat} (τ : DSub m k) (u : Dim m),
      QuotRel S RA RR (DSub.comp τ (DSub.comp (DSub.single t0) σ)) (.papp (q.dsubst τ) u) (.papp (q.dsubst τ) u))
    (hq0 : ∀ {m : Nat} (τ : DSub m k),
      QuotRel S RA RR (DSub.comp τ (DSub.comp (DSub.single t0) σ)) (.papp (q.dsubst τ) .zero) (x.dsubst τ))
    (hq1 : ∀ {m : Nat} (τ : DSub m k),
      QuotRel S RA RR (DSub.comp τ (DSub.comp (DSub.single t0) σ)) (.papp (q.dsubst τ) .one) (y.dsubst τ))
    (hcx : QuotRel S RA RR (DSub.comp (DSub.single t1) σ) (.coeQuot A R t0 t1 x) (.coeQuot A R t0 t1 x))
    (hcy : QuotRel S RA RR (DSub.comp (DSub.single t1) σ) (.coeQuot A R t0 t1 y) (.coeQuot A R t0 t1 y))
    (hcp : ∀ {m : Nat} (τ : DSub m k) (u : Dim m),
      QuotRel S RA RR (DSub.comp τ (DSub.comp (DSub.single t1) σ))
        (.coeQuot (A.dsubst (DSub.lift τ)) (R.dsubst (DSub.lift τ)) (t0.subst τ) (t1.subst τ) (.papp (p.dsubst τ) u))
        (.coeQuot (A.dsubst (DSub.lift τ)) (R.dsubst (DSub.lift τ)) (t0.subst τ) (t1.subst τ) (.papp (p.dsubst τ) u)))
    (hcp0 : ∀ {m : Nat} (τ : DSub m k),
      QuotRel S RA RR (DSub.comp τ (DSub.comp (DSub.single t1) σ))
        (.coeQuot (A.dsubst (DSub.lift τ)) (R.dsubst (DSub.lift τ)) (t0.subst τ) (t1.subst τ) (.papp (p.dsubst τ) .zero))
        ((Tm.coeQuot A R t0 t1 x).dsubst τ))
    (hcp1 : ∀ {m : Nat} (τ : DSub m k),
      QuotRel S RA RR (DSub.comp τ (DSub.comp (DSub.single t1) σ))
        (.coeQuot (A.dsubst (DSub.lift τ)) (R.dsubst (DSub.lift τ)) (t0.subst τ) (t1.subst τ) (.papp (p.dsubst τ) .one))
        ((Tm.coeQuot A R t0 t1 y).dsubst τ))
    (hcq : ∀ {m : Nat} (τ : DSub m k) (u : Dim m),
      QuotRel S RA RR (DSub.comp τ (DSub.comp (DSub.single t1) σ))
        (.coeQuot (A.dsubst (DSub.lift τ)) (R.dsubst (DSub.lift τ)) (t0.subst τ) (t1.subst τ) (.papp (q.dsubst τ) u))
        (.coeQuot (A.dsubst (DSub.lift τ)) (R.dsubst (DSub.lift τ)) (t0.subst τ) (t1.subst τ) (.papp (q.dsubst τ) u)))
    (hcq0 : ∀ {m : Nat} (τ : DSub m k),
      QuotRel S RA RR (DSub.comp τ (DSub.comp (DSub.single t1) σ))
        (.coeQuot (A.dsubst (DSub.lift τ)) (R.dsubst (DSub.lift τ)) (t0.subst τ) (t1.subst τ) (.papp (q.dsubst τ) .zero))
        ((Tm.coeQuot A R t0 t1 x).dsubst τ))
    (hcq1 : ∀ {m : Nat} (τ : DSub m k),
      QuotRel S RA RR (DSub.comp τ (DSub.comp (DSub.single t1) σ))
        (.coeQuot (A.dsubst (DSub.lift τ)) (R.dsubst (DSub.lift τ)) (t0.subst τ) (t1.subst τ) (.papp (q.dsubst τ) .one))
        ((Tm.coeQuot A R t0 t1 y).dsubst τ)) :
    QuotRel S RA RR (DSub.comp (DSub.single t1) σ)
      (.coeQuot A R t0 t1 (.quotTrunc x y p q r s))
      (coeQuotTruncReduct A R t0 t1 x y p q r s) := by
  have hQv : PerValid S (QuotPer S RA RR) := perValid_quot hAv hRv
  let p' : Tm k 0 := .plam (.coeQuot (A.dsubst DSub.wk1) (R.dsubst DSub.wk1) t0.dshift t1.dshift (.papp p.dshift (.var 0)))
  let q' : Tm k 0 := .plam (.coeQuot (A.dsubst DSub.wk1) (R.dsubst DSub.wk1) t0.dshift t1.dshift (.papp q.dshift (.var 0)))
  have hp'Beta : ∀ {m : Nat} (τ : DSub m k) (u : Dim m),
      QuotRel S RA RR (DSub.comp τ (DSub.comp (DSub.single t1) σ))
        (.papp (p'.dsubst τ) u)
        (.coeQuot (A.dsubst (DSub.lift τ)) (R.dsubst (DSub.lift τ)) (t0.subst τ) (t1.subst τ) (.papp (p.dsubst τ) u)) := by
    intro m τ u
    have h0 := papp_plam_eq hQv (ψ := DSub.comp τ (DSub.comp (DSub.single t1) σ))
      (t := (Tm.coeQuot (A.dsubst DSub.wk1) (R.dsubst DSub.wk1) t0.dshift t1.dshift (.papp p.dshift (.var 0))).dsubst (DSub.lift τ))
      (r := u) (by rw [coeQuot_papp_dsubst_dsubst1]; exact hcp τ u)
    rw [coeQuot_papp_dsubst_dsubst1] at h0
    exact h0
  have hq'Beta : ∀ {m : Nat} (τ : DSub m k) (u : Dim m),
      QuotRel S RA RR (DSub.comp τ (DSub.comp (DSub.single t1) σ))
        (.papp (q'.dsubst τ) u)
        (.coeQuot (A.dsubst (DSub.lift τ)) (R.dsubst (DSub.lift τ)) (t0.subst τ) (t1.subst τ) (.papp (q.dsubst τ) u)) := by
    intro m τ u
    have h0 := papp_plam_eq hQv (ψ := DSub.comp τ (DSub.comp (DSub.single t1) σ))
      (t := (Tm.coeQuot (A.dsubst DSub.wk1) (R.dsubst DSub.wk1) t0.dshift t1.dshift (.papp q.dshift (.var 0))).dsubst (DSub.lift τ))
      (r := u) (by rw [coeQuot_papp_dsubst_dsubst1]; exact hcq τ u)
    rw [coeQuot_papp_dsubst_dsubst1] at h0
    exact h0
  have hRhs : QuotRel S RA RR (DSub.comp (DSub.single t1) σ)
      (coeQuotTruncReduct A R t0 t1 x y p q r s) (coeQuotTruncReduct A R t0 t1 x y p q r s) :=
    quotTrunc_ok hAv hRv r s hcx hcy
      (fun τ u => (hp'Beta τ u).refl_left)
      (fun τ => (hp'Beta τ .zero).trans (hcp0 τ))
      (fun τ => (hp'Beta τ .one).trans (hcp1 τ))
      (fun τ => (hp'Beta τ .zero).trans (hcp0 τ))
      (fun τ => (hp'Beta τ .one).trans (hcp1 τ))
      (fun τ u => (hq'Beta τ u).refl_left)
      (fun τ => (hq'Beta τ .zero).trans (hcq0 τ))
      (fun τ => (hq'Beta τ .one).trans (hcq1 τ))
      (fun τ => (hq'Beta τ .zero).trans (hcq0 τ))
      (fun τ => (hq'Beta τ .one).trans (hcq1 τ))
  refine .coh_exp hRhs fun ρ => ?_
  by_cases hrrρ : t0.subst ρ = t1.subst ρ
  · have hEqSub : DSub.comp ρ (DSub.comp (DSub.single t0) σ) = DSub.comp ρ (DSub.comp (DSub.single t1) σ) := by
      rw [dsub_comp_single_lift_eq, dsub_comp_single_lift_eq, hrrρ]
    have hxρ : QuotRel S RA RR (DSub.comp ρ (DSub.comp (DSub.single t1) σ)) (x.dsubst ρ) (x.dsubst ρ) := by
      rw [← hEqSub]; exact hx.res hAv hRv ρ
    have hyρ : QuotRel S RA RR (DSub.comp ρ (DSub.comp (DSub.single t1) σ)) (y.dsubst ρ) (y.dsubst ρ) := by
      rw [← hEqSub]; exact hy.res hAv hRv ρ
    have hReflX := coeQuot_refl_res hAv hRv ρ (A := A) (R := R) hrrρ hxρ
    have hReflY := coeQuot_refl_res hAv hRv ρ (A := A) (R := R) hrrρ hyρ
    have hBase : QuotRel S RA RR (DSub.comp ρ (DSub.comp (DSub.single t1) σ))
        ((Tm.quotTrunc x y p q r s).dsubst ρ) ((coeQuotTruncReduct A R t0 t1 x y p q r s).dsubst ρ) := by
      have hRhsSub : (coeQuotTruncReduct A R t0 t1 x y p q r s).dsubst ρ =
          .quotTrunc ((Tm.coeQuot A R t0 t1 x).dsubst ρ) ((Tm.coeQuot A R t0 t1 y).dsubst ρ)
            (p'.dsubst ρ) (q'.dsubst ρ) (r.subst ρ) (s.subst ρ) := rfl
      rw [hRhsSub]
      refine quotTrunc_ok hAv hRv (r.subst ρ) (s.subst ρ) hReflX.sym hReflY.sym
        (fun τ u => by
          have hSub : DSub.comp τ (DSub.comp ρ (DSub.comp (DSub.single t0) σ)) =
              DSub.comp τ (DSub.comp ρ (DSub.comp (DSub.single t1) σ)) := by rw [hEqSub]
          have hrr' : t0.subst (DSub.comp τ ρ) = t1.subst (DSub.comp τ ρ) := by
            rw [← Dim.subst_comp, ← Dim.subst_comp, hrrρ]
          have hpτ := hp (DSub.comp τ ρ) u
          rw [← DSub.comp_assoc, hSub] at hpτ
          have hReflP := coeQuot_refl_eq hAv hRv (σ := DSub.comp (DSub.lift (DSub.comp τ ρ)) σ)
            (A := A.dsubst (DSub.lift (DSub.comp τ ρ))) (R := R.dsubst (DSub.lift (DSub.comp τ ρ))) hrr'
            (by rw [← dsub_comp_single_lift_eq, ← DSub.comp_assoc, hSub]; exact hpτ)
          rw [← dsub_comp_single_lift_eq, ← DSub.comp_assoc] at hReflP
          have hB := hp'Beta (DSub.comp τ ρ) u
          rw [← DSub.comp_assoc] at hB
          rw [Tm.dsubst_comp, Tm.dsubst_comp]
          exact hReflP.sym.trans hB.sym)
        (fun τ => by
          have h0 := hp0 (DSub.comp τ ρ)
          rw [← DSub.comp_assoc, hEqSub, ← Tm.dsubst_comp, ← Tm.dsubst_comp] at h0
          exact h0)
        (fun τ => by
          have h0 := hp1 (DSub.comp τ ρ)
          rw [← DSub.comp_assoc, hEqSub, ← Tm.dsubst_comp, ← Tm.dsubst_comp] at h0
          exact h0)
        (fun τ => by
          have h0 := (hp'Beta (DSub.comp τ ρ) .zero).trans (hcp0 (DSub.comp τ ρ))
          simpa only [Tm.dsubst_comp, DSub.comp_assoc] using h0)
        (fun τ => by
          have h0 := (hp'Beta (DSub.comp τ ρ) .one).trans (hcp1 (DSub.comp τ ρ))
          simpa only [Tm.dsubst_comp, DSub.comp_assoc] using h0)
        (fun τ u => by
          have hSub : DSub.comp τ (DSub.comp ρ (DSub.comp (DSub.single t0) σ)) =
              DSub.comp τ (DSub.comp ρ (DSub.comp (DSub.single t1) σ)) := by rw [hEqSub]
          have hrr' : t0.subst (DSub.comp τ ρ) = t1.subst (DSub.comp τ ρ) := by
            rw [← Dim.subst_comp, ← Dim.subst_comp, hrrρ]
          have hqτ := hq (DSub.comp τ ρ) u
          rw [← DSub.comp_assoc, hSub] at hqτ
          have hReflQ := coeQuot_refl_eq hAv hRv (σ := DSub.comp (DSub.lift (DSub.comp τ ρ)) σ)
            (A := A.dsubst (DSub.lift (DSub.comp τ ρ))) (R := R.dsubst (DSub.lift (DSub.comp τ ρ))) hrr'
            (by rw [← dsub_comp_single_lift_eq, ← DSub.comp_assoc, hSub]; exact hqτ)
          rw [← dsub_comp_single_lift_eq, ← DSub.comp_assoc] at hReflQ
          have hB := hq'Beta (DSub.comp τ ρ) u
          rw [← DSub.comp_assoc] at hB
          rw [Tm.dsubst_comp, Tm.dsubst_comp]
          exact hReflQ.sym.trans hB.sym)
        (fun τ => by
          have h0 := hq0 (DSub.comp τ ρ)
          rw [← DSub.comp_assoc, hEqSub, ← Tm.dsubst_comp, ← Tm.dsubst_comp] at h0
          exact h0)
        (fun τ => by
          have h0 := hq1 (DSub.comp τ ρ)
          rw [← DSub.comp_assoc, hEqSub, ← Tm.dsubst_comp, ← Tm.dsubst_comp] at h0
          exact h0)
        (fun τ => by
          have h0 := (hq'Beta (DSub.comp τ ρ) .zero).trans (hcq0 (DSub.comp τ ρ))
          simpa only [Tm.dsubst_comp, DSub.comp_assoc] using h0)
        (fun τ => by
          have h0 := (hq'Beta (DSub.comp τ ρ) .one).trans (hcq1 (DSub.comp τ ρ))
          simpa only [Tm.dsubst_comp, DSub.comp_assoc] using h0)
    exact .mk (.single (.coeQuot_refl _ _ _ _ _ hrrρ)) .refl hBase (hRhs.res hAv hRv ρ)
  · cases hr : r.subst ρ with
    | zero =>
      have hs1 : Steps S ((Tm.coeQuot A R t0 t1 (.quotTrunc x y p q r s)).dsubst ρ)
          (.coeQuot (A.dsubst (DSub.lift ρ)) (R.dsubst (DSub.lift ρ)) (t0.subst ρ) (t1.subst ρ) (.papp (p.dsubst ρ) (s.subst ρ))) := by
        simp only [Tm.dsubst, hr]
        exact .single (.coeQuot_step hrrρ (.quotTrunc_r0 _ _ _ _ _))
      have hEq : QuotRel S RA RR (DSub.comp ρ (DSub.comp (DSub.single t1) σ))
          (.coeQuot (A.dsubst (DSub.lift ρ)) (R.dsubst (DSub.lift ρ)) (t0.subst ρ) (t1.subst ρ) (.papp (p.dsubst ρ) (s.subst ρ)))
          ((coeQuotTruncReduct A R t0 t1 x y p q r s).dsubst ρ) := by
        have hB := hp'Beta ρ (s.subst ρ)
        have h0 := quotTrunc_r0_eq hAv hRv (x := (Tm.coeQuot A R t0 t1 x).dsubst ρ)
          (y := (Tm.coeQuot A R t0 t1 y).dsubst ρ) (p := p'.dsubst ρ) (q := q'.dsubst ρ)
          (s := s.subst ρ) hB.refl_left
        have hRhsEq : (coeQuotTruncReduct A R t0 t1 x y p q r s).dsubst ρ =
            .quotTrunc ((Tm.coeQuot A R t0 t1 x).dsubst ρ) ((Tm.coeQuot A R t0 t1 y).dsubst ρ)
              (p'.dsubst ρ) (q'.dsubst ρ) .zero (s.subst ρ) := by
          simp only [coeQuotTruncReduct, Tm.dsubst, p', q', hr]
        rw [hRhsEq]
        exact hB.sym.trans h0.sym
      exact .mk hs1 .refl hEq (hRhs.res hAv hRv ρ)
    | one =>
      have hs1 : Steps S ((Tm.coeQuot A R t0 t1 (.quotTrunc x y p q r s)).dsubst ρ)
          (.coeQuot (A.dsubst (DSub.lift ρ)) (R.dsubst (DSub.lift ρ)) (t0.subst ρ) (t1.subst ρ) (.papp (q.dsubst ρ) (s.subst ρ))) := by
        simp only [Tm.dsubst, hr]
        exact .single (.coeQuot_step hrrρ (.quotTrunc_r1 _ _ _ _ _))
      have hEq : QuotRel S RA RR (DSub.comp ρ (DSub.comp (DSub.single t1) σ))
          (.coeQuot (A.dsubst (DSub.lift ρ)) (R.dsubst (DSub.lift ρ)) (t0.subst ρ) (t1.subst ρ) (.papp (q.dsubst ρ) (s.subst ρ)))
          ((coeQuotTruncReduct A R t0 t1 x y p q r s).dsubst ρ) := by
        have hB := hq'Beta ρ (s.subst ρ)
        have h0 := quotTrunc_r1_eq hAv hRv (x := (Tm.coeQuot A R t0 t1 x).dsubst ρ)
          (y := (Tm.coeQuot A R t0 t1 y).dsubst ρ) (p := p'.dsubst ρ) (q := q'.dsubst ρ)
          (s := s.subst ρ) hB.refl_left
        have hRhsEq : (coeQuotTruncReduct A R t0 t1 x y p q r s).dsubst ρ =
            .quotTrunc ((Tm.coeQuot A R t0 t1 x).dsubst ρ) ((Tm.coeQuot A R t0 t1 y).dsubst ρ)
              (p'.dsubst ρ) (q'.dsubst ρ) .one (s.subst ρ) := by
          simp only [coeQuotTruncReduct, Tm.dsubst, p', q', hr]
        rw [hRhsEq]
        exact hB.sym.trans h0.sym
      exact .mk hs1 .refl hEq (hRhs.res hAv hRv ρ)
    | var i' =>
      cases hs : s.subst ρ with
      | zero =>
        have hs1 : Steps S ((Tm.coeQuot A R t0 t1 (.quotTrunc x y p q r s)).dsubst ρ)
            ((Tm.coeQuot A R t0 t1 x).dsubst ρ) := by
          simp only [Tm.dsubst, hr, hs]
          exact .single (.coeQuot_step hrrρ (.quotTrunc_s0 _ _ _ _ i'))
        have hEq : QuotRel S RA RR (DSub.comp ρ (DSub.comp (DSub.single t1) σ))
            ((Tm.coeQuot A R t0 t1 x).dsubst ρ) ((coeQuotTruncReduct A R t0 t1 x y p q r s).dsubst ρ) := by
          have h0 := quotTrunc_s0_eq hAv hRv (.var i')
            (y := (Tm.coeQuot A R t0 t1 y).dsubst ρ) (p := p'.dsubst ρ) (q := q'.dsubst ρ)
            (hcx.res hAv hRv ρ)
            (fun τ => by
              have h1 := (hp'Beta (DSub.comp τ ρ) .zero).trans (hcp0 (DSub.comp τ ρ))
              simpa only [Tm.dsubst_comp, DSub.comp_assoc] using h1)
            (fun τ => by
              have h1 := (hq'Beta (DSub.comp τ ρ) .zero).trans (hcq0 (DSub.comp τ ρ))
              simpa only [Tm.dsubst_comp, DSub.comp_assoc] using h1)
          have hRhsEq : (coeQuotTruncReduct A R t0 t1 x y p q r s).dsubst ρ =
              .quotTrunc ((Tm.coeQuot A R t0 t1 x).dsubst ρ) ((Tm.coeQuot A R t0 t1 y).dsubst ρ)
                (p'.dsubst ρ) (q'.dsubst ρ) (.var i') .zero := by
            simp only [coeQuotTruncReduct, Tm.dsubst, p', q', hr, hs]
          rw [hRhsEq]
          exact h0.sym
        exact .mk hs1 .refl hEq (hRhs.res hAv hRv ρ)
      | one =>
        have hs1 : Steps S ((Tm.coeQuot A R t0 t1 (.quotTrunc x y p q r s)).dsubst ρ)
            ((Tm.coeQuot A R t0 t1 y).dsubst ρ) := by
          simp only [Tm.dsubst, hr, hs]
          exact .single (.coeQuot_step hrrρ (.quotTrunc_s1 _ _ _ _ i'))
        have hEq : QuotRel S RA RR (DSub.comp ρ (DSub.comp (DSub.single t1) σ))
            ((Tm.coeQuot A R t0 t1 y).dsubst ρ) ((coeQuotTruncReduct A R t0 t1 x y p q r s).dsubst ρ) := by
          have h0 := quotTrunc_s1_eq hAv hRv (.var i')
            (x := (Tm.coeQuot A R t0 t1 x).dsubst ρ) (p := p'.dsubst ρ) (q := q'.dsubst ρ)
            (hcy.res hAv hRv ρ)
            (fun τ => by
              have h1 := (hp'Beta (DSub.comp τ ρ) .one).trans (hcp1 (DSub.comp τ ρ))
              simpa only [Tm.dsubst_comp, DSub.comp_assoc] using h1)
            (fun τ => by
              have h1 := (hq'Beta (DSub.comp τ ρ) .one).trans (hcq1 (DSub.comp τ ρ))
              simpa only [Tm.dsubst_comp, DSub.comp_assoc] using h1)
          have hRhsEq : (coeQuotTruncReduct A R t0 t1 x y p q r s).dsubst ρ =
              .quotTrunc ((Tm.coeQuot A R t0 t1 x).dsubst ρ) ((Tm.coeQuot A R t0 t1 y).dsubst ρ)
                (p'.dsubst ρ) (q'.dsubst ρ) (.var i') .one := by
            simp only [coeQuotTruncReduct, Tm.dsubst, p', q', hr, hs]
          rw [hRhsEq]
          exact h0.sym
        exact .mk hs1 .refl hEq (hRhs.res hAv hRv ρ)
      | var j' =>
        have hs1 : Steps S ((Tm.coeQuot A R t0 t1 (.quotTrunc x y p q r s)).dsubst ρ)
            ((coeQuotTruncReduct A R t0 t1 x y p q r s).dsubst ρ) := by
          rw [coeQuotTruncReduct_dsubst]
          simp only [Tm.dsubst, hr, hs]
          exact .single (.coeQuot_quotTrunc _ _ _ _ _ _ _ _ i' j' hrrρ)
        exact .mk hs1 .refl (hRhs.res hAv hRv ρ) (hRhs.res hAv hRv ρ)

/-- Helper for pushing `coeQuot` through `fhcom` on one side once the coerced tube, cap,
    boundary compatibility, and reduct are already known valid. Shared by `coeQuot_ok` and
    `coeQuot_fhcom_eq`. -/
private theorem coeQuot_fhcom_step_left {S : Sig} {d k : Nat} {RA : CubPer d} {RR : RelPer d}
    (hAv : PerValid S RA)
    (hRv : ∀ {m : Nat} {ψ : DSub m d} {a0 a1 : Tm m 0},
      RA.rel ψ a0 a0 → RA.rel ψ a1 a1 → PerValid S (RR.at ψ a0 a1))
    {σ : DSub (k + 1) d} {A : Ty (k + 1) 0} {R : Ty (k + 1) 2} {X : Ty k 0} {Y : Ty k 2}
    (r r' s s' : Dim k) (φ : Cof k) (t : Tm (k + 1) 0) (c : Tm k 0)
    (ht : ∀ {m : Nat} (τ : DSub m k) (u : Dim m), CofSat τ φ →
      QuotRel S RA RR (DSub.comp τ (DSub.comp (DSub.single r) σ))
        (t.dsubst (dsubExt τ u)) (t.dsubst (dsubExt τ u)))
    (hc : QuotRel S RA RR (DSub.comp (DSub.single r) σ) c c)
    (hbd : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ →
      QuotRel S RA RR (DSub.comp τ (DSub.comp (DSub.single r) σ))
        ((t.dsubst1 s).dsubst τ) (c.dsubst τ))
    (hTubeW : ∀ {m : Nat} (τ : DSub m k) (u : Dim m), CofSat τ φ →
      QuotRel S RA RR (DSub.comp τ (DSub.comp (DSub.single r') σ))
        ((Tm.coeQuot (A.dsubst DSub.wk1) (R.dsubst DSub.wk1) r.dshift r'.dshift t).dsubst (dsubExt τ u))
        ((Tm.coeQuot (A.dsubst DSub.wk1) (R.dsubst DSub.wk1) r.dshift r'.dshift t).dsubst (dsubExt τ u)))
    (hCapW : QuotRel S RA RR (DSub.comp (DSub.single r') σ) (.coeQuot A R r r' c) (.coeQuot A R r r' c))
    (hBdW : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ →
      QuotRel S RA RR (DSub.comp τ (DSub.comp (DSub.single r') σ))
        (((Tm.coeQuot (A.dsubst DSub.wk1) (R.dsubst DSub.wk1) r.dshift r'.dshift t).dsubst1 s).dsubst τ)
        ((Tm.coeQuot A R r r' c).dsubst τ))
    (hw : QuotRel S RA RR (DSub.comp (DSub.single r') σ)
      (coeQuotFhcomReduct A R r r' s s' φ t c) (coeQuotFhcomReduct A R r r' s s' φ t c)) :
    QuotRel S RA RR (DSub.comp (DSub.single r') σ)
      (.coeQuot A R r r' (.fhcom (.quot X Y) s s' φ t c))
      (coeQuotFhcomReduct A R r r' s s' φ t c) := by
  refine .coh_exp hw fun ρ => ?_
  by_cases hrrρ : r.subst ρ = r'.subst ρ
  · have hEqSub : DSub.comp ρ (DSub.comp (DSub.single r) σ) = DSub.comp ρ (DSub.comp (DSub.single r') σ) := by
      rw [dsub_comp_single_lift_eq, dsub_comp_single_lift_eq, hrrρ]
    have hBase : QuotRel S RA RR (DSub.comp ρ (DSub.comp (DSub.single r') σ))
        ((Tm.fhcom (.quot X Y) s s' φ t c).dsubst ρ)
        ((coeQuotFhcomReduct A R r r' s s' φ t c).dsubst ρ) := by
      rw [coeQuotFhcomReduct_dsubst]
      simp only [Tm.dsubst, Ty.dsubst, coeQuotFhcomReduct]
      refine fhcom_quot_ok hAv hRv
        (fun _ => Iff.rfl)
        (fun τ u hτ => by
          rw [cofSat_dsubst] at hτ
          have hSubR : (Tm.coeQuot ((A.dsubst (DSub.lift ρ)).dsubst DSub.wk1)
              ((R.dsubst (DSub.lift ρ)).dsubst DSub.wk1)
              (r.subst ρ).dshift (r'.subst ρ).dshift (t.dsubst (DSub.lift ρ))).dsubst (dsubExt τ u) =
              .coeQuot (A.dsubst (DSub.lift (DSub.comp τ ρ))) (R.dsubst (DSub.lift (DSub.comp τ ρ)))
                (r.subst (DSub.comp τ ρ)) (r'.subst (DSub.comp τ ρ))
                (t.dsubst (dsubExt (DSub.comp τ ρ) u)) := by
            simp only [Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, Dim.dshift, Dim.subst_comp, Tm.dsubst_comp,
              dsubExt_comp_lift]
            rw [DSub.comp_assoc, dsub_lift_dsubExt_wk1, DSub.lift_comp,
              DSub.comp_assoc, dsub_dsubExt_comp_shift]
          rw [hSubR, Tm.dsubst_comp, dsubExt_comp_lift]
          have hEqR : r.subst (DSub.comp τ ρ) = r'.subst (DSub.comp τ ρ) := by
            rw [← Dim.subst_comp, ← Dim.subst_comp, hrrρ]
          have htu : QuotRel S RA RR (DSub.comp (DSub.comp τ ρ) (DSub.comp (DSub.single r) σ))
              (t.dsubst (dsubExt (DSub.comp τ ρ) u)) (t.dsubst (dsubExt (DSub.comp τ ρ) u)) :=
            ht (DSub.comp τ ρ) u hτ
          have hRefl := coeQuot_refl_eq hAv hRv
            (σ := DSub.comp (DSub.lift (DSub.comp τ ρ)) σ)
            (A := A.dsubst (DSub.lift (DSub.comp τ ρ))) (R := R.dsubst (DSub.lift (DSub.comp τ ρ))) hEqR
            (by rw [← dsub_comp_single_lift_eq]; exact htu)
          rw [← dsub_comp_single_lift_eq, ← DSub.comp_assoc] at hRefl
          exact hRefl.sym)
        (by
          have hc' : QuotRel S RA RR (DSub.comp ρ (DSub.comp (DSub.single r') σ)) (c.dsubst ρ) (c.dsubst ρ) := by
            rw [← hEqSub]; exact hc.res hAv hRv ρ
          simpa only [Tm.dsubst, Ty.dsubst] using (coeQuot_refl_res hAv hRv ρ (A := A) (R := R) hrrρ hc').sym)
        (fun τ hτ => by
          rw [cofSat_dsubst] at hτ
          have h0 := hbd (DSub.comp τ ρ) hτ
          rw [← DSub.comp_assoc, hEqSub, Tm.dsubst1, Tm.dsubst_comp] at h0
          rw [Tm.dsubst1_dsubst, Tm.dsubst_comp, DSub.lift_comp, Dim.subst_comp,
            Tm.dsubst1, Tm.dsubst_comp, dsub_single_comp_lift, Tm.dsubst_comp]
          exact h0)
    exact .mk (.single (.coeQuot_refl _ _ _ _ _ hrrρ)) .refl hBase (hw.res hAv hRv ρ)
  · by_cases hssρ : s.subst ρ = s'.subst ρ
    · have hs1 : Steps S ((Tm.coeQuot A R r r' (.fhcom (.quot X Y) s s' φ t c)).dsubst ρ)
          ((Tm.coeQuot A R r r' c).dsubst ρ) := by
        simp only [Tm.dsubst, Ty.dsubst]
        exact .single (.coeQuot_step hrrρ (.fhcom_quot_refl _ _ _ _ _ _ _ hssρ))
      have hRhsEq : QuotRel S RA RR (DSub.comp ρ (DSub.comp (DSub.single r') σ))
          ((Tm.coeQuot A R r r' c).dsubst ρ) ((coeQuotFhcomReduct A R r r' s s' φ t c).dsubst ρ) := by
        rw [coeQuotFhcomReduct_dsubst]
        exact (fhcom_quot_refl_eq hAv hRv hssρ (hCapW.res hAv hRv ρ)).sym
      exact .mk hs1 .refl hRhsEq (hw.res hAv hRv ρ)
    · cases hcφ : cofEvalId (φ.dsubst ρ) with
      | true =>
        have hsatρ : CofSat ρ φ := (cofEvalId_dsubst_iff ρ φ).mp hcφ
        have hs1 : Steps S ((Tm.coeQuot A R r r' (.fhcom (.quot X Y) s s' φ t c)).dsubst ρ)
            (.coeQuot (A.dsubst (DSub.lift ρ)) (R.dsubst (DSub.lift ρ)) (r.subst ρ) (r'.subst ρ)
              ((t.dsubst1 s').dsubst ρ)) := by
          simp only [Tm.dsubst, Ty.dsubst, Tm.dsubst1_dsubst]
          exact .single (.coeQuot_step hrrρ (.fhcom_quot_face _ _ _ _ _ _ _ hssρ hcφ))
        have hFaceEq :
            ((Tm.coeQuot ((A.dsubst (DSub.lift ρ)).dsubst DSub.wk1) ((R.dsubst (DSub.lift ρ)).dsubst DSub.wk1)
              (r.subst ρ).dshift (r'.subst ρ).dshift (t.dsubst (DSub.lift ρ))).dsubst1 (s'.subst ρ)) =
            .coeQuot (A.dsubst (DSub.lift ρ)) (R.dsubst (DSub.lift ρ)) (r.subst ρ) (r'.subst ρ)
              ((t.dsubst1 s').dsubst ρ) := by
          simp only [Tm.dsubst1, Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, dsub_lift_single_comp_wk1,
            Dim.dshift, Dim.subst_comp, dsub_single_comp_shift_comp, Tm.dsubst_comp,
            dsub_single_comp_lift]
        have hVal : QuotRel S RA RR (DSub.comp ρ (DSub.comp (DSub.single r') σ))
            (.coeQuot (A.dsubst (DSub.lift ρ)) (R.dsubst (DSub.lift ρ)) (r.subst ρ) (r'.subst ρ)
              ((t.dsubst1 s').dsubst ρ))
            (.coeQuot (A.dsubst (DSub.lift ρ)) (R.dsubst (DSub.lift ρ)) (r.subst ρ) (r'.subst ρ)
              ((t.dsubst1 s').dsubst ρ)) := by
          have h0 := hTubeW ρ (s'.subst ρ) hsatρ
          simp only [Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, dsub_lift_dsubExt_wk1, dim_dshift_dsubExt] at h0
          rw [← dsub_comp_single, ← Tm.dsubst_comp, ← Tm.dsubst1] at h0
          exact h0
        have hRhsEq : QuotRel S RA RR (DSub.comp ρ (DSub.comp (DSub.single r') σ))
            (.coeQuot (A.dsubst (DSub.lift ρ)) (R.dsubst (DSub.lift ρ)) (r.subst ρ) (r'.subst ρ)
              ((t.dsubst1 s').dsubst ρ))
            ((coeQuotFhcomReduct A R r r' s s' φ t c).dsubst ρ) := by
          rw [coeQuotFhcomReduct_dsubst]
          simp only [coeQuotFhcomReduct]
          have hFh := fhcom_quot_face_eq hAv hRv
            (A := (A.dsubst (DSub.lift ρ)).dsubst1 (r'.subst ρ))
            (R := (R.dsubst (DSub.lift ρ)).dsubst1 (r'.subst ρ))
            (r := s.subst ρ) (r' := s'.subst ρ) (φ := φ.dsubst ρ)
            (t := .coeQuot ((A.dsubst (DSub.lift ρ)).dsubst DSub.wk1) ((R.dsubst (DSub.lift ρ)).dsubst DSub.wk1)
              (r.subst ρ).dshift (r'.subst ρ).dshift (t.dsubst (DSub.lift ρ)))
            (a := .coeQuot (A.dsubst (DSub.lift ρ)) (R.dsubst (DSub.lift ρ)) (r.subst ρ) (r'.subst ρ) (c.dsubst ρ))
            ((cofSat_dsubst DSub.id ρ φ).mpr (by rwa [DSub.id_comp]))
            (by rw [hFaceEq]; exact hVal)
            (fun η hssη => by
              have hsatη := cofSat_mono η ρ φ hsatρ
              have h0 := hBdW (DSub.comp η ρ) hsatη
              have hss' : s.subst (DSub.comp η ρ) = s'.subst (DSub.comp η ρ) := by
                simpa only [Dim.subst_comp] using hssη
              have hEqT : (((Tm.coeQuot (A.dsubst DSub.wk1) (R.dsubst DSub.wk1) r.dshift r'.dshift t).dsubst1 s).dsubst (DSub.comp η ρ)) =
                  (((Tm.coeQuot ((A.dsubst (DSub.lift ρ)).dsubst DSub.wk1) ((R.dsubst (DSub.lift ρ)).dsubst DSub.wk1)
                    (r.subst ρ).dshift (r'.subst ρ).dshift (t.dsubst (DSub.lift ρ))).dsubst1 (s'.subst ρ)).dsubst η) := by
                rw [hFaceEq]
                simp only [Tm.dsubst1, Tm.dsubst_comp, Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, dsub_lift_single_wk1,
                  DSub.comp_id, Dim.dshift, Dim.subst_comp, DSub.single_shift, Dim.subst_id, DSub.lift_comp]
                congr 1
                rw [DSub.comp_assoc, dsub_comp_single, hss', ← dsub_comp_single, ← DSub.comp_assoc]
              have hEqC : ((Tm.coeQuot A R r r' c).dsubst (DSub.comp η ρ)) =
                  ((Tm.coeQuot (A.dsubst (DSub.lift ρ)) (R.dsubst (DSub.lift ρ)) (r.subst ρ) (r'.subst ρ) (c.dsubst ρ)).dsubst η) := by
                simp only [Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, DSub.lift_comp, Dim.subst_comp, Tm.dsubst_comp]
              rw [hEqT, hEqC, ← DSub.comp_assoc] at h0
              exact h0.sym)
          rw [hFaceEq] at hFh
          exact hFh.sym
        exact .mk hs1 .refl hRhsEq (hw.res hAv hRv ρ)
      | false =>
        have hs1 : Steps S ((Tm.coeQuot A R r r' (.fhcom (.quot X Y) s s' φ t c)).dsubst ρ)
            ((coeQuotFhcomReduct A R r r' s s' φ t c).dsubst ρ) := by
          rw [coeQuotFhcomReduct_dsubst]
          simp only [Tm.dsubst, Ty.dsubst]
          exact .single (.coeQuot_fhcom _ _ _ _ _ _ _ _ _ _ _ hrrρ hssρ hcφ)
        exact .mk hs1 .refl (hw.res hAv hRv ρ) (hw.res hAv hRv ρ)

/-- Main `coeQuot` congruence & soundness theorem, proved by induction on `QuotRel`. -/
theorem coeQuot_ok {S : Sig} {l d : Nat} {A10 A20 : Ty d 0} {R10 R20 : Ty d 2}
    {RA : CubPer d} {RR : RelPer d}
    (hA0 : SemTyAt S l A10 A20 RA) (hKA0 : KanTy S l A10 A20 RA)
    (hR0 : ∀ {m : Nat} (ψ : DSub m d) {a01 a02 a11 a12 : Tm m 0},
      RA.rel ψ a01 a02 → RA.rel ψ a11 a12 →
      SemTyAt S l ((R10.dsubst ψ).tsubst2 a01 a11) ((R20.dsubst ψ).tsubst2 a02 a12) (RR.at ψ a01 a11))
    (hKR0 : ∀ {m : Nat} (ψ : DSub m d) {a01 a02 a11 a12 : Tm m 0},
      RA.rel ψ a01 a02 → RA.rel ψ a11 a12 →
      KanTy S l ((R10.dsubst ψ).tsubst2 a01 a11) ((R20.dsubst ψ).tsubst2 a02 a12) (RR.at ψ a01 a11))
    {k : Nat} {σ : DSub (k + 1) d} {A1 A2 : Ty (k + 1) 0} {R1 R2 : Ty (k + 1) 2}
    (hA1 : SemTyAt S l A1 (A10.dsubst σ) (RA.res σ))
    (hA2 : SemTyAt S l A2 (A20.dsubst σ) (RA.res σ))
    (hR1 : ∀ {m : Nat} (ψ : DSub m (k + 1)) {a01 a02 a11 a12 : Tm m 0},
      RA.rel (DSub.comp ψ σ) a01 a02 → RA.rel (DSub.comp ψ σ) a11 a12 →
      SemTyAt S l ((R1.dsubst ψ).tsubst2 a01 a11) ((R10.dsubst (DSub.comp ψ σ)).tsubst2 a02 a12)
        (RR.at (DSub.comp ψ σ) a01 a11))
    (hR2 : ∀ {m : Nat} (ψ : DSub m (k + 1)) {a01 a02 a11 a12 : Tm m 0},
      RA.rel (DSub.comp ψ σ) a01 a02 → RA.rel (DSub.comp ψ σ) a11 a12 →
      SemTyAt S l ((R2.dsubst ψ).tsubst2 a01 a11) ((R20.dsubst (DSub.comp ψ σ)).tsubst2 a02 a12)
        (RR.at (DSub.comp ψ σ) a01 a11))
    (r r' : Dim k) {b1 b2 : Tm k 0}
    (hb : QuotRel S RA RR (DSub.comp (DSub.single r) σ) b1 b2) :
    QuotRel S RA RR (DSub.comp (DSub.single r') σ) (.coeQuot A1 R1 r r' b1) (.coeQuot A2 R2 r r' b2) := by
  have hAv := semTyAt_valid hA0
  have hRv : ∀ {m : Nat} {ψ : DSub m d} {a0 a1 : Tm m 0},
      RA.rel ψ a0 a0 → RA.rel ψ a1 a1 → PerValid S (RR.at ψ a0 a1) :=
    fun ha0 ha1 => semTyAt_valid (hR0 _ ha0 ha1)
  have hQv : PerValid S (QuotPer S RA RR) := perValid_quot hAv hRv
  have hR1_to_2 : ∀ {m : Nat} {σ : DSub (m + 1) d} {R1 : Ty (m + 1) 2},
      (∀ {p : Nat} (ψ : DSub p (m + 1)) {a01 a02 a11 a12 : Tm p 0},
        RA.rel (DSub.comp ψ σ) a01 a02 → RA.rel (DSub.comp ψ σ) a11 a12 →
        SemTyAt S l ((R1.dsubst ψ).tsubst2 a01 a11) ((R10.dsubst (DSub.comp ψ σ)).tsubst2 a02 a12)
          (RR.at (DSub.comp ψ σ) a01 a11)) →
      ∀ {p : Nat} (ψ : DSub p (m + 1)) {a01 a02 a11 a12 : Tm p 0},
        RA.rel (DSub.comp ψ σ) a01 a02 → RA.rel (DSub.comp ψ σ) a11 a12 →
        SemTyAt S l ((R1.dsubst ψ).tsubst2 a01 a11) ((R20.dsubst (DSub.comp ψ σ)).tsubst2 a02 a12)
          (RR.at (DSub.comp ψ σ) a01 a11) := fun {_ _ _} hR {_} ψ {_ _ _ _} ha0 ha1 =>
    semTyAt_trans (hR ψ (hAv.refl_left ha0) (hAv.refl_left ha1)) (hR0 _ ha0 ha1)
  have hR2_to_1 : ∀ {m : Nat} {σ : DSub (m + 1) d} {R2 : Ty (m + 1) 2},
      (∀ {p : Nat} (ψ : DSub p (m + 1)) {a01 a02 a11 a12 : Tm p 0},
        RA.rel (DSub.comp ψ σ) a01 a02 → RA.rel (DSub.comp ψ σ) a11 a12 →
        SemTyAt S l ((R2.dsubst ψ).tsubst2 a01 a11) ((R20.dsubst (DSub.comp ψ σ)).tsubst2 a02 a12)
          (RR.at (DSub.comp ψ σ) a01 a11)) →
      ∀ {p : Nat} (ψ : DSub p (m + 1)) {a01 a02 a11 a12 : Tm p 0},
        RA.rel (DSub.comp ψ σ) a01 a02 → RA.rel (DSub.comp ψ σ) a11 a12 →
        SemTyAt S l ((R2.dsubst ψ).tsubst2 a01 a11) ((R10.dsubst (DSub.comp ψ σ)).tsubst2 a02 a12)
          (RR.at (DSub.comp ψ σ) a01 a11) := fun {_ σ' _} hR {_} ψ {a01 a02 a11 a12} ha0 ha1 => by
    have hSym := semTyAt_sym (hR0 (DSub.comp ψ σ') (hAv.sym ha0) (hAv.sym ha1))
    have hEqR : RR.at (DSub.comp ψ σ') a02 a12 = RR.at (DSub.comp ψ σ') a01 a11 :=
      (semTyAt_unique_right (hR0 _ ha0 ha1) (hR0 _ (hAv.refl_right ha0) (hAv.refl_right ha1))).symm
    rw [hEqR] at hSym
    exact semTyAt_trans (hR ψ (hAv.refl_left ha0) (hAv.refl_left ha1)) hSym
  have hR_lift : ∀ {m p : Nat} {σ : DSub (m + 1) d} {R : Ty (m + 1) 2} {R0 : Ty d 2} (τ : DSub p m),
      (∀ {q : Nat} (ψ : DSub q (m + 1)) {a01 a02 a11 a12 : Tm q 0},
        RA.rel (DSub.comp ψ σ) a01 a02 → RA.rel (DSub.comp ψ σ) a11 a12 →
        SemTyAt S l ((R.dsubst ψ).tsubst2 a01 a11) ((R0.dsubst (DSub.comp ψ σ)).tsubst2 a02 a12)
          (RR.at (DSub.comp ψ σ) a01 a11)) →
      ∀ {q : Nat} (ψ : DSub q (p + 1)) {a01 a02 a11 a12 : Tm q 0},
        RA.rel (DSub.comp ψ (DSub.comp (DSub.lift τ) σ)) a01 a02 →
        RA.rel (DSub.comp ψ (DSub.comp (DSub.lift τ) σ)) a11 a12 →
        SemTyAt S l (((R.dsubst (DSub.lift τ)).dsubst ψ).tsubst2 a01 a11)
          ((R0.dsubst (DSub.comp ψ (DSub.comp (DSub.lift τ) σ))).tsubst2 a02 a12)
          (RR.at (DSub.comp ψ (DSub.comp (DSub.lift τ) σ)) a01 a11) := fun {_ _ _ _ _} τ hR {_} ψ {_ _ _ _} ha0 ha1 => by
    rw [Ty.dsubst_comp, DSub.comp_assoc]
    exact hR (DSub.comp ψ (DSub.lift τ)) (by rwa [← DSub.comp_assoc]) (by rwa [← DSub.comp_assoc])
  have hGen : ∀ {m : Nat} {ψ : DSub m d} {u1 u2 : Tm m 0},
      QuotRel S RA RR ψ u1 u2 →
      ∀ (σ : DSub (m + 1) d) (r r' : Dim m) (A1 A2 : Ty (m + 1) 0) (R1 R2 : Ty (m + 1) 2),
        ψ = DSub.comp (DSub.single r) σ →
        SemTyAt S l A1 (A10.dsubst σ) (RA.res σ) →
        SemTyAt S l A2 (A20.dsubst σ) (RA.res σ) →
        (∀ {p : Nat} (τ : DSub p (m + 1)) {a01 a02 a11 a12 : Tm p 0},
          RA.rel (DSub.comp τ σ) a01 a02 → RA.rel (DSub.comp τ σ) a11 a12 →
          SemTyAt S l ((R1.dsubst τ).tsubst2 a01 a11) ((R10.dsubst (DSub.comp τ σ)).tsubst2 a02 a12)
            (RR.at (DSub.comp τ σ) a01 a11)) →
        (∀ {p : Nat} (τ : DSub p (m + 1)) {a01 a02 a11 a12 : Tm p 0},
          RA.rel (DSub.comp τ σ) a01 a02 → RA.rel (DSub.comp τ σ) a11 a12 →
          SemTyAt S l ((R2.dsubst τ).tsubst2 a01 a11) ((R20.dsubst (DSub.comp τ σ)).tsubst2 a02 a12)
            (RR.at (DSub.comp τ σ) a01 a11)) →
        QuotRel S RA RR (DSub.comp (DSub.single r') σ) (.coeQuot A1 R1 r r' u1) (.coeQuot A2 R2 r r' u2) := by
    intro m ψ u1 u2 hu
    refine QuotRel.ind
      (fun {m} ψ u1 u2 =>
        ∀ (σ : DSub (m + 1) d) (r r' : Dim m) (A1 A2 : Ty (m + 1) 0) (R1 R2 : Ty (m + 1) 2),
          ψ = DSub.comp (DSub.single r) σ →
          SemTyAt S l A1 (A10.dsubst σ) (RA.res σ) →
          SemTyAt S l A2 (A20.dsubst σ) (RA.res σ) →
          (∀ {p : Nat} (τ : DSub p (m + 1)) {a01 a02 a11 a12 : Tm p 0},
            RA.rel (DSub.comp τ σ) a01 a02 → RA.rel (DSub.comp τ σ) a11 a12 →
            SemTyAt S l ((R1.dsubst τ).tsubst2 a01 a11) ((R10.dsubst (DSub.comp τ σ)).tsubst2 a02 a12)
              (RR.at (DSub.comp τ σ) a01 a11)) →
          (∀ {p : Nat} (τ : DSub p (m + 1)) {a01 a02 a11 a12 : Tm p 0},
            RA.rel (DSub.comp τ σ) a01 a02 → RA.rel (DSub.comp τ σ) a11 a12 →
            SemTyAt S l ((R2.dsubst τ).tsubst2 a01 a11) ((R20.dsubst (DSub.comp τ σ)).tsubst2 a02 a12)
              (RR.at (DSub.comp τ σ) a01 a11)) →
          QuotRel S RA RR (DSub.comp (DSub.single r') σ) (.coeQuot A1 R1 r r' u1) (.coeQuot A2 R2 r r' u2))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ hu
    · -- quotIn
      intro _ _ a1 a2 ha σ r r' A1 A2 R1 R2 hψ hA1 hA2 _ _
      subst hψ
      have hCoe : RA.rel (DSub.comp (DSub.single r') σ) (Tm.coe A1 r r' a1) (Tm.coe A2 r r' a2) :=
        coe_of_kan_quot hKA0 hA1 hA2 ha
      have hL := coeQuot_quotIn_eq hA0 hKA0 hR0 (R := R1) hA1 r r' (hAv.refl_left ha)
      have hA2_1 : SemTyAt S l A2 (A10.dsubst σ) (RA.res σ) :=
        semTyAt_trans hA2 (semTyAt_dsubst σ (semTyAt_sym hA0))
      have hR := coeQuot_quotIn_eq hA0 hKA0 hR0 (R := R2) hA2_1 r r' (hAv.refl_right ha)
      exact hL.trans ((QuotRel.quotIn hCoe).trans hR.sym)
    · -- quotEq
      intro _ _ a01 a02 a11 a12 rel1 rel2 i ha0 ha1 hrel σ r r' A1 A2 R1 R2 hψ hA1 hA2 hR1 hR2
      subst hψ
      have hc0 : RA.rel (DSub.comp (DSub.single r') σ) (Tm.coe A1 r r' a01) (Tm.coe A2 r r' a02) :=
        coe_of_kan_quot hKA0 hA1 hA2 ha0
      have hc1 : RA.rel (DSub.comp (DSub.single r') σ) (Tm.coe A1 r r' a11) (Tm.coe A2 r r' a12) :=
        coe_of_kan_quot hKA0 hA1 hA2 ha1
      have hcr : RR.rel (DSub.comp (DSub.single r') σ) (Tm.coe A1 r r' a01) (Tm.coe A1 r r' a11)
          (Tm.coe (coeQuotEqRLine A1 R1 r a01 a11) r r' rel1)
          (Tm.coe (coeQuotEqRLine A2 R2 r a02 a12) r r' rel2) :=
        coeQuotEq_rel_ok hA0 hKA0 hR0 hKR0 hA1 hA2 hR1 hR2 r r' ha0 ha1 hrel
      have hrelAt : (RR.at (DSub.comp (DSub.single r) σ) a01 a11).rel DSub.id rel1 rel2 := by
        simpa only [RelPer.at_rel, DSub.id_comp, Tm.dsubst_id] using hrel
      have hrel11 : RR.rel (DSub.comp (DSub.single r) σ) a01 a11 rel1 rel1 := by
        have h0 := (hRv (hAv.refl_left ha0) (hAv.refl_left ha1)).refl_left hrelAt
        simpa only [RelPer.at_rel, DSub.id_comp, Tm.dsubst_id] using h0
      have hrel22 : RR.rel (DSub.comp (DSub.single r) σ) a02 a12 rel2 rel2 := by
        have hEqR : RR.at (DSub.comp (DSub.single r) σ) a01 a11 = RR.at (DSub.comp (DSub.single r) σ) a02 a12 :=
          semTyAt_unique_right (hR0 _ ha0 ha1) (hR0 _ (hAv.refl_right ha0) (hAv.refl_right ha1))
        have h0 := (hRv (hAv.refl_left ha0) (hAv.refl_left ha1)).refl_right hrelAt
        rw [hEqR, RelPer.at_rel, DSub.id_comp, Tm.dsubst_id, Tm.dsubst_id] at h0
        exact h0
      have hL := coeQuot_quotEq_eq hA0 hKA0 hR0 hKR0 hA1 hR1 r r' (.var i)
        (hAv.refl_left ha0) (hAv.refl_left ha1) hrel11
      have hA2_1 : SemTyAt S l A2 (A10.dsubst σ) (RA.res σ) :=
        semTyAt_trans hA2 (semTyAt_dsubst σ (semTyAt_sym hA0))
      have hR := coeQuot_quotEq_eq hA0 hKA0 hR0 hKR0 hA2_1 (hR2_to_1 hR2) r r' (.var i)
        (hAv.refl_right ha0) (hAv.refl_right ha1) hrel22
      exact hL.trans ((QuotRel.quotEq i hc0 hc1 hcr).trans hR.sym)
    · -- quotTrunc
      intro m _ x1 x2 y1 y2 p1 p2 q1 q2 i j hx ihx hy ihy hp hp10 hp11 hp20 hp21
        hq hq10 hq11 hq20 hq21 σ r r' A1 A2 R1 R2 hψ hA1 hA2 hR1 hR2
      subst hψ
      have hA1_2 : SemTyAt S l A1 (A20.dsubst σ) (RA.res σ) := semTyAt_trans hA1 (semTyAt_dsubst σ hA0)
      have hA2_1 : SemTyAt S l A2 (A10.dsubst σ) (RA.res σ) := semTyAt_trans hA2 (semTyAt_dsubst σ (semTyAt_sym hA0))
      have hcx := ihx σ r r' A1 A2 R1 R2 rfl hA1 hA2 hR1 hR2
      have hcy := ihy σ r r' A1 A2 R1 R2 rfl hA1 hA2 hR1 hR2
      have hcp : ∀ {p : Nat} (τ : DSub p m) (u : Dim p),
          QuotRel S RA RR (DSub.comp τ (DSub.comp (DSub.single r') σ))
            (.coeQuot (A1.dsubst (DSub.lift τ)) (R1.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (.papp (p1.dsubst τ) u))
            (.coeQuot (A2.dsubst (DSub.lift τ)) (R2.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (.papp (p2.dsubst τ) u)) := by
        intro p τ u
        rw [dsub_comp_single_lift_eq]
        exact (hp τ u).2 (DSub.comp (DSub.lift τ) σ) (r.subst τ) (r'.subst τ)
          (A1.dsubst (DSub.lift τ)) (A2.dsubst (DSub.lift τ))
          (R1.dsubst (DSub.lift τ)) (R2.dsubst (DSub.lift τ))
          (dsub_comp_single_lift_eq τ σ r)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA1)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA2)
          (hR_lift τ hR1) (hR_lift τ hR2)
      have hcq : ∀ {p : Nat} (τ : DSub p m) (u : Dim p),
          QuotRel S RA RR (DSub.comp τ (DSub.comp (DSub.single r') σ))
            (.coeQuot (A1.dsubst (DSub.lift τ)) (R1.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (.papp (q1.dsubst τ) u))
            (.coeQuot (A2.dsubst (DSub.lift τ)) (R2.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (.papp (q2.dsubst τ) u)) := by
        intro p τ u
        rw [dsub_comp_single_lift_eq]
        exact (hq τ u).2 (DSub.comp (DSub.lift τ) σ) (r.subst τ) (r'.subst τ)
          (A1.dsubst (DSub.lift τ)) (A2.dsubst (DSub.lift τ))
          (R1.dsubst (DSub.lift τ)) (R2.dsubst (DSub.lift τ))
          (dsub_comp_single_lift_eq τ σ r)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA1)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA2)
          (hR_lift τ hR1) (hR_lift τ hR2)
      have hcp10 : ∀ {p : Nat} (τ : DSub p m),
          QuotRel S RA RR (DSub.comp τ (DSub.comp (DSub.single r') σ))
            (.coeQuot (A1.dsubst (DSub.lift τ)) (R1.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (.papp (p1.dsubst τ) .zero))
            ((Tm.coeQuot A1 R1 r r' x1).dsubst τ) := fun τ => by
        rw [Tm.dsubst, Ty.dsubst, dsub_comp_single_lift_eq]
        exact (hp10 τ).2 (DSub.comp (DSub.lift τ) σ) (r.subst τ) (r'.subst τ)
          (A1.dsubst (DSub.lift τ)) (A1.dsubst (DSub.lift τ))
          (R1.dsubst (DSub.lift τ)) (R1.dsubst (DSub.lift τ))
          (dsub_comp_single_lift_eq τ σ r)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA1)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA1_2)
          (hR_lift τ hR1) (hR_lift τ (hR1_to_2 hR1))
      have hcp11 : ∀ {p : Nat} (τ : DSub p m),
          QuotRel S RA RR (DSub.comp τ (DSub.comp (DSub.single r') σ))
            (.coeQuot (A1.dsubst (DSub.lift τ)) (R1.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (.papp (p1.dsubst τ) .one))
            ((Tm.coeQuot A1 R1 r r' y1).dsubst τ) := fun τ => by
        rw [Tm.dsubst, Ty.dsubst, dsub_comp_single_lift_eq]
        exact (hp11 τ).2 (DSub.comp (DSub.lift τ) σ) (r.subst τ) (r'.subst τ)
          (A1.dsubst (DSub.lift τ)) (A1.dsubst (DSub.lift τ))
          (R1.dsubst (DSub.lift τ)) (R1.dsubst (DSub.lift τ))
          (dsub_comp_single_lift_eq τ σ r)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA1)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA1_2)
          (hR_lift τ hR1) (hR_lift τ (hR1_to_2 hR1))
      have hcp20 : ∀ {p : Nat} (τ : DSub p m),
          QuotRel S RA RR (DSub.comp τ (DSub.comp (DSub.single r') σ))
            (.coeQuot (A2.dsubst (DSub.lift τ)) (R2.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (.papp (p2.dsubst τ) .zero))
            ((Tm.coeQuot A2 R2 r r' x2).dsubst τ) := fun τ => by
        rw [Tm.dsubst, Ty.dsubst, dsub_comp_single_lift_eq]
        exact (hp20 τ).2 (DSub.comp (DSub.lift τ) σ) (r.subst τ) (r'.subst τ)
          (A2.dsubst (DSub.lift τ)) (A2.dsubst (DSub.lift τ))
          (R2.dsubst (DSub.lift τ)) (R2.dsubst (DSub.lift τ))
          (dsub_comp_single_lift_eq τ σ r)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA2_1)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA2)
          (hR_lift τ (hR2_to_1 hR2)) (hR_lift τ hR2)
      have hcp21 : ∀ {p : Nat} (τ : DSub p m),
          QuotRel S RA RR (DSub.comp τ (DSub.comp (DSub.single r') σ))
            (.coeQuot (A2.dsubst (DSub.lift τ)) (R2.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (.papp (p2.dsubst τ) .one))
            ((Tm.coeQuot A2 R2 r r' y2).dsubst τ) := fun τ => by
        rw [Tm.dsubst, Ty.dsubst, dsub_comp_single_lift_eq]
        exact (hp21 τ).2 (DSub.comp (DSub.lift τ) σ) (r.subst τ) (r'.subst τ)
          (A2.dsubst (DSub.lift τ)) (A2.dsubst (DSub.lift τ))
          (R2.dsubst (DSub.lift τ)) (R2.dsubst (DSub.lift τ))
          (dsub_comp_single_lift_eq τ σ r)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA2_1)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA2)
          (hR_lift τ (hR2_to_1 hR2)) (hR_lift τ hR2)
      have hcq10 : ∀ {p : Nat} (τ : DSub p m),
          QuotRel S RA RR (DSub.comp τ (DSub.comp (DSub.single r') σ))
            (.coeQuot (A1.dsubst (DSub.lift τ)) (R1.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (.papp (q1.dsubst τ) .zero))
            ((Tm.coeQuot A1 R1 r r' x1).dsubst τ) := fun τ => by
        rw [Tm.dsubst, Ty.dsubst, dsub_comp_single_lift_eq]
        exact (hq10 τ).2 (DSub.comp (DSub.lift τ) σ) (r.subst τ) (r'.subst τ)
          (A1.dsubst (DSub.lift τ)) (A1.dsubst (DSub.lift τ))
          (R1.dsubst (DSub.lift τ)) (R1.dsubst (DSub.lift τ))
          (dsub_comp_single_lift_eq τ σ r)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA1)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA1_2)
          (hR_lift τ hR1) (hR_lift τ (hR1_to_2 hR1))
      have hcq11 : ∀ {p : Nat} (τ : DSub p m),
          QuotRel S RA RR (DSub.comp τ (DSub.comp (DSub.single r') σ))
            (.coeQuot (A1.dsubst (DSub.lift τ)) (R1.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (.papp (q1.dsubst τ) .one))
            ((Tm.coeQuot A1 R1 r r' y1).dsubst τ) := fun τ => by
        rw [Tm.dsubst, Ty.dsubst, dsub_comp_single_lift_eq]
        exact (hq11 τ).2 (DSub.comp (DSub.lift τ) σ) (r.subst τ) (r'.subst τ)
          (A1.dsubst (DSub.lift τ)) (A1.dsubst (DSub.lift τ))
          (R1.dsubst (DSub.lift τ)) (R1.dsubst (DSub.lift τ))
          (dsub_comp_single_lift_eq τ σ r)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA1)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA1_2)
          (hR_lift τ hR1) (hR_lift τ (hR1_to_2 hR1))
      have hcq20 : ∀ {p : Nat} (τ : DSub p m),
          QuotRel S RA RR (DSub.comp τ (DSub.comp (DSub.single r') σ))
            (.coeQuot (A2.dsubst (DSub.lift τ)) (R2.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (.papp (q2.dsubst τ) .zero))
            ((Tm.coeQuot A2 R2 r r' x2).dsubst τ) := fun τ => by
        rw [Tm.dsubst, Ty.dsubst, dsub_comp_single_lift_eq]
        exact (hq20 τ).2 (DSub.comp (DSub.lift τ) σ) (r.subst τ) (r'.subst τ)
          (A2.dsubst (DSub.lift τ)) (A2.dsubst (DSub.lift τ))
          (R2.dsubst (DSub.lift τ)) (R2.dsubst (DSub.lift τ))
          (dsub_comp_single_lift_eq τ σ r)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA2_1)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA2)
          (hR_lift τ (hR2_to_1 hR2)) (hR_lift τ hR2)
      have hcq21 : ∀ {p : Nat} (τ : DSub p m),
          QuotRel S RA RR (DSub.comp τ (DSub.comp (DSub.single r') σ))
            (.coeQuot (A2.dsubst (DSub.lift τ)) (R2.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (.papp (q2.dsubst τ) .one))
            ((Tm.coeQuot A2 R2 r r' y2).dsubst τ) := fun τ => by
        rw [Tm.dsubst, Ty.dsubst, dsub_comp_single_lift_eq]
        exact (hq21 τ).2 (DSub.comp (DSub.lift τ) σ) (r.subst τ) (r'.subst τ)
          (A2.dsubst (DSub.lift τ)) (A2.dsubst (DSub.lift τ))
          (R2.dsubst (DSub.lift τ)) (R2.dsubst (DSub.lift τ))
          (dsub_comp_single_lift_eq τ σ r)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA2_1)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA2)
          (hR_lift τ (hR2_to_1 hR2)) (hR_lift τ hR2)
      have hL := coeQuot_quotTrunc_step_left hAv hRv (A := A1) (R := R1) r r' (.var i) (.var j)
        hx.refl_left hy.refl_left
        (fun τ u => (hp τ u).1.refl_left) (fun τ => (hp10 τ).1) (fun τ => (hp11 τ).1)
        (fun τ u => (hq τ u).1.refl_left) (fun τ => (hq10 τ).1) (fun τ => (hq11 τ).1)
        hcx.refl_left hcy.refl_left
        (fun τ u => (hcp τ u).refl_left) hcp10 hcp11
        (fun τ u => (hcq τ u).refl_left) hcq10 hcq11
      have hR := coeQuot_quotTrunc_step_left hAv hRv (A := A2) (R := R2) r r' (.var i) (.var j)
        hx.refl_right hy.refl_right
        (fun τ u => (hp τ u).1.refl_right) (fun τ => (hp20 τ).1) (fun τ => (hp21 τ).1)
        (fun τ u => (hq τ u).1.refl_right) (fun τ => (hq20 τ).1) (fun τ => (hq21 τ).1)
        hcx.refl_right hcy.refl_right
        (fun τ u => (hcp τ u).refl_right) hcp20 hcp21
        (fun τ u => (hcq τ u).refl_right) hcq20 hcq21
      have hp'Beta1 : ∀ {p : Nat} (τ : DSub p m) (u : Dim p),
          QuotRel S RA RR (DSub.comp τ (DSub.comp (DSub.single r') σ))
            (.papp ((Tm.plam (.coeQuot (A1.dsubst DSub.wk1) (R1.dsubst DSub.wk1) r.dshift r'.dshift (.papp p1.dshift (.var 0)))).dsubst τ) u)
            (.coeQuot (A1.dsubst (DSub.lift τ)) (R1.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (.papp (p1.dsubst τ) u)) := by
        intro p τ u
        have h0 := papp_plam_eq hQv (ψ := DSub.comp τ (DSub.comp (DSub.single r') σ))
          (t := (Tm.coeQuot (A1.dsubst DSub.wk1) (R1.dsubst DSub.wk1) r.dshift r'.dshift (.papp p1.dshift (.var 0))).dsubst (DSub.lift τ))
          (r := u) (by rw [coeQuot_papp_dsubst_dsubst1]; exact (hcp τ u).refl_left)
        rwa [coeQuot_papp_dsubst_dsubst1] at h0
      have hp'Beta2 : ∀ {p : Nat} (τ : DSub p m) (u : Dim p),
          QuotRel S RA RR (DSub.comp τ (DSub.comp (DSub.single r') σ))
            (.papp ((Tm.plam (.coeQuot (A2.dsubst DSub.wk1) (R2.dsubst DSub.wk1) r.dshift r'.dshift (.papp p2.dshift (.var 0)))).dsubst τ) u)
            (.coeQuot (A2.dsubst (DSub.lift τ)) (R2.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (.papp (p2.dsubst τ) u)) := by
        intro p τ u
        have h0 := papp_plam_eq hQv (ψ := DSub.comp τ (DSub.comp (DSub.single r') σ))
          (t := (Tm.coeQuot (A2.dsubst DSub.wk1) (R2.dsubst DSub.wk1) r.dshift r'.dshift (.papp p2.dshift (.var 0))).dsubst (DSub.lift τ))
          (r := u) (by rw [coeQuot_papp_dsubst_dsubst1]; exact (hcp τ u).refl_right)
        rwa [coeQuot_papp_dsubst_dsubst1] at h0
      have hq'Beta1 : ∀ {p : Nat} (τ : DSub p m) (u : Dim p),
          QuotRel S RA RR (DSub.comp τ (DSub.comp (DSub.single r') σ))
            (.papp ((Tm.plam (.coeQuot (A1.dsubst DSub.wk1) (R1.dsubst DSub.wk1) r.dshift r'.dshift (.papp q1.dshift (.var 0)))).dsubst τ) u)
            (.coeQuot (A1.dsubst (DSub.lift τ)) (R1.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (.papp (q1.dsubst τ) u)) := by
        intro p τ u
        have h0 := papp_plam_eq hQv (ψ := DSub.comp τ (DSub.comp (DSub.single r') σ))
          (t := (Tm.coeQuot (A1.dsubst DSub.wk1) (R1.dsubst DSub.wk1) r.dshift r'.dshift (.papp q1.dshift (.var 0))).dsubst (DSub.lift τ))
          (r := u) (by rw [coeQuot_papp_dsubst_dsubst1]; exact (hcq τ u).refl_left)
        rwa [coeQuot_papp_dsubst_dsubst1] at h0
      have hq'Beta2 : ∀ {p : Nat} (τ : DSub p m) (u : Dim p),
          QuotRel S RA RR (DSub.comp τ (DSub.comp (DSub.single r') σ))
            (.papp ((Tm.plam (.coeQuot (A2.dsubst DSub.wk1) (R2.dsubst DSub.wk1) r.dshift r'.dshift (.papp q2.dshift (.var 0)))).dsubst τ) u)
            (.coeQuot (A2.dsubst (DSub.lift τ)) (R2.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (.papp (q2.dsubst τ) u)) := by
        intro p τ u
        have h0 := papp_plam_eq hQv (ψ := DSub.comp τ (DSub.comp (DSub.single r') σ))
          (t := (Tm.coeQuot (A2.dsubst DSub.wk1) (R2.dsubst DSub.wk1) r.dshift r'.dshift (.papp q2.dshift (.var 0))).dsubst (DSub.lift τ))
          (r := u) (by rw [coeQuot_papp_dsubst_dsubst1]; exact (hcq τ u).refl_right)
        rwa [coeQuot_papp_dsubst_dsubst1] at h0
      have hMid : QuotRel S RA RR (DSub.comp (DSub.single r') σ)
          (coeQuotTruncReduct A1 R1 r r' x1 y1 p1 q1 (.var i) (.var j))
          (coeQuotTruncReduct A2 R2 r r' x2 y2 p2 q2 (.var i) (.var j)) :=
        .quotTrunc i j hcx hcy
          (fun τ u => (hp'Beta1 τ u).trans ((hcp τ u).trans (hp'Beta2 τ u).sym))
          (fun τ => (hp'Beta1 τ .zero).trans (hcp10 τ))
          (fun τ => (hp'Beta1 τ .one).trans (hcp11 τ))
          (fun τ => (hp'Beta2 τ .zero).trans (hcp20 τ))
          (fun τ => (hp'Beta2 τ .one).trans (hcp21 τ))
          (fun τ u => (hq'Beta1 τ u).trans ((hcq τ u).trans (hq'Beta2 τ u).sym))
          (fun τ => (hq'Beta1 τ .zero).trans (hcq10 τ))
          (fun τ => (hq'Beta1 τ .one).trans (hcq11 τ))
          (fun τ => (hq'Beta2 τ .zero).trans (hcq20 τ))
          (fun τ => (hq'Beta2 τ .one).trans (hcq21 τ))
      exact hL.trans (hMid.trans hR.sym)
    · -- fhcom
      intro m _ X1 X2 Y1 Y2 s s' φ1 φ2 t1 t2 c1 c2 _ _ hφ ht hc ihc hbd1 hbd2
        σ r r' A1 A2 R1 R2 hψ hA1 hA2 hR1 hR2
      subst hψ
      have hTubeW : ∀ {p : Nat} (τ : DSub p m) (u : Dim p), CofSat τ φ1 →
          QuotRel S RA RR (DSub.comp τ (DSub.comp (DSub.single r') σ))
            ((Tm.coeQuot (A1.dsubst DSub.wk1) (R1.dsubst DSub.wk1) r.dshift r'.dshift t1).dsubst (dsubExt τ u))
            ((Tm.coeQuot (A2.dsubst DSub.wk1) (R2.dsubst DSub.wk1) r.dshift r'.dshift t2).dsubst (dsubExt τ u)) := by
        intro p τ u hτ
        simp only [Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, dsub_lift_dsubExt_wk1, dim_dshift_dsubExt]
        rw [dsub_comp_single_lift_eq]
        exact (ht τ u hτ).2 (DSub.comp (DSub.lift τ) σ) (r.subst τ) (r'.subst τ)
          (A1.dsubst (DSub.lift τ)) (A2.dsubst (DSub.lift τ))
          (R1.dsubst (DSub.lift τ)) (R2.dsubst (DSub.lift τ))
          (dsub_comp_single_lift_eq τ σ r)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA1)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA2)
          (hR_lift τ hR1) (hR_lift τ hR2)
      have hCapW : QuotRel S RA RR (DSub.comp (DSub.single r') σ)
          (.coeQuot A1 R1 r r' c1) (.coeQuot A2 R2 r r' c2) :=
        ihc σ r r' A1 A2 R1 R2 rfl hA1 hA2 hR1 hR2
      have hBdW1 : ∀ {p : Nat} (τ : DSub p m), CofSat τ φ1 →
          QuotRel S RA RR (DSub.comp τ (DSub.comp (DSub.single r') σ))
            (((Tm.coeQuot (A1.dsubst DSub.wk1) (R1.dsubst DSub.wk1) r.dshift r'.dshift t1).dsubst1 s).dsubst τ)
            ((Tm.coeQuot A1 R1 r r' c1).dsubst τ) := by
        intro p τ hτ
        have hL : ((Tm.coeQuot (A1.dsubst DSub.wk1) (R1.dsubst DSub.wk1) r.dshift r'.dshift t1).dsubst1 s).dsubst τ =
            .coeQuot (A1.dsubst (DSub.lift τ)) (R1.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) ((t1.dsubst1 s).dsubst τ) := by
          simp only [Tm.dsubst1, Tm.dsubst_comp, Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, dsub_lift_single_wk1,
            DSub.comp_id, Dim.dshift, Dim.subst_comp, DSub.single_shift, Dim.subst_id]
        rw [hL, Tm.dsubst, Ty.dsubst, dsub_comp_single_lift_eq]
        have hA1_2 : SemTyAt S l A1 (A20.dsubst σ) (RA.res σ) := semTyAt_trans hA1 (semTyAt_dsubst σ hA0)
        exact (hbd1 τ hτ).2 (DSub.comp (DSub.lift τ) σ) (r.subst τ) (r'.subst τ)
          (A1.dsubst (DSub.lift τ)) (A1.dsubst (DSub.lift τ))
          (R1.dsubst (DSub.lift τ)) (R1.dsubst (DSub.lift τ))
          (dsub_comp_single_lift_eq τ σ r)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA1)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA1_2)
          (hR_lift τ hR1) (hR_lift τ (hR1_to_2 hR1))
      have hBdW2 : ∀ {p : Nat} (τ : DSub p m), CofSat τ φ2 →
          QuotRel S RA RR (DSub.comp τ (DSub.comp (DSub.single r') σ))
            (((Tm.coeQuot (A2.dsubst DSub.wk1) (R2.dsubst DSub.wk1) r.dshift r'.dshift t2).dsubst1 s).dsubst τ)
            ((Tm.coeQuot A2 R2 r r' c2).dsubst τ) := by
        intro p τ hτ
        have hτ1 := (hφ τ).mpr hτ
        have hL : ((Tm.coeQuot (A2.dsubst DSub.wk1) (R2.dsubst DSub.wk1) r.dshift r'.dshift t2).dsubst1 s).dsubst τ =
            .coeQuot (A2.dsubst (DSub.lift τ)) (R2.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) ((t2.dsubst1 s).dsubst τ) := by
          simp only [Tm.dsubst1, Tm.dsubst_comp, Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, dsub_lift_single_wk1,
            DSub.comp_id, Dim.dshift, Dim.subst_comp, DSub.single_shift, Dim.subst_id]
        rw [hL, Tm.dsubst, Ty.dsubst, dsub_comp_single_lift_eq]
        have hA2_1 : SemTyAt S l A2 (A10.dsubst σ) (RA.res σ) := semTyAt_trans hA2 (semTyAt_dsubst σ (semTyAt_sym hA0))
        exact (hbd2 τ hτ1).2 (DSub.comp (DSub.lift τ) σ) (r.subst τ) (r'.subst τ)
          (A2.dsubst (DSub.lift τ)) (A2.dsubst (DSub.lift τ))
          (R2.dsubst (DSub.lift τ)) (R2.dsubst (DSub.lift τ))
          (dsub_comp_single_lift_eq τ σ r)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA2_1)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA2)
          (hR_lift τ (hR2_to_1 hR2)) (hR_lift τ hR2)
      have hw : QuotRel S RA RR (DSub.comp (DSub.single r') σ)
          (coeQuotFhcomReduct A1 R1 r r' s s' φ1 t1 c1) (coeQuotFhcomReduct A2 R2 r r' s s' φ2 t2 c2) :=
        fhcom_quot_ok hAv hRv hφ hTubeW hCapW hBdW1
      have hL := coeQuot_fhcom_step_left hAv hRv (X := X1) (Y := Y1) r r' s s' φ1 t1 c1
        (fun τ u hτ => (ht τ u hτ).1.refl_left) hc.refl_left (fun τ hτ => (hbd1 τ hτ).1)
        (fun τ u hτ => (hTubeW τ u hτ).refl_left) hCapW.refl_left hBdW1 hw.refl_left
      have hR := coeQuot_fhcom_step_left hAv hRv (X := X2) (Y := Y2) r r' s s' φ2 t2 c2
        (fun τ u hτ => (ht τ u ((hφ τ).mpr hτ)).1.refl_right) hc.refl_right
        (fun τ hτ => (hbd2 τ ((hφ τ).mpr hτ)).1)
        (fun τ u hτ => (hTubeW τ u ((hφ τ).mpr hτ)).refl_right) hCapW.refl_right hBdW2 hw.refl_right
      exact hL.trans (hw.trans hR.sym)
    · -- coh_exp
      intro m _ u1 u2 u1' u2' hu' ih' hexp σ r r' A1 A2 R1 R2 hψ hA1 hA2 hR1 hR2
      subst hψ
      have hTarget := ih' σ r r' A1 A2 R1 R2 rfl hA1 hA2 hR1 hR2
      refine .coh_exp hTarget fun ρ => ?_
      obtain ⟨v1, v2, hs1, hs2, hv1, ihv1, hv2, ihv2⟩ := hexp ρ
      by_cases hrrρ : r.subst ρ = r'.subst ρ
      · have hEqSub : DSub.comp ρ (DSub.comp (DSub.single r) σ) = DSub.comp ρ (DSub.comp (DSub.single r') σ) := by
          rw [dsub_comp_single_lift_eq, dsub_comp_single_lift_eq, hrrρ]
        have hRefl1 := coeQuot_refl_res hAv hRv ρ (A := A1) (R := R1) hrrρ (by rw [← hEqSub]; exact (hu'.res hAv hRv ρ).refl_left)
        have hRefl2 := coeQuot_refl_res hAv hRv ρ (A := A2) (R := R2) hrrρ (by rw [← hEqSub]; exact (hu'.res hAv hRv ρ).refl_right)
        rw [hEqSub] at hv1 hv2
        exact .mk ((Steps.single (.coeQuot_refl _ _ _ _ _ hrrρ)).trans hs1)
          ((Steps.single (.coeQuot_refl _ _ _ _ _ hrrρ)).trans hs2)
          (hv1.trans hRefl1.sym) (hv2.trans hRefl2.sym)
      · have hA1_2 : SemTyAt S l A1 (A20.dsubst σ) (RA.res σ) := semTyAt_trans hA1 (semTyAt_dsubst σ hA0)
        have hA2_1 : SemTyAt S l A2 (A10.dsubst σ) (RA.res σ) := semTyAt_trans hA2 (semTyAt_dsubst σ (semTyAt_sym hA0))
        have h1 := ihv1 (DSub.comp (DSub.lift ρ) σ) (r.subst ρ) (r'.subst ρ)
          (A1.dsubst (DSub.lift ρ)) (A1.dsubst (DSub.lift ρ))
          (R1.dsubst (DSub.lift ρ)) (R1.dsubst (DSub.lift ρ))
          (dsub_comp_single_lift_eq ρ σ r)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift ρ) hA1)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift ρ) hA1_2)
          (hR_lift ρ hR1) (hR_lift ρ (hR1_to_2 hR1))
        have h2 := ihv2 (DSub.comp (DSub.lift ρ) σ) (r.subst ρ) (r'.subst ρ)
          (A2.dsubst (DSub.lift ρ)) (A2.dsubst (DSub.lift ρ))
          (R2.dsubst (DSub.lift ρ)) (R2.dsubst (DSub.lift ρ))
          (dsub_comp_single_lift_eq ρ σ r)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift ρ) hA2_1)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift ρ) hA2)
          (hR_lift ρ (hR2_to_1 hR2)) (hR_lift ρ hR2)
        rw [← dsub_comp_single_lift_eq] at h1 h2
        exact .mk (steps_coeQuot hrrρ hs1) (steps_coeQuot hrrρ hs2) h1 h2
    · -- sym
      intro _ _ _ _ _ ih σ r r' A1 A2 R1 R2 hψ hA1 hA2 hR1 hR2
      have hA1_2 : SemTyAt S l A1 (A20.dsubst σ) (RA.res σ) := semTyAt_trans hA1 (semTyAt_dsubst σ hA0)
      have hA2_1 : SemTyAt S l A2 (A10.dsubst σ) (RA.res σ) := semTyAt_trans hA2 (semTyAt_dsubst σ (semTyAt_sym hA0))
      exact (ih σ r r' A2 A1 R2 R1 hψ hA2_1 hA1_2 (hR2_to_1 hR2) (hR1_to_2 hR1)).sym
    · -- trans
      intro _ _ _ _ _ _ _ ih1 ih2 σ r r' A1 A2 R1 R2 hψ hA1 hA2 hR1 hR2
      have hA2_1 : SemTyAt S l A2 (A10.dsubst σ) (RA.res σ) := semTyAt_trans hA2 (semTyAt_dsubst σ (semTyAt_sym hA0))
      exact (ih1 σ r r' A1 A2 R1 R2 hψ hA1 hA2 hR1 hR2).trans
        (ih2 σ r r' A2 A2 R2 R2 hψ hA2_1 hA2 (hR2_to_1 hR2) hR2)
  exact hGen hb σ r r' A1 A2 R1 R2 rfl hA1 hA2 hR1 hR2

theorem coeQuot_quotTrunc_eq {S : Sig} {l d k : Nat} {A10 A20 : Ty d 0} {R10 R20 : Ty d 2}
    {RA : CubPer d} {RR : RelPer d}
    (hA0 : SemTyAt S l A10 A20 RA) (hKA0 : KanTy S l A10 A20 RA)
    (hR0 : ∀ {m : Nat} (ψ : DSub m d) {a01 a02 a11 a12 : Tm m 0},
      RA.rel ψ a01 a02 → RA.rel ψ a11 a12 →
      SemTyAt S l ((R10.dsubst ψ).tsubst2 a01 a11) ((R20.dsubst ψ).tsubst2 a02 a12) (RR.at ψ a01 a11))
    (hKR0 : ∀ {m : Nat} (ψ : DSub m d) {a01 a02 a11 a12 : Tm m 0},
      RA.rel ψ a01 a02 → RA.rel ψ a11 a12 →
      KanTy S l ((R10.dsubst ψ).tsubst2 a01 a11) ((R20.dsubst ψ).tsubst2 a02 a12) (RR.at ψ a01 a11))
    {σ : DSub (k + 1) d} {A : Ty (k + 1) 0} {R : Ty (k + 1) 2}
    (hA : SemTyAt S l A (A10.dsubst σ) (RA.res σ))
    (hR : ∀ {m : Nat} (ψ : DSub m (k + 1)) {a01 a02 a11 a12 : Tm m 0},
      RA.rel (DSub.comp ψ σ) a01 a02 → RA.rel (DSub.comp ψ σ) a11 a12 →
      SemTyAt S l ((R.dsubst ψ).tsubst2 a01 a11) ((R10.dsubst (DSub.comp ψ σ)).tsubst2 a02 a12)
        (RR.at (DSub.comp ψ σ) a01 a11))
    (t0 t1 r s : Dim k) {x y p q : Tm k 0}
    (hx : QuotRel S RA RR (DSub.comp (DSub.single t0) σ) x x)
    (hy : QuotRel S RA RR (DSub.comp (DSub.single t0) σ) y y)
    (hp : ∀ {m : Nat} (τ : DSub m k) (u : Dim m),
      QuotRel S RA RR (DSub.comp τ (DSub.comp (DSub.single t0) σ)) (.papp (p.dsubst τ) u) (.papp (p.dsubst τ) u))
    (hp0 : ∀ {m : Nat} (τ : DSub m k),
      QuotRel S RA RR (DSub.comp τ (DSub.comp (DSub.single t0) σ)) (.papp (p.dsubst τ) .zero) (x.dsubst τ))
    (hp1 : ∀ {m : Nat} (τ : DSub m k),
      QuotRel S RA RR (DSub.comp τ (DSub.comp (DSub.single t0) σ)) (.papp (p.dsubst τ) .one) (y.dsubst τ))
    (hq : ∀ {m : Nat} (τ : DSub m k) (u : Dim m),
      QuotRel S RA RR (DSub.comp τ (DSub.comp (DSub.single t0) σ)) (.papp (q.dsubst τ) u) (.papp (q.dsubst τ) u))
    (hq0 : ∀ {m : Nat} (τ : DSub m k),
      QuotRel S RA RR (DSub.comp τ (DSub.comp (DSub.single t0) σ)) (.papp (q.dsubst τ) .zero) (x.dsubst τ))
    (hq1 : ∀ {m : Nat} (τ : DSub m k),
      QuotRel S RA RR (DSub.comp τ (DSub.comp (DSub.single t0) σ)) (.papp (q.dsubst τ) .one) (y.dsubst τ)) :
    QuotRel S RA RR (DSub.comp (DSub.single t1) σ)
      (.coeQuot A R t0 t1 (.quotTrunc x y p q r s))
      (coeQuotTruncReduct A R t0 t1 x y p q r s) := by
  have hAv := semTyAt_valid hA0
  have hRv : ∀ {m : Nat} {ψ : DSub m d} {a0 a1 : Tm m 0},
      RA.rel ψ a0 a0 → RA.rel ψ a1 a1 → PerValid S (RR.at ψ a0 a1) :=
    fun ha0 ha1 => semTyAt_valid (hR0 _ ha0 ha1)
  have hA2 : SemTyAt S l A (A20.dsubst σ) (RA.res σ) := semTyAt_trans hA (semTyAt_dsubst σ hA0)
  have hR2 : ∀ {m : Nat} (ψ : DSub m (k + 1)) {a01 a02 a11 a12 : Tm m 0},
      RA.rel (DSub.comp ψ σ) a01 a02 → RA.rel (DSub.comp ψ σ) a11 a12 →
      SemTyAt S l ((R.dsubst ψ).tsubst2 a01 a11) ((R20.dsubst (DSub.comp ψ σ)).tsubst2 a02 a12)
        (RR.at (DSub.comp ψ σ) a01 a11) := fun {_} ψ {_ _ _ _} ha0 ha1 =>
    semTyAt_trans (hR ψ (hAv.refl_left ha0) (hAv.refl_left ha1)) (hR0 _ ha0 ha1)
  have hCoeLift : ∀ {m : Nat} (τ : DSub m k) {u1 u2 : Tm m 0},
      QuotRel S RA RR (DSub.comp τ (DSub.comp (DSub.single t0) σ)) u1 u2 →
      QuotRel S RA RR (DSub.comp τ (DSub.comp (DSub.single t1) σ))
        (.coeQuot (A.dsubst (DSub.lift τ)) (R.dsubst (DSub.lift τ)) (t0.subst τ) (t1.subst τ) u1)
        (.coeQuot (A.dsubst (DSub.lift τ)) (R.dsubst (DSub.lift τ)) (t0.subst τ) (t1.subst τ) u2) := by
    intro m τ u1 u2 hu
    rw [dsub_comp_single_lift_eq]
    exact coeQuot_ok hA0 hKA0 hR0 hKR0
      (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA)
      (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA2)
      (fun {_} ψ {_ _ _ _} ha0 ha1 => by rw [Ty.dsubst_comp, DSub.comp_assoc]; exact hR (DSub.comp ψ (DSub.lift τ)) (by rwa [← DSub.comp_assoc]) (by rwa [← DSub.comp_assoc]))
      (fun {_} ψ {_ _ _ _} ha0 ha1 => by rw [Ty.dsubst_comp, DSub.comp_assoc]; exact hR2 (DSub.comp ψ (DSub.lift τ)) (by rwa [← DSub.comp_assoc]) (by rwa [← DSub.comp_assoc]))
      (t0.subst τ) (t1.subst τ) (by rwa [← dsub_comp_single_lift_eq])
  exact coeQuot_quotTrunc_step_left hAv hRv t0 t1 r s hx hy hp hp0 hp1 hq hq0 hq1
    (coeQuot_ok hA0 hKA0 hR0 hKR0 hA hA2 hR hR2 t0 t1 hx)
    (coeQuot_ok hA0 hKA0 hR0 hKR0 hA hA2 hR hR2 t0 t1 hy)
    (fun τ u => hCoeLift τ (hp τ u))
    (fun τ => by simpa only [Tm.dsubst, Ty.dsubst] using hCoeLift τ (hp0 τ))
    (fun τ => by simpa only [Tm.dsubst, Ty.dsubst] using hCoeLift τ (hp1 τ))
    (fun τ u => hCoeLift τ (hq τ u))
    (fun τ => by simpa only [Tm.dsubst, Ty.dsubst] using hCoeLift τ (hq0 τ))
    (fun τ => by simpa only [Tm.dsubst, Ty.dsubst] using hCoeLift τ (hq1 τ))

theorem coeQuot_fhcom_eq {S : Sig} {l d k : Nat} {A10 A20 : Ty d 0} {R10 R20 : Ty d 2}
    {RA : CubPer d} {RR : RelPer d}
    (hA0 : SemTyAt S l A10 A20 RA) (hKA0 : KanTy S l A10 A20 RA)
    (hR0 : ∀ {m : Nat} (ψ : DSub m d) {a01 a02 a11 a12 : Tm m 0},
      RA.rel ψ a01 a02 → RA.rel ψ a11 a12 →
      SemTyAt S l ((R10.dsubst ψ).tsubst2 a01 a11) ((R20.dsubst ψ).tsubst2 a02 a12) (RR.at ψ a01 a11))
    (hKR0 : ∀ {m : Nat} (ψ : DSub m d) {a01 a02 a11 a12 : Tm m 0},
      RA.rel ψ a01 a02 → RA.rel ψ a11 a12 →
      KanTy S l ((R10.dsubst ψ).tsubst2 a01 a11) ((R20.dsubst ψ).tsubst2 a02 a12) (RR.at ψ a01 a11))
    {σ : DSub (k + 1) d} {A : Ty (k + 1) 0} {R : Ty (k + 1) 2} {X : Ty k 0} {Y : Ty k 2}
    (hA : SemTyAt S l A (A10.dsubst σ) (RA.res σ))
    (hR : ∀ {m : Nat} (ψ : DSub m (k + 1)) {a01 a02 a11 a12 : Tm m 0},
      RA.rel (DSub.comp ψ σ) a01 a02 → RA.rel (DSub.comp ψ σ) a11 a12 →
      SemTyAt S l ((R.dsubst ψ).tsubst2 a01 a11) ((R10.dsubst (DSub.comp ψ σ)).tsubst2 a02 a12)
        (RR.at (DSub.comp ψ σ) a01 a11))
    (r r' s s' : Dim k) (φ : Cof k) (t : Tm (k + 1) 0) (c : Tm k 0)
    (ht : ∀ {m : Nat} (τ : DSub m k) (u : Dim m), CofSat τ φ →
      QuotRel S RA RR (DSub.comp τ (DSub.comp (DSub.single r) σ))
        (t.dsubst (dsubExt τ u)) (t.dsubst (dsubExt τ u)))
    (hc : QuotRel S RA RR (DSub.comp (DSub.single r) σ) c c)
    (hbd : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ →
      QuotRel S RA RR (DSub.comp τ (DSub.comp (DSub.single r) σ))
        ((t.dsubst1 s).dsubst τ) (c.dsubst τ)) :
    QuotRel S RA RR (DSub.comp (DSub.single r') σ)
      (.coeQuot A R r r' (.fhcom (.quot X Y) s s' φ t c))
      (coeQuotFhcomReduct A R r r' s s' φ t c) := by
  have hAv := semTyAt_valid hA0
  have hRv : ∀ {m : Nat} {ψ : DSub m d} {a0 a1 : Tm m 0},
      RA.rel ψ a0 a0 → RA.rel ψ a1 a1 → PerValid S (RR.at ψ a0 a1) :=
    fun ha0 ha1 => semTyAt_valid (hR0 _ ha0 ha1)
  have hA2 : SemTyAt S l A (A20.dsubst σ) (RA.res σ) := semTyAt_trans hA (semTyAt_dsubst σ hA0)
  have hR2 : ∀ {m : Nat} (ψ : DSub m (k + 1)) {a01 a02 a11 a12 : Tm m 0},
      RA.rel (DSub.comp ψ σ) a01 a02 → RA.rel (DSub.comp ψ σ) a11 a12 →
      SemTyAt S l ((R.dsubst ψ).tsubst2 a01 a11) ((R20.dsubst (DSub.comp ψ σ)).tsubst2 a02 a12)
        (RR.at (DSub.comp ψ σ) a01 a11) := fun {_} ψ {_ _ _ _} ha0 ha1 =>
    semTyAt_trans (hR ψ (hAv.refl_left ha0) (hAv.refl_left ha1)) (hR0 _ ha0 ha1)
  have hTubeW : ∀ {m : Nat} (τ : DSub m k) (u : Dim m), CofSat τ φ →
      QuotRel S RA RR (DSub.comp τ (DSub.comp (DSub.single r') σ))
        ((Tm.coeQuot (A.dsubst DSub.wk1) (R.dsubst DSub.wk1) r.dshift r'.dshift t).dsubst (dsubExt τ u))
        ((Tm.coeQuot (A.dsubst DSub.wk1) (R.dsubst DSub.wk1) r.dshift r'.dshift t).dsubst (dsubExt τ u)) := by
    intro m τ u hτ
    simp only [Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, dsub_lift_dsubExt_wk1, dim_dshift_dsubExt]
    rw [dsub_comp_single_lift_eq]
    exact coeQuot_ok hA0 hKA0 hR0 hKR0
      (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA)
      (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA2)
      (fun {_} ψ {_ _ _ _} ha0 ha1 => by rw [Ty.dsubst_comp, DSub.comp_assoc]; exact hR (DSub.comp ψ (DSub.lift τ)) (by rwa [← DSub.comp_assoc]) (by rwa [← DSub.comp_assoc]))
      (fun {_} ψ {_ _ _ _} ha0 ha1 => by rw [Ty.dsubst_comp, DSub.comp_assoc]; exact hR2 (DSub.comp ψ (DSub.lift τ)) (by rwa [← DSub.comp_assoc]) (by rwa [← DSub.comp_assoc]))
      (r.subst τ) (r'.subst τ) (by rw [← dsub_comp_single_lift_eq]; exact ht τ u hτ)
  have hCapW : QuotRel S RA RR (DSub.comp (DSub.single r') σ) (.coeQuot A R r r' c) (.coeQuot A R r r' c) :=
    coeQuot_ok hA0 hKA0 hR0 hKR0 hA hA2 hR hR2 r r' hc
  have hBdW : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ →
      QuotRel S RA RR (DSub.comp τ (DSub.comp (DSub.single r') σ))
        (((Tm.coeQuot (A.dsubst DSub.wk1) (R.dsubst DSub.wk1) r.dshift r'.dshift t).dsubst1 s).dsubst τ)
        ((Tm.coeQuot A R r r' c).dsubst τ) := by
    intro m τ hτ
    have hL : ((Tm.coeQuot (A.dsubst DSub.wk1) (R.dsubst DSub.wk1) r.dshift r'.dshift t).dsubst1 s).dsubst τ =
        .coeQuot (A.dsubst (DSub.lift τ)) (R.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) ((t.dsubst1 s).dsubst τ) := by
      simp only [Tm.dsubst1, Tm.dsubst_comp, Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, dsub_lift_single_wk1,
        DSub.comp_id, Dim.dshift, Dim.subst_comp, DSub.single_shift, Dim.subst_id]
    rw [hL, Tm.dsubst, Ty.dsubst, dsub_comp_single_lift_eq]
    exact coeQuot_ok hA0 hKA0 hR0 hKR0
      (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA)
      (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hA2)
      (fun {_} ψ {_ _ _ _} ha0 ha1 => by rw [Ty.dsubst_comp, DSub.comp_assoc]; exact hR (DSub.comp ψ (DSub.lift τ)) (by rwa [← DSub.comp_assoc]) (by rwa [← DSub.comp_assoc]))
      (fun {_} ψ {_ _ _ _} ha0 ha1 => by rw [Ty.dsubst_comp, DSub.comp_assoc]; exact hR2 (DSub.comp ψ (DSub.lift τ)) (by rwa [← DSub.comp_assoc]) (by rwa [← DSub.comp_assoc]))
      (r.subst τ) (r'.subst τ) (by rw [← dsub_comp_single_lift_eq]; exact hbd τ hτ)
  have hw := fhcom_quot_ok hAv hRv (A1 := A.dsubst1 r') (A2 := A.dsubst1 r')
    (R1 := R.dsubst1 r') (R2 := R.dsubst1 r') (r := s) (r' := s')
    (fun _ => Iff.rfl) hTubeW hCapW hBdW
  exact coeQuot_fhcom_step_left hAv hRv r r' s s' φ t c ht hc hbd hTubeW hCapW hBdW hw

/-! ## 4. Kan Composition (`comQuotReduct_ok` & `kanTy_quot`) -/

/-- Semantic congruence of `comQuotReduct` for any pair of semantically equal `(A, R)` lines. -/
theorem comQuotReduct_ok {S : Sig} {l d : Nat} {A10 A20 : Ty d 0} {R10 R20 : Ty d 2}
    {RA : CubPer d} {RR : RelPer d}
    (hA0 : SemTyAt S l A10 A20 RA) (hKA0 : KanTy S l A10 A20 RA)
    (hR0 : ∀ {m : Nat} (ψ : DSub m d) {a01 a02 a11 a12 : Tm m 0},
      RA.rel ψ a01 a02 → RA.rel ψ a11 a12 →
      SemTyAt S l ((R10.dsubst ψ).tsubst2 a01 a11) ((R20.dsubst ψ).tsubst2 a02 a12) (RR.at ψ a01 a11))
    (hKR0 : ∀ {m : Nat} (ψ : DSub m d) {a01 a02 a11 a12 : Tm m 0},
      RA.rel ψ a01 a02 → RA.rel ψ a11 a12 →
      KanTy S l ((R10.dsubst ψ).tsubst2 a01 a11) ((R20.dsubst ψ).tsubst2 a02 a12) (RR.at ψ a01 a11))
    {k : Nat} {σ : DSub (k + 1) d} {P1 P2 : Ty (k + 1) 0} {Q1 Q2 : Ty (k + 1) 2}
    (hP1 : SemTyAt S l P1 (A10.dsubst σ) (RA.res σ))
    (hP2 : SemTyAt S l P2 (A20.dsubst σ) (RA.res σ))
    (hQ1 : ∀ {m : Nat} (ψ : DSub m (k + 1)) {a01 a02 a11 a12 : Tm m 0},
      RA.rel (DSub.comp ψ σ) a01 a02 → RA.rel (DSub.comp ψ σ) a11 a12 →
      SemTyAt S l ((Q1.dsubst ψ).tsubst2 a01 a11) ((R10.dsubst (DSub.comp ψ σ)).tsubst2 a02 a12)
        (RR.at (DSub.comp ψ σ) a01 a11))
    (hQ2 : ∀ {m : Nat} (ψ : DSub m (k + 1)) {a01 a02 a11 a12 : Tm m 0},
      RA.rel (DSub.comp ψ σ) a01 a02 → RA.rel (DSub.comp ψ σ) a11 a12 →
      SemTyAt S l ((Q2.dsubst ψ).tsubst2 a01 a11) ((R20.dsubst (DSub.comp ψ σ)).tsubst2 a02 a12)
        (RR.at (DSub.comp ψ σ) a01 a11))
    (r r' : Dim k) (φ1 φ2 : Cof k) (t1 t2 : Tm (k + 1) 0) (b1 b2 : Tm k 0)
    (hφ : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 ↔ CofSat τ φ2)
    (ht : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
      QuotRel S RA RR (DSub.comp (DSub.lift τ) σ) (t1.dsubst (DSub.lift τ)) (t2.dsubst (DSub.lift τ)))
    (hb : QuotRel S RA RR (DSub.comp (DSub.single r) σ) b1 b2)
    (hbd : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
      QuotRel S RA RR (DSub.comp τ (DSub.comp (DSub.single r) σ)) ((t1.dsubst1 r).dsubst τ) (b1.dsubst τ)) :
    QuotRel S RA RR (DSub.comp (DSub.single r') σ)
      (comQuotReduct P1 Q1 r r' φ1 t1 b1) (comQuotReduct P2 Q2 r r' φ2 t2 b2) := by
  have hAv := semTyAt_valid hA0
  have hRv : ∀ {m : Nat} {ψ : DSub m d} {a0 a1 : Tm m 0},
      RA.rel ψ a0 a0 → RA.rel ψ a1 a1 → PerValid S (RR.at ψ a0 a1) :=
    fun ha0 ha1 => semTyAt_valid (hR0 _ ha0 ha1)
  have hQ1_2 : ∀ {m : Nat} (ψ : DSub m (k + 1)) {a01 a02 a11 a12 : Tm m 0},
      RA.rel (DSub.comp ψ σ) a01 a02 → RA.rel (DSub.comp ψ σ) a11 a12 →
      SemTyAt S l ((Q1.dsubst ψ).tsubst2 a01 a11) ((R20.dsubst (DSub.comp ψ σ)).tsubst2 a02 a12)
        (RR.at (DSub.comp ψ σ) a01 a11) := fun {_} ψ {_ _ _ _} ha0 ha1 =>
    semTyAt_trans (hQ1 ψ (hAv.refl_left ha0) (hAv.refl_left ha1)) (hR0 _ ha0 ha1)
  refine fhcom_quot_ok hAv hRv hφ ?_ (coeQuot_ok hA0 hKA0 hR0 hKR0 hP1 hP2 hQ1 hQ2 r r' hb) ?_
  · intro m τ s hτ
    simp only [Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, dsub_lift_dsubExt_wk1, Dim.subst_var, dsubExt,
      DSub.comp, dim_dshift_dsubExt]
    rw [dsub_comp_single_lift_eq]
    have ht_s : QuotRel S RA RR (DSub.comp (DSub.single s) (DSub.comp (DSub.lift τ) σ))
        (t1.dsubst (dsubExt τ s)) (t2.dsubst (dsubExt τ s)) := by
      have h0 := (ht τ hτ).res hAv hRv (DSub.single s)
      have hEq1 : DSub.comp (DSub.single s) (DSub.lift τ) = dsubExt τ s := by
        rw [← dsubExt_id, dsubExt_comp_lift, DSub.id_comp]
      rw [Tm.dsubst_comp, Tm.dsubst_comp, hEq1] at h0
      exact h0
    exact coeQuot_ok hA0 hKA0 hR0 hKR0
      (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hP1)
      (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hP2)
      (fun {_} ψ {_ _ _ _} ha0 ha1 => by rw [Ty.dsubst_comp, DSub.comp_assoc]; exact hQ1 (DSub.comp ψ (DSub.lift τ)) (by rwa [← DSub.comp_assoc]) (by rwa [← DSub.comp_assoc]))
      (fun {_} ψ {_ _ _ _} ha0 ha1 => by rw [Ty.dsubst_comp, DSub.comp_assoc]; exact hQ2 (DSub.comp ψ (DSub.lift τ)) (by rwa [← DSub.comp_assoc]) (by rwa [← DSub.comp_assoc]))
      s (r'.subst τ) ht_s
  · intro m τ hτ
    have hL : ((Tm.coeQuot (P1.dsubst DSub.wk1) (Q1.dsubst DSub.wk1) (.var 0) r'.dshift t1).dsubst1 r).dsubst τ =
        .coeQuot (P1.dsubst (DSub.lift τ)) (Q1.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) ((t1.dsubst1 r).dsubst τ) := by
      simp only [Tm.dsubst1, Tm.dsubst_comp, Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, dsub_lift_single_wk1,
        DSub.comp_id, Dim.subst_var, DSub.single, Fin.cases_zero, Dim.dshift, Dim.subst_comp,
        DSub.single_shift, Dim.subst_id]
    rw [hL, Tm.dsubst, Ty.dsubst, dsub_comp_single_lift_eq]
    have hP1_2 : SemTyAt S l P1 (A20.dsubst σ) (RA.res σ) := semTyAt_trans hP1 (semTyAt_dsubst σ hA0)
    exact coeQuot_ok hA0 hKA0 hR0 hKR0
      (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hP1)
      (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hP1_2)
      (fun {_} ψ {_ _ _ _} ha0 ha1 => by rw [Ty.dsubst_comp, DSub.comp_assoc]; exact hQ1 (DSub.comp ψ (DSub.lift τ)) (by rwa [← DSub.comp_assoc]) (by rwa [← DSub.comp_assoc]))
      (fun {_} ψ {_ _ _ _} ha0 ha1 => by rw [Ty.dsubst_comp, DSub.comp_assoc]; exact hQ1_2 (DSub.comp ψ (DSub.lift τ)) (by rwa [← DSub.comp_assoc]) (by rwa [← DSub.comp_assoc]))
      (r.subst τ) (r'.subst τ) (by rw [← dsub_comp_single_lift_eq]; exact hbd τ hτ)

/-- `Quot A R` is `KanTy` given `KanTy` on `A` and on `R`. -/
theorem kanTy_quot {S : Sig} {l d : Nat} {T1 T2 A10 A20 : Ty d 0} {R10 R20 : Ty d 2}
    {RA : CubPer d} {RR : RelPer d}
    (hA0 : SemTyAt S l A10 A20 RA) (hKA0 : KanTy S l A10 A20 RA)
    (hR0 : ∀ {m : Nat} (ψ : DSub m d) {a01 a02 a11 a12 : Tm m 0},
      RA.rel ψ a01 a02 → RA.rel ψ a11 a12 →
      SemTyAt S l ((R10.dsubst ψ).tsubst2 a01 a11) ((R20.dsubst ψ).tsubst2 a02 a12) (RR.at ψ a01 a11))
    (hKR0 : ∀ {m : Nat} (ψ : DSub m d) {a01 a02 a11 a12 : Tm m 0},
      RA.rel ψ a01 a02 → RA.rel ψ a11 a12 →
      KanTy S l ((R10.dsubst ψ).tsubst2 a01 a11) ((R20.dsubst ψ).tsubst2 a02 a12) (RR.at ψ a01 a11))
    (hBr : ∀ {k : Nat} (ψ : DSub k d), ∃ X1 X2 Y1 Y2,
      TySteps S (T1.dsubst ψ) (.quot X1 Y1) ∧ TySteps S (T2.dsubst ψ) (.quot X2 Y2) ∧
      SemTyAt S l X1 (A10.dsubst ψ) (RA.res ψ) ∧ SemTyAt S l X2 (A20.dsubst ψ) (RA.res ψ) ∧
      (∀ {m : Nat} (τ : DSub m k) {a01 a02 a11 a12 : Tm m 0},
        RA.rel (DSub.comp τ ψ) a01 a02 → RA.rel (DSub.comp τ ψ) a11 a12 →
        SemTyAt S l ((Y1.dsubst τ).tsubst2 a01 a11) ((R10.dsubst (DSub.comp τ ψ)).tsubst2 a02 a12)
          (RR.at (DSub.comp τ ψ) a01 a11)) ∧
      (∀ {m : Nat} (τ : DSub m k) {a01 a02 a11 a12 : Tm m 0},
        RA.rel (DSub.comp τ ψ) a01 a02 → RA.rel (DSub.comp τ ψ) a11 a12 →
        SemTyAt S l ((Y2.dsubst τ).tsubst2 a01 a11) ((R20.dsubst (DSub.comp τ ψ)).tsubst2 a02 a12)
          (RR.at (DSub.comp τ ψ) a01 a11))) :
    KanTy S l T1 T2 (QuotPer S RA RR) := by
  have hAv := semTyAt_valid hA0
  have hRv : ∀ {m : Nat} {ψ : DSub m d} {a0 a1 : Tm m 0},
      RA.rel ψ a0 a0 → RA.rel ψ a1 a1 → PerValid S (RR.at ψ a0 a1) :=
    fun ha0 ha1 => semTyAt_valid (hR0 _ ha0 ha1)
  have hQv := perValid_quot hAv hRv
  intro k σ A1 A2 hA1 hA2 r r' φ1 φ2 t1 t2 b1 b2 hφ ht hb hbd
  have hHead1 : ∀ {m : Nat} (ψ : DSub m (k + 1)), ∃ (P1 : Ty m 0) (Q1 : Ty m 2),
      TySteps S (A1.dsubst ψ) (.quot P1 Q1) ∧
      SemTyAt S l P1 (A10.dsubst (DSub.comp ψ σ)) (RA.res (DSub.comp ψ σ)) ∧
      (∀ {p : Nat} (τ : DSub p m) {a01 a02 a11 a12 : Tm p 0},
        RA.rel (DSub.comp τ (DSub.comp ψ σ)) a01 a02 → RA.rel (DSub.comp τ (DSub.comp ψ σ)) a11 a12 →
        SemTyAt S l ((Q1.dsubst τ).tsubst2 a01 a11) ((R10.dsubst (DSub.comp τ (DSub.comp ψ σ))).tsubst2 a02 a12)
          (RR.at (DSub.comp τ (DSub.comp ψ σ)) a01 a11)) := by
    intro m ψ
    obtain ⟨X1, _, Y1, _, hT1, _, hX1, _, hY1, _⟩ := hBr (DSub.comp ψ σ)
    have hA1ψ : SemTyAt S l (A1.dsubst ψ) (T1.dsubst (DSub.comp ψ σ))
        (QuotPer S (RA.res (DSub.comp ψ σ)) (RR.res (DSub.comp ψ σ))) := by
      simpa only [quotPer_res, Ty.dsubst_comp, CubPer.res_comp, RelPer.res_comp] using semTyAt_dsubst ψ hA1
    obtain ⟨P1, Q1, hP1s, hP1X, hQ1Y⟩ := semTyAt_head_quot hA1ψ hT1 (semTyAt_refl_left hX1)
      (fun {_} τ {_ _} ha0 ha1 => by
        rw [RelPer.res_at]
        exact semTyAt_refl_left (hY1 τ ha0 ha1))
    refine ⟨P1, Q1, hP1s, semTyAt_trans hP1X hX1, fun {_} τ {_ _ _ _} ha0 ha1 => ?_⟩
    have h0 := hQ1Y τ (hAv.refl_left ha0) (hAv.refl_left ha1)
    rw [RelPer.res_at] at h0
    exact semTyAt_trans h0 (hY1 τ ha0 ha1)
  have hHead2 : ∀ {m : Nat} (ψ : DSub m (k + 1)), ∃ (P2 : Ty m 0) (Q2 : Ty m 2),
      TySteps S (A2.dsubst ψ) (.quot P2 Q2) ∧
      SemTyAt S l P2 (A20.dsubst (DSub.comp ψ σ)) (RA.res (DSub.comp ψ σ)) ∧
      (∀ {p : Nat} (τ : DSub p m) {a01 a02 a11 a12 : Tm p 0},
        RA.rel (DSub.comp τ (DSub.comp ψ σ)) a01 a02 → RA.rel (DSub.comp τ (DSub.comp ψ σ)) a11 a12 →
        SemTyAt S l ((Q2.dsubst τ).tsubst2 a01 a11) ((R20.dsubst (DSub.comp τ (DSub.comp ψ σ))).tsubst2 a02 a12)
          (RR.at (DSub.comp τ (DSub.comp ψ σ)) a01 a11)) := by
    intro m ψ
    obtain ⟨_, X2, _, Y2, _, hT2, _, hX2, _, hY2⟩ := hBr (DSub.comp ψ σ)
    have hA2ψ : SemTyAt S l (A2.dsubst ψ) (T2.dsubst (DSub.comp ψ σ))
        (QuotPer S (RA.res (DSub.comp ψ σ)) (RR.res (DSub.comp ψ σ))) := by
      simpa only [quotPer_res, Ty.dsubst_comp, CubPer.res_comp, RelPer.res_comp] using semTyAt_dsubst ψ hA2
    obtain ⟨P2, Q2, hP2s, hP2X, hQ2Y⟩ := semTyAt_head_quot hA2ψ hT2 (semTyAt_refl_left hX2)
      (fun {_} τ {_ _} ha0 ha1 => by
        rw [RelPer.res_at]
        exact semTyAt_refl_left (hY2 τ ha0 ha1))
    refine ⟨P2, Q2, hP2s, semTyAt_trans hP2X hX2, fun {_} τ {_ _ _ _} ha0 ha1 => ?_⟩
    have h0 := hQ2Y τ (hAv.refl_left ha0) (hAv.refl_left ha1)
    rw [RelPer.res_at] at h0
    exact semTyAt_trans h0 (hY2 τ ha0 ha1)
  refine com_from_reduct (RA := (QuotPer S RA RR).res σ) (hQv.res_valid σ) hφ
    (fun τ hτ => ht τ hτ) hb
    (fun τ hτ => by rw [CubPer.res_rel, ← DSub.comp_assoc]; exact hbd τ hτ) fun hrr hφ0 => ?_
  obtain ⟨P1, Q1, _, hP1, hQ1⟩ := hHead1 DSub.id
  obtain ⟨P2, Q2, _, hP2, hQ2⟩ := hHead2 DSub.id
  rw [DSub.id_comp] at hP1 hP2
  have hQ1' : ∀ {m : Nat} (ψ : DSub m (k + 1)) {a01 a02 a11 a12 : Tm m 0},
      RA.rel (DSub.comp ψ σ) a01 a02 → RA.rel (DSub.comp ψ σ) a11 a12 →
      SemTyAt S l ((Q1.dsubst ψ).tsubst2 a01 a11) ((R10.dsubst (DSub.comp ψ σ)).tsubst2 a02 a12)
        (RR.at (DSub.comp ψ σ) a01 a11) := fun {_} ψ {_ _ _ _} ha0 ha1 => by
    simpa only [DSub.id_comp] using hQ1 ψ (by rwa [DSub.id_comp]) (by rwa [DSub.id_comp])
  have hQ2' : ∀ {m : Nat} (ψ : DSub m (k + 1)) {a01 a02 a11 a12 : Tm m 0},
      RA.rel (DSub.comp ψ σ) a01 a02 → RA.rel (DSub.comp ψ σ) a11 a12 →
      SemTyAt S l ((Q2.dsubst ψ).tsubst2 a01 a11) ((R20.dsubst (DSub.comp ψ σ)).tsubst2 a02 a12)
        (RR.at (DSub.comp ψ σ) a01 a11) := fun {_} ψ {_ _ _ _} ha0 ha1 => by
    simpa only [DSub.id_comp] using hQ2 ψ (by rwa [DSub.id_comp]) (by rwa [DSub.id_comp])
  let w1 := comQuotReduct P1 Q1 r r' φ1 t1 b1
  let w2 := comQuotReduct P2 Q2 r r' φ2 t2 b2
  have hw : QuotRel S RA RR (DSub.comp (DSub.single r') σ) w1 w2 :=
    comQuotReduct_ok hA0 hKA0 hR0 hKR0 hP1 hP2 hQ1' hQ2' r r' φ1 φ2 t1 t2 b1 b2 hφ ht hb hbd
  have hbd2 : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
      QuotRel S RA RR (DSub.comp τ (DSub.comp (DSub.single r) σ)) ((t2.dsubst1 r).dsubst τ) (b2.dsubst τ) := by
    intro m τ hτ
    have ht12 := (ht τ hτ).res hAv hRv (DSub.single (r.subst τ))
    have hEq1 : (t1.dsubst (DSub.lift τ)).dsubst (DSub.single (r.subst τ)) = (t1.dsubst1 r).dsubst τ := by
      simp only [Tm.dsubst1, Tm.dsubst_comp, dsub_single_comp_lift]
    have hEq2 : (t2.dsubst (DSub.lift τ)).dsubst (DSub.single (r.subst τ)) = (t2.dsubst1 r).dsubst τ := by
      simp only [Tm.dsubst1, Tm.dsubst_comp, dsub_single_comp_lift]
    rw [hEq1, hEq2, ← dsub_comp_single_lift_eq] at ht12
    exact ht12.sym.trans ((hbd τ hτ).trans (hb.res hAv hRv τ))
  refine ⟨w1, w2, hw, fun {m} τ hrrτ => ?_, fun {m} τ hφτ => ?_, fun {m} τ hrrτ hφτ => ?_⟩
  · -- r[τ] = r'[τ]
    have hEqSub : DSub.comp τ (DSub.comp (DSub.single r) σ) = DSub.comp τ (DSub.comp (DSub.single r') σ) := by
      rw [dsub_comp_single_lift_eq, dsub_comp_single_lift_eq, hrrτ]
    have h1 : QuotRel S RA RR (DSub.comp τ (DSub.comp (DSub.single r') σ)) (b1.dsubst τ) (w1.dsubst τ) := by
      rw [comQuotReduct_dsubst]
      have hRefl := coeQuot_refl_res hAv hRv τ (A := P1) (R := Q1) hrrτ (by rw [← hEqSub]; exact (hb.res hAv hRv τ).refl_left)
      have hFh := fhcom_quot_refl_eq hAv hRv
        (A := (P1.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ))
        (R := (Q1.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ))
        (φ := φ1.dsubst τ)
        (t := .coeQuot ((P1.dsubst (DSub.lift τ)).dsubst DSub.wk1) ((Q1.dsubst (DSub.lift τ)).dsubst DSub.wk1)
          (.var 0) (r'.subst τ).dshift (t1.dsubst (DSub.lift τ)))
        hrrτ hRefl.refl_left
      exact (hFh.trans hRefl).sym
    have h2 : QuotRel S RA RR (DSub.comp τ (DSub.comp (DSub.single r') σ)) (b2.dsubst τ) (w2.dsubst τ) := by
      rw [comQuotReduct_dsubst]
      have hRefl := coeQuot_refl_res hAv hRv τ (A := P2) (R := Q2) hrrτ (by rw [← hEqSub]; exact (hb.res hAv hRv τ).refl_right)
      have hFh := fhcom_quot_refl_eq hAv hRv
        (A := (P2.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ))
        (R := (Q2.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ))
        (φ := φ2.dsubst τ)
        (t := .coeQuot ((P2.dsubst (DSub.lift τ)).dsubst DSub.wk1) ((Q2.dsubst (DSub.lift τ)).dsubst DSub.wk1)
          (.var 0) (r'.subst τ).dshift (t2.dsubst (DSub.lift τ)))
        hrrτ hRefl.refl_left
      exact (hFh.trans hRefl).sym
    rw [CubPer.res_rel, CubPer.res_rel, ← DSub.comp_assoc]
    exact ⟨h1, h2⟩
  · -- CofSat τ φ1
    have hφτ2 := (hφ τ).mp hφτ
    have hFaceSide : ∀ (P : Ty (k + 1) 0) (Q : Ty (k + 1) 2) (φ : Cof k) (t : Tm (k + 1) 0) (b : Tm k 0),
        CofSat τ φ →
        QuotRel S RA RR (DSub.comp τ (DSub.comp (DSub.single r') σ))
          ((t.dsubst1 r').dsubst τ) ((t.dsubst1 r').dsubst τ) →
        (∀ {p : Nat} (ρ : DSub p m), (r.subst τ).subst ρ = (r'.subst τ).subst ρ →
          QuotRel S RA RR (DSub.comp ρ (DSub.comp τ (DSub.comp (DSub.single r') σ)))
            ((b.dsubst τ).dsubst ρ) (((t.dsubst1 r').dsubst τ).dsubst ρ)) →
        QuotRel S RA RR (DSub.comp τ (DSub.comp (DSub.single r') σ))
          ((t.dsubst1 r').dsubst τ) ((comQuotReduct P Q r r' φ t b).dsubst τ) := by
      intro P Q φ t b hφSat htr' hbdSide
      rw [comQuotReduct_dsubst]
      have hSubEq :
          ((Tm.coeQuot ((P.dsubst (DSub.lift τ)).dsubst DSub.wk1) ((Q.dsubst (DSub.lift τ)).dsubst DSub.wk1)
            (.var 0) (r'.subst τ).dshift (t.dsubst (DSub.lift τ))).dsubst1 (r'.subst τ)) =
          .coeQuot (P.dsubst (DSub.lift τ)) (Q.dsubst (DSub.lift τ)) (r'.subst τ) (r'.subst τ)
            ((t.dsubst1 r').dsubst τ) := by
        simp only [Tm.dsubst1, Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, dsub_lift_single_comp_wk1,
          Dim.subst_var, DSub.single, Fin.cases_zero, Dim.dshift, Dim.subst_comp,
          dsub_single_comp_shift_comp, Tm.dsubst_comp, dsub_single_comp_lift]
      have hCoeT : QuotRel S RA RR (DSub.comp τ (DSub.comp (DSub.single r') σ))
          (.coeQuot (P.dsubst (DSub.lift τ)) (Q.dsubst (DSub.lift τ)) (r'.subst τ) (r'.subst τ)
            ((t.dsubst1 r').dsubst τ))
          ((t.dsubst1 r').dsubst τ) := by
        have h0 := coeQuot_refl_eq hAv hRv
          (σ := DSub.comp (DSub.lift τ) σ) (A := P.dsubst (DSub.lift τ)) (R := Q.dsubst (DSub.lift τ)) rfl
          (by rw [← dsub_comp_single_lift_eq]; exact htr')
        rwa [← dsub_comp_single_lift_eq] at h0
      have hFh := fhcom_quot_face_eq hAv hRv
        (A := (P.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ))
        (R := (Q.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ))
        (r := r.subst τ) (r' := r'.subst τ) (φ := φ.dsubst τ)
        (t := .coeQuot ((P.dsubst (DSub.lift τ)).dsubst DSub.wk1) ((Q.dsubst (DSub.lift τ)).dsubst DSub.wk1)
          (.var 0) (r'.subst τ).dshift (t.dsubst (DSub.lift τ)))
        (a := .coeQuot (P.dsubst (DSub.lift τ)) (Q.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (b.dsubst τ))
        ((cofSat_dsubst DSub.id τ φ).mpr (by rwa [DSub.id_comp]))
        (by rw [hSubEq]; exact hCoeT.refl_left)
        (fun {p} ρ hrrρ => by
          rw [hSubEq]
          have hbdρ := hbdSide ρ hrrρ
          have hReflB := coeQuot_refl_res hAv hRv (DSub.comp ρ τ) (A := P) (R := Q)
            (by simpa only [Dim.subst_comp] using hrrρ)
            (by simpa only [DSub.comp_assoc, Tm.dsubst_comp] using hbdρ.refl_left)
          have hReflB' : QuotRel S RA RR (DSub.comp ρ (DSub.comp τ (DSub.comp (DSub.single r') σ)))
              ((Tm.coeQuot (P.dsubst (DSub.lift τ)) (Q.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (b.dsubst τ)).dsubst ρ)
              ((b.dsubst τ).dsubst ρ) := by
            simpa only [Tm.dsubst, Ty.dsubst, Ty.dsubst_comp, DSub.lift_comp, Dim.subst_comp,
              Tm.dsubst_comp, DSub.comp_assoc] using hReflB
          exact hReflB'.trans (hbdρ.trans (hCoeT.res hAv hRv ρ).sym))
      rw [hSubEq] at hFh
      exact (hFh.trans hCoeT).sym
    have ht12r' : QuotRel S RA RR (DSub.comp τ (DSub.comp (DSub.single r') σ))
        ((t1.dsubst1 r').dsubst τ) ((t2.dsubst1 r').dsubst τ) := by
      have h0 := (ht τ hφτ).res hAv hRv (DSub.single (r'.subst τ))
      have hEq1 : (t1.dsubst (DSub.lift τ)).dsubst (DSub.single (r'.subst τ)) = (t1.dsubst1 r').dsubst τ := by
        simp only [Tm.dsubst1, Tm.dsubst_comp, dsub_single_comp_lift]
      have hEq2 : (t2.dsubst (DSub.lift τ)).dsubst (DSub.single (r'.subst τ)) = (t2.dsubst1 r').dsubst τ := by
        simp only [Tm.dsubst1, Tm.dsubst_comp, dsub_single_comp_lift]
      rw [hEq1, hEq2, ← dsub_comp_single_lift_eq] at h0
      exact h0
    rw [CubPer.res_rel, CubPer.res_rel, ← DSub.comp_assoc]
    refine ⟨hFaceSide P1 Q1 φ1 t1 b1 hφτ ht12r'.refl_left (fun ρ hrrρ => ?_),
            hFaceSide P2 Q2 φ2 t2 b2 hφτ2 ht12r'.refl_right (fun ρ hrrρ => ?_)⟩
    · have hsatρ := cofSat_mono ρ τ φ1 hφτ
      have h0 := hbd (DSub.comp ρ τ) hsatρ
      have hrr' : r.subst (DSub.comp ρ τ) = r'.subst (DSub.comp ρ τ) := by
        simpa only [Dim.subst_comp] using hrrρ
      have hEqS : DSub.comp (DSub.comp ρ τ) (DSub.comp (DSub.single r) σ) =
          DSub.comp ρ (DSub.comp τ (DSub.comp (DSub.single r') σ)) := by
        rw [dsub_comp_single_lift_eq, hrr', ← dsub_comp_single_lift_eq, ← DSub.comp_assoc]
      have hEqT : (t1.dsubst1 r).dsubst (DSub.comp ρ τ) = ((t1.dsubst1 r').dsubst τ).dsubst ρ := by
        simp only [Tm.dsubst1, Tm.dsubst_comp]
        rw [dsub_comp_single, hrr', ← dsub_comp_single, DSub.comp_assoc]
      rw [hEqS, hEqT, ← Tm.dsubst_comp] at h0
      exact h0.sym
    · have hsatρ := cofSat_mono ρ τ φ1 hφτ
      have h0 := hbd2 (DSub.comp ρ τ) hsatρ
      have hrr' : r.subst (DSub.comp ρ τ) = r'.subst (DSub.comp ρ τ) := by
        simpa only [Dim.subst_comp] using hrrρ
      have hEqS : DSub.comp (DSub.comp ρ τ) (DSub.comp (DSub.single r) σ) =
          DSub.comp ρ (DSub.comp τ (DSub.comp (DSub.single r') σ)) := by
        rw [dsub_comp_single_lift_eq, hrr', ← dsub_comp_single_lift_eq, ← DSub.comp_assoc]
      have hEqT : (t2.dsubst1 r).dsubst (DSub.comp ρ τ) = ((t2.dsubst1 r').dsubst τ).dsubst ρ := by
        simp only [Tm.dsubst1, Tm.dsubst_comp]
        rw [dsub_comp_single, hrr', ← dsub_comp_single, DSub.comp_assoc]
      rw [hEqS, hEqT, ← Tm.dsubst_comp] at h0
      exact h0.sym
  · -- Open face (`r[τ] ≠ r'[τ]`, `¬ CofSat τ φ1`)
    have hφτ2 : ¬ CofSat τ φ2 := fun hc => hφτ ((hφ τ).mpr hc)
    have hf1 := (cofEvalId_dsubst_false_iff τ φ1).mpr hφτ
    have hf2 := (cofEvalId_dsubst_false_iff τ φ2).mpr hφτ2
    obtain ⟨P1', Q1', hP1's, hP1'eq, hQ1'eq⟩ := hHead1 (DSub.lift τ)
    obtain ⟨P2', Q2', hP2's, hP2'eq, hQ2'eq⟩ := hHead2 (DSub.lift τ)
    have hs1 : Steps S (.com (A1.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ)
        (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ))
        (comQuotReduct P1' Q1' (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ)) :=
      (steps_com_ty hrrτ hf1 hP1's).trans (.single (.com_quot _ _ _ _ _ _ _ hrrτ hf1))
    have hs2 : Steps S (.com (A2.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ)
        (φ2.dsubst τ) (t2.dsubst (DSub.lift τ)) (b2.dsubst τ))
        (comQuotReduct P2' Q2' (r.subst τ) (r'.subst τ) (φ2.dsubst τ) (t2.dsubst (DSub.lift τ)) (b2.dsubst τ)) :=
      (steps_com_ty hrrτ hf2 hP2's).trans (.single (.com_quot _ _ _ _ _ _ _ hrrτ hf2))
    have hP1τ_2 : SemTyAt S l (P1.dsubst (DSub.lift τ)) (A20.dsubst (DSub.comp (DSub.lift τ) σ))
        (RA.res (DSub.comp (DSub.lift τ) σ)) := by
      have h0 := semTyAt_dsubst (DSub.lift τ) (semTyAt_trans hP1 (semTyAt_dsubst σ hA0))
      simpa only [Ty.dsubst_comp, CubPer.res_comp] using h0
    have hP2'_1 : SemTyAt S l P2' (A10.dsubst (DSub.comp (DSub.lift τ) σ))
        (RA.res (DSub.comp (DSub.lift τ) σ)) :=
      semTyAt_trans hP2'eq (semTyAt_dsubst (DSub.comp (DSub.lift τ) σ) (semTyAt_sym hA0))
    have hP2τ : SemTyAt S l (P2.dsubst (DSub.lift τ)) (A20.dsubst (DSub.comp (DSub.lift τ) σ))
        (RA.res (DSub.comp (DSub.lift τ) σ)) := by
      simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hP2
    have hQ1τ_2 : ∀ {p : Nat} (ψ : DSub p (m + 1)) {a01 a02 a11 a12 : Tm p 0},
        RA.rel (DSub.comp ψ (DSub.comp (DSub.lift τ) σ)) a01 a02 →
        RA.rel (DSub.comp ψ (DSub.comp (DSub.lift τ) σ)) a11 a12 →
        SemTyAt S l (((Q1.dsubst (DSub.lift τ)).dsubst ψ).tsubst2 a01 a11)
          ((R20.dsubst (DSub.comp ψ (DSub.comp (DSub.lift τ) σ))).tsubst2 a02 a12)
          (RR.at (DSub.comp ψ (DSub.comp (DSub.lift τ) σ)) a01 a11) := fun {_} ψ {_ _ _ _} ha0 ha1 => by
      rw [Ty.dsubst_comp, DSub.comp_assoc]
      exact semTyAt_trans (hQ1' (DSub.comp ψ (DSub.lift τ)) (by rw [← DSub.comp_assoc]; exact hAv.refl_left ha0)
        (by rw [← DSub.comp_assoc]; exact hAv.refl_left ha1)) (hR0 _ (by rwa [← DSub.comp_assoc]) (by rwa [← DSub.comp_assoc]))
    have hQ2'_1 : ∀ {p : Nat} (ψ : DSub p (m + 1)) {a01 a02 a11 a12 : Tm p 0},
        RA.rel (DSub.comp ψ (DSub.comp (DSub.lift τ) σ)) a01 a02 →
        RA.rel (DSub.comp ψ (DSub.comp (DSub.lift τ) σ)) a11 a12 →
        SemTyAt S l ((Q2'.dsubst ψ).tsubst2 a01 a11)
          ((R10.dsubst (DSub.comp ψ (DSub.comp (DSub.lift τ) σ))).tsubst2 a02 a12)
          (RR.at (DSub.comp ψ (DSub.comp (DSub.lift τ) σ)) a01 a11) := fun {_} ψ {a01 a02 a11 a12} ha0 ha1 => by
      have hSym := semTyAt_sym (hR0 _ (hAv.sym ha0) (hAv.sym ha1))
      have hEqR : RR.at (DSub.comp ψ (DSub.comp (DSub.lift τ) σ)) a02 a12 =
          RR.at (DSub.comp ψ (DSub.comp (DSub.lift τ) σ)) a01 a11 :=
        (semTyAt_unique_right (hR0 _ ha0 ha1) (hR0 _ (hAv.refl_right ha0) (hAv.refl_right ha1))).symm
      rw [hEqR] at hSym
      exact semTyAt_trans (hQ2'eq ψ (hAv.refl_left ha0) (hAv.refl_left ha1)) hSym
    have hQ2τ : ∀ {p : Nat} (ψ : DSub p (m + 1)) {a01 a02 a11 a12 : Tm p 0},
        RA.rel (DSub.comp ψ (DSub.comp (DSub.lift τ) σ)) a01 a02 →
        RA.rel (DSub.comp ψ (DSub.comp (DSub.lift τ) σ)) a11 a12 →
        SemTyAt S l (((Q2.dsubst (DSub.lift τ)).dsubst ψ).tsubst2 a01 a11)
          ((R20.dsubst (DSub.comp ψ (DSub.comp (DSub.lift τ) σ))).tsubst2 a02 a12)
          (RR.at (DSub.comp ψ (DSub.comp (DSub.lift τ) σ)) a01 a11) := fun {_} ψ {_ _ _ _} ha0 ha1 => by
      rw [Ty.dsubst_comp, DSub.comp_assoc]
      exact hQ2' (DSub.comp ψ (DSub.lift τ)) (by rwa [← DSub.comp_assoc]) (by rwa [← DSub.comp_assoc])
    have hEq1 : QuotRel S RA RR (DSub.comp τ (DSub.comp (DSub.single r') σ))
        (comQuotReduct P1' Q1' (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ))
        (w1.dsubst τ) := by
      rw [comQuotReduct_dsubst, dsub_comp_single_lift_eq]
      exact comQuotReduct_ok hA0 hKA0 hR0 hKR0 hP1'eq hP1τ_2 hQ1'eq hQ1τ_2
        (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (φ1.dsubst τ)
        (t1.dsubst (DSub.lift τ)) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ) (b1.dsubst τ)
        (fun _ => Iff.rfl)
        (fun ρ hρ => by
          rw [cofSat_dsubst] at hρ
          have h0 := (ht (DSub.comp ρ τ) hρ).refl_left
          simpa only [Tm.dsubst_comp, DSub.lift_comp, DSub.comp_assoc] using h0)
        (by rw [← dsub_comp_single_lift_eq]; exact (hb.res hAv hRv τ).refl_left)
        (fun ρ hρ => by
          rw [cofSat_dsubst] at hρ
          have h0 := hbd (DSub.comp ρ τ) hρ
          rw [← DSub.comp_assoc, dsub_comp_single_lift_eq τ σ r, Tm.dsubst1, Tm.dsubst_comp] at h0
          rw [Tm.dsubst1_dsubst, Tm.dsubst_comp, DSub.lift_comp, Dim.subst_comp,
            Tm.dsubst1, Tm.dsubst_comp, dsub_single_comp_lift, Tm.dsubst_comp]
          exact h0)
    have hEq2 : QuotRel S RA RR (DSub.comp τ (DSub.comp (DSub.single r') σ))
        (comQuotReduct P2' Q2' (r.subst τ) (r'.subst τ) (φ2.dsubst τ) (t2.dsubst (DSub.lift τ)) (b2.dsubst τ))
        (w2.dsubst τ) := by
      rw [comQuotReduct_dsubst, dsub_comp_single_lift_eq]
      exact comQuotReduct_ok hA0 hKA0 hR0 hKR0 hP2'_1 hP2τ hQ2'_1 hQ2τ
        (r.subst τ) (r'.subst τ) (φ2.dsubst τ) (φ2.dsubst τ)
        (t2.dsubst (DSub.lift τ)) (t2.dsubst (DSub.lift τ)) (b2.dsubst τ) (b2.dsubst τ)
        (fun _ => Iff.rfl)
        (fun ρ hρ => by
          rw [cofSat_dsubst] at hρ
          have h0 := (ht (DSub.comp ρ τ) ((hφ (DSub.comp ρ τ)).mpr hρ)).refl_right
          simpa only [Tm.dsubst_comp, DSub.lift_comp, DSub.comp_assoc] using h0)
        (by rw [← dsub_comp_single_lift_eq]; exact (hb.res hAv hRv τ).refl_right)
        (fun ρ hρ => by
          rw [cofSat_dsubst] at hρ
          have h0 := hbd2 (DSub.comp ρ τ) ((hφ (DSub.comp ρ τ)).mpr hρ)
          rw [← DSub.comp_assoc, dsub_comp_single_lift_eq τ σ r, Tm.dsubst1, Tm.dsubst_comp] at h0
          rw [Tm.dsubst1_dsubst, Tm.dsubst_comp, DSub.lift_comp, Dim.subst_comp,
            Tm.dsubst1, Tm.dsubst_comp, dsub_single_comp_lift, Tm.dsubst_comp]
          exact h0)
    refine ⟨_, _, hs1, hs2, ?_, ?_⟩
    · rw [CubPer.res_rel, ← DSub.comp_assoc]; exact hEq1
    · rw [CubPer.res_rel, ← DSub.comp_assoc]; exact hEq2

end Feijoa.Model
