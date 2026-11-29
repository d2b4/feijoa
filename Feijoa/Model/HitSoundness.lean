import Feijoa.Model.Soundness

/-!
# Parameterized Higher Inductive Type Soundness (`Feijoa.Model.HitSoundness`)

Constructive metatheoretic separation theorems for Fragment `F5`–`F6b` parameterized HITs
(strictly within `[propext, Quot.sound]`, zero `Classical.choice`, zero Mathlib):

- `susp_empty_north_ne_south`: `north ≠ south` in `Susp Empty`.
- `susp_s1_surf_ne_refl`: the 2-sphere surface generator `surf = <i j> merid (loop i) j`
  is not judgmentally equal to the constant 2-loop `<i j> merid base j` in `S² := Susp S¹`.
- `susp_s1_surf_refl_path_empty` (constructive `π₂(S²) ≠ 0`): no closed 3-path joins
  `surf` to the constant 2-loop in `S² := Susp S¹`.
- `trunc_empty_empty`: no closed term inhabits `Trunc Empty`.
- `trunc_no_choice_bool`: no closed function `f : Trunc Bool → Bool` splits both
  `inTrunc true` to `true` and `inTrunc false` to `false`.
- `id_s1_not_uip`: failure of UIP for strict-`J` `Id` on `S¹`.
- `quot_empty_rel_disjoint`: `quotIn true ≠ quotIn false` in `Quot Bool Empty`.
- `quot_parity_zero_ne_one`: no closed path joins `quotIn zero` to `quotIn (succ zero)`
  in `Quot Nat Parity` (constructive non-triviality of `ℤ/2ℤ` set quotients).
- `pushout_empty_inl_ne_inr`: no closed path joins `inlP tt` to `inrP tt` in
  `Pushout Unit Unit Empty (λ _. tt) (λ _. tt)`.
- `pushout_bool_loop_ne_refl`: no closed 2-path joins `<i> glueP f g true i` to
  `<i> glueP f g false i` in `Pushout Unit Unit Bool (λ _. tt) (λ _. tt)`.
-/

namespace Feijoa.Model

open Feijoa.Syntax
open Feijoa.Rules

/-! ## 1. `Susp Empty` Pole Disjointness (`north ≠ south`) -/

private inductive SuspEmptyEval (S : Sig) : {k : Nat} → Bool → Tm k 0 → Prop where
  | north {k : Nat} {t : Tm k 0} :
      Steps S t .north → SuspEmptyEval S true t
  | south {k : Nat} {t : Tm k 0} :
      Steps S t .south → SuspEmptyEval S false t
  | fhcom {k : Nat} {X : Ty k 0} {r r' : Dim k} {φ : Cof k} {tb : Tm (k + 1) 0} {a t : Tm k 0}
      {b : Bool} :
      Steps S t (.fhcom (.susp X) r r' φ tb a) →
      r ≠ r' →
      cofEvalId φ = false →
      SuspEmptyEval S b a →
      SuspEmptyEval S b t

private theorem suspEmptyEval_expand {S : Sig} {k : Nat} {b : Bool} {t u : Tm k 0}
    (hs : Steps S t u) (h : SuspEmptyEval S b u) : SuspEmptyEval S b t := by
  induction h with
  | north h0 => exact .north (hs.trans h0)
  | south h0 => exact .south (hs.trans h0)
  | fhcom h0 hne hφ ha => exact .fhcom (hs.trans h0) hne hφ ha

private theorem suspEmptyEval_unique {S : Sig} {k : Nat} {b1 b2 : Bool} {t : Tm k 0}
    (h1 : SuspEmptyEval S b1 t) (h2 : SuspEmptyEval S b2 t) : b1 = b2 := by
  induction h1 with
  | north hs1 =>
    cases h2 with
    | north _ => rfl
    | south hs2 => cases steps_det_nf hs1 hs2 not_step_north not_step_south
    | fhcom hs2 hne2 hφ2 _ => cases steps_det_nf hs1 hs2 not_step_north (not_step_fhcom_susp hne2 hφ2)
  | south hs1 =>
    cases h2 with
    | north hs2 => cases steps_det_nf hs1 hs2 not_step_south not_step_north
    | south _ => rfl
    | fhcom hs2 hne2 hφ2 _ => cases steps_det_nf hs1 hs2 not_step_south (not_step_fhcom_susp hne2 hφ2)
  | fhcom hs1 hne1 hφ1 ha1 ih =>
    cases h2 with
    | north hs2 => cases steps_det_nf hs1 hs2 (not_step_fhcom_susp hne1 hφ1) not_step_north
    | south hs2 => cases steps_det_nf hs1 hs2 (not_step_fhcom_susp hne1 hφ1) not_step_south
    | fhcom hs2 hne2 hφ2 ha2 =>
      cases steps_det_nf hs1 hs2 (not_step_fhcom_susp hne1 hφ1) (not_step_fhcom_susp hne2 hφ2)
      exact ih ha2

private def SuspEmptyNat (S : Sig) {k : Nat} (t1 t2 : Tm k 0) : Prop :=
  ∃ b : Bool, ∀ {m : Nat} (τ : DSub m k),
    SuspEmptyEval S b (t1.dsubst τ) ∧ SuspEmptyEval S b (t2.dsubst τ)

private theorem suspEmptyFhcomSub_eval {S : Sig} {k p : Nat}
    {X : Ty k 0} {r r' : Dim k} {φ : Cof k} {tb : Tm (k + 1) 0} {a : Tm k 0} {b : Bool}
    (ha : ∀ {q : Nat} (σ : DSub q k), SuspEmptyEval S b (a.dsubst σ))
    (ht_all : ∀ {q : Nat} (σ : DSub q k), CofSat σ φ →
      ∃ bt : Bool, ∀ {m : Nat} (δ : DSub m (q + 1)),
        SuspEmptyEval S bt ((tb.dsubst (DSub.lift σ)).dsubst δ))
    (hbd : ∀ {q : Nat} (σ : DSub q k), CofSat σ φ →
      ∃ bg : Bool, SuspEmptyEval S bg ((tb.dsubst1 r).dsubst σ) ∧ SuspEmptyEval S bg (a.dsubst σ))
    (τ : DSub p k) :
    SuspEmptyEval S b ((Tm.fhcom (.susp X) r r' φ tb a).dsubst τ) := by
  by_cases hrr : r.subst τ = r'.subst τ
  · exact suspEmptyEval_expand (Steps.single (Step.fhcom_susp_refl _ _ _ _ _ _ hrr)) (ha τ)
  · cases hφτ : cofEvalId (φ.dsubst τ) with
    | true =>
      have hτ : CofSat τ φ := (cofEvalId_dsubst_iff τ φ).mp hφτ
      have hstep : Steps S ((Tm.fhcom (.susp X) r r' φ tb a).dsubst τ) ((tb.dsubst1 r').dsubst τ) := by
        simp only [Tm.dsubst, Ty.dsubst]
        rw [Tm.dsubst1_dsubst]
        exact Steps.single (Step.fhcom_susp_face _ _ _ _ _ _ hrr hφτ)
      obtain ⟨bt, hbt⟩ := ht_all τ hτ
      have hEndR' : SuspEmptyEval S bt ((tb.dsubst1 r').dsubst τ) := by
        have h0 := hbt (DSub.single (r'.subst τ))
        rwa [← Tm.dsubst1, ← Tm.dsubst1_dsubst] at h0
      have hEndR : SuspEmptyEval S bt ((tb.dsubst1 r).dsubst τ) := by
        have h0 := hbt (DSub.single (r.subst τ))
        rwa [← Tm.dsubst1, ← Tm.dsubst1_dsubst] at h0
      obtain ⟨bg, hbg1, hbg2⟩ := hbd τ hτ
      have hEq1 : bt = bg := suspEmptyEval_unique hEndR hbg1
      have hEq2 : bg = b := suspEmptyEval_unique hbg2 (ha τ)
      rw [hEq1, hEq2] at hEndR'
      exact suspEmptyEval_expand hstep hEndR'
    | false =>
      exact .fhcom .refl hrr hφτ (ha τ)

private theorem suspRel_empty_nat {S : Sig} {d k : Nat} {ψ : DSub k d} {t1 t2 : Tm k 0}
    (h : SuspRel S (EmptyPer (d := d)) ψ t1 t2) : SuspEmptyNat S t1 t2 := by
  refine SuspRel.ind (fun {_} _ u1 u2 => SuspEmptyNat S u1 u2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro _ _; exact ⟨true, fun _ => ⟨.north .refl, .north .refl⟩⟩
  · intro _ _; exact ⟨false, fun _ => ⟨.south .refl, .south .refl⟩⟩
  · intro _ _ _ _ _ ha; exact False.elim ha
  · intro m _ A1 A2 r r' φ1 φ2 tb1 tb2 a1 a2 _ _ hφ iht _ iha ihbd1 ihbd2
    obtain ⟨b, ha⟩ := iha
    refine ⟨b, fun τ => ⟨?_, ?_⟩⟩
    · exact suspEmptyFhcomSub_eval (fun σ => (ha σ).1)
        (fun σ hσ => by
          have hSh := cofSat_mono DSub.shift σ φ1 hσ
          obtain ⟨bt, hbt⟩ := (iht (DSub.comp DSub.shift σ) (.var 0) hSh).2
          rw [dsubExt_shift_var0] at hbt
          exact ⟨bt, fun δ => (hbt δ).1⟩)
        (fun σ hσ => by
          obtain ⟨bg, hbg⟩ := (ihbd1 σ hσ).2
          have ⟨h1, h2⟩ := hbg DSub.id
          rw [Tm.dsubst_id] at h1 h2
          exact ⟨bg, h1, h2⟩)
        τ
    · exact suspEmptyFhcomSub_eval (fun σ => (ha σ).2)
        (fun σ hσ => by
          have hSh := cofSat_mono DSub.shift σ φ1 ((hφ σ).mpr hσ)
          obtain ⟨bt, hbt⟩ := (iht (DSub.comp DSub.shift σ) (.var 0) hSh).2
          rw [dsubExt_shift_var0] at hbt
          exact ⟨bt, fun δ => (hbt δ).2⟩)
        (fun σ hσ => by
          obtain ⟨bg, hbg⟩ := (ihbd2 σ ((hφ σ).mpr hσ)).2
          have ⟨h1, h2⟩ := hbg DSub.id
          rw [Tm.dsubst_id] at h1 h2
          exact ⟨bg, h1, h2⟩)
        τ
  · intro _ _ _ _ _ _ _ ih' hexp
    obtain ⟨b, hb'⟩ := ih'
    refine ⟨b, fun τ => ?_⟩
    obtain ⟨v1, v2, hs1, hs2, _, ⟨b1, hb1⟩, _, ⟨b2, hb2⟩⟩ := hexp τ
    have ⟨hv1, hv1'⟩ := hb1 DSub.id
    have ⟨hv2, hv2'⟩ := hb2 DSub.id
    rw [Tm.dsubst_id] at hv1 hv1' hv2 hv2'
    have ⟨h1', h2'⟩ := hb' τ
    have hEq1 : b1 = b := suspEmptyEval_unique hv1' h1'
    have hEq2 : b2 = b := suspEmptyEval_unique hv2' h2'
    subst hEq1; subst hEq2
    exact ⟨suspEmptyEval_expand hs1 hv1, suspEmptyEval_expand hs2 hv2⟩
  · intro _ _ _ _ _ ⟨b, hb⟩
    exact ⟨b, fun τ => ⟨(hb τ).2, (hb τ).1⟩⟩
  · intro _ _ _ _ _ _ _ ⟨b1, hb1⟩ ⟨b2, hb2⟩
    have h21 := (hb1 DSub.id).2
    have h22 := (hb2 DSub.id).1
    rw [Tm.dsubst_id] at h21 h22
    have hEq := suspEmptyEval_unique h21 h22
    subst hEq
    exact ⟨b1, fun τ => ⟨(hb1 τ).1, (hb2 τ).2⟩⟩

/-- **Suspension of `Empty` pole disjointness (`F5`):** `north` and `south` are never
    judgmentally equal in `Susp Empty` under any assumption-free well-formed signature. -/
theorem susp_empty_north_ne_south {S : Sig} (hAF : AssumptionFree S) (hSig : SigWf S) :
    ¬ TmEq S (d := 0) [] .nil .north .south (.susp .empty) := by
  intro heq
  have hSigOk := sigWf_sound hAF hSig
  have ⟨_, _, hEqOk⟩ := interp_tmEq (SigPrefix.refl S) hSigOk heq
  have hRel : SuspRel S (EmptyPer (d := 0)) DSub.id .north .south :=
    closed_eval hEqOk (semTyAt_susp (semTyAt_empty (l := 0)))
  obtain ⟨b, hb⟩ := suspRel_empty_nat hRel
  have ⟨hN, hS⟩ := hb DSub.id
  have h1 := suspEmptyEval_unique hN (.north .refl)
  have h2 := suspEmptyEval_unique hS (.south .refl)
  rw [h1] at h2
  cases h2

/-! ## 2. Constructive Simplicial 2-Cocycle Algebra (`π₂(S²) ≠ 0`) -/

private abbrev Vert (k : Nat) := Fin k → Bool
private abbrev Simp2 (k : Nat) := Vert k → Vert k → Vert k → Int

private def bInt (b : Bool) : Int := if b then 1 else 0

private def vertLe {k : Nat} (u v : Vert k) : Prop :=
  ∀ i : Fin k, u i = true → v i = true

private theorem vertLe_refl {k : Nat} (u : Vert k) : vertLe u u := fun _ h => h

private theorem vertLe_trans {k : Nat} {u v w : Vert k}
    (h1 : vertLe u v) (h2 : vertLe v w) : vertLe u w := fun i hi => h2 i (h1 i hi)

private def vertLeBool : {k : Nat} → Vert k → Vert k → Bool
  | 0, _, _ => true
  | _ + 1, u, v => (!(u 0) || v 0) && vertLeBool (fun i => u i.succ) (fun i => v i.succ)

private theorem vertLeBool_iff :
    ∀ {k : Nat} {u v : Vert k}, vertLeBool u v = true ↔ vertLe u v
  | 0, _, _ => ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | _ + 1, u, v => by
    simp only [vertLeBool, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', vertLeBool_iff]
    constructor
    · intro ⟨h0, htail⟩ i
      refine Fin.cases (fun hu0 => ?_) (fun j => htail j) i
      rcases h0 with hf | ht
      · rw [hu0] at hf; cases hf
      · exact ht
    · intro h
      refine ⟨?_, fun j hj => h j.succ hj⟩
      cases hu0 : u 0 with
      | false => exact Or.inl rfl
      | true => exact Or.inr (h 0 hu0)

private theorem evalDim_mono {k : Nat} {u v : Vert k} (h : vertLe u v) :
    ∀ (r : Dim k), evalDim u r = true → evalDim v r = true
  | .zero, h0 => by cases h0
  | .one, _ => rfl
  | .var i, hi => h i hi

private theorem evalDSub_mono {m k : Nat} (τ : DSub m k) {u v : Vert m} (h : vertLe u v) :
    vertLe (evalDSub τ u) (evalDSub τ v) :=
  fun i hi => evalDim_mono h (τ i) hi

private theorem finVertPair_choice {k : Nat} {β : Type} {P : Vert k → Vert k → β → Prop}
    (h : ∀ x y : Vert k, ∃ z : β, P x y z) :
    ∃ f : Vert k → Vert k → β, ∀ x y : Vert k, P x y (f x y) :=
  finBool_choice (fun x => finBool_choice (fun y => h x y))

private def mk2 (a b : Bool) : Vert 2 := Fin.cases a (fun _ => b)
private def mk3 (a b c : Bool) : Vert 3 := Fin.cases a (Fin.cases b (fun _ => c))

private def edgeSub {k : Nat} (x y : Vert k) : DSub 1 k :=
  fun i => if x i then .one else if y i then .var 0 else .zero

private theorem edgeSub_evalDSub {m k : Nat} (τ : DSub m k) (x y : Vert m) :
    edgeSub (evalDSub τ x) (evalDSub τ y) = DSub.comp (edgeSub x y) τ := by
  funext i
  simp only [edgeSub, evalDSub, DSub.comp]
  have haux : ∀ r : Dim m,
      (if evalDim x r = true then .one else if evalDim y r = true then .var 0 else .zero) =
      Dim.subst (edgeSub x y) r := fun r => by cases r <;> rfl
  exact haux (τ i)

private theorem evalDSub_lift_edgeSub {p : Nat} {x y : Vert p} (hxy : vertLe x y) (a b : Bool) :
    evalDSub (DSub.lift (edgeSub x y)) (mk2 a b) = Fin.cases a (if b then y else x) := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  simp only [evalDSub, DSub.lift, Fin.cases_succ, edgeSub]
  cases hx : x j with
  | true =>
    have hy : y j = true := hxy j hx
    cases b <;> simp [Dim.subst, evalDim, hx, hy]
  | false =>
    cases hy : y j with
    | true =>
      cases b <;> (simp [Dim.subst, DSub.shift, evalDim, mk2, hx, hy]; rfl)
    | false =>
      cases b <;> simp [Dim.subst, evalDim, hx, hy]

private def IsCocycle2 {k : Nat} (ω : Simp2 k) : Prop :=
  ∀ a b c d : Vert k, vertLe a b → vertLe b c → vertLe c d →
    ω b c d - ω a c d + ω a b d - ω a b c = 0

private def edgeDeltaHi (Ω : Simp2 2) : Int :=
  Ω (mk2 false false) (mk2 false true) (mk2 true true)

private def edgeDeltaLo (Ω : Simp2 2) : Int :=
  Ω (mk2 false false) (mk2 true false) (mk2 true true)

private def fhcomEta {k : Nat} (r r' : Dim k) (φ : Cof k)
    (ω_edge : Vert k → Vert k → Simp2 2) (x y : Vert k) : Int :=
  if cofEvalId (φ.dsubst (edgeSub x y)) then
    (bInt (evalDim y r') - bInt (evalDim y r)) * edgeDeltaHi (ω_edge x y) -
    (bInt (evalDim x r') - bInt (evalDim x r)) * edgeDeltaLo (ω_edge x y)
  else 0

private def fhcomCocycle {k : Nat} (r r' : Dim k) (φ : Cof k)
    (ω_a : Simp2 k) (ω_edge : Vert k → Vert k → Simp2 2) : Simp2 k :=
  fun u v w =>
    ω_a u v w - fhcomEta r r' φ ω_edge v w + fhcomEta r r' φ ω_edge u w - fhcomEta r r' φ ω_edge u v

private theorem isCocycle2_zero {k : Nat} : IsCocycle2 (fun _ _ _ : Vert k => (0 : Int)) := by
  intro _ _ _ _ _ _ _; rfl

private theorem isCocycle2_merid {k : Nat} (α : Vert k → Int) (i : Fin k) :
    IsCocycle2 (fun u v w => (α v - α u) * (bInt (w i) - bInt (v i))) := by
  intro a b c d _ _ _
  simp only [Int.sub_mul, Int.mul_sub]
  omega

private theorem isCocycle2_fhcom {k : Nat} (r r' : Dim k) (φ : Cof k)
    {ω_a : Simp2 k} (hω : IsCocycle2 ω_a) (ω_edge : Vert k → Vert k → Simp2 2) :
    IsCocycle2 (fhcomCocycle r r' φ ω_a ω_edge) := by
  intro a b c d hab hbc hcd
  have h0 := hω a b c d hab hbc hcd
  dsimp only [fhcomCocycle]
  omega

private theorem vertLe_finCases {p : Nat} {a b : Bool} {u v : Vert p}
    (hab : a = true → b = true) (huv : vertLe u v) :
    vertLe (Fin.cases a u) (Fin.cases b v) := by
  intro i
  exact Fin.cases hab (fun j => huv j) i

/-- **All-16-directions ordered prism coboundary identity:**
    for any closed 2-cocycle `Ω` on the `(p + 1)`-cube, any ordered triple `u ≤ v ≤ w`,
    and any pair of monotone boolean levels `ru ≤ rv ≤ rw` and `r'u ≤ r'v ≤ r'w`,
    the signed 2-triangle coboundary maps the `r`-section of `Ω` identically to the `r'`-section. -/
private theorem ordered_prism_all16 {p : Nat} {Ω : Simp2 (p + 1)} (hΩ : IsCocycle2 Ω)
    {u v w : Vert p} (huv : vertLe u v) (hvw : vertLe v w)
    {ru rv rw r'u r'v r'w : Bool}
    (hruv : ru = true → rv = true) (hrvw : rv = true → rw = true)
    (hr'uv : r'u = true → r'v = true) (hr'vw : r'v = true → r'w = true) :
    let dHi := fun x y => Ω (Fin.cases false x) (Fin.cases false y) (Fin.cases true y)
    let dLo := fun x y => Ω (Fin.cases false x) (Fin.cases true x) (Fin.cases true y)
    let eta := fun (rx ry r'x r'y : Bool) (x y : Vert p) =>
      (bInt r'y - bInt ry) * dHi x y - (bInt r'x - bInt rx) * dLo x y
    Ω (Fin.cases ru u) (Fin.cases rv v) (Fin.cases rw w)
      - eta rv rw r'v r'w v w + eta ru rw r'u r'w u w - eta ru rv r'u r'v u v =
    Ω (Fin.cases r'u u) (Fin.cases r'v v) (Fin.cases r'w w) := by
  have huw : vertLe u w := vertLe_trans huv hvw
  have hT1 := hΩ (Fin.cases false u) (Fin.cases false v) (Fin.cases false w) (Fin.cases true w)
    (vertLe_finCases (fun h => by cases h) huv)
    (vertLe_finCases (fun h => by cases h) hvw)
    (vertLe_finCases (fun _ => rfl) (vertLe_refl w))
  have hT2 := hΩ (Fin.cases false u) (Fin.cases false v) (Fin.cases true v) (Fin.cases true w)
    (vertLe_finCases (fun h => by cases h) huv)
    (vertLe_finCases (fun _ => rfl) (vertLe_refl v))
    (vertLe_finCases (fun h => h) hvw)
  have hT3 := hΩ (Fin.cases false u) (Fin.cases true u) (Fin.cases true v) (Fin.cases true w)
    (vertLe_finCases (fun _ => rfl) (vertLe_refl u))
    (vertLe_finCases (fun h => h) huv)
    (vertLe_finCases (fun h => h) hvw)
  dsimp only
  cases ru <;> cases rv <;> cases rw <;> cases r'u <;> cases r'v <;> cases r'w <;>
    (try exact Bool.noConfusion (hruv rfl)) <;>
    (try exact Bool.noConfusion (hrvw rfl)) <;>
    (try exact Bool.noConfusion (hr'uv rfl)) <;>
    (try exact Bool.noConfusion (hr'vw rfl)) <;>
    (simp only [bInt, ↓reduceIte, Bool.false_eq_true, Int.sub_self, Int.sub_zero, Int.zero_sub,
      Int.zero_mul, Int.one_mul, Int.neg_mul]; omega)

private def cube2Sum (ω : Simp2 2) : Int :=
  ω (mk2 false false) (mk2 true false) (mk2 true true) -
  ω (mk2 false false) (mk2 false true) (mk2 true true)

/-- **6-tetrahedron Kuhn triangulation of `I³`:** for any closed 2-cocycle `ω` on `I³`,
    the signed sum of its six 2-cube boundary faces is `0`. -/
private theorem kuhn_cube3_boundary_zero {ω : Simp2 3} (hω : IsCocycle2 ω) :
    let faceX0 := ω (mk3 false false false) (mk3 false true false) (mk3 false true true) -
                  ω (mk3 false false false) (mk3 false false true) (mk3 false true true)
    let faceX1 := ω (mk3 true false false) (mk3 true true false) (mk3 true true true) -
                  ω (mk3 true false false) (mk3 true false true) (mk3 true true true)
    let faceY0 := ω (mk3 false false false) (mk3 true false false) (mk3 true false true) -
                  ω (mk3 false false false) (mk3 false false true) (mk3 true false true)
    let faceY1 := ω (mk3 false true false) (mk3 true true false) (mk3 true true true) -
                  ω (mk3 false true false) (mk3 false true true) (mk3 true true true)
    let faceZ0 := ω (mk3 false false false) (mk3 true false false) (mk3 true true false) -
                  ω (mk3 false false false) (mk3 false true false) (mk3 true true false)
    let faceZ1 := ω (mk3 false false true) (mk3 true false true) (mk3 true true true) -
                  ω (mk3 false false true) (mk3 false true true) (mk3 true true true)
    faceX1 - faceX0 - faceY1 + faceY0 + faceZ1 - faceZ0 = 0 := by
  have le3 : ∀ a1 b1 c1 a2 b2 c2 : Bool,
      vertLeBool (mk3 a1 b1 c1) (mk3 a2 b2 c2) = true → vertLe (mk3 a1 b1 c1) (mk3 a2 b2 c2) :=
    fun _ _ _ _ _ _ h => vertLeBool_iff.mp h
  have h1 := hω (mk3 false false false) (mk3 true false false) (mk3 true true false) (mk3 true true true)
    (le3 _ _ _ _ _ _ rfl) (le3 _ _ _ _ _ _ rfl) (le3 _ _ _ _ _ _ rfl)
  have h2 := hω (mk3 false false false) (mk3 true false false) (mk3 true false true) (mk3 true true true)
    (le3 _ _ _ _ _ _ rfl) (le3 _ _ _ _ _ _ rfl) (le3 _ _ _ _ _ _ rfl)
  have h3 := hω (mk3 false false false) (mk3 false true false) (mk3 true true false) (mk3 true true true)
    (le3 _ _ _ _ _ _ rfl) (le3 _ _ _ _ _ _ rfl) (le3 _ _ _ _ _ _ rfl)
  have h4 := hω (mk3 false false false) (mk3 false true false) (mk3 false true true) (mk3 true true true)
    (le3 _ _ _ _ _ _ rfl) (le3 _ _ _ _ _ _ rfl) (le3 _ _ _ _ _ _ rfl)
  have h5 := hω (mk3 false false false) (mk3 false false true) (mk3 true false true) (mk3 true true true)
    (le3 _ _ _ _ _ _ rfl) (le3 _ _ _ _ _ _ rfl) (le3 _ _ _ _ _ _ rfl)
  have h6 := hω (mk3 false false false) (mk3 false false true) (mk3 false true true) (mk3 true true true)
    (le3 _ _ _ _ _ _ rfl) (le3 _ _ _ _ _ _ rfl) (le3 _ _ _ _ _ _ rfl)
  omega

/-! ## 3. Constructive 2-Cocycle Witness Relation (`S2Eval`) on `Susp S¹` -/

private inductive S2Eval (S : Sig) : {k : Nat} → Simp2 k → Tm k 0 → Prop where
  | north {k : Nat} {t : Tm k 0} :
      Steps S t .north → S2Eval S (fun _ _ _ => 0) t
  | south {k : Nat} {t : Tm k 0} :
      Steps S t .south → S2Eval S (fun _ _ _ => 0) t
  | merid {k : Nat} {a : Tm k 0} (i : Fin k) {t : Tm k 0} {α : Vert k → Int} :
      Steps S t (.merid a (.var i)) →
      S1Eval S α a →
      S2Eval S (fun u v w => (α v - α u) * (bInt (w i) - bInt (v i))) t
  | fhcom {k : Nat} {X : Ty k 0} {r r' : Dim k} {φ : Cof k} {tb : Tm (k + 1) 0} {a t : Tm k 0}
      {ω_a : Simp2 k} {ω_edge : Vert k → Vert k → Simp2 2} :
      Steps S t (.fhcom (.susp X) r r' φ tb a) →
      r ≠ r' →
      cofEvalId φ = false →
      S2Eval S ω_a a →
      (∀ x y : Vert k, vertLe x y → CofSat (edgeSub x y) φ →
        S2Eval S (ω_edge x y) (tb.dsubst (DSub.lift (edgeSub x y)))) →
      S2Eval S (fhcomCocycle r r' φ ω_a ω_edge) t
  | eq_ord {k : Nat} {ω1 ω2 : Simp2 k} {t : Tm k 0} :
      (∀ u v w : Vert k, vertLe u v → vertLe v w → ω1 u v w = ω2 u v w) →
      S2Eval S ω1 t → S2Eval S ω2 t

private theorem s2Eval_expand {S : Sig} {k : Nat} {ω : Simp2 k} {t u : Tm k 0}
    (hs : Steps S t u) (h : S2Eval S ω u) : S2Eval S ω t := by
  induction h with
  | north h0 => exact .north (hs.trans h0)
  | south h0 => exact .south (hs.trans h0)
  | merid i h0 ha => exact .merid i (hs.trans h0) ha
  | fhcom h0 hne hφ ha he => exact .fhcom (hs.trans h0) hne hφ ha he
  | eq_ord hEq _ ih => exact .eq_ord hEq (ih hs)

private theorem s2Eval_unique {S : Sig} {k : Nat} {ω1 ω2 : Simp2 k} {t : Tm k 0}
    (h1 : S2Eval S ω1 t) (h2 : S2Eval S ω2 t) :
    ∀ u v w : Vert k, vertLe u v → vertLe v w → ω1 u v w = ω2 u v w := by
  induction h1 with
  | eq_ord hEq _ ih =>
    intro u v w huv hvw
    rw [← hEq u v w huv hvw]
    exact ih h2 u v w huv hvw
  | north hs1 =>
    induction h2 with
    | north _ => intro _ _ _ _ _; rfl
    | south hs2 => cases steps_det_nf hs1 hs2 not_step_north not_step_south
    | merid _ hs2 _ => cases steps_det_nf hs1 hs2 not_step_north not_step_merid_var
    | fhcom hs2 hne2 hφ2 _ _ =>
      cases steps_det_nf hs1 hs2 not_step_north (not_step_fhcom_susp hne2 hφ2)
    | eq_ord hEq _ ih2 =>
      intro u v w huv hvw
      rw [← hEq u v w huv hvw]
      exact ih2 hs1 u v w huv hvw
  | south hs1 =>
    induction h2 with
    | north hs2 => cases steps_det_nf hs1 hs2 not_step_south not_step_north
    | south _ => intro _ _ _ _ _; rfl
    | merid _ hs2 _ => cases steps_det_nf hs1 hs2 not_step_south not_step_merid_var
    | fhcom hs2 hne2 hφ2 _ _ =>
      cases steps_det_nf hs1 hs2 not_step_south (not_step_fhcom_susp hne2 hφ2)
    | eq_ord hEq _ ih2 =>
      intro u v w huv hvw
      rw [← hEq u v w huv hvw]
      exact ih2 hs1 u v w huv hvw
  | merid i hs1 ha1 =>
    induction h2 with
    | north hs2 => cases steps_det_nf hs1 hs2 not_step_merid_var not_step_north
    | south hs2 => cases steps_det_nf hs1 hs2 not_step_merid_var not_step_south
    | merid j hs2 ha2 =>
      cases steps_det_nf hs1 hs2 not_step_merid_var not_step_merid_var
      obtain ⟨c, hc⟩ := S1Eval_unique ha1 ha2
      intro u v w _ _
      have hu := hc u
      have hv := hc v
      exact congrArg (· * _) (by omega)
    | fhcom hs2 hne2 hφ2 _ _ =>
      cases steps_det_nf hs1 hs2 not_step_merid_var (not_step_fhcom_susp hne2 hφ2)
    | eq_ord hEq _ ih2 =>
      intro u v w huv hvw
      rw [← hEq u v w huv hvw]
      exact ih2 i hs1 ha1 u v w huv hvw
  | @fhcom k1 _ _ _ _ _ _ _ _ ωe1 hs1 hne1 hφ1 ha1 he1 iha ihe =>
    induction h2 with
    | north hs2 => cases steps_det_nf hs1 hs2 (not_step_fhcom_susp hne1 hφ1) not_step_north
    | south hs2 => cases steps_det_nf hs1 hs2 (not_step_fhcom_susp hne1 hφ1) not_step_south
    | merid _ hs2 _ => cases steps_det_nf hs1 hs2 (not_step_fhcom_susp hne1 hφ1) not_step_merid_var
    | eq_ord hEq _ ih2 =>
      intro u v w huv hvw
      rw [← hEq u v w huv hvw]
      exact ih2 hs1 hne1 hφ1 ha1 he1 iha ihe u v w huv hvw
    | @fhcom k2 _ r2 r2' φ2 _ _ _ _ ωe2 hs2 hne2 hφ2 ha2 he2 _ _ =>
      cases steps_det_nf hs1 hs2 (not_step_fhcom_susp hne1 hφ1) (not_step_fhcom_susp hne2 hφ2)
      intro u v w huv hvw
      have hA := iha ha2 u v w huv hvw
      have hEta : ∀ x y : Vert k2, vertLe x y →
          fhcomEta r2 r2' φ2 ωe1 x y = fhcomEta r2 r2' φ2 ωe2 x y := by
        intro x y hxy
        dsimp only [fhcomEta]
        cases hcf : cofEvalId (φ2.dsubst (edgeSub x y)) with
        | false => rfl
        | true =>
          have hsat : CofSat (edgeSub x y) φ2 := (cofEvalId_dsubst_iff (edgeSub x y) φ2).mp hcf
          have hE := ihe x y hxy hsat (he2 x y hxy hsat)
          have hHi := hE (mk2 false false) (mk2 false true) (mk2 true true)
            (vertLeBool_iff.mp rfl) (vertLeBool_iff.mp rfl)
          have hLo := hE (mk2 false false) (mk2 true false) (mk2 true true)
            (vertLeBool_iff.mp rfl) (vertLeBool_iff.mp rfl)
          dsimp only [edgeDeltaHi, edgeDeltaLo]
          rw [hHi, hLo]
      dsimp only [fhcomCocycle]
      rw [hA, hEta v w hvw, hEta u w (vertLe_trans huv hvw), hEta u v huv]

private theorem s2FhcomSub_eval {S : Sig} {k p : Nat}
    {X : Ty k 0} {r r' : Dim k} {φ : Cof k} {tb : Tm (k + 1) 0} {a : Tm k 0}
    {ω_a : Simp2 k} {ω_edge : Vert k → Vert k → Simp2 2}
    (ha : ∀ {q : Nat} (σ : DSub q k),
      S2Eval S (fun u v w => ω_a (evalDSub σ u) (evalDSub σ v) (evalDSub σ w)) (a.dsubst σ))
    (he_xy : ∀ x y : Vert k, vertLe x y → CofSat (edgeSub x y) φ →
      S2Eval S (ω_edge x y) (tb.dsubst (DSub.lift (edgeSub x y))))
    (ht_all : ∀ {q : Nat} (σ : DSub q k), CofSat σ φ →
      ∃ Ω : Simp2 (q + 1), IsCocycle2 Ω ∧ ∀ {m : Nat} (δ : DSub m (q + 1)),
        S2Eval S (fun u v w => Ω (evalDSub δ u) (evalDSub δ v) (evalDSub δ w))
          ((tb.dsubst (DSub.lift σ)).dsubst δ))
    (hbd : ∀ {q : Nat} (σ : DSub q k), CofSat σ φ →
      ∃ γ : Simp2 q,
        S2Eval S γ ((tb.dsubst1 r).dsubst σ) ∧ S2Eval S γ (a.dsubst σ))
    (τ : DSub p k) :
    S2Eval S
      (fun u v w =>
        fhcomCocycle r r' φ ω_a ω_edge (evalDSub τ u) (evalDSub τ v) (evalDSub τ w))
      ((Tm.fhcom (.susp X) r r' φ tb a).dsubst τ) := by
  by_cases hrr : r.subst τ = r'.subst τ
  · have hstep : Steps S ((Tm.fhcom (.susp X) r r' φ tb a).dsubst τ) (a.dsubst τ) :=
      Steps.single (Step.fhcom_susp_refl _ _ _ _ _ _ hrr)
    refine s2Eval_expand hstep (.eq_ord (fun u v w _ _ => ?_) (ha τ))
    have hEtaZero : ∀ x y : Vert p,
        fhcomEta r r' φ ω_edge (evalDSub τ x) (evalDSub τ y) = 0 := by
      intro x y
      simp only [fhcomEta, evalDim_subst, hrr]
      split <;> omega
    dsimp only [fhcomCocycle]
    rw [hEtaZero v w, hEtaZero u w, hEtaZero u v]
    omega
  · cases hφτ : cofEvalId (φ.dsubst τ) with
    | true =>
      have hτ : CofSat τ φ := (cofEvalId_dsubst_iff τ φ).mp hφτ
      have hstep : Steps S ((Tm.fhcom (.susp X) r r' φ tb a).dsubst τ) ((tb.dsubst1 r').dsubst τ) := by
        simp only [Tm.dsubst, Ty.dsubst]
        rw [Tm.dsubst1_dsubst]
        exact Steps.single (Step.fhcom_susp_face _ _ _ _ _ _ hrr hφτ)
      obtain ⟨Ω, hΩc, hΩ⟩ := ht_all τ hτ
      have hEndR' : S2Eval S
          (fun u v w => Ω (Fin.cases (evalDim u (r'.subst τ)) u)
            (Fin.cases (evalDim v (r'.subst τ)) v) (Fin.cases (evalDim w (r'.subst τ)) w))
          ((tb.dsubst1 r').dsubst τ) := by
        have h0 := hΩ (DSub.single (r'.subst τ))
        rw [← Tm.dsubst1, ← Tm.dsubst1_dsubst] at h0
        simpa only [evalDSub_single] using h0
      have hEndR : S2Eval S
          (fun u v w => Ω (Fin.cases (evalDim u (r.subst τ)) u)
            (Fin.cases (evalDim v (r.subst τ)) v) (Fin.cases (evalDim w (r.subst τ)) w))
          ((tb.dsubst1 r).dsubst τ) := by
        have h0 := hΩ (DSub.single (r.subst τ))
        rw [← Tm.dsubst1, ← Tm.dsubst1_dsubst] at h0
        simpa only [evalDSub_single] using h0
      obtain ⟨γ, hγ1, hγ2⟩ := hbd τ hτ
      refine s2Eval_expand hstep (.eq_ord (fun u v w huv hvw => ?_) hEndR')
      have hBase : ω_a (evalDSub τ u) (evalDSub τ v) (evalDSub τ w) =
          Ω (Fin.cases (evalDim u (r.subst τ)) u)
            (Fin.cases (evalDim v (r.subst τ)) v)
            (Fin.cases (evalDim w (r.subst τ)) w) := by
        have h1 := s2Eval_unique (ha τ) hγ2 u v w huv hvw
        have h2 := s2Eval_unique hγ1 hEndR u v w huv hvw
        exact h1.trans h2
      have hEdge : ∀ x y : Vert p, vertLe x y →
          fhcomEta r r' φ ω_edge (evalDSub τ x) (evalDSub τ y) =
          (bInt (evalDim y (r'.subst τ)) - bInt (evalDim y (r.subst τ))) *
            Ω (Fin.cases false x) (Fin.cases false y) (Fin.cases true y) -
          (bInt (evalDim x (r'.subst τ)) - bInt (evalDim x (r.subst τ))) *
            Ω (Fin.cases false x) (Fin.cases true x) (Fin.cases true y) := by
        intro x y hxy
        have hsat_xy : CofSat (edgeSub (evalDSub τ x) (evalDSub τ y)) φ := by
          rw [edgeSub_evalDSub]
          exact cofSat_mono (edgeSub x y) τ φ hτ
        have hbool_xy : cofEvalId (φ.dsubst (edgeSub (evalDSub τ x) (evalDSub τ y))) = true :=
          (cofEvalId_dsubst_iff _ φ).mpr hsat_xy
        have hT1 : S2Eval S (ω_edge (evalDSub τ x) (evalDSub τ y))
            (tb.dsubst (DSub.lift (edgeSub (evalDSub τ x) (evalDSub τ y)))) :=
          he_xy (evalDSub τ x) (evalDSub τ y) (evalDSub_mono τ hxy) hsat_xy
        have hT2 : S2Eval S
            (fun a b c => Ω (evalDSub (DSub.lift (edgeSub x y)) a)
              (evalDSub (DSub.lift (edgeSub x y)) b) (evalDSub (DSub.lift (edgeSub x y)) c))
            (tb.dsubst (DSub.lift (edgeSub (evalDSub τ x) (evalDSub τ y)))) := by
          have h0 := hΩ (DSub.lift (edgeSub x y))
          rwa [Tm.dsubst_comp, DSub.lift_comp, ← edgeSub_evalDSub] at h0
        have hUniq := s2Eval_unique hT1 hT2
        have hHi : edgeDeltaHi (ω_edge (evalDSub τ x) (evalDSub τ y)) =
            Ω (Fin.cases false x) (Fin.cases false y) (Fin.cases true y) := by
          have h0 := hUniq (mk2 false false) (mk2 false true) (mk2 true true)
            (vertLeBool_iff.mp rfl) (vertLeBool_iff.mp rfl)
          simpa only [edgeDeltaHi, evalDSub_lift_edgeSub hxy, Bool.false_eq_true, ↓reduceIte] using h0
        have hLo : edgeDeltaLo (ω_edge (evalDSub τ x) (evalDSub τ y)) =
            Ω (Fin.cases false x) (Fin.cases true x) (Fin.cases true y) := by
          have h0 := hUniq (mk2 false false) (mk2 true false) (mk2 true true)
            (vertLeBool_iff.mp rfl) (vertLeBool_iff.mp rfl)
          simpa only [edgeDeltaLo, evalDSub_lift_edgeSub hxy, Bool.false_eq_true, ↓reduceIte] using h0
        dsimp only [fhcomEta]
        simp only [hbool_xy, ↓reduceIte, evalDim_subst, hHi, hLo]
      have hPrism := ordered_prism_all16 hΩc huv hvw
        (evalDim_mono huv (r.subst τ)) (evalDim_mono hvw (r.subst τ))
        (evalDim_mono huv (r'.subst τ)) (evalDim_mono hvw (r'.subst τ))
      dsimp only [fhcomCocycle]
      rw [hBase, hEdge v w hvw, hEdge u w (vertLe_trans huv hvw), hEdge u v huv]
      exact hPrism.symm
    | false =>
      have hsub_edge : ∀ x y : Vert p, vertLe x y → CofSat (edgeSub x y) (φ.dsubst τ) →
          S2Eval S (ω_edge (evalDSub τ x) (evalDSub τ y))
            ((tb.dsubst (DSub.lift τ)).dsubst (DSub.lift (edgeSub x y))) := by
        intro x y hxy hsat
        rw [Tm.dsubst_comp, DSub.lift_comp, ← edgeSub_evalDSub]
        have hsat' : CofSat (edgeSub (evalDSub τ x) (evalDSub τ y)) φ := by
          rw [edgeSub_evalDSub]
          exact (cofSat_dsubst (edgeSub x y) τ φ).mp hsat
        exact he_xy (evalDSub τ x) (evalDSub τ y) (evalDSub_mono τ hxy) hsat'
      have hFh := S2Eval.fhcom (S := S) (t := (Tm.fhcom (.susp X) r r' φ tb a).dsubst τ)
        (ω_a := fun u v w => ω_a (evalDSub τ u) (evalDSub τ v) (evalDSub τ w))
        (ω_edge := fun x y => ω_edge (evalDSub τ x) (evalDSub τ y))
        .refl hrr hφτ (ha τ) hsub_edge
      refine .eq_ord (fun u v w _ _ => ?_) hFh
      have hEtaEq : ∀ x y : Vert p,
          fhcomEta (r.subst τ) (r'.subst τ) (φ.dsubst τ)
            (fun x0 y0 => ω_edge (evalDSub τ x0) (evalDSub τ y0)) x y =
          fhcomEta r r' φ ω_edge (evalDSub τ x) (evalDSub τ y) := by
        intro x y
        simp only [fhcomEta, Cof.dsubst_comp, ← edgeSub_evalDSub, evalDim_subst]
      dsimp only [fhcomCocycle]
      rw [hEtaEq v w, hEtaEq u w, hEtaEq u v]

/-- Natural closed 2-cocycle invariant on `SuspRel S (S1Per S)`. -/
private def S2Nat (S : Sig) {k : Nat} (t1 t2 : Tm k 0) : Prop :=
  ∃ ω : Simp2 k, IsCocycle2 ω ∧
    ∀ {m : Nat} (τ : DSub m k),
      S2Eval S (fun u v w => ω (evalDSub τ u) (evalDSub τ v) (evalDSub τ w)) (t1.dsubst τ) ∧
      S2Eval S (fun u v w => ω (evalDSub τ u) (evalDSub τ v) (evalDSub τ w)) (t2.dsubst τ)

private theorem suspRel_s1_cocycle_nat {S : Sig} {d k : Nat} {ψ : DSub k d} {t1 t2 : Tm k 0}
    (h : SuspRel S (S1Per S (d := d)) ψ t1 t2) : S2Nat S t1 t2 := by
  refine SuspRel.ind (fun {_} _ u1 u2 => S2Nat S u1 u2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro _ _
    exact ⟨fun _ _ _ => 0, isCocycle2_zero, fun _ => ⟨.north .refl, .north .refl⟩⟩
  · intro _ _
    exact ⟨fun _ _ _ => 0, isCocycle2_zero, fun _ => ⟨.south .refl, .south .refl⟩⟩
  · intro m _ a1 a2 i ha
    obtain ⟨α, hα⟩ := S1Rel_cochain_nat ha
    refine ⟨fun u v w => (α v - α u) * (bInt (w i) - bInt (v i)),
      isCocycle2_merid α i, fun {q} τ => ?_⟩
    have ⟨ha1, ha2⟩ := hα τ
    simp only [Tm.dsubst, Dim.subst, evalDSub]
    cases hτi : τ i with
    | zero =>
      have hZ : ∀ u v w : Vert q, (α (evalDSub τ v) - α (evalDSub τ u)) *
          (bInt (evalDim w .zero) - bInt (evalDim v .zero)) = 0 := by
        intro _ _ _; simp only [evalDim, bInt, Bool.false_eq_true, ↓reduceIte, Int.sub_self, Int.mul_zero]
      exact ⟨.eq_ord (fun u v w _ _ => (hZ u v w).symm) (.north (Steps.single (.merid_zero _))),
             .eq_ord (fun u v w _ _ => (hZ u v w).symm) (.north (Steps.single (.merid_zero _)))⟩
    | one =>
      have hZ : ∀ u v w : Vert q, (α (evalDSub τ v) - α (evalDSub τ u)) *
          (bInt (evalDim w .one) - bInt (evalDim v .one)) = 0 := by
        intro _ _ _; simp only [evalDim, bInt, ↓reduceIte, Int.sub_self, Int.mul_zero]
      exact ⟨.eq_ord (fun u v w _ _ => (hZ u v w).symm) (.south (Steps.single (.merid_one _))),
             .eq_ord (fun u v w _ _ => (hZ u v w).symm) (.south (Steps.single (.merid_one _)))⟩
    | var j =>
      exact ⟨.merid j .refl ha1, .merid j .refl ha2⟩
  · intro m _ A1 A2 r r' φ1 φ2 tb1 tb2 a1 a2 _ _ hφ iht _ iha ihbd1 ihbd2
    obtain ⟨ω_a, hωa_c, ha⟩ := iha
    have hEdgeEx : ∀ x y : Vert m, ∃ Ω : Simp2 2,
        vertLe x y → CofSat (edgeSub x y) φ1 →
          S2Eval S Ω (tb1.dsubst (DSub.lift (edgeSub x y))) ∧
          S2Eval S Ω (tb2.dsubst (DSub.lift (edgeSub x y))) := by
      intro x y
      cases hle : vertLeBool x y with
      | false =>
        refine ⟨fun _ _ _ => 0, fun hxy _ => ?_⟩
        have ht := vertLeBool_iff.mpr hxy
        rw [hle] at ht; cases ht
      | true =>
        cases hcf : cofEvalId (φ1.dsubst (edgeSub x y)) with
        | false =>
          refine ⟨fun _ _ _ => 0, fun _ hsat => ?_⟩
          have ht := (cofEvalId_dsubst_iff (edgeSub x y) φ1).mpr hsat
          rw [hcf] at ht; cases ht
        | true =>
          have hsat := (cofEvalId_dsubst_iff (edgeSub x y) φ1).mp hcf
          have hSh := cofSat_mono DSub.shift (edgeSub x y) φ1 hsat
          obtain ⟨Ω, _, hΩ⟩ := (iht (DSub.comp DSub.shift (edgeSub x y)) (.var 0) hSh).2
          have ⟨h1, h2⟩ := hΩ DSub.id
          rw [dsubExt_shift_var0, Tm.dsubst_id] at h1 h2
          have hId : (fun u v w => Ω (evalDSub DSub.id u) (evalDSub DSub.id v) (evalDSub DSub.id w)) = Ω := by
            funext u v w; simp only [evalDSub_id]
          rw [hId] at h1 h2
          exact ⟨Ω, fun _ _ => ⟨h1, h2⟩⟩
    obtain ⟨ω_edge, hω_edge⟩ := finVertPair_choice hEdgeEx
    have hCofEq : ∀ x y : Vert m,
        cofEvalId (φ1.dsubst (edgeSub x y)) = cofEvalId (φ2.dsubst (edgeSub x y)) := by
      intro x y
      cases h1 : cofEvalId (φ1.dsubst (edgeSub x y)) <;>
        cases h2 : cofEvalId (φ2.dsubst (edgeSub x y))
      · rfl
      · have hs1 := (hφ (edgeSub x y)).mpr ((cofEvalId_dsubst_iff _ φ2).mp h2)
        have ht := (cofEvalId_dsubst_iff _ φ1).mpr hs1
        rw [h1] at ht; cases ht
      · have hs2 := (hφ (edgeSub x y)).mp ((cofEvalId_dsubst_iff _ φ1).mp h1)
        have ht := (cofEvalId_dsubst_iff _ φ2).mpr hs2
        rw [h2] at ht; cases ht
      · rfl
    refine ⟨fhcomCocycle r r' φ1 ω_a ω_edge, isCocycle2_fhcom r r' φ1 hωa_c ω_edge, fun τ => ?_⟩
    constructor
    · exact s2FhcomSub_eval (fun σ => (ha σ).1)
        (fun x y hxy hsat => (hω_edge x y hxy hsat).1)
        (fun σ hσ => by
          have hSh := cofSat_mono DSub.shift σ φ1 hσ
          obtain ⟨Ω, hΩc, hΩ⟩ := (iht (DSub.comp DSub.shift σ) (.var 0) hSh).2
          rw [dsubExt_shift_var0] at hΩ
          exact ⟨Ω, hΩc, fun δ => (hΩ δ).1⟩)
        (fun σ hσ => by
          obtain ⟨γ, _, hγ⟩ := (ihbd1 σ hσ).2
          have ⟨h1, h2⟩ := hγ DSub.id
          rw [Tm.dsubst_id] at h1 h2
          exact ⟨_, h1, h2⟩)
        τ
    · have h2 := s2FhcomSub_eval (X := A2) (r := r) (r' := r') (φ := φ2) (tb := tb2) (a := a2)
        (fun σ => (ha σ).2)
        (fun x y hxy hsat => (hω_edge x y hxy ((hφ (edgeSub x y)).mpr hsat)).2)
        (fun σ hσ => by
          have hSh := cofSat_mono DSub.shift σ φ1 ((hφ σ).mpr hσ)
          obtain ⟨Ω, hΩc, hΩ⟩ := (iht (DSub.comp DSub.shift σ) (.var 0) hSh).2
          rw [dsubExt_shift_var0] at hΩ
          exact ⟨Ω, hΩc, fun δ => (hΩ δ).2⟩)
        (fun σ hσ => by
          obtain ⟨γ, _, hγ⟩ := (ihbd2 σ ((hφ σ).mpr hσ)).2
          have ⟨h1, h2⟩ := hγ DSub.id
          rw [Tm.dsubst_id] at h1 h2
          exact ⟨_, h1, h2⟩)
        τ
      have hEqFun :
          (fun u v w => fhcomCocycle r r' φ2 ω_a ω_edge (evalDSub τ u) (evalDSub τ v) (evalDSub τ w)) =
          (fun u v w => fhcomCocycle r r' φ1 ω_a ω_edge (evalDSub τ u) (evalDSub τ v) (evalDSub τ w)) := by
        funext u v w
        dsimp only [fhcomCocycle, fhcomEta]
        rw [hCofEq (evalDSub τ v) (evalDSub τ w),
            hCofEq (evalDSub τ u) (evalDSub τ w),
            hCofEq (evalDSub τ u) (evalDSub τ v)]
      rwa [hEqFun] at h2
  · intro _ _ _ _ _ _ _ ih' hexp
    obtain ⟨ω', hω'c, hω'⟩ := ih'
    refine ⟨ω', hω'c, fun τ => ?_⟩
    obtain ⟨v1, v2, hs1, hs2, _, ⟨ω1, _, hω1⟩, _, ⟨ω2, _, hω2⟩⟩ := hexp τ
    have ⟨hv1, hv1'⟩ := hω1 DSub.id
    have ⟨hv2, hv2'⟩ := hω2 DSub.id
    rw [Tm.dsubst_id] at hv1 hv1' hv2 hv2'
    have ⟨h1', h2'⟩ := hω' τ
    exact ⟨s2Eval_expand hs1 (.eq_ord (s2Eval_unique hv1' h1') hv1),
           s2Eval_expand hs2 (.eq_ord (s2Eval_unique hv2' h2') hv2)⟩
  · intro _ _ _ _ _ ⟨ω, hωc, hω⟩
    exact ⟨ω, hωc, fun τ => ⟨(hω τ).2, (hω τ).1⟩⟩
  · intro _ _ _ _ _ _ _ ⟨ω1, hω1c, hω1⟩ ⟨ω2, _, hω2⟩
    have h21 := (hω1 DSub.id).2
    have h22 := (hω2 DSub.id).1
    rw [Tm.dsubst_id] at h21 h22
    have hId1 : (fun u v w => ω1 (evalDSub DSub.id u) (evalDSub DSub.id v) (evalDSub DSub.id w)) = ω1 := by
      funext u v w; simp only [evalDSub_id]
    have hId2 : (fun u v w => ω2 (evalDSub DSub.id u) (evalDSub DSub.id v) (evalDSub DSub.id w)) = ω2 := by
      funext u v w; simp only [evalDSub_id]
    rw [hId1] at h21; rw [hId2] at h22
    have hEq := s2Eval_unique h22 h21
    exact ⟨ω1, hω1c, fun τ => ⟨(hω1 τ).1,
      .eq_ord (fun u v w huv hvw => hEq _ _ _ (evalDSub_mono τ huv) (evalDSub_mono τ hvw)) (hω2 τ).2⟩⟩

private theorem suspRel_s1_cocycle {S : Sig} {d k : Nat} {ψ : DSub k d} {t1 t2 : Tm k 0}
    (h : SuspRel S (S1Per S (d := d)) ψ t1 t2) :
    ∃ ω : Simp2 k, IsCocycle2 ω ∧ S2Eval S ω t1 ∧ S2Eval S ω t2 := by
  obtain ⟨ω, hωc, hω⟩ := suspRel_s1_cocycle_nat h
  have ⟨h1, h2⟩ := hω DSub.id
  rw [Tm.dsubst_id] at h1 h2
  have hId : (fun u v w => ω (evalDSub DSub.id u) (evalDSub DSub.id v) (evalDSub DSub.id w)) = ω := by
    funext u v w; simp only [evalDSub_id]
  rw [hId] at h1 h2
  exact ⟨ω, hωc, h1, h2⟩

/-! ## 4. Constructive `π₂(S²) ≠ 0` (`susp_s1_surf_ne_refl` & `susp_s1_surf_refl_path_empty`) -/

/-- Canonical meridian path `<i> merid base i : PathP (_. Susp S1) north south`. -/
def s2MeridBase {d n : Nat} : Tm d n := .plam (.merid .base (.var 0))

/-- Canonical 2-sphere surface generator `<i j> merid (loop i) j`
    in `PathP (_. PathP (_. Susp S1) north south) (<i> merid base i) (<i> merid base i)`. -/
def s2Surf {d n : Nat} : Tm d n := .plam (.plam (.merid (.loop (.var 1)) (.var 0)))

/-- Constant 2-loop `<i j> merid base j` at `<i> merid base i`. -/
def s2SurfRefl {d n : Nat} : Tm d n := .plam (.plam (.merid .base (.var 0)))

/-- The 2-sphere loop-space type `Ω(Path (Susp S¹) north south, merid base) ≃ Ω²(S²)`. -/
def s2LoopTy {d n : Nat} : Ty d n :=
  .pathP (.pathP (.susp .s1) .north .south) s2MeridBase s2MeridBase

private theorem suspRel_merid_dim {S : Sig} {d m : Nat} {ψ : DSub m d} {a1 a2 : Tm m 0}
    (ha : S1Rel S a1 a2) : ∀ (r : Dim m), SuspRel S (S1Per S (d := d)) ψ (.merid a1 r) (.merid a2 r)
  | .zero => SuspRel.coh_exp SuspRel.north fun _ =>
      .mk (Steps.single (.merid_zero _)) (Steps.single (.merid_zero _)) SuspRel.north SuspRel.north
  | .one => SuspRel.coh_exp SuspRel.south fun _ =>
      .mk (Steps.single (.merid_one _)) (Steps.single (.merid_one _)) SuspRel.south SuspRel.south
  | .var j => SuspRel.merid j ha

private theorem s2MeridBase_rel {S : Sig} {d k : Nat} (σ : DSub k d) :
    (PathPPer (SuspPer S (S1Per S (d := d + 1))) .north .south).rel σ s2MeridBase s2MeridBase := by
  refine ⟨fun {m} τ r => ?_, ?_, ?_⟩
  · refine SuspRel.coh_exp (suspRel_merid_dim S1Rel.base r) fun δ => ?_
    have hstep : Steps S
        ((Tm.papp ((s2MeridBase (d := k) (n := 0)).dsubst τ) r).dsubst δ)
        (.merid .base (r.subst δ)) := by
      simpa only [s2MeridBase, Tm.dsubst, Tm.dsubst1, Dim.subst, DSub.lift, DSub.single, Fin.cases_zero] using
        Steps.single (S := S) (Step.papp_plam (.merid .base (.var 0)) (r.subst δ))
    exact .mk hstep hstep (suspRel_merid_dim S1Rel.base (r.subst δ)) (suspRel_merid_dim S1Rel.base (r.subst δ))
  · exact SuspRel.coh_exp SuspRel.north fun δ =>
      .mk ((Steps.single (Step.papp_plam (.merid .base (.var 0)) .zero)).trans (Steps.single (.merid_zero _)))
        .refl SuspRel.north SuspRel.north
  · exact SuspRel.coh_exp SuspRel.south fun δ =>
      .mk ((Steps.single (Step.papp_plam (.merid .base (.var 0)) .one)).trans (Steps.single (.merid_one _)))
        .refl SuspRel.south SuspRel.south

private theorem papp_papp_s2Surf_steps {S : Sig} {m : Nat} (r1 r2 : Dim m) :
    Steps S (.papp (.papp (s2Surf (d := m) (n := 0)) r1) r2) (.merid (.loop r1) r2) := by
  have h1 : Step S (.papp (s2Surf (d := m) (n := 0)) r1)
      (.plam (.merid (.loop r1.dshift) (.var 0))) := by
    have h0 := Step.papp_plam (S := S) (t := (Tm.plam (.merid (.loop (.var 1)) (.var 0)) : Tm (m + 1) 0)) r1
    have hEq : ((Tm.plam (.merid (.loop (.var 1)) (.var 0)) : Tm (m + 1) 0).dsubst1 r1) =
        .plam (.merid (.loop r1.dshift) (.var 0)) := rfl
    rwa [hEq] at h0
  have h2 : Step S (.papp (.plam (.merid (.loop r1.dshift) (.var 0))) r2) (.merid (.loop r1) r2) := by
    have h0 := Step.papp_plam (S := S) (t := (Tm.merid (.loop r1.dshift) (.var 0) : Tm (m + 1) 0)) r2
    have hEq : (Tm.merid (.loop r1.dshift) (.var 0) : Tm (m + 1) 0).dsubst1 r2 =
        (Tm.merid (.loop r1) r2 : Tm m 0) := by
      simp only [Tm.dsubst1, Tm.dsubst, Dim.dshift, Dim.subst_comp, DSub.single_shift, Dim.subst_id]
      rfl
    rwa [hEq] at h0
  exact (Steps.single (Step.papp_step h1)).trans (Steps.single h2)

private theorem papp_papp_s2SurfRefl_steps {S : Sig} {m : Nat} (r1 r2 : Dim m) :
    Steps S (.papp (.papp (s2SurfRefl (d := m) (n := 0)) r1) r2) (.merid .base r2) := by
  have h1 : Step S (.papp (s2SurfRefl (d := m) (n := 0)) r1) (.plam (.merid .base (.var 0))) := by
    simpa only [s2SurfRefl, Tm.dsubst1, Tm.dsubst, Dim.subst, DSub.lift, DSub.single, Fin.cases_zero] using
      Step.papp_plam (S := S) (.plam (.merid .base (.var 0))) r1
  have h2 : Step S (.papp (.plam (.merid .base (.var 0))) r2) (.merid .base r2) := by
    simpa only [Tm.dsubst1, Tm.dsubst, Dim.subst, DSub.single, Fin.cases_zero] using
      Step.papp_plam (S := S) (.merid .base (.var 0)) r2
  exact (Steps.single (Step.papp_step h1)).trans (Steps.single h2)

private theorem s2Surf_dsubst {m k : Nat} (τ : DSub m k) :
    (s2Surf (d := k) (n := 0)).dsubst τ = s2Surf := rfl

private theorem s2SurfRefl_dsubst {m k : Nat} (τ : DSub m k) :
    (s2SurfRefl (d := k) (n := 0)).dsubst τ = s2SurfRefl := by
  simp only [s2SurfRefl, Tm.dsubst, Dim.subst, DSub.lift, Fin.cases_zero]

private theorem s2MeridBase_dsubst {m k : Nat} (τ : DSub m k) :
    (s2MeridBase (d := k) (n := 0)).dsubst τ = s2MeridBase := by
  simp only [s2MeridBase, Tm.dsubst, Dim.subst, DSub.lift, Fin.cases_zero]

private theorem s2Surf_rel {S : Sig} {d k : Nat} (σ : DSub k d) :
    (PathPPer (PathPPer (SuspPer S (S1Per S (d := d + 2))) .north .south) s2MeridBase s2MeridBase).rel
      σ s2Surf s2Surf := by
  have hLoop0 : ∀ {q : Nat}, S1Rel S (k := q) (.loop .zero) .base :=
    S1Rel.coh_exp S1Rel.base fun _ => .mk (Steps.single .loop_zero) .refl S1Rel.base S1Rel.base
  have hLoop1 : ∀ {q : Nat}, S1Rel S (k := q) (.loop .one) .base :=
    S1Rel.coh_exp S1Rel.base fun _ => .mk (Steps.single .loop_one) .refl S1Rel.base S1Rel.base
  refine ⟨fun {m} τ r1 => ⟨fun {p} ρ r2 => ?_, ?_, ?_⟩, ?_, ?_⟩
  · refine SuspRel.coh_exp (suspRel_merid_dim (s1Rel_loop_dim (r1.subst ρ)) r2) fun δ => ?_
    have hstep : Steps S
        ((Tm.papp ((Tm.papp ((s2Surf (d := k) (n := 0)).dsubst τ) r1).dsubst ρ) r2).dsubst δ)
        (.merid (.loop ((r1.subst ρ).subst δ)) (r2.subst δ)) := by
      simp only [Tm.dsubst, s2Surf_dsubst]
      exact papp_papp_s2Surf_steps ((r1.subst ρ).subst δ) (r2.subst δ)
    exact .mk hstep hstep
      (suspRel_merid_dim (s1Rel_loop_dim ((r1.subst ρ).subst δ)) (r2.subst δ))
      (suspRel_merid_dim (s1Rel_loop_dim ((r1.subst ρ).subst δ)) (r2.subst δ))
  · refine SuspRel.coh_exp SuspRel.north fun δ => ?_
    have hstep : Steps S
        ((Tm.papp (Tm.papp ((s2Surf (d := k) (n := 0)).dsubst τ) r1) .zero).dsubst δ) .north := by
      simp only [Tm.dsubst, s2Surf_dsubst, Dim.subst]
      exact (papp_papp_s2Surf_steps (r1.subst δ) .zero).trans (Steps.single (.merid_zero _))
    exact .mk hstep .refl SuspRel.north SuspRel.north
  · refine SuspRel.coh_exp SuspRel.south fun δ => ?_
    have hstep : Steps S
        ((Tm.papp (Tm.papp ((s2Surf (d := k) (n := 0)).dsubst τ) r1) .one).dsubst δ) .south := by
      simp only [Tm.dsubst, s2Surf_dsubst, Dim.subst]
      exact (papp_papp_s2Surf_steps (r1.subst δ) .one).trans (Steps.single (.merid_one _))
    exact .mk hstep .refl SuspRel.south SuspRel.south
  · refine ⟨fun {m} τ r => ?_, ?_, ?_⟩
    · refine SuspRel.coh_exp (suspRel_merid_dim hLoop0 r) fun δ => ?_
      have hL : Steps S ((Tm.papp ((Tm.papp s2Surf .zero).dsubst τ) r).dsubst δ)
          (.merid (.loop .zero) (r.subst δ)) := by
        simp only [Tm.dsubst, s2Surf_dsubst, Dim.subst]
        exact papp_papp_s2Surf_steps .zero (r.subst δ)
      have hR : Steps S ((Tm.papp ((s2MeridBase (d := k) (n := 0)).dsubst τ) r).dsubst δ)
          (.merid .base (r.subst δ)) := by
        simp only [Tm.dsubst, s2MeridBase_dsubst]
        simpa only [s2MeridBase, Tm.dsubst1, Tm.dsubst, Dim.subst, DSub.single, Fin.cases_zero] using
          Steps.single (S := S) (Step.papp_plam (.merid .base (.var 0)) (r.subst δ))
      exact .mk hL hR
        (suspRel_merid_dim (s1Rel_loop_dim .zero) (r.subst δ))
        (suspRel_merid_dim S1Rel.base (r.subst δ))
    · refine SuspRel.coh_exp SuspRel.north fun δ => ?_
      have hstep : Steps S ((Tm.papp (Tm.papp s2Surf .zero) .zero).dsubst δ) .north := by
        simp only [Tm.dsubst, s2Surf_dsubst, Dim.subst]
        exact (papp_papp_s2Surf_steps .zero .zero).trans (Steps.single (.merid_zero _))
      exact .mk hstep .refl SuspRel.north SuspRel.north
    · refine SuspRel.coh_exp SuspRel.south fun δ => ?_
      have hstep : Steps S ((Tm.papp (Tm.papp s2Surf .zero) .one).dsubst δ) .south := by
        simp only [Tm.dsubst, s2Surf_dsubst, Dim.subst]
        exact (papp_papp_s2Surf_steps .zero .one).trans (Steps.single (.merid_one _))
      exact .mk hstep .refl SuspRel.south SuspRel.south
  · refine ⟨fun {m} τ r => ?_, ?_, ?_⟩
    · refine SuspRel.coh_exp (suspRel_merid_dim hLoop1 r) fun δ => ?_
      have hL : Steps S ((Tm.papp ((Tm.papp s2Surf .one).dsubst τ) r).dsubst δ)
          (.merid (.loop .one) (r.subst δ)) := by
        simp only [Tm.dsubst, s2Surf_dsubst, Dim.subst]
        exact papp_papp_s2Surf_steps .one (r.subst δ)
      have hR : Steps S ((Tm.papp ((s2MeridBase (d := k) (n := 0)).dsubst τ) r).dsubst δ)
          (.merid .base (r.subst δ)) := by
        simp only [Tm.dsubst, s2MeridBase_dsubst]
        simpa only [s2MeridBase, Tm.dsubst1, Tm.dsubst, Dim.subst, DSub.single, Fin.cases_zero] using
          Steps.single (S := S) (Step.papp_plam (.merid .base (.var 0)) (r.subst δ))
      exact .mk hL hR
        (suspRel_merid_dim (s1Rel_loop_dim .one) (r.subst δ))
        (suspRel_merid_dim S1Rel.base (r.subst δ))
    · refine SuspRel.coh_exp SuspRel.north fun δ => ?_
      have hstep : Steps S ((Tm.papp (Tm.papp s2Surf .one) .zero).dsubst δ) .north := by
        simp only [Tm.dsubst, s2Surf_dsubst, Dim.subst]
        exact (papp_papp_s2Surf_steps .one .zero).trans (Steps.single (.merid_zero _))
      exact .mk hstep .refl SuspRel.north SuspRel.north
    · refine SuspRel.coh_exp SuspRel.south fun δ => ?_
      have hstep : Steps S ((Tm.papp (Tm.papp s2Surf .one) .one).dsubst δ) .south := by
        simp only [Tm.dsubst, s2Surf_dsubst, Dim.subst]
        exact (papp_papp_s2Surf_steps .one .one).trans (Steps.single (.merid_one _))
      exact .mk hstep .refl SuspRel.south SuspRel.south

private theorem s2SurfRefl_rel {S : Sig} {d k : Nat} (σ : DSub k d) :
    (PathPPer (PathPPer (SuspPer S (S1Per S (d := d + 2))) .north .south) s2MeridBase s2MeridBase).rel
      σ s2SurfRefl s2SurfRefl := by
  refine ⟨fun {m} τ r1 => ⟨fun {p} ρ r2 => ?_, ?_, ?_⟩, ?_, ?_⟩
  · refine SuspRel.coh_exp (suspRel_merid_dim S1Rel.base r2) fun δ => ?_
    have hstep : Steps S
        ((Tm.papp ((Tm.papp ((s2SurfRefl (d := k) (n := 0)).dsubst τ) r1).dsubst ρ) r2).dsubst δ)
        (.merid .base (r2.subst δ)) := by
      simp only [Tm.dsubst, s2SurfRefl_dsubst]
      exact papp_papp_s2SurfRefl_steps ((r1.subst ρ).subst δ) (r2.subst δ)
    exact .mk hstep hstep
      (suspRel_merid_dim S1Rel.base (r2.subst δ))
      (suspRel_merid_dim S1Rel.base (r2.subst δ))
  · refine SuspRel.coh_exp SuspRel.north fun δ => ?_
    have hstep : Steps S
        ((Tm.papp (Tm.papp ((s2SurfRefl (d := k) (n := 0)).dsubst τ) r1) .zero).dsubst δ) .north := by
      simp only [Tm.dsubst, s2SurfRefl_dsubst, Dim.subst]
      exact (papp_papp_s2SurfRefl_steps (r1.subst δ) .zero).trans (Steps.single (.merid_zero _))
    exact .mk hstep .refl SuspRel.north SuspRel.north
  · refine SuspRel.coh_exp SuspRel.south fun δ => ?_
    have hstep : Steps S
        ((Tm.papp (Tm.papp ((s2SurfRefl (d := k) (n := 0)).dsubst τ) r1) .one).dsubst δ) .south := by
      simp only [Tm.dsubst, s2SurfRefl_dsubst, Dim.subst]
      exact (papp_papp_s2SurfRefl_steps (r1.subst δ) .one).trans (Steps.single (.merid_one _))
    exact .mk hstep .refl SuspRel.south SuspRel.south
  · refine ⟨fun {m} τ r => ?_, ?_, ?_⟩
    · refine SuspRel.coh_exp (suspRel_merid_dim S1Rel.base r) fun δ => ?_
      have hL : Steps S ((Tm.papp ((Tm.papp s2SurfRefl .zero).dsubst τ) r).dsubst δ)
          (.merid .base (r.subst δ)) := by
        simp only [Tm.dsubst, s2SurfRefl_dsubst, Dim.subst]
        exact papp_papp_s2SurfRefl_steps .zero (r.subst δ)
      have hR : Steps S ((Tm.papp ((s2MeridBase (d := k) (n := 0)).dsubst τ) r).dsubst δ)
          (.merid .base (r.subst δ)) := by
        simp only [Tm.dsubst, s2MeridBase_dsubst]
        simpa only [s2MeridBase, Tm.dsubst1, Tm.dsubst, Dim.subst, DSub.single, Fin.cases_zero] using
          Steps.single (S := S) (Step.papp_plam (.merid .base (.var 0)) (r.subst δ))
      exact .mk hL hR
        (suspRel_merid_dim S1Rel.base (r.subst δ))
        (suspRel_merid_dim S1Rel.base (r.subst δ))
    · refine SuspRel.coh_exp SuspRel.north fun δ => ?_
      have hstep : Steps S ((Tm.papp (Tm.papp s2SurfRefl .zero) .zero).dsubst δ) .north := by
        simp only [Tm.dsubst, s2SurfRefl_dsubst, Dim.subst]
        exact (papp_papp_s2SurfRefl_steps .zero .zero).trans (Steps.single (.merid_zero _))
      exact .mk hstep .refl SuspRel.north SuspRel.north
    · refine SuspRel.coh_exp SuspRel.south fun δ => ?_
      have hstep : Steps S ((Tm.papp (Tm.papp s2SurfRefl .zero) .one).dsubst δ) .south := by
        simp only [Tm.dsubst, s2SurfRefl_dsubst, Dim.subst]
        exact (papp_papp_s2SurfRefl_steps .zero .one).trans (Steps.single (.merid_one _))
      exact .mk hstep .refl SuspRel.south SuspRel.south
  · refine ⟨fun {m} τ r => ?_, ?_, ?_⟩
    · refine SuspRel.coh_exp (suspRel_merid_dim S1Rel.base r) fun δ => ?_
      have hL : Steps S ((Tm.papp ((Tm.papp s2SurfRefl .one).dsubst τ) r).dsubst δ)
          (.merid .base (r.subst δ)) := by
        simp only [Tm.dsubst, s2SurfRefl_dsubst, Dim.subst]
        exact papp_papp_s2SurfRefl_steps .one (r.subst δ)
      have hR : Steps S ((Tm.papp ((s2MeridBase (d := k) (n := 0)).dsubst τ) r).dsubst δ)
          (.merid .base (r.subst δ)) := by
        simp only [Tm.dsubst, s2MeridBase_dsubst]
        simpa only [s2MeridBase, Tm.dsubst1, Tm.dsubst, Dim.subst, DSub.single, Fin.cases_zero] using
          Steps.single (S := S) (Step.papp_plam (.merid .base (.var 0)) (r.subst δ))
      exact .mk hL hR
        (suspRel_merid_dim S1Rel.base (r.subst δ))
        (suspRel_merid_dim S1Rel.base (r.subst δ))
    · refine SuspRel.coh_exp SuspRel.north fun δ => ?_
      have hstep : Steps S ((Tm.papp (Tm.papp s2SurfRefl .one) .zero).dsubst δ) .north := by
        simp only [Tm.dsubst, s2SurfRefl_dsubst, Dim.subst]
        exact (papp_papp_s2SurfRefl_steps .one .zero).trans (Steps.single (.merid_zero _))
      exact .mk hstep .refl SuspRel.north SuspRel.north
    · refine SuspRel.coh_exp SuspRel.south fun δ => ?_
      have hstep : Steps S ((Tm.papp (Tm.papp s2SurfRefl .one) .one).dsubst δ) .south := by
        simp only [Tm.dsubst, s2SurfRefl_dsubst, Dim.subst]
        exact (papp_papp_s2SurfRefl_steps .one .one).trans (Steps.single (.merid_one _))
      exact .mk hstep .refl SuspRel.south SuspRel.south

/-- **2-sphere (`Susp S¹`) non-triviality:** the canonical surface 2-loop
    `<i j> merid (loop i) j` is not judgmentally equal to the constant 2-loop
    `<i j> merid base j` under any assumption-free well-formed signature. -/
theorem susp_s1_surf_ne_refl {S : Sig} (hAF : AssumptionFree S) (hSig : SigWf S) :
    ¬ TmEq S (d := 0) [] .nil s2Surf s2SurfRefl s2LoopTy := by
  intro heq
  have hSigOk := sigWf_sound hAF hSig
  have ⟨_, _, hEqOk⟩ := interp_tmEq (SigPrefix.refl S) hSigOk heq
  have hInner : SemTyAt S 0 (d := 1) (.pathP (.susp .s1) .north .south)
      (.pathP (.susp .s1) .north .south)
      (PathPPer (SuspPer S (S1Per S (d := 2))) .north .south) :=
    semTyAt_pathP (semTyAt_susp (semTyAt_s1 (l := 0))) SuspRel.north SuspRel.south
  have hLoopTy : SemTyAt S 0 (d := 0) s2LoopTy s2LoopTy
      (PathPPer (PathPPer (SuspPer S (S1Per S (d := 2))) .north .south) s2MeridBase s2MeridBase) :=
    semTyAt_pathP hInner (s2MeridBase_rel (DSub.single .zero)) (s2MeridBase_rel (DSub.single .one))
  have ⟨hLine, _, _⟩ := closed_eval hEqOk hLoopTy
  have h2 := (hLine (DSub.closed (d := 2)) (.var (0 : Fin 2))).1 DSub.id (.var (1 : Fin 2))
  simp only [SuspPer, Tm.dsubst, s2Surf_dsubst, s2SurfRefl_dsubst, Dim.subst, DSub.id] at h2
  obtain ⟨ω, _, hL, hR⟩ := suspRel_s1_cocycle h2
  have hSurfEval : S2Eval S
      (fun u v w : Vert 2 => ((if v 0 then (1 : Int) else 0) - (if u 0 then 1 else 0)) * (bInt (w 1) - bInt (v 1)))
      (.papp (.papp (s2Surf (d := 2) (n := 0)) (.var 0)) (.var 1)) :=
    .merid (1 : Fin 2) (papp_papp_s2Surf_steps (.var 0) (.var 1)) (.loop (0 : Fin 2) .refl)
  have hReflEval : S2Eval S
      (fun u v w : Vert 2 => ((0 : Int) - 0) * (bInt (w 1) - bInt (v 1)))
      (.papp (.papp (s2SurfRefl (d := 2) (n := 0)) (.var 0)) (.var 1)) :=
    .merid (1 : Fin 2) (papp_papp_s2SurfRefl_steps (.var 0) (.var 1)) (.base .refl)
  have h1 := s2Eval_unique hSurfEval hL (mk2 false false) (mk2 true false) (mk2 true true)
    (vertLeBool_iff.mp rfl) (vertLeBool_iff.mp rfl)
  have h2' := s2Eval_unique hR hReflEval (mk2 false false) (mk2 true false) (mk2 true true)
    (vertLeBool_iff.mp rfl) (vertLeBool_iff.mp rfl)
  have hEq := h1.trans h2'
  exact absurd hEq (by decide)

/-- **Constructive `π₂(S²) ≠ 0` (`Susp S¹` 3-path separation):** in any assumption-free
    well-formed signature `S`, there is no closed 3-path inhabitant of
    `PathP (_. s2LoopTy) s2Surf s2SurfRefl` contracting the 2-sphere surface generator
    to the constant 2-loop. -/
theorem susp_s1_surf_refl_path_empty {S : Sig} (hAF : AssumptionFree S) (hSig : SigWf S) :
    ∀ (p : Tm 0 0), ¬ HasType S (d := 0) [] .nil p (.pathP s2LoopTy s2Surf s2SurfRefl) := by
  intro p hp
  have hSigOk := sigWf_sound hAF hSig
  have ⟨_, _, hpOk⟩ := interp_hasType (SigPrefix.refl S) hSigOk hp
  have hInner1 : SemTyAt S 0 (d := 2) (.pathP (.susp .s1) .north .south)
      (.pathP (.susp .s1) .north .south)
      (PathPPer (SuspPer S (S1Per S (d := 3))) .north .south) :=
    semTyAt_pathP (semTyAt_susp (semTyAt_s1 (l := 0))) SuspRel.north SuspRel.south
  have hInner2 : SemTyAt S 0 (d := 1) s2LoopTy s2LoopTy
      (PathPPer (PathPPer (SuspPer S (S1Per S (d := 3))) .north .south) s2MeridBase s2MeridBase) :=
    semTyAt_pathP hInner1 (s2MeridBase_rel (DSub.single .zero)) (s2MeridBase_rel (DSub.single .one))
  have hOuter : SemTyAt S 0 (d := 0) (.pathP s2LoopTy s2Surf s2SurfRefl)
      (.pathP s2LoopTy s2Surf s2SurfRefl)
      (PathPPer (PathPPer (PathPPer (SuspPer S (S1Per S (d := 3))) .north .south) s2MeridBase s2MeridBase)
        s2Surf s2SurfRefl) :=
    semTyAt_pathP hInner2 (s2Surf_rel (DSub.single .zero)) (s2SurfRefl_rel (DSub.single .one))
  have ⟨hLineOut, hEnd0Out, hEnd1Out⟩ := closed_eval hpOk hOuter
  -- Form the 3-cube `q(x, y, z) := ((p @ x) @ y) @ z` (`x = var 0`, `y = var 1`, `z = var 2`).
  let q : Tm 3 0 := .papp (.papp (.papp (p.dsubst (DSub.closed (d := 3))) (.var 0)) (.var 1)) (.var 2)
  have hq := ((hLineOut (DSub.closed (d := 3)) (.var (0 : Fin 3))).1
    DSub.id (.var (1 : Fin 3))).1 DSub.id (.var (2 : Fin 3))
  simp only [SuspPer, Tm.dsubst_id] at hq
  change SuspRel S (S1Per S (d := 3)) _ q q at hq
  obtain ⟨ω, hωc, hω⟩ := suspRel_s1_cocycle_nat hq
  have hcompClosed : ∀ (δ : DSub 2 3), DSub.comp δ (DSub.closed (d := 3)) = DSub.closed (d := 2) :=
    fun _ => funext fun k => Fin.elim0 k
  -- Helper: evaluate a 2-cube face `δ : DSub 2 3` of `ω` by comparing `q.dsubst δ` to a known target.
  have hFaceEval : ∀ (δ : DSub 2 3) {t : Tm 2 0} {ω_t : Simp2 2} {ψ : DSub 2 3},
      SuspRel S (S1Per S (d := 3)) ψ (q.dsubst δ) t →
      S2Eval S ω_t t →
      cube2Sum (fun u v w => ω (evalDSub δ u) (evalDSub δ v) (evalDSub δ w)) = cube2Sum ω_t := by
    intro δ t ω_t ψ hRel ht
    obtain ⟨ω', _, hL, hR⟩ := suspRel_s1_cocycle hRel
    have h1 := (s2Eval_unique (hω δ).1 hL (mk2 false false) (mk2 true false) (mk2 true true)
      (vertLeBool_iff.mp rfl) (vertLeBool_iff.mp rfl)).trans
      (s2Eval_unique hR ht (mk2 false false) (mk2 true false) (mk2 true true)
        (vertLeBool_iff.mp rfl) (vertLeBool_iff.mp rfl))
    have h2 := (s2Eval_unique (hω δ).1 hL (mk2 false false) (mk2 false true) (mk2 true true)
      (vertLeBool_iff.mp rfl) (vertLeBool_iff.mp rfl)).trans
      (s2Eval_unique hR ht (mk2 false false) (mk2 false true) (mk2 true true)
        (vertLeBool_iff.mp rfl) (vertLeBool_iff.mp rfl))
    dsimp only [cube2Sum]
    omega
  -- Face `x = 0`: `δX0 (y, z) = (0, y, z)`, `q[0/x] ~ surf @ y @ z` ⇒ `faceX0 = 1`.
  let δX0 : DSub 2 3 := Fin.cases .zero (Fin.cases (.var 0) (fun _ => .var 1))
  have hEqX0 : q.dsubst δX0 = .papp (.papp ((Tm.papp p .zero).dsubst (DSub.closed (d := 2))) (.var 0)) (.var 1) := by
    simp only [q, δX0, Tm.dsubst, Tm.dsubst_comp, hcompClosed, Dim.subst]; rfl
  have hRelX0 := (hEnd0Out.1 (DSub.closed (d := 2)) (.var (0 : Fin 2))).1 DSub.id (.var (1 : Fin 2))
  simp only [SuspPer, Tm.dsubst_id, s2Surf_dsubst] at hRelX0
  rw [← hEqX0] at hRelX0
  have hSurf2 : S2Eval S
      (fun u v w : Vert 2 => ((if v 0 then (1 : Int) else 0) - (if u 0 then 1 else 0)) * (bInt (w 1) - bInt (v 1)))
      (.papp (.papp (s2Surf (d := 2) (n := 0)) (.var 0)) (.var 1)) :=
    .merid (1 : Fin 2) (papp_papp_s2Surf_steps (.var 0) (.var 1)) (.loop (0 : Fin 2) .refl)
  have hFX0 := hFaceEval δX0 hRelX0 hSurf2
  -- Face `x = 1`: `δX1 (y, z) = (1, y, z)`, `q[1/x] ~ surfRefl @ y @ z` ⇒ `faceX1 = 0`.
  let δX1 : DSub 2 3 := Fin.cases .one (Fin.cases (.var 0) (fun _ => .var 1))
  have hEqX1 : q.dsubst δX1 = .papp (.papp ((Tm.papp p .one).dsubst (DSub.closed (d := 2))) (.var 0)) (.var 1) := by
    simp only [q, δX1, Tm.dsubst, Tm.dsubst_comp, hcompClosed, Dim.subst]; rfl
  have hRelX1 := (hEnd1Out.1 (DSub.closed (d := 2)) (.var (0 : Fin 2))).1 DSub.id (.var (1 : Fin 2))
  simp only [SuspPer, Tm.dsubst_id, s2SurfRefl_dsubst] at hRelX1
  rw [← hEqX1] at hRelX1
  have hRefl2 : S2Eval S
      (fun u v w : Vert 2 => ((0 : Int) - 0) * (bInt (w 1) - bInt (v 1)))
      (.papp (.papp (s2SurfRefl (d := 2) (n := 0)) (.var 0)) (.var 1)) :=
    .merid (1 : Fin 2) (papp_papp_s2SurfRefl_steps (.var 0) (.var 1)) (.base .refl)
  have hFX1 := hFaceEval δX1 hRelX1 hRefl2
  -- Face `y = 0`: `δY0 (x, z) = (x, 0, z)`, `q[0/y] ~ s2MeridBase @ z` ⇒ `faceY0 = 0`.
  let δY0 : DSub 2 3 := Fin.cases (.var 0) (Fin.cases .zero (fun _ => .var 1))
  have hEqY0 : q.dsubst δY0 = .papp (.papp (.papp (p.dsubst (DSub.closed (d := 2))) (.var 0)) .zero) (.var 1) := by
    simp only [q, δY0, Tm.dsubst, Tm.dsubst_comp, hcompClosed, Dim.subst]; rfl
  have hRelY0 := (hLineOut (DSub.closed (d := 2)) (.var (0 : Fin 2))).2.1.1 DSub.id (.var (1 : Fin 2))
  simp only [SuspPer, Tm.dsubst_id, s2MeridBase_dsubst] at hRelY0
  rw [← hEqY0] at hRelY0
  have hMeridBase2 : S2Eval S
      (fun u v w : Vert 2 => ((0 : Int) - 0) * (bInt (w 1) - bInt (v 1)))
      (.papp (s2MeridBase (d := 2) (n := 0)) (.var 1)) :=
    .merid (1 : Fin 2)
      (by
        simpa only [s2MeridBase, Tm.dsubst1, Tm.dsubst, Dim.subst, DSub.single, Fin.cases_zero] using
          Steps.single (S := S) (Step.papp_plam (.merid .base (.var 0)) (.var (1 : Fin 2))))
      (.base .refl)
  have hFY0 := hFaceEval δY0 hRelY0 hMeridBase2
  -- Face `y = 1`: `δY1 (x, z) = (x, 1, z)`, `q[1/y] ~ s2MeridBase @ z` ⇒ `faceY1 = 0`.
  let δY1 : DSub 2 3 := Fin.cases (.var 0) (Fin.cases .one (fun _ => .var 1))
  have hEqY1 : q.dsubst δY1 = .papp (.papp (.papp (p.dsubst (DSub.closed (d := 2))) (.var 0)) .one) (.var 1) := by
    simp only [q, δY1, Tm.dsubst, Tm.dsubst_comp, hcompClosed, Dim.subst]; rfl
  have hRelY1 := (hLineOut (DSub.closed (d := 2)) (.var (0 : Fin 2))).2.2.1 DSub.id (.var (1 : Fin 2))
  simp only [SuspPer, Tm.dsubst_id, s2MeridBase_dsubst] at hRelY1
  rw [← hEqY1] at hRelY1
  have hFY1 := hFaceEval δY1 hRelY1 hMeridBase2
  -- Face `z = 0`: `δZ0 (x, y) = (x, y, 0)`, `q[0/z] ~ north` ⇒ `faceZ0 = 0`.
  let δZ0 : DSub 2 3 := Fin.cases (.var 0) (Fin.cases (.var 1) (fun _ => .zero))
  have hEqZ0 : q.dsubst δZ0 = .papp (.papp (.papp (p.dsubst (DSub.closed (d := 2))) (.var 0)) (.var 1)) .zero := by
    simp only [q, δZ0, Tm.dsubst, Tm.dsubst_comp, hcompClosed, Dim.subst]; rfl
  have hRelZ0 := ((hLineOut (DSub.closed (d := 2)) (.var (0 : Fin 2))).1 DSub.id (.var (1 : Fin 2))).2.1
  simp only [SuspPer, Tm.dsubst_id] at hRelZ0
  rw [← hEqZ0] at hRelZ0
  have hFZ0 := hFaceEval δZ0 hRelZ0 (.north .refl)
  -- Face `z = 1`: `δZ1 (x, y) = (x, y, 1)`, `q[1/z] ~ south` ⇒ `faceZ1 = 0`.
  let δZ1 : DSub 2 3 := Fin.cases (.var 0) (Fin.cases (.var 1) (fun _ => .one))
  have hEqZ1 : q.dsubst δZ1 = .papp (.papp (.papp (p.dsubst (DSub.closed (d := 2))) (.var 0)) (.var 1)) .one := by
    simp only [q, δZ1, Tm.dsubst, Tm.dsubst_comp, hcompClosed, Dim.subst]; rfl
  have hRelZ1 := ((hLineOut (DSub.closed (d := 2)) (.var (0 : Fin 2))).1 DSub.id (.var (1 : Fin 2))).2.2
  simp only [SuspPer, Tm.dsubst_id] at hRelZ1
  rw [← hEqZ1] at hRelZ1
  have hFZ1 := hFaceEval δZ1 hRelZ1 (.south .refl)
  -- Identify each face's `evalDSub` vertices with `mk3` and close by `kuhn_cube3_boundary_zero`!
  have hEvX0 : ∀ a b : Bool, evalDSub δX0 (mk2 a b) = mk3 false a b := fun a b => by
    funext i
    refine Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.cases rfl (fun l => Fin.elim0 l) k) j) i
  have hEvX1 : ∀ a b : Bool, evalDSub δX1 (mk2 a b) = mk3 true a b := fun a b => by
    funext i
    refine Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.cases rfl (fun l => Fin.elim0 l) k) j) i
  have hEvY0 : ∀ a b : Bool, evalDSub δY0 (mk2 a b) = mk3 a false b := fun a b => by
    funext i
    refine Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.cases rfl (fun l => Fin.elim0 l) k) j) i
  have hEvY1 : ∀ a b : Bool, evalDSub δY1 (mk2 a b) = mk3 a true b := fun a b => by
    funext i
    refine Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.cases rfl (fun l => Fin.elim0 l) k) j) i
  have hEvZ0 : ∀ a b : Bool, evalDSub δZ0 (mk2 a b) = mk3 a b false := fun a b => by
    funext i
    refine Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.cases rfl (fun l => Fin.elim0 l) k) j) i
  have hEvZ1 : ∀ a b : Bool, evalDSub δZ1 (mk2 a b) = mk3 a b true := fun a b => by
    funext i
    refine Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.cases rfl (fun l => Fin.elim0 l) k) j) i
  have hSurfVal : cube2Sum
      (fun u v w : Vert 2 => ((if v 0 then (1 : Int) else 0) - (if u 0 then 1 else 0)) * (bInt (w 1) - bInt (v 1))) = 1 := rfl
  have hZeroVal : cube2Sum (fun u v w : Vert 2 => ((0 : Int) - 0) * (bInt (w 1) - bInt (v 1))) = 0 := rfl
  have hZeroConst : cube2Sum (fun _ _ _ : Vert 2 => (0 : Int)) = 0 := rfl
  rw [hSurfVal] at hFX0
  rw [hZeroVal] at hFX1 hFY0 hFY1
  rw [hZeroConst] at hFZ0 hFZ1
  dsimp only [cube2Sum] at hFX0 hFX1 hFY0 hFY1 hFZ0 hFZ1
  simp only [hEvX0, hEvX1, hEvY0, hEvY1, hEvZ0, hEvZ1] at hFX0 hFX1 hFY0 hFY1 hFZ0 hFZ1
  have hKuhn := kuhn_cube3_boundary_zero hωc
  dsimp only at hKuhn
  omega

/-! ## 3. Propositional Truncation Soundness (`Trunc Empty` & Non-Choice on `Trunc Bool`) -/

private theorem truncRel_empty_false {S : Sig} {d k : Nat} {ψ : DSub k d} {t1 t2 : Tm k 0}
    (h : TruncRel S (EmptyPer (d := d)) ψ t1 t2) : False :=
  TruncRel.ind (fun {_} _ _ _ => False)
    (fun ha => ha)
    (fun _ _ ihx _ _ => ihx)
    (fun _ _ _ _ _ iha _ _ => iha)
    (fun _ ih' _ => ih')
    (fun _ ih => ih)
    (fun _ _ ih _ => ih)
    h

/-- **Truncation of `Empty` is uninhabited (`F5`):** no closed term inhabits `Trunc Empty`
    under any assumption-free well-formed signature. -/
theorem trunc_empty_empty {S : Sig} (hAF : AssumptionFree S) (hSig : SigWf S) :
    ∀ (t : Tm 0 0), ¬ HasType S [] .nil t (.trunc .empty) := by
  intro t ht
  have hSigOk := sigWf_sound hAF hSig
  have ⟨_, _, htOk⟩ := interp_hasType (SigPrefix.refl S) hSigOk ht
  exact truncRel_empty_false (closed_eval htOk (semTyAt_trunc (semTyAt_empty (l := 0))))

/-- **No global choice / splitting out of `Trunc Bool` (`F5`):** no closed function
    `f : Trunc Bool → Bool` satisfies `f (inTrunc true) ≡ true` and `f (inTrunc false) ≡ false`
    under any assumption-free well-formed signature. -/
theorem trunc_no_choice_bool {S : Sig} (hAF : AssumptionFree S) (hSig : SigWf S) :
    ∀ (f : Tm 0 0),
      HasType S [] .nil f (.pi (.trunc .bool) .bool) →
      TmEq S [] .nil (.app f (.inTrunc .true)) .true .bool →
      TmEq S [] .nil (.app f (.inTrunc .false)) .false .bool →
      False := by
  intro f hf ht hfl
  have hNil0 : CtxWf S (d := 0) [] .nil := .nil
  have hNil1 : CtxWf S (d := 1) [] .nil := .nil
  have hInT0 : HasType S (d := 0) [] .nil (.inTrunc .true) (.trunc .bool) := .inTrunc (.true hNil0)
  have hInF0 : HasType S (d := 0) [] .nil (.inTrunc .false) (.trunc .bool) := .inTrunc (.false hNil0)
  have hf1 : HasType S (d := 1) [] .nil f.dshift (.pi (.trunc .bool) .bool) :=
    hf.dsubst DSub.shift
  have hSq1 : HasType S (d := 1) [] .nil (.squash (.inTrunc .true) (.inTrunc .false) (.var 0)) (.trunc .bool) :=
    .squash (.var 0) (.inTrunc (.true hNil1)) (.inTrunc (.false hNil1))
  have hBody : HasType S (d := 1) [] .nil
      (.app f.dshift (.squash (.inTrunc .true) (.inTrunc .false) (.var 0))) .bool :=
    .app hf1 hSq1
  have hDsub0 : (Tm.app f.dshift (.squash (.inTrunc .true) (.inTrunc .false) (.var 0))).dsubst1 .zero =
      .app f (.squash (.inTrunc .true) (.inTrunc .false) .zero) := by
    simp only [Tm.dsubst1, Tm.dsubst, Tm.dshift, Tm.dsubst_comp, DSub.single_shift, Tm.dsubst_id,
      Dim.subst, DSub.single, Fin.cases_zero]
  have hDsub1 : (Tm.app f.dshift (.squash (.inTrunc .true) (.inTrunc .false) (.var 0))).dsubst1 .one =
      .app f (.squash (.inTrunc .true) (.inTrunc .false) .one) := by
    simp only [Tm.dsubst1, Tm.dsubst, Tm.dshift, Tm.dsubst_comp, DSub.single_shift, Tm.dsubst_id,
      Dim.subst, DSub.single, Fin.cases_zero]
  have hEnd0 : TmEq S [] .nil
      ((Tm.app f.dshift (.squash (.inTrunc .true) (.inTrunc .false) (.var 0))).dsubst1 .zero) .true .bool := by
    rw [hDsub0]
    exact .trans (.app_cong (.refl hf) (.squash_zero hInT0 hInF0)) ht
  have hEnd1 : TmEq S [] .nil
      ((Tm.app f.dshift (.squash (.inTrunc .true) (.inTrunc .false) (.var 0))).dsubst1 .one) .false .bool := by
    rw [hDsub1]
    exact .trans (.app_cong (.refl hf) (.squash_one hInT0 hInF0)) hfl
  have hPath : HasType S [] .nil
      (.plam (.app f.dshift (.squash (.inTrunc .true) (.inTrunc .false) (.var 0))))
      (.pathP .bool .true .false) :=
    .plam (.bool hNil1) hBody hEnd0 hEnd1
  exact path_bool_disjoint hAF hSig _ hPath

/-! ## 4. Swan's Identity Type Soundness (`id_bool_disjoint` & `id_s1_not_uip`) -/

private theorem idRel_exists_pathP {S : Sig} {d k : Nat} {RA : CubPer d} (hAv : PerValid S RA)
    {a0 a1 : Tm d 0} {ψ : DSub k d} {t1 t2 : Tm k 0}
    (h : IdRel S RA a0 a1 ψ t1 t2) :
    ∃ p : Tm k 0, (PathPPer RA.dshift a0 a1).rel ψ p p := by
  refine IdRel.ind (fun {_} ψ _ _ => ∃ p, (PathPPer RA.dshift a0 a1).rel ψ p p)
    ?_ ?_ ?_ ?_ ?_ h
  · intro _ _ _ _ p1 _ _ hp _
    exact ⟨p1, (perValid_pathP (hAv.res_valid DSub.shift)).refl_left hp⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ iha _ _
    exact iha
  · intro _ _ _ _ _ _ _ ih' _; exact ih'
  · intro _ _ _ _ _ ih; exact ih
  · intro _ _ _ _ _ _ _ ih1 _; exact ih1

/-- **Swan `Id` boolean disjointness (`F5c`):** no closed term inhabits `Id Bool true false`
    under any assumption-free well-formed signature. -/
theorem id_bool_disjoint {S : Sig} (hAF : AssumptionFree S) (hSig : SigWf S) :
    ∀ (p : Tm 0 0), ¬ HasType S [] .nil p (.id .bool .true .false) := by
  intro p hp
  have hSigOk := sigWf_sound hAF hSig
  have ⟨_, _, hpOk⟩ := interp_hasType (SigPrefix.refl S) hSigOk hp
  have hIdTy : SemTyAt S 0 (d := 0) (.id .bool .true .false) (.id .bool .true .false)
      (IdPer S (BoolPer S) .true .false) :=
    semTyAt_id (semTyAt_bool (l := 0))
      (Or.inl fun _ => by simp only [Tm.dsubst]; exact ⟨.refl, .refl⟩)
      (Or.inr fun _ => by simp only [Tm.dsubst]; exact ⟨.refl, .refl⟩)
  have hRel : IdRel S (BoolPer S) .true .false DSub.id p p := closed_eval hpOk hIdTy
  obtain ⟨q, hLine, h0, h1⟩ := idRel_exists_pathP (perValid_bool (d := 0)) hRel
  have h1Cube := hLine (DSub.closed (d := 1)) (.var 0)
  have hDsub0 : (Tm.papp (q.dsubst (DSub.closed (d := 1))) (.var 0)).dsubst (DSub.single .zero) =
      Tm.papp q .zero := by
    simp only [Tm.dsubst, Tm.dsubst_comp, Dim.subst, DSub.single]
    congr 1
    have hcomp : DSub.comp (DSub.single (.zero : Dim 0)) (DSub.closed (d := 1)) = DSub.id :=
      funext fun x => Fin.elim0 x
    rw [hcomp, Tm.dsubst_id]
  have hDsub1 : (Tm.papp (q.dsubst (DSub.closed (d := 1))) (.var 0)).dsubst (DSub.single .one) =
      Tm.papp q .one := by
    simp only [Tm.dsubst, Tm.dsubst_comp, Dim.subst, DSub.single]
    congr 1
    have hcomp : DSub.comp (DSub.single (.one : Dim 0)) (DSub.closed (d := 1)) = DSub.id :=
      funext fun x => Fin.elim0 x
    rw [hcomp, Tm.dsubst_id]
  rcases h1Cube with hAllTrue | hAllFalse
  · have ⟨hq1True, _⟩ := hAllTrue (DSub.single .one)
    rw [hDsub1] at hq1True
    rcases h1 with h1t | h1f
    · have ⟨_, hft⟩ := h1t DSub.id
      rw [Tm.dsubst_id, Tm.dsubst_id] at hft
      cases steps_nf_eq hft not_step_false
    · have ⟨hq1False, _⟩ := h1f DSub.id
      rw [Tm.dsubst_id] at hq1False
      cases steps_det_nf hq1True hq1False not_step_true not_step_false
  · have ⟨hq0False, _⟩ := hAllFalse (DSub.single .zero)
    rw [hDsub0] at hq0False
    rcases h0 with h0t | h0f
    · have ⟨hq0True, _⟩ := h0t DSub.id
      rw [Tm.dsubst_id] at hq0True
      cases steps_det_nf hq0True hq0False not_step_true not_step_false
    · have ⟨_, htf⟩ := h0f DSub.id
      rw [Tm.dsubst_id, Tm.dsubst_id] at htf
      cases steps_nf_eq htf not_step_true

private inductive IdS1Eval (S : Sig) : {k : Nat} → Int → Tm k 0 → Prop where
  | idIn {k : Nat} {φ : Cof k} {p t : Tm k 0} {α : (Fin (k + 1) → Bool) → Int} {w : Int} :
      Steps S t (.idIn φ p) →
      S1Eval S α (.papp p.dshift (.var 0)) →
      (∀ v : Fin k → Bool, α (Fin.cases true v) - α (Fin.cases false v) = w) →
      IdS1Eval S w t
  | fhcom {k : Nat} {X : Ty k 0} {x0 x1 : Tm k 0} {r r' : Dim k} {φ : Cof k}
      {tb : Tm (k + 1) 0} {a t : Tm k 0} {w : Int} :
      Steps S t (.fhcom (.id X x0 x1) r r' φ tb a) →
      r ≠ r' →
      cofEvalId φ = false →
      IdS1Eval S w a →
      IdS1Eval S w t

private theorem idS1Eval_expand {S : Sig} {k : Nat} {w : Int} {t u : Tm k 0}
    (hs : Steps S t u) (h : IdS1Eval S w u) : IdS1Eval S w t := by
  induction h with
  | idIn h0 hα hw => exact .idIn (hs.trans h0) hα hw
  | fhcom h0 hne hφ ha => exact .fhcom (hs.trans h0) hne hφ ha

private theorem idS1Eval_unique {S : Sig} {k : Nat} {w1 w2 : Int} {t : Tm k 0}
    (h1 : IdS1Eval S w1 t) (h2 : IdS1Eval S w2 t) : w1 = w2 := by
  induction h1 with
  | idIn hs1 hα1 hw1 =>
    cases h2 with
    | idIn hs2 hα2 hw2 =>
      cases steps_det_nf hs1 hs2 not_step_idIn not_step_idIn
      obtain ⟨c, hc⟩ := S1Eval_unique hα1 hα2
      let v0 : Fin k → Bool := fun _ => false
      have e1 := hw1 v0
      have e2 := hw2 v0
      have ht := hc (Fin.cases true v0)
      have hf := hc (Fin.cases false v0)
      omega
    | fhcom hs2 hne2 hφ2 _ =>
      cases steps_det_nf hs1 hs2 not_step_idIn (not_step_fhcom_id hne2 hφ2)
  | fhcom hs1 hne1 hφ1 ha1 ih =>
    cases h2 with
    | idIn hs2 _ _ =>
      cases steps_det_nf hs1 hs2 (not_step_fhcom_id hne1 hφ1) not_step_idIn
    | fhcom hs2 hne2 hφ2 ha2 =>
      cases steps_det_nf hs1 hs2 (not_step_fhcom_id hne1 hφ1) (not_step_fhcom_id hne2 hφ2)
      exact ih ha2

private def IdS1Nat (S : Sig) {k : Nat} (t1 t2 : Tm k 0) : Prop :=
  ∃ w : Int, ∀ {m : Nat} (τ : DSub m k),
    IdS1Eval S w (t1.dsubst τ) ∧ IdS1Eval S w (t2.dsubst τ)

private theorem evalDSub_lift_cases {m k : Nat} (τ : DSub m k) (b : Bool) (v : Fin m → Bool) :
    evalDSub (DSub.lift τ) (Fin.cases b v) = Fin.cases b (evalDSub τ v) := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  simp only [evalDSub, DSub.lift, Fin.cases_succ]
  cases τ j <;> rfl

private theorem idS1FhcomSub_eval {S : Sig} {k p : Nat}
    {X : Ty k 0} {x0 x1 : Tm k 0} {r r' : Dim k} {φ : Cof k} {tb : Tm (k + 1) 0} {a : Tm k 0} {w : Int}
    (ha : ∀ {q : Nat} (σ : DSub q k), IdS1Eval S w (a.dsubst σ))
    (ht_all : ∀ {q : Nat} (σ : DSub q k), CofSat σ φ →
      ∃ wt : Int, ∀ {m : Nat} (δ : DSub m (q + 1)),
        IdS1Eval S wt ((tb.dsubst (DSub.lift σ)).dsubst δ))
    (hbd : ∀ {q : Nat} (σ : DSub q k), CofSat σ φ →
      ∃ wg : Int, IdS1Eval S wg ((tb.dsubst1 r).dsubst σ) ∧ IdS1Eval S wg (a.dsubst σ))
    (τ : DSub p k) :
    IdS1Eval S w ((Tm.fhcom (.id X x0 x1) r r' φ tb a).dsubst τ) := by
  by_cases hrr : r.subst τ = r'.subst τ
  · exact idS1Eval_expand (Steps.single (Step.fhcom_id_refl _ _ _ _ _ _ _ _ hrr)) (ha τ)
  · cases hφτ : cofEvalId (φ.dsubst τ) with
    | true =>
      have hτ : CofSat τ φ := (cofEvalId_dsubst_iff τ φ).mp hφτ
      have hstep : Steps S ((Tm.fhcom (.id X x0 x1) r r' φ tb a).dsubst τ) ((tb.dsubst1 r').dsubst τ) := by
        simp only [Tm.dsubst, Ty.dsubst]
        rw [Tm.dsubst1_dsubst]
        exact Steps.single (Step.fhcom_id_face _ _ _ _ _ _ _ _ hrr hφτ)
      obtain ⟨wt, hwt⟩ := ht_all τ hτ
      have hEndR' : IdS1Eval S wt ((tb.dsubst1 r').dsubst τ) := by
        have h0 := hwt (DSub.single (r'.subst τ))
        rwa [← Tm.dsubst1, ← Tm.dsubst1_dsubst] at h0
      have hEndR : IdS1Eval S wt ((tb.dsubst1 r).dsubst τ) := by
        have h0 := hwt (DSub.single (r.subst τ))
        rwa [← Tm.dsubst1, ← Tm.dsubst1_dsubst] at h0
      obtain ⟨wg, hwg1, hwg2⟩ := hbd τ hτ
      have hEq1 : wt = wg := idS1Eval_unique hEndR hwg1
      have hEq2 : wg = w := idS1Eval_unique hwg2 (ha τ)
      rw [hEq1, hEq2] at hEndR'
      exact idS1Eval_expand hstep hEndR'
    | false =>
      exact .fhcom .refl hrr hφτ (ha τ)

private theorem idRel_s1_nat {S : Sig} {d k : Nat} {ψ : DSub k d} {t1 t2 : Tm k 0}
    (h : IdRel S (S1Per S (d := d)) .base .base ψ t1 t2) : IdS1Nat S t1 t2 := by
  refine IdRel.ind (fun {_} _ u1 u2 => IdS1Nat S u1 u2) ?_ ?_ ?_ ?_ ?_ h
  · intro m _ φ1 φ2 p1 p2 _ hp _
    have hq : S1Rel S (.papp p1.dshift (.var 0)) (.papp p2.dshift (.var 0)) := hp.1 DSub.shift (.var 0)
    obtain ⟨α, hα⟩ := S1Rel_cochain_nat hq
    have h0sub : (Tm.papp p1.dshift (.var 0)).dsubst (DSub.single .zero) = .papp p1 .zero := by
      simp only [Tm.dsubst, Tm.dshift, Tm.dsubst_comp, DSub.single_shift, Tm.dsubst_id,
        Dim.subst, DSub.single, Fin.cases_zero]
    have h1sub : (Tm.papp p1.dshift (.var 0)).dsubst (DSub.single .one) = .papp p1 .one := by
      simp only [Tm.dsubst, Tm.dshift, Tm.dsubst_comp, DSub.single_shift, Tm.dsubst_id,
        Dim.subst, DSub.single, Fin.cases_zero]
    obtain ⟨α0, hα0L, hα0R⟩ := S1Rel_cochain hp.2.1
    obtain ⟨α1, hα1L, hα1R⟩ := S1Rel_cochain hp.2.2
    have hEv0 := (hα (DSub.single .zero)).1
    rw [h0sub] at hEv0
    obtain ⟨c0, hc0⟩ := (S1Eval_unique hEv0 hα0L).trans (S1Eval_unique hα0R (.base .refl))
    have hEv1 := (hα (DSub.single .one)).1
    rw [h1sub] at hEv1
    obtain ⟨c1, hc1⟩ := (S1Eval_unique hEv1 hα1L).trans (S1Eval_unique hα1R (.base .refl))
    refine ⟨c1 - c0, fun τ => ?_⟩
    have hLift := hα (DSub.lift τ)
    have hPsub : ∀ p : Tm m 0, (Tm.papp p.dshift (.var 0)).dsubst (DSub.lift τ) = .papp (p.dsubst τ).dshift (.var 0) :=
      fun p => by
        simp only [Tm.dsubst, Tm.dshift, Tm.dsubst_comp, DSub.shift_lift, Dim.subst, DSub.lift, Fin.cases_zero]
    rw [hPsub p1, hPsub p2] at hLift
    have hDiff : ∀ v : Fin _ → Bool,
        α (evalDSub (DSub.lift τ) (Fin.cases true v)) - α (evalDSub (DSub.lift τ) (Fin.cases false v)) = c1 - c0 := by
      intro v
      rw [evalDSub_lift_cases, evalDSub_lift_cases]
      have e0 := hc0 (evalDSub τ v)
      have e1 := hc1 (evalDSub τ v)
      dsimp only at e0 e1
      rw [evalDSub_single] at e0 e1
      dsimp only [evalDim] at e0 e1
      omega
    exact ⟨.idIn .refl hLift.1 hDiff, .idIn .refl hLift.2 hDiff⟩
  · intro m _ A1 A2 x01 x11 x02 x12 r r' φ1 φ2 tb1 tb2 a1 a2 _ _ _ _ hφ iht _ iha ihbd1 ihbd2
    obtain ⟨w, ha⟩ := iha
    refine ⟨w, fun τ => ⟨?_, ?_⟩⟩
    · exact idS1FhcomSub_eval (fun σ => (ha σ).1)
        (fun σ hσ => by
          have hSh := cofSat_mono DSub.shift σ φ1 hσ
          obtain ⟨wt, hwt⟩ := (iht (DSub.comp DSub.shift σ) (.var 0) hSh).2
          rw [dsubExt_shift_var0] at hwt
          exact ⟨wt, fun δ => (hwt δ).1⟩)
        (fun σ hσ => by
          obtain ⟨wg, hwg⟩ := (ihbd1 σ hσ).2
          have ⟨h1, h2⟩ := hwg DSub.id
          rw [Tm.dsubst_id] at h1 h2
          exact ⟨wg, h1, h2⟩)
        τ
    · exact idS1FhcomSub_eval (fun σ => (ha σ).2)
        (fun σ hσ => by
          have hSh := cofSat_mono DSub.shift σ φ1 ((hφ σ).mpr hσ)
          obtain ⟨wt, hwt⟩ := (iht (DSub.comp DSub.shift σ) (.var 0) hSh).2
          rw [dsubExt_shift_var0] at hwt
          exact ⟨wt, fun δ => (hwt δ).2⟩)
        (fun σ hσ => by
          obtain ⟨wg, hwg⟩ := (ihbd2 σ ((hφ σ).mpr hσ)).2
          have ⟨h1, h2⟩ := hwg DSub.id
          rw [Tm.dsubst_id] at h1 h2
          exact ⟨wg, h1, h2⟩)
        τ
  · intro _ _ _ _ _ _ _ ih' hexp
    obtain ⟨w, hw'⟩ := ih'
    refine ⟨w, fun τ => ?_⟩
    obtain ⟨v1, v2, hs1, hs2, _, ⟨w1, hw1⟩, _, ⟨w2, hw2⟩⟩ := hexp τ
    have ⟨hv1, hv1'⟩ := hw1 DSub.id
    have ⟨hv2, hv2'⟩ := hw2 DSub.id
    rw [Tm.dsubst_id] at hv1 hv1' hv2 hv2'
    have ⟨h1', h2'⟩ := hw' τ
    have hEq1 : w1 = w := idS1Eval_unique hv1' h1'
    have hEq2 : w2 = w := idS1Eval_unique hv2' h2'
    subst hEq1; subst hEq2
    exact ⟨idS1Eval_expand hs1 hv1, idS1Eval_expand hs2 hv2⟩
  · intro _ _ _ _ _ ⟨w, hw⟩
    exact ⟨w, fun τ => ⟨(hw τ).2, (hw τ).1⟩⟩
  · intro _ _ _ _ _ _ _ ⟨w1, hw1⟩ ⟨w2, hw2⟩
    have h21 := (hw1 DSub.id).2
    have h22 := (hw2 DSub.id).1
    rw [Tm.dsubst_id] at h21 h22
    have hEq := idS1Eval_unique h21 h22
    subst hEq
    exact ⟨w1, fun τ => ⟨(hw1 τ).1, (hw2 τ).2⟩⟩

/-- **Failure of UIP for Martin-Löf strict-`J` `Id` on `S¹` (`F5c`):**
    in any assumption-free well-formed signature `S`, there is no closed inhabitant of
    `Id (Id S1 base base) (idIn cbot (<i> loop i)) (reflId base)` joining the fundamental
    circle loop to reflexivity. -/
theorem id_s1_not_uip {S : Sig} (hAF : AssumptionFree S) (hSig : SigWf S) :
    ∀ (q : Tm 0 0),
      ¬ HasType S (d := 0) [] .nil q
        (.id (.id .s1 .base .base) (.idIn .cbot (.plam (.loop (.var 0)))) (.reflId .base)) := by
  intro q hq
  have hSigOk := sigWf_sound hAF hSig
  have ⟨_, _, hqOk⟩ := interp_hasType (SigPrefix.refl S) hSigOk hq
  have hS1v : PerValid S (S1Per S (d := 0)) := perValid_s1
  have hLoopPath : (PathPPer (S1Per S (d := 0)).dshift .base .base).rel DSub.id
      (.plam (.loop (.var 0))) (.plam (.loop (.var 0))) := by
    refine ⟨fun {m} τ r => ?_, ?_, ?_⟩
    · refine S1Rel.coh_exp (s1Rel_loop_dim r) fun δ => ?_
      have hstep : Steps S
          ((Tm.papp ((Tm.plam (.loop (.var 0))).dsubst τ) r).dsubst δ)
          (.loop (r.subst δ)) := by
        simpa only [Tm.dsubst, Tm.dsubst1, Dim.subst, DSub.lift, DSub.single, Fin.cases_zero] using
          Steps.single (S := S) (Step.papp_plam (.loop (.var 0)) (r.subst δ))
      exact .mk hstep hstep (s1Rel_loop_dim (r.subst δ)) (s1Rel_loop_dim (r.subst δ))
    · exact S1Rel.coh_exp S1Rel.base fun δ =>
        .mk ((Steps.single (Step.papp_plam (.loop (.var 0)) .zero)).trans (Steps.single .loop_zero))
            .refl S1Rel.base S1Rel.base
    · exact S1Rel.coh_exp S1Rel.base fun δ =>
        .mk ((Steps.single (Step.papp_plam (.loop (.var 0)) .one)).trans (Steps.single .loop_one))
            .refl S1Rel.base S1Rel.base
  have hLoopId : IdRel S (S1Per S (d := 0)) .base .base DSub.id
      (.idIn .cbot (.plam (.loop (.var 0)))) (.idIn .cbot (.plam (.loop (.var 0)))) :=
    .idIn (fun _ => Iff.rfl) hLoopPath (fun _ _ h => by cases h)
  have hReflId : IdRel S (S1Per S (d := 0)) .base .base DSub.id (.reflId .base) (.reflId .base) :=
    reflId_ok hS1v S1Rel.base S1Rel.base S1Rel.base
  have hInnerTy : SemTyAt S 0 (d := 0) (.id .s1 .base .base) (.id .s1 .base .base)
      (IdPer S (S1Per S (d := 0)) .base .base) :=
    semTyAt_id (semTyAt_s1 (l := 0)) S1Rel.base S1Rel.base
  have hOuterTy := semTyAt_id hInnerTy hLoopId hReflId
  have hRel := closed_eval hqOk hOuterTy
  obtain ⟨p, hLine, h0, h1⟩ := idRel_exists_pathP (perValid_id hS1v) hRel
  have h1Cube : IdRel S (S1Per S (d := 0)) .base .base (DSub.closed (d := 1))
      (.papp (p.dsubst (DSub.closed (d := 1))) (.var 0))
      (.papp (p.dsubst (DSub.closed (d := 1))) (.var 0)) := by
    have h := hLine (DSub.closed (d := 1)) (.var 0)
    rwa [CubPer.res_rel, dsubExt_shift, DSub.comp_id] at h
  obtain ⟨w, hw⟩ := idRel_s1_nat h1Cube
  have hDsub0 : (Tm.papp (p.dsubst (DSub.closed (d := 1))) (.var 0)).dsubst (DSub.single .zero) =
      Tm.papp p .zero := by
    simp only [Tm.dsubst, Tm.dsubst_comp, Dim.subst, DSub.single]
    congr 1
    have hcomp : DSub.comp (DSub.single (.zero : Dim 0)) (DSub.closed (d := 1)) = DSub.id :=
      funext fun x => Fin.elim0 x
    rw [hcomp, Tm.dsubst_id]
  have hDsub1 : (Tm.papp (p.dsubst (DSub.closed (d := 1))) (.var 0)).dsubst (DSub.single .one) =
      Tm.papp p .one := by
    simp only [Tm.dsubst, Tm.dsubst_comp, Dim.subst, DSub.single]
    congr 1
    have hcomp : DSub.comp (DSub.single (.one : Dim 0)) (DSub.closed (d := 1)) = DSub.id :=
      funext fun x => Fin.elim0 x
    rw [hcomp, Tm.dsubst_id]
  have hw0 := (hw (DSub.single .zero)).1
  rw [hDsub0] at hw0
  have hw1 := (hw (DSub.single .one)).1
  rw [hDsub1] at hw1
  obtain ⟨w0, h0nat⟩ := idRel_s1_nat h0
  have ⟨hp0, hLoopEval⟩ := h0nat DSub.id
  rw [Tm.dsubst_id] at hp0
  rw [Tm.dsubst_id, Tm.dsubst_id] at hLoopEval
  obtain ⟨w1, h1nat⟩ := idRel_s1_nat h1
  have ⟨hp1, hReflEval⟩ := h1nat DSub.id
  rw [Tm.dsubst_id] at hp1
  rw [Tm.dsubst_id, Tm.dsubst_id] at hReflEval
  have hLoop1 : IdS1Eval S 1 (.idIn .cbot (.plam (.loop (.var 0)))) :=
    .idIn .refl (.loop (0 : Fin 1) (Steps.single (.papp_plam (.loop (.var 0)) (.var 0))))
      (fun _ => rfl)
  have hRefl0 : IdS1Eval S 0 (.reflId .base) :=
    .idIn .refl (.base (by
      simpa only [Tm.reflId, Tm.dshift, Tm.dsubst, Tm.dsubst1] using
        Steps.single (S := S) (Step.papp_plam (d := 1) .base (.var 0))))
      (fun _ => rfl)
  have e1 : w = w0 := idS1Eval_unique hw0 hp0
  have e2 : w0 = 1 := idS1Eval_unique hLoopEval hLoop1
  have e3 : w = w1 := idS1Eval_unique hw1 hp1
  have e4 : w1 = 0 := idS1Eval_unique hReflEval hRefl0
  omega

/-! ## 5. `F6a` Set Quotient Separation Theorems (`quot_empty_rel_disjoint`, `quot_parity_zero_ne_one`) -/

private inductive QuotInvEval (S : Sig) (P : (k : Nat) → Bool → Tm k 0 → Prop) :
    {k : Nat} → Bool → Tm k 0 → Prop where
  | quotIn {k : Nat} {a t : Tm k 0} {b : Bool} :
      Steps S t (.quotIn a) → P k b a → QuotInvEval S P b t
  | quotEq {k : Nat} {a0 a1 rel t : Tm k 0} {i : Fin k} {b : Bool} :
      Steps S t (.quotEq a0 a1 rel (.var i)) → P k b a0 → QuotInvEval S P b t
  | quotTrunc {k : Nat} {x y p q t : Tm k 0} {i j : Fin k} {b : Bool} :
      Steps S t (.quotTrunc x y p q (.var i) (.var j)) →
      QuotInvEval S P b x → QuotInvEval S P b t
  | fhcom {k : Nat} {A : Ty k 0} {R : Ty k 2} {r r' : Dim k} {φ : Cof k}
      {tb : Tm (k + 1) 0} {a t : Tm k 0} {b : Bool} :
      Steps S t (.fhcom (.quot A R) r r' φ tb a) →
      r ≠ r' → cofEvalId φ = false →
      QuotInvEval S P b a → QuotInvEval S P b t

private theorem quotInvEval_expand {S : Sig} {P : (k : Nat) → Bool → Tm k 0 → Prop}
    {k : Nat} {b : Bool} {t u : Tm k 0}
    (hs : Steps S t u) (h : QuotInvEval S P b u) : QuotInvEval S P b t := by
  induction h with
  | quotIn h0 ha => exact .quotIn (hs.trans h0) ha
  | quotEq h0 ha0 => exact .quotEq (hs.trans h0) ha0
  | quotTrunc h0 hx => exact .quotTrunc (hs.trans h0) hx
  | fhcom h0 hne hφ ha => exact .fhcom (hs.trans h0) hne hφ ha

private theorem quotInvEval_unique {S : Sig} {P : (k : Nat) → Bool → Tm k 0 → Prop}
    {k : Nat} {b1 b2 : Bool} {t : Tm k 0}
    (h1 : QuotInvEval S P b1 t) (h2 : QuotInvEval S P b2 t)
    (hP_unique : ∀ {k : Nat} {b1 b2 : Bool} {a : Tm k 0}, P k b1 a → P k b2 a → b1 = b2) : b1 = b2 := by
  induction h1 with
  | quotIn hs1 ha1 =>
    cases h2 with
    | quotIn hs2 ha2 =>
      cases steps_det_nf hs1 hs2 not_step_quotIn not_step_quotIn
      exact hP_unique ha1 ha2
    | quotEq hs2 _ => cases steps_det_nf hs1 hs2 not_step_quotIn not_step_quotEq_var
    | quotTrunc hs2 _ => cases steps_det_nf hs1 hs2 not_step_quotIn not_step_quotTrunc_var
    | fhcom hs2 hne2 hφ2 _ => cases steps_det_nf hs1 hs2 not_step_quotIn (not_step_fhcom_quot hne2 hφ2)
  | quotEq hs1 ha1 =>
    cases h2 with
    | quotIn hs2 _ => cases steps_det_nf hs1 hs2 not_step_quotEq_var not_step_quotIn
    | quotEq hs2 ha2 =>
      cases steps_det_nf hs1 hs2 not_step_quotEq_var not_step_quotEq_var
      exact hP_unique ha1 ha2
    | quotTrunc hs2 _ => cases steps_det_nf hs1 hs2 not_step_quotEq_var not_step_quotTrunc_var
    | fhcom hs2 hne2 hφ2 _ => cases steps_det_nf hs1 hs2 not_step_quotEq_var (not_step_fhcom_quot hne2 hφ2)
  | quotTrunc hs1 hx1 ih =>
    cases h2 with
    | quotIn hs2 _ => cases steps_det_nf hs1 hs2 not_step_quotTrunc_var not_step_quotIn
    | quotEq hs2 _ => cases steps_det_nf hs1 hs2 not_step_quotTrunc_var not_step_quotEq_var
    | quotTrunc hs2 hx2 =>
      cases steps_det_nf hs1 hs2 not_step_quotTrunc_var not_step_quotTrunc_var
      exact ih hx2
    | fhcom hs2 hne2 hφ2 _ => cases steps_det_nf hs1 hs2 not_step_quotTrunc_var (not_step_fhcom_quot hne2 hφ2)
  | fhcom hs1 hne1 hφ1 ha1 ih =>
    cases h2 with
    | quotIn hs2 _ => cases steps_det_nf hs1 hs2 (not_step_fhcom_quot hne1 hφ1) not_step_quotIn
    | quotEq hs2 _ => cases steps_det_nf hs1 hs2 (not_step_fhcom_quot hne1 hφ1) not_step_quotEq_var
    | quotTrunc hs2 _ => cases steps_det_nf hs1 hs2 (not_step_fhcom_quot hne1 hφ1) not_step_quotTrunc_var
    | fhcom hs2 hne2 hφ2 ha2 =>
      cases steps_det_nf hs1 hs2 (not_step_fhcom_quot hne1 hφ1) (not_step_fhcom_quot hne2 hφ2)
      exact ih ha2

private def QuotInvNat (S : Sig) (P : (k : Nat) → Bool → Tm k 0 → Prop)
    {k : Nat} (t1 t2 : Tm k 0) : Prop :=
  ∃ b : Bool, ∀ {m : Nat} (τ : DSub m k),
    QuotInvEval S P b (t1.dsubst τ) ∧ QuotInvEval S P b (t2.dsubst τ)

private theorem quotInvFhcomSub_eval {S : Sig} {P : (k : Nat) → Bool → Tm k 0 → Prop}
    {k p : Nat} {A : Ty k 0} {R : Ty k 2} {r r' : Dim k} {φ : Cof k}
    {tb : Tm (k + 1) 0} {a : Tm k 0} {b : Bool}
    (ha : ∀ {q : Nat} (σ : DSub q k), QuotInvEval S P b (a.dsubst σ))
    (ht_all : ∀ {q : Nat} (σ : DSub q k), CofSat σ φ →
      ∃ bt : Bool, ∀ {m : Nat} (δ : DSub m (q + 1)),
        QuotInvEval S P bt ((tb.dsubst (DSub.lift σ)).dsubst δ))
    (hbd : ∀ {q : Nat} (σ : DSub q k), CofSat σ φ →
      ∃ bg : Bool, QuotInvEval S P bg ((tb.dsubst1 r).dsubst σ) ∧ QuotInvEval S P bg (a.dsubst σ))
    (hP_unique : ∀ {k : Nat} {b1 b2 : Bool} {a : Tm k 0}, P k b1 a → P k b2 a → b1 = b2)
    (τ : DSub p k) :
    QuotInvEval S P b ((Tm.fhcom (.quot A R) r r' φ tb a).dsubst τ) := by
  by_cases hrr : r.subst τ = r'.subst τ
  · exact quotInvEval_expand (Steps.single (Step.fhcom_quot_refl _ _ _ _ _ _ _ hrr)) (ha τ)
  · cases hφτ : cofEvalId (φ.dsubst τ) with
    | true =>
      have hτ : CofSat τ φ := (cofEvalId_dsubst_iff τ φ).mp hφτ
      have hstep : Steps S ((Tm.fhcom (.quot A R) r r' φ tb a).dsubst τ) ((tb.dsubst1 r').dsubst τ) := by
        simp only [Tm.dsubst, Ty.dsubst]
        rw [Tm.dsubst1_dsubst]
        exact Steps.single (Step.fhcom_quot_face _ _ _ _ _ _ _ hrr hφτ)
      obtain ⟨bt, hbt⟩ := ht_all τ hτ
      have hEndR' : QuotInvEval S P bt ((tb.dsubst1 r').dsubst τ) := by
        have h0 := hbt (DSub.single (r'.subst τ))
        rwa [← Tm.dsubst1, ← Tm.dsubst1_dsubst] at h0
      have hEndR : QuotInvEval S P bt ((tb.dsubst1 r).dsubst τ) := by
        have h0 := hbt (DSub.single (r.subst τ))
        rwa [← Tm.dsubst1, ← Tm.dsubst1_dsubst] at h0
      obtain ⟨bg, hbg1, hbg2⟩ := hbd τ hτ
      have hEq1 : bt = bg := quotInvEval_unique hEndR hbg1 hP_unique
      have hEq2 : bg = b := quotInvEval_unique hbg2 (ha τ) hP_unique
      rw [hEq1, hEq2] at hEndR'
      exact quotInvEval_expand hstep hEndR'
    | false =>
      exact .fhcom .refl hrr hφτ (ha τ)

private theorem quotRel_inv_nat {S : Sig} {d : Nat} {RA : CubPer d} {RR : RelPer d}
    {P : (k : Nat) → Bool → Tm k 0 → Prop}
    (hAv : PerValid S RA)
    (hP_unique : ∀ {k : Nat} {b1 b2 : Bool} {a : Tm k 0}, P k b1 a → P k b2 a → b1 = b2)
    (hA_const : ∀ {k : Nat} {ψ : DSub k d} {a1 a2 : Tm k 0},
      RA.rel ψ a1 a2 → ∃ b : Bool, ∀ {m : Nat} (τ : DSub m k), P m b (a1.dsubst τ) ∧ P m b (a2.dsubst τ))
    (hR_inv : ∀ {k : Nat} {ψ : DSub k d} {a0 a1 rel1 rel2 : Tm k 0},
      RA.rel ψ a0 a0 → RA.rel ψ a1 a1 → RR.rel ψ a0 a1 rel1 rel2 →
      ∀ {b0 b1 : Bool}, P k b0 a0 → P k b1 a1 → b0 = b1)
    {k : Nat} {ψ : DSub k d} {t1 t2 : Tm k 0}
    (h : QuotRel S RA RR ψ t1 t2) : QuotInvNat S P t1 t2 := by
  refine QuotRel.ind (fun {_} _ u1 u2 => QuotInvNat S P u1 u2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · -- 1. quotIn
    intro _ _ _ _ ha
    obtain ⟨b, hb⟩ := hA_const ha
    exact ⟨b, fun τ => ⟨.quotIn .refl (hb τ).1, .quotIn .refl (hb τ).2⟩⟩
  · -- 2. quotEq
    intro _ _ _ _ _ _ _ _ i ha0 ha1 hrel
    obtain ⟨b0, hb0⟩ := hA_const ha0
    obtain ⟨b1, hb1⟩ := hA_const ha1
    have h00 := (hb0 DSub.id).1; rw [Tm.dsubst_id] at h00
    have h10 := (hb1 DSub.id).1; rw [Tm.dsubst_id] at h10
    have hbEq : b0 = b1 := hR_inv (hAv.refl_left ha0) (hAv.refl_left ha1) hrel h00 h10
    subst hbEq
    refine ⟨b0, fun τ => ?_⟩
    simp only [Tm.dsubst, Dim.subst]
    cases τ i with
    | zero =>
      exact ⟨quotInvEval_expand (Steps.single (.quotEq_zero _ _ _)) (.quotIn .refl (hb0 τ).1),
             quotInvEval_expand (Steps.single (.quotEq_zero _ _ _)) (.quotIn .refl (hb0 τ).2)⟩
    | one =>
      exact ⟨quotInvEval_expand (Steps.single (.quotEq_one _ _ _)) (.quotIn .refl (hb1 τ).1),
             quotInvEval_expand (Steps.single (.quotEq_one _ _ _)) (.quotIn .refl (hb1 τ).2)⟩
    | var i' =>
      exact ⟨.quotEq .refl (hb0 τ).1, .quotEq .refl (hb0 τ).2⟩
  · -- 3. quotTrunc
    intro _ _ x1 x2 y1 y2 p1 p2 q1 q2 i j _ ihx _ ihy hp_b hp10_b hp11_b _ _ hq_b hq10_b _ _ _
    obtain ⟨bx, hbx⟩ := ihx
    obtain ⟨by', hby⟩ := ihy
    obtain ⟨bp, hbp⟩ := (hp_b DSub.shift (.var 0)).2
    have hbp0 : QuotInvEval S P bp (.papp p1 .zero) := by
      have h0 := (hbp (DSub.single .zero)).1
      simpa only [Tm.dsubst, Tm.dsubst_comp, DSub.single_shift, Tm.dsubst_id,
        Dim.subst, DSub.single, Fin.cases_zero] using h0
    have hbp1 : QuotInvEval S P bp (.papp p1 .one) := by
      have h0 := (hbp (DSub.single .one)).1
      simpa only [Tm.dsubst, Tm.dsubst_comp, DSub.single_shift, Tm.dsubst_id,
        Dim.subst, DSub.single, Fin.cases_zero] using h0
    have hbx_id := (hbx DSub.id).1; rw [Tm.dsubst_id] at hbx_id
    have hby_id := (hby DSub.id).1; rw [Tm.dsubst_id] at hby_id
    obtain ⟨b10, hb10⟩ := (hp10_b DSub.id).2
    have ⟨hp10_l, hp10_r⟩ := hb10 DSub.id
    simp only [Tm.dsubst, Tm.dsubst_id, Dim.subst] at hp10_l hp10_r
    have hEq_px : bp = bx :=
      (quotInvEval_unique hbp0 hp10_l hP_unique).trans (quotInvEval_unique hp10_r hbx_id hP_unique)
    subst bx
    obtain ⟨b11, hb11⟩ := (hp11_b DSub.id).2
    have ⟨hp11_l, hp11_r⟩ := hb11 DSub.id
    simp only [Tm.dsubst, Tm.dsubst_id, Dim.subst] at hp11_l hp11_r
    have hEq_py : bp = by' :=
      (quotInvEval_unique hbp1 hp11_l hP_unique).trans (quotInvEval_unique hp11_r hby_id hP_unique)
    subst by'
    obtain ⟨bq, hbq⟩ := (hq_b DSub.shift (.var 0)).2
    have hbq0 : QuotInvEval S P bq (.papp q1 .zero) := by
      have h0 := (hbq (DSub.single .zero)).1
      simpa only [Tm.dsubst, Tm.dsubst_comp, DSub.single_shift, Tm.dsubst_id,
        Dim.subst, DSub.single, Fin.cases_zero] using h0
    obtain ⟨bq10, hbq10⟩ := (hq10_b DSub.id).2
    have ⟨hq10_l, hq10_r⟩ := hbq10 DSub.id
    simp only [Tm.dsubst, Tm.dsubst_id, Dim.subst] at hq10_l hq10_r
    have hEq_qx : bq = bp :=
      (quotInvEval_unique hbq0 hq10_l hP_unique).trans (quotInvEval_unique hq10_r hbx_id hP_unique)
    subst bq
    refine ⟨bp, fun τ => ?_⟩
    simp only [Tm.dsubst, Dim.subst]
    cases τ i with
    | zero =>
      have h1 := hbp (dsubExt τ (τ j))
      simp only [Tm.dsubst, Tm.dsubst_comp, dsubExt_comp_shift, Dim.subst_var, dsubExt_zero] at h1
      exact ⟨quotInvEval_expand (Steps.single (.quotTrunc_r0 _ _ _ _ _)) h1.1,
             quotInvEval_expand (Steps.single (.quotTrunc_r0 _ _ _ _ _)) h1.2⟩
    | one =>
      have h1 := hbq (dsubExt τ (τ j))
      simp only [Tm.dsubst, Tm.dsubst_comp, dsubExt_comp_shift, Dim.subst_var, dsubExt_zero] at h1
      exact ⟨quotInvEval_expand (Steps.single (.quotTrunc_r1 _ _ _ _ _)) h1.1,
             quotInvEval_expand (Steps.single (.quotTrunc_r1 _ _ _ _ _)) h1.2⟩
    | var i' =>
      cases τ j with
      | zero =>
        exact ⟨quotInvEval_expand (Steps.single (.quotTrunc_s0 _ _ _ _ i')) (hbx τ).1,
               quotInvEval_expand (Steps.single (.quotTrunc_s0 _ _ _ _ i')) (hbx τ).2⟩
      | one =>
        exact ⟨quotInvEval_expand (Steps.single (.quotTrunc_s1 _ _ _ _ i')) (hby τ).1,
               quotInvEval_expand (Steps.single (.quotTrunc_s1 _ _ _ _ i')) (hby τ).2⟩
      | var j' =>
        exact ⟨.quotTrunc .refl (hbx τ).1, .quotTrunc .refl (hbx τ).2⟩
  · -- 4. fhcom
    intro m _ A1 A2 R1 R2 r r' φ1 φ2 tb1 tb2 a1 a2 _ _ hφ iht _ iha ihbd1 ihbd2
    obtain ⟨b, ha⟩ := iha
    refine ⟨b, fun τ => ⟨?_, ?_⟩⟩
    · exact quotInvFhcomSub_eval (fun σ => (ha σ).1)
        (fun σ hσ => by
          have hSh := cofSat_mono DSub.shift σ φ1 hσ
          obtain ⟨bt, hbt⟩ := (iht (DSub.comp DSub.shift σ) (.var 0) hSh).2
          rw [dsubExt_shift_var0] at hbt
          exact ⟨bt, fun δ => (hbt δ).1⟩)
        (fun σ hσ => by
          obtain ⟨bg, hbg⟩ := (ihbd1 σ hσ).2
          have ⟨h1, h2⟩ := hbg DSub.id
          rw [Tm.dsubst_id] at h1 h2
          exact ⟨bg, h1, h2⟩)
        hP_unique τ
    · exact quotInvFhcomSub_eval (fun σ => (ha σ).2)
        (fun σ hσ => by
          have hSh := cofSat_mono DSub.shift σ φ1 ((hφ σ).mpr hσ)
          obtain ⟨bt, hbt⟩ := (iht (DSub.comp DSub.shift σ) (.var 0) hSh).2
          rw [dsubExt_shift_var0] at hbt
          exact ⟨bt, fun δ => (hbt δ).2⟩)
        (fun σ hσ => by
          obtain ⟨bg, hbg⟩ := (ihbd2 σ ((hφ σ).mpr hσ)).2
          have ⟨h1, h2⟩ := hbg DSub.id
          rw [Tm.dsubst_id] at h1 h2
          exact ⟨bg, h1, h2⟩)
        hP_unique τ
  · -- 5. coh_exp
    intro _ _ _ _ _ _ _ ih' hexp
    obtain ⟨b, hb'⟩ := ih'
    refine ⟨b, fun τ => ?_⟩
    obtain ⟨v1, v2, hs1, hs2, _, ⟨b1, hb1⟩, _, ⟨b2, hb2⟩⟩ := hexp τ
    have ⟨hv1, hv1'⟩ := hb1 DSub.id
    have ⟨hv2, hv2'⟩ := hb2 DSub.id
    rw [Tm.dsubst_id] at hv1 hv1' hv2 hv2'
    have ⟨h1', h2'⟩ := hb' τ
    have hEq1 : b1 = b := quotInvEval_unique hv1' h1' hP_unique
    have hEq2 : b2 = b := quotInvEval_unique hv2' h2' hP_unique
    subst hEq1; subst hEq2
    exact ⟨quotInvEval_expand hs1 hv1, quotInvEval_expand hs2 hv2⟩
  · -- 6. sym
    intro _ _ _ _ _ ⟨b, hb⟩
    exact ⟨b, fun τ => ⟨(hb τ).2, (hb τ).1⟩⟩
  · -- 7. trans
    intro _ _ _ _ _ _ _ ⟨b1, hb1⟩ ⟨b2, hb2⟩
    have h21 := (hb1 DSub.id).2
    have h22 := (hb2 DSub.id).1
    rw [Tm.dsubst_id] at h21 h22
    have hEq := quotInvEval_unique h21 h22 hP_unique
    subst hEq
    exact ⟨b1, fun τ => ⟨(hb1 τ).1, (hb2 τ).2⟩⟩

private def BoolValEval (S : Sig) (k : Nat) (b : Bool) (a : Tm k 0) : Prop :=
  Steps S a (if b then .true else .false)

private theorem boolValEval_unique {S : Sig} {k : Nat} {b1 b2 : Bool} {a : Tm k 0}
    (h1 : BoolValEval S k b1 a) (h2 : BoolValEval S k b2 a) : b1 = b2 := by
  cases b1 <;> cases b2
  · rfl
  · cases steps_det_nf h1 h2 not_step_false not_step_true
  · cases steps_det_nf h1 h2 not_step_true not_step_false
  · rfl

private def emptyRelPer : RelPer 0 where
  rel _ _ _ _ _ := False

/-- **Set quotient with empty relation keeps points disjoint (`F6a`):**
    `quotIn true` and `quotIn false` are never judgmentally equal in `Quot Bool Empty`
    under any assumption-free well-formed signature. -/
theorem quot_empty_rel_disjoint {S : Sig} (hAF : AssumptionFree S) (hSig : SigWf S) :
    ¬ TmEq S (d := 0) [] .nil (.quotIn .true) (.quotIn .false) (.quot .bool .empty) := by
  intro heq
  have hSigOk := sigWf_sound hAF hSig
  have ⟨_, _, hEqOk⟩ := interp_tmEq (SigPrefix.refl S) hSigOk heq
  have hQ : SemTyAt S 0 (d := 0) (.quot .bool .empty) (.quot .bool .empty)
      (QuotPer S (BoolPer S) emptyRelPer) :=
    semTyAt_quot (semTyAt_bool (l := 0)) fun {m} ψ {a01 a02 a11 a12} _ _ => semTyAt_empty (l := 0)
  have hRel : QuotRel S (BoolPer S) emptyRelPer DSub.id (.quotIn .true) (.quotIn .false) :=
    closed_eval hEqOk hQ
  obtain ⟨b, hb⟩ := quotRel_inv_nat (P := BoolValEval S) perValid_bool boolValEval_unique
    (fun h => h.elim (fun ht => ⟨true, ht⟩) (fun hf => ⟨false, hf⟩))
    (fun _ _ hrel => False.elim hrel)
    hRel
  have ⟨hT, hF⟩ := hb DSub.id
  rw [Tm.dsubst_id] at hT hF
  have h1 := quotInvEval_unique hT (.quotIn (b := true) .refl .refl) boolValEval_unique
  have h2 := quotInvEval_unique hF (.quotIn (b := false) .refl .refl) boolValEval_unique
  rw [h1] at h2
  cases h2

/-- Closed parity test `isEven : Nat → Bool` (`0 ↦ true`, `succ n ↦ not (isEven n)`). -/
def isEvenTm {d n : Nat} (t : Tm d n) : Tm d n :=
  .natRec .bool .true (.boolRec .bool (.var 0) .false .true) t

/-- Closed parity equivalence relation `Parity : Nat → Nat → Type 0`:
    `Unit` when `x` and `y` have the same parity, `Empty` otherwise. -/
def parityRelTy : Ty 0 2 :=
  .el (.boolRec (.u .zero) (isEvenTm (.var 1))
    (.boolRec (.u .zero) (isEvenTm (.var 0)) (.cUnit .zero) (.cEmpty .zero))
    (.boolRec (.u .zero) (isEvenTm (.var 0)) (.cEmpty .zero) (.cUnit .zero)))

private def NatParityEval (S : Sig) (k : Nat) (p : Bool) (a : Tm k 0) : Prop :=
  Steps S (isEvenTm a) (if p then .true else .false)

private theorem natParityEval_unique {S : Sig} {k : Nat} {p1 p2 : Bool} {a : Tm k 0}
    (h1 : NatParityEval S k p1 a) (h2 : NatParityEval S k p2 a) : p1 = p2 :=
  boolValEval_unique h1 h2

private def natEven : Nat → Bool
  | 0 => true
  | n + 1 => !(natEven n)

private theorem natPerN_parity {S : Sig} :
    ∀ (n : Nat) {d k : Nat} {ψ : DSub k d} {a1 a2 : Tm k 0},
      (NatPerN S n).rel ψ a1 a2 →
      ∀ {m : Nat} (τ : DSub m k),
        NatParityEval S m (natEven n) (a1.dsubst τ) ∧
        NatParityEval S m (natEven n) (a2.dsubst τ)
  | 0, _, _, _, _, _, h, _, τ => by
    have ⟨h1, h2⟩ := h τ
    exact ⟨(steps_natRec h1).trans (Steps.single (.natRec_zero _ _ _)),
           (steps_natRec h2).trans (Steps.single (.natRec_zero _ _ _))⟩
  | n + 1, _, _, _, _, _, h, _, τ => by
    obtain ⟨v1, v2, hs1, hs2, hv⟩ := h τ
    have ⟨hp1, hp2⟩ := natPerN_parity n hv DSub.id
    rw [Tm.dsubst_id] at hp1 hp2
    have hstep : ∀ {q : Nat} {a v : Tm q 0},
        Steps S a (.succ v) →
        NatParityEval S q (natEven n) v →
        NatParityEval S q (natEven (n + 1)) a := by
      intro q a v hs hpv
      have h1 : Steps S (isEvenTm a)
          (.boolRec .bool (isEvenTm v) .false .true) :=
        (steps_natRec hs).trans (Steps.single (.natRec_succ _ _ _ _))
      have h2 := h1.trans (steps_boolRec hpv)
      simp only [natEven]
      cases hpar : natEven n with
      | true =>
        rw [hpar] at h2
        exact h2.trans (Steps.single (.boolRec_true _ _ _))
      | false =>
        rw [hpar] at h2
        exact h2.trans (Steps.single (.boolRec_false _ _ _))
    exact ⟨hstep hs1 hp1, hstep hs2 hp2⟩

private theorem parityRelTy_steps_same {S : Sig} {k : Nat} (ψ : DSub k 0) {a0 a1 : Tm k 0} {p : Bool}
    (h0 : NatParityEval S k p a0) (h1 : NatParityEval S k p a1) :
    TySteps S ((parityRelTy.dsubst ψ).tsubst2 a0 a1) .unit := by
  have hEq : (parityRelTy.dsubst ψ).tsubst2 a0 a1 =
      .el (.boolRec (.u .zero) (isEvenTm a0)
        (.boolRec (.u .zero) (isEvenTm a1) (.cUnit .zero) (.cEmpty .zero))
        (.boolRec (.u .zero) (isEvenTm a1) (.cEmpty .zero) (.cUnit .zero))) := by
    simp only [parityRelTy, isEvenTm, Ty.dsubst, Ty.tsubst2, Ty.tsubst, Tm.dsubst, Tm.tsubst,
      TSub.pair2, TSub.lift, TSub.lift2, Fin.cases_zero]
    rfl
  rw [hEq]
  cases p with
  | true =>
    have hs : Steps S
        (.boolRec (.u .zero) (isEvenTm a0)
          (.boolRec (.u .zero) (isEvenTm a1) (.cUnit .zero) (.cEmpty .zero))
          (.boolRec (.u .zero) (isEvenTm a1) (.cEmpty .zero) (.cUnit .zero)))
        (.cUnit .zero) :=
      (steps_boolRec h0).trans ((Steps.single (.boolRec_true _ _ _)).trans
        ((steps_boolRec h1).trans (Steps.single (.boolRec_true _ _ _))))
    exact (tySteps_el hs).trans (TySteps.single (.el_cUnit .zero))
  | false =>
    have hs : Steps S
        (.boolRec (.u .zero) (isEvenTm a0)
          (.boolRec (.u .zero) (isEvenTm a1) (.cUnit .zero) (.cEmpty .zero))
          (.boolRec (.u .zero) (isEvenTm a1) (.cEmpty .zero) (.cUnit .zero)))
        (.cUnit .zero) :=
      (steps_boolRec h0).trans ((Steps.single (.boolRec_false _ _ _)).trans
        ((steps_boolRec h1).trans (Steps.single (.boolRec_false _ _ _))))
    exact (tySteps_el hs).trans (TySteps.single (.el_cUnit .zero))

private theorem parityRelTy_steps_diff {S : Sig} {k : Nat} (ψ : DSub k 0) {a0 a1 : Tm k 0} {p0 p1 : Bool}
    (hne : p0 ≠ p1) (h0 : NatParityEval S k p0 a0) (h1 : NatParityEval S k p1 a1) :
    TySteps S ((parityRelTy.dsubst ψ).tsubst2 a0 a1) .empty := by
  have hEq : (parityRelTy.dsubst ψ).tsubst2 a0 a1 =
      .el (.boolRec (.u .zero) (isEvenTm a0)
        (.boolRec (.u .zero) (isEvenTm a1) (.cUnit .zero) (.cEmpty .zero))
        (.boolRec (.u .zero) (isEvenTm a1) (.cEmpty .zero) (.cUnit .zero))) := by
    simp only [parityRelTy, isEvenTm, Ty.dsubst, Ty.tsubst2, Ty.tsubst, Tm.dsubst, Tm.tsubst,
      TSub.pair2, TSub.lift, TSub.lift2, Fin.cases_zero]
    rfl
  rw [hEq]
  cases p0 <;> cases p1
  · exact absurd rfl hne
  · have hs : Steps S
        (.boolRec (.u .zero) (isEvenTm a0)
          (.boolRec (.u .zero) (isEvenTm a1) (.cUnit .zero) (.cEmpty .zero))
          (.boolRec (.u .zero) (isEvenTm a1) (.cEmpty .zero) (.cUnit .zero)))
        (.cEmpty .zero) :=
      (steps_boolRec h0).trans ((Steps.single (.boolRec_false _ _ _)).trans
        ((steps_boolRec h1).trans (Steps.single (.boolRec_true _ _ _))))
    exact (tySteps_el hs).trans (TySteps.single (.el_cEmpty .zero))
  · have hs : Steps S
        (.boolRec (.u .zero) (isEvenTm a0)
          (.boolRec (.u .zero) (isEvenTm a1) (.cUnit .zero) (.cEmpty .zero))
          (.boolRec (.u .zero) (isEvenTm a1) (.cEmpty .zero) (.cUnit .zero)))
        (.cEmpty .zero) :=
      (steps_boolRec h0).trans ((Steps.single (.boolRec_true _ _ _)).trans
        ((steps_boolRec h1).trans (Steps.single (.boolRec_false _ _ _))))
    exact (tySteps_el hs).trans (TySteps.single (.el_cEmpty .zero))
  · exact absurd rfl hne

private def parityRelPer (S : Sig) : RelPer 0 where
  rel {k} _ a0 a1 t1 t2 :=
    (∃ p : Bool, NatParityEval S k p a0 ∧ NatParityEval S k p a1) ∧
    (UnitPer S (d := 0)).rel (DSub.closed (d := k)) t1 t2

private theorem semTyAt_quot_parity {S : Sig} :
    SemTyAt S 0 (d := 0) (.quot .nat parityRelTy) (.quot .nat parityRelTy)
      (QuotPer S (NatPer S) (parityRelPer S)) := by
  refine semTyAt_quot (semTyAt_nat (l := 0)) fun {m} ψ {a01 a02 a11 a12} ha0 ha1 => ?_
  obtain ⟨n0, hn0⟩ := ha0
  obtain ⟨n1, hn1⟩ := ha1
  have hpar0 : ∀ {q : Nat} (τ : DSub q m),
      NatParityEval S q (natEven n0) (a01.dsubst τ) ∧
      NatParityEval S q (natEven n0) (a02.dsubst τ) := fun τ => natPerN_parity n0 hn0 τ
  have hpar1 : ∀ {q : Nat} (τ : DSub q m),
      NatParityEval S q (natEven n1) (a11.dsubst τ) ∧
      NatParityEval S q (natEven n1) (a12.dsubst τ) := fun τ => natPerN_parity n1 hn1 τ
  by_cases hEq : natEven n0 = natEven n1
  · have hAt : (parityRelPer S).at ψ a01 a11 = UnitPer S (d := m) := by
      ext q τ t1 t2
      simp only [RelPer.at, parityRelPer, UnitPer]
      exact ⟨fun h => h.2, fun h => ⟨⟨natEven n0, (hpar0 τ).1, hEq ▸ (hpar1 τ).1⟩, h⟩⟩
    rw [hAt]
    exact .unit fun τ => by
      simp only [Ty.tsubst2_dsubst, Ty.dsubst_comp]
      exact ⟨parityRelTy_steps_same (DSub.comp τ ψ) (hpar0 τ).1 (hEq ▸ (hpar1 τ).1),
             parityRelTy_steps_same (DSub.comp τ ψ) (hpar0 τ).2 (hEq ▸ (hpar1 τ).2)⟩
  · have hAt : (parityRelPer S).at ψ a01 a11 = EmptyPer (d := m) := by
      ext q τ t1 t2
      simp only [RelPer.at, parityRelPer, EmptyPer]
      refine ⟨fun ⟨⟨p, hp0, hp1⟩, _⟩ => ?_, False.elim⟩
      have e0 : p = natEven n0 := natParityEval_unique hp0 (hpar0 τ).1
      have e1 : p = natEven n1 := natParityEval_unique hp1 (hpar1 τ).1
      exact hEq (e0.symm.trans e1)
    rw [hAt]
    exact .empty fun τ => by
      simp only [Ty.tsubst2_dsubst, Ty.dsubst_comp]
      exact ⟨parityRelTy_steps_diff (DSub.comp τ ψ) hEq (hpar0 τ).1 (hpar1 τ).1,
             parityRelTy_steps_diff (DSub.comp τ ψ) hEq (hpar0 τ).2 (hpar1 τ).2⟩

/-- **Constructive non-triviality of `ℤ/2ℤ` set quotients (`F6a`):**
    in any assumption-free well-formed signature `S`, there is no closed path
    `p : PathP (_. Quot Nat Parity) (quotIn zero) (quotIn (succ zero))` joining
    the even class `quotIn zero` to the odd class `quotIn (succ zero)`. -/
theorem quot_parity_zero_ne_one {S : Sig} (hAF : AssumptionFree S) (hSig : SigWf S) :
    ∀ (p : Tm 0 0),
      ¬ HasType S (d := 0) [] .nil p
        (.pathP (Ty.quot .nat parityRelTy).dshift (.quotIn .zero) (.quotIn (.succ .zero))) := by
  intro p hp
  have hSigOk := sigWf_sound hAF hSig
  have ⟨_, _, hpOk⟩ := interp_hasType (SigPrefix.refl S) hSigOk hp
  have hQ := semTyAt_quot_parity (S := S)
  have hQ0 : (QuotPer S (NatPer S) (parityRelPer S)).rel DSub.id (.quotIn .zero) (.quotIn .zero) :=
    .quotIn ⟨0, fun _ => ⟨.refl, .refl⟩⟩
  have hQ1 : (QuotPer S (NatPer S) (parityRelPer S)).rel DSub.id
      (.quotIn (.succ .zero)) (.quotIn (.succ .zero)) :=
    .quotIn ⟨1, fun _ => ⟨.zero, .zero, .refl, .refl, fun _ => ⟨.refl, .refl⟩⟩⟩
  have hPathTy : SemTyAt S 0 (d := 0)
      (.pathP (Ty.quot .nat parityRelTy).dshift (.quotIn .zero) (.quotIn (.succ .zero)))
      (.pathP (Ty.quot .nat parityRelTy).dshift (.quotIn .zero) (.quotIn (.succ .zero)))
      (PathPPer (QuotPer S (NatPer S) (parityRelPer S)).dshift (.quotIn .zero) (.quotIn (.succ .zero))) :=
    semTyAt_pathP (semTyAt_dsubst DSub.shift hQ)
      (by rw [CubPer.res_rel, DSub.single_shift]; exact hQ0)
      (by rw [CubPer.res_rel, DSub.single_shift]; exact hQ1)
  have hP := closed_eval hpOk hPathTy
  have h1Cube : QuotRel S (NatPer S) (parityRelPer S) (DSub.closed (d := 1))
      (.papp (p.dsubst (DSub.closed (d := 1))) (.var 0))
      (.papp (p.dsubst (DSub.closed (d := 1))) (.var 0)) := by
    have h := hP.1 (DSub.closed (d := 1)) (.var 0)
    rwa [CubPer.dshift, CubPer.res_rel, dsubExt_comp_shift, DSub.comp_id] at h
  have hInv : ∀ {k : Nat} {ψ : DSub k 0} {t1 t2 : Tm k 0},
      QuotRel S (NatPer S) (parityRelPer S) ψ t1 t2 → QuotInvNat S (NatParityEval S) t1 t2 :=
    quotRel_inv_nat (RR := parityRelPer S) (P := NatParityEval S) perValid_nat natParityEval_unique
      (fun ⟨n, hn⟩ => ⟨natEven n, fun τ => natPerN_parity n hn τ⟩)
      (fun {_ _ _ _ _ _} _ _ ⟨⟨_, hq0, hq1⟩, _⟩ {_ _} hb0 hb1 =>
        (natParityEval_unique hb0 hq0).trans (natParityEval_unique hq1 hb1))
  obtain ⟨b, hb⟩ := hInv h1Cube
  have hDsub0 : (Tm.papp (p.dsubst (DSub.closed (d := 1))) (.var 0)).dsubst (DSub.single .zero) =
      Tm.papp p .zero := by
    simp only [Tm.dsubst, Tm.dsubst_comp, Dim.subst, DSub.single]
    congr 1
    have hcomp : DSub.comp (DSub.single (.zero : Dim 0)) (DSub.closed (d := 1)) = DSub.id :=
      funext fun x => Fin.elim0 x
    rw [hcomp, Tm.dsubst_id]
  have hDsub1 : (Tm.papp (p.dsubst (DSub.closed (d := 1))) (.var 0)).dsubst (DSub.single .one) =
      Tm.papp p .one := by
    simp only [Tm.dsubst, Tm.dsubst_comp, Dim.subst, DSub.single]
    congr 1
    have hcomp : DSub.comp (DSub.single (.one : Dim 0)) (DSub.closed (d := 1)) = DSub.id :=
      funext fun x => Fin.elim0 x
    rw [hcomp, Tm.dsubst_id]
  have hb0 := (hb (DSub.single .zero)).1; rw [hDsub0] at hb0
  have hb1 := (hb (DSub.single .one)).1; rw [hDsub1] at hb1
  have h0Rel : QuotRel S (NatPer S) (parityRelPer S) DSub.id (.papp p .zero) (.quotIn .zero) := by
    have h := papp_zero_eq hP; rwa [CubPer.dshift, CubPer.res_rel, DSub.single_shift] at h
  have h1Rel : QuotRel S (NatPer S) (parityRelPer S) DSub.id (.papp p .one) (.quotIn (.succ .zero)) := by
    have h := papp_one_eq hP; rwa [CubPer.dshift, CubPer.res_rel, DSub.single_shift] at h
  obtain ⟨b0, h0nat⟩ := hInv h0Rel
  have ⟨hp0, hZ⟩ := h0nat DSub.id; rw [Tm.dsubst_id] at hp0 hZ
  obtain ⟨b1, h1nat⟩ := hInv h1Rel
  have ⟨hp1, hS⟩ := h1nat DSub.id; rw [Tm.dsubst_id] at hp1 hS
  have hZ_true : QuotInvEval S (NatParityEval S) (k := 0) true (.quotIn .zero) :=
    .quotIn .refl (Steps.single (.natRec_zero _ _ _))
  have hS_false : QuotInvEval S (NatParityEval S) (k := 0) false (.quotIn (.succ .zero)) :=
    .quotIn .refl ((Steps.single (.natRec_succ _ _ _ _)).trans
      ((steps_boolRec (Steps.single (.natRec_zero _ _ _))).trans (Steps.single (.boolRec_true _ _ _))))
  have e1 : b = b0 := quotInvEval_unique hb0 hp0 natParityEval_unique
  have e2 : b0 = true := quotInvEval_unique hZ hZ_true natParityEval_unique
  have e3 : b = b1 := quotInvEval_unique hb1 hp1 natParityEval_unique
  have e4 : b1 = false := quotInvEval_unique hS hS_false natParityEval_unique
  rw [e1, e2] at e3; rw [e4] at e3; cases e3

/-! ## 8. Homotopy Pushout Separation (`F6b`: `Pushout Unit Unit Empty` & `Pushout Unit Unit Bool`) -/

private theorem pushoutEmptyToBool_rel {S : Sig} {k : Nat} {ψ : DSub k 0} {x1 x2 : Tm k 0}
    (hx : PushoutRel S (UnitPer S (d := 0)) (UnitPer S (d := 0)) (EmptyPer (d := 0))
      (.lam .empty .tt) (.lam .empty .tt) ψ x1 x2) :
    (BoolPer S (d := k)).rel DSub.id
      (.pushoutRec .bool .true .false .true x1)
      (.pushoutRec .bool .true .false .true x2) := by
  let fE : Tm k 0 := .lam .empty .tt
  have hA : TyOk S (d := k) [] .nil .unit := ⟨0, fun _ _ => ⟨UnitPer S, semTyAt_unit⟩⟩
  have hC : TyOk S (d := k) [] .nil .empty := ⟨0, fun _ _ => ⟨EmptyPer, semTyAt_empty⟩⟩
  have hf : TermOk S (d := k) [] .nil fE (.pi .empty .unit) := by
    intro m ρ σ1 σ2 _ _ l R hR
    have hPi : SemTyAt S 0 (d := m) (.pi .empty .unit) (.pi .empty .unit) (ArrowPer EmptyPer (UnitPer S)) := by
      simpa only [Ty.tshift, Ty.tren] using semTyAt_arrow (semTyAt_empty (S := S) (d := m)) (semTyAt_unit (S := S) (d := m))
    have hEq := semTyAt_unique_left (semTyAt_mono (Nat.zero_le l) hPi) hR
    subst hEq
    intro q τ u1 u2 hu
    exact False.elim hu
  have hM : TyEqOk S (d := k) [] (.snoc .nil (.pushout .unit .unit .empty fE fE)) .bool .bool :=
    ⟨0, fun _ _ => ⟨BoolPer S, semTyAt_bool⟩⟩
  have hfl : TmEqOk S (d := k) [] (.snoc .nil .unit) .true .true (Ty.bool.tsubst TSub.inlPSub) := by
    intro m ρ σ1 σ2 _ _ l R hR
    have hEq := semTyAt_unique_left (semTyAt_mono (Nat.zero_le l) (semTyAt_bool (S := S) (d := m))) hR
    subst hEq
    exact Or.inl fun _ => ⟨.refl, .refl⟩
  have hfr : TmEqOk S (d := k) [] (.snoc .nil .unit) .false .false (Ty.bool.tsubst TSub.inrPSub) := by
    intro m ρ σ1 σ2 _ _ l R hR
    have hEq := semTyAt_unique_left (semTyAt_mono (Nat.zero_le l) (semTyAt_bool (S := S) (d := m))) hR
    subst hEq
    exact Or.inr fun _ => ⟨.refl, .refl⟩
  have hfgEmpty : ∀ {m : Nat} {ρ : DSub m k} {σ1 σ2 : TSub m 0 1},
      CtxRel S (.snoc .nil .empty) ρ σ1 σ2 → False := by
    intro m ρ σ1 σ2 hΓ
    obtain ⟨_, _, hR, hx⟩ := hΓ.2
    have hEq := semTyAt_unique_left (semTyAt_mono (Nat.zero_le _) (semTyAt_empty (S := S) (d := m))) hR
    subst hEq
    exact hx
  have hfgEmptyShift : ∀ {m : Nat} {ρ : DSub m (k + 1)} {σ1 σ2 : TSub m 0 1},
      CtxRel S (.snoc .nil .empty) ρ σ1 σ2 → False := by
    intro m ρ σ1 σ2 hΓ
    obtain ⟨_, _, hR, hx⟩ := hΓ.2
    have hEq := semTyAt_unique_left (semTyAt_mono (Nat.zero_le _) (semTyAt_empty (S := S) (d := m))) hR
    subst hEq
    exact hx
  have hfg : TmEqOk S (d := k + 1) [] (.snoc .nil .empty) .true .true
      (Ty.bool.dshift.tsubst (TSub.gluePSub fE fE)) := fun _ hΓ _ => False.elim (hfgEmptyShift hΓ)
  have hfg0 : TmEqOk S (d := k) [] (.snoc .nil .empty) ((Tm.true : Tm (k + 1) 1).dsubst1 .zero)
      (Tm.true.tsubst (TSub.appVarSub fE)) ((Ty.bool.tsubst TSub.inlPSub).tsubst (TSub.appVarSub fE)) :=
    fun _ hΓ _ => False.elim (hfgEmpty hΓ)
  have hfg1 : TmEqOk S (d := k) [] (.snoc .nil .empty) ((Tm.true : Tm (k + 1) 1).dsubst1 .one)
      (Tm.false.tsubst (TSub.appVarSub fE)) ((Ty.bool.tsubst TSub.inrPSub).tsubst (TSub.appVarSub fE)) :=
    fun _ hΓ _ => False.elim (hfgEmpty hΓ)
  have hxOk : TmEqOk S (d := k) [] .nil x1 x2 (.pushout .unit .unit .empty fE fE) := by
    intro m ρ σ1 σ2 _ _ l R hR
    have hf0 : (ArrowPer (EmptyPer (d := m)) (UnitPer S (d := m))).rel DSub.id (.lam .empty .tt) (.lam .empty .tt) :=
      fun {_} _ _ _ hu => False.elim hu
    have hP : SemTyAt S 0 (.pushout .unit .unit .empty (.lam .empty .tt) (.lam .empty .tt))
        (.pushout .unit .unit .empty (.lam .empty .tt) (.lam .empty .tt))
        (PushoutPer S (UnitPer S) (UnitPer S) EmptyPer (.lam .empty .tt) (.lam .empty .tt)) :=
      semTyAt_pushout semTyAt_unit semTyAt_unit semTyAt_empty hf0 hf0
    have hEq := semTyAt_unique_left (semTyAt_mono (Nat.zero_le l) hP) hR
    subst hEq
    have hRes := hx.res perValid_unit perValid_unit perValid_empty ρ
    have hClosed : DSub.comp ρ ψ = DSub.comp (DSub.id (d := m)) (DSub.closed (d := m)) :=
      funext fun i => Fin.elim0 i
    rw [hClosed] at hRes
    have hPerEq : PushoutPer S (UnitPer S (d := m)) (UnitPer S (d := m)) (EmptyPer (d := m))
        (.lam .empty .tt) (.lam .empty .tt) =
        (PushoutPer S (UnitPer S (d := 0)) (UnitPer S (d := 0)) (EmptyPer (d := 0))
          (.lam .empty .tt) (.lam .empty .tt)).res (DSub.closed (d := m)) := by
      rw [pushoutPer_res]; rfl
    rw [hPerEq, CubPer.res_rel]
    have hNil1 : σ1 = TSub.id := funext fun x => Fin.elim0 x
    have hNil2 : σ2 = TSub.id := funext fun x => Fin.elim0 x
    simpa only [PushoutPer, hNil1, hNil2, Tm.tsubst_id] using hRes
  have hOut := tmEqOk_pushoutRec_cong hA hA hC hf hf hM hfl hfr hfg hfg0 hfg1 hxOk
    (k := k) (ρ := DSub.id) (σ1 := TSub.id) (σ2 := TSub.id)
    (fun _ h => nomatch h) trivial (semTyAt_bool (l := 0))
  simpa only [Tm.dsubst_id, Tm.tsubst_id, Ty.dsubst_id, Ty.tsubst_id] using hOut

/-- **Pushout over `Empty` component disjointness (`F6b`):** in any assumption-free
    well-formed signature `S`, there is no closed path joining `inlP tt` to `inrP tt` in
    `Pushout Unit Unit Empty (λ _. tt) (λ _. tt)`. -/
theorem pushout_empty_inl_ne_inr {S : Sig} (hAF : AssumptionFree S) (hSig : SigWf S) :
    ∀ (p : Tm 0 0),
      ¬ HasType S (d := 0) [] .nil p
        (.pathP
          (Ty.pushout .unit .unit .empty (.lam .empty .tt) (.lam .empty .tt)).dshift
          (.inlP .tt) (.inrP .tt)) := by
  intro p hp
  have hSigOk := sigWf_sound hAF hSig
  have ⟨_, _, hpOk⟩ := interp_hasType (SigPrefix.refl S) hSigOk hp
  let fE : Tm 0 0 := .lam .empty .tt
  have hf0 : (ArrowPer (EmptyPer (d := 0)) (UnitPer S (d := 0))).rel DSub.id fE fE :=
    fun {_} _ _ _ hu => False.elim hu
  have hP0 : SemTyAt S 0 (d := 0)
      (.pushout .unit .unit .empty fE fE) (.pushout .unit .unit .empty fE fE)
      (PushoutPer S (UnitPer S) (UnitPer S) EmptyPer fE fE) :=
    semTyAt_pushout semTyAt_unit semTyAt_unit semTyAt_empty hf0 hf0
  have hInl : (PushoutPer S (UnitPer S) (UnitPer S) EmptyPer fE fE).rel DSub.id (.inlP .tt) (.inlP .tt) :=
    .inlP (fun _ => ⟨.refl, .refl⟩)
  have hInr : (PushoutPer S (UnitPer S) (UnitPer S) EmptyPer fE fE).rel DSub.id (.inrP .tt) (.inrP .tt) :=
    .inrP (fun _ => ⟨.refl, .refl⟩)
  have hPathTy : SemTyAt S 0 (d := 0)
      (.pathP (Ty.pushout .unit .unit .empty fE fE).dshift (.inlP .tt) (.inrP .tt))
      (.pathP (Ty.pushout .unit .unit .empty fE fE).dshift (.inlP .tt) (.inrP .tt))
      (PathPPer (PushoutPer S (UnitPer S) (UnitPer S) EmptyPer fE fE).dshift (.inlP .tt) (.inrP .tt)) :=
    semTyAt_pathP (semTyAt_dsubst DSub.shift hP0)
      (by rw [CubPer.res_rel, DSub.single_shift]; exact hInl)
      (by rw [CubPer.res_rel, DSub.single_shift]; exact hInr)
  have hP := closed_eval hpOk hPathTy
  have h1Cube : PushoutRel S (UnitPer S) (UnitPer S) EmptyPer fE fE (DSub.closed (d := 1))
      (.papp (p.dsubst (DSub.closed (d := 1))) (.var 0))
      (.papp (p.dsubst (DSub.closed (d := 1))) (.var 0)) := by
    have h := hP.1 (DSub.closed (d := 1)) (.var 0)
    rwa [CubPer.dshift, CubPer.res_rel, dsubExt_comp_shift, DSub.comp_id] at h
  have hEnd0 : PushoutRel S (UnitPer S) (UnitPer S) EmptyPer fE fE DSub.id
      (.papp p .zero) (.inlP .tt) := by
    have h := papp_zero_eq hP
    rwa [CubPer.dshift, CubPer.res_rel, DSub.single_shift] at h
  have hEnd1 : PushoutRel S (UnitPer S) (UnitPer S) EmptyPer fE fE DSub.id
      (.papp p .one) (.inrP .tt) := by
    have h := papp_one_eq hP
    rwa [CubPer.dshift, CubPer.res_rel, DSub.single_shift] at h
  have hBool1 := pushoutEmptyToBool_rel h1Cube
  have hBool0 := pushoutEmptyToBool_rel hEnd0
  have hBool1End := pushoutEmptyToBool_rel hEnd1
  have hDsub0 : (Tm.papp (p.dsubst (DSub.closed (d := 1))) (.var 0)).dsubst (DSub.single .zero) =
      Tm.papp p .zero := by
    simp only [Tm.dsubst, Tm.dsubst_comp, Dim.subst, DSub.single]
    congr 1
    have hcomp : DSub.comp (DSub.single (.zero : Dim 0)) (DSub.closed (d := 1)) = DSub.id :=
      funext fun x => Fin.elim0 x
    rw [hcomp, Tm.dsubst_id]
  have hDsub1 : (Tm.papp (p.dsubst (DSub.closed (d := 1))) (.var 0)).dsubst (DSub.single .one) =
      Tm.papp p .one := by
    simp only [Tm.dsubst, Tm.dsubst_comp, Dim.subst, DSub.single]
    congr 1
    have hcomp : DSub.comp (DSub.single (.one : Dim 0)) (DSub.closed (d := 1)) = DSub.id :=
      funext fun x => Fin.elim0 x
    rw [hcomp, Tm.dsubst_id]
  have hp0True : Steps S (.pushoutRec .bool .true .false .true (.papp p .zero)) .true := by
    rcases hBool0 with hT | hF
    · have h := (hT DSub.id).1; rwa [Tm.dsubst_id] at h
    · have h := (hF DSub.id).2; rw [Tm.dsubst_id] at h
      cases steps_det_nf (Steps.single (.pushoutRec_inlP _ _ _ _ _)) h not_step_true not_step_false
  have hp1False : Steps S (.pushoutRec .bool .true .false .true (.papp p .one)) .false := by
    rcases hBool1End with hT | hF
    · have h := (hT DSub.id).2; rw [Tm.dsubst_id] at h
      cases steps_det_nf (Steps.single (.pushoutRec_inrP _ _ _ _ _)) h not_step_false not_step_true
    · have h := (hF DSub.id).1; rwa [Tm.dsubst_id] at h
  rcases hBool1 with hAllTrue | hAllFalse
  · have h := (hAllTrue (DSub.single .one)).1
    rw [Tm.dsubst, hDsub1] at h
    cases steps_det_nf h hp1False not_step_true not_step_false
  · have h := (hAllFalse (DSub.single .zero)).1
    rw [Tm.dsubst, hDsub0] at h
    cases steps_det_nf hp0True h not_step_true not_step_false

private abbrev fgBoolToS1 {d n : Nat} : Tm (d + 1) (n + 1) :=
  .boolRec .s1 (.var 0) (.loop (.var 0)) .base

private theorem pushoutBoolToS1_rel {S : Sig} {k : Nat} {ψ : DSub k 0} {x1 x2 : Tm k 0}
    (hx : PushoutRel S (UnitPer S (d := 0)) (UnitPer S (d := 0)) (BoolPer S (d := 0))
      (.lam .bool .tt) (.lam .bool .tt) ψ x1 x2) :
    S1Rel S
      (.pushoutRec .s1 .base .base fgBoolToS1 x1)
      (.pushoutRec .s1 .base .base fgBoolToS1 x2) := by
  let fB : Tm k 0 := .lam .bool .tt
  have hA : TyOk S (d := k) [] .nil .unit := ⟨0, fun _ _ => ⟨UnitPer S, semTyAt_unit⟩⟩
  have hC : TyOk S (d := k) [] .nil .bool := ⟨0, fun _ _ => ⟨BoolPer S, semTyAt_bool⟩⟩
  have hf : TermOk S (d := k) [] .nil fB (.pi .bool .unit) := by
    intro m ρ σ1 σ2 _ _ l R hR
    have hPi : SemTyAt S 0 (d := m) (.pi .bool .unit) (.pi .bool .unit) (ArrowPer (BoolPer S) (UnitPer S)) := by
      simpa only [Ty.tshift, Ty.tren] using semTyAt_arrow (semTyAt_bool (S := S) (d := m)) (semTyAt_unit (S := S) (d := m))
    have hEq := semTyAt_unique_left (semTyAt_mono (Nat.zero_le l) hPi) hR
    subst hEq
    intro q τ u1 u2 _ _ δ
    simp only [Tm.dsubst, Tm.tsubst, fB]
    exact ⟨Steps.single (.app_lam _ _ _), Steps.single (.app_lam _ _ _)⟩
  have hM : TyEqOk S (d := k) [] (.snoc .nil (.pushout .unit .unit .bool fB fB)) .s1 .s1 :=
    ⟨0, fun _ _ => ⟨S1Per S, semTyAt_s1⟩⟩
  have hfl : TmEqOk S (d := k) [] (.snoc .nil .unit) .base .base (Ty.s1.tsubst TSub.inlPSub) := by
    intro m ρ σ1 σ2 _ _ l R hR
    have hEq := semTyAt_unique_left (semTyAt_mono (Nat.zero_le l) (semTyAt_s1 (S := S) (d := m))) hR
    subst hEq
    exact S1Rel.base
  have hfr : TmEqOk S (d := k) [] (.snoc .nil .unit) .base .base (Ty.s1.tsubst TSub.inrPSub) := hfl
  have hfg : TmEqOk S (d := k + 1) [] (.snoc .nil .bool) fgBoolToS1 fgBoolToS1
      (Ty.s1.dshift.tsubst (TSub.gluePSub fB fB)) := by
    intro m ρ σ1 σ2 _ hΓ l R hR
    have hEq := semTyAt_unique_left (semTyAt_mono (Nat.zero_le l) (semTyAt_s1 (S := S) (d := m))) hR
    subst hEq
    obtain ⟨_, _, hRC, hc⟩ := hΓ.2
    have hEqC := semTyAt_unique_left (semTyAt_mono (Nat.zero_le _) (semTyAt_bool (S := S) (d := m))) hRC
    subst hEqC
    rcases hc with hT | hF
    · refine S1Rel.coh_exp (s1Rel_loop_dim (ρ 0)) fun δ => ?_
      have ⟨hs1, hs2⟩ := hT δ
      refine .mk ?_ ?_ (s1Rel_loop_dim ((ρ 0).subst δ)) (s1Rel_loop_dim ((ρ 0).subst δ))
      · exact (steps_boolRec hs1).trans (Steps.single (.boolRec_true _ _ _))
      · exact (steps_boolRec hs2).trans (Steps.single (.boolRec_true _ _ _))
    · refine S1Rel.coh_exp S1Rel.base fun δ => ?_
      have ⟨hs1, hs2⟩ := hF δ
      refine .mk ?_ ?_ S1Rel.base S1Rel.base
      · exact (steps_boolRec hs1).trans (Steps.single (.boolRec_false _ _ _))
      · exact (steps_boolRec hs2).trans (Steps.single (.boolRec_false _ _ _))
  have hfg0 : TmEqOk S (d := k) [] (.snoc .nil .bool) (fgBoolToS1.dsubst1 .zero)
      (Tm.base.tsubst (TSub.appVarSub fB)) ((Ty.s1.tsubst TSub.inlPSub).tsubst (TSub.appVarSub fB)) := by
    intro m ρ σ1 σ2 _ hΓ l R hR
    have hEq := semTyAt_unique_left (semTyAt_mono (Nat.zero_le l) (semTyAt_s1 (S := S) (d := m))) hR
    subst hEq
    obtain ⟨_, _, hRC, hc⟩ := hΓ.2
    have hEqC := semTyAt_unique_left (semTyAt_mono (Nat.zero_le _) (semTyAt_bool (S := S) (d := m))) hRC
    subst hEqC
    rcases hc with hT | hF
    · refine S1Rel.coh_exp S1Rel.base fun δ => ?_
      have hs1 := (hT δ).1
      have hst : Steps S (.boolRec .s1 ((σ1 0).dsubst δ) (.loop .zero) .base) .base :=
        (steps_boolRec hs1).trans ((Steps.single (.boolRec_true _ _ _)).trans (Steps.single .loop_zero))
      simpa only [fgBoolToS1, Tm.dsubst1, Tm.dsubst, Tm.tsubst, Ty.dsubst, Ty.tsubst, Dim.subst,
        DSub.single, Fin.cases_zero] using S1Exp.mk hst .refl S1Rel.base S1Rel.base
    · refine S1Rel.coh_exp S1Rel.base fun δ => ?_
      have hs1 := (hF δ).1
      have hst : Steps S (.boolRec .s1 ((σ1 0).dsubst δ) (.loop .zero) .base) .base :=
        (steps_boolRec hs1).trans (Steps.single (.boolRec_false _ _ _))
      simpa only [fgBoolToS1, Tm.dsubst1, Tm.dsubst, Tm.tsubst, Ty.dsubst, Ty.tsubst, Dim.subst,
        DSub.single, Fin.cases_zero] using S1Exp.mk hst .refl S1Rel.base S1Rel.base
  have hfg1 : TmEqOk S (d := k) [] (.snoc .nil .bool) (fgBoolToS1.dsubst1 .one)
      (Tm.base.tsubst (TSub.appVarSub fB)) ((Ty.s1.tsubst TSub.inrPSub).tsubst (TSub.appVarSub fB)) := by
    intro m ρ σ1 σ2 _ hΓ l R hR
    have hEq := semTyAt_unique_left (semTyAt_mono (Nat.zero_le l) (semTyAt_s1 (S := S) (d := m))) hR
    subst hEq
    obtain ⟨_, _, hRC, hc⟩ := hΓ.2
    have hEqC := semTyAt_unique_left (semTyAt_mono (Nat.zero_le _) (semTyAt_bool (S := S) (d := m))) hRC
    subst hEqC
    rcases hc with hT | hF
    · refine S1Rel.coh_exp S1Rel.base fun δ => ?_
      have hs1 := (hT δ).1
      have hst : Steps S (.boolRec .s1 ((σ1 0).dsubst δ) (.loop .one) .base) .base :=
        (steps_boolRec hs1).trans ((Steps.single (.boolRec_true _ _ _)).trans (Steps.single .loop_one))
      simpa only [fgBoolToS1, Tm.dsubst1, Tm.dsubst, Tm.tsubst, Ty.dsubst, Ty.tsubst, Dim.subst,
        DSub.single, Fin.cases_zero] using S1Exp.mk hst .refl S1Rel.base S1Rel.base
    · refine S1Rel.coh_exp S1Rel.base fun δ => ?_
      have hs1 := (hF δ).1
      have hst : Steps S (.boolRec .s1 ((σ1 0).dsubst δ) (.loop .one) .base) .base :=
        (steps_boolRec hs1).trans (Steps.single (.boolRec_false _ _ _))
      simpa only [fgBoolToS1, Tm.dsubst1, Tm.dsubst, Tm.tsubst, Ty.dsubst, Ty.tsubst, Dim.subst,
        DSub.single, Fin.cases_zero] using S1Exp.mk hst .refl S1Rel.base S1Rel.base
  have hxOk : TmEqOk S (d := k) [] .nil x1 x2 (.pushout .unit .unit .bool fB fB) := by
    intro m ρ σ1 σ2 _ _ l R hR
    have hf0 : (ArrowPer (BoolPer S (d := m)) (UnitPer S (d := m))).rel DSub.id (.lam .bool .tt) (.lam .bool .tt) :=
      fun {_} _ _ _ _ {_} _ => ⟨Steps.single (.app_lam _ _ _), Steps.single (.app_lam _ _ _)⟩
    have hP : SemTyAt S 0 (.pushout .unit .unit .bool (.lam .bool .tt) (.lam .bool .tt))
        (.pushout .unit .unit .bool (.lam .bool .tt) (.lam .bool .tt))
        (PushoutPer S (UnitPer S) (UnitPer S) (BoolPer S) (.lam .bool .tt) (.lam .bool .tt)) :=
      semTyAt_pushout semTyAt_unit semTyAt_unit semTyAt_bool hf0 hf0
    have hEq := semTyAt_unique_left (semTyAt_mono (Nat.zero_le l) hP) hR
    subst hEq
    have hRes := hx.res perValid_unit perValid_unit perValid_bool ρ
    have hClosed : DSub.comp ρ ψ = DSub.comp (DSub.id (d := m)) (DSub.closed (d := m)) :=
      funext fun i => Fin.elim0 i
    rw [hClosed] at hRes
    have hPerEq : PushoutPer S (UnitPer S (d := m)) (UnitPer S (d := m)) (BoolPer S (d := m))
        (.lam .bool .tt) (.lam .bool .tt) =
        (PushoutPer S (UnitPer S (d := 0)) (UnitPer S (d := 0)) (BoolPer S (d := 0))
          (.lam .bool .tt) (.lam .bool .tt)).res (DSub.closed (d := m)) := by
      rw [pushoutPer_res]; rfl
    rw [hPerEq, CubPer.res_rel]
    have hNil1 : σ1 = TSub.id := funext fun x => Fin.elim0 x
    have hNil2 : σ2 = TSub.id := funext fun x => Fin.elim0 x
    simpa only [PushoutPer, hNil1, hNil2, Tm.tsubst_id] using hRes
  have hOut := tmEqOk_pushoutRec_cong hA hA hC hf hf hM hfl hfr hfg hfg0 hfg1 hxOk
    (k := k) (ρ := DSub.id) (σ1 := TSub.id) (σ2 := TSub.id)
    (fun _ h => nomatch h) trivial (semTyAt_s1 (l := 0))
  simpa only [S1Per, Tm.dsubst_id, Tm.tsubst_id, Ty.dsubst_id, Ty.tsubst_id] using hOut

/-- **Non-triviality of `Pushout Unit Unit Bool` (`S¹ ≃ Pushout Unit Unit Bool`, `F6b`):**
    in any assumption-free well-formed signature `S`, there is no closed higher path joining
    `<i> glueP (λ _. tt) (λ _. tt) true i` to `<i> glueP (λ _. tt) (λ _. tt) false i`
    in `Pushout Unit Unit Bool (λ _. tt) (λ _. tt)`. -/
theorem pushout_bool_loop_ne_refl {S : Sig} (hAF : AssumptionFree S) (hSig : SigWf S) :
    ∀ (p : Tm 0 0),
      ¬ HasType S (d := 0) [] .nil p
        (.pathP
          (.pathP
            (Ty.pushout .unit .unit .bool (.lam .bool .tt) (.lam .bool .tt)).dshift
            (.inlP .tt) (.inrP .tt))
          (.plam (.glueP (.lam .bool .tt) (.lam .bool .tt) .true (.var 0)))
          (.plam (.glueP (.lam .bool .tt) (.lam .bool .tt) .false (.var 0)))) := by
  intro p hp
  have hSigOk := sigWf_sound hAF hSig
  have ⟨_, _, hpOk⟩ := interp_hasType (SigPrefix.refl S) hSigOk hp
  let fB : Tm 0 0 := .lam .bool .tt
  let RP : CubPer 0 := PushoutPer S (UnitPer S) (UnitPer S) (BoolPer S) fB fB
  have hfB : (ArrowPer (BoolPer S (d := 0)) (UnitPer S (d := 0))).rel DSub.id fB fB :=
    fun {_} _ _ _ _ {_} _ => ⟨Steps.single (.app_lam _ _ _), Steps.single (.app_lam _ _ _)⟩
  have hP0 : SemTyAt S 0 (d := 0)
      (.pushout .unit .unit .bool fB fB) (.pushout .unit .unit .bool fB fB) RP :=
    semTyAt_pushout semTyAt_unit semTyAt_unit semTyAt_bool hfB hfB
  have hInnerTy : SemTyAt S 0 (d := 1)
      (.pathP (Ty.pushout .unit .unit .bool (.lam .bool .tt) (.lam .bool .tt)).dshift (.inlP .tt) (.inrP .tt))
      (.pathP (Ty.pushout .unit .unit .bool (.lam .bool .tt) (.lam .bool .tt)).dshift (.inlP .tt) (.inrP .tt))
      (PathPPer (RP.res (DSub.closed (d := 2))) (.inlP .tt) (.inrP .tt)) := by
    have hP2 : SemTyAt S 0 (d := 2)
        (Ty.pushout .unit .unit .bool (.lam .bool .tt) (.lam .bool .tt)).dshift
        (Ty.pushout .unit .unit .bool (.lam .bool .tt) (.lam .bool .tt)).dshift
        (RP.res (DSub.closed (d := 2))) := by
      have h := semTyAt_dsubst (DSub.closed (d := 2)) hP0
      exact h
    exact semTyAt_pathP hP2
      (by rw [CubPer.res_rel]; exact PushoutRel.inlP (fun {_} _ => ⟨.refl, .refl⟩))
      (by rw [CubPer.res_rel]; exact PushoutRel.inrP (fun {_} _ => ⟨.refl, .refl⟩))
  have hCompClosed : ∀ {m k : Nat} (ψ : DSub m k),
      DSub.comp ψ (DSub.closed (d := k)) = DSub.closed (d := m) :=
    fun _ => funext fun i => Fin.elim0 i
  have hGlueDim : ∀ {m : Nat} (b : Tm m 0) (hb : (BoolPer S (d := 0)).rel (DSub.closed (d := m)) b b)
      (r : Dim m), PushoutRel S (UnitPer S) (UnitPer S) (BoolPer S) fB fB (DSub.closed (d := m))
        (.glueP (.lam .bool .tt) (.lam .bool .tt) b r)
        (.glueP (.lam .bool .tt) (.lam .bool .tt) b r) := by
    intro m b hb r
    have hApp : ∀ {q : Nat} (δ : DSub q m),
        (UnitPer S (d := 0)).rel (DSub.comp δ (DSub.closed (d := m)))
          (.app (.lam .bool .tt) (b.dsubst δ)) (.app (.lam .bool .tt) (b.dsubst δ)) := by
      intro q δ _ _
      simp only [Tm.dsubst, Ty.dsubst]
      exact ⟨Steps.single (.app_lam _ _ _), Steps.single (.app_lam _ _ _)⟩
    have h0 : (UnitPer S (d := 0)).rel (DSub.closed (d := m))
        (.app (.lam .bool .tt) b) (.app (.lam .bool .tt) b) := by
      intro _ _
      simp only [Tm.dsubst, Ty.dsubst]
      exact ⟨Steps.single (.app_lam _ _ _), Steps.single (.app_lam _ _ _)⟩
    cases r with
    | zero =>
      refine PushoutRel.coh_exp (.inlP h0) fun δ => ?_
      exact PushoutExp.mk (Steps.single (.glueP_zero _ _ _)) (Steps.single (.glueP_zero _ _ _))
        (.inlP (hApp δ)) (.inlP (hApp δ))
    | one =>
      refine PushoutRel.coh_exp (.inrP h0) fun δ => ?_
      exact PushoutExp.mk (Steps.single (.glueP_one _ _ _)) (Steps.single (.glueP_one _ _ _))
        (.inrP (hApp δ)) (.inrP (hApp δ))
    | var j =>
      exact PushoutRel.glueP j
        (fun {_} _ _ _ _ {_} _ => ⟨Steps.single (.app_lam _ _ _), Steps.single (.app_lam _ _ _)⟩)
        (fun {_} _ _ _ _ {_} _ => ⟨Steps.single (.app_lam _ _ _), Steps.single (.app_lam _ _ _)⟩)
        (fun {_} _ _ _ _ {_} _ => ⟨Steps.single (.app_lam _ _ _), Steps.single (.app_lam _ _ _)⟩)
        (fun {_} _ _ _ _ {_} _ => ⟨Steps.single (.app_lam _ _ _), Steps.single (.app_lam _ _ _)⟩)
        hb
  have hMkPlam : ∀ (b0 : Bool) (e : Dim 0),
      let bt {m : Nat} : Tm m 0 := if b0 then .true else .false
      (PathPPer (RP.res (DSub.closed (d := 2))) (.inlP .tt) (.inrP .tt)).rel (DSub.single e)
        (.plam (.glueP (.lam .bool .tt) (.lam .bool .tt) bt (.var 0)))
        (.plam (.glueP (.lam .bool .tt) (.lam .bool .tt) bt (.var 0))) := by
    intro b0 e
    cases b0 with
    | true =>
      have hbt : ∀ {m : Nat}, (BoolPer S (d := 0)).rel (DSub.closed (d := m)) .true .true :=
        Or.inl fun {_} _ => ⟨.refl, .refl⟩
      refine ⟨fun {m} τ r => ?_, ?_, ?_⟩
      · rw [CubPer.res_rel, hCompClosed]
        refine PushoutRel.coh_exp (hGlueDim .true hbt r) fun δ => ?_
        have hst : Steps S
            ((Tm.papp ((Tm.plam (.glueP (.lam .bool .tt) (.lam .bool .tt) .true (.var 0))).dsubst τ) r).dsubst δ)
            (.glueP (.lam .bool .tt) (.lam .bool .tt) .true (r.subst δ)) := by
          have h := Steps.single (S := S) (Step.papp_plam
            (.glueP (.lam .bool .tt) (.lam .bool .tt) .true (.var 0)) (r.subst δ))
          simpa only [Tm.dsubst, Ty.dsubst, Tm.dsubst1, Dim.subst, DSub.lift, DSub.single, Fin.cases_zero] using h
        have hG := hGlueDim .true hbt (r.subst δ)
        rw [hCompClosed]
        simpa only [Tm.dsubst, Ty.dsubst, ↓reduceIte] using PushoutExp.mk hst hst hG hG
      · rw [CubPer.res_rel, hCompClosed]
        refine PushoutRel.coh_exp (.inlP (a1 := .tt) (a2 := .tt) (fun {_} _ => ⟨.refl, .refl⟩)) fun δ => ?_
        have hst : Steps S
            ((Tm.papp (.plam (.glueP (.lam .bool .tt) (.lam .bool .tt) .true (.var 0))) .zero).dsubst δ)
            (.inlP (.app (.lam .bool .tt) .true)) :=
          (Steps.single (.papp_plam _ _)).trans (Steps.single (.glueP_zero _ _ _))
        exact PushoutExp.mk hst .refl
          (.inlP (fun {_} _ => ⟨Steps.single (.app_lam _ _ _), .refl⟩))
          (.inlP (fun {_} _ => ⟨.refl, .refl⟩))
      · rw [CubPer.res_rel, hCompClosed]
        refine PushoutRel.coh_exp (.inrP (b1 := .tt) (b2 := .tt) (fun {_} _ => ⟨.refl, .refl⟩)) fun δ => ?_
        have hst : Steps S
            ((Tm.papp (.plam (.glueP (.lam .bool .tt) (.lam .bool .tt) .true (.var 0))) .one).dsubst δ)
            (.inrP (.app (.lam .bool .tt) .true)) :=
          (Steps.single (.papp_plam _ _)).trans (Steps.single (.glueP_one _ _ _))
        exact PushoutExp.mk hst .refl
          (.inrP (fun {_} _ => ⟨Steps.single (.app_lam _ _ _), .refl⟩))
          (.inrP (fun {_} _ => ⟨.refl, .refl⟩))
    | false =>
      have hbt : ∀ {m : Nat}, (BoolPer S (d := 0)).rel (DSub.closed (d := m)) .false .false :=
        Or.inr fun {_} _ => ⟨.refl, .refl⟩
      refine ⟨fun {m} τ r => ?_, ?_, ?_⟩
      · rw [CubPer.res_rel, hCompClosed]
        refine PushoutRel.coh_exp (hGlueDim .false hbt r) fun δ => ?_
        have hst : Steps S
            ((Tm.papp ((Tm.plam (.glueP (.lam .bool .tt) (.lam .bool .tt) .false (.var 0))).dsubst τ) r).dsubst δ)
            (.glueP (.lam .bool .tt) (.lam .bool .tt) .false (r.subst δ)) := by
          have h := Steps.single (S := S) (Step.papp_plam
            (.glueP (.lam .bool .tt) (.lam .bool .tt) .false (.var 0)) (r.subst δ))
          simpa only [Tm.dsubst, Ty.dsubst, Tm.dsubst1, Dim.subst, DSub.lift, DSub.single, Fin.cases_zero] using h
        have hG := hGlueDim .false hbt (r.subst δ)
        rw [hCompClosed]
        simpa only [Tm.dsubst, Ty.dsubst, Bool.false_eq_true, ↓reduceIte] using PushoutExp.mk hst hst hG hG
      · rw [CubPer.res_rel, hCompClosed]
        refine PushoutRel.coh_exp (.inlP (a1 := .tt) (a2 := .tt) (fun {_} _ => ⟨.refl, .refl⟩)) fun δ => ?_
        have hst : Steps S
            ((Tm.papp (.plam (.glueP (.lam .bool .tt) (.lam .bool .tt) .false (.var 0))) .zero).dsubst δ)
            (.inlP (.app (.lam .bool .tt) .false)) :=
          (Steps.single (.papp_plam _ _)).trans (Steps.single (.glueP_zero _ _ _))
        exact PushoutExp.mk hst .refl
          (.inlP (fun {_} _ => ⟨Steps.single (.app_lam _ _ _), .refl⟩))
          (.inlP (fun {_} _ => ⟨.refl, .refl⟩))
      · rw [CubPer.res_rel, hCompClosed]
        refine PushoutRel.coh_exp (.inrP (b1 := .tt) (b2 := .tt) (fun {_} _ => ⟨.refl, .refl⟩)) fun δ => ?_
        have hst : Steps S
            ((Tm.papp (.plam (.glueP (.lam .bool .tt) (.lam .bool .tt) .false (.var 0))) .one).dsubst δ)
            (.inrP (.app (.lam .bool .tt) .false)) :=
          (Steps.single (.papp_plam _ _)).trans (Steps.single (.glueP_one _ _ _))
        exact PushoutExp.mk hst .refl
          (.inrP (fun {_} _ => ⟨Steps.single (.app_lam _ _ _), .refl⟩))
          (.inrP (fun {_} _ => ⟨.refl, .refl⟩))
  have hOuterTy := semTyAt_pathP hInnerTy (hMkPlam true .zero) (hMkPlam false .one)
  have ⟨hLineOut, hEnd0Out, hEnd1Out⟩ := closed_eval hpOk hOuterTy
  let q0 : Tm 2 0 := .papp (.papp (p.dsubst (DSub.closed (d := 2))) (.var 0)) (.var 1)
  have hq0 : PushoutRel S (UnitPer S) (UnitPer S) (BoolPer S) fB fB (DSub.closed (d := 2)) q0 q0 := by
    have h0 := (hLineOut (DSub.closed (d := 2)) (.var (0 : Fin 2))).1 DSub.id (.var (1 : Fin 2))
    rw [CubPer.res_rel, hCompClosed] at h0
    simpa only [q0, RP, PushoutPer, Tm.dsubst_id] using h0
  let q : Tm 2 0 := .pushoutRec .s1 .base .base fgBoolToS1 q0
  have hq : S1Rel S q q := pushoutBoolToS1_rel hq0
  obtain ⟨α, hα⟩ := S1Rel_cochain_nat hq
  have hcompClosed : ∀ (δ : DSub 1 2), DSub.comp δ (DSub.closed (d := 2)) = DSub.closed (d := 1) :=
    fun _ => funext fun k => Fin.elim0 k
  -- Edge 1 (`i = 0`, `j = var 0`): `q[0/i] ~ toS1 (glueP true j) ~ loop j` ⇒ `α(false, true) - α(false, false) = 1`.
  let τ0 : DSub 1 2 := fun k => Fin.cases .zero (fun _ => .var 0) k
  have hEq0 : q.dsubst τ0 =
      .pushoutRec .s1 .base .base fgBoolToS1 (.papp ((Tm.papp p .zero).dsubst (DSub.closed (d := 1))) (.var 0)) := by
    simp only [q, q0, fgBoolToS1, τ0, Tm.dsubst, Ty.dsubst, Tm.dsubst_comp, hcompClosed, Dim.subst,
      DSub.lift, Fin.cases_zero]; rfl
  have hRel0P : PushoutRel S (UnitPer S) (UnitPer S) (BoolPer S) fB fB (DSub.closed (d := 1))
      (.papp ((Tm.papp p .zero).dsubst (DSub.closed (d := 1))) (.var 0))
      (.papp (.plam (.glueP (.lam .bool .tt) (.lam .bool .tt) .true (.var 0))) (.var (0 : Fin 1))) := by
    have h0 := hEnd0Out.1 (DSub.closed (d := 1)) (.var (0 : Fin 1))
    rw [CubPer.res_rel, hCompClosed] at h0
    simpa only [RP, PushoutPer, Tm.dsubst, Ty.dsubst, Dim.subst, DSub.lift, Fin.cases_zero, ↓reduceIte] using h0
  have hRel0 : S1Rel S (q.dsubst τ0)
      (.pushoutRec .s1 .base .base fgBoolToS1
        (.papp (.plam (.glueP (.lam .bool .tt) (.lam .bool .tt) .true (.var 0))) (.var (0 : Fin 1)))) := by
    rw [hEq0]; exact pushoutBoolToS1_rel hRel0P
  obtain ⟨α0, hα0L, hα0R⟩ := S1Rel_cochain hRel0
  have hLoop1 : S1Eval S (fun w : Fin 1 → Bool => if w 0 then 1 else 0)
      (.pushoutRec .s1 .base .base fgBoolToS1
        (.papp (.plam (.glueP (.lam .bool .tt) (.lam .bool .tt) .true (.var 0))) (.var (0 : Fin 1)))) :=
    .loop (0 : Fin 1)
      ((steps_pushoutRec (Steps.single (.papp_plam _ _))).trans
        ((Steps.single (.pushoutRec_glueP _ _ _ _ _ _ _ _)).trans
          (Steps.single (.boolRec_true _ _ _))))
  obtain ⟨c0, hc0⟩ := (S1Eval_unique (hα τ0).1 hα0L).trans (S1Eval_unique hα0R hLoop1)
  -- Edge 2 (`i = 1`, `j = var 0`): `q[1/i] ~ toS1 (glueP false j) ~ base` ⇒ `α(true, true) - α(true, false) = 0`.
  let τ1 : DSub 1 2 := fun k => Fin.cases .one (fun _ => .var 0) k
  have hEq1 : q.dsubst τ1 =
      .pushoutRec .s1 .base .base fgBoolToS1 (.papp ((Tm.papp p .one).dsubst (DSub.closed (d := 1))) (.var 0)) := by
    simp only [q, q0, fgBoolToS1, τ1, Tm.dsubst, Ty.dsubst, Tm.dsubst_comp, hcompClosed, Dim.subst,
      DSub.lift, Fin.cases_zero]; rfl
  have hRel1P : PushoutRel S (UnitPer S) (UnitPer S) (BoolPer S) fB fB (DSub.closed (d := 1))
      (.papp ((Tm.papp p .one).dsubst (DSub.closed (d := 1))) (.var 0))
      (.papp (.plam (.glueP (.lam .bool .tt) (.lam .bool .tt) .false (.var 0))) (.var (0 : Fin 1))) := by
    have h0 := hEnd1Out.1 (DSub.closed (d := 1)) (.var (0 : Fin 1))
    rw [CubPer.res_rel, hCompClosed] at h0
    simpa only [RP, PushoutPer, Tm.dsubst, Ty.dsubst, Dim.subst, DSub.lift, Fin.cases_zero,
      Bool.false_eq_true, ↓reduceIte] using h0
  have hRel1 : S1Rel S (q.dsubst τ1)
      (.pushoutRec .s1 .base .base fgBoolToS1
        (.papp (.plam (.glueP (.lam .bool .tt) (.lam .bool .tt) .false (.var 0))) (.var (0 : Fin 1)))) := by
    rw [hEq1]; exact pushoutBoolToS1_rel hRel1P
  obtain ⟨α1, hα1L, hα1R⟩ := S1Rel_cochain hRel1
  have hBase1 : S1Eval S (fun _ : Fin 1 → Bool => 0)
      (.pushoutRec .s1 .base .base fgBoolToS1
        (.papp (.plam (.glueP (.lam .bool .tt) (.lam .bool .tt) .false (.var 0))) (.var (0 : Fin 1)))) :=
    .base
      ((steps_pushoutRec (Steps.single (.papp_plam _ _))).trans
        ((Steps.single (.pushoutRec_glueP _ _ _ _ _ _ _ _)).trans
          (Steps.single (.boolRec_false _ _ _))))
  obtain ⟨c1, hc1⟩ := (S1Eval_unique (hα τ1).1 hα1L).trans (S1Eval_unique hα1R hBase1)
  -- Edge 3 (`i = var 0`, `j = 0`): `q[0/j] ~ toS1 (inlP tt) ~ base` ⇒ `α(true, false) - α(false, false) = 0`.
  let σ0 : DSub 1 2 := fun k => Fin.cases (.var 0) (fun _ => .zero) k
  have hEq2 : q.dsubst σ0 =
      .pushoutRec .s1 .base .base fgBoolToS1 (.papp (.papp (p.dsubst (DSub.closed (d := 1))) (.var 0)) .zero) := by
    simp only [q, q0, fgBoolToS1, σ0, Tm.dsubst, Ty.dsubst, Tm.dsubst_comp, hcompClosed, Dim.subst,
      DSub.lift, Fin.cases_zero]; rfl
  have hRel2P : PushoutRel S (UnitPer S) (UnitPer S) (BoolPer S) fB fB (DSub.closed (d := 1))
      (.papp (.papp (p.dsubst (DSub.closed (d := 1))) (.var 0)) .zero) (.inlP .tt) := by
    have h0 := (hLineOut (DSub.closed (d := 1)) (.var (0 : Fin 1))).2.1
    rw [CubPer.res_rel, hCompClosed] at h0
    simpa only [RP, PushoutPer, Tm.dsubst] using h0
  have hRel2 : S1Rel S (q.dsubst σ0) (.pushoutRec .s1 .base .base fgBoolToS1 (.inlP .tt)) := by
    rw [hEq2]; exact pushoutBoolToS1_rel hRel2P
  obtain ⟨α2, hα2L, hα2R⟩ := S1Rel_cochain hRel2
  obtain ⟨c2, hc2⟩ := (S1Eval_unique (hα σ0).1 hα2L).trans
    (S1Eval_unique hα2R (.base (Steps.single (.pushoutRec_inlP _ _ _ _ _))))
  -- Edge 4 (`i = var 0`, `j = 1`): `q[1/j] ~ toS1 (inrP tt) ~ base` ⇒ `α(true, true) - α(false, true) = 0`.
  let σ1 : DSub 1 2 := fun k => Fin.cases (.var 0) (fun _ => .one) k
  have hEq3 : q.dsubst σ1 =
      .pushoutRec .s1 .base .base fgBoolToS1 (.papp (.papp (p.dsubst (DSub.closed (d := 1))) (.var 0)) .one) := by
    simp only [q, q0, fgBoolToS1, σ1, Tm.dsubst, Ty.dsubst, Tm.dsubst_comp, hcompClosed, Dim.subst,
      DSub.lift, Fin.cases_zero]; rfl
  have hRel3P : PushoutRel S (UnitPer S) (UnitPer S) (BoolPer S) fB fB (DSub.closed (d := 1))
      (.papp (.papp (p.dsubst (DSub.closed (d := 1))) (.var 0)) .one) (.inrP .tt) := by
    have h0 := (hLineOut (DSub.closed (d := 1)) (.var (0 : Fin 1))).2.2
    rw [CubPer.res_rel, hCompClosed] at h0
    simpa only [RP, PushoutPer, Tm.dsubst] using h0
  have hRel3 : S1Rel S (q.dsubst σ1) (.pushoutRec .s1 .base .base fgBoolToS1 (.inrP .tt)) := by
    rw [hEq3]; exact pushoutBoolToS1_rel hRel3P
  obtain ⟨α3, hα3L, hα3R⟩ := S1Rel_cochain hRel3
  obtain ⟨c3, hc3⟩ := (S1Eval_unique (hα σ1).1 hα3L).trans
    (S1Eval_unique hα3R (.base (Steps.single (.pushoutRec_inrP _ _ _ _ _))))
  -- Sum around the 4 corners of the square: 1 = 0, contradiction!
  let v00 : Fin 2 → Bool := fun k => Fin.cases false (fun _ => false) k
  let v01 : Fin 2 → Bool := fun k => Fin.cases false (fun _ => true) k
  let v10 : Fin 2 → Bool := fun k => Fin.cases true (fun _ => false) k
  let v11 : Fin 2 → Bool := fun k => Fin.cases true (fun _ => true) k
  have h00_0 : evalDSub τ0 (fun _ => false) = v00 := by
    funext k; refine Fin.cases rfl (fun j => ?_) k; cases j using Fin.cases with | zero => rfl | succ j => exact Fin.elim0 j
  have h01_0 : evalDSub τ0 (fun _ => true) = v01 := by
    funext k; refine Fin.cases rfl (fun j => ?_) k; cases j using Fin.cases with | zero => rfl | succ j => exact Fin.elim0 j
  have h10_1 : evalDSub τ1 (fun _ => false) = v10 := by
    funext k; refine Fin.cases rfl (fun j => ?_) k; cases j using Fin.cases with | zero => rfl | succ j => exact Fin.elim0 j
  have h11_1 : evalDSub τ1 (fun _ => true) = v11 := by
    funext k; refine Fin.cases rfl (fun j => ?_) k; cases j using Fin.cases with | zero => rfl | succ j => exact Fin.elim0 j
  have h00_2 : evalDSub σ0 (fun _ => false) = v00 := by
    funext k; refine Fin.cases rfl (fun j => ?_) k; cases j using Fin.cases with | zero => rfl | succ j => exact Fin.elim0 j
  have h10_2 : evalDSub σ0 (fun _ => true) = v10 := by
    funext k; refine Fin.cases rfl (fun j => ?_) k; cases j using Fin.cases with | zero => rfl | succ j => exact Fin.elim0 j
  have h01_3 : evalDSub σ1 (fun _ => false) = v01 := by
    funext k; refine Fin.cases rfl (fun j => ?_) k; cases j using Fin.cases with | zero => rfl | succ j => exact Fin.elim0 j
  have h11_3 : evalDSub σ1 (fun _ => true) = v11 := by
    funext k; refine Fin.cases rfl (fun j => ?_) k; cases j using Fin.cases with | zero => rfl | succ j => exact Fin.elim0 j
  have e0a := hc0 (fun _ => false)
  have e0b := hc0 (fun _ => true)
  have e1a := hc1 (fun _ => false)
  have e1b := hc1 (fun _ => true)
  have e2a := hc2 (fun _ => false)
  have e2b := hc2 (fun _ => true)
  have e3a := hc3 (fun _ => false)
  have e3b := hc3 (fun _ => true)
  dsimp only at e0a e0b e1a e1b e2a e2b e3a e3b
  rw [h00_0] at e0a; simp only [Bool.false_eq_true, ↓reduceIte] at e0a
  rw [h01_0] at e0b; simp only [↓reduceIte] at e0b
  rw [h10_1] at e1a
  rw [h11_1] at e1b
  rw [h00_2] at e2a
  rw [h10_2] at e2b
  rw [h01_3] at e3a
  rw [h11_3] at e3b
  omega

end Feijoa.Model
