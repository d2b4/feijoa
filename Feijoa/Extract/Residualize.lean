import Feijoa.Extract.CoreIR
import Feijoa.Rules.Inversion

/-!
# Stage 1 Static Residualization, Proof Erasure & `extract_sound` (`Feijoa.Extract.Residualize`)

Implements certified lowering from checked Fragment `F1` core signatures (`Feijoa.Syntax.Sig`
with `Feijoa.Rules.SigWf`) to typed `CoreIR` (`Feijoa.Extract.CoreIR`), strictly within
`[propext, Quot.sound]`:

1. **Type erasure (`eraseTyOpt`, `eraseCoreTy`):**
   Erases computationally irrelevant `PathP` proofs (`none`), stripping proof components
   from dependent pairs (`Sigma (s : Nat) * PathP ... ↦ Nat`) and proof arguments
   (`Pi (_ : PathP ...) -> B ↦ B`), invariant under `dsubst`, `tsubst`, and `TyEq`.
2. **Admissibility & dependency chains (`ExtractErr`):**
   Rejects any computationally reachable `axiomDecl` or `opaqueDecl` with the exact
   call chain `[entry, ..., offending]`, rejects non-`DataTy` export boundaries, and
   rejects live unreduced cubical operations (`liveCubicalOp`).
3. **Computational weak-head & big-step evaluation (`CStep`, `CSteps`, `BigEval`):**
   Strictly `defDecl`-only reduction preserving both `HasType` and `TmEq`.
4. **Logical relation (`ExtRel`) & verified lowerer (`lowerTm`, `extractToIR`):**
   Proves `extractToIR_sound_erased` (covering proof-erased certified returns like
   `certAdd`) and `extract_sound` (full observable contract for arbitrary curried
   `DataTy` signatures, universally quantified over all post-compilation inputs).
-/

namespace Feijoa.Extract

open Feijoa.Syntax
open Feijoa.Rules

/-! ## 1. Structured Extraction Errors & Type Erasure -/

/-- Structured extraction failure reasons (zero `String` in verified core). -/
inductive ExtractErr where
  | unknownEntry (c : DeclId)
  | dependsOnAxiom (chain : List DeclId) (offending : DeclId)
  | dependsOnOpaque (chain : List DeclId) (offending : DeclId)
  | liveCubicalOp (chain : List DeclId)
  | unsupportedEmptyType
  | erasedExportType
  | nonDataExportType
  | fuelExhausted (chain : List DeclId)
  | cannotInfer
  | expectedPi
  | expectedSigma
  | expectedSum
  | irTypeMismatch
  deriving DecidableEq, Repr

/-- Structural size measure of a `Ty d n` (invariant under `dsubst`, `tren`, `tsubst`, `TyEq`). -/
def tyMeasure {d n : Nat} : Ty d n → Nat
  | .empty | .unit | .bool | .nat => 1
  | .sum A B | .pi A B | .sigma A B => tyMeasure A + tyMeasure B + 1
  | .pathP A _ _ => tyMeasure A + 1

theorem tyMeasure_dsubst {k d n : Nat} (σ : DSub k d) :
    ∀ (A : Ty d n), tyMeasure (A.dsubst σ) = tyMeasure A
  | .empty | .unit | .bool | .nat => rfl
  | .sum A B | .pi A B | .sigma A B => by
      simp [Ty.dsubst, tyMeasure, tyMeasure_dsubst σ A, tyMeasure_dsubst σ B]
  | .pathP A _ _ => by
      simp [Ty.dsubst, tyMeasure, tyMeasure_dsubst (DSub.lift σ) A]

theorem tyMeasure_tren {d m n : Nat} (ρ : TRen m n) :
    ∀ (A : Ty d n), tyMeasure (A.tren ρ) = tyMeasure A
  | .empty | .unit | .bool | .nat => rfl
  | .sum A B => by simp [Ty.tren, tyMeasure, tyMeasure_tren ρ A, tyMeasure_tren ρ B]
  | .pi A B | .sigma A B => by
      simp [Ty.tren, tyMeasure, tyMeasure_tren ρ A, tyMeasure_tren (TRen.lift ρ) B]
  | .pathP A _ _ => by simp [Ty.tren, tyMeasure, tyMeasure_tren ρ A]

theorem tyMeasure_tsubst {d m n : Nat} (γ : TSub d m n) :
    ∀ (A : Ty d n), tyMeasure (A.tsubst γ) = tyMeasure A
  | .empty | .unit | .bool | .nat => rfl
  | .sum A B => by simp [Ty.tsubst, tyMeasure, tyMeasure_tsubst γ A, tyMeasure_tsubst γ B]
  | .pi A B | .sigma A B => by
      simp [Ty.tsubst, tyMeasure, tyMeasure_tsubst γ A, tyMeasure_tsubst (TSub.lift γ) B]
  | .pathP A _ _ => by
      simp [Ty.tsubst, tyMeasure, tyMeasure_tsubst (TSub.dshift γ) A]

/-! ### Empty Face-Context Consistency (Local to `Extract`, Keeping `Extract` Independent of `Kernel`/`Model`) -/

private def ExtCofSat {k d : Nat} (ρ : DSub k d) : Cof d → Prop
  | .ceq r s => r.subst ρ = s.subst ρ
  | .cor a b => ExtCofSat ρ a ∨ ExtCofSat ρ b
  | .cand a b => ExtCofSat ρ a ∧ ExtCofSat ρ b
  | .call a => ExtCofSat (DSub.lift ρ) a

private theorem extCofSat_dsubst {m k d : Nat} (τ : DSub m k) (ρ : DSub k d) :
    ∀ (a : Cof d), ExtCofSat τ (a.dsubst ρ) ↔ ExtCofSat (DSub.comp τ ρ) a
  | .ceq r s => by simp [ExtCofSat, Cof.dsubst, Dim.subst_comp]
  | .cor a b => by simp [ExtCofSat, Cof.dsubst, extCofSat_dsubst τ ρ a, extCofSat_dsubst τ ρ b]
  | .cand a b => by simp [ExtCofSat, Cof.dsubst, extCofSat_dsubst τ ρ a, extCofSat_dsubst τ ρ b]
  | .call a => by
      simp [ExtCofSat, Cof.dsubst, extCofSat_dsubst (DSub.lift τ) (DSub.lift ρ) a, DSub.lift_comp]

private theorem extCofSat_mono {m k d : Nat} (τ : DSub m k) (ρ : DSub k d) :
    ∀ (a : Cof d), ExtCofSat ρ a → ExtCofSat (DSub.comp τ ρ) a
  | .ceq r s, h => by
      simp only [ExtCofSat] at h ⊢
      rw [← Dim.subst_comp, ← Dim.subst_comp, h]
  | .cor a b, h =>
      h.elim (fun ha => Or.inl (extCofSat_mono τ ρ a ha))
             (fun hb => Or.inr (extCofSat_mono τ ρ b hb))
  | .cand a b, h => ⟨extCofSat_mono τ ρ a h.1, extCofSat_mono τ ρ b h.2⟩
  | .call a, h => by
      simp only [ExtCofSat] at h ⊢
      rw [← DSub.lift_comp]
      exact extCofSat_mono (DSub.lift τ) (DSub.lift ρ) a h

private theorem extCofEntails_sat {d : Nat} {Φ : FaceCtx d} {a : Cof d} (h : CofEntails Φ a) :
    ∀ {k : Nat} (ρ : DSub k d), (∀ φ ∈ Φ, ExtCofSat ρ φ) → ExtCofSat ρ a := by
  induction h with
  | hyp hm => intro _ ρ hΦ; exact hΦ _ hm
  | or_l _ ih => intro _ ρ hΦ; exact Or.inl (ih ρ hΦ)
  | or_r _ ih => intro _ ρ hΦ; exact Or.inr (ih ρ hΦ)
  | or_elim _ _ _ ih1 ih2 ih3 =>
      intro _ ρ hΦ
      rcases ih3 ρ hΦ with ha | hb
      · exact ih1 ρ (fun c hc => by cases hc with | head => exact ha | tail _ ht => exact hΦ c ht)
      · exact ih2 ρ (fun c hc => by cases hc with | head => exact hb | tail _ ht => exact hΦ c ht)
  | and_intro _ _ ih1 ih2 => intro _ ρ hΦ; exact ⟨ih1 ρ hΦ, ih2 ρ hΦ⟩
  | and_elim _ _ ih1 ih2 =>
      intro _ ρ hΦ
      obtain ⟨ha, hb⟩ := ih1 ρ hΦ
      exact ih2 ρ (fun c hc => by
        cases hc with
        | head => exact hb
        | tail _ ht => cases ht with | head => exact ha | tail _ ht2 => exact hΦ c ht2)
  | all_intro _ ih =>
      intro _ ρ hΦ
      refine ih (DSub.lift ρ) (fun c hc => ?_)
      rw [FaceCtx.dshift, List.mem_map] at hc
      rcases hc with ⟨y, hy, rfl⟩
      rw [Cof.dshift, extCofSat_dsubst, DSub.shift_lift]
      exact extCofSat_mono DSub.shift ρ y (hΦ y hy)
  | all_elim r _ ih =>
      intro _ ρ hΦ
      have hall := ih ρ hΦ
      rw [Cof.dsubst1, extCofSat_dsubst, ← DSub.single_lift]
      exact extCofSat_mono (DSub.single (r.subst ρ)) (DSub.lift ρ) _ hall
  | absurd _ ih => intro _ ρ hΦ; exact False.elim (by cases ih ρ hΦ)
  | refl _ => intro _ _ _; rfl
  | transport a r s _ _ ih1 ih2 =>
      intro _ ρ hΦ
      have heq : r.subst ρ = s.subst ρ := ih1 ρ hΦ
      have hr := ih2 ρ hΦ
      rw [Cof.dsubst1, extCofSat_dsubst, ← DSub.single_lift] at hr ⊢
      rwa [← heq]
  | all_fresh r _ ih =>
      intro _ ρ hΦ
      rcases ih ρ hΦ with heq | ha
      · simp only [ExtCofSat, Dim.subst, DSub.lift, Fin.cases_zero] at heq
        have hne : r.dshift.subst (DSub.lift ρ) ≠ .var 0 :=
          Dim.lift_subst_neq0 ρ (by cases r <;> rfl)
        exact absurd heq.symm hne
      · exact ha

private theorem not_cofEntails_nil_bot {d : Nat} (h : CofEntails (d := d) [] .cbot) : False := by
  have hsat := extCofEntails_sat h (DSub.id (d := d)) (fun _ hm => nomatch hm)
  cases hsat

/-- Constructive boolean evaluator for closed `Cof` satisfaction under `DSub.id`. -/
def extCofSatBool {k d : Nat} (ρ : DSub k d) : Cof d → Bool
  | .ceq r s => decide (r.subst ρ = s.subst ρ)
  | .cor a b => extCofSatBool ρ a || extCofSatBool ρ b
  | .cand a b => extCofSatBool ρ a && extCofSatBool ρ b
  | .call a => extCofSatBool (DSub.lift ρ) a

/-- Constructive boolean truth value of a 0-dimensional cofibration `φ : Cof 0`. -/
def extCofEval0 (φ : Cof 0) : Bool :=
  extCofSatBool DSub.id φ

private theorem extCofSatBool_id_sound :
    ∀ {d : Nat} {a : Cof d}, extCofSatBool (DSub.id (d := d)) a = true → CofEntails (d := d) [] a
  | _, .ceq r s, h => by
      simp only [extCofSatBool, Dim.subst_id, decide_eq_true_eq] at h
      subst h
      exact .refl r
  | _, .cor a b, h => by
      simp only [extCofSatBool, Bool.or_eq_true] at h
      rcases h with ha | hb
      · exact .or_l (extCofSatBool_id_sound ha)
      · exact .or_r (extCofSatBool_id_sound hb)
  | _, .cand a b, h => by
      simp only [extCofSatBool, Bool.and_eq_true] at h
      exact .and_intro (extCofSatBool_id_sound h.1) (extCofSatBool_id_sound h.2)
  | d, .call a, h => by
      simp only [extCofSatBool, DSub.lift_id] at h
      exact .all_intro (extCofSatBool_id_sound (d := d + 1) h)

private theorem extCofEval0_sound {φ : Cof 0} (h : extCofEval0 φ = true) :
    CofEntails (d := 0) [] φ :=
  extCofSatBool_id_sound h

private def cofMeasure {d : Nat} : Cof d → Nat
  | .ceq _ _ => 1
  | .cor a b => cofMeasure a + cofMeasure b + 1
  | .cand a b => cofMeasure a + cofMeasure b + 1
  | .call a => cofMeasure a + 1

/-- Structurally recursive fuel-bounded refutation check for 0-dimensional cofibrations
    (reduces directly in the Lean kernel for `rfl`/`decide`, with no `WellFounded.fix`). -/
def isRefutable0Aux : Nat → Cof 0 → Bool
  | 0, _ => false
  | fuel + 1, φ =>
      match φ with
      | .ceq .zero .one => true
      | .ceq .one .zero => true
      | .ceq _ _ => false
      | .cor a b => isRefutable0Aux fuel a && isRefutable0Aux fuel b
      | .cand a b => isRefutable0Aux fuel a || isRefutable0Aux fuel b
      | .call a => isRefutable0Aux fuel (a.dsubst1 .zero) || isRefutable0Aux fuel (a.dsubst1 .one)

/-- Constructive refutation check for 0-dimensional cofibrations (recognizes `0 = 1`, `1 = 0`,
    and boolean/instantiated combinations; always `true` for `Tm.coe`'s `.cbot`). -/
def isRefutable0 (φ : Cof 0) : Bool :=
  isRefutable0Aux (cofMeasure φ) φ

private theorem isRefutable0Aux_sound :
    ∀ {fuel : Nat} {φ : Cof 0}, isRefutable0Aux fuel φ = true → CofEntails (d := 0) [φ] .cbot
  | 0, _, h => by cases h
  | fuel + 1, .ceq .zero .one, _ => CofEntails.head [] .cbot
  | fuel + 1, .ceq .one .zero, _ => (CofEntails.head [] (.ceq .one .zero)).symm
  | fuel + 1, .ceq .zero .zero, h | fuel + 1, .ceq .one .one, h => by cases h
  | fuel + 1, .ceq (.var i) _, _ | fuel + 1, .ceq _ (.var i), _ => Fin.elim0 i
  | fuel + 1, .cor a b, h => by
      simp only [isRefutable0Aux, Bool.and_eq_true] at h
      have ha : CofEntails [a, .cor a b] .cbot :=
        (isRefutable0Aux_sound h.1).weaken (fun _ hm => by cases hm with | head => exact List.mem_cons_self | tail _ hn => cases hn)
      have hb : CofEntails [b, .cor a b] .cbot :=
        (isRefutable0Aux_sound h.2).weaken (fun _ hm => by cases hm with | head => exact List.mem_cons_self | tail _ hn => cases hn)
      exact .or_elim ha hb (CofEntails.head [] (.cor a b))
  | fuel + 1, .cand a b, h => by
      simp only [isRefutable0Aux, Bool.or_eq_true] at h
      rcases h with ha | hb
      · exact .and_elim (CofEntails.head [] (.cand a b))
          ((isRefutable0Aux_sound ha).weaken (fun _ hm => by
            cases hm with | head => exact List.mem_cons_of_mem _ List.mem_cons_self | tail _ hn => cases hn))
      · exact .and_elim (CofEntails.head [] (.cand a b))
          ((isRefutable0Aux_sound hb).weaken (fun _ hm => by
            cases hm with | head => exact List.mem_cons_self | tail _ hn => cases hn))
  | fuel + 1, .call a, h => by
      simp only [isRefutable0Aux, Bool.or_eq_true] at h
      rcases h with h0 | h1
      · have he : CofEntails [.call a] (a.dsubst1 .zero) := .all_elim .zero (CofEntails.head [] (.call a))
        have hbot : CofEntails [a.dsubst1 .zero, .call a] .cbot :=
          (isRefutable0Aux_sound h0).weaken (fun _ hm => by cases hm with | head => exact List.mem_cons_self | tail _ hn => cases hn)
        exact CofEntails.cut1 he hbot
      · have he : CofEntails [.call a] (a.dsubst1 .one) := .all_elim .one (CofEntails.head [] (.call a))
        have hbot : CofEntails [a.dsubst1 .one, .call a] .cbot :=
          (isRefutable0Aux_sound h1).weaken (fun _ hm => by cases hm with | head => exact List.mem_cons_self | tail _ hn => cases hn)
        exact CofEntails.cut1 he hbot

private theorem isRefutable0_sound {φ : Cof 0} (h : isRefutable0 φ = true) :
    CofEntails (d := 0) [φ] .cbot :=
  isRefutable0Aux_sound h

private theorem cofEntails_dshift_bot {d : Nat} {Φ : FaceCtx d}
    (h : CofEntails Φ.dshift .cbot) : CofEntails Φ .cbot := by
  have h' := h.dsubst (DSub.single (.zero : Dim d))
  rw [← FaceCtx.dsubst1, FaceCtx.dsubst1_dshift] at h'
  exact h'

private theorem tyMeasure_tyEq_or_bot {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n}
    (h : TyEq S Φ Γ A B) : CofEntails Φ .cbot ∨ tyMeasure A = tyMeasure B := by
  match h with
  | .refl _ => exact Or.inr rfl
  | .sym h' =>
      rcases tyMeasure_tyEq_or_bot h' with hb | heq
      · exact Or.inl hb
      · exact Or.inr heq.symm
  | .trans h1 h2 =>
      rcases tyMeasure_tyEq_or_bot h1 with hb | heq1
      · exact Or.inl hb
      · rcases tyMeasure_tyEq_or_bot h2 with hb | heq2
        · exact Or.inl hb
        · exact Or.inr (heq1.trans heq2)
  | .absurd hbot _ _ => exact Or.inl hbot
  | .split hcov _ _ h1 h2 =>
      rcases tyMeasure_tyEq_or_bot h1 with hb1 | heq
      · rcases tyMeasure_tyEq_or_bot h2 with hb2 | heq
        · exact Or.inl (.or_elim hb1 hb2 hcov)
        · exact Or.inr heq
      · exact Or.inr heq
  | .sum hA hB | .pi _ hA hB | .sigma _ hA hB =>
      rcases tyMeasure_tyEq_or_bot hA with hb | heqA
      · exact Or.inl hb
      · rcases tyMeasure_tyEq_or_bot hB with hb | heqB
        · exact Or.inl hb
        · exact Or.inr (by simp [tyMeasure, heqA, heqB])
  | .pathP hA _ _ =>
      rcases tyMeasure_tyEq_or_bot hA with hb | heqA
      · exact Or.inl (cofEntails_dshift_bot hb)
      · exact Or.inr (by simp [tyMeasure, heqA])
termination_by structural h

theorem tyMeasure_tyEq {S : Sig} {d n : Nat} {Γ : Ctx d n} {A B : Ty d n}
    (h : TyEq S [] Γ A B) : tyMeasure A = tyMeasure B :=
  (tyMeasure_tyEq_or_bot h).elim (fun hb => False.elim (not_cofEntails_nil_bot hb)) id

/-- Total type-erasure skeleton: `none` denotes a computationally irrelevant proof type
    (`PathP`, `Sigma` of two irrelevant types, `Pi` returning irrelevant); `some T`
    denotes computational `CoreIR` type `T`. -/
def eraseTyOpt {d n : Nat} : Ty d n → Option IRTy
  | .empty => none
  | .unit => some .unit
  | .bool => some .bool
  | .nat => some .nat
  | .pathP _ _ _ => none
  | .sum A B =>
      some (.sum ((eraseTyOpt A).getD .unit) ((eraseTyOpt B).getD .unit))
  | .sigma A B =>
      match eraseTyOpt A, eraseTyOpt B with
      | none, none => none
      | some tA, none => some tA
      | none, some tB => some tB
      | some tA, some tB => some (.pair tA tB)
  | .pi A B =>
      match eraseTyOpt A, eraseTyOpt B with
      | _, none => none
      | none, some tB => some tB
      | some tA, some tB => some (.arr tA tB)

/-- Check whether `Ty.empty` occurs anywhere outside erased `PathP` subterms. -/
def hasEmpty {d n : Nat} : Ty d n → Bool
  | .empty => true
  | .unit | .bool | .nat | .pathP _ _ _ => false
  | .sum A B | .sigma A B | .pi A B => hasEmpty A || hasEmpty B

/-- Checked type erasure rejecting `.empty` outside erased `PathP` subterms. -/
def eraseCoreTy {d n : Nat} (A : Ty d n) : Except ExtractErr (Option IRTy) :=
  if hasEmpty A then .error .unsupportedEmptyType else .ok (eraseTyOpt A)

theorem eraseTyOpt_dsubst {k d n : Nat} (σ : DSub k d) :
    ∀ (A : Ty d n), eraseTyOpt (A.dsubst σ) = eraseTyOpt A
  | .empty | .unit | .bool | .nat | .pathP _ _ _ => rfl
  | .sum A B | .sigma A B | .pi A B => by
      simp [Ty.dsubst, eraseTyOpt, eraseTyOpt_dsubst σ A, eraseTyOpt_dsubst σ B]

theorem eraseTyOpt_tren {d m n : Nat} (ρ : TRen m n) :
    ∀ (A : Ty d n), eraseTyOpt (A.tren ρ) = eraseTyOpt A
  | .empty | .unit | .bool | .nat | .pathP _ _ _ => rfl
  | .sum A B => by simp [Ty.tren, eraseTyOpt, eraseTyOpt_tren ρ A, eraseTyOpt_tren ρ B]
  | .sigma A B | .pi A B => by
      simp [Ty.tren, eraseTyOpt, eraseTyOpt_tren ρ A, eraseTyOpt_tren (TRen.lift ρ) B]

theorem eraseTyOpt_tsubst {d m n : Nat} (γ : TSub d m n) :
    ∀ (A : Ty d n), eraseTyOpt (A.tsubst γ) = eraseTyOpt A
  | .empty | .unit | .bool | .nat | .pathP _ _ _ => rfl
  | .sum A B => by simp [Ty.tsubst, eraseTyOpt, eraseTyOpt_tsubst γ A, eraseTyOpt_tsubst γ B]
  | .sigma A B | .pi A B => by
      simp [Ty.tsubst, eraseTyOpt, eraseTyOpt_tsubst γ A, eraseTyOpt_tsubst (TSub.lift γ) B]

theorem eraseTyOpt_tshift {d n : Nat} (A : Ty d n) : eraseTyOpt A.tshift = eraseTyOpt A :=
  eraseTyOpt_tren TRen.shift A

theorem eraseTyOpt_tsubst1 {d n : Nat} (A : Ty d (n + 1)) (u : Tm d n) :
    eraseTyOpt (A.tsubst1 u) = eraseTyOpt A :=
  eraseTyOpt_tsubst (TSub.single u) A

theorem eraseTyOpt_closedShift {d n : Nat} (A : Ty 0 0) :
    eraseTyOpt (A.closedShift (d := d) (n := n)) = eraseTyOpt A := by
  unfold Ty.closedShift
  rw [eraseTyOpt_tren, eraseTyOpt_dsubst]

private theorem eraseTyOpt_tyEq_or_bot {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n}
    (h : TyEq S Φ Γ A B) : CofEntails Φ .cbot ∨ eraseTyOpt A = eraseTyOpt B := by
  match h with
  | .refl _ => exact Or.inr rfl
  | .sym h' =>
      rcases eraseTyOpt_tyEq_or_bot h' with hb | heq
      · exact Or.inl hb
      · exact Or.inr heq.symm
  | .trans h1 h2 =>
      rcases eraseTyOpt_tyEq_or_bot h1 with hb | heq1
      · exact Or.inl hb
      · rcases eraseTyOpt_tyEq_or_bot h2 with hb | heq2
        · exact Or.inl hb
        · exact Or.inr (heq1.trans heq2)
  | .absurd hbot _ _ => exact Or.inl hbot
  | .split hcov _ _ h1 h2 =>
      rcases eraseTyOpt_tyEq_or_bot h1 with hb1 | heq
      · rcases eraseTyOpt_tyEq_or_bot h2 with hb2 | heq
        · exact Or.inl (.or_elim hb1 hb2 hcov)
        · exact Or.inr heq
      · exact Or.inr heq
  | .sum hA hB | .pi _ hA hB | .sigma _ hA hB =>
      rcases eraseTyOpt_tyEq_or_bot hA with hb | heqA
      · exact Or.inl hb
      · rcases eraseTyOpt_tyEq_or_bot hB with hb | heqB
        · exact Or.inl hb
        · exact Or.inr (by simp [eraseTyOpt, heqA, heqB])
  | .pathP _ _ _ => exact Or.inr rfl
termination_by structural h

theorem eraseTyOpt_tyEq {S : Sig} {d n : Nat} {Γ : Ctx d n} {A B : Ty d n}
    (h : TyEq S [] Γ A B) : eraseTyOpt A = eraseTyOpt B :=
  (eraseTyOpt_tyEq_or_bot h).elim (fun hb => False.elim (not_cofEntails_nil_bot hb)) id

theorem eraseTyOpt_dataTy {d n : Nat} :
    ∀ (D : DataTy), eraseTyOpt (D.toTy (d := d) (n := n)) = some D.toIR
  | .unit | .bool | .nat => rfl
  | .pair A B => by simp [DataTy.toTy, DataTy.toIR, eraseTyOpt, eraseTyOpt_dataTy A, eraseTyOpt_dataTy B]
  | .sum A B => by simp [DataTy.toTy, DataTy.toIR, eraseTyOpt, eraseTyOpt_dataTy A, eraseTyOpt_dataTy B]

theorem eraseCoreTy_ok_eq {d n : Nat} {A : Ty d n} {e : Option IRTy}
    (h : eraseCoreTy A = .ok e) : e = eraseTyOpt A := by
  unfold eraseCoreTy at h
  cases he : hasEmpty A with
  | true => rw [he] at h; simp at h
  | false => rw [he] at h; simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h; exact h.symm

private theorem except_ok_bind {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => simp [bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, h⟩

/-! ## 2. Optional `CoreIR` Denotation & Erased Context (`ECtx`) -/

/-- Runtime denotation of an optionally erased `IRTy` (`Unit` when erased). -/
@[reducible] def OptDenote : Option IRTy → Type
  | none => Unit
  | some T => T.denote

/-- Optionally erased `CoreIR` expression in context `irΓ`. -/
inductive OptIRExpr (irΓ : List IRTy) : Option IRTy → Type where
  | erased : OptIRExpr irΓ none
  | kept {T : IRTy} (e : IRExpr irΓ T) : OptIRExpr irΓ (some T)
  deriving DecidableEq, Repr

def OptIRExpr.eval {irΓ : List IRTy} : ∀ {e : Option IRTy}, OptIRExpr irΓ e → EnvIR irΓ → OptDenote e
  | none, .erased, _ => ()
  | some _, .kept expr, ρ => expr.eval ρ

def OptIRExpr.weakenClosed {irΓ : List IRTy} : ∀ {e : Option IRTy}, OptIRExpr [] e → OptIRExpr irΓ e
  | none, .erased => .erased
  | some _, .kept expr => .kept expr.weakenClosed

theorem OptIRExpr.eval_weakenClosed {irΓ : List IRTy} :
    ∀ {e : Option IRTy} (o : OptIRExpr [] e) (ρ : EnvIR irΓ),
      (o.weakenClosed (irΓ := irΓ)).eval ρ = o.eval ()
  | none, .erased, _ => rfl
  | some _, .kept expr, ρ => expr.eval_weakenClosed ρ

/-- Mapping from a core local context `Γ : Ctx 0 n` to a proof-erased `CoreIR` context `irΓ`. -/
inductive ECtx : (n : Nat) → Ctx 0 n → List IRTy → Type where
  | nil : ECtx 0 .nil []
  | keep {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy} {A : Ty 0 n} {T : IRTy} :
      eraseTyOpt A = some T →
      ECtx n Γ irΓ →
      ECtx (n + 1) (.snoc Γ A) (T :: irΓ)
  | drop {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy} {A : Ty 0 n} :
      eraseTyOpt A = none →
      ECtx n Γ irΓ →
      ECtx (n + 1) (.snoc Γ A) irΓ

/-- Result of looking up a core de Bruijn variable `x : Fin n` in `ECtx`. -/
inductive ELookup (A : Ty 0 n) (irΓ : List IRTy) where
  | erased (h : eraseTyOpt A = none)
  | kept (T : IRTy) (h : eraseTyOpt A = some T) (m : IRMem irΓ T)

def ECtx.lookup : ∀ {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy},
    ECtx n Γ irΓ → (x : Fin n) → ELookup (Γ.lookup x) irΓ
  | _ + 1, .snoc _ A, _, .keep hA _, ⟨0, _⟩ =>
      .kept _ (by simp only [Ctx.lookup, eraseTyOpt_tshift]; exact hA) .here
  | _ + 1, .snoc _ A, _, .drop hA _, ⟨0, _⟩ =>
      .erased (by simp only [Ctx.lookup, eraseTyOpt_tshift]; exact hA)
  | _ + 1, .snoc _ _, _, .keep _ ec', ⟨k + 1, hk⟩ =>
      match ec'.lookup ⟨k, Nat.lt_of_succ_lt_succ hk⟩ with
      | .erased h => .erased (by simp only [Ctx.lookup, eraseTyOpt_tshift]; exact h)
      | .kept T h m => .kept T (by simp only [Ctx.lookup, eraseTyOpt_tshift]; exact h) (.there m)
  | _ + 1, .snoc _ _, _, .drop _ ec', ⟨k + 1, hk⟩ =>
      match ec'.lookup ⟨k, Nat.lt_of_succ_lt_succ hk⟩ with
      | .erased h => .erased (by simp only [Ctx.lookup, eraseTyOpt_tshift]; exact h)
      | .kept T h m => .kept T (by simp only [Ctx.lookup, eraseTyOpt_tshift]; exact h) m

/-! ## 3. Computational `defDecl`-Only Reduction (`CStep`, `CSteps`, `BigEval`) -/

/-- One-step computational weak-head reduction (unfolds ONLY transparent `defDecl`;
    never unfolds `opaqueDecl` or `axiomDecl`). -/
inductive CStep (S : Sig) : Tm 0 0 → Tm 0 0 → Prop where
  | const_def {c : DeclId} {A : Ty 0 0} {body : Tm 0 0} :
      S.lookup c = some ⟨A, .defDecl body⟩ → CStep S (.const c) body
  | ann_beta {t : Tm 0 0} {A : Ty 0 0} :
      CStep S (.ann t A) t
  | boolRec_step {C : Ty 0 1} {t t' u0 u1 : Tm 0 0} :
      CStep S t t' → CStep S (.boolRec C t u0 u1) (.boolRec C t' u0 u1)
  | boolRec_true {C : Ty 0 1} {u0 u1 : Tm 0 0} :
      CStep S (.boolRec C .true u0 u1) u0
  | boolRec_false {C : Ty 0 1} {u0 u1 : Tm 0 0} :
      CStep S (.boolRec C .false u0 u1) u1
  | natRec_step {C : Ty 0 1} {z : Tm 0 0} {s : Tm 0 2} {t t' : Tm 0 0} :
      CStep S t t' → CStep S (.natRec C z s t) (.natRec C z s t')
  | natRec_zero {C : Ty 0 1} {z : Tm 0 0} {s : Tm 0 2} :
      CStep S (.natRec C z s .zero) z
  | natRec_succ {C : Ty 0 1} {z : Tm 0 0} {s : Tm 0 2} {t : Tm 0 0} :
      CStep S (.natRec C z s (.succ t)) (s.tsubst2 t (.natRec C z s t))
  | sumRec_step {C : Ty 0 1} {u v : Tm 0 1} {t t' : Tm 0 0} :
      CStep S t t' → CStep S (.sumRec C u v t) (.sumRec C u v t')
  | sumRec_inl {C : Ty 0 1} {u v : Tm 0 1} {a : Tm 0 0} :
      CStep S (.sumRec C u v (.inl a)) (u.tsubst1 a)
  | sumRec_inr {C : Ty 0 1} {u v : Tm 0 1} {b : Tm 0 0} :
      CStep S (.sumRec C u v (.inr b)) (v.tsubst1 b)
  | app_step {f f' u : Tm 0 0} :
      CStep S f f' → CStep S (.app f u) (.app f' u)
  | pi_beta {A : Ty 0 0} {t : Tm 0 1} {u : Tm 0 0} :
      CStep S (.app (.lam A t) u) (t.tsubst1 u)
  | fst_step {p p' : Tm 0 0} :
      CStep S p p' → CStep S (.fst p) (.fst p')
  | sigma_fst {t u : Tm 0 0} :
      CStep S (.fst (.pair t u)) t
  | snd_step {p p' : Tm 0 0} :
      CStep S p p' → CStep S (.snd p) (.snd p')
  | sigma_snd {t u : Tm 0 0} :
      CStep S (.snd (.pair t u)) u
  | papp_step {p p' : Tm 0 0} {r : Dim 0} :
      CStep S p p' → CStep S (.papp p r) (.papp p' r)
  | papp_plam {t : Tm 1 0} {r : Dim 0} :
      CStep S (.papp (.plam t) r) (t.dsubst1 r)
  | split_l {φ ψ : Cof 0} {t u : Tm 0 0} :
      extCofEval0 φ = true → CStep S (.split φ t ψ u) t
  | split_r {φ ψ : Cof 0} {t u : Tm 0 0} :
      extCofEval0 ψ = true → CStep S (.split φ t ψ u) u
  | com_refl {A : Ty 1 0} {r : Dim 0} {φ : Cof 0} {t : Tm 1 0} {b : Tm 0 0} :
      CStep S (.com A r r φ t b) b
  | com_face {A : Ty 1 0} {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} {b : Tm 0 0} :
      extCofEval0 φ = true → CStep S (.com A r r' φ t b) (t.dsubst1 r')
  | com_cap_step {A : Ty 1 0} {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} {b b' : Tm 0 0} :
      CStep S b b' → CStep S (.com A r r' φ t b) (.com A r r' φ t b')
  | com_unit {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} {b : Tm 0 0} :
      CStep S (.com .unit r r' φ t b) .tt
  | com_pi {A : Ty 1 0} {B : Ty 1 1} {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} {b : Tm 0 0} :
      CStep S (.com (.pi A B) r r' φ t b) (comPiReduct A B r r' φ t b)
  | com_sigma {A : Ty 1 0} {B : Ty 1 1} {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} {b : Tm 0 0} :
      CStep S (.com (.sigma A B) r r' φ t b) (comSigmaReduct A B r r' φ t b)
  | com_pathP {A : Ty 2 0} {a0 a1 : Tm 1 0} {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} {b : Tm 0 0} :
      CStep S (.com (.pathP A a0 a1) r r' φ t b) (comPathPReduct A a0 a1 r r' φ t b)
  | com_fhcom {A : Ty 0 0} {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} {b : Tm 0 0} :
      A.isDiscreteHead = true → CStep S (.com A.dshift r r' φ t b) (.fhcom A r r' φ t b)
  | com_sum_inl {A B : Ty 1 0} {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} {u : Tm 0 0} :
      isRefutable0 φ = true →
      CStep S (.com (.sum A B) r r' φ t (.inl u)) (.inl (.com A r r' φ .abort u))
  | com_sum_inr {A B : Ty 1 0} {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} {v : Tm 0 0} :
      isRefutable0 φ = true →
      CStep S (.com (.sum A B) r r' φ t (.inr v)) (.inr (.com B r r' φ .abort v))
  | fhcom_refl {A : Ty 0 0} {r : Dim 0} {φ : Cof 0} {t : Tm 1 0} {b : Tm 0 0} :
      CStep S (.fhcom A r r φ t b) b
  | fhcom_face {A : Ty 0 0} {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} {b : Tm 0 0} :
      extCofEval0 φ = true → CStep S (.fhcom A r r' φ t b) (t.dsubst1 r')
  | fhcom_cap_step {A : Ty 0 0} {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} {b b' : Tm 0 0} :
      CStep S b b' → CStep S (.fhcom A r r' φ t b) (.fhcom A r r' φ t b')
  | fhcom_true {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} :
      isRefutable0 φ = true → CStep S (.fhcom .bool r r' φ t .true) .true
  | fhcom_false {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} :
      isRefutable0 φ = true → CStep S (.fhcom .bool r r' φ t .false) .false
  | fhcom_zero {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} :
      isRefutable0 φ = true → CStep S (.fhcom .nat r r' φ t .zero) .zero
  | fhcom_succ {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} {u : Tm 0 0} :
      isRefutable0 φ = true →
      CStep S (.fhcom .nat r r' φ t (.succ u)) (.succ (.fhcom .nat r r' φ .abort u))
  | fhcom_inl {A B : Ty 0 0} {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} {u : Tm 0 0} :
      isRefutable0 φ = true →
      CStep S (.fhcom (.sum A B) r r' φ t (.inl u)) (.inl (.com A.dshift r r' φ .abort u))
  | fhcom_inr {A B : Ty 0 0} {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} {v : Tm 0 0} :
      isRefutable0 φ = true →
      CStep S (.fhcom (.sum A B) r r' φ t (.inr v)) (.inr (.com B.dshift r r' φ .abort v))

/-- Reflexive-transitive closure of `CStep S`. -/
inductive CSteps (S : Sig) : Tm 0 0 → Tm 0 0 → Prop where
  | refl {t : Tm 0 0} : CSteps S t t
  | step {t1 t2 t3 : Tm 0 0} : CStep S t1 t2 → CSteps S t2 t3 → CSteps S t1 t3

theorem CSteps.single {S : Sig} {t1 t2 : Tm 0 0} (h : CStep S t1 t2) : CSteps S t1 t2 :=
  .step h .refl

theorem CSteps.trans {S : Sig} {t1 t2 t3 : Tm 0 0}
    (h1 : CSteps S t1 t2) (h2 : CSteps S t2 t3) : CSteps S t1 t3 := by
  induction h1 with
  | refl => exact h2
  | step hs _ ih => exact .step hs (ih h2)

theorem CSteps.boolRec {S : Sig} {C : Ty 0 1} {t t' u0 u1 : Tm 0 0}
    (h : CSteps S t t') : CSteps S (.boolRec C t u0 u1) (.boolRec C t' u0 u1) := by
  induction h with
  | refl => exact .refl
  | step hs _ ih => exact .step (.boolRec_step hs) ih

theorem CSteps.natRec {S : Sig} {C : Ty 0 1} {z : Tm 0 0} {s : Tm 0 2} {t t' : Tm 0 0}
    (h : CSteps S t t') : CSteps S (.natRec C z s t) (.natRec C z s t') := by
  induction h with
  | refl => exact .refl
  | step hs _ ih => exact .step (.natRec_step hs) ih

theorem CSteps.sumRec {S : Sig} {C : Ty 0 1} {u v : Tm 0 1} {t t' : Tm 0 0}
    (h : CSteps S t t') : CSteps S (.sumRec C u v t) (.sumRec C u v t') := by
  induction h with
  | refl => exact .refl
  | step hs _ ih => exact .step (.sumRec_step hs) ih

theorem CSteps.app {S : Sig} {f f' u : Tm 0 0} (h : CSteps S f f') :
    CSteps S (.app f u) (.app f' u) := by
  induction h with
  | refl => exact .refl
  | step hs _ ih => exact .step (.app_step hs) ih

theorem CSteps.fst {S : Sig} {p p' : Tm 0 0} (h : CSteps S p p') :
    CSteps S (.fst p) (.fst p') := by
  induction h with
  | refl => exact .refl
  | step hs _ ih => exact .step (.fst_step hs) ih

theorem CSteps.snd {S : Sig} {p p' : Tm 0 0} (h : CSteps S p p') :
    CSteps S (.snd p) (.snd p') := by
  induction h with
  | refl => exact .refl
  | step hs _ ih => exact .step (.snd_step hs) ih

theorem CSteps.com_cap {S : Sig} {A : Ty 1 0} {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0}
    {b b' : Tm 0 0} (h : CSteps S b b') : CSteps S (.com A r r' φ t b) (.com A r r' φ t b') := by
  induction h with
  | refl => exact .refl
  | step hs _ ih => exact .step (.com_cap_step hs) ih

theorem CSteps.fhcom_cap {S : Sig} {A : Ty 0 0} {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0}
    {b b' : Tm 0 0} (h : CSteps S b b') : CSteps S (.fhcom A r r' φ t b) (.fhcom A r r' φ t b') := by
  induction h with
  | refl => exact .refl
  | step hs _ ih => exact .step (.fhcom_cap_step hs) ih

private theorem tm_closedShift_zero (t : Tm 0 0) : t.closedShift (d := 0) (n := 0) = t := by
  unfold Tm.closedShift
  have hd : DSub.closed (d := 0) = DSub.id := funext (fun i => Fin.elim0 i)
  have hr : TRen.closed (n := 0) = TRen.id := funext (fun i => Fin.elim0 i)
  rw [hd, hr, Tm.dsubst_id, Tm.tren_id]

private theorem ty_closedShift_zero (A : Ty 0 0) : A.closedShift (d := 0) (n := 0) = A := by
  unfold Ty.closedShift
  have hd : DSub.closed (d := 0) = DSub.id := funext (fun i => Fin.elim0 i)
  have hr : TRen.closed (n := 0) = TRen.id := funext (fun i => Fin.elim0 i)
  rw [hd, hr, Ty.dsubst_id, Ty.tren_id]

private theorem tyWf_inv_sigma {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)} :
    TyWf S Φ Γ (.sigma A B) → TyWf S Φ Γ A ∧ TyWf S Φ (.snoc Γ A) B
  | .sigma hA hB => ⟨hA, hB⟩

private theorem tyWf_inv_pi {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)} :
    TyWf S Φ Γ (.pi A B) → TyWf S Φ Γ A ∧ TyWf S Φ (.snoc Γ A) B
  | .pi hA hB => ⟨hA, hB⟩

private theorem tyWf_inv_sum {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n} :
    TyWf S Φ Γ (.sum A B) → TyWf S Φ Γ A ∧ TyWf S Φ Γ B
  | .sum hA hB => ⟨hA, hB⟩

private theorem tyWf_inv_pathP {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {a0 a1 : Tm d n} :
    TyWf S Φ Γ (.pathP A a0 a1) →
      TyWf S Φ.dshift Γ.dshift A ∧ HasType S Φ Γ a0 (A.dsubst1 .zero) ∧ HasType S Φ Γ a1 (A.dsubst1 .one)
  | .pathP hA h0 h1 => ⟨hA, h0, h1⟩

private def sameTyHead {d n : Nat} : Ty d n → Ty d n → Prop
  | .empty, .empty | .unit, .unit | .bool, .bool | .nat, .nat
  | .sum _ _, .sum _ _ | .pi _ _, .pi _ _ | .sigma _ _, .sigma _ _
  | .pathP _ _ _, .pathP _ _ _ => True
  | _, _ => False

private theorem sameTyHead_refl {d n : Nat} (A : Ty d n) : sameTyHead A A := by
  cases A <;> trivial

private theorem sameTyHead_sym {d n : Nat} {A B : Ty d n} (h : sameTyHead A B) : sameTyHead B A := by
  cases A <;> cases B <;> first | trivial | exact False.elim h

private theorem sameTyHead_trans {d n : Nat} {A B C : Ty d n}
    (h1 : sameTyHead A B) (h2 : sameTyHead B C) : sameTyHead A C := by
  cases A <;> cases B <;> cases C <;> first | trivial | exact False.elim h1 | exact False.elim h2

private theorem tyEq_sameHead_or_bot {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n}
    (h : TyEq S Φ Γ A B) : CofEntails Φ .cbot ∨ sameTyHead A B := by
  match h with
  | .refl _ => exact Or.inr (sameTyHead_refl _)
  | .sym h' =>
      rcases tyEq_sameHead_or_bot h' with hb | hs
      · exact Or.inl hb
      · exact Or.inr (sameTyHead_sym hs)
  | .trans h1 h2 =>
      rcases tyEq_sameHead_or_bot h1 with hb | hs1
      · exact Or.inl hb
      · rcases tyEq_sameHead_or_bot h2 with hb | hs2
        · exact Or.inl hb
        · exact Or.inr (sameTyHead_trans hs1 hs2)
  | .absurd hbot _ _ => exact Or.inl hbot
  | .split hcov _ _ h1 h2 =>
      rcases tyEq_sameHead_or_bot h1 with hb1 | hs
      · rcases tyEq_sameHead_or_bot h2 with hb2 | hs
        · exact Or.inl (.or_elim hb1 hb2 hcov)
        · exact Or.inr hs
      · exact Or.inr hs
  | .sum _ _ | .pi _ _ _ | .sigma _ _ _ | .pathP _ _ _ => exact Or.inr trivial
termination_by structural h

private theorem tyEq_sameHead {S : Sig} {d n : Nat} {Γ : Ctx d n} {A B : Ty d n}
    (h : TyEq S [] Γ A B) : sameTyHead A B :=
  (tyEq_sameHead_or_bot h).elim (fun hb => False.elim (not_cofEntails_nil_bot hb)) id

private theorem sigWf_lookup_def {S : Sig} (hSig : SigWf S) :
    ∀ {c : DeclId} {A : Ty 0 0} {body : Tm 0 0},
      S.lookup c = some ⟨A, .defDecl body⟩ → HasType S [] .nil body A := by
  induction hSig with
  | nil => intro _ _ _ h; cases h
  | @defDecl S' A' body' _ _ hBody ih =>
      intro c A body hc
      by_cases heq : c = S'.len
      · subst heq
        rw [Sig.lookup_snoc_eq] at hc
        injection hc with hd; injection hd with hA hK; injection hK with hB
        subst hA; subst hB
        exact hBody.sigWeaken (SigPrefix.snoc S' _)
      · rw [Sig.lookup_snoc_of_ne heq] at hc
        exact (ih hc).sigWeaken (SigPrefix.snoc S' _)
  | @opaqueDecl S' _ _ _ _ _ ih =>
      intro c A body hc
      by_cases heq : c = S'.len
      · subst heq; rw [Sig.lookup_snoc_eq] at hc; cases hc
      · rw [Sig.lookup_snoc_of_ne heq] at hc
        exact (ih hc).sigWeaken (SigPrefix.snoc S' _)
  | @axiomDecl S' _ _ _ ih =>
      intro c A body hc
      by_cases heq : c = S'.len
      · subst heq; rw [Sig.lookup_snoc_eq] at hc; cases hc
      · rw [Sig.lookup_snoc_of_ne heq] at hc
        exact (ih hc).sigWeaken (SigPrefix.snoc S' _)

private theorem hasType_inv_ground {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {T : Ty d n}
    (h : HasType S Φ Γ t T) :
    (t = .tt → TyEq S Φ Γ .unit T) ∧
    (t = .true → TyEq S Φ Γ .bool T) ∧
    (t = .false → TyEq S Φ Γ .bool T) ∧
    (t = .zero → TyEq S Φ Γ .nat T) := by
  match h with
  | .tt hΓ => exact ⟨fun _ => .refl (.unit hΓ), (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
  | .true hΓ => exact ⟨(fun h => by cases h), fun _ => .refl (.bool hΓ), (fun h => by cases h), (fun h => by cases h)⟩
  | .false hΓ => exact ⟨(fun h => by cases h), (fun h => by cases h), fun _ => .refl (.bool hΓ), (fun h => by cases h)⟩
  | .zero hΓ => exact ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h), fun _ => .refl (.nat hΓ)⟩
  | .conv h' hEq =>
      have ih := hasType_inv_ground h'
      exact ⟨fun ht => (ih.1 ht).trans hEq, fun ht => (ih.2.1 ht).trans hEq,
        fun ht => (ih.2.2.1 ht).trans hEq, fun ht => (ih.2.2.2 ht).trans hEq⟩
  | .var _ _ | .const _ _ | .emptyRec _ _ | .boolRec _ _ _ _ | .succ _
  | .natRec _ _ _ _ | .inl _ _ _ | .inr _ _ _ | .sumRec _ _ _ _ _ _ | .lam _ _
  | .app _ _ | .pair _ _ _ _ | .fst _ | .snd _ | .plam _ _ _ _ | .papp _ _
  | .abort _ _ | .split _ _ _ _ _ | .com _ _ _ _ | .fhcom _ _ _ _ _ | .ann _ _ =>
      exact ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
termination_by structural h

/-- Every `CStep` on a well-typed closed term preserves both `TmEq` and `HasType`. -/
theorem CStep.preserves {S : Sig} (hSig : SigWf S) {t t' : Tm 0 0} {T : Ty 0 0}
    (hstep : CStep S t t') (ht : HasType S [] .nil t T) :
    TmEq S [] .nil t t' T ∧ HasType S [] .nil t' T := by
  induction hstep generalizing T with
  | const_def hc =>
      obtain ⟨decl, hc', hEq⟩ := ht.inv_const hSig
      rw [hc] at hc'; injection hc' with hd; subst hd
      have hdelta := TmEq.const_delta (S := S) (d := 0) (n := 0) (Φ := []) .nil hc
      rw [tm_closedShift_zero, ty_closedShift_zero] at hdelta
      rw [ty_closedShift_zero] at hEq
      have hteq := hdelta.conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | ann_beta =>
      obtain ⟨hA, ht', hEq⟩ := ht.inv_ann hSig
      have hteq := (TmEq.ann_beta hA ht').conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | boolRec_step hs ih =>
      obtain ⟨hC, hscr, h0, h1, hEq⟩ := ht.inv_boolRec hSig
      obtain ⟨hteq, _⟩ := ih hscr
      have hcon := (TmEq.boolRec_cong (.refl hC) hteq (.refl h0) (.refl h1)).conv hEq
      exact ⟨hcon, (hcon.hasTypes hSig).2⟩
  | boolRec_true =>
      obtain ⟨hC, _, h0, h1, hEq⟩ := ht.inv_boolRec hSig
      have hteq := (TmEq.boolRec_true hC h0 h1).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | boolRec_false =>
      obtain ⟨hC, _, h0, h1, hEq⟩ := ht.inv_boolRec hSig
      have hteq := (TmEq.boolRec_false hC h0 h1).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | natRec_step hs ih =>
      obtain ⟨hC, hz, hstep', hscr, hEq⟩ := ht.inv_natRec hSig
      obtain ⟨hteq, _⟩ := ih hscr
      have hcon := (TmEq.natRec_cong hC (.refl hC) (.refl hz) (.refl hstep') hteq).conv hEq
      exact ⟨hcon, (hcon.hasTypes hSig).2⟩
  | natRec_zero =>
      obtain ⟨hC, hz, hstep', _, hEq⟩ := ht.inv_natRec hSig
      have hteq := (TmEq.natRec_zero hC hz hstep').conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | natRec_succ =>
      obtain ⟨hC, hz, hstep', hscr, hEq⟩ := ht.inv_natRec hSig
      obtain ⟨ht', _⟩ := hscr.inv_succ hSig
      have hteq := (TmEq.natRec_succ hC hz hstep' ht').conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | sumRec_step hs ih =>
      obtain ⟨A, B, hA, hB, hC, hu, hv, hscr, hEq⟩ := ht.inv_sumRec hSig
      obtain ⟨hteq, _⟩ := ih hscr
      have hcon := (TmEq.sumRec_cong hA hB (.refl hC) (.refl hu) (.refl hv) hteq).conv hEq
      exact ⟨hcon, (hcon.hasTypes hSig).2⟩
  | sumRec_inl =>
      obtain ⟨A, B, hA, hB, hC, hu, hv, hscr, hEq⟩ := ht.inv_sumRec hSig
      obtain ⟨A', B', _, _, ha, hsum⟩ := hscr.inv_inl hSig
      obtain ⟨hAA', _⟩ := hsum.sum_inj hSig
      have hteq := (TmEq.sumRec_inl hA hB hC hu hv (.conv ha hAA')).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | sumRec_inr =>
      obtain ⟨A, B, hA, hB, hC, hu, hv, hscr, hEq⟩ := ht.inv_sumRec hSig
      obtain ⟨A', B', _, _, hb, hsum⟩ := hscr.inv_inr hSig
      obtain ⟨_, hBB'⟩ := hsum.sum_inj hSig
      have hteq := (TmEq.sumRec_inr hA hB hC hu hv (.conv hb hBB')).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | app_step hs ih =>
      obtain ⟨A, B, hf, hu, hEq⟩ := ht.inv_app hSig
      obtain ⟨hteq, _⟩ := ih hf
      have hcon := (TmEq.app_cong hteq (.refl hu)).conv hEq
      exact ⟨hcon, (hcon.hasTypes hSig).2⟩
  | pi_beta =>
      obtain ⟨A, B, hf, hu, hEq⟩ := ht.inv_app hSig
      obtain ⟨B', hA', hbody, hpi⟩ := hf.inv_lam hSig
      obtain ⟨hA'A, hB'B⟩ := hpi.pi_inj hSig
      have hu' : HasType S [] .nil _ _ := .conv hu hA'A.sym
      have hbeta := TmEq.pi_beta hA' hbody hu'
      have hBsub : TyEq S [] .nil (B'.tsubst1 _) (B.tsubst1 _) := hB'B.tsubst1 .nil hu'
      have hteq := (hbeta.conv hBsub).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | fst_step hs ih =>
      obtain ⟨A, B, hp, hEq⟩ := ht.inv_fst hSig
      obtain ⟨hteq, _⟩ := ih hp
      have hcon := (TmEq.fst_cong hteq).conv hEq
      exact ⟨hcon, (hcon.hasTypes hSig).2⟩
  | sigma_fst =>
      obtain ⟨A, B, hp, hEq⟩ := ht.inv_fst hSig
      obtain ⟨A', B', hA', hB', ht1, ht2, hsig⟩ := hp.inv_pair hSig
      obtain ⟨hA'A, _⟩ := hsig.sigma_inj hSig
      have hteq := ((TmEq.sigma_fst_beta hA' hB' ht1 ht2).conv hA'A).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | snd_step hs ih =>
      obtain ⟨A, B, hp, hEq⟩ := ht.inv_snd hSig
      obtain ⟨hteq, _⟩ := ih hp
      have hcon := (TmEq.snd_cong hteq).conv hEq
      exact ⟨hcon, (hcon.hasTypes hSig).2⟩
  | sigma_snd =>
      obtain ⟨A, B, hp, hEq⟩ := ht.inv_snd hSig
      obtain ⟨A', B', hA', hB', ht1, ht2, hsig⟩ := hp.inv_pair hSig
      obtain ⟨hA'A, hB'B⟩ := hsig.sigma_inj hSig
      have hbeta := TmEq.sigma_snd_beta hA' hB' ht1 ht2
      have hBsub1 : TyEq S [] .nil (B'.tsubst1 _) (B.tsubst1 _) := hB'B.tsubst1 .nil ht1
      have hBwf : TyWf S [] (.snoc .nil A) B := (tyWf_inv_sigma (hp.tyWf hSig)).2
      have hfstEq : TmEq S [] .nil (.fst (.pair _ _)) _ A :=
        (TmEq.sigma_fst_beta hA' hB' ht1 ht2).conv hA'A
      have hBsub2 : TyEq S [] .nil (B.tsubst1 _) (B.tsubst1 (.fst (.pair _ _))) :=
        (TyEq.tsubst1_cong .nil hBwf (.fst hp) hfstEq).sym
      have hteq := ((hbeta.conv hBsub1).conv hBsub2).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | papp_step hs ih =>
      obtain ⟨A, a0, a1, hp, hEq⟩ := ht.inv_papp hSig
      obtain ⟨hteq, _⟩ := ih hp
      have hcon := (TmEq.papp_cong hteq (.refl _)).conv hEq
      exact ⟨hcon, (hcon.hasTypes hSig).2⟩
  | @papp_plam _ r =>
      obtain ⟨A, a0, a1, hp, hEq⟩ := ht.inv_papp hSig
      obtain ⟨A', a0', a1', hA', hbody, h0, h1, hpath⟩ := hp.inv_plam hSig
      obtain ⟨hA'A, _, _⟩ := hpath.pathP_inj hSig
      have hbeta := TmEq.papp_plam r hA' hbody h0 h1
      have hteq := (hbeta.conv (hA'A.dsubst1 r)).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | split_l hφ =>
      obtain ⟨_, hTwf, ht1, hu1, hov⟩ := ht.inv_split hSig
      have hteq := TmEq.split_l (extCofEval0_sound hφ) hTwf ht1 hu1 hov
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | split_r hψ =>
      obtain ⟨_, hTwf, ht1, hu1, hov⟩ := ht.inv_split hSig
      have hteq := TmEq.split_r (extCofEval0_sound hψ) hTwf ht1 hu1 hov
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | com_refl =>
      obtain ⟨hA, ht1, hb, hcap, hEq⟩ := ht.inv_com hSig
      have hteq := (TmEq.com_refl (.refl _) hA ht1 hb hcap).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | com_face hφ =>
      obtain ⟨hA, ht1, hb, hcap, hEq⟩ := ht.inv_com hSig
      have hteq := (TmEq.com_face (extCofEval0_sound hφ) hA ht1 hb hcap).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | com_cap_step hs ih =>
      obtain ⟨hA, ht1, hb, hcap, hEq⟩ := ht.inv_com hSig
      obtain ⟨hbeq, _⟩ := ih hb
      have hcon := (TmEq.com_cong (.refl hA) (.refl _) (.refl _)
        ⟨.head [] _, .head [] _⟩ (.refl ht1) hbeq hcap).conv hEq
      exact ⟨hcon, (hcon.hasTypes hSig).2⟩
  | @com_unit _ r' _ _ _ =>
      obtain ⟨_, ht1, hb, hcap, hEq⟩ := ht.inv_com hSig
      have hteq := (TmEq.com_unit (r' := r') ht1 hb hcap).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | com_pi =>
      obtain ⟨hPi, ht1, hb, hcap, hEq⟩ := ht.inv_com hSig
      obtain ⟨hA, hB⟩ := tyWf_inv_pi hPi
      have hteq := (TmEq.com_pi hA hB ht1 hb hcap).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | com_sigma =>
      obtain ⟨hSigTy, ht1, hb, hcap, hEq⟩ := ht.inv_com hSig
      obtain ⟨hA, hB⟩ := tyWf_inv_sigma hSigTy
      have hteq := (TmEq.com_sigma hA hB ht1 hb hcap).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | com_pathP =>
      obtain ⟨hPathTy, ht1, hb, hcap, hEq⟩ := ht.inv_com hSig
      obtain ⟨hA, h0, h1⟩ := tyWf_inv_pathP hPathTy
      have hteq := (TmEq.com_pathP hA h0 h1 ht1 hb hcap).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | @com_fhcom A r r' φ t0 b hd =>
      obtain ⟨hAd, ht1, hb, hcap, hEq⟩ := ht.inv_com hSig
      have hA : TyWf S [] .nil A := by
        have h' := hAd.dsubst (DSub.single r)
        simp only [Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id] at h'
        exact h'
      have hb' : HasType S [] .nil b A := by
        simp only [Ty.dsubst1, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id] at hb
        exact hb
      have hcap' : TmEq S [φ] .nil (t0.dsubst1 r) b A := by
        simp only [Ty.dsubst1, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id] at hcap
        exact hcap
      have hEq' : TyEq S [] .nil A T := by
        simp only [Ty.dsubst1, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id] at hEq
        exact hEq
      have hteq := (TmEq.com_fhcom (r' := r') hd hA ht1 hb' hcap').conv hEq'
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | @com_sum_inl A B r r' φ t0 u href =>
      obtain ⟨hSum, ht1, hb, hcap, hEq⟩ := ht.inv_com hSig
      obtain ⟨hA, hB⟩ := tyWf_inv_sum hSum
      obtain ⟨_, _, _, _, hu0, hSumEq⟩ := hb.inv_inl hSig
      obtain ⟨hA0A, _⟩ := hSumEq.sum_inj hSig
      have hu : HasType S [] .nil u (A.dsubst1 r) := .conv hu0 hA0A
      have hbot : CofEntails (d := 0) [φ] .cbot := isRefutable0_sound href
      have hbotD : CofEntails (d := 1) [φ.dshift] .cbot := hbot.dshift
      have ht0 : HasType S [φ.dshift] .nil .abort A := .abort hbotD (hA.faceCons _)
      have htEq : TmEq S [φ.dshift] .nil t0 (.inl .abort) (.sum A B) :=
        .absurd hbotD ht1 (.inl (hA.faceCons _) (hB.faceCons _) ht0)
      have hcap0 : TmEq S [φ] .nil (Tm.abort.dsubst1 r) u (A.dsubst1 r) :=
        .absurd hbot (.abort hbot ((hA.dsubst1 r).faceCons _)) (hu.faceCons _)
      have hteq := (TmEq.com_sum_inl hA hB ht1 ht0 htEq hb hu (.refl hb) hcap hcap0).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | @com_sum_inr A B r r' φ t0 v href =>
      obtain ⟨hSum, ht1, hb, hcap, hEq⟩ := ht.inv_com hSig
      obtain ⟨hA, hB⟩ := tyWf_inv_sum hSum
      obtain ⟨_, _, _, _, hv0, hSumEq⟩ := hb.inv_inr hSig
      obtain ⟨_, hB0B⟩ := hSumEq.sum_inj hSig
      have hv : HasType S [] .nil v (B.dsubst1 r) := .conv hv0 hB0B
      have hbot : CofEntails (d := 0) [φ] .cbot := isRefutable0_sound href
      have hbotD : CofEntails (d := 1) [φ.dshift] .cbot := hbot.dshift
      have ht0 : HasType S [φ.dshift] .nil .abort B := .abort hbotD (hB.faceCons _)
      have htEq : TmEq S [φ.dshift] .nil t0 (.inr .abort) (.sum A B) :=
        .absurd hbotD ht1 (.inr (hA.faceCons _) (hB.faceCons _) ht0)
      have hcap0 : TmEq S [φ] .nil (Tm.abort.dsubst1 r) v (B.dsubst1 r) :=
        .absurd hbot (.abort hbot ((hB.dsubst1 r).faceCons _)) (hv.faceCons _)
      have hteq := (TmEq.com_sum_inr hA hB ht1 ht0 htEq hb hv (.refl hb) hcap hcap0).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | fhcom_refl =>
      obtain ⟨hd, hA, ht1, hb, hcap, hEq⟩ := ht.inv_fhcom hSig
      have hteq := (TmEq.fhcom_refl hd (.refl _) hA ht1 hb hcap).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | @fhcom_face _ _ r' _ _ _ hφ =>
      obtain ⟨hd, hA, ht1, hb, hcap, hEq⟩ := ht.inv_fhcom hSig
      have hteq := (TmEq.fhcom_face (r' := r') hd (extCofEval0_sound hφ) hA ht1 hb hcap).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | @fhcom_cap_step _ r r' _ _ _ _ hs ih =>
      obtain ⟨hd, hA, ht1, hb, hcap, hEq⟩ := ht.inv_fhcom hSig
      obtain ⟨hbeq, _⟩ := ih hb
      have hcon := (TmEq.fhcom_cong hd hd (.refl hA) (.refl r) (.refl r')
        ⟨.head [] _, .head [] _⟩ (.refl ht1) hbeq hcap).conv hEq
      exact ⟨hcon, (hcon.hasTypes hSig).2⟩
  | @fhcom_true r r' φ t0 href =>
      obtain ⟨_, _, ht1, hb, _, hEq⟩ := ht.inv_fhcom hSig
      have hbotD : CofEntails (d := 1) [φ.dshift] .cbot := (isRefutable0_sound href).dshift
      have htEq : TmEq S [φ.dshift] .nil t0 .true .bool := .absurd hbotD ht1 (.true .nil)
      have hteq := (TmEq.fhcom_true (r := r) (r' := r') ht1 hb htEq (.refl hb)).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | @fhcom_false r r' φ t0 href =>
      obtain ⟨_, _, ht1, hb, _, hEq⟩ := ht.inv_fhcom hSig
      have hbotD : CofEntails (d := 1) [φ.dshift] .cbot := (isRefutable0_sound href).dshift
      have htEq : TmEq S [φ.dshift] .nil t0 .false .bool := .absurd hbotD ht1 (.false .nil)
      have hteq := (TmEq.fhcom_false (r := r) (r' := r') ht1 hb htEq (.refl hb)).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | @fhcom_zero r r' φ t0 href =>
      obtain ⟨_, _, ht1, hb, _, hEq⟩ := ht.inv_fhcom hSig
      have hbotD : CofEntails (d := 1) [φ.dshift] .cbot := (isRefutable0_sound href).dshift
      have htEq : TmEq S [φ.dshift] .nil t0 .zero .nat := .absurd hbotD ht1 (.zero .nil)
      have hteq := (TmEq.fhcom_zero (r := r) (r' := r') ht1 hb htEq (.refl hb)).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | @fhcom_succ r r' φ t0 u href =>
      obtain ⟨_, _, ht1, hb, hcap, hEq⟩ := ht.inv_fhcom hSig
      obtain ⟨hu, _⟩ := hb.inv_succ hSig
      have hbot : CofEntails (d := 0) [φ] .cbot := isRefutable0_sound href
      have hbotD : CofEntails (d := 1) [φ.dshift] .cbot := hbot.dshift
      have ht0' : HasType S [φ.dshift] .nil .abort .nat := .abort hbotD (.nat .nil)
      have htEq : TmEq S [φ.dshift] .nil t0 (.succ .abort) .nat := .absurd hbotD ht1 (.succ ht0')
      have hcap0 : TmEq S [φ] .nil (Tm.abort.dsubst1 r) u .nat :=
        .absurd hbot (.abort hbot (.nat .nil)) (hu.faceCons _)
      have hteq := (TmEq.fhcom_succ (r' := r') ht1 ht0' htEq hb hu (.refl hb) hcap hcap0).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | @fhcom_inl A B r r' φ t0 u href =>
      obtain ⟨_, hSum, ht1, hb, hcap, hEq⟩ := ht.inv_fhcom hSig
      obtain ⟨hA, hB⟩ := tyWf_inv_sum hSum
      obtain ⟨_, _, _, _, hu0, hSumEq⟩ := hb.inv_inl hSig
      obtain ⟨hA0A, _⟩ := hSumEq.sum_inj hSig
      have hu : HasType S [] .nil u A := .conv hu0 hA0A
      have hbot : CofEntails (d := 0) [φ] .cbot := isRefutable0_sound href
      have hbotD : CofEntails (d := 1) [φ.dshift] .cbot := hbot.dshift
      have ht0' : HasType S [φ.dshift] .nil .abort A.dshift := .abort hbotD (hA.dshift.faceCons _)
      have htEq : TmEq S [φ.dshift] .nil t0 (.inl .abort) (Ty.sum A B).dshift :=
        .absurd hbotD ht1 (.inl (hA.dshift.faceCons _) (hB.dshift.faceCons _) ht0')
      have hcap0 : TmEq S [φ] .nil (Tm.abort.dsubst1 r) u A :=
        .absurd hbot (.abort hbot (hA.faceCons _)) (hu.faceCons _)
      have hteq := (TmEq.fhcom_inl (r' := r') hA hB ht1 ht0' htEq hb hu (.refl hb) hcap hcap0).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | @fhcom_inr A B r r' φ t0 v href =>
      obtain ⟨_, hSum, ht1, hb, hcap, hEq⟩ := ht.inv_fhcom hSig
      obtain ⟨hA, hB⟩ := tyWf_inv_sum hSum
      obtain ⟨_, _, _, _, hv0, hSumEq⟩ := hb.inv_inr hSig
      obtain ⟨_, hB0B⟩ := hSumEq.sum_inj hSig
      have hv : HasType S [] .nil v B := .conv hv0 hB0B
      have hbot : CofEntails (d := 0) [φ] .cbot := isRefutable0_sound href
      have hbotD : CofEntails (d := 1) [φ.dshift] .cbot := hbot.dshift
      have ht0' : HasType S [φ.dshift] .nil .abort B.dshift := .abort hbotD (hB.dshift.faceCons _)
      have htEq : TmEq S [φ.dshift] .nil t0 (.inr .abort) (Ty.sum A B).dshift :=
        .absurd hbotD ht1 (.inr (hA.dshift.faceCons _) (hB.dshift.faceCons _) ht0')
      have hcap0 : TmEq S [φ] .nil (Tm.abort.dsubst1 r) v B :=
        .absurd hbot (.abort hbot (hB.faceCons _)) (hv.faceCons _)
      have hteq := (TmEq.fhcom_inr (r' := r') hA hB ht1 ht0' htEq hb hv (.refl hb) hcap hcap0).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩

theorem CSteps.preserves {S : Sig} (hSig : SigWf S) {t t' : Tm 0 0} {T : Ty 0 0}
    (hsteps : CSteps S t t') (ht : HasType S [] .nil t T) :
    TmEq S [] .nil t t' T ∧ HasType S [] .nil t' T := by
  induction hsteps with
  | refl => exact ⟨.refl ht, ht⟩
  | step hs _ ih =>
      obtain ⟨h1, ht2⟩ := hs.preserves hSig ht
      obtain ⟨h2, ht3⟩ := ih ht2
      exact ⟨h1.trans h2, ht3⟩

/-- Canonical big-step evaluation of a closed `F1` term to a canonical `DataTy` value
    using strictly `defDecl`-only `CSteps`. -/
inductive BigEval (S : Sig) : DataTy → Tm 0 0 → Tm 0 0 → Prop where
  | unit {t : Tm 0 0} : CSteps S t .tt → BigEval S .unit t .tt
  | bTrue {t : Tm 0 0} : CSteps S t .true → BigEval S .bool t .true
  | bFalse {t : Tm 0 0} : CSteps S t .false → BigEval S .bool t .false
  | zero {t : Tm 0 0} : CSteps S t .zero → BigEval S .nat t .zero
  | succ {t u v : Tm 0 0} :
      CSteps S t (.succ u) → BigEval S .nat u v → BigEval S .nat t (.succ v)
  | pair {A B : DataTy} {t t1 t2 v1 v2 : Tm 0 0} :
      CSteps S t (.pair t1 t2) → BigEval S A t1 v1 → BigEval S B t2 v2 →
      BigEval S (.pair A B) t (.pair v1 v2)
  | inl {A B : DataTy} {t u v : Tm 0 0} :
      CSteps S t (.inl u) → BigEval S A u v → BigEval S (.sum A B) t (.inl v)
  | inr {A B : DataTy} {t u v : Tm 0 0} :
      CSteps S t (.inr u) → BigEval S B u v → BigEval S (.sum A B) t (.inr v)

theorem BigEval.expand {S : Sig} {D : DataTy} {t1 t2 v : Tm 0 0}
    (hsteps : CSteps S t1 t2) (hb : BigEval S D t2 v) : BigEval S D t1 v := by
  cases hb with
  | unit h => exact .unit (hsteps.trans h)
  | bTrue h => exact .bTrue (hsteps.trans h)
  | bFalse h => exact .bFalse (hsteps.trans h)
  | zero h => exact .zero (hsteps.trans h)
  | succ h hu => exact .succ (hsteps.trans h) hu
  | pair h h1 h2 => exact .pair (hsteps.trans h) h1 h2
  | inl h hu => exact .inl (hsteps.trans h) hu
  | inr h hu => exact .inr (hsteps.trans h) hu

theorem BigEval.tmEq_nat {S : Sig} (hSig : SigWf S) {t v : Tm 0 0}
    (hb : BigEval S .nat t v) (ht : HasType S [] .nil t .nat) :
    TmEq S [] .nil t v .nat := by
  generalize hD : DataTy.nat = D at hb
  induction hb with
  | zero hst => exact (hst.preserves hSig ht).1
  | succ hst hbu ih =>
      obtain ⟨h1, hts⟩ := hst.preserves hSig ht
      obtain ⟨hu, _⟩ := hts.inv_succ hSig
      exact h1.trans (.succ_cong (ih hu rfl))
  | unit _ | bTrue _ | bFalse _ | pair _ _ _ | inl _ _ | inr _ _ => cases hD

/-! ## 4. Extraction Logical Relation (`ExtRel`) -/

/-- Extraction logical relation between a closed `F1` term `t : A` and its erased
    `CoreIR` host value `v : OptDenote e` (terminates structurally by `tyMeasure A`). -/
def ExtRel (S : Sig) (A : Ty 0 0) (t : Tm 0 0) : (e : Option IRTy) → OptDenote e → Prop
  | none, _ => HasType S [] .nil t A
  | some T, v =>
      HasType S [] .nil t A ∧
      match A, T, v with
      | .unit, .unit, () =>
          CSteps S t .tt ∧ TmEq S [] .nil t .tt .unit
      | .bool, .bool, b =>
          CSteps S t (DataTy.reify .bool b) ∧ TmEq S [] .nil t (DataTy.reify .bool b) .bool
      | .nat, .nat, n =>
          BigEval S .nat t (reifyNat n) ∧ TmEq S [] .nil t (reifyNat n) .nat
      | .sum A1 A2, .sum T1 _T2, .inl v1 =>
          ∃ u, CSteps S t (.inl u) ∧ TmEq S [] .nil t (.inl u) (.sum A1 A2) ∧
            match eraseTyOpt A1 with
            | none => T1 = .unit ∧ HasType S [] .nil u A1
            | some T1' => ∃ h : T1' = T1, ExtRel S A1 u (some T1') (h ▸ v1)
      | .sum A1 A2, .sum _T1 T2, .inr v2 =>
          ∃ u, CSteps S t (.inr u) ∧ TmEq S [] .nil t (.inr u) (.sum A1 A2) ∧
            match eraseTyOpt A2 with
            | none => T2 = .unit ∧ HasType S [] .nil u A2
            | some T2' => ∃ h : T2' = T2, ExtRel S A2 u (some T2') (h ▸ v2)
      | .sigma A1 A2, T, v =>
          match eraseTyOpt A1, eraseTyOpt A2 with
          | some T1, none =>
              ∃ h : T1 = T, ExtRel S A1 (.fst t) (some T1) (h ▸ v)
          | none, some T2 =>
              ∃ h : T2 = T, ExtRel S (A2.tsubst1 (.fst t)) (.snd t) (some T2) (h ▸ v)
          | some T1, some T2 =>
              ∃ h : .pair T1 T2 = T,
              ∃ t1 t2, CSteps S t (.pair t1 t2) ∧ TmEq S [] .nil t (.pair t1 t2) (.sigma A1 A2) ∧
                ExtRel S A1 t1 (some T1) (h ▸ v).1 ∧
                ExtRel S (A2.tsubst1 t1) t2 (some T2) (h ▸ v).2
          | none, none => False
      | .pi A1 A2, T, v =>
          match eraseTyOpt A1, eraseTyOpt A2 with
          | none, some T2 =>
              ∃ h : T2 = T, ∀ u, HasType S [] .nil u A1 →
                ExtRel S (A2.tsubst1 u) (.app t u) (some T2) (h ▸ v)
          | some T1, some T2 =>
              ∃ h : .arr T1 T2 = T, ∀ u x,
                ExtRel S A1 u (some T1) x →
                ExtRel S (A2.tsubst1 u) (.app t u) (some T2) ((h ▸ v) x)
          | _, none => False
      | _, _, _ => False
termination_by tyMeasure A
decreasing_by
  all_goals simp only [tyMeasure, Ty.tsubst1, tyMeasure_tsubst]; omega

theorem ExtRel.hasType {S : Sig} {A : Ty 0 0} {t : Tm 0 0} {e : Option IRTy} {v : OptDenote e}
    (h : ExtRel S A t e v) : HasType S [] .nil t A := by
  cases e with
  | none => unfold ExtRel at h; exact h
  | some T => unfold ExtRel at h; exact h.1

/-- Mutual backward expansion (`CSteps` + `TmEq`) and type conversion (`TyEq`) for `ExtRel`. -/
private theorem extRel_expand_conv {S : Sig} (hSig : SigWf S) :
    ∀ (k : Nat),
      (∀ {A : Ty 0 0}, tyMeasure A ≤ k → ∀ {t t' : Tm 0 0} {e : Option IRTy} {v : OptDenote e},
        HasType S [] .nil t A → CSteps S t t' → TmEq S [] .nil t t' A →
        ExtRel S A t' e v → ExtRel S A t e v) ∧
      (∀ {A B : Ty 0 0}, tyMeasure A ≤ k → TyEq S [] .nil A B →
        ∀ {t : Tm 0 0} {e : Option IRTy} {v : OptDenote e},
          ExtRel S A t e v → ExtRel S B t e v)
  | 0 =>
      ⟨fun {A} hle => by cases A <;> simp [tyMeasure] at hle,
       fun {A B} hle => by cases A <;> simp [tyMeasure] at hle⟩
  | k + 1 =>
      let ⟨ihExp, ihConv⟩ := extRel_expand_conv hSig k
      ⟨fun {A} hle {t t'} {e} {v} ht hsteps hteq hrel => by
        cases e with
        | none => unfold ExtRel; exact ht
        | some T =>
            unfold ExtRel at hrel ⊢
            refine ⟨ht, ?_⟩
            cases A with
            | empty | pathP _ _ _ => exact hrel.2
            | unit =>
                cases T with
                | unit => exact ⟨hsteps.trans hrel.2.1, hteq.trans hrel.2.2⟩
                | _ => exact hrel.2
            | bool =>
                cases T with
                | bool => exact ⟨hsteps.trans hrel.2.1, hteq.trans hrel.2.2⟩
                | _ => exact hrel.2
            | nat =>
                cases T with
                | nat => exact ⟨hrel.2.1.expand hsteps, hteq.trans hrel.2.2⟩
                | _ => exact hrel.2
            | sum A1 A2 =>
                cases T with
                | sum _ _ =>
                    cases v with
                    | inl _ =>
                        obtain ⟨u, hst, heq, hu⟩ := hrel.2
                        exact ⟨u, hsteps.trans hst, hteq.trans heq, hu⟩
                    | inr _ =>
                        obtain ⟨u, hst, heq, hu⟩ := hrel.2
                        exact ⟨u, hsteps.trans hst, hteq.trans heq, hu⟩
                | _ => exact hrel.2
            | sigma A1 A2 =>
                dsimp only at hrel ⊢
                have hle1 : tyMeasure A1 ≤ k := by simp [tyMeasure] at hle; omega
                have hle2 : ∀ u, tyMeasure (A2.tsubst1 u) ≤ k := fun u => by
                  simp [tyMeasure, Ty.tsubst1, tyMeasure_tsubst] at hle ⊢; omega
                cases h1 : eraseTyOpt A1 with
                | none =>
                    rw [h1] at hrel
                    cases h2 : eraseTyOpt A2 with
                    | none => rw [h2] at hrel; exact hrel.2
                    | some T2 =>
                        rw [h2] at hrel
                        obtain ⟨rfl, hr⟩ := hrel.2
                        have hA2wf : TyWf S [] (.snoc .nil A1) A2 := (tyWf_inv_sigma (ht.tyWf hSig)).2
                        have hTyConv : TyEq S [] .nil (A2.tsubst1 (.fst t')) (A2.tsubst1 (.fst t)) :=
                          (TyEq.tsubst1_cong .nil hA2wf (.fst ht) (.fst_cong hteq)).sym
                        have hr' := ihConv (hle2 (.fst t')) hTyConv hr
                        exact ⟨rfl, ihExp (hle2 (.fst t)) (.snd ht) hsteps.snd (.snd_cong hteq) hr'⟩
                | some T1 =>
                    rw [h1] at hrel
                    cases h2 : eraseTyOpt A2 with
                    | none =>
                        rw [h2] at hrel
                        obtain ⟨rfl, hr⟩ := hrel.2
                        exact ⟨rfl, ihExp hle1 (.fst ht) hsteps.fst (.fst_cong hteq) hr⟩
                    | some T2 =>
                        rw [h2] at hrel
                        obtain ⟨rfl, t1, t2, hst, heq, h1r, h2r⟩ := hrel.2
                        exact ⟨rfl, t1, t2, hsteps.trans hst, hteq.trans heq, h1r, h2r⟩
            | pi A1 A2 =>
                dsimp only at hrel ⊢
                have hle2 : ∀ u, tyMeasure (A2.tsubst1 u) ≤ k := fun u => by
                  simp [tyMeasure, Ty.tsubst1, tyMeasure_tsubst] at hle ⊢; omega
                cases h1 : eraseTyOpt A1 with
                | none =>
                    rw [h1] at hrel
                    cases h2 : eraseTyOpt A2 with
                    | none => rw [h2] at hrel; exact hrel.2
                    | some T2 =>
                        rw [h2] at hrel
                        obtain ⟨rfl, hr⟩ := hrel.2
                        exact ⟨rfl, fun u hu =>
                          ihExp (hle2 u) (.app ht hu) hsteps.app (.app_cong hteq (.refl hu)) (hr u hu)⟩
                | some T1 =>
                    rw [h1] at hrel
                    cases h2 : eraseTyOpt A2 with
                    | none => rw [h2] at hrel; exact hrel.2
                    | some T2 =>
                        rw [h2] at hrel
                        obtain ⟨rfl, hr⟩ := hrel.2
                        exact ⟨rfl, fun u x hux =>
                          ihExp (hle2 u) (.app ht hux.hasType) hsteps.app
                            (.app_cong hteq (.refl hux.hasType)) (hr u x hux)⟩,
       fun {A B} hle hAB {t} {e} {v} hrel => by
        cases e with
        | none =>
            unfold ExtRel at hrel ⊢
            exact .conv hrel hAB
        | some T =>
            unfold ExtRel at hrel ⊢
            have htB : HasType S [] .nil t B := .conv hrel.1 hAB
            refine ⟨htB, ?_⟩
            cases A with
            | empty | pathP _ _ _ => exact False.elim hrel.2
            | unit =>
                have hB : B = .unit := by
                  have hinj := tyEq_sameHead hAB
                  cases B <;> first | rfl | exact False.elim hinj
                subst hB; exact hrel.2
            | bool =>
                have hB : B = .bool := by
                  have hinj := tyEq_sameHead hAB
                  cases B <;> first | rfl | exact False.elim hinj
                subst hB; exact hrel.2
            | nat =>
                have hB : B = .nat := by
                  have hinj := tyEq_sameHead hAB
                  cases B <;> first | rfl | exact False.elim hinj
                subst hB; exact hrel.2
            | sum A1 A2 =>
                cases B with
                | sum B1 B2 =>
                    obtain ⟨h1, h2⟩ := hAB.sum_inj hSig
                    have hle1 : tyMeasure A1 ≤ k := by simp [tyMeasure] at hle; omega
                    have hle2 : tyMeasure A2 ≤ k := by simp [tyMeasure] at hle; omega
                    have he1 : eraseTyOpt A1 = eraseTyOpt B1 := eraseTyOpt_tyEq h1
                    have he2 : eraseTyOpt A2 = eraseTyOpt B2 := eraseTyOpt_tyEq h2
                    cases T with
                    | sum T1 T2 =>
                        cases v with
                        | inl v1 =>
                            obtain ⟨u, hst, heq, hu⟩ := hrel.2
                            refine ⟨u, hst, heq.conv hAB, ?_⟩
                            rw [← he1]
                            cases hea : eraseTyOpt A1 with
                            | none =>
                                rw [hea] at hu
                                exact ⟨hu.1, .conv hu.2 h1⟩
                            | some T1' =>
                                rw [hea] at hu
                                obtain ⟨rfl, hru⟩ := hu
                                exact ⟨rfl, ihConv hle1 h1 hru⟩
                        | inr v2 =>
                            obtain ⟨u, hst, heq, hu⟩ := hrel.2
                            refine ⟨u, hst, heq.conv hAB, ?_⟩
                            rw [← he2]
                            cases heb : eraseTyOpt A2 with
                            | none =>
                                rw [heb] at hu
                                exact ⟨hu.1, .conv hu.2 h2⟩
                            | some T2' =>
                                rw [heb] at hu
                                obtain ⟨rfl, hru⟩ := hu
                                exact ⟨rfl, ihConv hle2 h2 hru⟩
                    | _ => exact False.elim hrel.2
                | empty | unit | bool | nat | pi _ _ | sigma _ _ | pathP _ _ _ =>
                    exact False.elim (tyEq_sameHead hAB)
            | sigma A1 A2 =>
                cases B with
                | sigma B1 B2 =>
                    obtain ⟨h1, h2⟩ := hAB.sigma_inj hSig
                    have hle1 : tyMeasure A1 ≤ k := by simp [tyMeasure] at hle; omega
                    have hle2 : ∀ u, tyMeasure (A2.tsubst1 u) ≤ k := fun u => by
                      simp [tyMeasure, Ty.tsubst1, tyMeasure_tsubst] at hle ⊢; omega
                    have he1 : eraseTyOpt A1 = eraseTyOpt B1 := eraseTyOpt_tyEq h1
                    have he2 : eraseTyOpt A2 = eraseTyOpt B2 := eraseTyOpt_tyEq h2
                    dsimp only at hrel ⊢
                    rw [← he1, ← he2]
                    cases hea : eraseTyOpt A1 with
                    | none =>
                        rw [hea] at hrel
                        cases heb : eraseTyOpt A2 with
                        | none => rw [heb] at hrel; exact hrel.2
                        | some T2 =>
                            rw [heb] at hrel
                            obtain ⟨rfl, hr⟩ := hrel.2
                            have h2sub : TyEq S [] .nil (A2.tsubst1 (.fst t)) (B2.tsubst1 (.fst t)) :=
                              h2.tsubst1 .nil (.fst hrel.1)
                            exact ⟨rfl, ihConv (hle2 (.fst t)) h2sub hr⟩
                    | some T1 =>
                        rw [hea] at hrel
                        cases heb : eraseTyOpt A2 with
                        | none =>
                            rw [heb] at hrel
                            obtain ⟨rfl, hr⟩ := hrel.2
                            exact ⟨rfl, ihConv hle1 h1 hr⟩
                        | some T2 =>
                            rw [heb] at hrel
                            obtain ⟨rfl, t1, t2, hst, heq, h1r, h2r⟩ := hrel.2
                            have h2sub : TyEq S [] .nil (A2.tsubst1 t1) (B2.tsubst1 t1) :=
                              h2.tsubst1 .nil h1r.hasType
                            exact ⟨rfl, t1, t2, hst, heq.conv hAB,
                              ihConv hle1 h1 h1r, ihConv (hle2 t1) h2sub h2r⟩
                | empty | unit | bool | nat | sum _ _ | pi _ _ | pathP _ _ _ =>
                    exact False.elim (tyEq_sameHead hAB)
            | pi A1 A2 =>
                cases B with
                | pi B1 B2 =>
                    obtain ⟨h1, h2⟩ := hAB.pi_inj hSig
                    have hleB1 : tyMeasure B1 ≤ k := by
                      rw [← tyMeasure_tyEq h1]; simp [tyMeasure] at hle; omega
                    have hle2 : ∀ u, tyMeasure (A2.tsubst1 u) ≤ k := fun u => by
                      simp [tyMeasure, Ty.tsubst1, tyMeasure_tsubst] at hle ⊢; omega
                    have he1 : eraseTyOpt A1 = eraseTyOpt B1 := eraseTyOpt_tyEq h1
                    have he2 : eraseTyOpt A2 = eraseTyOpt B2 := eraseTyOpt_tyEq h2
                    dsimp only at hrel ⊢
                    rw [← he1, ← he2]
                    cases hea : eraseTyOpt A1 with
                    | none =>
                        rw [hea] at hrel
                        cases heb : eraseTyOpt A2 with
                        | none => rw [heb] at hrel; exact hrel.2
                        | some T2 =>
                            rw [heb] at hrel
                            obtain ⟨rfl, hr⟩ := hrel.2
                            refine ⟨rfl, fun u huB => ?_⟩
                            have huA : HasType S [] .nil u A1 := .conv huB h1.sym
                            have h2sub : TyEq S [] .nil (A2.tsubst1 u) (B2.tsubst1 u) :=
                              h2.tsubst1 .nil huA
                            exact ihConv (hle2 u) h2sub (hr u huA)
                    | some T1 =>
                        rw [hea] at hrel
                        cases heb : eraseTyOpt A2 with
                        | none => rw [heb] at hrel; exact hrel.2
                        | some T2 =>
                            rw [heb] at hrel
                            obtain ⟨rfl, hr⟩ := hrel.2
                            refine ⟨rfl, fun u x huxB => ?_⟩
                            have huxA := ihConv hleB1 h1.sym huxB
                            have h2sub : TyEq S [] .nil (A2.tsubst1 u) (B2.tsubst1 u) :=
                              h2.tsubst1 .nil huxA.hasType
                            exact ihConv (hle2 u) h2sub (hr u x huxA)
                | empty | unit | bool | nat | sum _ _ | sigma _ _ | pathP _ _ _ =>
                    exact False.elim (tyEq_sameHead hAB)⟩

theorem ExtRel.expand {S : Sig} (hSig : SigWf S) {A : Ty 0 0} {t t' : Tm 0 0}
    {e : Option IRTy} {v : OptDenote e}
    (ht : HasType S [] .nil t A) (hsteps : CSteps S t t') (hteq : TmEq S [] .nil t t' A)
    (hrel : ExtRel S A t' e v) : ExtRel S A t e v :=
  (extRel_expand_conv hSig (tyMeasure A)).1 (Nat.le_refl _) ht hsteps hteq hrel

theorem ExtRel.conv {S : Sig} (hSig : SigWf S) {A B : Ty 0 0} (hAB : TyEq S [] .nil A B)
    {t : Tm 0 0} {e : Option IRTy} {v : OptDenote e}
    (hrel : ExtRel S A t e v) : ExtRel S B t e v :=
  (extRel_expand_conv hSig (tyMeasure A)).2 (Nat.le_refl _) hAB hrel

/-- Every canonical `Rep D t h` value belongs to `ExtRel S D.toTy t (some D.toIR) h`. -/
theorem Rep.extRel {S : Sig} :
    ∀ {D : DataTy} {t : Tm 0 0} {h : HostTy D},
      Rep D t h → ExtRel S D.toTy t (some D.toIR) h
  | .unit, _, _, .unit => by
      unfold ExtRel
      exact ⟨.tt .nil, .refl, .refl (.tt .nil)⟩
  | .bool, _, _, .bTrue => by
      unfold ExtRel
      exact ⟨.true .nil, .refl, .refl (.true .nil)⟩
  | .bool, _, _, .bFalse => by
      unfold ExtRel
      exact ⟨.false .nil, .refl, .refl (.false .nil)⟩
  | .nat, _, _, .zero => by
      unfold ExtRel
      exact ⟨.zero .nil, .zero .refl, .refl (.zero .nil)⟩
  | .nat, _, _, .succ hr => by
      have ih := hr.extRel (S := S)
      unfold ExtRel at ih ⊢
      exact ⟨.succ ih.1, .succ .refl ih.2.1, .succ_cong ih.2.2⟩
  | .pair A B, _, _, .pair ha hb => by
      have iha := ha.extRel (S := S)
      have ihb := hb.extRel (S := S)
      have hpair := (Rep.pair ha hb).hasType (S := S)
      unfold ExtRel
      refine ⟨hpair, ?_⟩
      simp only [DataTy.toTy, DataTy.toIR, eraseTyOpt_dataTy]
      refine ⟨trivial, _, _, .refl, .refl hpair, ?_, ?_⟩
      · exact iha
      · rw [Ty.tsubst1, DataTy.toTy_tsubst]; exact ihb
  | .sum A B, _, _, .inl ha => by
      have iha := ha.extRel (S := S)
      have hinl := (Rep.inl (B := B) ha).hasType (S := S)
      unfold ExtRel
      refine ⟨hinl, _, .refl, .refl hinl, ?_⟩
      simp only [eraseTyOpt_dataTy]
      refine ⟨trivial, ?_⟩
      exact iha
  | .sum A B, _, _, .inr hb => by
      have ihb := hb.extRel (S := S)
      have hinr := (Rep.inr (A := A) hb).hasType (S := S)
      unfold ExtRel
      refine ⟨hinr, _, .refl, .refl hinr, ?_⟩
      simp only [eraseTyOpt_dataTy]
      refine ⟨trivial, ?_⟩
      exact ihb

/-- Extract canonical `BigEval` + `TmEq` + `Rep` from `ExtRel` at any observable `DataTy`. -/
theorem ExtRel.toData {S : Sig} :
    ∀ (D : DataTy) {t : Tm 0 0} {h : HostTy D},
      ExtRel S D.toTy t (some D.toIR) h →
      BigEval S D t (D.reify h) ∧ TmEq S [] .nil t (D.reify h) D.toTy ∧ Rep D (D.reify h) h
  | .unit, t, (), hr => by
      unfold ExtRel at hr
      exact ⟨.unit hr.2.1, hr.2.2, .unit⟩
  | .bool, t, true, hr => by
      unfold ExtRel at hr
      exact ⟨.bTrue hr.2.1, hr.2.2, .bTrue⟩
  | .bool, t, false, hr => by
      unfold ExtRel at hr
      exact ⟨.bFalse hr.2.1, hr.2.2, .bFalse⟩
  | .nat, t, n, hr => by
      unfold ExtRel at hr
      exact ⟨hr.2.1, hr.2.2, Rep.reifyNat n⟩
  | .pair A B, t, (a, b), hr => by
      unfold ExtRel at hr
      simp only [DataTy.toTy, DataTy.toIR, eraseTyOpt_dataTy] at hr
      obtain ⟨_, _, t1, t2, hst, heq, hr1, hr2⟩ := hr
      rw [Ty.tsubst1, DataTy.toTy_tsubst] at hr2
      obtain ⟨hb1, heq1, hrep1⟩ := ExtRel.toData A hr1
      obtain ⟨hb2, heq2, hrep2⟩ := ExtRel.toData B hr2
      have hA := A.toTy_wf (S := S) (d := 0) (n := 0) (Φ := []) .nil
      have hB := B.toTy_wf (S := S) (d := 0) (n := 1) (Φ := []) (.snoc .nil hA)
      have heq2' : TmEq S [] .nil t2 (B.reify b) (B.toTy.tsubst1 t1) := by
        rw [Ty.tsubst1, DataTy.toTy_tsubst]; exact heq2
      exact ⟨.pair hst hb1 hb2, heq.trans (.pair_cong hA hB heq1 heq2'), .pair hrep1 hrep2⟩
  | .sum A B, t, .inl a, hr => by
      unfold ExtRel at hr
      obtain ⟨_, u, hst, heq, hu⟩ := hr
      simp only [eraseTyOpt_dataTy] at hu
      obtain ⟨_, hru⟩ := hu
      obtain ⟨hbu, hequ, hrepu⟩ := ExtRel.toData A hru
      exact ⟨.inl hst hbu, heq.trans (.inl_cong (A.toTy_wf .nil) (B.toTy_wf .nil) hequ), .inl hrepu⟩
  | .sum A B, t, .inr b, hr => by
      unfold ExtRel at hr
      obtain ⟨_, u, hst, heq, hu⟩ := hr
      simp only [eraseTyOpt_dataTy] at hu
      obtain ⟨_, hru⟩ := hu
      obtain ⟨hbu, hequ, hrepu⟩ := ExtRel.toData B hru
      exact ⟨.inr hst hbu, heq.trans (.inr_cong (A.toTy_wf .nil) (B.toTy_wf .nil) hequ), .inr hrepu⟩

/-! ### Stage 1 `com`/`fhcom` Refutable-Tube (`coe`) Elimination Theorems -/

private theorem dsub_lift_single_comp_wk1 (r : Dim 0) :
    DSub.comp (DSub.lift (DSub.single r)) (DSub.wk1 (d := 0)) = DSub.id := by
  funext i
  refine Fin.cases rfl (fun j => Fin.elim0 j) i

private theorem fhcom_nat_extRel {S : Sig} (hSig : SigWf S) {r r' : Dim 0} {φ : Cof 0}
    (href : isRefutable0 φ = true) :
    ∀ {k : Nat} {t : Tm 1 0} {b : Tm 0 0},
      HasType S [φ.dshift] .nil t .nat →
      ExtRel S .nat b (some .nat) k →
      ExtRel S .nat (.fhcom .nat r r' φ t b) (some .nat) k
  | 0, t, b, ht, hrel => by
      have hbot : CofEntails (d := 0) [φ] .cbot := isRefutable0_sound href
      have hbotD : CofEntails (d := 1) [φ.dshift] .cbot := hbot.dshift
      unfold ExtRel at hrel ⊢
      obtain ⟨hb, hbig, hbeq⟩ := hrel
      cases hbig with
      | zero hst =>
          have hcap : TmEq S [φ] .nil (t.dsubst1 r) b .nat :=
            .absurd hbot (HasType.dsubst1_face (Φ := []) (Γ := .nil) ht r) (hb.faceCons _)
          have hfhTy : HasType S [] .nil (.fhcom .nat r r' φ t b) .nat :=
            .fhcom rfl (.nat .nil) ht hb hcap
          have hfhSt : CSteps S (.fhcom .nat r r' φ t b) .zero :=
            (CSteps.fhcom_cap hst).trans (.single (.fhcom_zero href))
          have hfhEq : TmEq S [] .nil (.fhcom .nat r r' φ t b) .zero .nat :=
            TmEq.fhcom_zero ht hb (.absurd hbotD ht (.zero .nil)) hbeq
          exact ⟨hfhTy, .zero hfhSt, hfhEq⟩
  | k + 1, t, b, ht, hrel => by
      have hbot : CofEntails (d := 0) [φ] .cbot := isRefutable0_sound href
      have hbotD : CofEntails (d := 1) [φ.dshift] .cbot := hbot.dshift
      unfold ExtRel at hrel ⊢
      obtain ⟨hb, hbig, hbeq⟩ := hrel
      cases hbig with
      | @succ _ u _ hst hbu =>
          obtain ⟨hbst, htsucc⟩ := hst.preserves hSig hb
          obtain ⟨hu, _⟩ := htsucc.inv_succ hSig
          have hueq := hbu.tmEq_nat hSig hu
          have hcap : TmEq S [φ] .nil (t.dsubst1 r) b .nat :=
            .absurd hbot (HasType.dsubst1_face (Φ := []) (Γ := .nil) ht r) (hb.faceCons _)
          have hfhTy : HasType S [] .nil (.fhcom .nat r r' φ t b) .nat :=
            .fhcom rfl (.nat .nil) ht hb hcap
          have hAbortTy : HasType S [φ.dshift] .nil .abort .nat := .abort hbotD (.nat .nil)
          have hSubRel := fhcom_nat_extRel hSig (r := r) (r' := r') href (k := k) hAbortTy (by
            unfold ExtRel; exact ⟨hu, hbu, hueq⟩)
          unfold ExtRel at hSubRel
          have hfhSt : CSteps S (.fhcom .nat r r' φ t b) (.succ (.fhcom .nat r r' φ .abort u)) :=
            (CSteps.fhcom_cap hst).trans (.single (.fhcom_succ href))
          have htEq : TmEq S [φ.dshift] .nil t (.succ .abort) .nat :=
            .absurd hbotD ht (.succ hAbortTy)
          have hcap0 : TmEq S [φ] .nil (Tm.abort.dsubst1 r) u .nat :=
            .absurd hbot (.abort hbot (.nat .nil)) (hu.faceCons _)
          have hfhEq1 : TmEq S [] .nil (.fhcom .nat r r' φ t b)
              (.succ (.fhcom .nat r r' φ .abort u)) .nat :=
            TmEq.fhcom_succ ht hAbortTy htEq hb hu hbst hcap hcap0
          exact ⟨hfhTy, .succ hfhSt hSubRel.2.1, hfhEq1.trans (.succ_cong hSubRel.2.2)⟩

private theorem com_refutable_extRel_aux {S : Sig} (hSig : SigWf S) :
    ∀ (k : Nat) {A : Ty 1 0}, tyMeasure A ≤ k →
      ∀ {r r' : Dim 0} {φ : Cof 0}, isRefutable0 φ = true →
      ∀ {t : Tm 1 0} {b : Tm 0 0} {e : Option IRTy} {v : OptDenote e},
        TyWf S [] .nil A →
        HasType S [φ.dshift] .nil t A →
        ExtRel S (A.dsubst1 r) b e v →
        ExtRel S (A.dsubst1 r') (.com A r r' φ t b) e v
  | 0, A, hle, _, _, _, _, _, _, _, _, _, _, _ => by cases A <;> simp [tyMeasure] at hle
  | k + 1, A, hle, r, r', φ, href, t, b, e, v, hA, ht, hrel => by
      have hbot : CofEntails (d := 0) [φ] .cbot := isRefutable0_sound href
      have hbotD : CofEntails (d := 1) [φ.dshift] .cbot := hbot.dshift
      have hb : HasType S [] .nil b (A.dsubst1 r) := hrel.hasType
      have hcap : TmEq S [φ] .nil (t.dsubst1 r) b (A.dsubst1 r) :=
        .absurd hbot (HasType.dsubst1_face (Φ := []) (Γ := .nil) ht r) (hb.faceCons _)
      have hcomTy : HasType S [] .nil (.com A r r' φ t b) (A.dsubst1 r') :=
        .com hA ht hb hcap
      cases e with
      | none => unfold ExtRel; exact hcomTy
      | some T =>
          cases A with
          | empty | pathP _ _ _ =>
              unfold ExtRel at hrel
              exact False.elim hrel.2
          | unit =>
              unfold ExtRel at hrel ⊢
              cases T with
              | unit =>
                  cases v
                  exact ⟨hcomTy, .single .com_unit, TmEq.com_unit ht hb hcap⟩
              | _ => exact False.elim hrel.2
          | bool =>
              unfold ExtRel at hrel ⊢
              cases T with
              | bool =>
                  obtain ⟨_, hst, heq⟩ := hrel
                  have hcomFh : CStep S (.com .bool r r' φ t b) (.fhcom .bool r r' φ t b) :=
                    .com_fhcom (A := .bool) rfl
                  have hcomFhEq : TmEq S [] .nil (.com .bool r r' φ t b) (.fhcom .bool r r' φ t b) .bool :=
                    TmEq.com_fhcom (A := .bool) rfl (.bool .nil) ht hb hcap
                  cases v with
                  | true =>
                      have hfhSt : CSteps S (.com .bool r r' φ t b) .true :=
                        .step hcomFh ((CSteps.fhcom_cap hst).trans (.single (.fhcom_true href)))
                      have hfhEq : TmEq S [] .nil (.fhcom .bool r r' φ t b) .true .bool :=
                        TmEq.fhcom_true ht hb (.absurd hbotD ht (.true .nil)) heq
                      exact ⟨hcomTy, hfhSt, hcomFhEq.trans hfhEq⟩
                  | false =>
                      have hfhSt : CSteps S (.com .bool r r' φ t b) .false :=
                        .step hcomFh ((CSteps.fhcom_cap hst).trans (.single (.fhcom_false href)))
                      have hfhEq : TmEq S [] .nil (.fhcom .bool r r' φ t b) .false .bool :=
                        TmEq.fhcom_false ht hb (.absurd hbotD ht (.false .nil)) heq
                      exact ⟨hcomTy, hfhSt, hcomFhEq.trans hfhEq⟩
              | _ => exact False.elim hrel.2
          | nat =>
              cases T with
              | nat =>
                  have hfhRel := fhcom_nat_extRel hSig href (r := r) (r' := r') ht hrel
                  have hcomFh : CStep S (.com .nat r r' φ t b) (.fhcom .nat r r' φ t b) :=
                    .com_fhcom (A := .nat) rfl
                  have hcomFhEq : TmEq S [] .nil (.com .nat r r' φ t b) (.fhcom .nat r r' φ t b) .nat :=
                    TmEq.com_fhcom (A := .nat) rfl (.nat .nil) ht hb hcap
                  exact ExtRel.expand hSig hcomTy (.single hcomFh) hcomFhEq hfhRel
              | _ => unfold ExtRel at hrel; exact False.elim hrel.2
          | sum A1 A2 =>
              obtain ⟨hA1, hA2⟩ := tyWf_inv_sum hA
              have hle1 : tyMeasure A1 ≤ k := by simp [tyMeasure] at hle; omega
              have hle2 : tyMeasure A2 ≤ k := by simp [tyMeasure] at hle; omega
              unfold ExtRel at hrel ⊢
              cases T with
              | sum T1 T2 =>
                  refine ⟨hcomTy, ?_⟩
                  cases v with
                  | inl v1 =>
                      obtain ⟨_, u, hst, heq, hu⟩ := hrel
                      have hAbort1 : HasType S [φ.dshift] .nil .abort A1 := .abort hbotD (hA1.faceCons _)
                      have htEq : TmEq S [φ.dshift] .nil t (.inl .abort) (.sum A1 A2) :=
                        .absurd hbotD ht (.inl (hA1.faceCons _) (hA2.faceCons _) hAbort1)
                      have hStepAll : CSteps S (.com (.sum A1 A2) r r' φ t b) (.inl (.com A1 r r' φ .abort u)) :=
                        (CSteps.com_cap hst).trans (.single (.com_sum_inl href))
                      have huTy : HasType S [] .nil u (A1.dsubst1 r) := by
                        have hInlTy := (heq.hasTypes hSig).2
                        obtain ⟨_, _, _, _, hu0, hSumEq⟩ := hInlTy.inv_inl hSig
                        exact .conv hu0 (hSumEq.sum_inj hSig).1
                      have hcap0 : TmEq S [φ] .nil (Tm.abort.dsubst1 r) u (A1.dsubst1 r) :=
                        .absurd hbot (.abort hbot ((hA1.dsubst1 r).faceCons _)) (huTy.faceCons _)
                      have hEqAll : TmEq S [] .nil (.com (.sum A1 A2) r r' φ t b)
                          (.inl (.com A1 r r' φ .abort u)) (.sum (A1.dsubst1 r') (A2.dsubst1 r')) :=
                        TmEq.com_sum_inl hA1 hA2 ht hAbort1 htEq hb huTy heq hcap hcap0
                      refine ⟨.com A1 r r' φ .abort u, hStepAll, hEqAll, ?_⟩
                      simp only [eraseTyOpt_dsubst] at hu ⊢
                      cases he1 : eraseTyOpt A1 with
                      | none =>
                          rw [he1] at hu
                          exact ⟨hu.1, .com hA1 hAbort1 hu.2 hcap0⟩
                      | some T1' =>
                          rw [he1] at hu
                          obtain ⟨rfl, hru⟩ := hu
                          exact ⟨rfl, com_refutable_extRel_aux hSig k hle1 href hA1 hAbort1 hru⟩
                  | inr v2 =>
                      obtain ⟨_, u, hst, heq, hu⟩ := hrel
                      have hAbort2 : HasType S [φ.dshift] .nil .abort A2 := .abort hbotD (hA2.faceCons _)
                      have htEq : TmEq S [φ.dshift] .nil t (.inr .abort) (.sum A1 A2) :=
                        .absurd hbotD ht (.inr (hA1.faceCons _) (hA2.faceCons _) hAbort2)
                      have hStepAll : CSteps S (.com (.sum A1 A2) r r' φ t b) (.inr (.com A2 r r' φ .abort u)) :=
                        (CSteps.com_cap hst).trans (.single (.com_sum_inr href))
                      have huTy : HasType S [] .nil u (A2.dsubst1 r) := by
                        have hInrTy := (heq.hasTypes hSig).2
                        obtain ⟨_, _, _, _, hu0, hSumEq⟩ := hInrTy.inv_inr hSig
                        exact .conv hu0 (hSumEq.sum_inj hSig).2
                      have hcap0 : TmEq S [φ] .nil (Tm.abort.dsubst1 r) u (A2.dsubst1 r) :=
                        .absurd hbot (.abort hbot ((hA2.dsubst1 r).faceCons _)) (huTy.faceCons _)
                      have hEqAll : TmEq S [] .nil (.com (.sum A1 A2) r r' φ t b)
                          (.inr (.com A2 r r' φ .abort u)) (.sum (A1.dsubst1 r') (A2.dsubst1 r')) :=
                        TmEq.com_sum_inr hA1 hA2 ht hAbort2 htEq hb huTy heq hcap hcap0
                      refine ⟨.com A2 r r' φ .abort u, hStepAll, hEqAll, ?_⟩
                      simp only [eraseTyOpt_dsubst] at hu ⊢
                      cases he2 : eraseTyOpt A2 with
                      | none =>
                          rw [he2] at hu
                          exact ⟨hu.1, .com hA2 hAbort2 hu.2 hcap0⟩
                      | some T2' =>
                          rw [he2] at hu
                          obtain ⟨rfl, hru⟩ := hu
                          exact ⟨rfl, com_refutable_extRel_aux hSig k hle2 href hA2 hAbort2 hru⟩
              | _ => exact False.elim hrel.2
          | sigma A1 A2 =>
              obtain ⟨hA1, hA2⟩ := tyWf_inv_sigma hA
              have hle1 : tyMeasure A1 ≤ k := by simp [tyMeasure] at hle; omega
              have hEqSig : TmEq S [] .nil (.com (.sigma A1 A2) r r' φ t b)
                  (comSigmaReduct A1 A2 r r' φ t b) (.sigma (A1.dsubst1 r') (A2.dsubst1 r')) :=
                TmEq.com_sigma hA1 hA2 ht hb hcap
              have hRedTy := (hEqSig.hasTypes hSig).2
              unfold comSigmaReduct at hEqSig hRedTy
              dsimp only at hEqSig hRedTy
              let fstFill : Tm 1 0 :=
                .com (A1.dsubst DSub.wk1) r.dshift (.var 0) φ.dshift (.fst (t.dsubst DSub.wk1)) (.fst b.dshift)
              let p1 : Tm 0 0 := .com A1 r r' φ (.fst t) (.fst b)
              let p2 : Tm 0 0 := .com (A2.tsubst1 fstFill) r r' φ (.snd t) (.snd b)
              obtain ⟨_, _, _, _, hp1_0, hp2_0, hPairEq⟩ := hRedTy.inv_pair hSig
              obtain ⟨hP1Ty, hP2Ty⟩ := hPairEq.sigma_inj hSig
              have hp1 : HasType S [] .nil p1 (A1.dsubst1 r') := .conv hp1_0 hP1Ty
              have hp2 : HasType S [] .nil p2 ((A2.dsubst1 r').tsubst1 p1) :=
                .conv hp2_0 (hP2Ty.tsubst1 .nil hp1_0)
              obtain ⟨hA2Fill, hSndT, _, _, hA2Fill_r'⟩ := hp2.inv_com hSig
              have hle2 : tyMeasure (A2.tsubst1 fstFill) ≤ k := by
                simp [tyMeasure, Ty.tsubst1, tyMeasure_tsubst] at hle ⊢; omega
              have hFstFill_r : fstFill.dsubst1 r = .com A1 r r φ (.fst t) (.fst b) := by
                simp only [fstFill, Tm.dsubst1, Tm.dsubst, Ty.dsubst_comp, Tm.dsubst_comp,
                  dsub_lift_single_comp_wk1, Ty.dsubst_id, Tm.dsubst_id,
                  Dim.dshift, DSub.single_shift, Cof.dsubst1_dshift, Dim.subst, DSub.single, Fin.cases_zero]
                cases r with
                | zero | one => rfl
                | var i => exact Fin.elim0 i
              have hFstFillEq_r : TmEq S [] .nil (fstFill.dsubst1 r) (.fst b) (A1.dsubst1 r) := by
                rw [hFstFill_r]
                exact TmEq.com_refl (.refl r) hA1 (.fst ht) (.fst hb) (.fst_cong hcap)
              have hA2r : TyWf S [] (.snoc .nil (A1.dsubst1 r)) (A2.dsubst1 r) :=
                hA2.dsubst (DSub.single r)
              have hA2Fill_r_eq : TyEq S [] .nil ((A2.dsubst1 r).tsubst1 (.fst b))
                  ((A2.tsubst1 fstFill).dsubst1 r) := by
                simp only [Ty.dsubst1]
                rw [Ty.tsubst1_dsubst]
                exact TyEq.tsubst1_cong .nil hA2r (.fst hb) hFstFillEq_r.sym
              have hP1Rel : ∀ {T1 : IRTy} {v1 : T1.denote},
                  ExtRel S (A1.dsubst1 r) (.fst b) (some T1) v1 →
                  ExtRel S (A1.dsubst1 r') p1 (some T1) v1 :=
                fun h1 => com_refutable_extRel_aux hSig k hle1 href hA1 (.fst ht) h1
              have hP2Rel : ∀ {T2 : IRTy} {v2 : T2.denote},
                  ExtRel S ((A2.dsubst1 r).tsubst1 (.fst b)) (.snd b) (some T2) v2 →
                  ExtRel S ((A2.dsubst1 r').tsubst1 p1) p2 (some T2) v2 := fun h2 =>
                ExtRel.conv hSig hA2Fill_r'
                  (com_refutable_extRel_aux hSig k hle2 href hA2Fill hSndT
                    (ExtRel.conv hSig hA2Fill_r_eq h2))
              unfold ExtRel at hrel ⊢
              refine ⟨hcomTy, ?_⟩
              simp only [Ty.dsubst1, Ty.dsubst, eraseTyOpt_dsubst] at hrel ⊢
              cases he1 : eraseTyOpt A1 with
              | none =>
                  rw [he1] at hrel
                  cases he2 : eraseTyOpt A2 with
                  | none => rw [he2] at hrel; exact False.elim hrel.2
                  | some T2 =>
                      rw [he2] at hrel
                      obtain ⟨rfl, hr2⟩ := hrel.2
                      refine ⟨rfl, ?_⟩
                      have hp2Rel := hP2Rel hr2
                      have hA1r' : TyWf S [] .nil (A1.dsubst1 r') := hA1.dsubst (DSub.single r')
                      have hA2r' : TyWf S [] (.snoc .nil (A1.dsubst1 r')) (A2.dsubst1 r') :=
                        hA2.dsubst (DSub.single r')
                      have hFstComEq : TmEq S [] .nil (.fst (.com (.sigma A1 A2) r r' φ t b)) p1 (A1.dsubst1 r') :=
                        (TmEq.fst_cong hEqSig).trans (TmEq.sigma_fst_beta hA1r' hA2r' hp1 hp2)
                      have hSndTyEq : TyEq S [] .nil ((A2.dsubst1 r').tsubst1 p1)
                          ((A2.dsubst1 r').tsubst1 (.fst (.com (.sigma A1 A2) r r' φ t b))) :=
                        (TyEq.tsubst1_cong .nil hA2r' (.fst hcomTy) hFstComEq).sym
                      have hSndSt : CSteps S (.snd (.com (.sigma A1 A2) r r' φ t b)) p2 :=
                        (CSteps.snd (.single .com_sigma)).trans (.single .sigma_snd)
                      have hSndEq : TmEq S [] .nil (.snd (.com (.sigma A1 A2) r r' φ t b)) p2
                          ((A2.dsubst1 r').tsubst1 (.fst (.com (.sigma A1 A2) r r' φ t b))) :=
                        (TmEq.snd_cong hEqSig).trans
                          ((TmEq.sigma_snd_beta hA1r' hA2r' hp1 hp2).conv
                            ((TyEq.tsubst1_cong .nil hA2r' (.fst (.pair hA1r' hA2r' hp1 hp2))
                              (TmEq.sigma_fst_beta hA1r' hA2r' hp1 hp2)).sym.trans
                                (TyEq.tsubst1_cong .nil hA2r' (.fst hcomTy) (.fst_cong hEqSig)).sym))
                      exact ExtRel.expand hSig (.snd hcomTy) hSndSt hSndEq (ExtRel.conv hSig hSndTyEq hp2Rel)
              | some T1 =>
                  rw [he1] at hrel
                  cases he2 : eraseTyOpt A2 with
                  | none =>
                      rw [he2] at hrel
                      obtain ⟨rfl, hr1⟩ := hrel.2
                      refine ⟨rfl, ?_⟩
                      have hp1Rel := hP1Rel hr1
                      have hA1r' : TyWf S [] .nil (A1.dsubst1 r') := hA1.dsubst (DSub.single r')
                      have hA2r' : TyWf S [] (.snoc .nil (A1.dsubst1 r')) (A2.dsubst1 r') :=
                        hA2.dsubst (DSub.single r')
                      have hFstSt : CSteps S (.fst (.com (.sigma A1 A2) r r' φ t b)) p1 :=
                        (CSteps.fst (.single .com_sigma)).trans (.single .sigma_fst)
                      have hFstEq : TmEq S [] .nil (.fst (.com (.sigma A1 A2) r r' φ t b)) p1 (A1.dsubst1 r') :=
                        (TmEq.fst_cong hEqSig).trans (TmEq.sigma_fst_beta hA1r' hA2r' hp1 hp2)
                      exact ExtRel.expand hSig (.fst hcomTy) hFstSt hFstEq hp1Rel
                  | some T2 =>
                      rw [he2] at hrel
                      obtain ⟨rfl, t1, t2, hst, heq, hr1, hr2⟩ := hrel.2
                      have hA1r : TyWf S [] .nil (A1.dsubst1 r) := hA1.dsubst (DSub.single r)
                      have hFstSt_b : CSteps S (.fst b) t1 := (CSteps.fst hst).trans (.single .sigma_fst)
                      have hFstEq_b : TmEq S [] .nil (.fst b) t1 (A1.dsubst1 r) :=
                        (TmEq.fst_cong heq).trans (TmEq.sigma_fst_beta hA1r hA2r hr1.hasType hr2.hasType)
                      have hFstRel_b : ExtRel S (A1.dsubst1 r) (.fst b) (some T1) v.1 :=
                        ExtRel.expand hSig (.fst hb) hFstSt_b hFstEq_b hr1
                      have hSndSt_b : CSteps S (.snd b) t2 := (CSteps.snd hst).trans (.single .sigma_snd)
                      have hTyConv_b1 :=
                        (TyEq.tsubst1_cong .nil hA2r (.fst (.pair hA1r hA2r hr1.hasType hr2.hasType))
                          (TmEq.sigma_fst_beta hA1r hA2r hr1.hasType hr2.hasType)).sym
                      have hTyConv_b2 := (TyEq.tsubst1_cong .nil hA2r (.fst hb) (.fst_cong heq)).sym
                      have hSndEq_b : TmEq S [] .nil (.snd b) t2 ((A2.dsubst1 r).tsubst1 (.fst b)) :=
                        (TmEq.snd_cong heq).trans
                          (((TmEq.sigma_snd_beta hA1r hA2r hr1.hasType hr2.hasType).conv hTyConv_b1).conv hTyConv_b2)
                      have hSndRel_b : ExtRel S ((A2.dsubst1 r).tsubst1 (.fst b)) (.snd b) (some T2) v.2 :=
                        ExtRel.expand hSig (.snd hb) hSndSt_b hSndEq_b (ExtRel.conv hSig (hTyConv_b1.trans hTyConv_b2) hr2)
                      exact ⟨rfl, p1, p2, .single .com_sigma, hEqSig, hP1Rel hFstRel_b, hP2Rel hSndRel_b⟩
          | pi A1 A2 =>
              obtain ⟨hA1, hA2⟩ := tyWf_inv_pi hA
              have hle1 : tyMeasure A1 ≤ k := by simp [tyMeasure] at hle; omega
              have hEqPi : TmEq S [] .nil (.com (.pi A1 A2) r r' φ t b)
                  (comPiReduct A1 A2 r r' φ t b) (.pi (A1.dsubst1 r') (A2.dsubst1 r')) :=
                TmEq.com_pi hA1 hA2 ht hb hcap
              have hRedTy := (hEqPi.hasTypes hSig).2
              unfold comPiReduct at hEqPi hRedTy
              dsimp only at hEqPi hRedTy
              let back : Tm 1 1 := Tm.coe (A1.tshift.dsubst DSub.wk1) r'.dshift (.var 0) (.var 0)
              let backAtR : Tm 0 1 := Tm.coe A1.tshift r' r (.var 0)
              let B' : Ty 1 1 := A2.tsubst (TSub.replace0 back)
              let tube : Tm 1 1 := .app t.tshift back
              let cap : Tm 0 1 := .app b.tshift backAtR
              obtain ⟨B0, _, hBody0, hPiEq⟩ := hRedTy.inv_lam hSig
              obtain ⟨_, hB0Eq⟩ := hPiEq.pi_inj hSig
              have hBody : HasType S [] (.snoc .nil (A1.dsubst1 r'))
                  (.com B' r r' φ tube cap) (A2.dsubst1 r') := .conv hBody0 hB0Eq
              have hStepApp : ∀ {u : Tm 0 0} {T2 : IRTy} {v2 : T2.denote}
                  (hu : HasType S [] .nil u (A1.dsubst1 r')),
                  ExtRel S ((A2.dsubst1 r).tsubst1 (Tm.coe A1 r' r u))
                    (.app b (Tm.coe A1 r' r u)) (some T2) v2 →
                  ExtRel S ((A2.dsubst1 r').tsubst1 u) (.app (.com (.pi A1 A2) r r' φ t b) u) (some T2) v2 := by
                intro u T2 v2 hu hAppBRel
                have hSubBody : HasType S [] .nil ((Tm.com B' r r' φ tube cap).tsubst1 u)
                    ((A2.dsubst1 r').tsubst1 u) := hBody.tsubst1 .nil hu
                simp only [Tm.tsubst1, Tm.tsubst] at hSubBody
                obtain ⟨hBuWf, hTubeU, _, _, hBuR'⟩ := hSubBody.inv_com hSig
                have hCapU_eq : cap.tsubst (TSub.single u) = .app b (Tm.coe A1 r' r u) := by
                  simp only [cap, backAtR, Tm.coe, Tm.tsubst, Tm.tshift, Tm.tsubst_tren,
                    Ty.tshift, Ty.tsubst_tren, TSub.single, Fin.cases_zero]
                  have h1 : (fun x : Fin 0 => Fin.cases u Tm.var (TRen.shift x)) = TSub.id :=
                    funext (fun i => Fin.elim0 i)
                  have h2 : (fun x : Fin 0 => (TSub.single u).dshift (TRen.shift x)) = TSub.id :=
                    funext (fun i => Fin.elim0 i)
                  rw [h1, h2, Tm.tsubst_id, Ty.tsubst_id]
                have hBu_r_eq : (B'.tsubst (TSub.dshift (TSub.single u))).dsubst1 r =
                    (A2.dsubst1 r).tsubst1 (Tm.coe A1 r' r u) := by
                  simp only [B', Ty.tsubst_comp, Ty.dsubst1, Ty.tsubst_dsubst_comm, Ty.tsubst1]
                  congr 1; funext x
                  refine Fin.cases ?_ (fun j => Fin.elim0 j) x
                  simp only [TSub.dsubst, TSub.comp, TSub.replace0, TSub.dshift, TSub.single,
                    Fin.cases_zero, back, Tm.coe, Tm.tsubst, Tm.dsubst, Tm.dsubst_comp,
                    Ty.tshift, Dim.dshift, DSub.single_shift,
                    Dim.subst, DSub.single, Cof.dsubst, Tm.dsubst_id]
                  have hA1sub : (Ty.dsubst (DSub.single r).lift
                      (Ty.tsubst (TSub.dsubst DSub.shift (TSub.dsubst DSub.shift (TSub.single u)))
                        (Ty.dsubst DSub.wk1 (Ty.tren TRen.shift A1)))) = A1 := by
                    rw [Ty.dsubst_tren_comm, Ty.tsubst_tren]
                    have h0 : (fun y : Fin 0 =>
                        TSub.dsubst DSub.shift (TSub.dsubst DSub.shift (TSub.single u)) (TRen.shift y)) = TSub.id :=
                      funext (fun i => Fin.elim0 i)
                    rw [h0, Ty.tsubst_id, Ty.dsubst_comp, dsub_lift_single_comp_wk1, Ty.dsubst_id]
                  rw [hA1sub]
                  cases r' with
                  | zero | one => rfl
                  | var i => exact Fin.elim0 i
                have hleBu : tyMeasure (B'.tsubst (TSub.dshift (TSub.single u))) ≤ k := by
                  simp [B', tyMeasure, tyMeasure_tsubst] at hle ⊢; omega
                have hCapU_rel : ExtRel S ((B'.tsubst (TSub.dshift (TSub.single u))).dsubst1 r)
                    (cap.tsubst (TSub.single u)) (some T2) v2 := by
                  rw [hCapU_eq, hBu_r_eq]; exact hAppBRel
                have hComU_rel :=
                  com_refutable_extRel_aux hSig k hleBu (r' := r') href hBuWf hTubeU hCapU_rel
                have hComU_rel' := ExtRel.conv hSig hBuR' hComU_rel
                have hAppSt : CSteps S (.app (.com (.pi A1 A2) r r' φ t b) u)
                    ((Tm.com B' r r' φ tube cap).tsubst1 u) :=
                  (CSteps.app (.single .com_pi)).trans (.single .pi_beta)
                have hAppEq : TmEq S [] .nil (.app (.com (.pi A1 A2) r r' φ t b) u)
                    ((Tm.com B' r r' φ tube cap).tsubst1 u) ((A2.dsubst1 r').tsubst1 u) :=
                  (TmEq.app_cong hEqPi (.refl hu)).trans (TmEq.pi_beta (hA1.dsubst (DSub.single r')) hBody hu)
                exact ExtRel.expand hSig (.app hcomTy hu) hAppSt hAppEq hComU_rel'
              unfold ExtRel at hrel ⊢
              refine ⟨hcomTy, ?_⟩
              simp only [Ty.dsubst1, Ty.dsubst, eraseTyOpt_dsubst] at hrel ⊢
              cases he1 : eraseTyOpt A1 with
              | none =>
                  rw [he1] at hrel
                  cases he2 : eraseTyOpt A2 with
                  | none => rw [he2] at hrel; exact False.elim hrel.2
                  | some T2 =>
                      rw [he2] at hrel
                      obtain ⟨rfl, hr⟩ := hrel.2
                      refine ⟨rfl, fun u hu => ?_⟩
                      have hAbortA1 : HasType S [Cof.cbot.dshift] .nil .abort A1 :=
                        .abort (CofEntails.head [] .cbot).dshift (hA1.faceCons _)
                      have hCoeU : HasType S [] .nil (Tm.coe A1 r' r u) (A1.dsubst1 r) :=
                        .com hA1 hAbortA1 hu (.absurd (CofEntails.head [] .cbot)
                          (.abort (CofEntails.head [] .cbot) ((hA1.dsubst (DSub.single r')).faceCons _)) (hu.faceCons _))
                      exact hStepApp hu (hr (Tm.coe A1 r' r u) hCoeU)
              | some T1 =>
                  rw [he1] at hrel
                  cases he2 : eraseTyOpt A2 with
                  | none => rw [he2] at hrel; exact False.elim hrel.2
                  | some T2 =>
                      rw [he2] at hrel
                      obtain ⟨rfl, hr⟩ := hrel.2
                      refine ⟨rfl, fun u x hux => ?_⟩
                      have hAbortA1 : HasType S [Cof.cbot.dshift] .nil .abort A1 :=
                        .abort (CofEntails.head [] .cbot).dshift (hA1.faceCons _)
                      have hCoeRel : ExtRel S (A1.dsubst1 r) (Tm.coe A1 r' r u) (some T1) x :=
                        com_refutable_extRel_aux hSig k hle1 (r := r') (r' := r) (φ := .cbot)
                          rfl hA1 hAbortA1 hux
                      exact hStepApp hux.hasType (hr (Tm.coe A1 r' r u) x hCoeRel)

private theorem com_refutable_extRel {S : Sig} (hSig : SigWf S) {A : Ty 1 0}
    {r r' : Dim 0} {φ : Cof 0} (href : isRefutable0 φ = true)
    {t : Tm 1 0} {b : Tm 0 0} {e : Option IRTy} {v : OptDenote e}
    (hA : TyWf S [] .nil A) (ht : HasType S [φ.dshift] .nil t A)
    (hrel : ExtRel S (A.dsubst1 r) b e v) :
    ExtRel S (A.dsubst1 r') (.com A r r' φ t b) e v :=
  com_refutable_extRel_aux hSig (tyMeasure A) (Nat.le_refl _) href hA ht hrel

private theorem fhcom_refutable_extRel {S : Sig} (hSig : SigWf S) {A : Ty 0 0}
    {r r' : Dim 0} {φ : Cof 0} (hd : A.isDiscreteHead = true) (href : isRefutable0 φ = true)
    {t : Tm 1 0} {b : Tm 0 0} {e : Option IRTy} {v : OptDenote e}
    (hA : TyWf S [] .nil A) (ht : HasType S [φ.dshift] .nil t A.dshift)
    (hrel : ExtRel S A b e v) :
    ExtRel S A (.fhcom A r r' φ t b) e v := by
  have hbot : CofEntails (d := 0) [φ] .cbot := isRefutable0_sound href
  have hbotD : CofEntails (d := 1) [φ.dshift] .cbot := hbot.dshift
  have hb := hrel.hasType
  have hcap : TmEq S [φ] .nil (t.dsubst1 r) b A := by
    have ht' := HasType.dsubst1_face (Φ := []) (Γ := .nil) ht r
    simp only [Ty.dsubst1, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id] at ht'
    exact .absurd hbot ht' (hb.faceCons _)
  have hfhTy : HasType S [] .nil (.fhcom A r r' φ t b) A := .fhcom hd hA ht hb hcap
  cases e with
  | none => unfold ExtRel; exact hfhTy
  | some T =>
      cases A with
      | empty => unfold ExtRel at hrel; exact False.elim hrel.2
      | bool =>
          unfold ExtRel at hrel ⊢
          cases T with
          | bool =>
              obtain ⟨_, hst, heq⟩ := hrel
              cases v with
              | true =>
                  exact ⟨hfhTy, (CSteps.fhcom_cap hst).trans (.single (.fhcom_true href)),
                    TmEq.fhcom_true ht hb (.absurd hbotD ht (.true .nil)) heq⟩
              | false =>
                  exact ⟨hfhTy, (CSteps.fhcom_cap hst).trans (.single (.fhcom_false href)),
                    TmEq.fhcom_false ht hb (.absurd hbotD ht (.false .nil)) heq⟩
          | _ => exact False.elim hrel.2
      | nat =>
          cases T with
          | nat => exact fhcom_nat_extRel hSig href ht hrel
          | _ => unfold ExtRel at hrel; exact False.elim hrel.2
      | sum A1 A2 =>
          obtain ⟨hA1, hA2⟩ := tyWf_inv_sum hA
          unfold ExtRel at hrel ⊢
          cases T with
          | sum T1 T2 =>
              refine ⟨hfhTy, ?_⟩
              cases v with
              | inl v1 =>
                  obtain ⟨_, u, hst, heq, hu⟩ := hrel
                  have hAbort1 : HasType S [φ.dshift] .nil .abort A1.dshift :=
                    .abort hbotD (hA1.dshift.faceCons _)
                  have htEq : TmEq S [φ.dshift] .nil t (.inl .abort) (Ty.sum A1 A2).dshift :=
                    .absurd hbotD ht (.inl (hA1.dshift.faceCons _) (hA2.dshift.faceCons _) hAbort1)
                  have huTy : HasType S [] .nil u A1 := by
                    have hInlTy := (heq.hasTypes hSig).2
                    obtain ⟨_, _, _, _, hu0, hSumEq⟩ := hInlTy.inv_inl hSig
                    exact .conv hu0 (hSumEq.sum_inj hSig).1
                  have hcap0 : TmEq S [φ] .nil (Tm.abort.dsubst1 r) u A1 :=
                    .absurd hbot (.abort hbot (hA1.faceCons _)) (huTy.faceCons _)
                  have hStepAll : CSteps S (.fhcom (.sum A1 A2) r r' φ t b) (.inl (.com A1.dshift r r' φ .abort u)) :=
                    (CSteps.fhcom_cap hst).trans (.single (.fhcom_inl href))
                  have hEqAll : TmEq S [] .nil (.fhcom (.sum A1 A2) r r' φ t b)
                      (.inl (.com A1.dshift r r' φ .abort u)) (.sum A1 A2) :=
                    TmEq.fhcom_inl hA1 hA2 ht hAbort1 htEq hb huTy heq hcap hcap0
                  refine ⟨.com A1.dshift r r' φ .abort u, hStepAll, hEqAll, ?_⟩
                  cases he1 : eraseTyOpt A1 with
                  | none =>
                      rw [he1] at hu
                      have hcom1 : HasType S [] .nil (.com A1.dshift r r' φ .abort u) A1 := by
                        have h0 := HasType.com (r' := r') hA1.dshift hAbort1 (by
                          simp only [Ty.dsubst1, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id]; exact hu.2) (by
                          simp only [Ty.dsubst1, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id]; exact hcap0)
                        simp only [Ty.dsubst1, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id] at h0
                        exact h0
                      exact ⟨hu.1, hcom1⟩
                  | some T1' =>
                      rw [he1] at hu
                      obtain ⟨rfl, hru⟩ := hu
                      have hcom1 := com_refutable_extRel hSig (A := A1.dshift) (r := r) (r' := r') href
                        hA1.dshift hAbort1 (by
                          simp only [Ty.dsubst1, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id]; exact hru)
                      simp only [Ty.dsubst1, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id] at hcom1
                      exact ⟨rfl, hcom1⟩
              | inr v2 =>
                  obtain ⟨_, u, hst, heq, hu⟩ := hrel
                  have hAbort2 : HasType S [φ.dshift] .nil .abort A2.dshift :=
                    .abort hbotD (hA2.dshift.faceCons _)
                  have htEq : TmEq S [φ.dshift] .nil t (.inr .abort) (Ty.sum A1 A2).dshift :=
                    .absurd hbotD ht (.inr (hA1.dshift.faceCons _) (hA2.dshift.faceCons _) hAbort2)
                  have huTy : HasType S [] .nil u A2 := by
                    have hInrTy := (heq.hasTypes hSig).2
                    obtain ⟨_, _, _, _, hu0, hSumEq⟩ := hInrTy.inv_inr hSig
                    exact .conv hu0 (hSumEq.sum_inj hSig).2
                  have hcap0 : TmEq S [φ] .nil (Tm.abort.dsubst1 r) u A2 :=
                    .absurd hbot (.abort hbot (hA2.faceCons _)) (huTy.faceCons _)
                  have hStepAll : CSteps S (.fhcom (.sum A1 A2) r r' φ t b) (.inr (.com A2.dshift r r' φ .abort u)) :=
                    (CSteps.fhcom_cap hst).trans (.single (.fhcom_inr href))
                  have hEqAll : TmEq S [] .nil (.fhcom (.sum A1 A2) r r' φ t b)
                      (.inr (.com A2.dshift r r' φ .abort u)) (.sum A1 A2) :=
                    TmEq.fhcom_inr hA1 hA2 ht hAbort2 htEq hb huTy heq hcap hcap0
                  refine ⟨.com A2.dshift r r' φ .abort u, hStepAll, hEqAll, ?_⟩
                  cases he2 : eraseTyOpt A2 with
                  | none =>
                      rw [he2] at hu
                      have hcom2 : HasType S [] .nil (.com A2.dshift r r' φ .abort u) A2 := by
                        have h0 := HasType.com (r' := r') hA2.dshift hAbort2 (by
                          simp only [Ty.dsubst1, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id]; exact hu.2) (by
                          simp only [Ty.dsubst1, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id]; exact hcap0)
                        simp only [Ty.dsubst1, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id] at h0
                        exact h0
                      exact ⟨hu.1, hcom2⟩
                  | some T2' =>
                      rw [he2] at hu
                      obtain ⟨rfl, hru⟩ := hu
                      have hcom2 := com_refutable_extRel hSig (A := A2.dshift) (r := r) (r' := r') href
                        hA2.dshift hAbort2 (by
                          simp only [Ty.dsubst1, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id]; exact hru)
                      simp only [Ty.dsubst1, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id] at hcom2
                      exact ⟨rfl, hcom2⟩
          | _ => exact False.elim hrel.2
      | unit | pi _ _ | sigma _ _ | pathP _ _ _ => simp [Ty.isDiscreteHead] at hd

/-! ## 5. Closing Substitution Relation (`SubExtRel`) -/

/-- Drop the innermost binder `0` from a closing term substitution. -/
def TSub.tail {d m n : Nat} (γ : TSub d m (n + 1)) : TSub d m n :=
  fun j => γ j.succ

/-- Prepend term `u` at index `0` onto a substitution `γ`. -/
def TSub.cons {d m n : Nat} (u : Tm d m) (γ : TSub d m n) : TSub d m (n + 1) :=
  Fin.cases u γ

private theorem tsub_cons_tail {d m n : Nat} (u : Tm d m) (γ : TSub d m n) :
    TSub.tail (TSub.cons u γ) = γ :=
  funext (fun _ => rfl)

private theorem ty_tshift_tsubst_tail {d m n : Nat} (A : Ty d n) (γ : TSub d m (n + 1)) :
    A.tshift.tsubst γ = A.tsubst (TSub.tail γ) := by
  rw [Ty.tshift, Ty.tsubst_tren]
  rfl

private theorem ty_tsubst_cons {d m n : Nat} (B : Ty d (n + 1)) (u : Tm d m) (γ : TSub d m n) :
    B.tsubst (TSub.cons u γ) = (B.tsubst (TSub.lift γ)).tsubst1 u := by
  rw [Ty.tsubst1, Ty.tsubst_comp]
  congr 1
  funext x
  refine Fin.cases rfl (fun j => ?_) x
  simp only [TSub.cons, Fin.cases_succ, TSub.comp, TSub.lift, Tm.tsubst_tren]
  exact (Tm.tsubst_id (γ j)).symm

private theorem tm_tsubst_cons {d m n : Nat} (t : Tm d (n + 1)) (u : Tm d m) (γ : TSub d m n) :
    t.tsubst (TSub.cons u γ) = (t.tsubst (TSub.lift γ)).tsubst1 u := by
  rw [Tm.tsubst1, Tm.tsubst_comp]
  congr 1
  funext x
  refine Fin.cases rfl (fun j => ?_) x
  simp only [TSub.cons, Fin.cases_succ, TSub.comp, TSub.lift, Tm.tsubst_tren]
  exact (Tm.tsubst_id (γ j)).symm

private theorem tm_tsubst_cons2 {d m n : Nat} (s : Tm d (n + 2)) (u1 u0 : Tm d m) (γ : TSub d m n) :
    s.tsubst (TSub.cons u0 (TSub.cons u1 γ)) = (s.tsubst (TSub.lift2 γ)).tsubst2 u1 u0 := by
  rw [Tm.tsubst2, Tm.tsubst_comp]
  congr 1
  funext x
  refine Fin.cases rfl (fun y => ?_) x
  refine Fin.cases rfl (fun j => ?_) y
  simp only [TSub.cons, Fin.cases_succ, TSub.comp, TSub.lift2, TSub.lift, Tm.tsubst_tren,
    Tm.tren_comp]
  exact (Tm.tsubst_id (γ j)).symm

private theorem ty_tsubst_natStep_cons2 {d m n : Nat} (C : Ty d (n + 1))
    (u1 u0 : Tm d m) (γ : TSub d m n) :
    (C.tsubst TSub.natStep).tsubst (TSub.cons u0 (TSub.cons u1 γ)) =
      (C.tsubst (TSub.lift γ)).tsubst1 (.succ u1) := by
  rw [Ty.tsubst1, Ty.tsubst_comp, Ty.tsubst_comp]
  congr 1
  funext x
  refine Fin.cases rfl (fun j => ?_) x
  simp only [TSub.comp, TSub.natStep, TSub.lift, TSub.cons, TSub.single, Fin.cases_succ,
    Tm.tsubst, Tm.tsubst_tren]
  exact (Tm.tsubst_id (γ j)).symm

private theorem ty_tsubst_inlSub_cons {d m n : Nat} (C : Ty d (n + 1))
    (a : Tm d m) (γ : TSub d m n) :
    (C.tsubst TSub.inlSub).tsubst (TSub.cons a γ) =
      (C.tsubst (TSub.lift γ)).tsubst1 (.inl a) := by
  rw [Ty.tsubst1, Ty.tsubst_comp, Ty.tsubst_comp]
  congr 1
  funext x
  refine Fin.cases rfl (fun j => ?_) x
  simp only [TSub.comp, TSub.inlSub, TSub.lift, TSub.cons, TSub.single, Fin.cases_succ,
    Tm.tsubst, Tm.tsubst_tren]
  exact (Tm.tsubst_id (γ j)).symm

private theorem ty_tsubst_inrSub_cons {d m n : Nat} (C : Ty d (n + 1))
    (b : Tm d m) (γ : TSub d m n) :
    (C.tsubst TSub.inrSub).tsubst (TSub.cons b γ) =
      (C.tsubst (TSub.lift γ)).tsubst1 (.inr b) := by
  rw [Ty.tsubst1, Ty.tsubst_comp, Ty.tsubst_comp]
  congr 1
  funext x
  refine Fin.cases rfl (fun j => ?_) x
  simp only [TSub.comp, TSub.inrSub, TSub.lift, TSub.cons, TSub.single, Fin.cases_succ,
    Tm.tsubst, Tm.tsubst_tren]
  exact (Tm.tsubst_id (γ j)).symm

private theorem tm_tsubst_tsubst1 {d m n : Nat} (t : Tm d (n + 1)) (u : Tm d n) (γ : TSub d m n) :
    (t.tsubst1 u).tsubst γ = (t.tsubst (TSub.lift γ)).tsubst1 (u.tsubst γ) := by
  rw [Tm.tsubst1, Tm.tsubst1, Tm.tsubst_comp, Tm.tsubst_comp]
  congr 1
  funext x
  refine Fin.cases rfl (fun j => ?_) x
  simp only [TSub.comp, TSub.single, TSub.lift, Fin.cases_succ, Tm.tsubst, Tm.tsubst_tren]
  exact (Tm.tsubst_id (γ j)).symm

private theorem ty_tsubst_tsubst1 {d m n : Nat} (A : Ty d (n + 1)) (u : Tm d n) (γ : TSub d m n) :
    (A.tsubst1 u).tsubst γ = (A.tsubst (TSub.lift γ)).tsubst1 (u.tsubst γ) := by
  rw [Ty.tsubst1, Ty.tsubst1, Ty.tsubst_comp, Ty.tsubst_comp]
  congr 1
  funext x
  refine Fin.cases rfl (fun j => ?_) x
  simp only [TSub.comp, TSub.single, TSub.lift, Fin.cases_succ, Tm.tsubst, Tm.tsubst_tren]
  exact (Tm.tsubst_id (γ j)).symm

private theorem tm_tsubst_dsubst1 {d m n : Nat} (t : Tm (d + 1) n) (r : Dim d) (γ : TSub d m n) :
    (t.dsubst1 r).tsubst γ = (t.tsubst (TSub.dshift γ)).dsubst1 r := by
  rw [Tm.dsubst1, Tm.dsubst1, Tm.tsubst_dsubst_comm]
  congr 1
  funext x
  simp only [TSub.dsubst, TSub.dshift, Tm.dsubst_comp, DSub.single_shift, Tm.dsubst_id]

private theorem ty_tsubst_dsubst1 {d m n : Nat} (A : Ty (d + 1) n) (r : Dim d) (γ : TSub d m n) :
    (A.dsubst1 r).tsubst γ = (A.tsubst (TSub.dshift γ)).dsubst1 r := by
  rw [Ty.dsubst1, Ty.dsubst1, Ty.tsubst_dsubst_comm]
  congr 1
  funext x
  simp only [TSub.dsubst, TSub.dshift, Tm.dsubst_comp, DSub.single_shift, Tm.dsubst_id]

/-- Pointwise extraction relation between closing core substitution `γ` and `CoreIR` env `ρ`. -/
def SubExtRel (S : Sig) : ∀ {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy},
    ECtx n Γ irΓ → TSub 0 0 n → EnvIR irΓ → Prop
  | _, _, _, .nil, _, () => True
  | _, _, _, .keep (A := A) (T := T) _ ec', γ, (v, ρ) =>
      ExtRel S (A.tsubst (TSub.tail γ)) (γ 0) (some T) v ∧ SubExtRel S ec' (TSub.tail γ) ρ
  | _, _, _, .drop (A := A) _ ec', γ, ρ =>
      HasType S [] .nil (γ 0) (A.tsubst (TSub.tail γ)) ∧ SubExtRel S ec' (TSub.tail γ) ρ

theorem SubExtRel.subValid {S : Sig} :
    ∀ {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy} {ec : ECtx n Γ irΓ}
      {γ : TSub 0 0 n} {ρ : EnvIR irΓ},
      SubExtRel S ec γ ρ → SubValid S [] .nil Γ γ
  | 0, .nil, [], .nil, _, (), _ => fun x => Fin.elim0 x
  | _ + 1, .snoc _ A, _, .keep _ ec', γ, (_, _), h => by
      let ⟨h0, hrest⟩ := h
      intro x
      exact Fin.cases
        (by rw [Ctx.lookup_zero, ty_tshift_tsubst_tail]; exact h0.hasType)
        (fun j => by rw [Ctx.lookup_succ, ty_tshift_tsubst_tail]; exact hrest.subValid j)
        x
  | _ + 1, .snoc _ A, _, .drop _ ec', γ, _, h => by
      let ⟨h0, hrest⟩ := h
      intro x
      exact Fin.cases
        (by rw [Ctx.lookup_zero, ty_tshift_tsubst_tail]; exact h0)
        (fun j => by rw [Ctx.lookup_succ, ty_tshift_tsubst_tail]; exact hrest.subValid j)
        x

theorem SubExtRel.lookup_sound {S : Sig} :
    ∀ {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy} (ec : ECtx n Γ irΓ)
      {γ : TSub 0 0 n} {ρ : EnvIR irΓ}, SubExtRel S ec γ ρ → ∀ (x : Fin n),
      match ec.lookup x with
      | .erased _ => HasType S [] .nil (γ x) ((Γ.lookup x).tsubst γ)
      | .kept T _ m => ExtRel S ((Γ.lookup x).tsubst γ) (γ x) (some T) (EnvIR.get m ρ)
  | _ + 1, .snoc _ _, _, .keep _ _, γ, (v, _), h, ⟨0, _⟩ => by
      let ⟨h0, _⟩ := h
      simp only [ECtx.lookup, Ctx.lookup, ty_tshift_tsubst_tail, EnvIR.get]
      exact h0
  | _ + 1, .snoc _ _, _, .drop _ _, γ, _, h, ⟨0, _⟩ => by
      let ⟨h0, _⟩ := h
      simp only [ECtx.lookup, Ctx.lookup, ty_tshift_tsubst_tail]
      exact h0
  | _ + 1, .snoc _ _, _, .keep _ ec', γ, (_, ρ), h, ⟨k + 1, hk⟩ => by
      let ⟨_, hrest⟩ := h
      have ih := hrest.lookup_sound ec' ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      simp only [ECtx.lookup, Ctx.lookup, ty_tshift_tsubst_tail]
      cases hL : ec'.lookup ⟨k, Nat.lt_of_succ_lt_succ hk⟩ with
      | erased hE => rw [hL] at ih; exact ih
      | kept T hE m => rw [hL] at ih; exact ih
  | _ + 1, .snoc _ _, _, .drop _ ec', γ, ρ, h, ⟨k + 1, hk⟩ => by
      let ⟨_, hrest⟩ := h
      have ih := hrest.lookup_sound ec' ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      simp only [ECtx.lookup, Ctx.lookup, ty_tshift_tsubst_tail]
      cases hL : ec'.lookup ⟨k, Nat.lt_of_succ_lt_succ hk⟩ with
      | erased hE => rw [hL] at ih; exact ih
      | kept T hE m => rw [hL] at ih; exact ih

/-! ## 6. Type-Directed Verified Lowerer (`lowerTmWith`, `lowerTm`) -/

/-- Result of lowering a core term `t : Tm 0 n` in erased context `irΓ`. -/
structure LowerRes (n : Nat) (irΓ : List IRTy) where
  ty : Ty 0 n
  irTy : Option IRTy
  expr : OptIRExpr irΓ irTy

/-- Cast a lowered expression's `irTy` along a type equality witness `h : e1 = e2`. -/
def castOptIR {irΓ : List IRTy} {e1 e2 : Option IRTy} (h : e1 = e2)
    (o : OptIRExpr irΓ e1) : OptIRExpr irΓ e2 :=
  h ▸ o

/-- Finalize a synthesized `LowerRes` against an optional expected core type `E`. -/
def finishLower {n : Nat} {irΓ : List IRTy}
    (expected : Option (Ty 0 n)) (res : LowerRes n irΓ) :
    Except ExtractErr (LowerRes n irΓ) :=
  match expected with
  | none => .ok res
  | some E => do
      let eE ← eraseCoreTy E
      if h : res.irTy = eE then
        .ok { ty := E, irTy := eE, expr := castOptIR h res.expr }
      else
        .error .irTypeMismatch

/-- Require a `LowerRes` to have a specific `IRTy` `T`. -/
def expectIR {n : Nat} {irΓ : List IRTy} (T : IRTy) (res : LowerRes n irΓ) :
    Except ExtractErr (IRExpr irΓ T) :=
  match res with
  | ⟨_, none, .erased⟩ => .error .irTypeMismatch
  | ⟨_, some T', .kept e⟩ =>
      if h : T' = T then .ok (h ▸ e) else .error .irTypeMismatch

private theorem expectIR_ok {n : Nat} {irΓ : List IRTy} {T : IRTy} {res : LowerRes n irΓ}
    {e : IRExpr irΓ T} (h : expectIR T res = .ok e) :
    res = { ty := res.ty, irTy := some T, expr := .kept e } := by
  cases res with
  | mk rty rir rex =>
      cases rex with
      | erased => simp [expectIR] at h
      | kept e' =>
          rename_i T'
          simp only [expectIR] at h
          by_cases hT : T' = T
          · subst hT
            simp only [↓reduceDIte, Except.ok.injEq] at h
            subst h; rfl
          · simp [hT] at h

/-- Soundness predicate for a lowered result `res` of term `t : T_true` in context `ec`. -/
private def LowerSound (S : Sig) {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy}
    (ec : ECtx n Γ irΓ) (t : Tm 0 n) (T_true : Ty 0 n)
    (expected : Option (Ty 0 n)) (res : LowerRes n irΓ) : Prop :=
  res.irTy = eraseTyOpt res.ty ∧
  TyEq S [] Γ res.ty T_true ∧
  (∀ E, expected = some E → res.ty = E) ∧
  (∀ γ ρ, SubExtRel S ec γ ρ →
    ExtRel S (res.ty.tsubst γ) (t.tsubst γ) res.irTy (res.expr.eval ρ))

private theorem finishLower_sound {S : Sig} (hSig : SigWf S)
    {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy} {ec : ECtx n Γ irΓ}
    {t : Tm 0 n} {T_true : Ty 0 n} (expected : Option (Ty 0 n))
    (hExp : ∀ E, expected = some E → T_true = E)
    {res out : LowerRes n irΓ}
    (hRes : LowerSound S ec t T_true none res)
    (hFin : finishLower expected res = .ok out) :
    LowerSound S ec t T_true expected out := by
  obtain ⟨hIr, hTyEq, _, hRel⟩ := hRes
  cases expected with
  | none =>
      simp only [finishLower, Except.ok.injEq] at hFin
      subst hFin
      exact ⟨hIr, hTyEq, (fun _ h => by cases h), hRel⟩
  | some E =>
      simp only [finishLower] at hFin
      obtain ⟨eE, hEraseE, h1⟩ := except_ok_bind hFin
      by_cases heq : res.irTy = eE
      · simp only [heq, ↓reduceDIte, Except.ok.injEq] at h1
        subst h1
        have hTE : T_true = E := hExp E rfl
        subst T_true
        have hErE : eE = eraseTyOpt E := eraseCoreTy_ok_eq hEraseE
        refine ⟨hErE, .refl (hTyEq.tyWfs hSig).2, fun _ hE => by cases hE; rfl, ?_⟩
        intro γ ρ hρ
        have hRel0 := hRel γ ρ hρ
        have hTySub : TyEq S [] .nil (res.ty.tsubst γ) (E.tsubst γ) := hTyEq.tsubst .nil hρ.subValid
        have hConv := ExtRel.conv hSig hTySub hRel0
        cases heq
        exact hConv
      · simp [heq] at h1

private theorem lowerRes_ir_extRel {S : Sig} (hSig : SigWf S)
    {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy} {ec : ECtx n Γ irΓ}
    {t : Tm 0 n} {T_true : Ty 0 n} {exp : Option (Ty 0 n)} {res : LowerRes n irΓ}
    {T : IRTy} {e : IRExpr irΓ T}
    (hS : LowerSound S ec t T_true exp res) (hEx : expectIR T res = .ok e)
    {γ : TSub 0 0 n} {ρ : EnvIR irΓ} (hρ : SubExtRel S ec γ ρ) :
    ExtRel S (T_true.tsubst γ) (t.tsubst γ) (some T) (e.eval ρ) := by
  obtain ⟨_, hTyEq, _, hRel⟩ := hS
  have hEq := expectIR_ok hEx
  have hConv := ExtRel.conv hSig (hTyEq.tsubst .nil hρ.subValid) (hRel γ ρ hρ)
  rw [hEq] at hConv
  exact hConv

/-- Helper lowering one branch of `sumRec` into `IRExpr (eX.getD .unit :: irΓ) T`. -/
def lowerSumBranch {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy}
    (ec : ECtx n Γ irΓ) (X : Ty 0 n) (eX : Option IRTy) (hX : eraseTyOpt X = eX)
    (T : IRTy)
    (run : {irΓ' : List IRTy} → ECtx (n + 1) (.snoc Γ X) irΓ' → Except ExtractErr (LowerRes (n + 1) irΓ')) :
    Except ExtractErr (IRExpr (eX.getD .unit :: irΓ) T) :=
  match eX, hX with
  | some _, h => do
      let r ← run (.keep h ec)
      expectIR T r
  | none, h => do
      let r ← run (.drop h ec)
      let ir0 ← expectIR T r
      .ok (ir0.weaken1 (B := .unit))

/-- Lower a core term `t : Tm 0 n` structurally on `t`, delegating `.const` unfolding
    and `.papp (.plam _)` static reduction to `lowerNext`. -/
def lowerTmWith
    (lowerNext : List DeclId → {n : Nat} → {Γ : Ctx 0 n} → {irΓ : List IRTy} →
      ECtx n Γ irΓ → Tm 0 n → Option (Ty 0 n) → Except ExtractErr (LowerRes n irΓ))
    (S : Sig) (chain : List DeclId)
    {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy}
    (ec : ECtx n Γ irΓ) (t : Tm 0 n) (expected : Option (Ty 0 n)) :
    Except ExtractErr (LowerRes n irΓ) :=
  -- Short-circuit: any term checked at a computationally irrelevant type (`PathP`, etc.) erases directly!
  match expected with
  | some E =>
      match eraseCoreTy E with
      | .error err => .error err
      | .ok none => .ok { ty := E, irTy := none, expr := .erased }
      | .ok (some _) => lowerBody t (some E)
  | none => lowerBody t none
where
  lowerBody : Tm 0 n → Option (Ty 0 n) → Except ExtractErr (LowerRes n irΓ)
    | .var x, exp =>
        match ec.lookup x with
        | .erased _ =>
            finishLower exp { ty := Γ.lookup x, irTy := none, expr := .erased }
        | .kept T _ m =>
            finishLower exp { ty := Γ.lookup x, irTy := some T, expr := .kept (.var m) }
    | .const c, exp =>
        match S.lookup c with
        | none => .error (.unknownEntry c)
        | some ⟨_, .axiomDecl⟩ => .error (.dependsOnAxiom (chain ++ [c]) c)
        | some ⟨_, .opaqueDecl _⟩ => .error (.dependsOnOpaque (chain ++ [c]) c)
        | some ⟨A, .defDecl body⟩ =>
            match eraseCoreTy A with
            | .error err => .error err
            | .ok none =>
                finishLower exp { ty := A.closedShift, irTy := none, expr := .erased }
            | .ok (some _) => do
                let res ← lowerNext (chain ++ [c]) .nil body (some A)
                finishLower exp
                  { ty := A.closedShift, irTy := res.irTy, expr := res.expr.weakenClosed }
    | .emptyRec _ _, _ => .error .unsupportedEmptyType
    | .tt, exp => finishLower exp { ty := .unit, irTy := some .unit, expr := .kept .unitLit }
    | .true, exp => finishLower exp { ty := .bool, irTy := some .bool, expr := .kept (.bLit true) }
    | .false, exp => finishLower exp { ty := .bool, irTy := some .bool, expr := .kept (.bLit false) }
    | .boolRec C scr u0 u1, exp => do
        let eC ← eraseCoreTy C
        match eC with
        | none => finishLower exp { ty := C.tsubst1 scr, irTy := none, expr := .erased }
        | some T => do
            let rScr ← lowerNext chain ec scr (some .bool)
            let irScr ← expectIR .bool rScr
            let r0 ← lowerNext chain ec u0 (some (C.tsubst1 .true))
            let ir0 ← expectIR T r0
            let r1 ← lowerNext chain ec u1 (some (C.tsubst1 .false))
            let ir1 ← expectIR T r1
            finishLower exp { ty := C.tsubst1 scr, irTy := some T, expr := .kept (.ite irScr ir0 ir1) }
    | .zero, exp => finishLower exp { ty := .nat, irTy := some .nat, expr := .kept (.nLit 0) }
    | .succ u, exp => do
        let rU ← lowerNext chain ec u (some .nat)
        let irU ← expectIR .nat rU
        finishLower exp { ty := .nat, irTy := some .nat, expr := .kept (.succ irU) }
    | .natRec C z s scr, exp =>
        match hC : eraseCoreTy C with
        | .error err => .error err
        | .ok none => finishLower exp { ty := C.tsubst1 scr, irTy := none, expr := .erased }
        | .ok (some T) => do
            let rScr ← lowerNext chain ec scr (some .nat)
            let irScr ← expectIR .nat rScr
            let rZ ← lowerNext chain ec z (some (C.tsubst1 .zero))
            let irZ ← expectIR T rZ
            let ec1 : ECtx (n + 1) (.snoc Γ .nat) (.nat :: irΓ) := .keep rfl ec
            let ec2 : ECtx (n + 2) (.snoc (.snoc Γ .nat) C) (T :: .nat :: irΓ) :=
              .keep (eraseCoreTy_ok_eq hC).symm ec1
            let rS ← lowerNext chain ec2 s (some (C.tsubst TSub.natStep))
            let irS ← expectIR T rS
            finishLower exp
              { ty := C.tsubst1 scr, irTy := some T, expr := .kept (.natFold irZ irS irScr) }
    | .inl u, some (.sum A B) => do
        let eA ← eraseCoreTy A
        let eB ← eraseCoreTy B
        let tB := eB.getD .unit
        match eA with
        | none => .ok { ty := .sum A B, irTy := some (.sum .unit tB), expr := .kept (.inl .unitLit) }
        | some tA => do
            let rU ← lowerNext chain ec u (some A)
            let irU ← expectIR tA rU
            .ok { ty := .sum A B, irTy := some (.sum tA tB), expr := .kept (.inl irU) }
    | .inl _, some _ => .error .expectedSum
    | .inl _, none => .error .cannotInfer
    | .inr v, some (.sum A B) => do
        let eA ← eraseCoreTy A
        let eB ← eraseCoreTy B
        let tA := eA.getD .unit
        match eB with
        | none => .ok { ty := .sum A B, irTy := some (.sum tA .unit), expr := .kept (.inr .unitLit) }
        | some tB => do
            let rV ← lowerNext chain ec v (some B)
            let irV ← expectIR tB rV
            .ok { ty := .sum A B, irTy := some (.sum tA tB), expr := .kept (.inr irV) }
    | .inr _, some _ => .error .expectedSum
    | .inr _, none => .error .cannotInfer
    | .sumRec C u v scr, exp => do
        let eC ← eraseCoreTy C
        match eC with
        | none => finishLower exp { ty := C.tsubst1 scr, irTy := none, expr := .erased }
        | some T => do
            let rScr ← lowerNext chain ec scr none
            match rScr.ty with
            | .sum A B =>
                match hA : eraseCoreTy A, hB : eraseCoreTy B with
                | .error err, _ => .error err
                | _, .error err => .error err
                | .ok eA, .ok eB => do
                    let irScr ← expectIR (.sum (eA.getD .unit) (eB.getD .unit)) rScr
                    let irU ← lowerSumBranch ec A eA (eraseCoreTy_ok_eq hA).symm T
                      (fun ecA => lowerNext chain ecA u (some (C.tsubst TSub.inlSub)))
                    let irV ← lowerSumBranch ec B eB (eraseCoreTy_ok_eq hB).symm T
                      (fun ecB => lowerNext chain ecB v (some (C.tsubst TSub.inrSub)))
                    finishLower exp
                      { ty := C.tsubst1 scr, irTy := some T, expr := .kept (.sumCase irU irV irScr) }
            | _ => .error .expectedSum
    | .lam A body, exp =>
        match hA : eraseCoreTy A with
        | .error err => .error err
        | .ok (some tA) =>
            let ecA : ECtx (n + 1) (.snoc Γ A) (tA :: irΓ) :=
              .keep (eraseCoreTy_ok_eq hA).symm ec
            match exp with
            | some (.pi A' B') => do
                let rB ← lowerNext chain ecA body (some B')
                let lamRes : LowerRes n irΓ :=
                  match rB with
                  | ⟨_, none, .erased⟩ => { ty := .pi A B', irTy := none, expr := .erased }
                  | ⟨_, some tB, .kept eB⟩ =>
                      { ty := .pi A B', irTy := some (.arr tA tB), expr := .kept (.lam eB) }
                finishLower (some (.pi A' B')) lamRes
            | some _ => .error .expectedPi
            | none => do
                let rB ← lowerNext chain ecA body none
                match rB with
                | ⟨rBty, none, .erased⟩ => .ok { ty := .pi A rBty, irTy := none, expr := .erased }
                | ⟨rBty, some tB, .kept eB⟩ =>
                    .ok { ty := .pi A rBty, irTy := some (.arr tA tB), expr := .kept (.lam eB) }
        | .ok none =>
            let ecA : ECtx (n + 1) (.snoc Γ A) irΓ :=
              .drop (eraseCoreTy_ok_eq hA).symm ec
            match exp with
            | some (.pi A' B') => do
                let rB ← lowerNext chain ecA body (some B')
                finishLower (some (.pi A' B'))
                  { ty := .pi A B', irTy := rB.irTy, expr := rB.expr }
            | some _ => .error .expectedPi
            | none => do
                let rB ← lowerNext chain ecA body none
                .ok { ty := .pi A rB.ty, irTy := rB.irTy, expr := rB.expr }
    | .app f u, exp => do
        let rF ← lowerNext chain ec f none
        match rF.ty with
        | .pi A B => do
            let eA ← eraseCoreTy A
            let eB ← eraseCoreTy B
            match eB with
            | none => finishLower exp { ty := B.tsubst1 u, irTy := none, expr := .erased }
            | some tB =>
                match eA with
                | none => do
                    let irF ← expectIR tB rF
                    finishLower exp { ty := B.tsubst1 u, irTy := some tB, expr := .kept irF }
                | some tA => do
                    let irF ← expectIR (.arr tA tB) rF
                    let rU ← lowerNext chain ec u (some A)
                    let irU ← expectIR tA rU
                    finishLower exp
                      { ty := B.tsubst1 u, irTy := some tB, expr := .kept (.app irF irU) }
        | _ => .error .expectedPi
    | .pair u v, some (.sigma A B) => do
        let eA ← eraseCoreTy A
        let eB ← eraseCoreTy B
        match eA, eB with
        | none, none => .ok { ty := .sigma A B, irTy := none, expr := .erased }
        | some tA, none => do
            let rU ← lowerNext chain ec u (some A)
            let irU ← expectIR tA rU
            .ok { ty := .sigma A B, irTy := some tA, expr := .kept irU }
        | none, some tB => do
            let rV ← lowerNext chain ec v (some (B.tsubst1 u))
            let irV ← expectIR tB rV
            .ok { ty := .sigma A B, irTy := some tB, expr := .kept irV }
        | some tA, some tB => do
            let rU ← lowerNext chain ec u (some A)
            let irU ← expectIR tA rU
            let rV ← lowerNext chain ec v (some (B.tsubst1 u))
            let irV ← expectIR tB rV
            .ok { ty := .sigma A B, irTy := some (.pair tA tB), expr := .kept (.pair irU irV) }
    | .pair _ _, some _ => .error .expectedSigma
    | .pair _ _, none => .error .cannotInfer
    | .fst p, exp => do
        let rP ← lowerNext chain ec p none
        match rP.ty with
        | .sigma A B => do
            let eA ← eraseCoreTy A
            let eB ← eraseCoreTy B
            match eA, eB with
            | none, _ => finishLower exp { ty := A, irTy := none, expr := .erased }
            | some tA, none => do
                let irP ← expectIR tA rP
                finishLower exp { ty := A, irTy := some tA, expr := .kept irP }
            | some tA, some tB => do
                let irP ← expectIR (.pair tA tB) rP
                finishLower exp { ty := A, irTy := some tA, expr := .kept (.fst irP) }
        | _ => .error .expectedSigma
    | .snd p, exp => do
        let rP ← lowerNext chain ec p none
        match rP.ty with
        | .sigma A B => do
            let eA ← eraseCoreTy A
            let eB ← eraseCoreTy B
            match eA, eB with
            | _, none => finishLower exp { ty := B.tsubst1 (.fst p), irTy := none, expr := .erased }
            | none, some tB => do
                let irP ← expectIR tB rP
                finishLower exp { ty := B.tsubst1 (.fst p), irTy := some tB, expr := .kept irP }
            | some tA, some tB => do
                let irP ← expectIR (.pair tA tB) rP
                finishLower exp { ty := B.tsubst1 (.fst p), irTy := some tB, expr := .kept (.snd irP) }
        | _ => .error .expectedSigma
    | .plam _, _ => .error .cannotInfer
    | .papp (.plam body) r, exp =>
        lowerNext chain ec (body.dsubst1 r) exp
    | .papp _ _, _ => .error (.liveCubicalOp chain)
    | .abort, _ => .error (.liveCubicalOp chain)
    | .split φ t ψ u, exp =>
        if extCofEval0 φ then
          lowerNext chain ec t exp
        else if extCofEval0 ψ then
          lowerNext chain ec u exp
        else
          .error (.liveCubicalOp chain)
    | .com A r r' φ t b, exp =>
        if r = r' then do
          let rB ← lowerNext chain ec b (some (A.dsubst1 r))
          finishLower exp { ty := A.dsubst1 r', irTy := rB.irTy, expr := rB.expr }
        else if extCofEval0 φ then do
          let rT ← lowerNext chain ec (t.dsubst1 r') (some (A.dsubst1 r'))
          finishLower exp rT
        else if isRefutable0 φ then do
          let rB ← lowerNext chain ec b (some (A.dsubst1 r))
          finishLower exp { ty := A.dsubst1 r', irTy := rB.irTy, expr := rB.expr }
        else
          .error (.liveCubicalOp chain)
    | .fhcom A r r' φ t b, exp =>
        if r = r' then do
          let rB ← lowerNext chain ec b (some A)
          finishLower exp rB
        else if extCofEval0 φ then do
          let rT ← lowerNext chain ec (t.dsubst1 r') (some A)
          finishLower exp rT
        else if isRefutable0 φ then do
          let rB ← lowerNext chain ec b (some A)
          finishLower exp rB
        else
          .error (.liveCubicalOp chain)
    | .ann u A, exp => do
        let rU ← lowerNext chain ec u (some A)
        finishLower exp rU

/-- Fuel-bounded certified lowerer (`fuel` bounds transparent `.const` unfolding depth and
    static `.papp (.plam _)` redexes; strictly lazy in `fuel`). -/
def lowerTm : Nat → Sig → List DeclId → {n : Nat} → {Γ : Ctx 0 n} → {irΓ : List IRTy} →
    ECtx n Γ irΓ → Tm 0 n → Option (Ty 0 n) → Except ExtractErr (LowerRes n irΓ)
  | 0, _, chain, _, _, _, _, _, _ => .error (.fuelExhausted chain)
  | fuel + 1, S, chain, _, _, _, ec, t, expected =>
      lowerTmWith (fun ch {_ _ _} ec' t' exp' => lowerTm fuel S ch ec' t' exp') S chain ec t expected


/-! ## 7. Soundness Proof (`lowerTmWith_sound`, `lowerTm_sound`) -/

private theorem lowerTmWith_sound {S : Sig} (hSig : SigWf S)
    {lowerNext : List DeclId → {n : Nat} → {Γ : Ctx 0 n} → {irΓ : List IRTy} →
      ECtx n Γ irΓ → Tm 0 n → Option (Ty 0 n) → Except ExtractErr (LowerRes n irΓ)}
    (ihNext : ∀ {ch : List DeclId} {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy}
      {ec : ECtx n Γ irΓ} {t : Tm 0 n} {T_true : Ty 0 n} {exp : Option (Ty 0 n)}
      {res : LowerRes n irΓ},
      HasType S [] Γ t T_true → (∀ E, exp = some E → T_true = E) →
      lowerNext ch ec t exp = .ok res → LowerSound S ec t T_true exp res)
    {chain : List DeclId} {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy}
    (ec : ECtx n Γ irΓ) (t : Tm 0 n) {T_true : Ty 0 n} (exp : Option (Ty 0 n))
    {res : LowerRes n irΓ}
    (ht : HasType S [] Γ t T_true) (hExp : ∀ E, exp = some E → T_true = E)
    (h : lowerTmWith lowerNext S chain ec t exp = .ok res) :
    LowerSound S ec t T_true exp res := by
  let ihSub : ∀ {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy}
      (ec : ECtx n Γ irΓ) (t : Tm 0 n) {T_true : Ty 0 n} (exp : Option (Ty 0 n))
      {res : LowerRes n irΓ},
      HasType S [] Γ t T_true → (∀ E, exp = some E → T_true = E) →
      lowerNext chain ec t exp = .ok res → LowerSound S ec t T_true exp res :=
    fun {_ _ _} _ _ {_} _ {_} ht' hExp' h' => ihNext ht' hExp' h'
  -- Handle the erased-expected short-circuit once for all constructors
  have hCase : lowerTmWith.lowerBody lowerNext S chain ec t exp = .ok res ∨
      (∃ E, exp = some E ∧ eraseCoreTy E = .ok none ∧ res = ⟨E, none, .erased⟩) := by
    unfold lowerTmWith at h
    cases exp with
    | none => exact Or.inl h
    | some E =>
        dsimp only at h
        cases hE : eraseCoreTy E with
        | error err => rw [hE] at h; cases h
        | ok eE =>
            cases eE with
            | none => rw [hE] at h; injection h with hr; exact Or.inr ⟨E, rfl, hE, hr.symm⟩
            | some _ => rw [hE] at h; exact Or.inl h
  cases hCase with
  | inr hErased =>
      obtain ⟨E, rfl, hE, rfl⟩ := hErased
      have hTE := hExp E rfl; subst T_true
      exact ⟨eraseCoreTy_ok_eq hE, .refl (ht.tyWf hSig), (fun _ h => by cases h; rfl),
        fun γ ρ hρ => by unfold ExtRel; exact ht.tsubst .nil hρ.subValid⟩
  | inl hB =>
  match t with
  | .var x =>
      simp only [lowerTmWith.lowerBody] at hB
      have hInv := ht.inv_var hSig
      cases hL : ec.lookup x with
      | erased hEr =>
          rw [hL] at hB
          refine finishLower_sound hSig exp hExp ⟨hEr.symm, hInv, (fun _ h => nomatch h), ?_⟩ hB
          intro γ ρ hρ
          have hLk := hρ.lookup_sound ec x
          rw [hL] at hLk
          unfold ExtRel; exact hLk
      | kept T hEr m =>
          rw [hL] at hB
          refine finishLower_sound hSig exp hExp ⟨hEr.symm, hInv, (fun _ h => nomatch h), ?_⟩ hB
          intro γ ρ hρ
          have hLk := hρ.lookup_sound ec x
          rw [hL] at hLk
          exact hLk
  | .const c =>
      simp only [lowerTmWith.lowerBody] at hB
      cases hc : S.lookup c with
      | none => rw [hc] at hB; cases hB
      | some decl =>
          cases decl with
          | mk A kind =>
              cases kind with
              | axiomDecl => rw [hc] at hB; cases hB
              | opaqueDecl _ => rw [hc] at hB; cases hB
              | defDecl body =>
                  rw [hc] at hB
                  dsimp only at hB
                  obtain ⟨decl', hc', hTyEq⟩ := ht.inv_const hSig
                  rw [hc] at hc'; injection hc' with hd; subst hd
                  cases hA : eraseCoreTy A with
                  | error err => rw [hA] at hB; cases hB
                  | ok eA =>
                      cases eA with
                      | none =>
                          rw [hA] at hB
                          refine finishLower_sound hSig exp hExp
                            ⟨by rw [eraseTyOpt_closedShift]; exact eraseCoreTy_ok_eq hA,
                             hTyEq, (fun _ h => nomatch h), ?_⟩ hB
                          intro γ ρ hρ
                          unfold ExtRel
                          exact (HasType.const ht.ctxWf hc).tsubst .nil hρ.subValid
                      | some T =>
                          rw [hA] at hB
                          obtain ⟨rBody, hrBody, hFin⟩ := except_ok_bind hB
                          have hBodyTy : HasType S [] .nil body A := sigWf_lookup_def hSig hc
                          obtain ⟨hBodyIr, _, hBodyTyEq, hBodyRel⟩ :=
                            ihNext hBodyTy (fun _ h => by cases h; rfl) hrBody
                          have hBodyEqA : rBody.ty = A := hBodyTyEq A rfl
                          have hIrShift : rBody.irTy = eraseTyOpt (A.closedShift (d := 0) (n := n)) := by
                            rw [eraseTyOpt_closedShift, ← hBodyEqA]; exact hBodyIr
                          refine finishLower_sound hSig exp hExp
                            ⟨hIrShift, hTyEq, (fun _ h => nomatch h), ?_⟩ hFin
                          intro γ ρ hρ
                          have hATsub : (A.closedShift (d := 0) (n := n)).tsubst γ = A := by
                            unfold Ty.closedShift
                            rw [Ty.tsubst_tren]
                            have hd : DSub.closed (d := 0) = DSub.id := funext (fun i => Fin.elim0 i)
                            have hcomp : (fun x => γ (TRen.closed (n := n) x)) = TSub.id :=
                              funext (fun i => Fin.elim0 i)
                            rw [hd, Ty.dsubst_id, hcomp, Ty.tsubst_id]
                          rw [Tm.tsubst, hATsub, OptIRExpr.eval_weakenClosed]
                          have hbr := hBodyRel TSub.id () trivial
                          rw [hBodyEqA, Ty.tsubst_id, Tm.tsubst_id] at hbr
                          have hcTy : HasType S [] .nil (.const c) A := by
                            have h0 := HasType.const (S := S) (d := 0) (n := 0) (Φ := []) .nil hc
                            rw [ty_closedShift_zero] at h0; exact h0
                          have hdelta : TmEq S [] .nil (.const c) body A := by
                            have h0 := TmEq.const_delta (S := S) (d := 0) (n := 0) (Φ := []) .nil hc
                            rw [tm_closedShift_zero, ty_closedShift_zero] at h0; exact h0
                          exact ExtRel.expand hSig hcTy (.single (.const_def hc)) hdelta hbr
  | .emptyRec _ _ => simp [lowerTmWith.lowerBody] at hB
  | .tt =>
      simp only [lowerTmWith.lowerBody] at hB
      refine finishLower_sound hSig exp hExp
        ⟨rfl, (hasType_inv_ground ht).1 rfl, (fun _ h => nomatch h), ?_⟩ hB
      intro γ ρ _
      unfold ExtRel
      exact ⟨.tt .nil, .refl, .refl (.tt .nil)⟩
  | .true =>
      simp only [lowerTmWith.lowerBody] at hB
      refine finishLower_sound hSig exp hExp
        ⟨rfl, (hasType_inv_ground ht).2.1 rfl, (fun _ h => nomatch h), ?_⟩ hB
      intro γ ρ _
      unfold ExtRel
      exact ⟨.true .nil, .refl, .refl (.true .nil)⟩
  | .false =>
      simp only [lowerTmWith.lowerBody] at hB
      refine finishLower_sound hSig exp hExp
        ⟨rfl, (hasType_inv_ground ht).2.2.1 rfl, (fun _ h => nomatch h), ?_⟩ hB
      intro γ ρ _
      unfold ExtRel
      exact ⟨.false .nil, .refl, .refl (.false .nil)⟩
  | .zero =>
      simp only [lowerTmWith.lowerBody] at hB
      refine finishLower_sound hSig exp hExp
        ⟨rfl, (hasType_inv_ground ht).2.2.2 rfl, (fun _ h => nomatch h), ?_⟩ hB
      intro γ ρ _
      unfold ExtRel
      exact ⟨.zero .nil, .zero .refl, .refl (.zero .nil)⟩
  | .succ u =>
      simp only [lowerTmWith.lowerBody] at hB
      obtain ⟨rU, hrU, h1⟩ := except_ok_bind hB
      obtain ⟨irU, hirU, hFin⟩ := except_ok_bind h1
      obtain ⟨hu, hTyEq⟩ := ht.inv_succ hSig
      have hSU := ihSub ec u (some .nat) hu (fun _ h => by cases h; rfl) hrU
      refine finishLower_sound hSig exp hExp ⟨rfl, hTyEq, (fun _ h => nomatch h), ?_⟩ hFin
      intro γ ρ hρ
      have hRelU := lowerRes_ir_extRel hSig hSU hirU hρ
      unfold ExtRel at hRelU ⊢
      exact ⟨.succ hRelU.1, .succ .refl hRelU.2.1, .succ_cong hRelU.2.2⟩
  | .boolRec C scr u0 u1 =>
      simp only [lowerTmWith.lowerBody] at hB
      obtain ⟨eC, hEC, h1⟩ := except_ok_bind hB
      obtain ⟨hCwf, hScrTy, h0Ty, h1Ty, hTyEq⟩ := ht.inv_boolRec hSig
      have hECeq := eraseCoreTy_ok_eq hEC
      cases eC with
      | none =>
          refine finishLower_sound hSig exp hExp
            ⟨by rw [eraseTyOpt_tsubst1]; exact hECeq, hTyEq, (fun _ h => nomatch h), ?_⟩ h1
          intro γ ρ hρ
          unfold ExtRel
          exact (HasType.boolRec hCwf hScrTy h0Ty h1Ty).tsubst .nil hρ.subValid
      | some T =>
          obtain ⟨rScr, hrScr, h2⟩ := except_ok_bind h1
          obtain ⟨irScr, hirScr, h3⟩ := except_ok_bind h2
          obtain ⟨r0, hr0, h4⟩ := except_ok_bind h3
          obtain ⟨ir0, hir0, h5⟩ := except_ok_bind h4
          obtain ⟨r1, hr1, h6⟩ := except_ok_bind h5
          obtain ⟨ir1, hir1, hFin⟩ := except_ok_bind h6
          have hSScr := ihSub ec scr (some .bool) hScrTy
            (fun _ h => by cases h; rfl) hrScr
          have hS0 := ihSub ec u0 (some (C.tsubst1 .true)) h0Ty
            (fun _ h => by cases h; rfl) hr0
          have hS1 := ihSub ec u1 (some (C.tsubst1 .false)) h1Ty
            (fun _ h => by cases h; rfl) hr1
          refine finishLower_sound hSig exp hExp
            ⟨by rw [eraseTyOpt_tsubst1]; exact hECeq, hTyEq, (fun _ h => nomatch h), ?_⟩ hFin
          intro γ ρ hρ
          have hSub := hρ.subValid
          have hC' : TyWf S [] (.snoc .nil .bool) (C.tsubst (TSub.lift γ)) :=
            hCwf.tsubst (.snoc .nil (.bool .nil)) (hSub.lift .nil .bool (.bool .nil))
          have hScr' := hScrTy.tsubst .nil hSub
          have h0' := h0Ty.tsubst .nil hSub
          have h1' := h1Ty.tsubst .nil hSub
          rw [ty_tsubst_tsubst1] at h0' h1'
          have hRelScr := lowerRes_ir_extRel hSig hSScr hirScr hρ
          have hRel0 := lowerRes_ir_extRel hSig hS0 hir0 hρ
          have hRel1 := lowerRes_ir_extRel hSig hS1 hir1 hρ
          rw [ty_tsubst_tsubst1] at hRel0 hRel1 ⊢
          have hTerm : HasType S [] .nil
              (.boolRec (C.tsubst (TSub.lift γ)) (scr.tsubst γ) (u0.tsubst γ) (u1.tsubst γ))
              ((C.tsubst (TSub.lift γ)).tsubst1 (scr.tsubst γ)) :=
            .boolRec hC' hScr' h0' h1'
          unfold ExtRel at hRelScr
          simp only [OptIRExpr.eval, IRExpr.eval, Tm.tsubst]
          cases hb : irScr.eval ρ with
          | true =>
              rw [hb] at hRelScr
              simp only [↓reduceIte]
              have hCeq := (TyEq.tsubst1_cong .nil hC' hScr' hRelScr.2.2).sym
              have hst : CSteps S
                  (.boolRec (C.tsubst (TSub.lift γ)) (scr.tsubst γ) (u0.tsubst γ) (u1.tsubst γ))
                  (u0.tsubst γ) :=
                (CSteps.boolRec hRelScr.2.1).trans (.single .boolRec_true)
              have hteq : TmEq S [] .nil
                  (.boolRec (C.tsubst (TSub.lift γ)) (scr.tsubst γ) (u0.tsubst γ) (u1.tsubst γ))
                  (u0.tsubst γ) ((C.tsubst (TSub.lift γ)).tsubst1 (scr.tsubst γ)) :=
                (TmEq.boolRec_cong (.refl hC') hRelScr.2.2 (.refl h0') (.refl h1')).trans
                  ((TmEq.boolRec_true hC' h0' h1').conv hCeq)
              exact ExtRel.expand hSig hTerm hst hteq (ExtRel.conv hSig hCeq hRel0)
          | false =>
              rw [hb] at hRelScr
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hCeq := (TyEq.tsubst1_cong .nil hC' hScr' hRelScr.2.2).sym
              have hst : CSteps S
                  (.boolRec (C.tsubst (TSub.lift γ)) (scr.tsubst γ) (u0.tsubst γ) (u1.tsubst γ))
                  (u1.tsubst γ) :=
                (CSteps.boolRec hRelScr.2.1).trans (.single .boolRec_false)
              have hteq : TmEq S [] .nil
                  (.boolRec (C.tsubst (TSub.lift γ)) (scr.tsubst γ) (u0.tsubst γ) (u1.tsubst γ))
                  (u1.tsubst γ) ((C.tsubst (TSub.lift γ)).tsubst1 (scr.tsubst γ)) :=
                (TmEq.boolRec_cong (.refl hC') hRelScr.2.2 (.refl h0') (.refl h1')).trans
                  ((TmEq.boolRec_false hC' h0' h1').conv hCeq)
              exact ExtRel.expand hSig hTerm hst hteq (ExtRel.conv hSig hCeq hRel1)
  | .natRec C z s scr =>
      simp only [lowerTmWith.lowerBody] at hB
      obtain ⟨hCwf, hZTy, hSTy, hScrTy, hTyEq⟩ := ht.inv_natRec hSig
      split at hB
      · cases hB
      · next hC =>
          have hECeq := eraseCoreTy_ok_eq hC
          refine finishLower_sound hSig exp hExp
            ⟨by rw [eraseTyOpt_tsubst1]; exact hECeq, hTyEq, (fun _ h => nomatch h), ?_⟩ hB
          intro γ ρ hρ
          unfold ExtRel
          exact (HasType.natRec hCwf hZTy hSTy hScrTy).tsubst .nil hρ.subValid
      · next T hC =>
          have hECeq := eraseCoreTy_ok_eq hC
          obtain ⟨rScr, hrScr, h1⟩ := except_ok_bind hB
          obtain ⟨irScr, hirScr, h2⟩ := except_ok_bind h1
          obtain ⟨rZ, hrZ, h3⟩ := except_ok_bind h2
          obtain ⟨irZ, hirZ, h4⟩ := except_ok_bind h3
          obtain ⟨rS, hrS, h5⟩ := except_ok_bind h4
          obtain ⟨irS, hirS, hFin⟩ := except_ok_bind h5
          let ec1 : ECtx (n + 1) (.snoc Γ .nat) (.nat :: irΓ) := .keep rfl ec
          let ec2 : ECtx (n + 2) (.snoc (.snoc Γ .nat) C) (T :: .nat :: irΓ) :=
            .keep hECeq.symm ec1
          have hSScr := ihSub ec scr (some .nat) hScrTy
            (fun _ h => by cases h; rfl) hrScr
          have hSZ := ihSub ec z (some (C.tsubst1 .zero)) hZTy
            (fun _ h => by cases h; rfl) hrZ
          have hSS := ihSub ec2 s (some (C.tsubst TSub.natStep)) hSTy
            (fun _ h => by cases h; rfl) hrS
          refine finishLower_sound hSig exp hExp
            ⟨by rw [eraseTyOpt_tsubst1]; exact hECeq, hTyEq, (fun _ h => nomatch h), ?_⟩ hFin
          intro γ ρ hρ
          have hSub := hρ.subValid
          let C' : Ty 0 1 := C.tsubst (TSub.lift γ)
          let z' : Tm 0 0 := z.tsubst γ
          let s' : Tm 0 2 := s.tsubst (TSub.lift2 γ)
          have hC' : TyWf S [] (.snoc .nil .nat) C' :=
            hCwf.tsubst (.snoc .nil (.nat .nil)) (hSub.lift .nil .nat (.nat .nil))
          have hz' : HasType S [] .nil z' (C'.tsubst1 .zero) := by
            have h0 := hZTy.tsubst .nil hSub
            rw [ty_tsubst_tsubst1] at h0; exact h0
          have hs' : HasType S [] (.snoc (.snoc .nil .nat) C') s' (C'.tsubst TSub.natStep) := by
            have hSub1 := hSub.lift .nil .nat (.nat .nil)
            have hSub2 := hSub1.lift (.snoc .nil (.nat .nil)) C hC'
            have h0 := hSTy.tsubst (.snoc (.snoc .nil (.nat .nil)) hC') hSub2
            have hNatStep : (C.tsubst TSub.natStep).tsubst (TSub.lift (TSub.lift γ)) = C'.tsubst TSub.natStep := by
              simp only [C', Ty.tsubst_comp]
              congr 1; funext x
              refine Fin.cases rfl (fun j => ?_) x
              simp only [TSub.comp, TSub.natStep, TSub.lift, Fin.cases_succ,
                Tm.tsubst, Tm.tsubst_tren, Tm.tren_comp]
              exact (Tm.tsubst_ofRen (TRen.shift ∘ TRen.shift) (γ j)).symm
            rw [hNatStep] at h0; exact h0
          have hRelZ : ExtRel S (C'.tsubst1 .zero) z' (some T) (irZ.eval ρ) := by
            have h0 := lowerRes_ir_extRel hSig hSZ hirZ hρ
            rw [ty_tsubst_tsubst1] at h0; exact h0
          have hRelScr := lowerRes_ir_extRel hSig hSScr hirScr hρ
          unfold ExtRel at hRelScr
          simp only [OptIRExpr.eval, IRExpr.eval, Tm.tsubst, ty_tsubst_tsubst1]
          have hInd : ∀ (k : Nat) (w : Tm 0 0),
              HasType S [] .nil w .nat → BigEval S .nat w (reifyNat k) →
              ExtRel S (C'.tsubst1 w) (.natRec C' z' s' w) (some T)
                (natFoldHost (irZ.eval ρ) (fun k' ih => irS.eval (ih, k', ρ)) k) := by
            intro k
            induction k with
            | zero =>
                intro w hw hbw
                cases hbw with
                | zero hst =>
                    have hweq := (hst.preserves hSig hw).1
                    have hCeq := (TyEq.tsubst1_cong .nil hC' hw hweq).sym
                    have hRecTy : HasType S [] .nil (.natRec C' z' s' w) (C'.tsubst1 w) :=
                      .natRec hC' hz' hs' hw
                    have hRecSt : CSteps S (.natRec C' z' s' w) z' :=
                      (CSteps.natRec hst).trans (.single .natRec_zero)
                    have hRecEq : TmEq S [] .nil (.natRec C' z' s' w) z' (C'.tsubst1 w) :=
                      (TmEq.natRec_cong hC' (.refl hC') (.refl hz') (.refl hs') hweq).trans
                        ((TmEq.natRec_zero hC' hz' hs').conv hCeq)
                    exact ExtRel.expand hSig hRecTy hRecSt hRecEq (ExtRel.conv hSig hCeq hRelZ)
            | succ k ihk =>
                intro w hw hbw
                cases hbw with
                | @succ _ u _ hst hbu =>
                    obtain ⟨hweq, htsucc⟩ := hst.preserves hSig hw
                    obtain ⟨hu, _⟩ := htsucc.inv_succ hSig
                    have hueq := hbu.tmEq_nat hSig hu
                    have hRelU : ExtRel S .nat u (some .nat) k := by
                      unfold ExtRel; exact ⟨hu, hbu, hueq⟩
                    have hIH := ihk u hu hbu
                    let ihVal := natFoldHost (irZ.eval ρ) (fun k' ih => irS.eval (ih, k', ρ)) k
                    let ihTm := Tm.natRec C' z' s' u
                    let γ1 : TSub 0 0 (n + 1) := TSub.cons u γ
                    let γ2 : TSub 0 0 (n + 2) := TSub.cons ihTm γ1
                    have hSub1 : SubExtRel S ec1 γ1 (k, ρ) := by
                      refine ⟨?_, ?_⟩
                      · simp only [γ1, TSub.cons, Fin.cases_zero, Ty.tsubst]
                        exact hRelU
                      · rw [tsub_cons_tail]; exact hρ
                    have hSub2 : SubExtRel S ec2 γ2 (ihVal, k, ρ) := by
                      refine ⟨?_, ?_⟩
                      · simp only [γ2, TSub.cons, Fin.cases_zero]
                        rw [tsub_cons_tail, ty_tsubst_cons]
                        exact hIH
                      · rw [tsub_cons_tail]; exact hSub1
                    have hStepRel := lowerRes_ir_extRel hSig hSS hirS hSub2
                    rw [tm_tsubst_cons2, ty_tsubst_natStep_cons2] at hStepRel
                    rw [natFoldHost_succ]
                    have hCeq := (TyEq.tsubst1_cong .nil hC' hw hweq).sym
                    have hRecTy : HasType S [] .nil (.natRec C' z' s' w) (C'.tsubst1 w) :=
                      .natRec hC' hz' hs' hw
                    have hRecSt : CSteps S (.natRec C' z' s' w) (s'.tsubst2 u ihTm) :=
                      (CSteps.natRec hst).trans (.single .natRec_succ)
                    have hRecEq : TmEq S [] .nil (.natRec C' z' s' w) (s'.tsubst2 u ihTm) (C'.tsubst1 w) :=
                      (TmEq.natRec_cong hC' (.refl hC') (.refl hz') (.refl hs') hweq).trans
                        ((TmEq.natRec_succ hC' hz' hs' hu).conv hCeq)
                    exact ExtRel.expand hSig hRecTy hRecSt hRecEq (ExtRel.conv hSig hCeq hStepRel)
          exact hInd (irScr.eval ρ) (scr.tsubst γ) hRelScr.1 hRelScr.2.1
  | .inl u =>
      cases exp with
      | none => simp [lowerTmWith.lowerBody] at hB
      | some E =>
          have hTE := hExp E rfl; subst T_true
          cases E with
          | sum A B =>
              simp only [lowerTmWith.lowerBody] at hB
              obtain ⟨eA, hEA, h1⟩ := except_ok_bind hB
              obtain ⟨eB, hEB, h2⟩ := except_ok_bind h1
              have hEAeq := eraseCoreTy_ok_eq hEA
              have hEBeq := eraseCoreTy_ok_eq hEB
              obtain ⟨A', B', _, _, hu', hSumEq⟩ := ht.inv_inl hSig
              obtain ⟨hA'A, _⟩ := hSumEq.sum_inj hSig
              have huA : HasType S [] Γ u A := .conv hu' hA'A
              cases eA with
              | none =>
                  injection h2 with hr; subst hr
                  refine ⟨by simp [eraseTyOpt, ← hEAeq, ← hEBeq],
                    .refl (ht.tyWf hSig), fun _ h => by cases h; rfl, ?_⟩
                  intro γ ρ hρ
                  have hInlTy := ht.tsubst .nil hρ.subValid
                  unfold ExtRel
                  refine ⟨hInlTy, u.tsubst γ, .refl, .refl hInlTy, ?_⟩
                  rw [eraseTyOpt_tsubst, ← hEAeq]
                  exact ⟨rfl, huA.tsubst .nil hρ.subValid⟩
              | some tA =>
                  obtain ⟨rU, hrU, h3⟩ := except_ok_bind h2
                  obtain ⟨irU, hirU, h4⟩ := except_ok_bind h3
                  injection h4 with hr; subst hr
                  have hSU := ihSub ec u (some A) huA
                    (fun _ h => by cases h; rfl) hrU
                  refine ⟨by simp [eraseTyOpt, ← hEAeq, ← hEBeq],
                    .refl (ht.tyWf hSig), fun _ h => by cases h; rfl, ?_⟩
                  intro γ ρ hρ
                  have hInlTy := ht.tsubst .nil hρ.subValid
                  have hRelU := lowerRes_ir_extRel hSig hSU hirU hρ
                  unfold ExtRel
                  refine ⟨hInlTy, u.tsubst γ, .refl, .refl hInlTy, ?_⟩
                  rw [eraseTyOpt_tsubst, ← hEAeq]
                  exact ⟨rfl, hRelU⟩
          | empty | unit | bool | nat | pi _ _ | sigma _ _ | pathP _ _ _ =>
              simp [lowerTmWith.lowerBody] at hB
  | .inr v =>
      cases exp with
      | none => simp [lowerTmWith.lowerBody] at hB
      | some E =>
          have hTE := hExp E rfl; subst T_true
          cases E with
          | sum A B =>
              simp only [lowerTmWith.lowerBody] at hB
              obtain ⟨eA, hEA, h1⟩ := except_ok_bind hB
              obtain ⟨eB, hEB, h2⟩ := except_ok_bind h1
              have hEAeq := eraseCoreTy_ok_eq hEA
              have hEBeq := eraseCoreTy_ok_eq hEB
              obtain ⟨A', B', _, _, hv', hSumEq⟩ := ht.inv_inr hSig
              obtain ⟨_, hB'B⟩ := hSumEq.sum_inj hSig
              have hvB : HasType S [] Γ v B := .conv hv' hB'B
              cases eB with
              | none =>
                  injection h2 with hr; subst hr
                  refine ⟨by simp [eraseTyOpt, ← hEAeq, ← hEBeq],
                    .refl (ht.tyWf hSig), fun _ h => by cases h; rfl, ?_⟩
                  intro γ ρ hρ
                  have hInrTy := ht.tsubst .nil hρ.subValid
                  unfold ExtRel
                  refine ⟨hInrTy, v.tsubst γ, .refl, .refl hInrTy, ?_⟩
                  rw [eraseTyOpt_tsubst, ← hEBeq]
                  exact ⟨rfl, hvB.tsubst .nil hρ.subValid⟩
              | some tB =>
                  obtain ⟨rV, hrV, h3⟩ := except_ok_bind h2
                  obtain ⟨irV, hirV, h4⟩ := except_ok_bind h3
                  injection h4 with hr; subst hr
                  have hSV := ihSub ec v (some B) hvB
                    (fun _ h => by cases h; rfl) hrV
                  refine ⟨by simp [eraseTyOpt, ← hEAeq, ← hEBeq],
                    .refl (ht.tyWf hSig), fun _ h => by cases h; rfl, ?_⟩
                  intro γ ρ hρ
                  have hInrTy := ht.tsubst .nil hρ.subValid
                  have hRelV := lowerRes_ir_extRel hSig hSV hirV hρ
                  unfold ExtRel
                  refine ⟨hInrTy, v.tsubst γ, .refl, .refl hInrTy, ?_⟩
                  rw [eraseTyOpt_tsubst, ← hEBeq]
                  exact ⟨rfl, hRelV⟩
          | empty | unit | bool | nat | pi _ _ | sigma _ _ | pathP _ _ _ =>
              simp [lowerTmWith.lowerBody] at hB
  | .sumRec C u v scr =>
      simp only [lowerTmWith.lowerBody] at hB
      obtain ⟨eC, hEC, h1⟩ := except_ok_bind hB
      obtain ⟨A0, B0, hA0wf, hB0wf, hCwf, huTy, hvTy, hScrTy, hTyEq⟩ := ht.inv_sumRec hSig
      have hECeq := eraseCoreTy_ok_eq hEC
      cases eC with
      | none =>
          refine finishLower_sound hSig exp hExp
            ⟨by rw [eraseTyOpt_tsubst1]; exact hECeq, hTyEq, (fun _ h => nomatch h), ?_⟩ h1
          intro γ ρ hρ
          unfold ExtRel
          exact (HasType.sumRec hA0wf hB0wf hCwf huTy hvTy hScrTy).tsubst .nil hρ.subValid
      | some T =>
          obtain ⟨rScr, hrScr, h2⟩ := except_ok_bind h1
          have hSScr := ihSub ec scr none hScrTy (fun _ h => nomatch h) hrScr
          cases hRty : rScr.ty with
          | empty | unit | bool | nat | pi _ _ | sigma _ _ | pathP _ _ _ =>
              rw [hRty] at h2; cases h2
          | sum A B =>
              rw [hRty] at h2
              have hSumEq : TyEq S [] Γ (.sum A B) (.sum A0 B0) := by
                rw [← hRty]; exact hSScr.2.1
              obtain ⟨hAA0, hBB0⟩ := hSumEq.sum_inj hSig
              have hAwf : TyWf S [] Γ A := (hAA0.tyWfs hSig).1
              have hBwf : TyWf S [] Γ B := (hBB0.tyWfs hSig).1
              have huA : HasType S [] (.snoc Γ A) u (C.tsubst TSub.inlSub) :=
                huTy.ctxConv1 hAwf hAA0
              have hvB : HasType S [] (.snoc Γ B) v (C.tsubst TSub.inrSub) :=
                hvTy.ctxConv1 hBwf hBB0
              dsimp only at h2
              split at h2
              · cases h2
              · cases h2
              · next eA eB hA hB' =>
                  have hEAeq := eraseCoreTy_ok_eq hA
                  have hEBeq := eraseCoreTy_ok_eq hB'
                  obtain ⟨irScr, hirScr, h3⟩ := except_ok_bind h2
                  obtain ⟨irU, hirU, h4⟩ := except_ok_bind h3
                  obtain ⟨irV, hirV, hFin⟩ := except_ok_bind h4
                  refine finishLower_sound hSig exp hExp
                    ⟨by rw [eraseTyOpt_tsubst1]; exact hECeq, hTyEq, (fun _ h => nomatch h), ?_⟩ hFin
                  intro γ ρ hρ
                  have hSub := hρ.subValid
                  let C' : Ty 0 1 := C.tsubst (TSub.lift γ)
                  let u' : Tm 0 1 := u.tsubst (TSub.lift γ)
                  let v' : Tm 0 1 := v.tsubst (TSub.lift γ)
                  have hA' : TyWf S [] .nil (A.tsubst γ) := hAwf.tsubst .nil hSub
                  have hB'wf : TyWf S [] .nil (B.tsubst γ) := hBwf.tsubst .nil hSub
                  have hA0' : TyWf S [] .nil (A0.tsubst γ) := hA0wf.tsubst .nil hSub
                  have hB0' : TyWf S [] .nil (B0.tsubst γ) := hB0wf.tsubst .nil hSub
                  have hC'0 : TyWf S [] (.snoc .nil (.sum (A0.tsubst γ) (B0.tsubst γ))) C' :=
                    hCwf.tsubst (.snoc .nil (.sum hA0' hB0')) (hSub.lift .nil (.sum A0 B0) (.sum hA0' hB0'))
                  have hC' : TyWf S [] (.snoc .nil (.sum (A.tsubst γ) (B.tsubst γ))) C' :=
                    hC'0.ctxConv1 (.sum hA' hB'wf) (hSumEq.tsubst .nil hSub)
                  have hu' : HasType S [] (.snoc .nil (A.tsubst γ)) u' (C'.tsubst TSub.inlSub) := by
                    have h0 := huA.tsubst (.snoc .nil hA') (hSub.lift .nil A hA')
                    have hInl : (C.tsubst TSub.inlSub).tsubst (TSub.lift γ) = C'.tsubst TSub.inlSub := by
                      simp only [C', Ty.tsubst_comp]; congr 1; funext x
                      refine Fin.cases rfl (fun j => ?_) x
                      simp only [TSub.comp, TSub.inlSub, TSub.lift, Fin.cases_succ, Tm.tsubst, Tm.tsubst_tren]
                      exact (Tm.tsubst_ofRen TRen.shift (γ j)).symm
                    rw [hInl] at h0; exact h0
                  have hv' : HasType S [] (.snoc .nil (B.tsubst γ)) v' (C'.tsubst TSub.inrSub) := by
                    have h0 := hvB.tsubst (.snoc .nil hB'wf) (hSub.lift .nil B hB'wf)
                    have hInr : (C.tsubst TSub.inrSub).tsubst (TSub.lift γ) = C'.tsubst TSub.inrSub := by
                      simp only [C', Ty.tsubst_comp]; congr 1; funext x
                      refine Fin.cases rfl (fun j => ?_) x
                      simp only [TSub.comp, TSub.inrSub, TSub.lift, Fin.cases_succ, Tm.tsubst, Tm.tsubst_tren]
                      exact (Tm.tsubst_ofRen TRen.shift (γ j)).symm
                    rw [hInr] at h0; exact h0
                  have hRelScr0 := lowerRes_ir_extRel hSig hSScr hirScr hρ
                  have hRelScr := ExtRel.conv hSig (hSumEq.sym.tsubst .nil hSub) hRelScr0
                  have hRecTy : HasType S [] .nil (.sumRec C' u' v' (scr.tsubst γ))
                      (C'.tsubst1 (scr.tsubst γ)) :=
                    .sumRec hA' hB'wf hC' hu' hv' hRelScr.hasType
                  unfold ExtRel at hRelScr
                  simp only [OptIRExpr.eval, IRExpr.eval, Tm.tsubst, ty_tsubst_tsubst1]
                  cases hVal : irScr.eval ρ with
                  | inl aVal =>
                      rw [hVal] at hRelScr
                      obtain ⟨hScrT, aTm, hstA, heqA, haRel⟩ := hRelScr
                      have hCeq := (TyEq.tsubst1_cong .nil hC' hScrT heqA).sym
                      have hRecSt : CSteps S (.sumRec C' u' v' (scr.tsubst γ)) (u'.tsubst1 aTm) :=
                        (CSteps.sumRec hstA).trans (.single .sumRec_inl)
                      have hRecEq : ∀ haTy : HasType S [] .nil aTm (A.tsubst γ),
                          TmEq S [] .nil (.sumRec C' u' v' (scr.tsubst γ)) (u'.tsubst1 aTm)
                            (C'.tsubst1 (scr.tsubst γ)) := fun haTy =>
                        (TmEq.sumRec_cong hA' hB'wf (.refl hC') (.refl hu') (.refl hv') heqA).trans
                          ((TmEq.sumRec_inl hA' hB'wf hC' hu' hv' haTy).conv hCeq)
                      cases eA with
                      | some tA' =>
                          simp only [lowerSumBranch, Option.getD_some] at hirU aVal ⊢
                          obtain ⟨rU, hrU, hExU⟩ := except_ok_bind hirU
                          have hSU := ihSub (.keep hEAeq.symm ec) u
                            (some (C.tsubst TSub.inlSub)) huA (fun _ h => by cases h; rfl) hrU
                          rw [eraseTyOpt_tsubst, ← hEAeq] at haRel
                          obtain ⟨_, haExt⟩ := haRel
                          have hSubA : SubExtRel S (.keep hEAeq.symm ec) (TSub.cons aTm γ) (aVal, ρ) := by
                            refine ⟨?_, ?_⟩
                            · simp only [TSub.cons, Fin.cases_zero, tsub_cons_tail]; exact haExt
                            · rw [tsub_cons_tail]; exact hρ
                          have hURel := lowerRes_ir_extRel hSig hSU hExU hSubA
                          rw [tm_tsubst_cons, ty_tsubst_inlSub_cons] at hURel
                          exact ExtRel.expand hSig hRecTy hRecSt (hRecEq haExt.hasType)
                            (ExtRel.conv hSig hCeq hURel)
                      | none =>
                          simp only [lowerSumBranch, Option.getD_none] at hirU aVal ⊢
                          obtain ⟨rU, hrU, h5⟩ := except_ok_bind hirU
                          obtain ⟨irU0, hExU, h6⟩ := except_ok_bind h5
                          injection h6 with hUeq; subst hUeq
                          have hSU := ihSub (.drop hEAeq.symm ec) u
                            (some (C.tsubst TSub.inlSub)) huA (fun _ h => by cases h; rfl) hrU
                          rw [eraseTyOpt_tsubst, ← hEAeq] at haRel
                          obtain ⟨_, haTy⟩ := haRel
                          have hSubA : SubExtRel S (.drop hEAeq.symm ec) (TSub.cons aTm γ) ρ := by
                            refine ⟨?_, ?_⟩
                            · simp only [TSub.cons, Fin.cases_zero, tsub_cons_tail]; exact haTy
                            · rw [tsub_cons_tail]; exact hρ
                          have hURel := lowerRes_ir_extRel hSig hSU hExU hSubA
                          rw [tm_tsubst_cons, ty_tsubst_inlSub_cons] at hURel
                          rw [IRExpr.eval_weaken1]
                          exact ExtRel.expand hSig hRecTy hRecSt (hRecEq haTy)
                            (ExtRel.conv hSig hCeq hURel)
                  | inr bVal =>
                      rw [hVal] at hRelScr
                      obtain ⟨hScrT, bTm, hstB, heqB, hbRel⟩ := hRelScr
                      have hCeq := (TyEq.tsubst1_cong .nil hC' hScrT heqB).sym
                      have hRecSt : CSteps S (.sumRec C' u' v' (scr.tsubst γ)) (v'.tsubst1 bTm) :=
                        (CSteps.sumRec hstB).trans (.single .sumRec_inr)
                      have hRecEq : ∀ hbTy : HasType S [] .nil bTm (B.tsubst γ),
                          TmEq S [] .nil (.sumRec C' u' v' (scr.tsubst γ)) (v'.tsubst1 bTm)
                            (C'.tsubst1 (scr.tsubst γ)) := fun hbTy =>
                        (TmEq.sumRec_cong hA' hB'wf (.refl hC') (.refl hu') (.refl hv') heqB).trans
                          ((TmEq.sumRec_inr hA' hB'wf hC' hu' hv' hbTy).conv hCeq)
                      cases eB with
                      | some tB' =>
                          simp only [lowerSumBranch, Option.getD_some] at hirV bVal ⊢
                          obtain ⟨rV, hrV, hExV⟩ := except_ok_bind hirV
                          have hSV := ihSub (.keep hEBeq.symm ec) v
                            (some (C.tsubst TSub.inrSub)) hvB (fun _ h => by cases h; rfl) hrV
                          rw [eraseTyOpt_tsubst, ← hEBeq] at hbRel
                          obtain ⟨_, hbExt⟩ := hbRel
                          have hSubB : SubExtRel S (.keep hEBeq.symm ec) (TSub.cons bTm γ) (bVal, ρ) := by
                            refine ⟨?_, ?_⟩
                            · simp only [TSub.cons, Fin.cases_zero, tsub_cons_tail]; exact hbExt
                            · rw [tsub_cons_tail]; exact hρ
                          have hVRel := lowerRes_ir_extRel hSig hSV hExV hSubB
                          rw [tm_tsubst_cons, ty_tsubst_inrSub_cons] at hVRel
                          exact ExtRel.expand hSig hRecTy hRecSt (hRecEq hbExt.hasType)
                            (ExtRel.conv hSig hCeq hVRel)
                      | none =>
                          simp only [lowerSumBranch, Option.getD_none] at hirV bVal ⊢
                          obtain ⟨rV, hrV, h5⟩ := except_ok_bind hirV
                          obtain ⟨irV0, hExV, h6⟩ := except_ok_bind h5
                          injection h6 with hVeq; subst hVeq
                          have hSV := ihSub (.drop hEBeq.symm ec) v
                            (some (C.tsubst TSub.inrSub)) hvB (fun _ h => by cases h; rfl) hrV
                          rw [eraseTyOpt_tsubst, ← hEBeq] at hbRel
                          obtain ⟨_, hbTy⟩ := hbRel
                          have hSubB : SubExtRel S (.drop hEBeq.symm ec) (TSub.cons bTm γ) ρ := by
                            refine ⟨?_, ?_⟩
                            · simp only [TSub.cons, Fin.cases_zero, tsub_cons_tail]; exact hbTy
                            · rw [tsub_cons_tail]; exact hρ
                          have hVRel := lowerRes_ir_extRel hSig hSV hExV hSubB
                          rw [tm_tsubst_cons, ty_tsubst_inrSub_cons] at hVRel
                          rw [IRExpr.eval_weaken1]
                          exact ExtRel.expand hSig hRecTy hRecSt (hRecEq hbTy)
                            (ExtRel.conv hSig hCeq hVRel)
  | .lam A body =>
      simp only [lowerTmWith.lowerBody] at hB
      obtain ⟨B0, hAwf, hBodyTy0, hPiEq⟩ := ht.inv_lam hSig
      split at hB
      · cases hB
      · next tA hA =>
          have hEAeq := eraseCoreTy_ok_eq hA
          cases exp with
          | some E =>
              have hTE := hExp E rfl; subst T_true
              cases E with
              | pi A' B' =>
                  obtain ⟨hAA', hB0B'⟩ := hPiEq.pi_inj hSig
                  have hBodyB' : HasType S [] (.snoc Γ A) body B' := .conv hBodyTy0 hB0B'
                  obtain ⟨rB, hrB, hFin⟩ := except_ok_bind hB
                  have hSB := ihSub (.keep hEAeq.symm ec) body (some B')
                    hBodyB' (fun _ h => by cases h; rfl) hrB
                  have hRBty : rB.ty = B' := hSB.2.2.1 B' rfl
                  cases rB with
                  | mk rty rir rex =>
                      simp only at hRBty
                      subst hRBty
                      cases rex with
                      | erased =>
                          have hErB : eraseTyOpt rty = none := hSB.1.symm
                          refine finishLower_sound hSig (some (.pi A' rty)) hExp ?_ hFin
                          refine ⟨by simp [eraseTyOpt, ← hEAeq, hErB],
                            .pi hAwf hAA' (.refl (hBodyB'.tyWf hSig)), (fun _ h => nomatch h), ?_⟩
                          intro γ ρ hρ
                          unfold ExtRel
                          exact (HasType.lam hAwf hBodyB').tsubst .nil hρ.subValid
                      | kept eB =>
                          rename_i tB
                          have hErB : eraseTyOpt rty = some tB := hSB.1.symm
                          refine finishLower_sound hSig (some (.pi A' rty)) hExp ?_ hFin
                          refine ⟨by simp [eraseTyOpt, ← hEAeq, hErB],
                            .pi hAwf hAA' (.refl (hBodyB'.tyWf hSig)), (fun _ h => nomatch h), ?_⟩
                          intro γ ρ hρ
                          have hLamTy := (HasType.lam hAwf hBodyB').tsubst .nil hρ.subValid
                          unfold ExtRel
                          refine ⟨hLamTy, ?_⟩
                          simp only [Ty.tsubst, eraseTyOpt_tsubst, ← hEAeq, hErB]
                          refine ⟨trivial, fun u x hux => ?_⟩
                          have hSubA : SubExtRel S (.keep hEAeq.symm ec) (TSub.cons u γ) (x, ρ) := by
                            refine ⟨?_, ?_⟩
                            · simp only [TSub.cons, Fin.cases_zero, tsub_cons_tail]; exact hux
                            · rw [tsub_cons_tail]; exact hρ
                          have hBRel := hSB.2.2.2 (TSub.cons u γ) (x, ρ) hSubA
                          rw [ty_tsubst_cons, tm_tsubst_cons] at hBRel
                          have hAppTy : HasType S [] .nil (.app ((Tm.lam A body).tsubst γ) u)
                              ((rty.tsubst (TSub.lift γ)).tsubst1 u) := .app hLamTy hux.hasType
                          have hAγ := hAwf.tsubst .nil hρ.subValid
                          have hBodyγ := hBodyB'.tsubst (.snoc .nil hAγ) (hρ.subValid.lift .nil A hAγ)
                          have hBeta := TmEq.pi_beta hAγ hBodyγ hux.hasType
                          exact ExtRel.expand hSig hAppTy (.single .pi_beta) hBeta hBRel
              | empty | unit | bool | nat | sum _ _ | sigma _ _ | pathP _ _ _ => cases hB
          | none =>
              obtain ⟨rB, hrB, h1⟩ := except_ok_bind hB
              have hSB := ihSub (.keep hEAeq.symm ec) body none hBodyTy0
                (fun _ h => nomatch h) hrB
              cases rB with
              | mk rty rir rex =>
                  cases rex with
                  | erased =>
                      injection h1 with hr; subst hr
                      have hErB : eraseTyOpt rty = none := hSB.1.symm
                      have hBodyR : HasType S [] (.snoc Γ A) body rty := .conv hBodyTy0 hSB.2.1.sym
                      refine ⟨by simp [eraseTyOpt, ← hEAeq, hErB],
                        (TyEq.pi hAwf (.refl hAwf) hSB.2.1).trans hPiEq, (fun _ h => nomatch h), ?_⟩
                      intro γ ρ hρ
                      unfold ExtRel
                      exact (HasType.lam hAwf hBodyR).tsubst .nil hρ.subValid
                  | kept eB =>
                      rename_i tB
                      injection h1 with hr; subst hr
                      have hErB : eraseTyOpt rty = some tB := hSB.1.symm
                      have hBodyR : HasType S [] (.snoc Γ A) body rty := .conv hBodyTy0 hSB.2.1.sym
                      refine ⟨by simp [eraseTyOpt, ← hEAeq, hErB],
                        (TyEq.pi hAwf (.refl hAwf) hSB.2.1).trans hPiEq, (fun _ h => nomatch h), ?_⟩
                      intro γ ρ hρ
                      have hLamTy := (HasType.lam hAwf hBodyR).tsubst .nil hρ.subValid
                      unfold ExtRel
                      refine ⟨hLamTy, ?_⟩
                      simp only [Ty.tsubst, eraseTyOpt_tsubst, ← hEAeq, hErB]
                      refine ⟨trivial, fun u x hux => ?_⟩
                      have hSubA : SubExtRel S (.keep hEAeq.symm ec) (TSub.cons u γ) (x, ρ) := by
                        refine ⟨?_, ?_⟩
                        · simp only [TSub.cons, Fin.cases_zero, tsub_cons_tail]; exact hux
                        · rw [tsub_cons_tail]; exact hρ
                      have hBRel := hSB.2.2.2 (TSub.cons u γ) (x, ρ) hSubA
                      rw [ty_tsubst_cons, tm_tsubst_cons] at hBRel
                      have hAppTy : HasType S [] .nil (.app ((Tm.lam A body).tsubst γ) u)
                          ((rty.tsubst (TSub.lift γ)).tsubst1 u) := .app hLamTy hux.hasType
                      have hAγ := hAwf.tsubst .nil hρ.subValid
                      have hBodyγ := hBodyR.tsubst (.snoc .nil hAγ) (hρ.subValid.lift .nil A hAγ)
                      have hBeta := TmEq.pi_beta hAγ hBodyγ hux.hasType
                      exact ExtRel.expand hSig hAppTy (.single .pi_beta) hBeta hBRel
      · next hA =>
          have hEAeq := eraseCoreTy_ok_eq hA
          cases exp with
          | some E =>
              have hTE := hExp E rfl; subst T_true
              cases E with
              | pi A' B' =>
                  obtain ⟨hAA', hB0B'⟩ := hPiEq.pi_inj hSig
                  have hBodyB' : HasType S [] (.snoc Γ A) body B' := .conv hBodyTy0 hB0B'
                  obtain ⟨rB, hrB, hFin⟩ := except_ok_bind hB
                  have hSB := ihSub (.drop hEAeq.symm ec) body (some B')
                    hBodyB' (fun _ h => by cases h; rfl) hrB
                  have hRBty : rB.ty = B' := hSB.2.2.1 B' rfl
                  have hErB : eraseTyOpt B' = rB.irTy := by rw [← hRBty]; exact hSB.1.symm
                  have hLamSound : LowerSound S ec (.lam A body) (.pi A' B') none
                      ⟨.pi A B', rB.irTy, rB.expr⟩ := by
                    refine ⟨by simp [eraseTyOpt, ← hEAeq, hErB]; cases rB.irTy <;> rfl,
                      .pi hAwf hAA' (.refl (hBodyB'.tyWf hSig)), (fun _ h => nomatch h), ?_⟩
                    intro γ ρ hρ
                    have hLamTy := (HasType.lam hAwf hBodyB').tsubst .nil hρ.subValid
                    cases rB with
                    | mk rty rir rex =>
                        simp only at hRBty hErB ⊢
                        subst hRBty
                        cases rex with
                        | erased => unfold ExtRel; exact hLamTy
                        | kept eB =>
                            rename_i tB
                            unfold ExtRel
                            refine ⟨hLamTy, ?_⟩
                            simp only [Ty.tsubst, eraseTyOpt_tsubst, ← hEAeq, hErB]
                            refine ⟨trivial, fun u hu => ?_⟩
                            have hSubA : SubExtRel S (.drop hEAeq.symm ec) (TSub.cons u γ) ρ := by
                              refine ⟨?_, ?_⟩
                              · simp only [TSub.cons, Fin.cases_zero, tsub_cons_tail]; exact hu
                              · rw [tsub_cons_tail]; exact hρ
                            have hBRel := hSB.2.2.2 (TSub.cons u γ) ρ hSubA
                            rw [ty_tsubst_cons, tm_tsubst_cons] at hBRel
                            have hAppTy : HasType S [] .nil (.app ((Tm.lam A body).tsubst γ) u)
                                ((rty.tsubst (TSub.lift γ)).tsubst1 u) := .app hLamTy hu
                            have hAγ := hAwf.tsubst .nil hρ.subValid
                            have hBodyγ := hBodyB'.tsubst (.snoc .nil hAγ) (hρ.subValid.lift .nil A hAγ)
                            have hBeta := TmEq.pi_beta hAγ hBodyγ hu
                            exact ExtRel.expand hSig hAppTy (.single .pi_beta) hBeta hBRel
                  exact finishLower_sound hSig (some (.pi A' B')) hExp hLamSound hFin
              | empty | unit | bool | nat | sum _ _ | sigma _ _ | pathP _ _ _ => cases hB
          | none =>
              obtain ⟨rB, hrB, h1⟩ := except_ok_bind hB
              injection h1 with hr; subst hr
              have hSB := ihSub (.drop hEAeq.symm ec) body none hBodyTy0
                (fun _ h => nomatch h) hrB
              have hErB : eraseTyOpt rB.ty = rB.irTy := hSB.1.symm
              have hBodyR : HasType S [] (.snoc Γ A) body rB.ty := .conv hBodyTy0 hSB.2.1.sym
              refine ⟨by simp [eraseTyOpt, ← hEAeq, hErB]; cases rB.irTy <;> rfl,
                (TyEq.pi hAwf (.refl hAwf) hSB.2.1).trans hPiEq, (fun _ h => nomatch h), ?_⟩
              intro γ ρ hρ
              have hLamTy := (HasType.lam hAwf hBodyR).tsubst .nil hρ.subValid
              cases rB with
              | mk rty rir rex =>
                  simp only at hErB ⊢
                  cases rex with
                  | erased => unfold ExtRel; exact hLamTy
                  | kept eB =>
                      rename_i tB
                      unfold ExtRel
                      refine ⟨hLamTy, ?_⟩
                      simp only [Ty.tsubst, eraseTyOpt_tsubst, ← hEAeq, hErB]
                      refine ⟨trivial, fun u hu => ?_⟩
                      have hSubA : SubExtRel S (.drop hEAeq.symm ec) (TSub.cons u γ) ρ := by
                        refine ⟨?_, ?_⟩
                        · simp only [TSub.cons, Fin.cases_zero, tsub_cons_tail]; exact hu
                        · rw [tsub_cons_tail]; exact hρ
                      have hBRel := hSB.2.2.2 (TSub.cons u γ) ρ hSubA
                      rw [ty_tsubst_cons, tm_tsubst_cons] at hBRel
                      have hAppTy : HasType S [] .nil (.app ((Tm.lam A body).tsubst γ) u)
                          ((rty.tsubst (TSub.lift γ)).tsubst1 u) := .app hLamTy hu
                      have hAγ := hAwf.tsubst .nil hρ.subValid
                      have hBodyγ := hBodyR.tsubst (.snoc .nil hAγ) (hρ.subValid.lift .nil A hAγ)
                      have hBeta := TmEq.pi_beta hAγ hBodyγ hu
                      exact ExtRel.expand hSig hAppTy (.single .pi_beta) hBeta hBRel
  | .app f u =>
      simp only [lowerTmWith.lowerBody] at hB
      obtain ⟨A0, B0, hfTy, huTy, hTyEq⟩ := ht.inv_app hSig
      obtain ⟨rF, hrF, h1⟩ := except_ok_bind hB
      have hSF := ihSub ec f none hfTy (fun _ h => nomatch h) hrF
      cases hRty : rF.ty with
      | empty | unit | bool | nat | sum _ _ | sigma _ _ | pathP _ _ _ =>
          rw [hRty] at h1; cases h1
      | pi A B =>
          rw [hRty] at h1
          have hPiEq : TyEq S [] Γ (.pi A B) (.pi A0 B0) := by rw [← hRty]; exact hSF.2.1
          obtain ⟨hAA0, hBB0⟩ := hPiEq.pi_inj hSig
          have huA : HasType S [] Γ u A := .conv huTy hAA0.sym
          have hBsubEq : TyEq S [] Γ (B.tsubst1 u) T_true :=
            (hBB0.tsubst1 ht.ctxWf huA).trans hTyEq
          obtain ⟨eA, hEA, h2⟩ := except_ok_bind h1
          obtain ⟨eB, hEB, h3⟩ := except_ok_bind h2
          have hEAeq := eraseCoreTy_ok_eq hEA
          have hEBeq := eraseCoreTy_ok_eq hEB
          cases eB with
          | none =>
              refine finishLower_sound hSig exp hExp
                ⟨by rw [eraseTyOpt_tsubst1]; exact hEBeq, hBsubEq, (fun _ h => nomatch h), ?_⟩ h3
              intro γ ρ hρ
              have hfAB : HasType S [] Γ f (.pi A B) := .conv hfTy hPiEq.sym
              unfold ExtRel
              exact (HasType.app hfAB huA).tsubst .nil hρ.subValid
          | some tB =>
              cases eA with
              | none =>
                  obtain ⟨irF, hirF, hFin⟩ := except_ok_bind h3
                  refine finishLower_sound hSig exp hExp
                    ⟨by rw [eraseTyOpt_tsubst1]; exact hEBeq, hBsubEq, (fun _ h => nomatch h), ?_⟩ hFin
                  intro γ ρ hρ
                  have hRelF0 := lowerRes_ir_extRel hSig hSF hirF hρ
                  have hRelF := ExtRel.conv hSig (hPiEq.sym.tsubst .nil hρ.subValid) hRelF0
                  unfold ExtRel at hRelF
                  simp only [Ty.tsubst, eraseTyOpt_tsubst, ← hEAeq, ← hEBeq] at hRelF
                  obtain ⟨_, _, hfAll⟩ := hRelF
                  rw [ty_tsubst_tsubst1]
                  exact hfAll (u.tsubst γ) (huA.tsubst .nil hρ.subValid)
              | some tA =>
                  obtain ⟨irF, hirF, h4⟩ := except_ok_bind h3
                  obtain ⟨rU, hrU, h5⟩ := except_ok_bind h4
                  obtain ⟨irU, hirU, hFin⟩ := except_ok_bind h5
                  have hSU := ihSub ec u (some A) huA
                    (fun _ h => by cases h; rfl) hrU
                  refine finishLower_sound hSig exp hExp
                    ⟨by rw [eraseTyOpt_tsubst1]; exact hEBeq, hBsubEq, (fun _ h => nomatch h), ?_⟩ hFin
                  intro γ ρ hρ
                  have hRelF0 := lowerRes_ir_extRel hSig hSF hirF hρ
                  have hRelF := ExtRel.conv hSig (hPiEq.sym.tsubst .nil hρ.subValid) hRelF0
                  have hRelU := lowerRes_ir_extRel hSig hSU hirU hρ
                  unfold ExtRel at hRelF
                  simp only [Ty.tsubst, eraseTyOpt_tsubst, ← hEAeq, ← hEBeq] at hRelF
                  obtain ⟨_, _, hfAll⟩ := hRelF
                  rw [ty_tsubst_tsubst1]
                  exact hfAll (u.tsubst γ) (irU.eval ρ) hRelU
  | .pair u v =>
      cases exp with
      | none => simp [lowerTmWith.lowerBody] at hB
      | some E =>
          have hTE := hExp E rfl; subst T_true
          cases E with
          | sigma A B =>
              simp only [lowerTmWith.lowerBody] at hB
              obtain ⟨eA, hEA, h1⟩ := except_ok_bind hB
              obtain ⟨eB, hEB, h2⟩ := except_ok_bind h1
              have hEAeq := eraseCoreTy_ok_eq hEA
              have hEBeq := eraseCoreTy_ok_eq hEB
              obtain ⟨A0, B0, hA0, hB0, hu0, hv0, hSigEq⟩ := ht.inv_pair hSig
              obtain ⟨hA0A, hB0B⟩ := hSigEq.sigma_inj hSig
              have huA : HasType S [] Γ u A := .conv hu0 hA0A
              have hvB : HasType S [] Γ v (B.tsubst1 u) :=
                .conv hv0 (hB0B.tsubst1 ht.ctxWf hu0)
              cases eA with
              | none =>
                  cases eB with
                  | none =>
                      injection h2 with hr; subst hr
                      refine ⟨by simp [eraseTyOpt, ← hEAeq, ← hEBeq],
                        .refl (ht.tyWf hSig), fun _ h => by cases h; rfl, ?_⟩
                      intro γ ρ hρ; unfold ExtRel; exact ht.tsubst .nil hρ.subValid
                  | some tB =>
                      obtain ⟨rV, hrV, h3⟩ := except_ok_bind h2
                      obtain ⟨irV, hirV, h4⟩ := except_ok_bind h3
                      injection h4 with hr; subst hr
                      have hSV := ihSub ec v (some (B.tsubst1 u)) hvB
                        (fun _ h => by cases h; rfl) hrV
                      refine ⟨by simp [eraseTyOpt, ← hEAeq, ← hEBeq],
                        .refl (ht.tyWf hSig), fun _ h => by cases h; rfl, ?_⟩
                      intro γ ρ hρ
                      have hPairTy := ht.tsubst .nil hρ.subValid
                      have hRelV := lowerRes_ir_extRel hSig hSV hirV hρ
                      rw [ty_tsubst_tsubst1] at hRelV
                      unfold ExtRel
                      refine ⟨hPairTy, ?_⟩
                      simp only [Ty.tsubst, eraseTyOpt_tsubst, ← hEAeq, ← hEBeq]
                      refine ⟨trivial, ?_⟩
                      have hAwf : TyWf S [] .nil (A.tsubst γ) := (tyWf_inv_sigma (hPairTy.tyWf hSig)).1
                      have hBwf : TyWf S [] (.snoc .nil (A.tsubst γ)) (B.tsubst (TSub.lift γ)) :=
                        (tyWf_inv_sigma (hPairTy.tyWf hSig)).2
                      have huγ := huA.tsubst .nil hρ.subValid
                      have hvγ := hvB.tsubst .nil hρ.subValid
                      rw [ty_tsubst_tsubst1] at hvγ
                      have hfstEq := TmEq.sigma_fst_beta hAwf hBwf huγ hvγ
                      have hTyConv := (TyEq.tsubst1_cong .nil hBwf (.fst hPairTy) hfstEq).sym
                      have hsndBeta := (TmEq.sigma_snd_beta hAwf hBwf huγ hvγ).conv hTyConv
                      have hRelV' := ExtRel.conv hSig hTyConv hRelV
                      exact ExtRel.expand hSig (.snd hPairTy) (.single .sigma_snd) hsndBeta hRelV'
              | some tA =>
                  cases eB with
                  | none =>
                      obtain ⟨rU, hrU, h3⟩ := except_ok_bind h2
                      obtain ⟨irU, hirU, h4⟩ := except_ok_bind h3
                      injection h4 with hr; subst hr
                      have hSU := ihSub ec u (some A) huA
                        (fun _ h => by cases h; rfl) hrU
                      refine ⟨by simp [eraseTyOpt, ← hEAeq, ← hEBeq],
                        .refl (ht.tyWf hSig), fun _ h => by cases h; rfl, ?_⟩
                      intro γ ρ hρ
                      have hPairTy := ht.tsubst .nil hρ.subValid
                      have hRelU := lowerRes_ir_extRel hSig hSU hirU hρ
                      unfold ExtRel
                      refine ⟨hPairTy, ?_⟩
                      simp only [Ty.tsubst, eraseTyOpt_tsubst, ← hEAeq, ← hEBeq]
                      refine ⟨trivial, ?_⟩
                      have hAwf : TyWf S [] .nil (A.tsubst γ) := (tyWf_inv_sigma (hPairTy.tyWf hSig)).1
                      have hBwf : TyWf S [] (.snoc .nil (A.tsubst γ)) (B.tsubst (TSub.lift γ)) :=
                        (tyWf_inv_sigma (hPairTy.tyWf hSig)).2
                      have huγ := huA.tsubst .nil hρ.subValid
                      have hvγ := hvB.tsubst .nil hρ.subValid
                      rw [ty_tsubst_tsubst1] at hvγ
                      have hfstBeta := TmEq.sigma_fst_beta hAwf hBwf huγ hvγ
                      exact ExtRel.expand hSig (.fst hPairTy) (.single .sigma_fst) hfstBeta hRelU
                  | some tB =>
                      obtain ⟨rU, hrU, h3⟩ := except_ok_bind h2
                      obtain ⟨irU, hirU, h4⟩ := except_ok_bind h3
                      obtain ⟨rV, hrV, h5⟩ := except_ok_bind h4
                      obtain ⟨irV, hirV, h6⟩ := except_ok_bind h5
                      injection h6 with hr; subst hr
                      have hSU := ihSub ec u (some A) huA
                        (fun _ h => by cases h; rfl) hrU
                      have hSV := ihSub ec v (some (B.tsubst1 u)) hvB
                        (fun _ h => by cases h; rfl) hrV
                      refine ⟨by simp [eraseTyOpt, ← hEAeq, ← hEBeq],
                        .refl (ht.tyWf hSig), fun _ h => by cases h; rfl, ?_⟩
                      intro γ ρ hρ
                      have hPairTy := ht.tsubst .nil hρ.subValid
                      have hRelU := lowerRes_ir_extRel hSig hSU hirU hρ
                      have hRelV := lowerRes_ir_extRel hSig hSV hirV hρ
                      rw [ty_tsubst_tsubst1] at hRelV
                      unfold ExtRel
                      refine ⟨hPairTy, ?_⟩
                      simp only [Ty.tsubst, eraseTyOpt_tsubst, ← hEAeq, ← hEBeq]
                      exact ⟨trivial, u.tsubst γ, v.tsubst γ, .refl, .refl hPairTy, hRelU, hRelV⟩
          | empty | unit | bool | nat | sum _ _ | pi _ _ | pathP _ _ _ =>
              simp [lowerTmWith.lowerBody] at hB
  | .fst p =>
      simp only [lowerTmWith.lowerBody] at hB
      obtain ⟨A0, B0, hpTy, hTyEq⟩ := ht.inv_fst hSig
      obtain ⟨rP, hrP, h1⟩ := except_ok_bind hB
      have hSP := ihSub ec p none hpTy (fun _ h => nomatch h) hrP
      cases hRty : rP.ty with
      | empty | unit | bool | nat | sum _ _ | pi _ _ | pathP _ _ _ =>
          rw [hRty] at h1; cases h1
      | sigma A B =>
          rw [hRty] at h1
          have hSigEq : TyEq S [] Γ (.sigma A B) (.sigma A0 B0) := by rw [← hRty]; exact hSP.2.1
          obtain ⟨hAA0, _⟩ := hSigEq.sigma_inj hSig
          have hAT : TyEq S [] Γ A T_true := hAA0.trans hTyEq
          obtain ⟨eA, hEA, h2⟩ := except_ok_bind h1
          obtain ⟨eB, hEB, h3⟩ := except_ok_bind h2
          have hEAeq := eraseCoreTy_ok_eq hEA
          have hEBeq := eraseCoreTy_ok_eq hEB
          cases eA with
          | none =>
              refine finishLower_sound hSig exp hExp ⟨hEAeq, hAT, (fun _ h => nomatch h), ?_⟩ h3
              intro γ ρ hρ
              have hpAB : HasType S [] Γ p (.sigma A B) := .conv hpTy hSigEq.sym
              unfold ExtRel
              exact (HasType.fst hpAB).tsubst .nil hρ.subValid
          | some tA =>
              cases eB with
              | none =>
                  obtain ⟨irP, hirP, hFin⟩ := except_ok_bind h3
                  refine finishLower_sound hSig exp hExp ⟨hEAeq, hAT, (fun _ h => nomatch h), ?_⟩ hFin
                  intro γ ρ hρ
                  have hRelP0 := lowerRes_ir_extRel hSig hSP hirP hρ
                  have hRelP := ExtRel.conv hSig (hSigEq.sym.tsubst .nil hρ.subValid) hRelP0
                  unfold ExtRel at hRelP
                  simp only [Ty.tsubst, eraseTyOpt_tsubst, ← hEAeq, ← hEBeq] at hRelP
                  obtain ⟨_, _, hFstRel⟩ := hRelP
                  exact hFstRel
              | some tB =>
                  obtain ⟨irP, hirP, hFin⟩ := except_ok_bind h3
                  refine finishLower_sound hSig exp hExp ⟨hEAeq, hAT, (fun _ h => nomatch h), ?_⟩ hFin
                  intro γ ρ hρ
                  have hRelP0 := lowerRes_ir_extRel hSig hSP hirP hρ
                  have hRelP := ExtRel.conv hSig (hSigEq.sym.tsubst .nil hρ.subValid) hRelP0
                  unfold ExtRel at hRelP
                  simp only [Ty.tsubst, eraseTyOpt_tsubst, ← hEAeq, ← hEBeq] at hRelP
                  obtain ⟨hPγ, _, t1, t2, hst, heq, h1r, h2r⟩ := hRelP
                  have hFstSt : CSteps S (.fst (p.tsubst γ)) t1 :=
                    (CSteps.fst hst).trans (.single .sigma_fst)
                  have hAwf := (tyWf_inv_sigma (hPγ.tyWf hSig)).1
                  have hBwf := (tyWf_inv_sigma (hPγ.tyWf hSig)).2
                  have hFstEq : TmEq S [] .nil (.fst (p.tsubst γ)) t1 (A.tsubst γ) :=
                    (TmEq.fst_cong heq).trans (TmEq.sigma_fst_beta hAwf hBwf h1r.hasType h2r.hasType)
                  exact ExtRel.expand hSig (.fst hPγ) hFstSt hFstEq h1r
  | .snd p =>
      simp only [lowerTmWith.lowerBody] at hB
      obtain ⟨A0, B0, hpTy, hTyEq⟩ := ht.inv_snd hSig
      obtain ⟨rP, hrP, h1⟩ := except_ok_bind hB
      have hSP := ihSub ec p none hpTy (fun _ h => nomatch h) hrP
      cases hRty : rP.ty with
      | empty | unit | bool | nat | sum _ _ | pi _ _ | pathP _ _ _ =>
          rw [hRty] at h1; cases h1
      | sigma A B =>
          rw [hRty] at h1
          have hSigEq : TyEq S [] Γ (.sigma A B) (.sigma A0 B0) := by rw [← hRty]; exact hSP.2.1
          obtain ⟨_, hBB0⟩ := hSigEq.sigma_inj hSig
          have hpAB : HasType S [] Γ p (.sigma A B) := .conv hpTy hSigEq.sym
          have hBT : TyEq S [] Γ (B.tsubst1 (.fst p)) T_true :=
            (hBB0.tsubst1 ht.ctxWf (.fst hpAB)).trans hTyEq
          obtain ⟨eA, hEA, h2⟩ := except_ok_bind h1
          obtain ⟨eB, hEB, h3⟩ := except_ok_bind h2
          have hEAeq := eraseCoreTy_ok_eq hEA
          have hEBeq := eraseCoreTy_ok_eq hEB
          cases eB with
          | none =>
              refine finishLower_sound hSig exp hExp
                ⟨by rw [eraseTyOpt_tsubst1]; exact hEBeq, hBT, (fun _ h => nomatch h), ?_⟩ h3
              intro γ ρ hρ
              unfold ExtRel
              exact (HasType.snd hpAB).tsubst .nil hρ.subValid
          | some tB =>
              cases eA with
              | none =>
                  obtain ⟨irP, hirP, hFin⟩ := except_ok_bind h3
                  refine finishLower_sound hSig exp hExp
                    ⟨by rw [eraseTyOpt_tsubst1]; exact hEBeq, hBT, (fun _ h => nomatch h), ?_⟩ hFin
                  intro γ ρ hρ
                  have hRelP0 := lowerRes_ir_extRel hSig hSP hirP hρ
                  have hRelP := ExtRel.conv hSig (hSigEq.sym.tsubst .nil hρ.subValid) hRelP0
                  unfold ExtRel at hRelP
                  simp only [Ty.tsubst, eraseTyOpt_tsubst, ← hEAeq, ← hEBeq] at hRelP
                  obtain ⟨_, _, hSndRel⟩ := hRelP
                  rw [ty_tsubst_tsubst1]
                  exact hSndRel
              | some tA =>
                  obtain ⟨irP, hirP, hFin⟩ := except_ok_bind h3
                  refine finishLower_sound hSig exp hExp
                    ⟨by rw [eraseTyOpt_tsubst1]; exact hEBeq, hBT, (fun _ h => nomatch h), ?_⟩ hFin
                  intro γ ρ hρ
                  have hRelP0 := lowerRes_ir_extRel hSig hSP hirP hρ
                  have hRelP := ExtRel.conv hSig (hSigEq.sym.tsubst .nil hρ.subValid) hRelP0
                  unfold ExtRel at hRelP
                  simp only [Ty.tsubst, eraseTyOpt_tsubst, ← hEAeq, ← hEBeq] at hRelP
                  obtain ⟨hPγ, _, t1, t2, hst, heq, h1r, h2r⟩ := hRelP
                  have hAwf := (tyWf_inv_sigma (hPγ.tyWf hSig)).1
                  have hBwf := (tyWf_inv_sigma (hPγ.tyWf hSig)).2
                  have hFstPair : HasType S [] .nil (.fst (.pair t1 t2)) (A.tsubst γ) :=
                    .fst (.pair hAwf hBwf h1r.hasType h2r.hasType)
                  have hFstEq1 : TmEq S [] .nil (.fst (p.tsubst γ)) (.fst (.pair t1 t2)) (A.tsubst γ) :=
                    .fst_cong heq
                  have hFstEq2 : TmEq S [] .nil (.fst (.pair t1 t2)) t1 (A.tsubst γ) :=
                    TmEq.sigma_fst_beta hAwf hBwf h1r.hasType h2r.hasType
                  have hTyConv1 := (TyEq.tsubst1_cong .nil hBwf hFstPair hFstEq2).sym
                  have hTyConv2 := (TyEq.tsubst1_cong .nil hBwf (.fst hPγ) hFstEq1).sym
                  have hSndSt : CSteps S (.snd (p.tsubst γ)) t2 :=
                    (CSteps.snd hst).trans (.single .sigma_snd)
                  have hSndEq : TmEq S [] .nil (.snd (p.tsubst γ)) t2
                      ((B.tsubst (TSub.lift γ)).tsubst1 (.fst (p.tsubst γ))) :=
                    (TmEq.snd_cong heq).trans
                      (((TmEq.sigma_snd_beta hAwf hBwf h1r.hasType h2r.hasType).conv hTyConv1).conv hTyConv2)
                  have h2r' := ExtRel.conv hSig (hTyConv1.trans hTyConv2) h2r
                  rw [ty_tsubst_tsubst1]
                  exact ExtRel.expand hSig (.snd hPγ) hSndSt hSndEq h2r'
  | .plam _ => simp [lowerTmWith.lowerBody] at hB
  | .papp p r =>
      cases p with
      | plam body =>
          simp only [lowerTmWith.lowerBody] at hB
          obtain ⟨A, a0, a1, hpTy, hTyEq⟩ := ht.inv_papp hSig
          obtain ⟨A', a0', a1', hA'wf, hBodyTy, h0, h1, hPathEq⟩ := hpTy.inv_plam hSig
          obtain ⟨hA'A, _, _⟩ := hPathEq.pathP_inj hSig
          have hRedTy : HasType S [] Γ (body.dsubst1 r) T_true :=
            .conv (hBodyTy.dsubst1 r) ((hA'A.dsubst1 r).trans hTyEq)
          obtain ⟨hIr, hRTy, hRExp, hRRel⟩ := ihNext hRedTy hExp hB
          refine ⟨hIr, hRTy, hRExp, ?_⟩
          intro γ ρ hρ
          have hRelRed := hRRel γ ρ hρ
          rw [tm_tsubst_dsubst1] at hRelRed
          have hOrigTy : HasType S [] .nil ((Tm.papp (.plam body) r).tsubst γ) (res.ty.tsubst γ) :=
            (HasType.conv ht hRTy.sym).tsubst .nil hρ.subValid
          have hStep : CStep S ((Tm.papp (.plam body) r).tsubst γ)
              ((body.tsubst (TSub.dshift γ)).dsubst1 r) := .papp_plam
          obtain ⟨hTmEq, _⟩ := hStep.preserves hSig hOrigTy
          exact ExtRel.expand hSig hOrigTy (.single hStep) hTmEq hRelRed
      | var _ | const _ | emptyRec _ _ | tt | true | false | boolRec _ _ _ _ | zero | succ _
      | natRec _ _ _ _ | inl _ | inr _ | sumRec _ _ _ _ | lam _ _ | app _ _ | pair _ _
      | fst _ | snd _ | papp _ _ | abort | split _ _ _ _ | com _ _ _ _ _ _
      | fhcom _ _ _ _ _ _ | ann _ _ =>
          simp [lowerTmWith.lowerBody] at hB
  | .abort => simp [lowerTmWith.lowerBody] at hB
  | .split φ t1 ψ u1 =>
      simp only [lowerTmWith.lowerBody] at hB
      obtain ⟨_, _, ht1, hu1, _⟩ := ht.inv_split hSig
      cases hφ : extCofEval0 φ with
      | true =>
          rw [hφ] at hB; simp only [↓reduceIte] at hB
          have hφE := extCofEval0_sound hφ
          have ht1' : HasType S [] Γ t1 T_true :=
            ht1.faceCut (fun c hc => by cases hc with | head => exact hφE | tail _ hm => nomatch hm)
          obtain ⟨hIr, hRTy, hRExp, hRRel⟩ := ihNext ht1' hExp hB
          refine ⟨hIr, hRTy, hRExp, ?_⟩
          intro γ ρ hρ
          have hOrigTy : HasType S [] .nil ((Tm.split φ t1 ψ u1).tsubst γ) (res.ty.tsubst γ) :=
            (HasType.conv ht hRTy.sym).tsubst .nil hρ.subValid
          have hStep : CStep S ((Tm.split φ t1 ψ u1).tsubst γ) (t1.tsubst γ) := .split_l hφ
          obtain ⟨hTmEq, _⟩ := hStep.preserves hSig hOrigTy
          exact ExtRel.expand hSig hOrigTy (.single hStep) hTmEq (hRRel γ ρ hρ)
      | false =>
          rw [hφ] at hB; simp only [Bool.false_eq_true, ↓reduceIte] at hB
          cases hψ : extCofEval0 ψ with
          | true =>
              rw [hψ] at hB; simp only [↓reduceIte] at hB
              have hψE := extCofEval0_sound hψ
              have hu1' : HasType S [] Γ u1 T_true :=
                hu1.faceCut (fun c hc => by cases hc with | head => exact hψE | tail _ hm => nomatch hm)
              obtain ⟨hIr, hRTy, hRExp, hRRel⟩ := ihNext hu1' hExp hB
              refine ⟨hIr, hRTy, hRExp, ?_⟩
              intro γ ρ hρ
              have hOrigTy : HasType S [] .nil ((Tm.split φ t1 ψ u1).tsubst γ) (res.ty.tsubst γ) :=
                (HasType.conv ht hRTy.sym).tsubst .nil hρ.subValid
              have hStep : CStep S ((Tm.split φ t1 ψ u1).tsubst γ) (u1.tsubst γ) := .split_r hψ
              obtain ⟨hTmEq, _⟩ := hStep.preserves hSig hOrigTy
              exact ExtRel.expand hSig hOrigTy (.single hStep) hTmEq (hRRel γ ρ hρ)
          | false => rw [hψ] at hB; simp at hB
  | .com A r r' φ t1 b1 =>
      simp only [lowerTmWith.lowerBody] at hB
      obtain ⟨hAwf, ht1, hb1, hcap, hTyEq⟩ := ht.inv_com hSig
      by_cases hrr' : r = r'
      · subst hrr'
        simp only [↓reduceIte] at hB
        obtain ⟨rB, hrB, hFin⟩ := except_ok_bind hB
        have hSB := ihSub ec b1 (some (A.dsubst1 r)) hb1 (fun _ h => by cases h; rfl) hrB
        have hRBty : rB.ty = A.dsubst1 r := hSB.2.2.1 (A.dsubst1 r) rfl
        have hComSound : LowerSound S ec (.com A r r φ t1 b1) T_true none
            ⟨A.dsubst1 r, rB.irTy, rB.expr⟩ := by
          refine ⟨by rw [← hRBty]; exact hSB.1, hTyEq, (fun _ h => nomatch h), ?_⟩
          intro γ ρ hρ
          have hRelB := hSB.2.2.2 γ ρ hρ
          rw [hRBty] at hRelB
          have hComTy : HasType S [] .nil ((Tm.com A r r φ t1 b1).tsubst γ) ((A.dsubst1 r).tsubst γ) :=
            (HasType.com hAwf ht1 hb1 hcap).tsubst .nil hρ.subValid
          have hStep : CStep S ((Tm.com A r r φ t1 b1).tsubst γ) (b1.tsubst γ) := .com_refl
          obtain ⟨hTmEq, _⟩ := hStep.preserves hSig hComTy
          exact ExtRel.expand hSig hComTy (.single hStep) hTmEq hRelB
        exact finishLower_sound hSig exp hExp hComSound hFin
      · simp only [hrr', ↓reduceIte] at hB
        cases hφ : extCofEval0 φ with
        | true =>
            rw [hφ] at hB; simp only [↓reduceIte] at hB
            obtain ⟨rT, hrT, hFin⟩ := except_ok_bind hB
            have hφE := extCofEval0_sound hφ
            have ht1r' : HasType S [] Γ (t1.dsubst1 r') (A.dsubst1 r') :=
              (ht1.dsubst1_face r').faceCut
                (fun c hc => by cases hc with | head => exact hφE | tail _ hm => nomatch hm)
            have hST := ihSub ec (t1.dsubst1 r') (some (A.dsubst1 r')) ht1r'
              (fun _ h => by cases h; rfl) hrT
            have hRTty : rT.ty = A.dsubst1 r' := hST.2.2.1 (A.dsubst1 r') rfl
            have hComSound : LowerSound S ec (.com A r r' φ t1 b1) T_true none rT := by
              refine ⟨hST.1, by rw [hRTty]; exact hTyEq, (fun _ h => nomatch h), ?_⟩
              intro γ ρ hρ
              have hRelT := hST.2.2.2 γ ρ hρ
              rw [hRTty, tm_tsubst_dsubst1] at hRelT
              rw [hRTty]
              have hComTy : HasType S [] .nil ((Tm.com A r r' φ t1 b1).tsubst γ) ((A.dsubst1 r').tsubst γ) :=
                (HasType.com hAwf ht1 hb1 hcap).tsubst .nil hρ.subValid
              have hStep : CStep S ((Tm.com A r r' φ t1 b1).tsubst γ)
                  ((t1.tsubst (TSub.dshift γ)).dsubst1 r') := .com_face hφ
              obtain ⟨hTmEq, _⟩ := hStep.preserves hSig hComTy
              exact ExtRel.expand hSig hComTy (.single hStep) hTmEq hRelT
            exact finishLower_sound hSig exp hExp hComSound hFin
        | false =>
            rw [hφ] at hB; simp only [Bool.false_eq_true, ↓reduceIte] at hB
            cases href : isRefutable0 φ with
            | true =>
                rw [href] at hB; simp only [↓reduceIte] at hB
                obtain ⟨rB, hrB, hFin⟩ := except_ok_bind hB
                have hSB := ihSub ec b1 (some (A.dsubst1 r)) hb1
                  (fun _ h => by cases h; rfl) hrB
                have hRBty : rB.ty = A.dsubst1 r := hSB.2.2.1 (A.dsubst1 r) rfl
                have hIrEq : rB.irTy = eraseTyOpt (A.dsubst1 r') := by
                  rw [hSB.1, hRBty, Ty.dsubst1, Ty.dsubst1, eraseTyOpt_dsubst, eraseTyOpt_dsubst]
                have hComSound : LowerSound S ec (.com A r r' φ t1 b1) T_true none
                    ⟨A.dsubst1 r', rB.irTy, rB.expr⟩ := by
                  refine ⟨hIrEq, hTyEq, (fun _ h => nomatch h), ?_⟩
                  intro γ ρ hρ
                  have hRelB := hSB.2.2.2 γ ρ hρ
                  rw [hRBty, ty_tsubst_dsubst1] at hRelB
                  rw [ty_tsubst_dsubst1, Tm.tsubst]
                  have hAγ : TyWf S [] .nil (A.tsubst (TSub.dshift γ)) :=
                    hAwf.tsubst .nil hρ.subValid.dshift
                  have htγ : HasType S [φ.dshift] .nil (t1.tsubst (TSub.dshift γ)) (A.tsubst (TSub.dshift γ)) :=
                    ht1.tsubst .nil (hρ.subValid.dshift.faceCons φ.dshift)
                  exact com_refutable_extRel hSig href hAγ htγ hRelB
                exact finishLower_sound hSig exp hExp hComSound hFin
            | false => rw [href] at hB; simp at hB
  | .fhcom A r r' φ t1 b1 =>
      simp only [lowerTmWith.lowerBody] at hB
      obtain ⟨hd, hAwf, ht1, hb1, hcap, hTyEq⟩ := ht.inv_fhcom hSig
      by_cases hrr' : r = r'
      · subst hrr'
        simp only [↓reduceIte] at hB
        obtain ⟨rB, hrB, hFin⟩ := except_ok_bind hB
        have hSB := ihSub ec b1 (some A) hb1 (fun _ h => by cases h; rfl) hrB
        have hRBty : rB.ty = A := hSB.2.2.1 A rfl
        have hFhSound : LowerSound S ec (.fhcom A r r φ t1 b1) T_true none rB := by
          refine ⟨hSB.1, by rw [hRBty]; exact hTyEq, (fun _ h => nomatch h), ?_⟩
          intro γ ρ hρ
          have hRelB := hSB.2.2.2 γ ρ hρ
          rw [hRBty] at hRelB ⊢
          have hFhTy : HasType S [] .nil ((Tm.fhcom A r r φ t1 b1).tsubst γ) (A.tsubst γ) :=
            (HasType.fhcom hd hAwf ht1 hb1 hcap).tsubst .nil hρ.subValid
          have hStep : CStep S ((Tm.fhcom A r r φ t1 b1).tsubst γ) (b1.tsubst γ) := .fhcom_refl
          obtain ⟨hTmEq, _⟩ := hStep.preserves hSig hFhTy
          exact ExtRel.expand hSig hFhTy (.single hStep) hTmEq hRelB
        exact finishLower_sound hSig exp hExp hFhSound hFin
      · simp only [hrr', ↓reduceIte] at hB
        cases hφ : extCofEval0 φ with
        | true =>
            rw [hφ] at hB; simp only [↓reduceIte] at hB
            obtain ⟨rT, hrT, hFin⟩ := except_ok_bind hB
            have hφE := extCofEval0_sound hφ
            have ht1r' : HasType S [] Γ (t1.dsubst1 r') A := by
              have h0 := (ht1.dsubst1_face r').faceCut
                (fun c hc => by cases hc with | head => exact hφE | tail _ hm => nomatch hm)
              simp only [Ty.dsubst1, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id] at h0
              exact h0
            have hST := ihSub ec (t1.dsubst1 r') (some A) ht1r' (fun _ h => by cases h; rfl) hrT
            have hRTty : rT.ty = A := hST.2.2.1 A rfl
            have hFhSound : LowerSound S ec (.fhcom A r r' φ t1 b1) T_true none rT := by
              refine ⟨hST.1, by rw [hRTty]; exact hTyEq, (fun _ h => nomatch h), ?_⟩
              intro γ ρ hρ
              have hRelT := hST.2.2.2 γ ρ hρ
              rw [hRTty, tm_tsubst_dsubst1] at hRelT
              rw [hRTty]
              have hFhTy : HasType S [] .nil ((Tm.fhcom A r r' φ t1 b1).tsubst γ) (A.tsubst γ) :=
                (HasType.fhcom hd hAwf ht1 hb1 hcap).tsubst .nil hρ.subValid
              have hStep : CStep S ((Tm.fhcom A r r' φ t1 b1).tsubst γ)
                  ((t1.tsubst (TSub.dshift γ)).dsubst1 r') := .fhcom_face hφ
              obtain ⟨hTmEq, _⟩ := hStep.preserves hSig hFhTy
              exact ExtRel.expand hSig hFhTy (.single hStep) hTmEq hRelT
            exact finishLower_sound hSig exp hExp hFhSound hFin
        | false =>
            rw [hφ] at hB; simp only [Bool.false_eq_true, ↓reduceIte] at hB
            cases href : isRefutable0 φ with
            | true =>
                rw [href] at hB; simp only [↓reduceIte] at hB
                obtain ⟨rB, hrB, hFin⟩ := except_ok_bind hB
                have hSB := ihSub ec b1 (some A) hb1 (fun _ h => by cases h; rfl) hrB
                have hRBty : rB.ty = A := hSB.2.2.1 A rfl
                have hFhSound : LowerSound S ec (.fhcom A r r' φ t1 b1) T_true none rB := by
                  refine ⟨hSB.1, by rw [hRBty]; exact hTyEq, (fun _ h => nomatch h), ?_⟩
                  intro γ ρ hρ
                  have hRelB := hSB.2.2.2 γ ρ hρ
                  rw [hRBty] at hRelB ⊢
                  have hdγ : (A.tsubst γ).isDiscreteHead = true := by
                    cases A <;> simp [Ty.isDiscreteHead, Ty.tsubst] at hd ⊢
                  have hAγ : TyWf S [] .nil (A.tsubst γ) := hAwf.tsubst .nil hρ.subValid
                  have htγ : HasType S [φ.dshift] .nil (t1.tsubst (TSub.dshift γ)) (A.tsubst γ).dshift := by
                    have h0 := ht1.tsubst .nil (hρ.subValid.dshift.faceCons φ.dshift)
                    have hAd : A.dshift.tsubst (TSub.dshift γ) = (A.tsubst γ).dshift := by
                      rw [Ty.dshift, Ty.dshift, Ty.tsubst_dsubst_comm]; rfl
                    rw [hAd] at h0; exact h0
                  exact fhcom_refutable_extRel hSig hdγ href hAγ htγ hRelB
                exact finishLower_sound hSig exp hExp hFhSound hFin
            | false => rw [href] at hB; simp at hB
  | .ann u A =>
      simp only [lowerTmWith.lowerBody] at hB
      obtain ⟨rU, hrU, hFin⟩ := except_ok_bind hB
      obtain ⟨hAwf, huA, hTyEq⟩ := ht.inv_ann hSig
      have hSU := ihSub ec u (some A) huA (fun _ h => by cases h; rfl) hrU
      have hRUty : rU.ty = A := hSU.2.2.1 A rfl
      have hAnnSound : LowerSound S ec (.ann u A) T_true none rU := by
        refine ⟨hSU.1, by rw [hRUty]; exact hTyEq, (fun _ h => nomatch h), ?_⟩
        intro γ ρ hρ
        have hRelU := hSU.2.2.2 γ ρ hρ
        have hAnnTy : HasType S [] .nil ((Tm.ann u A).tsubst γ) (rU.ty.tsubst γ) := by
          rw [hRUty]; exact (HasType.ann hAwf huA).tsubst .nil hρ.subValid
        have hBeta : TmEq S [] .nil ((Tm.ann u A).tsubst γ) (u.tsubst γ) (rU.ty.tsubst γ) := by
          rw [hRUty]
          exact TmEq.ann_beta (hAwf.tsubst .nil hρ.subValid) (huA.tsubst .nil hρ.subValid)
        exact ExtRel.expand hSig hAnnTy (.single .ann_beta) hBeta hRelU
      exact finishLower_sound hSig exp hExp hAnnSound hFin

private theorem lowerTm_sound {S : Sig} (hSig : SigWf S) :
    ∀ (fuel : Nat) {chain : List DeclId} {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy}
      {ec : ECtx n Γ irΓ} {t : Tm 0 n} {T_true : Ty 0 n} {exp : Option (Ty 0 n)}
      {res : LowerRes n irΓ},
      HasType S [] Γ t T_true → (∀ E, exp = some E → T_true = E) →
      lowerTm fuel S chain ec t exp = .ok res →
      LowerSound S ec t T_true exp res
  | 0, _, _, _, _, _, _, _, _, _, _, _, h => by cases h
  | fuel + 1, _, _, _, _, ec, t, _, exp, _, ht, hExp, h =>
      lowerTmWith_sound hSig (fun ht' hExp' h' => lowerTm_sound hSig fuel ht' hExp' h') ec t exp ht hExp h

/-! ## 8. Top-Level Entry-Point Extraction (`extractToIR`) & `extract_sound` -/

/-- Match an `IRTy` against a first-order observable `DataTy`. -/
def irTyToDataTy : IRTy → Option DataTy
  | .unit => some .unit
  | .bool => some .bool
  | .nat => some .nat
  | .pair A B => do
      let dA ← irTyToDataTy A
      let dB ← irTyToDataTy B
      some (.pair dA dB)
  | .sum A B => do
      let dA ← irTyToDataTy A
      let dB ← irTyToDataTy B
      some (.sum dA dB)
  | .arr _ _ => none

theorem irTyToDataTy_toIR : ∀ {T : IRTy} {D : DataTy}, irTyToDataTy T = some D → T = D.toIR
  | .unit, _, h => by cases h; rfl
  | .bool, _, h => by cases h; rfl
  | .nat, _, h => by cases h; rfl
  | .pair A B, _, h => by
      cases hA : irTyToDataTy A with
      | none => simp [irTyToDataTy, hA] at h
      | some dA =>
          cases hB : irTyToDataTy B with
          | none => simp [irTyToDataTy, hA, hB] at h
          | some dB =>
              simp [irTyToDataTy, hA, hB] at h; subst h
              rw [irTyToDataTy_toIR hA, irTyToDataTy_toIR hB]
  | .sum A B, _, h => by
      cases hA : irTyToDataTy A with
      | none => simp [irTyToDataTy, hA] at h
      | some dA =>
          cases hB : irTyToDataTy B with
          | none => simp [irTyToDataTy, hA, hB] at h
          | some dB =>
              simp [irTyToDataTy, hA, hB] at h; subst h
              rw [irTyToDataTy_toIR hA, irTyToDataTy_toIR hB]
  | .arr _ _, _, h => by cases h

/-- Peel curried `DataTy` inputs and final `DataTy` output from an erased `IRTy`. -/
def irTyToExportSig : IRTy → Option ExportSig
  | .arr A B => do
      let dA ← irTyToDataTy A
      let es ← irTyToExportSig B
      some { inputs := dA :: es.inputs, output := es.output }
  | T => do
      let dOut ← irTyToDataTy T
      some { inputs := [], output := dOut }

theorem irTyToExportSig_toIRTy :
    ∀ {T : IRTy} {es : ExportSig}, irTyToExportSig T = some es → T = es.toIRTy
  | .arr A B, _, h => by
      cases hA : irTyToDataTy A with
      | none => simp [irTyToExportSig, hA] at h
      | some dA =>
          cases hB : irTyToExportSig B with
          | none => simp [irTyToExportSig, hA, hB] at h
          | some es' =>
              simp [irTyToExportSig, hA, hB] at h; subst h
              simp only [ExportSig.toIRTy, List.foldr_cons]
              rw [irTyToDataTy_toIR hA, irTyToExportSig_toIRTy hB]
  | .unit, _, h => by simp [irTyToExportSig, irTyToDataTy] at h; subst h; rfl
  | .bool, _, h => by simp [irTyToExportSig, irTyToDataTy] at h; subst h; rfl
  | .nat, _, h => by simp [irTyToExportSig, irTyToDataTy] at h; subst h; rfl
  | .pair A B, _, h => by
      cases hOut : irTyToDataTy (.pair A B) with
      | none => simp [irTyToExportSig, hOut] at h
      | some dOut =>
          simp [irTyToExportSig, hOut] at h; subst h
          exact irTyToDataTy_toIR hOut
  | .sum A B, _, h => by
      cases hOut : irTyToDataTy (.sum A B) with
      | none => simp [irTyToExportSig, hOut] at h
      | some dOut =>
          simp [irTyToExportSig, hOut] at h; subst h
          exact irTyToDataTy_toIR hOut

/-- Packaged verified extraction output: inferred observable `ExportSig` and closed `IRExpr`. -/
structure ExtractedProg where
  sig : ExportSig
  ir : IRExpr [] sig.toIRTy
  deriving DecidableEq, Repr

/-- Top-level Stage 1 extractor: checks entry admissibility (`defDecl`, zero reachable
    `axiomDecl` or `opaqueDecl`), erases `PathP` proofs, verifies observable `ExportSig`,
    and lowers to typed `CoreIR`. -/
def extractToIR (fuel : Nat) (S : Sig) (entry : DeclId) : Except ExtractErr ExtractedProg :=
  match S.lookup entry with
  | none => .error (.unknownEntry entry)
  | some ⟨_, .axiomDecl⟩ => .error (.dependsOnAxiom [entry] entry)
  | some ⟨_, .opaqueDecl _⟩ => .error (.dependsOnOpaque [entry] entry)
  | some ⟨A, .defDecl body⟩ => do
      let eA ← eraseCoreTy A
      match eA with
      | none => .error .erasedExportType
      | some T =>
          match irTyToExportSig T with
          | none => .error .nonDataExportType
          | some es => do
              let res ← lowerTm fuel S [entry] .nil body (some A)
              let ir ← expectIR es.toIRTy res
              .ok { sig := es, ir := ir }

/-- **General Proof-Erased Extraction Soundness (strictly `[propext, Quot.sound]`):**
    Covers both direct `DataTy` functions and proof-carrying certified functions such as
    `certAdd : Nat → Nat → Σ (s : Nat), PathP ...` (whose erased return type is `Nat`). -/
theorem extractToIR_sound_erased {S : Sig} (hSig : SigWf S) {fuel : Nat} {entry : DeclId}
    {A : Ty 0 0} {body : Tm 0 0} {prog : ExtractedProg}
    (hEntry : S.lookup entry = some ⟨A, .defDecl body⟩)
    (hExt : extractToIR fuel S entry = .ok prog) :
    ExtRel S A (.const entry) (some prog.sig.toIRTy) (prog.ir.eval ()) := by
  unfold extractToIR at hExt
  rw [hEntry] at hExt
  obtain ⟨eA, hEA, h1⟩ := except_ok_bind hExt
  cases eA with
  | none => cases h1
  | some T =>
      dsimp only at h1
      cases hES : irTyToExportSig T with
      | none => rw [hES] at h1; cases h1
      | some es =>
          rw [hES] at h1
          obtain ⟨res, hLow, h2⟩ := except_ok_bind h1
          obtain ⟨ir, hEx, h3⟩ := except_ok_bind h2
          injection h3 with hp; subst hp
          have hBodyTy : HasType S [] .nil body A := sigWf_lookup_def hSig hEntry
          have hSound := lowerTm_sound hSig fuel hBodyTy (fun _ h => by cases h; rfl) hLow
          have hRelBody := lowerRes_ir_extRel hSig hSound hEx (γ := TSub.id) (ρ := ()) trivial
          rw [Ty.tsubst_id, Tm.tsubst_id] at hRelBody
          have hcTy : HasType S [] .nil (.const entry) A := by
            have h0 := HasType.const (S := S) (d := 0) (n := 0) (Φ := []) .nil hEntry
            rw [ty_closedShift_zero] at h0; exact h0
          have hdelta : TmEq S [] .nil (.const entry) body A := by
            have h0 := TmEq.const_delta (S := S) (d := 0) (n := 0) (Φ := []) .nil hEntry
            rw [tm_closedShift_zero, ty_closedShift_zero] at h0; exact h0
          exact ExtRel.expand hSig hcTy (.single (.const_def hEntry)) hdelta hRelBody

private theorem eraseTyOpt_toCoreTyAux (out : DataTy) :
    ∀ (ins : List DataTy) {d n : Nat},
      eraseTyOpt (ExportSig.toCoreTyAux (d := d) (n := n) out ins) =
        some (ins.foldr (fun D acc => .arr D.toIR acc) out.toIR)
  | [], _, _ => eraseTyOpt_dataTy out
  | D :: rest, d, n => by
      simp only [ExportSig.toCoreTyAux, eraseTyOpt, eraseTyOpt_dataTy, List.foldr_cons]
      rw [eraseTyOpt_toCoreTyAux out rest]

private theorem extRel_applyArgs {S : Sig} :
    ∀ (ins : List DataTy) (out : DataTy) {f : Tm 0 0}
      {fv : (ins.foldr (fun D acc => .arr D.toIR acc) out.toIR).denote}
      (xs_src : SrcArgs ins) (xs_host : HostArgs ins),
      ExtRel S (ExportSig.toCoreTyAux out ins) f
        (some (ins.foldr (fun D acc => .arr D.toIR acc) out.toIR)) fv →
      RepArgs xs_src xs_host →
      ExtRel S out.toTy (applyArgs f xs_src) (some out.toIR) (evalArgs ins out fv xs_host)
  | [], _, _, _, .nil, (), hf, _ => hf
  | D :: rest, out, f, fv, .cons t ts, (h, hs), hf, ⟨hRep, hRest⟩ => by
      unfold ExtRel at hf
      simp only [ExportSig.toCoreTyAux, eraseTyOpt_dataTy, eraseTyOpt_toCoreTyAux] at hf
      obtain ⟨_, _, hfAll⟩ := hf
      have hApp := hfAll t h hRep.extRel
      rw [Ty.tsubst1, ExportSig.toCoreTyAux_tsubst] at hApp
      exact extRel_applyArgs rest out ts hs hApp hRest

/-- **Headline Extraction Correctness Theorem (`extract_sound`, strictly `[propext, Quot.sound]`):**
    For any well-formed signature `S` and checked entry declaration `entry` whose type
    matches an observable `ExportSig` (`es.toCoreTy`), whenever `extractToIR fuel S entry = .ok prog`
    with `prog.sig = es`, then for **all** post-compilation host inputs `xs_host : HostArgs es.inputs`
    and canonical source inputs `xs_src` with `RepArgs xs_src xs_host`, there exists a canonical
    source value `v_src` such that:
    1. Strictly `defDecl`-only operational evaluation terminates:
       `BigEval S es.output (applyArgs (.const entry) xs_src) v_src`.
    2. Judgmental equality holds in `Feijoa.Rules`:
       `TmEq S [] .nil (applyArgs (.const entry) xs_src) v_src es.output.toTy`.
    3. Target `CoreIR` evaluation agrees with `v_src` via
       `Rep es.output v_src (evalArgs ... (prog.ir.eval ()) xs_host)`. -/
theorem extract_sound {S : Sig} (hSig : SigWf S) {fuel : Nat} {entry : DeclId}
    {es : ExportSig} {body : Tm 0 0} {prog : ExtractedProg}
    (hEntry : S.lookup entry = some ⟨es.toCoreTy, .defDecl body⟩)
    (hExt : extractToIR fuel S entry = .ok prog) :
    ∃ (hSigEq : prog.sig = es),
      ∀ (xs_host : HostArgs es.inputs) (xs_src : SrcArgs es.inputs),
        RepArgs xs_src xs_host →
        ∃ (v_src : Tm 0 0),
          BigEval S es.output (applyArgs (.const entry) xs_src) v_src ∧
          TmEq S [] .nil (applyArgs (.const entry) xs_src) v_src es.output.toTy ∧
          Rep es.output v_src
            (evalArgs es.inputs es.output ((hSigEq ▸ prog.ir).eval ()) xs_host) := by
  have hErased := extractToIR_sound_erased hSig hEntry hExt
  have hSigEq : prog.sig = es := by
    unfold extractToIR at hExt
    rw [hEntry] at hExt
    obtain ⟨eA, hEA, h1⟩ := except_ok_bind hExt
    have hEAeq := eraseCoreTy_ok_eq hEA
    have hCoreEr : eraseTyOpt es.toCoreTy = some es.toIRTy := eraseTyOpt_toCoreTyAux es.output es.inputs
    rw [hCoreEr] at hEAeq; subst hEAeq
    dsimp only at h1
    cases hES : irTyToExportSig es.toIRTy with
    | none => rw [hES] at h1; cases h1
    | some es' =>
        rw [hES] at h1
        obtain ⟨_, _, h2⟩ := except_ok_bind h1
        obtain ⟨_, _, h3⟩ := except_ok_bind h2
        injection h3 with hp; subst hp
        have hEqIR : es.toIRTy = es'.toIRTy := irTyToExportSig_toIRTy hES
        have hDataInj : ∀ {d1 d2 : DataTy}, d1.toIR = d2.toIR → d1 = d2 := by
          intro d1
          induction d1 with
          | unit => intro d2 h; cases d2 <;> first | rfl | cases h
          | bool => intro d2 h; cases d2 <;> first | rfl | cases h
          | nat => intro d2 h; cases d2 <;> first | rfl | cases h
          | pair a1 b1 iha ihb =>
              intro d2 h; cases d2 <;> first | cases h | (injection h with h1 h2; rw [iha h1, ihb h2])
          | sum a1 b1 iha ihb =>
              intro d2 h; cases d2 <;> first | cases h | (injection h with h1 h2; rw [iha h1, ihb h2])
        have hNotArr : ∀ (d : DataTy) (x y : IRTy), d.toIR ≠ .arr x y := by
          intro d; cases d <;> intro x y h <;> cases h
        have hSigInj : ∀ (l1 l2 : List DataTy) (o1 o2 : DataTy),
            l1.foldr (fun D acc => .arr D.toIR acc) o1.toIR =
              l2.foldr (fun D acc => .arr D.toIR acc) o2.toIR →
            l1 = l2 ∧ o1 = o2 := by
          intro l1
          induction l1 with
          | nil =>
              intro l2 o1 o2 h
              cases l2 with
              | nil => exact ⟨rfl, hDataInj h⟩
              | cons d2 r2 => exact False.elim (hNotArr o1 _ _ h)
          | cons d1 r1 ih =>
              intro l2 o1 o2 h
              cases l2 with
              | nil => exact False.elim (hNotArr o2 _ _ h.symm)
              | cons d2 r2 =>
                  simp only [List.foldr_cons] at h
                  injection h with hd hr
                  obtain ⟨hrl, ho⟩ := ih r2 o1 o2 hr
                  exact ⟨by rw [hDataInj hd, hrl], ho⟩
        obtain ⟨hIn, hOut⟩ := hSigInj es.inputs es'.inputs es.output es'.output hEqIR
        cases es; cases es'; simp only at hIn hOut; subst hIn; subst hOut; rfl
  refine ⟨hSigEq, fun xs_host xs_src hRep => ?_⟩
  cases prog with
  | mk psig pir =>
      simp only at hSigEq hErased ⊢
      subst hSigEq
      have hOutRel := extRel_applyArgs psig.inputs psig.output xs_src xs_host hErased hRep
      obtain ⟨hBig, hTmEq, hRepOut⟩ := ExtRel.toData psig.output hOutRel
      exact ⟨psig.output.reify (evalArgs psig.inputs psig.output (pir.eval ()) xs_host),
        hBig, hTmEq, hRepOut⟩

end Feijoa.Extract
