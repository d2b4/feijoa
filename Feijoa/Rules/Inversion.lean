import Feijoa.Rules.Stability

/-!
# Fragment `F2` Context Conversion, Functionality, Presupposition, and Inversion (`Feijoa.Rules.Inversion`)

Derives the core metatheoretic lemmas of Fragment `F2` directly from
`Feijoa.Rules.Judgments` and `Feijoa.Rules.Stability` (zero extra axioms,
strictly `[propext, Quot.sound]`):
1. Context well-formedness presupposition (`ctxWf`).
2. One-step & general telescope context conversion (`ctxConv1`, `CtxEq`, `ctxConv`).
3. Parallel term substitution functionality (`tsubst_cong`) and dimension substitution
   functionality (`dsubst_cong`) yielding unifier admissibility (`TyEq.of_unifier`,
   `TmEq.of_unifier`).
4. Full presupposition (`SigWf S → HasType → TyWf`, `TyEq → TyWf ∧ TyWf`,
   `TmEq → HasType ∧ HasType`) including typing of `comPiReduct`, `comSigmaReduct`,
   `comPathPReduct`, and `*_fhcom` reducts.
5. Type-former injectivity (`TyEq.sum_inj`, `TyEq.pi_inj`, `TyEq.sigma_inj`, `TyEq.pathP_inj`)
   via `TyEqInj` (closed under `absurd` and `split`).
6. Term typing inversion (`HasType.inv_*`) and constructor injectivity (`succ_inj`,
   `inl_inj`, `inr_inj`) used by `Feijoa.Kernel`.
-/

namespace Feijoa.Rules

open Feijoa.Syntax

/-! ## 1. Context Well-Formedness Presupposition -/

mutual
  theorem TyWf.ctxWf {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}, TyWf S Φ Γ A → CtxWf S Φ Γ
    | _, _, _, _, _, .empty hΓ => hΓ
    | _, _, _, _, _, .unit hΓ => hΓ
    | _, _, _, _, _, .bool hΓ => hΓ
    | _, _, _, _, _, .nat hΓ => hΓ
    | _, _, _, _, _, .sum hA _ => hA.ctxWf
    | _, _, _, _, _, .pi hA _ => hA.ctxWf
    | _, _, _, _, _, .sigma hA _ => hA.ctxWf
    | _, _, _, _, _, .pathP _ ha0 _ => ha0.ctxWf

  theorem HasType.ctxWf {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n},
        HasType S Φ Γ t A → CtxWf S Φ Γ
    | _, _, _, _, _, _, .var hΓ _ => hΓ
    | _, _, _, _, _, _, .const hΓ _ => hΓ
    | _, _, _, _, _, _, .emptyRec _ ht => ht.ctxWf
    | _, _, _, _, _, _, .tt hΓ => hΓ
    | _, _, _, _, _, _, .true hΓ => hΓ
    | _, _, _, _, _, _, .false hΓ => hΓ
    | _, _, _, _, _, _, .boolRec _ ht _ _ => ht.ctxWf
    | _, _, _, _, _, _, .zero hΓ => hΓ
    | _, _, _, _, _, _, .succ ht => ht.ctxWf
    | _, _, _, _, _, _, .natRec _ _ _ ht => ht.ctxWf
    | _, _, _, _, _, _, .inl hA _ _ => hA.ctxWf
    | _, _, _, _, _, _, .inr hA _ _ => hA.ctxWf
    | _, _, _, _, _, _, .sumRec hA _ _ _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, .lam hA _ => hA.ctxWf
    | _, _, _, _, _, _, .app hf _ => hf.ctxWf
    | _, _, _, _, _, _, .pair hA _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, .fst hp => hp.ctxWf
    | _, _, _, _, _, _, .snd hp => hp.ctxWf
    | _, _, _, _, _, _, .plam _ _ h0 _ => h0.ctxWf
    | _, _, _, _, _, _, .papp hp _ => hp.ctxWf
    | _, _, _, _, _, _, .abort _ hA => hA.ctxWf
    | _, _, _, _, _, _, .split _ hA _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, .com _ _ hb _ => hb.ctxWf
    | _, _, _, _, _, _, .fhcom _ hA _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, .ann hA _ => hA.ctxWf
    | _, _, _, _, _, _, .conv ht _ => ht.ctxWf

  theorem TyEq.ctxWf {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n}, TyEq S Φ Γ A B → CtxWf S Φ Γ
    | _, _, _, _, _, _, .refl hA => hA.ctxWf
    | _, _, _, _, _, _, .sym h' => h'.ctxWf
    | _, _, _, _, _, _, .trans h1 _ => h1.ctxWf
    | _, _, _, _, _, _, .absurd _ hA _ => hA.ctxWf
    | _, _, _, _, _, _, .split _ hA _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, .sum hA _ => hA.ctxWf
    | _, _, _, _, _, _, .pi hAwf _ _ => hAwf.ctxWf
    | _, _, _, _, _, _, .sigma hAwf _ _ => hAwf.ctxWf
    | _, _, _, _, _, _, .pathP _ h0 _ => h0.ctxWf

  theorem TmEq.ctxWf {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t u : Tm d n} {A : Ty d n},
        TmEq S Φ Γ t u A → CtxWf S Φ Γ
    | _, _, _, _, _, _, _, .refl ht => ht.ctxWf
    | _, _, _, _, _, _, _, .sym h' => h'.ctxWf
    | _, _, _, _, _, _, _, .trans h1 _ => h1.ctxWf
    | _, _, _, _, _, _, _, .conv h' _ => h'.ctxWf
    | _, _, _, _, _, _, _, .absurd _ ht _ => ht.ctxWf
    | _, _, _, _, _, _, _, .split _ ht _ _ _ => ht.ctxWf
    | _, _, _, _, _, _, _, .const_delta hΓ _ => hΓ
    | _, _, _, _, _, _, _, .ann_beta hA _ => hA.ctxWf
    | _, _, _, _, _, _, _, .unit_eta ht _ => ht.ctxWf
    | _, _, _, _, _, _, _, .boolRec_true _ h0 _ => h0.ctxWf
    | _, _, _, _, _, _, _, .boolRec_false _ h0 _ => h0.ctxWf
    | _, _, _, _, _, _, _, .natRec_zero _ hz _ => hz.ctxWf
    | _, _, _, _, _, _, _, .natRec_succ _ hz _ _ => hz.ctxWf
    | _, _, _, _, _, _, _, .sumRec_inl hA _ _ _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .sumRec_inr hA _ _ _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .pi_beta hA _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .pi_eta hA _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .sigma_fst_beta hA _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .sigma_snd_beta hA _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .sigma_eta hp _ _ _ => hp.ctxWf
    | _, _, _, _, _, _, _, .papp_plam _ _ _ h0 _ => h0.ctxWf
    | _, _, _, _, _, _, _, .papp_zero hp => hp.ctxWf
    | _, _, _, _, _, _, _, .papp_one hp => hp.ctxWf
    | _, _, _, _, _, _, _, .pathP_eta hp _ _ => hp.ctxWf
    | _, _, _, _, _, _, _, .split_l _ hA _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .split_r _ hA _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .com_refl _ _ _ hb _ => hb.ctxWf
    | _, _, _, _, _, _, _, .com_face _ _ _ hb _ => hb.ctxWf
    | _, _, _, _, _, _, _, .com_fhcom _ hA _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .com_pi _ _ _ hb _ => hb.ctxWf
    | _, _, _, _, _, _, _, .com_sigma _ _ _ hb _ => hb.ctxWf
    | _, _, _, _, _, _, _, .com_pathP _ _ _ _ hb _ => hb.ctxWf
    | _, _, _, _, _, _, _, .com_sum_inl _ _ _ _ _ hb _ _ _ _ => hb.ctxWf
    | _, _, _, _, _, _, _, .com_sum_inr _ _ _ _ _ hb _ _ _ _ => hb.ctxWf
    | _, _, _, _, _, _, _, .fhcom_refl _ _ hA _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .fhcom_face _ _ hA _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .fhcom_true _ hb _ _ => hb.ctxWf
    | _, _, _, _, _, _, _, .fhcom_false _ hb _ _ => hb.ctxWf
    | _, _, _, _, _, _, _, .fhcom_zero _ hb _ _ => hb.ctxWf
    | _, _, _, _, _, _, _, .fhcom_succ _ _ _ hb _ _ _ _ => hb.ctxWf
    | _, _, _, _, _, _, _, .fhcom_inl hA _ _ _ _ _ _ _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .fhcom_inr hA _ _ _ _ _ _ _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .emptyRec_fhcom _ _ hb _ => hb.ctxWf
    | _, _, _, _, _, _, _, .boolRec_fhcom _ _ hb _ _ _ => hb.ctxWf
    | _, _, _, _, _, _, _, .natRec_fhcom _ _ _ _ hb _ => hb.ctxWf
    | _, _, _, _, _, _, _, .sumRec_fhcom hA _ _ _ _ _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .emptyRec_cong _ ht => ht.ctxWf
    | _, _, _, _, _, _, _, .boolRec_cong _ ht _ _ => ht.ctxWf
    | _, _, _, _, _, _, _, .succ_cong ht => ht.ctxWf
    | _, _, _, _, _, _, _, .natRec_cong _ _ hz _ _ => hz.ctxWf
    | _, _, _, _, _, _, _, .inl_cong hA _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .inr_cong hA _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .sumRec_cong hA _ _ _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .lam_cong hAwf _ _ => hAwf.ctxWf
    | _, _, _, _, _, _, _, .app_cong hf _ => hf.ctxWf
    | _, _, _, _, _, _, _, .pair_cong hA _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .fst_cong hp => hp.ctxWf
    | _, _, _, _, _, _, _, .snd_cong hp => hp.ctxWf
    | _, _, _, _, _, _, _, .plam_cong _ _ h0 _ => h0.ctxWf
    | _, _, _, _, _, _, _, .papp_cong hp _ => hp.ctxWf
    | _, _, _, _, _, _, _, .split_cong _ hA _ _ _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .com_cong _ _ _ _ _ hb _ => hb.ctxWf
    | _, _, _, _, _, _, _, .fhcom_cong _ _ hA _ _ _ _ _ _ => hA.ctxWf
    | _, _, _, _, _, _, _, .ann_cong hA _ => hA.ctxWf
end

theorem CtxWf.inv_snoc {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} :
    CtxWf S Φ (.snoc Γ A) → CtxWf S Φ Γ ∧ TyWf S Φ Γ A
  | .snoc hΓ hA => ⟨hΓ, hA⟩

theorem CtxWf.lookup_tyWf {S : Sig} {d : Nat} {Φ : FaceCtx d} :
    ∀ {n : Nat} {Γ : Ctx d n}, CtxWf S Φ Γ → (x : Fin n) → TyWf S Φ Γ (Γ.lookup x)
  | _ + 1, .snoc _ _, .snoc hΓ hA, ⟨0, _⟩ => TyWf.tshift hΓ hA hA
  | _ + 1, .snoc _ _, .snoc hΓ hA, ⟨k + 1, hk⟩ =>
      TyWf.tshift hΓ hA (hΓ.lookup_tyWf ⟨k, Nat.lt_of_succ_lt_succ hk⟩)

/-! ## 2. One-Step & General Telescope Context Conversion (`ctxConv1`, `CtxEq`, `ctxConv`) -/

theorem SubValid.ctxConv1 {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A A' : Ty d n}
    (hΓ : CtxWf S Φ Γ) (hA' : TyWf S Φ Γ A') (hEq : TyEq S Φ Γ A' A) :
    SubValid S Φ (.snoc Γ A') (.snoc Γ A) TSub.id := by
  intro x
  refine Fin.cases ?_ (fun j => ?_) x
  · change HasType S Φ (.snoc Γ A') (.var 0) (A.tshift.tsubst TSub.id)
    rw [Ty.tsubst_id]
    have hv : HasType S Φ (.snoc Γ A') (.var 0) A'.tshift := .var (.snoc hΓ hA') 0
    exact .conv hv (hEq.tshift hΓ hA')
  · change HasType S Φ (.snoc Γ A') (.var j.succ) ((Γ.lookup j).tshift.tsubst TSub.id)
    rw [Ty.tsubst_id]
    exact .var (.snoc hΓ hA') j.succ

theorem TyWf.ctxConv1 {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A A' : Ty d n} {B : Ty d (n + 1)}
    (hB : TyWf S Φ (.snoc Γ A) B) (hA' : TyWf S Φ Γ A') (hEq : TyEq S Φ Γ A' A) :
    TyWf S Φ (.snoc Γ A') B := by
  have h := hB.tsubst (.snoc hA'.ctxWf hA') (SubValid.ctxConv1 hA'.ctxWf hA' hEq)
  rw [Ty.tsubst_id] at h
  exact h

theorem HasType.ctxConv1 {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A A' : Ty d n} {t : Tm d (n + 1)} {B : Ty d (n + 1)}
    (ht : HasType S Φ (.snoc Γ A) t B) (hA' : TyWf S Φ Γ A') (hEq : TyEq S Φ Γ A' A) :
    HasType S Φ (.snoc Γ A') t B := by
  have h := ht.tsubst (.snoc hA'.ctxWf hA') (SubValid.ctxConv1 hA'.ctxWf hA' hEq)
  rw [Tm.tsubst_id, Ty.tsubst_id] at h
  exact h

theorem TyEq.ctxConv1 {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A A' : Ty d n} {B B' : Ty d (n + 1)}
    (hB : TyEq S Φ (.snoc Γ A) B B') (hA' : TyWf S Φ Γ A') (hEq : TyEq S Φ Γ A' A) :
    TyEq S Φ (.snoc Γ A') B B' := by
  have h := hB.tsubst (.snoc hA'.ctxWf hA') (SubValid.ctxConv1 hA'.ctxWf hA' hEq)
  rw [Ty.tsubst_id, Ty.tsubst_id] at h
  exact h

theorem TmEq.ctxConv1 {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A A' : Ty d n} {t u : Tm d (n + 1)} {B : Ty d (n + 1)}
    (h : TmEq S Φ (.snoc Γ A) t u B) (hA' : TyWf S Φ Γ A') (hEq : TyEq S Φ Γ A' A) :
    TmEq S Φ (.snoc Γ A') t u B := by
  have h' := h.tsubst (.snoc hA'.ctxWf hA') (SubValid.ctxConv1 hA'.ctxWf hA' hEq)
  rw [Tm.tsubst_id, Tm.tsubst_id, Ty.tsubst_id] at h'
  exact h'

/-- Pointwise judgmental equality of local telescopes `S ∣ Ψ ∣ Φ ⊢ Δ ≡ Γ`. -/
inductive CtxEq (S : Sig) {d : Nat} (Φ : FaceCtx d) : {n : Nat} → Ctx d n → Ctx d n → Prop where
  | nil : CtxEq S Φ .nil .nil
  | snoc {n : Nat} {Δ Γ : Ctx d n} {A B : Ty d n} :
      CtxEq S Φ Δ Γ → TyEq S Φ Δ A B → CtxEq S Φ (.snoc Δ A) (.snoc Γ B)

theorem CtxEq.refl {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} :
    CtxWf S Φ Γ → CtxEq S Φ Γ Γ
  | .nil => .nil
  | .snoc hΓ hA => .snoc (CtxEq.refl hΓ) (.refl hA)

theorem CtxEq.faceCut {S : Sig} {d n : Nat} {Φ Ψ : FaceCtx d} (hΨ : FaceEntails Ψ Φ)
    {Δ Γ : Ctx d n} : CtxEq S Φ Δ Γ → CtxEq S Ψ Δ Γ
  | .nil => .nil
  | .snoc h hAB => .snoc (h.faceCut hΨ) (hAB.faceCut hΨ)

theorem CtxEq.dshift {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Δ Γ : Ctx d n} :
    CtxEq S Φ Δ Γ → CtxEq S Φ.dshift Δ.dshift Γ.dshift
  | .nil => .nil
  | .snoc h hAB => .snoc h.dshift hAB.dshift

theorem SubValid.of_ctxEq {S : Sig} {d : Nat} {Φ : FaceCtx d} :
    ∀ {n : Nat} {Δ Γ : Ctx d n}, CtxWf S Φ Δ → CtxEq S Φ Δ Γ → SubValid S Φ Δ Γ TSub.id
  | 0, .nil, .nil, _, .nil => fun x => Fin.elim0 x
  | _ + 1, .snoc _ _, .snoc _ _, .snoc hΔ hA', .snoc hΔΓ hAB => by
      intro x
      refine Fin.cases ?_ (fun j => ?_) x
      · change HasType S Φ (.snoc _ _) (.var 0) (Ty.tshift _ |>.tsubst TSub.id)
        rw [Ty.tsubst_id]
        exact .conv (.var (.snoc hΔ hA') 0) (hAB.tshift hΔ hA')
      · change HasType S Φ (.snoc _ _) (.var j.succ) ((Ctx.lookup _ j).tshift.tsubst TSub.id)
        rw [Ty.tsubst_id]
        have hj := SubValid.of_ctxEq hΔ hΔΓ j
        rw [Ty.tsubst_id] at hj
        exact hj.tshift hΔ hA'

theorem TyWf.ctxConv {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Δ Γ : Ctx d n} {A : Ty d n}
    (h : TyWf S Φ Γ A) (hΔ : CtxWf S Φ Δ) (hEq : CtxEq S Φ Δ Γ) : TyWf S Φ Δ A := by
  have h' := h.tsubst hΔ (SubValid.of_ctxEq hΔ hEq)
  rw [Ty.tsubst_id] at h'
  exact h'

theorem HasType.ctxConv {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Δ Γ : Ctx d n}
    {t : Tm d n} {A : Ty d n}
    (h : HasType S Φ Γ t A) (hΔ : CtxWf S Φ Δ) (hEq : CtxEq S Φ Δ Γ) : HasType S Φ Δ t A := by
  have h' := h.tsubst hΔ (SubValid.of_ctxEq hΔ hEq)
  rw [Tm.tsubst_id, Ty.tsubst_id] at h'
  exact h'

theorem TyEq.ctxConv {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Δ Γ : Ctx d n} {A B : Ty d n}
    (h : TyEq S Φ Γ A B) (hΔ : CtxWf S Φ Δ) (hEq : CtxEq S Φ Δ Γ) : TyEq S Φ Δ A B := by
  have h' := h.tsubst hΔ (SubValid.of_ctxEq hΔ hEq)
  rw [Ty.tsubst_id, Ty.tsubst_id] at h'
  exact h'

theorem TmEq.ctxConv {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Δ Γ : Ctx d n}
    {t u : Tm d n} {A : Ty d n}
    (h : TmEq S Φ Γ t u A) (hΔ : CtxWf S Φ Δ) (hEq : CtxEq S Φ Δ Γ) : TmEq S Φ Δ t u A := by
  have h' := h.tsubst hΔ (SubValid.of_ctxEq hΔ hEq)
  rw [Tm.tsubst_id, Tm.tsubst_id, Ty.tsubst_id] at h'
  exact h'

theorem CtxEq.sym {S : Sig} {d : Nat} {Φ : FaceCtx d} :
    ∀ {n : Nat} {Δ Γ : Ctx d n}, CtxEq S Φ Δ Γ → CtxWf S Φ Γ → CtxEq S Φ Γ Δ
  | 0, .nil, .nil, .nil, _ => .nil
  | _ + 1, .snoc _ _, .snoc _ _, .snoc hΔΓ hAB, .snoc hΓ _ =>
      let hΓΔ := hΔΓ.sym hΓ
      .snoc hΓΔ (hAB.ctxConv hΓ hΓΔ).sym

/-! ## 3a. Parallel & Single Term Substitution Functionality (`tsubst_cong`) -/

/-- Pointwise judgmental equality of two parallel term substitutions `γ, γ' : Δ → Γ`. -/
def SubEq (S : Sig) {d m n : Nat} (Φ : FaceCtx d) (Δ : Ctx d m) (Γ : Ctx d n)
    (γ γ' : TSub d m n) : Prop :=
  ∀ x : Fin n, TmEq S Φ Δ (γ x) (γ' x) ((Γ.lookup x).tsubst γ)

theorem SubEq.faceCut {S : Sig} {d m n : Nat} {Φ Ψ : FaceCtx d}
    {Δ : Ctx d m} {Γ : Ctx d n} {γ γ' : TSub d m n}
    (hEq : SubEq S Φ Δ Γ γ γ') (hΨ : FaceEntails Ψ Φ) : SubEq S Ψ Δ Γ γ γ' :=
  fun x => (hEq x).faceCut hΨ

theorem SubEq.faceCons {S : Sig} {d m n : Nat} {Φ : FaceCtx d}
    {Δ : Ctx d m} {Γ : Ctx d n} {γ γ' : TSub d m n} (φ : Cof d)
    (hEq : SubEq S Φ Δ Γ γ γ') : SubEq S (φ :: Φ) Δ Γ γ γ' :=
  hEq.faceCut (FaceEntails.tail Φ φ)

theorem SubEq.lift {S : Sig} {d m n : Nat} {Φ : FaceCtx d}
    {Δ : Ctx d m} {Γ : Ctx d n} {γ γ' : TSub d m n}
    (hΔ : CtxWf S Φ Δ) (hEq : SubEq S Φ Δ Γ γ γ') (A : Ty d n) (hAγ : TyWf S Φ Δ (A.tsubst γ)) :
    SubEq S Φ (.snoc Δ (A.tsubst γ)) (.snoc Γ A) (TSub.lift γ) (TSub.lift γ') := by
  intro x
  refine Fin.cases ?_ (fun j => ?_) x
  · simp only [Ctx.lookup_zero, TSub.lift, Fin.cases_zero, ← Ty.tshift_tsubst]
    exact TmEq.refl (.var (.snoc hΔ hAγ) 0)
  · simp only [Ctx.lookup_succ, TSub.lift, Fin.cases_succ, ← Ty.tshift_tsubst]
    exact (hEq j).tshift hΔ hAγ

theorem SubEq.dshift {S : Sig} {d m n : Nat} {Φ : FaceCtx d}
    {Δ : Ctx d m} {Γ : Ctx d n} {γ γ' : TSub d m n}
    (hEq : SubEq S Φ Δ Γ γ γ') :
    SubEq S Φ.dshift Δ.dshift Γ.dshift (TSub.dshift γ) (TSub.dshift γ') := by
  intro x
  simp only [Ctx.dshift, Ctx.lookup_dsubst, TSub.dshift, ← Ty.tsubst_dsubst_comm]
  exact (hEq x).dsubst DSub.shift

theorem SubEq.single {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {u u' : Tm d n}
    (hΓ : CtxWf S Φ Γ) (hu : TmEq S Φ Γ u u' A) :
    SubEq S Φ Γ (.snoc Γ A) (TSub.single u) (TSub.single u') := by
  intro x
  refine Fin.cases ?_ (fun j => ?_) x
  · change TmEq S Φ Γ u u' (A.tshift.tsubst1 u)
    rw [Ty.tsubst1_tshift]
    exact hu
  · change TmEq S Φ Γ (.var j) (.var j) ((Γ.lookup j).tshift.tsubst1 u)
    rw [Ty.tsubst1_tshift]
    exact .refl (.var hΓ j)

mutual
  theorem TyWf.tsubst_cong {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}, TyWf S Φ Γ A →
        ∀ {m : Nat} {Δ : Ctx d m} {γ γ' : TSub d m n},
          CtxWf S Φ Δ → SubValid S Φ Δ Γ γ → SubEq S Φ Δ Γ γ γ' →
          TyEq S Φ Δ (A.tsubst γ) (A.tsubst γ')
    | _, _, _, _, _, .empty _, _, _, _, _ => fun hΔ _ _ => .refl (.empty hΔ)
    | _, _, _, _, _, .unit _, _, _, _, _ => fun hΔ _ _ => .refl (.unit hΔ)
    | _, _, _, _, _, .bool _, _, _, _, _ => fun hΔ _ _ => .refl (.bool hΔ)
    | _, _, _, _, _, .nat _, _, _, _, _ => fun hΔ _ _ => .refl (.nat hΔ)
    | _, _, _, _, _, .sum hA hB, _, _, _, _ => fun hΔ hγ hEq =>
        .sum (hA.tsubst_cong hΔ hγ hEq) (hB.tsubst_cong hΔ hγ hEq)
    | _, _, _, _, _, .pi hA hB, _, _, _, _ => fun hΔ hγ hEq =>
        let hAγ := hA.tsubst hΔ hγ
        .pi hAγ (hA.tsubst_cong hΔ hγ hEq)
          (hB.tsubst_cong (.snoc hΔ hAγ) (hγ.lift hΔ _ hAγ) (hEq.lift hΔ _ hAγ))
    | _, _, _, _, _, .sigma hA hB, _, _, _, _ => fun hΔ hγ hEq =>
        let hAγ := hA.tsubst hΔ hγ
        .sigma hAγ (hA.tsubst_cong hΔ hγ hEq)
          (hB.tsubst_cong (.snoc hΔ hAγ) (hγ.lift hΔ _ hAγ) (hEq.lift hΔ _ hAγ))
    | _, _, _, _, _, .pathP hA h0 h1, _, _, _, _ => fun hΔ hγ hEq => by
        have hAeq := hA.tsubst_cong hΔ.dshift hγ.dshift hEq.dshift
        have h0eq := h0.tsubst_cong hΔ hγ hEq; rw [Ty.dsubst1_tsubst] at h0eq
        have h1eq := h1.tsubst_cong hΔ hγ hEq; rw [Ty.dsubst1_tsubst] at h1eq
        exact .pathP hAeq h0eq h1eq

  theorem HasType.tsubst_cong {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n}, HasType S Φ Γ t A →
        ∀ {m : Nat} {Δ : Ctx d m} {γ γ' : TSub d m n},
          CtxWf S Φ Δ → SubValid S Φ Δ Γ γ → SubEq S Φ Δ Γ γ γ' →
          TmEq S Φ Δ (t.tsubst γ) (t.tsubst γ') (A.tsubst γ)
    | _, _, _, _, _, _, .var _ x, _, _, _, _ => fun _ _ hEq => hEq x
    | _, _, _, _, _, _, .const _ hc, _, _, _, _ => fun hΔ _ _ => by
        rw [Ty.closedShift_tsubst]; exact .refl (.const hΔ hc)
    | _, _, _, _, _, _, .emptyRec hC ht, _, _, _, _ => fun hΔ hγ hEq => by
        rw [Ty.tsubst1_tsubst]
        exact .emptyRec_cong
          (hC.tsubst_cong (.snoc hΔ (.empty hΔ)) (hγ.lift hΔ .empty (.empty hΔ)) (hEq.lift hΔ .empty (.empty hΔ)))
          (ht.tsubst_cong hΔ hγ hEq)
    | _, _, _, _, _, _, .tt _, _, _, _, _ => fun hΔ _ _ => .refl (.tt hΔ)
    | _, _, _, _, _, _, .true _, _, _, _, _ => fun hΔ _ _ => .refl (.true hΔ)
    | _, _, _, _, _, _, .false _, _, _, _, _ => fun hΔ _ _ => .refl (.false hΔ)
    | _, _, _, _, _, _, .boolRec hC ht h0 h1, _, _, _, _ => fun hΔ hγ hEq => by
        rw [Ty.tsubst1_tsubst]
        have h0eq := h0.tsubst_cong hΔ hγ hEq; rw [Ty.tsubst1_tsubst] at h0eq
        have h1eq := h1.tsubst_cong hΔ hγ hEq; rw [Ty.tsubst1_tsubst] at h1eq
        exact .boolRec_cong
          (hC.tsubst_cong (.snoc hΔ (.bool hΔ)) (hγ.lift hΔ .bool (.bool hΔ)) (hEq.lift hΔ .bool (.bool hΔ)))
          (ht.tsubst_cong hΔ hγ hEq) h0eq h1eq
    | _, _, _, _, _, _, .zero _, _, _, _, _ => fun hΔ _ _ => .refl (.zero hΔ)
    | _, _, _, _, _, _, .succ ht, _, _, _, _ => fun hΔ hγ hEq => .succ_cong (ht.tsubst_cong hΔ hγ hEq)
    | _, _, _, _, _, _, .natRec hC hz hs ht, _, _, γ, γ' => fun hΔ hγ hEq => by
        rw [Ty.tsubst1_tsubst]
        have hCγ := hC.tsubst (.snoc hΔ (.nat hΔ)) (hγ.lift hΔ .nat (.nat hΔ))
        have hCeq := hC.tsubst_cong (.snoc hΔ (.nat hΔ)) (hγ.lift hΔ .nat (.nat hΔ)) (hEq.lift hΔ .nat (.nat hΔ))
        have hzeq := hz.tsubst_cong hΔ hγ hEq; rw [Ty.tsubst1_tsubst] at hzeq
        have hseq := hs.tsubst_cong (.snoc (.snoc hΔ (.nat hΔ)) hCγ)
          ((hγ.lift hΔ .nat (.nat hΔ)).lift (.snoc hΔ (.nat hΔ)) _ hCγ)
          ((hEq.lift hΔ .nat (.nat hΔ)).lift (.snoc hΔ (.nat hΔ)) _ hCγ)
        change TmEq S _ _ (Tm.tsubst (TSub.lift2 γ) _) (Tm.tsubst (TSub.lift2 γ') _) (Ty.tsubst (TSub.lift2 γ) _) at hseq
        rw [Ty.natStep_tsubst] at hseq
        exact .natRec_cong hCγ hCeq hzeq hseq (ht.tsubst_cong hΔ hγ hEq)
    | _, _, _, _, _, _, .inl hA hB ht, _, _, _, _ => fun hΔ hγ hEq =>
        .inl_cong (hA.tsubst hΔ hγ) (hB.tsubst hΔ hγ) (ht.tsubst_cong hΔ hγ hEq)
    | _, _, _, _, _, _, .inr hA hB hu, _, _, _, _ => fun hΔ hγ hEq =>
        .inr_cong (hA.tsubst hΔ hγ) (hB.tsubst hΔ hγ) (hu.tsubst_cong hΔ hγ hEq)
    | _, _, _, _, _, _, .sumRec (A := A0) (B := B0) hA hB hC hu hv ht, _, _, _, _ => fun hΔ hγ hEq => by
        rw [Ty.tsubst1_tsubst]
        have hAγ := hA.tsubst hΔ hγ
        have hBγ := hB.tsubst hΔ hγ
        have hCeq := hC.tsubst_cong (.snoc hΔ (.sum hAγ hBγ))
          (hγ.lift hΔ (.sum A0 B0) (.sum hAγ hBγ)) (hEq.lift hΔ (.sum A0 B0) (.sum hAγ hBγ))
        have hueq := hu.tsubst_cong (.snoc hΔ hAγ) (hγ.lift hΔ A0 hAγ) (hEq.lift hΔ A0 hAγ)
        rw [Ty.inlSub_tsubst] at hueq
        have hveq := hv.tsubst_cong (.snoc hΔ hBγ) (hγ.lift hΔ B0 hBγ) (hEq.lift hΔ B0 hBγ)
        rw [Ty.inrSub_tsubst] at hveq
        exact .sumRec_cong hAγ hBγ hCeq hueq hveq (ht.tsubst_cong hΔ hγ hEq)
    | _, _, _, _, _, _, .lam hA ht, _, _, _, _ => fun hΔ hγ hEq =>
        let hAγ := hA.tsubst hΔ hγ
        .lam_cong hAγ (hA.tsubst_cong hΔ hγ hEq)
          (ht.tsubst_cong (.snoc hΔ hAγ) (hγ.lift hΔ _ hAγ) (hEq.lift hΔ _ hAγ))
    | _, _, _, _, _, _, .app hf hu, _, _, _, _ => fun hΔ hγ hEq => by
        rw [Ty.tsubst1_tsubst]
        exact .app_cong (hf.tsubst_cong hΔ hγ hEq) (hu.tsubst_cong hΔ hγ hEq)
    | _, _, _, _, _, _, .pair hA hB ht hu, _, _, _, _ => fun hΔ hγ hEq => by
        have hAγ := hA.tsubst hΔ hγ
        have hBγ := hB.tsubst (.snoc hΔ hAγ) (hγ.lift hΔ _ hAγ)
        have hueq := hu.tsubst_cong hΔ hγ hEq; rw [Ty.tsubst1_tsubst] at hueq
        exact .pair_cong hAγ hBγ (ht.tsubst_cong hΔ hγ hEq) hueq
    | _, _, _, _, _, _, .fst hp, _, _, _, _ => fun hΔ hγ hEq => .fst_cong (hp.tsubst_cong hΔ hγ hEq)
    | _, _, _, _, _, _, .snd hp, _, _, _, _ => fun hΔ hγ hEq => by
        rw [Ty.tsubst1_tsubst]
        exact .snd_cong (hp.tsubst_cong hΔ hγ hEq)
    | _, _, _, _, _, _, .plam hA ht h0 h1, _, _, _, _ => fun hΔ hγ hEq => by
        have hAγ := hA.tsubst hΔ.dshift hγ.dshift
        have hteq := ht.tsubst_cong hΔ.dshift hγ.dshift hEq.dshift
        have h0γ := h0.tsubst hΔ hγ; rw [Tm.dsubst1_tsubst, Ty.dsubst1_tsubst] at h0γ
        have h1γ := h1.tsubst hΔ hγ; rw [Tm.dsubst1_tsubst, Ty.dsubst1_tsubst] at h1γ
        exact .plam_cong hAγ hteq h0γ h1γ
    | _, _, _, _, _, _, .papp hp r, _, _, _, _ => fun hΔ hγ hEq => by
        rw [Ty.dsubst1_tsubst]
        exact .papp_cong (hp.tsubst_cong hΔ hγ hEq) (.refl r)
    | _, _, _, _, _, _, .abort hbot hA, _, _, _, _ => fun hΔ hγ _ =>
        .refl (.abort hbot (hA.tsubst hΔ hγ))
    | _, _, _, _, _, _, .split hcov hA ht hu hov, _, _, _, _ => fun hΔ hγ hEq =>
        .split_cong hcov (hA.tsubst hΔ hγ) (CofEq.refl _ _) (CofEq.refl _ _)
          (ht.tsubst_cong (hΔ.faceCons _) (hγ.faceCons _) (hEq.faceCons _))
          (hu.tsubst_cong (hΔ.faceCons _) (hγ.faceCons _) (hEq.faceCons _))
          (hov.tsubst ((hΔ.faceCons _).faceCons _) ((hγ.faceCons _).faceCons _))
    | _, _, _, _, _, _, .com hA ht hb hcap, _, _, _, _ => fun hΔ hγ hEq => by
        rw [Ty.dsubst1_tsubst]
        have hAeq := hA.tsubst_cong hΔ.dshift hγ.dshift hEq.dshift
        have hteq := ht.tsubst_cong (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _) (hEq.dshift.faceCons _)
        have hbeq := hb.tsubst_cong hΔ hγ hEq; rw [Ty.dsubst1_tsubst] at hbeq
        have hcap' := hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _)
        rw [Tm.dsubst1_tsubst, Ty.dsubst1_tsubst] at hcap'
        exact .com_cong hAeq (.refl _) (.refl _) (CofEq.refl _ _) hteq hbeq hcap'
    | _, _, _, _, _, _, .fhcom (A := A0) hd hA ht hb hcap, _, _, γ, γ' => fun hΔ hγ hEq => by
        have hd1 : (A0.tsubst γ).isDiscreteHead = true := by rw [Ty.isDiscreteHead_tsubst]; exact hd
        have hd2 : (A0.tsubst γ').isDiscreteHead = true := by rw [Ty.isDiscreteHead_tsubst]; exact hd
        have hteq := ht.tsubst_cong (hΔ.dshift.faceCons _) (hγ.dshift.faceCons _) (hEq.dshift.faceCons _)
        rw [← Ty.dshift_tsubst] at hteq
        have hcap' := hcap.tsubst (hΔ.faceCons _) (hγ.faceCons _); rw [Tm.dsubst1_tsubst] at hcap'
        exact .fhcom_cong hd1 hd2 (hA.tsubst_cong hΔ hγ hEq) (.refl _) (.refl _) (CofEq.refl _ _)
          hteq (hb.tsubst_cong hΔ hγ hEq) hcap'
    | _, _, _, _, _, _, .ann hA ht, _, _, _, _ => fun hΔ hγ hEq =>
        .ann_cong (hA.tsubst_cong hΔ hγ hEq) (ht.tsubst_cong hΔ hγ hEq)
    | _, _, _, _, _, _, .conv ht hAB, _, _, _, _ => fun hΔ hγ hEq =>
        .conv (ht.tsubst_cong hΔ hγ hEq) (hAB.tsubst hΔ hγ)
end

theorem TyEq.tsubst1_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {B : Ty d (n + 1)} {t t' : Tm d n}
    (hΓ : CtxWf S Φ Γ) (hB : TyWf S Φ (.snoc Γ A) B)
    (ht : HasType S Φ Γ t A) (htt' : TmEq S Φ Γ t t' A) :
    TyEq S Φ Γ (B.tsubst1 t) (B.tsubst1 t') :=
  hB.tsubst_cong hΓ (SubValid.single hΓ ht) (SubEq.single hΓ htt')

theorem TmEq.tsubst1_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {B : Ty d (n + 1)} {f : Tm d (n + 1)} {t t' : Tm d n}
    (hΓ : CtxWf S Φ Γ) (hf : HasType S Φ (.snoc Γ A) f B)
    (ht : HasType S Φ Γ t A) (htt' : TmEq S Φ Γ t t' A) :
    TmEq S Φ Γ (f.tsubst1 t) (f.tsubst1 t') (B.tsubst1 t) :=
  hf.tsubst_cong hΓ (SubValid.single hΓ ht) (SubEq.single hΓ htt')

/-! ## 3b. Dimension Substitution Functionality (`dsubst_cong`) & Unifier Admissibility -/

/-- Pointwise cofibration equality of two dimension substitutions `σ₁, σ₂ : Ψ_k → Ψ_d`. -/
def DSubEq {k d : Nat} (Ψ : FaceCtx k) (σ₁ σ₂ : DSub k d) : Prop :=
  ∀ i : Fin d, CofEntails Ψ (.ceq (σ₁ i) (σ₂ i))

theorem DSubEq.refl {k d : Nat} (Ψ : FaceCtx k) (σ : DSub k d) : DSubEq Ψ σ σ :=
  fun i => .refl (σ i)

theorem DSubEq.symm {k d : Nat} {Ψ : FaceCtx k} {σ₁ σ₂ : DSub k d} (h : DSubEq Ψ σ₁ σ₂) :
    DSubEq Ψ σ₂ σ₁ :=
  fun i => (h i).symm

theorem DSubEq.faceCut {k d : Nat} {Φ Ψ : FaceCtx k} {σ₁ σ₂ : DSub k d}
    (h : DSubEq Φ σ₁ σ₂) (hΨ : FaceEntails Ψ Φ) : DSubEq Ψ σ₁ σ₂ :=
  fun i => (h i).cut_all hΨ

theorem DSubEq.faceCons {k d : Nat} {Ψ : FaceCtx k} {σ₁ σ₂ : DSub k d} (φ : Cof k)
    (h : DSubEq Ψ σ₁ σ₂) : DSubEq (φ :: Ψ) σ₁ σ₂ :=
  h.faceCut (FaceEntails.tail Ψ φ)

theorem DSubEq.lift {k d : Nat} {Ψ : FaceCtx k} {σ₁ σ₂ : DSub k d} (h : DSubEq Ψ σ₁ σ₂) :
    DSubEq Ψ.dshift (DSub.lift σ₁) (DSub.lift σ₂) := fun i =>
  Fin.cases (.refl (.var 0)) (fun j => (h j).dshift) i

theorem DSubEq.single {d : Nat} {Φ : FaceCtx d} {r₁ r₂ : Dim d} (h : CofEntails Φ (.ceq r₁ r₂)) :
    DSubEq Φ (DSub.single r₁) (DSub.single r₂) := fun i =>
  Fin.cases h (fun j => .refl (.var j)) i

theorem Dim.subst_cong {k d : Nat} {Ψ : FaceCtx k} {σ₁ σ₂ : DSub k d}
    (h : DSubEq Ψ σ₁ σ₂) : (r : Dim d) → CofEntails Ψ (.ceq (r.subst σ₁) (r.subst σ₂))
  | .zero => .refl .zero
  | .one => .refl .one
  | .var i => h i

theorem Cof.dsubst_cong {k d : Nat} {Ψ : FaceCtx k} {σ₁ σ₂ : DSub k d}
    (h : DSubEq Ψ σ₁ σ₂) : (φ : Cof d) → CofEq Ψ (φ.dsubst σ₁) (φ.dsubst σ₂)
  | .ceq r s => by
      have hr := Dim.subst_cong h r
      have hs := Dim.subst_cong h s
      constructor
      · have h1 := hr.weaken (Ψ := Cof.ceq (Dim.subst σ₁ r) (Dim.subst σ₁ s) :: Ψ)
          (fun _ hx => List.mem_cons_of_mem _ hx)
        have h2 := hs.weaken (Ψ := Cof.ceq (Dim.subst σ₁ r) (Dim.subst σ₁ s) :: Ψ)
          (fun _ hx => List.mem_cons_of_mem _ hx)
        exact h1.symm.trans ((CofEntails.head _ _).trans h2)
      · have h1 := hr.weaken (Ψ := Cof.ceq (Dim.subst σ₂ r) (Dim.subst σ₂ s) :: Ψ)
          (fun _ hx => List.mem_cons_of_mem _ hx)
        have h2 := hs.weaken (Ψ := Cof.ceq (Dim.subst σ₂ r) (Dim.subst σ₂ s) :: Ψ)
          (fun _ hx => List.mem_cons_of_mem _ hx)
        exact h1.trans ((CofEntails.head _ _).trans h2.symm)
  | .cor a b => by
      have ha := Cof.dsubst_cong h a
      have hb := Cof.dsubst_cong h b
      constructor
      · exact .or_elim
          (.or_l (ha.1.weaken fun _ hx => by cases hx with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht)))
          (.or_r (hb.1.weaken fun _ hx => by cases hx with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht)))
          (.head _ _)
      · exact .or_elim
          (.or_l (ha.2.weaken fun _ hx => by cases hx with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht)))
          (.or_r (hb.2.weaken fun _ hx => by cases hx with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht)))
          (.head _ _)
  | .cand a b => by
      have ha := Cof.dsubst_cong h a
      have hb := Cof.dsubst_cong h b
      constructor
      · refine .and_elim (.head _ _) (.and_intro ?_ ?_)
        · exact ha.1.weaken fun _ hx => by
            cases hx with
            | head => exact .tail _ (.head _)
            | tail _ ht => exact .tail _ (.tail _ (.tail _ ht))
        · exact hb.1.weaken fun _ hx => by
            cases hx with
            | head => exact .head _
            | tail _ ht => exact .tail _ (.tail _ (.tail _ ht))
      · refine .and_elim (.head _ _) (.and_intro ?_ ?_)
        · exact ha.2.weaken fun _ hx => by
            cases hx with
            | head => exact .tail _ (.head _)
            | tail _ ht => exact .tail _ (.tail _ (.tail _ ht))
        · exact hb.2.weaken fun _ hx => by
            cases hx with
            | head => exact .head _
            | tail _ ht => exact .tail _ (.tail _ (.tail _ ht))
  | .call a => by
      have ha := Cof.dsubst_cong h.lift a
      constructor
      · exact CofEntails.all_mono (.head _ _)
          (ha.1.weaken fun _ hx => by
            cases hx with
            | head => exact .head _
            | tail _ ht => exact .tail _ (.tail _ ht))
      · exact CofEntails.all_mono (.head _ _)
          (ha.2.weaken fun _ hx => by
            cases hx with
            | head => exact .head _
            | tail _ ht => exact .tail _ (.tail _ ht))

theorem FaceEntails.dsubst_cong_lift {k d : Nat} {Φ : FaceCtx d} {Ψ : FaceCtx k} {σ : DSub k d}
    (hΨ : FaceEntails Ψ (Φ.dsubst σ)) : FaceEntails Ψ.dshift (Φ.dshift.dsubst (DSub.lift σ)) := by
  rw [FaceCtx.dshift_dsubst]
  exact hΨ.lift

theorem FaceEntails.dsubst_cong_lift_cons {k d : Nat} {Φ : FaceCtx d} {Ψ : FaceCtx k}
    {σ : DSub k d} {φ : Cof d} (hΨ : FaceEntails Ψ (Φ.dsubst σ)) :
    FaceEntails ((φ.dsubst σ).dshift :: Ψ.dshift)
      (FaceCtx.dsubst (DSub.lift σ) (φ.dshift :: Φ.dshift)) := by
  change FaceEntails _ ((φ.dshift.dsubst (DSub.lift σ)) :: (Φ.dshift.dsubst (DSub.lift σ)))
  rw [Cof.dsubst_dshift, FaceCtx.dshift_dsubst]
  exact hΨ.lift.cons

mutual
  theorem CtxWf.dsubst_cong {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}, CtxWf S Φ Γ →
        ∀ {k : Nat} {Ψ : FaceCtx k} {σ₁ σ₂ : DSub k d},
          FaceEntails Ψ (Φ.dsubst σ₁) → DSubEq Ψ σ₁ σ₂ →
          CtxEq S Ψ (Γ.dsubst σ₁) (Γ.dsubst σ₂)
    | _, _, _, _, .nil, _, _, _, _ => fun _ _ => .nil
    | _, _, _, _, .snoc hΓ hA, _, _, _, _ => fun hΨ hσ =>
        .snoc (hΓ.dsubst_cong hΨ hσ) (hA.dsubst_cong hΨ hσ)

  theorem TyWf.dsubst_cong {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}, TyWf S Φ Γ A →
        ∀ {k : Nat} {Ψ : FaceCtx k} {σ₁ σ₂ : DSub k d},
          FaceEntails Ψ (Φ.dsubst σ₁) → DSubEq Ψ σ₁ σ₂ →
          TyEq S Ψ (Γ.dsubst σ₁) (A.dsubst σ₁) (A.dsubst σ₂)
    | _, _, _, _, _, .empty hΓ, _, _, σ₁, _ => fun hΨ _ => .refl (.empty ((hΓ.dsubst σ₁).faceCut hΨ))
    | _, _, _, _, _, .unit hΓ, _, _, σ₁, _ => fun hΨ _ => .refl (.unit ((hΓ.dsubst σ₁).faceCut hΨ))
    | _, _, _, _, _, .bool hΓ, _, _, σ₁, _ => fun hΨ _ => .refl (.bool ((hΓ.dsubst σ₁).faceCut hΨ))
    | _, _, _, _, _, .nat hΓ, _, _, σ₁, _ => fun hΨ _ => .refl (.nat ((hΓ.dsubst σ₁).faceCut hΨ))
    | _, _, _, _, _, .sum hA hB, _, _, _, _ => fun hΨ hσ =>
        .sum (hA.dsubst_cong hΨ hσ) (hB.dsubst_cong hΨ hσ)
    | _, _, _, _, _, .pi hA hB, _, _, σ₁, _ => fun hΨ hσ =>
        .pi ((hA.dsubst σ₁).faceCut hΨ) (hA.dsubst_cong hΨ hσ) (hB.dsubst_cong hΨ hσ)
    | _, _, _, _, _, .sigma hA hB, _, _, σ₁, _ => fun hΨ hσ =>
        .sigma ((hA.dsubst σ₁).faceCut hΨ) (hA.dsubst_cong hΨ hσ) (hB.dsubst_cong hΨ hσ)
    | _, _, _, Γ, _, .pathP hA h0 h1, _, _, σ₁, _ => fun hΨ hσ => by
        have hAeq := hA.dsubst_cong (FaceEntails.dsubst_cong_lift hΨ) hσ.lift
        have hctx : Γ.dshift.dsubst (DSub.lift σ₁) = (Γ.dsubst σ₁).dshift := by
          simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.shift_lift]
        rw [hctx] at hAeq
        have h0eq := h0.dsubst_cong hΨ hσ; rw [Ty.dsubst1_dsubst] at h0eq
        have h1eq := h1.dsubst_cong hΨ hσ; rw [Ty.dsubst1_dsubst] at h1eq
        exact .pathP hAeq h0eq h1eq

  theorem HasType.dsubst_cong {S : Sig} :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n}, HasType S Φ Γ t A →
        ∀ {k : Nat} {Ψ : FaceCtx k} {σ₁ σ₂ : DSub k d},
          FaceEntails Ψ (Φ.dsubst σ₁) → DSubEq Ψ σ₁ σ₂ →
          TmEq S Ψ (Γ.dsubst σ₁) (t.dsubst σ₁) (t.dsubst σ₂) (A.dsubst σ₁)
    | _, _, _, _, _, _, .var hΓ x, _, _, σ₁, _ => fun hΨ _ => by
        rw [← Ctx.lookup_dsubst]
        exact .refl (.var ((hΓ.dsubst σ₁).faceCut hΨ) x)
    | _, _, _, _, _, _, .const hΓ hc, _, _, σ₁, _ => fun hΨ _ => by
        rw [Ty.closedShift_dsubst]
        exact .refl (.const ((hΓ.dsubst σ₁).faceCut hΨ) hc)
    | _, _, _, _, _, _, .emptyRec hC ht, _, _, _, _ => fun hΨ hσ => by
        rw [Ty.tsubst1_dsubst]
        exact .emptyRec_cong (hC.dsubst_cong hΨ hσ) (ht.dsubst_cong hΨ hσ)
    | _, _, _, _, _, _, .tt hΓ, _, _, σ₁, _ => fun hΨ _ => .refl (.tt ((hΓ.dsubst σ₁).faceCut hΨ))
    | _, _, _, _, _, _, .true hΓ, _, _, σ₁, _ => fun hΨ _ => .refl (.true ((hΓ.dsubst σ₁).faceCut hΨ))
    | _, _, _, _, _, _, .false hΓ, _, _, σ₁, _ => fun hΨ _ => .refl (.false ((hΓ.dsubst σ₁).faceCut hΨ))
    | _, _, _, _, _, _, .boolRec hC ht h0 h1, _, _, _, _ => fun hΨ hσ => by
        rw [Ty.tsubst1_dsubst]
        have h0eq := h0.dsubst_cong hΨ hσ; rw [Ty.tsubst1_dsubst] at h0eq
        have h1eq := h1.dsubst_cong hΨ hσ; rw [Ty.tsubst1_dsubst] at h1eq
        exact .boolRec_cong (hC.dsubst_cong hΨ hσ) (ht.dsubst_cong hΨ hσ) h0eq h1eq
    | _, _, _, _, _, _, .zero hΓ, _, _, σ₁, _ => fun hΨ _ => .refl (.zero ((hΓ.dsubst σ₁).faceCut hΨ))
    | _, _, _, _, _, _, .succ ht, _, _, _, _ => fun hΨ hσ => .succ_cong (ht.dsubst_cong hΨ hσ)
    | _, _, _, _, _, _, .natRec hC hz hs ht, _, _, σ₁, _ => fun hΨ hσ => by
        rw [Ty.tsubst1_dsubst]
        have hzeq := hz.dsubst_cong hΨ hσ; rw [Ty.tsubst1_dsubst] at hzeq
        have hseq := hs.dsubst_cong hΨ hσ; rw [Ty.natStep_dsubst] at hseq
        exact .natRec_cong ((hC.dsubst σ₁).faceCut hΨ) (hC.dsubst_cong hΨ hσ) hzeq hseq (ht.dsubst_cong hΨ hσ)
    | _, _, _, _, _, _, .inl hA hB ht, _, _, σ₁, _ => fun hΨ hσ =>
        .inl_cong ((hA.dsubst σ₁).faceCut hΨ) ((hB.dsubst σ₁).faceCut hΨ) (ht.dsubst_cong hΨ hσ)
    | _, _, _, _, _, _, .inr hA hB hu, _, _, σ₁, _ => fun hΨ hσ =>
        .inr_cong ((hA.dsubst σ₁).faceCut hΨ) ((hB.dsubst σ₁).faceCut hΨ) (hu.dsubst_cong hΨ hσ)
    | _, _, _, _, _, _, .sumRec hA hB hC hu hv ht, _, _, σ₁, _ => fun hΨ hσ => by
        rw [Ty.tsubst1_dsubst]
        have hueq := hu.dsubst_cong hΨ hσ; rw [Ty.inlSub_dsubst] at hueq
        have hveq := hv.dsubst_cong hΨ hσ; rw [Ty.inrSub_dsubst] at hveq
        exact .sumRec_cong ((hA.dsubst σ₁).faceCut hΨ) ((hB.dsubst σ₁).faceCut hΨ)
          (hC.dsubst_cong hΨ hσ) hueq hveq (ht.dsubst_cong hΨ hσ)
    | _, _, _, _, _, _, .lam hA ht, _, _, σ₁, _ => fun hΨ hσ =>
        .lam_cong ((hA.dsubst σ₁).faceCut hΨ) (hA.dsubst_cong hΨ hσ) (ht.dsubst_cong hΨ hσ)
    | _, _, _, _, _, _, .app hf hu, _, _, _, _ => fun hΨ hσ => by
        rw [Ty.tsubst1_dsubst]
        exact .app_cong (hf.dsubst_cong hΨ hσ) (hu.dsubst_cong hΨ hσ)
    | _, _, _, _, _, _, .pair hA hB ht hu, _, _, σ₁, _ => fun hΨ hσ => by
        have hueq := hu.dsubst_cong hΨ hσ; rw [Ty.tsubst1_dsubst] at hueq
        exact .pair_cong ((hA.dsubst σ₁).faceCut hΨ) ((hB.dsubst σ₁).faceCut hΨ)
          (ht.dsubst_cong hΨ hσ) hueq
    | _, _, _, _, _, _, .fst hp, _, _, _, _ => fun hΨ hσ => .fst_cong (hp.dsubst_cong hΨ hσ)
    | _, _, _, _, _, _, .snd hp, _, _, _, _ => fun hΨ hσ => by
        rw [Ty.tsubst1_dsubst]
        exact .snd_cong (hp.dsubst_cong hΨ hσ)
    | _, _, _, Γ, _, _, .plam hA ht h0 h1, _, _, σ₁, _ => fun hΨ hσ => by
        have hctx : Γ.dshift.dsubst (DSub.lift σ₁) = (Γ.dsubst σ₁).dshift := by
          simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.shift_lift]
        have hA' := (hA.dsubst (DSub.lift σ₁)).faceCut (FaceEntails.dsubst_cong_lift hΨ)
        rw [hctx] at hA'
        have hteq := ht.dsubst_cong (FaceEntails.dsubst_cong_lift hΨ) hσ.lift
        rw [hctx] at hteq
        have h0' := (h0.dsubst σ₁).faceCut hΨ; rw [Tm.dsubst1_dsubst, Ty.dsubst1_dsubst] at h0'
        have h1' := (h1.dsubst σ₁).faceCut hΨ; rw [Tm.dsubst1_dsubst, Ty.dsubst1_dsubst] at h1'
        exact .plam_cong hA' hteq h0' h1'
    | _, _, _, _, _, _, .papp hp r, _, _, _, _ => fun hΨ hσ => by
        rw [Ty.dsubst1_dsubst]
        exact .papp_cong (hp.dsubst_cong hΨ hσ) (Dim.subst_cong hσ r)
    | _, _, _, _, _, _, .abort hbot hA, _, _, σ₁, _ => fun hΨ _ =>
        .refl (.abort ((hbot.dsubst σ₁).cut_all hΨ) ((hA.dsubst σ₁).faceCut hΨ))
    | _, _, _, _, _, _, .split hcov hA ht hu hov, _, _, σ₁, _ => fun hΨ hσ =>
        .split_cong ((hcov.dsubst σ₁).cut_all hΨ) ((hA.dsubst σ₁).faceCut hΨ)
          (Cof.dsubst_cong hσ _) (Cof.dsubst_cong hσ _)
          (ht.dsubst_cong hΨ.cons (hσ.faceCons _))
          (hu.dsubst_cong hΨ.cons (hσ.faceCons _))
          ((hov.dsubst σ₁).faceCut hΨ.cons.cons)
    | _, _, _, Γ, _, _, .com hA ht hb hcap, _, _, σ₁, _ => fun hΨ hσ => by
        rw [Ty.dsubst1_dsubst]
        have hctx : Γ.dshift.dsubst (DSub.lift σ₁) = (Γ.dsubst σ₁).dshift := by
          simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.shift_lift]
        have hAeq := hA.dsubst_cong (FaceEntails.dsubst_cong_lift hΨ) hσ.lift
        rw [hctx] at hAeq
        have hteq := ht.dsubst_cong (FaceEntails.dsubst_cong_lift_cons hΨ) (hσ.lift.faceCons _)
        rw [hctx] at hteq
        have hbeq := hb.dsubst_cong hΨ hσ; rw [Ty.dsubst1_dsubst] at hbeq
        have hcap' := (hcap.dsubst σ₁).faceCut hΨ.cons
        rw [Tm.dsubst1_dsubst, Ty.dsubst1_dsubst] at hcap'
        exact .com_cong hAeq (Dim.subst_cong hσ _) (Dim.subst_cong hσ _) (Cof.dsubst_cong hσ _)
          hteq hbeq hcap'
    | _, _, _, Γ, _, _, .fhcom (A := A0) hd hA ht hb hcap, _, _, σ₁, σ₂ => fun hΨ hσ => by
        have hd1 : (A0.dsubst σ₁).isDiscreteHead = true := by rw [Ty.isDiscreteHead_dsubst]; exact hd
        have hd2 : (A0.dsubst σ₂).isDiscreteHead = true := by rw [Ty.isDiscreteHead_dsubst]; exact hd
        have hctx : Γ.dshift.dsubst (DSub.lift σ₁) = (Γ.dsubst σ₁).dshift := by
          simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.shift_lift]
        have hteq := ht.dsubst_cong (FaceEntails.dsubst_cong_lift_cons hΨ) (hσ.lift.faceCons _)
        rw [hctx, ← Ty.dshift_dsubst] at hteq
        have hcap' := (hcap.dsubst σ₁).faceCut hΨ.cons; rw [Tm.dsubst1_dsubst] at hcap'
        exact .fhcom_cong hd1 hd2 (hA.dsubst_cong hΨ hσ)
          (Dim.subst_cong hσ _) (Dim.subst_cong hσ _) (Cof.dsubst_cong hσ _)
          hteq (hb.dsubst_cong hΨ hσ) hcap'
    | _, _, _, _, _, _, .ann hA ht, _, _, _, _ => fun hΨ hσ =>
        .ann_cong (hA.dsubst_cong hΨ hσ) (ht.dsubst_cong hΨ hσ)
    | _, _, _, _, _, _, .conv ht hAB, _, _, σ₁, _ => fun hΨ hσ =>
        .conv (ht.dsubst_cong hΨ hσ) ((hAB.dsubst σ₁).faceCut hΨ)
end

private theorem faceCtx_dshift_eq {d : Nat} (Φ : FaceCtx d) :
    Φ.dshift = FaceCtx.dsubst DSub.shift Φ := by
  induction Φ with
  | nil => rfl
  | cons φ Φ ih => exact congrArg (φ.dshift :: ·) ih

private theorem faceCtx_dsubst1_dshift {d : Nat} (Φ : FaceCtx d) (r : Dim d) :
    Φ.dshift.dsubst (DSub.single r) = Φ := by
  rw [faceCtx_dshift_eq, FaceCtx.dsubst_comp, DSub.single_shift, FaceCtx.dsubst_id]

theorem TyWf.dsubst1_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {r₁ r₂ : Dim d}
    (hA : TyWf S Φ.dshift Γ.dshift A) (hr : CofEntails Φ (.ceq r₁ r₂)) :
    TyEq S Φ Γ (A.dsubst1 r₁) (A.dsubst1 r₂) := by
  have hΦ : FaceEntails Φ (Φ.dshift.dsubst (DSub.single r₁)) := by
    rw [faceCtx_dsubst1_dshift]; exact FaceEntails.refl Φ
  have h := hA.dsubst_cong hΦ (DSubEq.single hr)
  simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id] at h
  exact h

theorem HasType.dsubst1_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t : Tm (d + 1) n} {A : Ty (d + 1) n} {r₁ r₂ : Dim d}
    (ht : HasType S Φ.dshift Γ.dshift t A) (hr : CofEntails Φ (.ceq r₁ r₂)) :
    TmEq S Φ Γ (t.dsubst1 r₁) (t.dsubst1 r₂) (A.dsubst1 r₁) := by
  have hΦ : FaceEntails Φ (Φ.dshift.dsubst (DSub.single r₁)) := by
    rw [faceCtx_dsubst1_dshift]; exact FaceEntails.refl Φ
  have h := ht.dsubst_cong hΦ (DSubEq.single hr)
  simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id] at h
  exact h

theorem HasType.dsubst1_face_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {φ : Cof d} {t : Tm (d + 1) n} {A : Ty (d + 1) n} {r₁ r₂ : Dim d}
    (ht : HasType S (φ.dshift :: Φ.dshift) Γ.dshift t A) (hr : CofEntails (φ :: Φ) (.ceq r₁ r₂)) :
    TmEq S (φ :: Φ) Γ (t.dsubst1 r₁) (t.dsubst1 r₂) (A.dsubst1 r₁) := by
  have hΦ : FaceEntails (φ :: Φ) (FaceCtx.dsubst (DSub.single r₁) (φ.dshift :: Φ.dshift)) := by
    have heq : FaceCtx.dsubst (DSub.single r₁) (φ.dshift :: Φ.dshift) = φ :: Φ := by
      change (φ.dshift.dsubst1 r₁) :: (Φ.dshift.dsubst (DSub.single r₁)) = φ :: Φ
      rw [Cof.dsubst1_dshift, faceCtx_dsubst1_dshift]
    rw [heq]; exact FaceEntails.refl _
  have h := ht.dsubst_cong hΦ (DSubEq.single hr)
  simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id] at h
  exact h

/-- Admissibility of unifying a face context via a substitution `θ` entailed by `Φ` (`TyEq`). -/
theorem TyEq.of_unifier {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B : Ty d n} (θ : DSub d d) (hθ : DSubEq Φ DSub.id θ)
    (hA : TyWf S Φ Γ A) (hB : TyWf S Φ Γ B)
    (hEq : TyEq S Φ (Γ.dsubst θ) (A.dsubst θ) (B.dsubst θ)) :
    TyEq S Φ Γ A B := by
  have hΦid : FaceEntails Φ (Φ.dsubst DSub.id) := by rw [FaceCtx.dsubst_id]; exact FaceEntails.refl Φ
  have hΓθ : CtxEq S Φ Γ (Γ.dsubst θ) := by
    have h := hA.ctxWf.dsubst_cong hΦid hθ; rw [Ctx.dsubst_id] at h; exact h
  have hAθ : TyEq S Φ Γ A (A.dsubst θ) := by
    have h := hA.dsubst_cong hΦid hθ; rw [Ctx.dsubst_id, Ty.dsubst_id] at h; exact h
  have hBθ : TyEq S Φ Γ B (B.dsubst θ) := by
    have h := hB.dsubst_cong hΦid hθ; rw [Ctx.dsubst_id, Ty.dsubst_id] at h; exact h
  exact .trans hAθ (.trans (hEq.ctxConv hA.ctxWf hΓθ) hBθ.sym)

/-- Admissibility of unifying a face context via a substitution `θ` entailed by `Φ` (`TmEq`). -/
theorem TmEq.of_unifier {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t u : Tm d n} {A : Ty d n} (θ : DSub d d) (hθ : DSubEq Φ DSub.id θ)
    (hA : TyWf S Φ Γ A) (ht : HasType S Φ Γ t A) (hu : HasType S Φ Γ u A)
    (hEq : TmEq S Φ (Γ.dsubst θ) (t.dsubst θ) (u.dsubst θ) (A.dsubst θ)) :
    TmEq S Φ Γ t u A := by
  have hΦid : FaceEntails Φ (Φ.dsubst DSub.id) := by rw [FaceCtx.dsubst_id]; exact FaceEntails.refl Φ
  have hΓθ : CtxEq S Φ Γ (Γ.dsubst θ) := by
    have h := hA.ctxWf.dsubst_cong hΦid hθ; rw [Ctx.dsubst_id] at h; exact h
  have hAθ : TyEq S Φ Γ A (A.dsubst θ) := by
    have h := hA.dsubst_cong hΦid hθ; rw [Ctx.dsubst_id, Ty.dsubst_id] at h; exact h
  have htθ : TmEq S Φ Γ t (t.dsubst θ) A := by
    have h := ht.dsubst_cong hΦid hθ; rw [Ctx.dsubst_id, Tm.dsubst_id, Ty.dsubst_id] at h; exact h
  have huθ : TmEq S Φ Γ u (u.dsubst θ) A := by
    have h := hu.dsubst_cong hΦid hθ; rw [Ctx.dsubst_id, Tm.dsubst_id, Ty.dsubst_id] at h; exact h
  exact .trans htθ (.trans (.conv (hEq.ctxConv hA.ctxWf hΓθ) hAθ.sym) huθ.sym)

/-! ## 4. Typing of Kan Reducts (`fhcomFill`, `*_fhcom`, `comPi`, `comSigma`, `comPathP`) & Full Presupposition -/

private theorem dsub_wk1_shift {d : Nat} :
    DSub.comp DSub.wk1 (DSub.shift (d := d)) = DSub.comp DSub.shift DSub.shift := by
  funext i; rfl

private theorem faceCtx_wk1_dshift {d : Nat} (Φ : FaceCtx d) :
    Φ.dshift.dsubst DSub.wk1 = Φ.dshift.dshift := by
  rw [faceCtx_dshift_eq, faceCtx_dshift_eq,
    FaceCtx.dsubst_comp, FaceCtx.dsubst_comp, dsub_wk1_shift]

private theorem ty_tsubst1_dsubst1 {d n : Nat} (A : Ty (d + 1) (n + 1)) (u : Tm (d + 1) n) (r : Dim d) :
    (A.tsubst1 u).dsubst1 r = (A.dsubst1 r).tsubst1 (u.dsubst1 r) :=
  Ty.tsubst1_dsubst (DSub.single r) A u

private theorem ty_tshift_dsubst1 {d n : Nat} (A : Ty (d + 1) n) (r : Dim d) :
    A.tshift.dsubst1 r = (A.dsubst1 r).tshift :=
  Ty.dsubst_tren_comm (DSub.single r) TRen.shift A

private theorem ty_replace0_dsubst1 {d n : Nat} (B : Ty (d + 1) (n + 1)) (u : Tm (d + 1) (n + 1)) (r : Dim d) :
    (B.tsubst (TSub.replace0 u)).dsubst1 r = (B.dsubst1 r).tsubst (TSub.replace0 (u.dsubst1 r)) := by
  rw [Ty.dsubst1, Ty.tsubst_dsubst_comm, TSub.replace0_dsubst]

private theorem faceCtx_wk1_dshift_cons {d : Nat} (φ : Cof d) (Φ : FaceCtx d) :
    FaceCtx.dsubst DSub.wk1 (φ.dshift :: Φ.dshift) = φ.dshift.dshift :: Φ.dshift.dshift := by
  change (φ.dshift.dsubst DSub.wk1) :: (Φ.dshift.dsubst DSub.wk1) = _
  rw [faceCtx_wk1_dshift]
  congr 1
  simp only [Cof.dshift, Cof.dsubst_comp, dsub_wk1_shift]

private theorem ctx_wk1_dshift {d n : Nat} (Γ : Ctx d n) :
    Γ.dshift.dsubst DSub.wk1 = Γ.dshift.dshift := by
  simp only [Ctx.dshift, Ctx.dsubst_comp, dsub_wk1_shift]

private theorem ty_wk1_dshift {d n : Nat} (A : Ty d n) :
    A.dshift.dsubst DSub.wk1 = A.dshift.dshift := by
  simp only [Ty.dshift, Ty.dsubst_comp, dsub_wk1_shift]

private theorem tm_single_dshift_wk1 {d n : Nat} (t : Tm (d + 1) n) (r : Dim d) :
    (t.dsubst DSub.wk1).dsubst1 r.dshift = (t.dsubst1 r).dshift := by
  simp only [Tm.dsubst1, Tm.dshift, Tm.dsubst_comp, DSub.single_dshift_wk1]

private theorem tm_single_var0_wk1 {d n : Nat} (t : Tm (d + 1) n) :
    (t.dsubst DSub.wk1).dsubst1 (.var 0) = t := by
  simp only [Tm.dsubst1, Tm.dsubst_comp, DSub.single_var0_wk1, Tm.dsubst_id]

private theorem ty_single_dshift_wk1 {d n : Nat} (A : Ty (d + 1) n) (r : Dim d) :
    (A.dsubst DSub.wk1).dsubst1 r.dshift = (A.dsubst1 r).dshift := by
  simp only [Ty.dsubst1, Ty.dshift, Ty.dsubst_comp, DSub.single_dshift_wk1]

private theorem ty_single_var0_wk1 {d n : Nat} (A : Ty (d + 1) n) :
    (A.dsubst DSub.wk1).dsubst1 (.var 0) = A := by
  simp only [Ty.dsubst1, Ty.dsubst_comp, DSub.single_var0_wk1, Ty.dsubst_id]

private theorem fhcomFill_hasType {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {r : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hd : A.isDiscreteHead = true) (hA : TyWf S Φ Γ A)
    (ht : HasType S (φ.dshift :: Φ.dshift) Γ.dshift t A.dshift)
    (hb : HasType S Φ Γ b A)
    (hcap : TmEq S (φ :: Φ) Γ (t.dsubst1 r) b A) :
    HasType S Φ.dshift Γ.dshift (fhcomFill A r φ t b) A.dshift := by
  have hd' : A.dshift.isDiscreteHead = true := by rw [Ty.isDiscreteHead_dsubst]; exact hd
  have ht' := ht.dsubst DSub.wk1
  rw [faceCtx_wk1_dshift_cons, ctx_wk1_dshift, ty_wk1_dshift] at ht'
  have hcap' := hcap.dshift
  rw [← tm_single_dshift_wk1] at hcap'
  exact .fhcom hd' hA.dshift ht' hb.dshift hcap'

private theorem fhcomFill_face_eq {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {r : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hd : A.isDiscreteHead = true) (hA : TyWf S Φ Γ A)
    (ht : HasType S (φ.dshift :: Φ.dshift) Γ.dshift t A.dshift)
    (hb : HasType S Φ Γ b A)
    (hcap : TmEq S (φ :: Φ) Γ (t.dsubst1 r) b A) :
    TmEq S (φ.dshift :: Φ.dshift) Γ.dshift (fhcomFill A r φ t b) t A.dshift := by
  have hd' : A.dshift.isDiscreteHead = true := by rw [Ty.isDiscreteHead_dsubst]; exact hd
  have ht' := ht.dsubst DSub.wk1
  rw [faceCtx_wk1_dshift_cons, ctx_wk1_dshift, ty_wk1_dshift] at ht'
  have hcap' := hcap.dshift
  rw [← tm_single_dshift_wk1] at hcap'
  have h := TmEq.fhcom_face (r' := .var 0) hd' (.head Φ.dshift φ.dshift) (hA.dshift.faceCons φ.dshift)
    (ht'.faceCut (FaceEntails.tail _ _).lift.cons) (hb.dshift.faceCons φ.dshift)
    (hcap'.faceCut (FaceEntails.tail _ _).cons)
  rw [tm_single_var0_wk1] at h
  exact h

private theorem emptyRec_fhcom_hasType {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {C : Ty d (n + 1)} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hC : TyWf S Φ (.snoc Γ .empty) C)
    (ht : HasType S (φ.dshift :: Φ.dshift) Γ.dshift t .empty)
    (hb : HasType S Φ Γ b .empty)
    (hcap : TmEq S (φ :: Φ) Γ (t.dsubst1 r) b .empty) :
    HasType S Φ Γ
      (.com (C.dshift.tsubst1 (fhcomFill .empty r φ t b)) r r' φ
        (.emptyRec C.dshift t) (.emptyRec C b))
      (C.tsubst1 (.fhcom .empty r r' φ t b)) := by
  have hΓ := hb.ctxWf
  have hfill := fhcomFill_hasType (A := .empty) rfl (.empty hΓ) ht hb hcap
  have hCfill : TyWf S Φ.dshift Γ.dshift (C.dshift.tsubst1 (fhcomFill .empty r φ t b)) :=
    hC.dshift.tsubst1 hΓ.dshift hfill
  have hfillEq := fhcomFill_face_eq (A := .empty) rfl (.empty hΓ) ht hb hcap
  have hTubeTy : TyEq S (φ.dshift :: Φ.dshift) Γ.dshift (C.dshift.tsubst1 t)
      (C.dshift.tsubst1 (fhcomFill .empty r φ t b)) :=
    TyEq.tsubst1_cong (hΓ.dshift.faceCons _) (hC.dshift.faceCons _) ht hfillEq.sym
  have hTube : HasType S (φ.dshift :: Φ.dshift) Γ.dshift (.emptyRec C.dshift t)
      (C.dshift.tsubst1 (fhcomFill .empty r φ t b)) :=
    .conv (.emptyRec (hC.dshift.faceCons _) ht) hTubeTy
  have hCapEq : TmEq S Φ Γ (.fhcom .empty r r φ t b) b .empty :=
    .fhcom_refl rfl (.refl r) (.empty hΓ) ht hb hcap
  have hCapTy : TyEq S Φ Γ (C.tsubst1 b) ((C.dshift.tsubst1 (fhcomFill .empty r φ t b)).dsubst1 r) := by
    rw [ty_tsubst1_dsubst1, Ty.dsubst1_dshift, fhcomFill_dsubst1]
    exact TyEq.tsubst1_cong hΓ hC hb hCapEq.sym
  have hCap : HasType S Φ Γ (.emptyRec C b) ((C.dshift.tsubst1 (fhcomFill .empty r φ t b)).dsubst1 r) :=
    .conv (.emptyRec hC hb) hCapTy
  have hCompat : TmEq S (φ :: Φ) Γ ((Tm.emptyRec C.dshift t).dsubst1 r) (.emptyRec C b)
      ((C.dshift.tsubst1 (fhcomFill .empty r φ t b)).dsubst1 r) := by
    simp only [Tm.dsubst1, Tm.dsubst, Ty.dsubst1_dshift]
    have heq : TmEq S (φ :: Φ) Γ (.emptyRec C (t.dsubst1 r)) (.emptyRec C b) (C.tsubst1 (t.dsubst1 r)) :=
      .emptyRec_cong (.refl (hC.faceCons _)) hcap
    have hty1 : TyEq S (φ :: Φ) Γ (C.tsubst1 (t.dsubst1 r)) (C.tsubst1 b) :=
      TyEq.tsubst1_cong (hΓ.faceCons _) (hC.faceCons _) (ht.dsubst1_face r) hcap
    exact .conv heq (.trans hty1 (hCapTy.faceCons _))
  have hres := HasType.com (r' := r') hCfill hTube hCap hCompat
  rw [ty_tsubst1_dsubst1, Ty.dsubst1_dshift, fhcomFill_dsubst1] at hres
  exact hres

private theorem boolRec_fhcom_hasType {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {C : Ty d (n + 1)} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b u0 u1 : Tm d n}
    (hC : TyWf S Φ (.snoc Γ .bool) C)
    (ht : HasType S (φ.dshift :: Φ.dshift) Γ.dshift t .bool)
    (hb : HasType S Φ Γ b .bool)
    (hcap : TmEq S (φ :: Φ) Γ (t.dsubst1 r) b .bool)
    (h0 : HasType S Φ Γ u0 (C.tsubst1 .true))
    (h1 : HasType S Φ Γ u1 (C.tsubst1 .false)) :
    HasType S Φ Γ
      (.com (C.dshift.tsubst1 (fhcomFill .bool r φ t b)) r r' φ
        (.boolRec C.dshift t u0.dshift u1.dshift) (.boolRec C b u0 u1))
      (C.tsubst1 (.fhcom .bool r r' φ t b)) := by
  have hΓ := hb.ctxWf
  have hfill := fhcomFill_hasType (A := .bool) rfl (.bool hΓ) ht hb hcap
  have hCfill : TyWf S Φ.dshift Γ.dshift (C.dshift.tsubst1 (fhcomFill .bool r φ t b)) :=
    hC.dshift.tsubst1 hΓ.dshift hfill
  have hfillEq := fhcomFill_face_eq (A := .bool) rfl (.bool hΓ) ht hb hcap
  have hTubeTy : TyEq S (φ.dshift :: Φ.dshift) Γ.dshift (C.dshift.tsubst1 t)
      (C.dshift.tsubst1 (fhcomFill .bool r φ t b)) :=
    TyEq.tsubst1_cong (hΓ.dshift.faceCons _) (hC.dshift.faceCons _) ht hfillEq.sym
  have h0s : HasType S (φ.dshift :: Φ.dshift) Γ.dshift u0.dshift (C.dshift.tsubst1 .true) := by
    have h := h0.dshift.faceCons φ.dshift; rw [Ty.dshift, Ty.tsubst1_dsubst] at h; exact h
  have h1s : HasType S (φ.dshift :: Φ.dshift) Γ.dshift u1.dshift (C.dshift.tsubst1 .false) := by
    have h := h1.dshift.faceCons φ.dshift; rw [Ty.dshift, Ty.tsubst1_dsubst] at h; exact h
  have hTube : HasType S (φ.dshift :: Φ.dshift) Γ.dshift (.boolRec C.dshift t u0.dshift u1.dshift)
      (C.dshift.tsubst1 (fhcomFill .bool r φ t b)) :=
    .conv (.boolRec (hC.dshift.faceCons _) ht h0s h1s) hTubeTy
  have hCapEq : TmEq S Φ Γ (.fhcom .bool r r φ t b) b .bool :=
    .fhcom_refl rfl (.refl r) (.bool hΓ) ht hb hcap
  have hCapTy : TyEq S Φ Γ (C.tsubst1 b) ((C.dshift.tsubst1 (fhcomFill .bool r φ t b)).dsubst1 r) := by
    rw [ty_tsubst1_dsubst1, Ty.dsubst1_dshift, fhcomFill_dsubst1]
    exact TyEq.tsubst1_cong hΓ hC hb hCapEq.sym
  have hCap : HasType S Φ Γ (.boolRec C b u0 u1) ((C.dshift.tsubst1 (fhcomFill .bool r φ t b)).dsubst1 r) :=
    .conv (.boolRec hC hb h0 h1) hCapTy
  have hCompat : TmEq S (φ :: Φ) Γ ((Tm.boolRec C.dshift t u0.dshift u1.dshift).dsubst1 r)
      (.boolRec C b u0 u1) ((C.dshift.tsubst1 (fhcomFill .bool r φ t b)).dsubst1 r) := by
    simp only [Tm.dsubst1, Tm.dsubst, Ty.dsubst1_dshift, Tm.dsubst1_dshift]
    have heq : TmEq S (φ :: Φ) Γ (.boolRec C (t.dsubst1 r) u0 u1) (.boolRec C b u0 u1) (C.tsubst1 (t.dsubst1 r)) :=
      .boolRec_cong (.refl (hC.faceCons _)) hcap (.refl (h0.faceCons _)) (.refl (h1.faceCons _))
    have hty1 : TyEq S (φ :: Φ) Γ (C.tsubst1 (t.dsubst1 r)) (C.tsubst1 b) :=
      TyEq.tsubst1_cong (hΓ.faceCons _) (hC.faceCons _) (ht.dsubst1_face r) hcap
    exact .conv heq (.trans hty1 (hCapTy.faceCons _))
  have hres := HasType.com (r' := r') hCfill hTube hCap hCompat
  rw [ty_tsubst1_dsubst1, Ty.dsubst1_dshift, fhcomFill_dsubst1] at hres
  exact hres

private theorem natRec_fhcom_hasType {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {C : Ty d (n + 1)} {z : Tm d n} {s : Tm d (n + 2)}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hC : TyWf S Φ (.snoc Γ .nat) C)
    (hz : HasType S Φ Γ z (C.tsubst1 .zero))
    (hs : HasType S Φ (.snoc (.snoc Γ .nat) C) s (C.tsubst TSub.natStep))
    (ht : HasType S (φ.dshift :: Φ.dshift) Γ.dshift t .nat)
    (hb : HasType S Φ Γ b .nat)
    (hcap : TmEq S (φ :: Φ) Γ (t.dsubst1 r) b .nat) :
    HasType S Φ Γ
      (.com (C.dshift.tsubst1 (fhcomFill .nat r φ t b)) r r' φ
        (.natRec C.dshift z.dshift s.dshift t) (.natRec C z s b))
      (C.tsubst1 (.fhcom .nat r r' φ t b)) := by
  have hΓ := hb.ctxWf
  have hfill := fhcomFill_hasType (A := .nat) rfl (.nat hΓ) ht hb hcap
  have hCfill : TyWf S Φ.dshift Γ.dshift (C.dshift.tsubst1 (fhcomFill .nat r φ t b)) :=
    hC.dshift.tsubst1 hΓ.dshift hfill
  have hfillEq := fhcomFill_face_eq (A := .nat) rfl (.nat hΓ) ht hb hcap
  have hTubeTy : TyEq S (φ.dshift :: Φ.dshift) Γ.dshift (C.dshift.tsubst1 t)
      (C.dshift.tsubst1 (fhcomFill .nat r φ t b)) :=
    TyEq.tsubst1_cong (hΓ.dshift.faceCons _) (hC.dshift.faceCons _) ht hfillEq.sym
  have hzs : HasType S (φ.dshift :: Φ.dshift) Γ.dshift z.dshift (C.dshift.tsubst1 .zero) := by
    have h := hz.dshift.faceCons φ.dshift; rw [Ty.dshift, Ty.tsubst1_dsubst] at h; exact h
  have hss : HasType S (φ.dshift :: Φ.dshift) (.snoc (.snoc Γ.dshift .nat) C.dshift) s.dshift
      (C.dshift.tsubst TSub.natStep) := by
    have h := hs.dshift.faceCons φ.dshift; rw [Ty.dshift, Ty.natStep_dsubst] at h; exact h
  have hTube : HasType S (φ.dshift :: Φ.dshift) Γ.dshift (.natRec C.dshift z.dshift s.dshift t)
      (C.dshift.tsubst1 (fhcomFill .nat r φ t b)) :=
    .conv (.natRec (hC.dshift.faceCons _) hzs hss ht) hTubeTy
  have hCapEq : TmEq S Φ Γ (.fhcom .nat r r φ t b) b .nat :=
    .fhcom_refl rfl (.refl r) (.nat hΓ) ht hb hcap
  have hCapTy : TyEq S Φ Γ (C.tsubst1 b) ((C.dshift.tsubst1 (fhcomFill .nat r φ t b)).dsubst1 r) := by
    rw [ty_tsubst1_dsubst1, Ty.dsubst1_dshift, fhcomFill_dsubst1]
    exact TyEq.tsubst1_cong hΓ hC hb hCapEq.sym
  have hCap : HasType S Φ Γ (.natRec C z s b) ((C.dshift.tsubst1 (fhcomFill .nat r φ t b)).dsubst1 r) :=
    .conv (.natRec hC hz hs hb) hCapTy
  have hCompat : TmEq S (φ :: Φ) Γ ((Tm.natRec C.dshift z.dshift s.dshift t).dsubst1 r)
      (.natRec C z s b) ((C.dshift.tsubst1 (fhcomFill .nat r φ t b)).dsubst1 r) := by
    simp only [Tm.dsubst1, Tm.dsubst, Ty.dsubst1_dshift, Tm.dsubst1_dshift]
    have heq : TmEq S (φ :: Φ) Γ (.natRec C z s (t.dsubst1 r)) (.natRec C z s b) (C.tsubst1 (t.dsubst1 r)) :=
      .natRec_cong (hC.faceCons _) (.refl (hC.faceCons _)) (.refl (hz.faceCons _)) (.refl (hs.faceCons _)) hcap
    have hty1 : TyEq S (φ :: Φ) Γ (C.tsubst1 (t.dsubst1 r)) (C.tsubst1 b) :=
      TyEq.tsubst1_cong (hΓ.faceCons _) (hC.faceCons _) (ht.dsubst1_face r) hcap
    exact .conv heq (.trans hty1 (hCapTy.faceCons _))
  have hres := HasType.com (r' := r') hCfill hTube hCap hCompat
  rw [ty_tsubst1_dsubst1, Ty.dsubst1_dshift, fhcomFill_dsubst1] at hres
  exact hres

private theorem sumRec_fhcom_hasType {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B : Ty d n} {C : Ty d (n + 1)} {u v : Tm d (n + 1)}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hA : TyWf S Φ Γ A) (hB : TyWf S Φ Γ B) (hC : TyWf S Φ (.snoc Γ (.sum A B)) C)
    (hu : HasType S Φ (.snoc Γ A) u (C.tsubst TSub.inlSub))
    (hv : HasType S Φ (.snoc Γ B) v (C.tsubst TSub.inrSub))
    (ht : HasType S (φ.dshift :: Φ.dshift) Γ.dshift t (Ty.sum A B).dshift)
    (hb : HasType S Φ Γ b (.sum A B))
    (hcap : TmEq S (φ :: Φ) Γ (t.dsubst1 r) b (.sum A B)) :
    HasType S Φ Γ
      (.com (C.dshift.tsubst1 (fhcomFill (.sum A B) r φ t b)) r r' φ
        (.sumRec C.dshift u.dshift v.dshift t) (.sumRec C u v b))
      (C.tsubst1 (.fhcom (.sum A B) r r' φ t b)) := by
  have hΓ := hA.ctxWf
  have hfill := fhcomFill_hasType (A := .sum A B) rfl (.sum hA hB) ht hb hcap
  have hCfill : TyWf S Φ.dshift Γ.dshift (C.dshift.tsubst1 (fhcomFill (.sum A B) r φ t b)) :=
    hC.dshift.tsubst1 hΓ.dshift hfill
  have hfillEq := fhcomFill_face_eq (A := .sum A B) rfl (.sum hA hB) ht hb hcap
  have hTubeTy : TyEq S (φ.dshift :: Φ.dshift) Γ.dshift (C.dshift.tsubst1 t)
      (C.dshift.tsubst1 (fhcomFill (.sum A B) r φ t b)) :=
    TyEq.tsubst1_cong (hΓ.dshift.faceCons _) (hC.dshift.faceCons _) ht hfillEq.sym
  have hus : HasType S (φ.dshift :: Φ.dshift) (.snoc Γ.dshift A.dshift) u.dshift (C.dshift.tsubst TSub.inlSub) := by
    have h := hu.dshift.faceCons φ.dshift; rw [Ty.dshift, Ty.inlSub_dsubst] at h; exact h
  have hvs : HasType S (φ.dshift :: Φ.dshift) (.snoc Γ.dshift B.dshift) v.dshift (C.dshift.tsubst TSub.inrSub) := by
    have h := hv.dshift.faceCons φ.dshift; rw [Ty.dshift, Ty.inrSub_dsubst] at h; exact h
  have hTube : HasType S (φ.dshift :: Φ.dshift) Γ.dshift (.sumRec C.dshift u.dshift v.dshift t)
      (C.dshift.tsubst1 (fhcomFill (.sum A B) r φ t b)) :=
    .conv (.sumRec (hA.dshift.faceCons _) (hB.dshift.faceCons _) (hC.dshift.faceCons _) hus hvs ht) hTubeTy
  have hCapEq : TmEq S Φ Γ (.fhcom (.sum A B) r r φ t b) b (.sum A B) :=
    .fhcom_refl rfl (.refl r) (.sum hA hB) ht hb hcap
  have hCapTy : TyEq S Φ Γ (C.tsubst1 b) ((C.dshift.tsubst1 (fhcomFill (.sum A B) r φ t b)).dsubst1 r) := by
    rw [ty_tsubst1_dsubst1, Ty.dsubst1_dshift, fhcomFill_dsubst1]
    exact TyEq.tsubst1_cong hΓ hC hb hCapEq.sym
  have hCap : HasType S Φ Γ (.sumRec C u v b) ((C.dshift.tsubst1 (fhcomFill (.sum A B) r φ t b)).dsubst1 r) :=
    .conv (.sumRec hA hB hC hu hv hb) hCapTy
  have hCompat : TmEq S (φ :: Φ) Γ ((Tm.sumRec C.dshift u.dshift v.dshift t).dsubst1 r)
      (.sumRec C u v b) ((C.dshift.tsubst1 (fhcomFill (.sum A B) r φ t b)).dsubst1 r) := by
    simp only [Tm.dsubst1, Tm.dsubst, Ty.dsubst1_dshift, Tm.dsubst1_dshift]
    have heq : TmEq S (φ :: Φ) Γ (.sumRec C u v (t.dsubst1 r)) (.sumRec C u v b) (C.tsubst1 (t.dsubst1 r)) :=
      .sumRec_cong (hA.faceCons _) (hB.faceCons _) (.refl (hC.faceCons _))
        (.refl (hu.faceCons _)) (.refl (hv.faceCons _)) hcap
    have htr := ht.dsubst1_face r; rw [Ty.dsubst1_dshift] at htr
    have hty1 : TyEq S (φ :: Φ) Γ (C.tsubst1 (t.dsubst1 r)) (C.tsubst1 b) :=
      TyEq.tsubst1_cong (hΓ.faceCons _) (hC.faceCons _) htr hcap
    exact .conv heq (.trans hty1 (hCapTy.faceCons _))
  have hres := HasType.com (r' := r') hCfill hTube hCap hCompat
  rw [ty_tsubst1_dsubst1, Ty.dsubst1_dshift, fhcomFill_dsubst1] at hres
  exact hres

private theorem TyWf.dsubst1_snoc {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {B : Ty (d + 1) (n + 1)} (hB : TyWf S Φ.dshift (.snoc Γ.dshift A) B)
    (r : Dim d) : TyWf S Φ (.snoc Γ (A.dsubst1 r)) (B.dsubst1 r) := by
  have h := hB.dsubst (DSub.single r)
  rw [faceCtx_dsubst1_dshift] at h
  simp only [Ctx.dsubst, Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id] at h
  exact h

private theorem comPiReduct_hasType {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {B : Ty (d + 1) (n + 1)}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hA : TyWf S Φ.dshift Γ.dshift A)
    (hB : TyWf S Φ.dshift (.snoc Γ.dshift A) B)
    (ht : HasType S (φ.dshift :: Φ.dshift) Γ.dshift t (.pi A B))
    (hb : HasType S Φ Γ b (.pi (A.dsubst1 r) (B.dsubst1 r)))
    (hcap : TmEq S (φ :: Φ) Γ (t.dsubst1 r) b (.pi (A.dsubst1 r) (B.dsubst1 r))) :
    HasType S Φ Γ (comPiReduct A B r r' φ t b) (.pi (A.dsubst1 r') (B.dsubst1 r')) := by
  have hΓ := hb.ctxWf
  have hAr' : TyWf S Φ Γ (A.dsubst1 r') := hA.dsubst1 r'
  let Γ' : Ctx d (n + 1) := .snoc Γ (A.dsubst1 r')
  have hΓ' : CtxWf S Φ Γ' := .snoc hΓ hAr'
  -- Build `back` in `Φ.dshift ∣ Γ'.dshift`
  let back : Tm (d + 1) (n + 1) := Tm.coe (A.tshift.dsubst DSub.wk1) r'.dshift (.var 0) (.var 0)
  let backAtR : Tm d (n + 1) := Tm.coe A.tshift r' r (.var 0)
  have hAwk1 : TyWf S Φ.dshift.dshift Γ'.dshift.dshift (A.tshift.dsubst DSub.wk1) := by
    have h1 := hA.dsubst DSub.wk1
    rw [faceCtx_wk1_dshift, ctx_wk1_dshift] at h1
    have h2 := TyWf.tshift hΓ.dshift.dshift hAr'.dshift.dshift h1
    rw [Ty.tshift, ← Ty.dsubst_tren_comm] at h2
    exact h2
  have hv0 : HasType S Φ.dshift Γ'.dshift (.var 0)
      ((A.tshift.dsubst DSub.wk1).dsubst1 r'.dshift) := by
    rw [ty_single_dshift_wk1, ty_tshift_dsubst1]
    have hv := HasType.var hΓ'.dshift 0
    simp only [Γ', Ctx.dshift, Ctx.dsubst, Ctx.lookup_zero, Ty.tshift, ← Ty.dsubst_tren_comm] at hv ⊢
    exact hv
  have hbotTube : HasType S ((Cof.cbot).dshift :: Φ.dshift.dshift)
      Γ'.dshift.dshift .abort (A.tshift.dsubst DSub.wk1) :=
    .abort (.head _ _) (hAwk1.faceCons _)
  have hbotCompat : TmEq S (Cof.cbot :: Φ.dshift) Γ'.dshift
      (Tm.abort.dsubst1 r'.dshift) (.var 0) ((A.tshift.dsubst DSub.wk1).dsubst1 r'.dshift) :=
    .absurd (.head _ _) (.abort (.head _ _) (hAwk1.dsubst1 r'.dshift |>.faceCons _)) (hv0.faceCons _)
  have hback : HasType S Φ.dshift Γ'.dshift back A.tshift := by
    have h := HasType.com (r' := .var 0) hAwk1 hbotTube hv0 hbotCompat
    rw [ty_single_var0_wk1] at h
    exact h
  have hback_dsubst1 : ∀ s : Dim d, back.dsubst1 s = Tm.coe A.tshift r' s (.var 0) := fun s => by
    simp only [back, Tm.coe, Tm.dsubst1, Tm.dsubst, Cof.dsubst, Dim.subst_zero, Dim.subst_one,
      Dim.subst_var, Dim.dsubst1_dshift, Ty.dsubst_comp, DSub.lift_single_wk1, Ty.dsubst_id]
    rfl
  have hsub : SubValid S Φ.dshift Γ'.dshift (.snoc Γ.dshift A) (TSub.replace0 back) := by
    intro x
    refine Fin.cases ?_ (fun j => ?_) x
    · change HasType S Φ.dshift _ back (A.tshift.tsubst (TSub.replace0 back))
      have hrep : A.tshift.tsubst (TSub.replace0 back) = A.tshift := by
        rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift A
      rw [hrep]; exact hback
    · change HasType S Φ.dshift _ (.var j.succ) ((Γ.dshift.lookup j).tshift.tsubst (TSub.replace0 back))
      have hrep : (Γ.dshift.lookup j).tshift.tsubst (TSub.replace0 back) = (Γ.dshift.lookup j).tshift := by
        rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift _
      rw [hrep]
      exact .var hΓ'.dshift j.succ
  have hB' : TyWf S Φ.dshift Γ'.dshift (B.tsubst (TSub.replace0 back)) :=
    hB.tsubst hΓ'.dshift hsub
  have hB'_app : ∀ {k : Nat} {A0 : Ty k n} {B0 : Ty k (n + 1)} (u : Tm k (n + 1)),
      (B0.tren (TRen.lift TRen.shift)).tsubst1 u = B0.tsubst (TSub.replace0 u) := fun u => by
    rw [Ty.tsubst1, Ty.tsubst_tren]
    congr 1; funext x; refine Fin.cases rfl (fun _ => rfl) x
  have hTube : HasType S (φ.dshift :: Φ.dshift) Γ'.dshift
      (.app t.tshift back) (B.tsubst (TSub.replace0 back)) := by
    have ht' := HasType.tshift (hΓ.dshift.faceCons _) (hAr'.dshift.faceCons _) ht
    have happ := HasType.app ht' (hback.faceCons _)
    rw [hB'_app (A0 := A) (B0 := B) back] at happ
    exact happ
  have hbackAtR : HasType S Φ Γ' backAtR (A.dsubst1 r).tshift := by
    have h := hback.dsubst1 r
    rw [hback_dsubst1 r, ty_tshift_dsubst1] at h
    exact h
  have hCap : HasType S Φ Γ' (.app b.tshift backAtR)
      ((B.tsubst (TSub.replace0 back)).dsubst1 r) := by
    have hb' := HasType.tshift hΓ hAr' hb
    have happ := HasType.app hb' hbackAtR
    rw [hB'_app (A0 := A.dsubst1 r) (B0 := B.dsubst1 r) backAtR] at happ
    rw [ty_replace0_dsubst1, hback_dsubst1 r]
    exact happ
  have hCompat : TmEq S (φ :: Φ) Γ'
      ((Tm.app t.tshift back).dsubst1 r) (.app b.tshift backAtR)
      ((B.tsubst (TSub.replace0 back)).dsubst1 r) := by
    have hcap' := TmEq.tshift (hΓ.faceCons _) (hAr'.faceCons _) hcap
    have happ := TmEq.app_cong hcap' (.refl (hbackAtR.faceCons _))
    rw [hB'_app (A0 := A.dsubst1 r) (B0 := B.dsubst1 r) backAtR] at happ
    rw [ty_replace0_dsubst1, hback_dsubst1 r]
    have hlhs : (Tm.app t.tshift back).dsubst1 r = .app (t.dsubst1 r).tshift backAtR := by
      simp only [Tm.dsubst1, Tm.dsubst, Tm.tshift, ← Tm.dsubst_tren_comm]
      congr 1; exact hback_dsubst1 r
    rw [hlhs]
    exact happ
  have hCom := HasType.com (r' := r') hB' hTube hCap hCompat
  -- Convert `(B.tsubst (TSub.replace0 back)).dsubst1 r'` to `B.dsubst1 r'` via `back[r'] ≡ var 0`
  have hbackRefl : TmEq S Φ Γ' (back.dsubst1 r') (.var 0) (A.dsubst1 r').tshift := by
    rw [hback_dsubst1 r']
    have hAsh : TyWf S Φ.dshift Γ'.dshift A.tshift :=
      TyWf.tshift hΓ.dshift hAr'.dshift hA
    have hv0' : HasType S Φ Γ' (.var 0) (A.tshift.dsubst1 r') := by
      rw [ty_tshift_dsubst1]; exact .var hΓ' 0
    have hbotT : HasType S ((Cof.cbot).dshift :: Φ.dshift) Γ'.dshift .abort A.tshift :=
      .abort (.head _ _) (hAsh.faceCons _)
    have hbotC : TmEq S (Cof.cbot :: Φ) Γ' (Tm.abort.dsubst1 r') (.var 0) (A.tshift.dsubst1 r') :=
      .absurd (.head _ _) (.abort (.head _ _) ((hAsh.dsubst1 r').faceCons _)) (hv0'.faceCons _)
    have h := TmEq.com_refl (.refl r') hAsh hbotT hv0' hbotC
    rw [ty_tshift_dsubst1] at h
    exact h
  have hSubValidBack : SubValid S Φ Γ' Γ' (TSub.replace0 (back.dsubst1 r')) := by
    intro x
    refine Fin.cases ?_ (fun j => ?_) x
    · change HasType S Φ _ (back.dsubst1 r') ((A.dsubst1 r').tshift.tsubst (TSub.replace0 (back.dsubst1 r')))
      have hrep : (A.dsubst1 r').tshift.tsubst (TSub.replace0 (back.dsubst1 r')) = (A.dsubst1 r').tshift := by
        rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift _
      rw [hrep]
      have h := hback.dsubst1 r'; rw [ty_tshift_dsubst1] at h; exact h
    · change HasType S Φ _ (.var j.succ) ((Γ.lookup j).tshift.tsubst (TSub.replace0 (back.dsubst1 r')))
      have hrep : (Γ.lookup j).tshift.tsubst (TSub.replace0 (back.dsubst1 r')) = (Γ.lookup j).tshift := by
        rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift _
      rw [hrep]; exact .var hΓ' j.succ
  have hSubEqBack : SubEq S Φ Γ' Γ' (TSub.replace0 (back.dsubst1 r')) TSub.id := by
    intro x
    refine Fin.cases ?_ (fun j => ?_) x
    · change TmEq S Φ _ (back.dsubst1 r') (.var 0) ((A.dsubst1 r').tshift.tsubst (TSub.replace0 (back.dsubst1 r')))
      have hrep : (A.dsubst1 r').tshift.tsubst (TSub.replace0 (back.dsubst1 r')) = (A.dsubst1 r').tshift := by
        rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift _
      rw [hrep]; exact hbackRefl
    · change TmEq S Φ _ (.var j.succ) (.var j.succ) ((Γ.lookup j).tshift.tsubst (TSub.replace0 (back.dsubst1 r')))
      have hrep : (Γ.lookup j).tshift.tsubst (TSub.replace0 (back.dsubst1 r')) = (Γ.lookup j).tshift := by
        rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift _
      rw [hrep]; exact .refl (.var hΓ' j.succ)
  have hB'eq : TyEq S Φ Γ' ((B.tsubst (TSub.replace0 back)).dsubst1 r') (B.dsubst1 r') := by
    have hBr' : TyWf S Φ Γ' (B.dsubst1 r') := hB.dsubst1_snoc r'
    have h := hBr'.tsubst_cong hΓ' hSubValidBack hSubEqBack
    rw [Ty.tsubst_id] at h
    rw [Ty.dsubst1, Ty.tsubst_dsubst_comm, TSub.replace0_dsubst]
    exact h
  exact .lam hAr' (.conv hCom hB'eq)

private theorem comSigmaReduct_hasType {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {B : Ty (d + 1) (n + 1)}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hA : TyWf S Φ.dshift Γ.dshift A)
    (hB : TyWf S Φ.dshift (.snoc Γ.dshift A) B)
    (ht : HasType S (φ.dshift :: Φ.dshift) Γ.dshift t (.sigma A B))
    (hb : HasType S Φ Γ b (.sigma (A.dsubst1 r) (B.dsubst1 r)))
    (hcap : TmEq S (φ :: Φ) Γ (t.dsubst1 r) b (.sigma (A.dsubst1 r) (B.dsubst1 r))) :
    HasType S Φ Γ (comSigmaReduct A B r r' φ t b) (.sigma (A.dsubst1 r') (B.dsubst1 r')) := by
  have hΓ := hb.ctxWf
  let fstFill : Tm (d + 1) n :=
    .com (A.dsubst DSub.wk1) r.dshift (.var 0) φ.dshift (.fst (t.dsubst DSub.wk1)) (.fst b.dshift)
  have hAwk1 : TyWf S Φ.dshift.dshift Γ.dshift.dshift (A.dsubst DSub.wk1) := by
    have h := hA.dsubst DSub.wk1; rw [faceCtx_wk1_dshift, ctx_wk1_dshift] at h; exact h
  have htwk1 : HasType S (φ.dshift.dshift :: Φ.dshift.dshift) Γ.dshift.dshift (.fst (t.dsubst DSub.wk1))
      (A.dsubst DSub.wk1) := by
    have h := (HasType.fst ht).dsubst DSub.wk1
    rw [faceCtx_wk1_dshift_cons, ctx_wk1_dshift] at h; exact h
  have hbfst : HasType S Φ.dshift Γ.dshift (.fst b.dshift) ((A.dsubst DSub.wk1).dsubst1 r.dshift) := by
    rw [ty_single_dshift_wk1]; exact (HasType.fst hb).dshift
  have hcapfst : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift ((Tm.fst (t.dsubst DSub.wk1)).dsubst1 r.dshift)
      (.fst b.dshift) ((A.dsubst DSub.wk1).dsubst1 r.dshift) := by
    rw [ty_single_dshift_wk1]
    have h := (TmEq.fst_cong hcap).dshift
    simp only [Tm.dsubst1, Tm.dsubst, ← tm_single_dshift_wk1] at h ⊢
    exact h
  have hfstFill : HasType S Φ.dshift Γ.dshift fstFill A := by
    have h := HasType.com (r' := .var 0) hAwk1 htwk1 hbfst hcapfst
    rw [ty_single_var0_wk1] at h; exact h
  have hfstFill_dsubst1 : ∀ s : Dim d, fstFill.dsubst1 s = .com A r s φ (.fst t) (.fst b) := fun s => by
    simp only [fstFill, Tm.dsubst1, Tm.dsubst, Tm.dshift, Ty.dsubst_comp, Tm.dsubst_comp,
      DSub.lift_single_wk1, DSub.single_shift, Ty.dsubst_id, Tm.dsubst_id,
      Dim.dsubst1_dshift, Cof.dsubst1_dshift, Dim.subst_var, DSub.single]
    rfl
  have hp1 : HasType S Φ Γ (.com A r r' φ (.fst t) (.fst b)) (A.dsubst1 r') :=
    .com hA (.fst ht) (.fst hb) (.fst_cong hcap)
  have hBfill : TyWf S Φ.dshift Γ.dshift (B.tsubst1 fstFill) :=
    hB.tsubst1 hΓ.dshift hfstFill
  have hfstFace : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift fstFill (.fst t) A := by
    have h := TmEq.com_face (r' := .var 0) (.head Φ.dshift φ.dshift) (hAwk1.faceCut (FaceEntails.tail _ _).lift)
      (htwk1.faceCut (FaceEntails.tail _ _).lift.cons) (hbfst.faceCons _)
      (hcapfst.faceCut (FaceEntails.tail _ _).cons)
    rw [ty_single_var0_wk1] at h
    simp only [Tm.dsubst1, Tm.dsubst, tm_single_var0_wk1] at h
    exact h
  have hTubeTy : TyEq S (φ.dshift :: Φ.dshift) Γ.dshift (B.tsubst1 (.fst t)) (B.tsubst1 fstFill) :=
    TyEq.tsubst1_cong (hΓ.dshift.faceCons _) (hB.faceCons _) (.fst ht) hfstFace.sym
  have hTube : HasType S (φ.dshift :: Φ.dshift) Γ.dshift (.snd t) (B.tsubst1 fstFill) :=
    .conv (.snd ht) hTubeTy
  have hfstRefl : TmEq S Φ Γ (fstFill.dsubst1 r) (.fst b) (A.dsubst1 r) := by
    rw [hfstFill_dsubst1 r]
    exact .com_refl (.refl r) hA (.fst ht) (.fst hb) (.fst_cong hcap)
  have hBr : TyWf S Φ (.snoc Γ (A.dsubst1 r)) (B.dsubst1 r) := hB.dsubst1_snoc r
  have hBr' : TyWf S Φ (.snoc Γ (A.dsubst1 r')) (B.dsubst1 r') := hB.dsubst1_snoc r'
  have hCapTy : TyEq S Φ Γ ((B.dsubst1 r).tsubst1 (.fst b)) ((B.tsubst1 fstFill).dsubst1 r) := by
    rw [ty_tsubst1_dsubst1]
    exact TyEq.tsubst1_cong hΓ hBr (.fst hb) hfstRefl.sym
  have hCap : HasType S Φ Γ (.snd b) ((B.tsubst1 fstFill).dsubst1 r) :=
    .conv (.snd hb) hCapTy
  have hCompat : TmEq S (φ :: Φ) Γ ((Tm.snd t).dsubst1 r) (.snd b) ((B.tsubst1 fstFill).dsubst1 r) := by
    have heq : TmEq S (φ :: Φ) Γ (.snd (t.dsubst1 r)) (.snd b) ((B.dsubst1 r).tsubst1 (.fst (t.dsubst1 r))) :=
      .snd_cong hcap
    have hty1 : TyEq S (φ :: Φ) Γ ((B.dsubst1 r).tsubst1 (.fst (t.dsubst1 r))) ((B.dsubst1 r).tsubst1 (.fst b)) :=
      TyEq.tsubst1_cong (hΓ.faceCons _) (hBr.faceCons _) (.fst (ht.dsubst1_face r)) (.fst_cong hcap)
    exact .conv heq (.trans hty1 (hCapTy.faceCons _))
  have hp2 : HasType S Φ Γ (.com (B.tsubst1 fstFill) r r' φ (.snd t) (.snd b))
      ((B.dsubst1 r').tsubst1 (.com A r r' φ (.fst t) (.fst b))) := by
    have h := HasType.com (r' := r') hBfill hTube hCap hCompat
    rw [ty_tsubst1_dsubst1, hfstFill_dsubst1 r'] at h
    exact h
  exact .pair (hA.dsubst1 r') hBr' hp1 hp2

private theorem dsub_swap01_shift2 {d : Nat} :
    DSub.comp DSub.swap01 (DSub.comp DSub.shift (DSub.shift (d := d))) =
    DSub.comp DSub.shift DSub.shift := by
  funext i; rfl

private theorem dsub_single_var1_lift_wk1 {d : Nat} :
    DSub.comp (DSub.single (.var 1)) (DSub.lift (DSub.wk1 (d := d))) = DSub.swap01 := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  refine Fin.cases rfl (fun _ => rfl) j

private theorem dsub_single_rshift_swap01 {d : Nat} (r : Dim d) :
    DSub.comp (DSub.single r.dshift) DSub.swap01 =
    DSub.comp (DSub.single (.var 0)) (DSub.comp (DSub.lift DSub.shift) (DSub.lift (DSub.single r))) := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  refine Fin.cases ?_ (fun _ => rfl) j
  change r.dshift = ((r.dshift).subst (DSub.lift DSub.shift)).subst (DSub.single (.var 0))
  rw [Dim.subst_comp, Dim.subst_comp]
  have hc : DSub.comp (DSub.comp (DSub.single (.var 0)) (DSub.lift DSub.shift)) (DSub.shift (d := d)) = DSub.shift := by
    funext k; rfl
  rw [hc]

private theorem comPathPReduct_hasType {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 2) n} {a0 a1 : Tm (d + 1) n}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hA : TyWf S Φ.dshift.dshift Γ.dshift.dshift A)
    (ha0 : HasType S Φ.dshift Γ.dshift a0 (A.dsubst1 .zero))
    (ha1 : HasType S Φ.dshift Γ.dshift a1 (A.dsubst1 .one))
    (ht : HasType S (φ.dshift :: Φ.dshift) Γ.dshift t (.pathP A a0 a1))
    (hb : HasType S Φ Γ b ((Ty.pathP A a0 a1).dsubst1 r))
    (hcap : TmEq S (φ :: Φ) Γ (t.dsubst1 r) b ((Ty.pathP A a0 a1).dsubst1 r)) :
    HasType S Φ Γ (comPathPReduct A a0 a1 r r' φ t b) ((Ty.pathP A a0 a1).dsubst1 r') := by
  have hΦsw : Φ.dshift.dshift.dsubst DSub.swap01 = Φ.dshift.dshift := by
    rw [faceCtx_dshift_eq, faceCtx_dshift_eq, FaceCtx.dsubst_comp, FaceCtx.dsubst_comp, FaceCtx.dsubst_comp]
    congr 1
  have hΓsw : Γ.dshift.dshift.dsubst DSub.swap01 = Γ.dshift.dshift := by
    simp only [Ctx.dshift, Ctx.dsubst_comp, dsub_swap01_shift2]
  have hAsw : TyWf S Φ.dshift.dshift Γ.dshift.dshift (A.dsubst DSub.swap01) := by
    have h := hA.dsubst DSub.swap01; rw [hΦsw, hΓsw] at h; exact h
  -- Helper face abbreviations in scopes d + 1 and d + 2
  let ξ0 : Cof (d + 1) := .ceq (.var 0) .zero
  let ξ1 : Cof (d + 1) := .ceq (.var 0) .one
  let ξ01 : Cof (d + 1) := .cor ξ0 ξ1
  let ψ0 : Cof (d + 2) := ξ0.dshift
  let ψ1 : Cof (d + 2) := ξ1.dshift
  let ψ01 : Cof (d + 2) := ξ01.dshift
  let φ_ext : Cof (d + 1) := .cor φ.dshift ξ01
  -- Under `ψ0`, `(A.dsubst1 .zero).dsubst wk1 ≡ A.dsubst swap01`
  have hA0eq : TyEq S (ψ0 :: Φ.dshift.dshift) Γ.dshift.dshift
      ((A.dsubst1 .zero).dsubst DSub.wk1) (A.dsubst DSub.swap01) := by
    rw [Ty.dsubst1, Ty.dsubst_comp]
    have hΦ : FaceEntails (ψ0 :: Φ.dshift.dshift) (Φ.dshift.dshift.dsubst (DSub.comp DSub.wk1 (DSub.single .zero))) := by
      have heq : Φ.dshift.dshift.dsubst (DSub.comp DSub.wk1 (DSub.single .zero)) = Φ.dshift.dshift := by
        rw [faceCtx_dshift_eq, faceCtx_dshift_eq, FaceCtx.dsubst_comp, FaceCtx.dsubst_comp, FaceCtx.dsubst_comp]
        congr 1
      rw [heq]; exact FaceEntails.tail _ _
    have hσ : DSubEq (ψ0 :: Φ.dshift.dshift) (DSub.comp DSub.wk1 (DSub.single .zero)) DSub.swap01 := fun i =>
      Fin.cases (.symm (.head _ _)) (fun j => Fin.cases (.refl _) (fun _ => .refl _) j) i
    have h := hA.dsubst_cong hΦ hσ
    have hctx : Γ.dshift.dshift.dsubst (DSub.comp DSub.wk1 (DSub.single .zero)) = Γ.dshift.dshift := by
      have hc : DSub.comp (DSub.comp DSub.wk1 (DSub.single .zero)) (DSub.comp DSub.shift (DSub.shift (d := d))) =
          DSub.comp DSub.shift DSub.shift := by funext i; rfl
      simp only [Ctx.dshift, Ctx.dsubst_comp, hc]
    rw [hctx] at h; exact h
  have hA1eq : TyEq S (ψ1 :: Φ.dshift.dshift) Γ.dshift.dshift
      ((A.dsubst1 .one).dsubst DSub.wk1) (A.dsubst DSub.swap01) := by
    rw [Ty.dsubst1, Ty.dsubst_comp]
    have hΦ : FaceEntails (ψ1 :: Φ.dshift.dshift) (Φ.dshift.dshift.dsubst (DSub.comp DSub.wk1 (DSub.single .one))) := by
      have heq : Φ.dshift.dshift.dsubst (DSub.comp DSub.wk1 (DSub.single .one)) = Φ.dshift.dshift := by
        rw [faceCtx_dshift_eq, faceCtx_dshift_eq, FaceCtx.dsubst_comp, FaceCtx.dsubst_comp, FaceCtx.dsubst_comp]
        congr 1
      rw [heq]; exact FaceEntails.tail _ _
    have hσ : DSubEq (ψ1 :: Φ.dshift.dshift) (DSub.comp DSub.wk1 (DSub.single .one)) DSub.swap01 := fun i =>
      Fin.cases (.symm (.head _ _)) (fun j => Fin.cases (.refl _) (fun _ => .refl _) j) i
    have h := hA.dsubst_cong hΦ hσ
    have hctx : Γ.dshift.dshift.dsubst (DSub.comp DSub.wk1 (DSub.single .one)) = Γ.dshift.dshift := by
      have hc : DSub.comp (DSub.comp DSub.wk1 (DSub.single .one)) (DSub.comp DSub.shift (DSub.shift (d := d))) =
          DSub.comp DSub.shift DSub.shift := by funext i; rfl
      simp only [Ctx.dshift, Ctx.dsubst_comp, hc]
    rw [hctx] at h; exact h
  have ha0wk : HasType S (ψ0 :: Φ.dshift.dshift) Γ.dshift.dshift (a0.dsubst DSub.wk1) (A.dsubst DSub.swap01) := by
    have h := ha0.dsubst DSub.wk1; rw [faceCtx_wk1_dshift, ctx_wk1_dshift] at h
    exact .conv (h.faceCons _) hA0eq
  have ha1wk : HasType S (ψ1 :: Φ.dshift.dshift) Γ.dshift.dshift (a1.dsubst DSub.wk1) (A.dsubst DSub.swap01) := by
    have h := ha1.dsubst DSub.wk1; rw [faceCtx_wk1_dshift, ctx_wk1_dshift] at h
    exact .conv (h.faceCons _) hA1eq
  have hov01 : TmEq S (ψ0 :: ψ1 :: Φ.dshift.dshift) Γ.dshift.dshift
      (a0.dsubst DSub.wk1) (a1.dsubst DSub.wk1) (A.dsubst DSub.swap01) := by
    have hbot : CofEntails (ψ0 :: ψ1 :: Φ.dshift.dshift) .cbot :=
      CofEntails.trans (.symm (.head _ _)) (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))
    exact .absurd hbot (ha0wk.faceWeaken fun _ h => by cases h with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
      (ha1wk.faceCons _)
  let inner : Tm (d + 2) n := .split ψ0 (a0.dsubst DSub.wk1) ψ1 (a1.dsubst DSub.wk1)
  have hInner : HasType S (ψ01 :: Φ.dshift.dshift) Γ.dshift.dshift inner (A.dsubst DSub.swap01) :=
    .split (.head _ _) (hAsw.faceCons _)
      (ha0wk.faceWeaken fun _ h => by cases h with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
      (ha1wk.faceWeaken fun _ h => by cases h with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
      (hov01.faceWeaken fun _ h => by
        cases h with
        | head => exact .head _
        | tail _ h2 => cases h2 with | head => exact .tail _ (.head _) | tail _ ht => exact .tail _ (.tail _ (.tail _ ht)))
  have htWk : HasType S (φ.dshift.dshift :: Φ.dshift.dshift) Γ.dshift.dshift
      (t.dsubst DSub.wk1) ((Ty.pathP A a0 a1).dsubst DSub.wk1) := by
    have h := ht.dsubst DSub.wk1; rw [faceCtx_wk1_dshift_cons, ctx_wk1_dshift] at h; exact h
  have htPapp : HasType S (φ.dshift.dshift :: Φ.dshift.dshift) Γ.dshift.dshift
      (.papp (t.dsubst DSub.wk1) (.var 1)) (A.dsubst DSub.swap01) := by
    have h := HasType.papp htWk (.var 1)
    rw [Ty.dsubst1, Ty.dsubst_comp, dsub_single_var1_lift_wk1] at h
    exact h
  have hovOuter : TmEq S (φ.dshift.dshift :: ψ01 :: Φ.dshift.dshift) Γ.dshift.dshift
      (.papp (t.dsubst DSub.wk1) (.var 1)) inner (A.dsubst DSub.swap01) := by
    have h1 := htPapp.faceWeaken (Ψ := φ.dshift.dshift :: ψ01 :: Φ.dshift.dshift) (fun _ h => by
      cases h with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
    have h2 := hInner.faceCons φ.dshift.dshift
    refine .split (.hyp (List.mem_cons_of_mem _ List.mem_cons_self)) h1 h2 ?_ ?_
    · -- Under `ψ0`
      have hInner0 : TmEq S (ψ0 :: φ.dshift.dshift :: ψ01 :: Φ.dshift.dshift) Γ.dshift.dshift
          inner (a0.dsubst DSub.wk1) (A.dsubst DSub.swap01) :=
        .split_l (.head _ _) (hAsw.faceWeaken fun _ h => .tail _ (.tail _ (.tail _ h)))
          (ha0wk.faceWeaken fun _ h => by cases h with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ (.tail _ (.tail _ ht))))
          (ha1wk.faceWeaken fun _ h => by cases h with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ (.tail _ (.tail _ ht))))
          (hov01.faceWeaken fun _ h => by cases h with | head => exact .head _ | tail _ h2 => cases h2 with | head => exact .tail _ (.head _) | tail _ ht => exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ ht)))))
      have htWk' := htWk.faceWeaken (Ψ := ψ0 :: φ.dshift.dshift :: ψ01 :: Φ.dshift.dshift) (fun _ h => by
        cases h with | head => exact .tail _ (.head _) | tail _ ht => exact .tail _ (.tail _ (.tail _ ht)))
      have hp0 : TmEq S (ψ0 :: φ.dshift.dshift :: ψ01 :: Φ.dshift.dshift) Γ.dshift.dshift
          (.papp (t.dsubst DSub.wk1) (.var 1)) (.papp (t.dsubst DSub.wk1) .zero)
          ((A.dsubst (DSub.lift DSub.wk1)).dsubst1 (.var 1)) :=
        TmEq.papp_cong (.refl htWk') (.head _ _)
      have hz := TmEq.papp_zero htWk'
      have hty_eq : (A.dsubst (DSub.lift DSub.wk1)).dsubst1 (.var 1) = A.dsubst DSub.swap01 := by
        rw [Ty.dsubst1, Ty.dsubst_comp, dsub_single_var1_lift_wk1]
      have hty_z : (A.dsubst (DSub.lift DSub.wk1)).dsubst1 .zero = (A.dsubst1 .zero).dsubst DSub.wk1 := by
        rw [Ty.dsubst1_dsubst]; rfl
      rw [hty_eq] at hp0
      rw [hty_z] at hz
      have hA0eq' := hA0eq.faceWeaken (Ψ := ψ0 :: φ.dshift.dshift :: ψ01 :: Φ.dshift.dshift) (fun _ h => by
        cases h with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ (.tail _ ht)))
      have hpz : TmEq S (ψ0 :: φ.dshift.dshift :: ψ01 :: Φ.dshift.dshift) Γ.dshift.dshift
          (.papp (t.dsubst DSub.wk1) (.var 1)) (a0.dsubst DSub.wk1) (A.dsubst DSub.swap01) :=
        .trans hp0 (.conv hz hA0eq')
      exact .trans hpz hInner0.sym
    · -- Under `ψ1`
      have hInner1 : TmEq S (ψ1 :: φ.dshift.dshift :: ψ01 :: Φ.dshift.dshift) Γ.dshift.dshift
          inner (a1.dsubst DSub.wk1) (A.dsubst DSub.swap01) :=
        .split_r (.head _ _) (hAsw.faceWeaken fun _ h => .tail _ (.tail _ (.tail _ h)))
          (ha0wk.faceWeaken fun _ h => by cases h with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ (.tail _ (.tail _ ht))))
          (ha1wk.faceWeaken fun _ h => by cases h with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ (.tail _ (.tail _ ht))))
          (hov01.faceWeaken fun _ h => by cases h with | head => exact .head _ | tail _ h2 => cases h2 with | head => exact .tail _ (.head _) | tail _ ht => exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ ht)))))
      have htWk' := htWk.faceWeaken (Ψ := ψ1 :: φ.dshift.dshift :: ψ01 :: Φ.dshift.dshift) (fun _ h => by
        cases h with | head => exact .tail _ (.head _) | tail _ ht => exact .tail _ (.tail _ (.tail _ ht)))
      have hp1 : TmEq S (ψ1 :: φ.dshift.dshift :: ψ01 :: Φ.dshift.dshift) Γ.dshift.dshift
          (.papp (t.dsubst DSub.wk1) (.var 1)) (.papp (t.dsubst DSub.wk1) .one)
          ((A.dsubst (DSub.lift DSub.wk1)).dsubst1 (.var 1)) :=
        TmEq.papp_cong (.refl htWk') (.head _ _)
      have ho := TmEq.papp_one htWk'
      have hty_eq : (A.dsubst (DSub.lift DSub.wk1)).dsubst1 (.var 1) = A.dsubst DSub.swap01 := by
        rw [Ty.dsubst1, Ty.dsubst_comp, dsub_single_var1_lift_wk1]
      have hty_o : (A.dsubst (DSub.lift DSub.wk1)).dsubst1 .one = (A.dsubst1 .one).dsubst DSub.wk1 := by
        rw [Ty.dsubst1_dsubst]; rfl
      rw [hty_eq] at hp1
      rw [hty_o] at ho
      have hA1eq' := hA1eq.faceWeaken (Ψ := ψ1 :: φ.dshift.dshift :: ψ01 :: Φ.dshift.dshift) (fun _ h => by
        cases h with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ (.tail _ ht)))
      have hpo : TmEq S (ψ1 :: φ.dshift.dshift :: ψ01 :: Φ.dshift.dshift) Γ.dshift.dshift
          (.papp (t.dsubst DSub.wk1) (.var 1)) (a1.dsubst DSub.wk1) (A.dsubst DSub.swap01) :=
        .trans hp1 (.conv ho hA1eq')
      exact .trans hpo hInner1.sym
  let tube : Tm (d + 2) n := .split φ.dshift.dshift (.papp (t.dsubst DSub.wk1) (.var 1)) ψ01 inner
  have hTube : HasType S (φ_ext.dshift :: Φ.dshift.dshift) Γ.dshift.dshift tube (A.dsubst DSub.swap01) :=
    .split (.head _ _) (hAsw.faceCons _)
      (htPapp.faceWeaken fun _ h => by cases h with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
      (hInner.faceWeaken fun _ h => by cases h with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
      (hovOuter.faceWeaken fun _ h => by
        cases h with | head => exact .head _ | tail _ h2 => cases h2 with | head => exact .tail _ (.head _) | tail _ ht => exact .tail _ (.tail _ (.tail _ ht)))
  -- Cap typing
  have hCapTyEq : ((A.dsubst (DSub.lift (DSub.single r))).dsubst (DSub.lift DSub.shift)).dsubst1 (.var 0) =
      (A.dsubst DSub.swap01).dsubst1 r.dshift := by
    simp only [Ty.dsubst1, Ty.dsubst_comp, dsub_single_rshift_swap01]
  have hCap : HasType S Φ.dshift Γ.dshift (.papp b.dshift (.var 0)) ((A.dsubst DSub.swap01).dsubst1 r.dshift) := by
    have hb' := hb.dshift
    have hp := HasType.papp hb' (.var 0)
    rw [hCapTyEq] at hp
    exact hp
  -- Cap compatibility under `φ_ext :: Φ.dshift`
  have hTubeAtR : HasType S (φ_ext :: Φ.dshift) Γ.dshift (tube.dsubst1 r.dshift) ((A.dsubst DSub.swap01).dsubst1 r.dshift) :=
    hTube.dsubst1_face r.dshift
  have hCompat : TmEq S (φ_ext :: Φ.dshift) Γ.dshift (tube.dsubst1 r.dshift) (.papp b.dshift (.var 0))
      ((A.dsubst DSub.swap01).dsubst1 r.dshift) := by
    have hT0 := hTubeAtR
    have hC0 := hCap.faceCons φ_ext
    refine .split (.head _ _) hT0 hC0 ?_ ?_
    · -- Under `φ.dshift`
      have hTubeL : TmEq S (φ.dshift :: φ_ext :: Φ.dshift) Γ.dshift (tube.dsubst1 r.dshift)
          (.papp (t.dsubst1 r).dshift (.var 0)) ((A.dsubst DSub.swap01).dsubst1 r.dshift) := by
        have h := (TmEq.split_l (.head Φ.dshift.dshift φ.dshift.dshift) (hAsw.faceCons _)
          (htPapp.faceWeaken fun _ h => by cases h with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
          (hInner.faceWeaken fun _ h => by cases h with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
          (hovOuter.faceWeaken fun _ h => by
            cases h with | head => exact .head _ | tail _ h2 => cases h2 with | head => exact .tail _ (.head _) | tail _ ht => exact .tail _ (.tail _ (.tail _ ht)))).dsubst1_face r.dshift
        have hrhs : (Tm.papp (t.dsubst DSub.wk1) (.var 1)).dsubst1 r.dshift = .papp (t.dsubst1 r).dshift (.var 0) := by
          simp only [Tm.dsubst1, Tm.dsubst, Dim.subst_var]
          congr 1; exact tm_single_dshift_wk1 t r
        rw [hrhs] at h
        exact h.faceWeaken fun _ hx => by cases hx with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht)
      have hcap' := (TmEq.papp_cong hcap.dshift (.refl (.var 0))).faceWeaken
        (Ψ := φ.dshift :: φ_ext :: Φ.dshift) (fun _ hx => by
          cases hx with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
      rw [hCapTyEq] at hcap'
      exact .trans hTubeL hcap'
    · -- Under `var 0 = 0 ∨ var 0 = 1`
      have hTubeR : TmEq S (ξ01 :: φ_ext :: Φ.dshift) Γ.dshift (tube.dsubst1 r.dshift)
          (inner.dsubst1 r.dshift) ((A.dsubst DSub.swap01).dsubst1 r.dshift) := by
        have h := (TmEq.split_r (.head Φ.dshift.dshift ξ01.dshift) (hAsw.faceCons _)
          (htPapp.faceWeaken fun _ h => by cases h with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
          (hInner.faceWeaken fun _ h => by cases h with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
          (hovOuter.faceWeaken fun _ h => by
            cases h with | head => exact .head _ | tail _ h2 => cases h2 with | head => exact .tail _ (.head _) | tail _ ht => exact .tail _ (.tail _ (.tail _ ht)))).dsubst1_face r.dshift
        exact h.faceWeaken fun _ hx => by cases hx with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht)
      refine .split (.head _ _) (hT0.faceCons _) (hC0.faceCons _) ?_ ?_
      · -- Under `var 0 = 0`
        have hIn0 : TmEq S (ξ0 :: ξ01 :: φ_ext :: Φ.dshift) Γ.dshift (inner.dsubst1 r.dshift)
            ((a0.dsubst1 r).dshift) ((A.dsubst DSub.swap01).dsubst1 r.dshift) := by
          have h := (TmEq.split_l (.head Φ.dshift.dshift ξ0.dshift) (hAsw.faceCons _)
            (ha0wk.faceWeaken fun _ h => by cases h with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
            (ha1wk.faceWeaken fun _ h => by cases h with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
            (hov01.faceWeaken fun _ h => by
              cases h with | head => exact .head _ | tail _ h2 => cases h2 with | head => exact .tail _ (.head _) | tail _ ht => exact .tail _ (.tail _ (.tail _ ht)))).dsubst1_face r.dshift
          rw [tm_single_dshift_wk1] at h
          exact h.faceWeaken fun _ hx => by cases hx with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ (.tail _ ht))
        have hb' := hb.dshift.faceWeaken (Ψ := ξ0 :: ξ01 :: φ_ext :: Φ.dshift) (fun _ hx => .tail _ (.tail _ (.tail _ hx)))
        have hp0 := TmEq.papp_cong (.refl hb') (.head _ _)
        have hz := TmEq.papp_zero hb'
        have hty0 : ((A.dsubst (DSub.lift (DSub.single r))).dsubst (DSub.lift DSub.shift)).dsubst1 .zero =
            ((A.dsubst1 .zero).dsubst1 r).dshift := by
          simp only [Ty.dsubst1, Ty.dsubst_comp, Ty.dshift]
          congr 1; funext i; refine Fin.cases rfl (fun j => ?_) i
          refine Fin.cases ?_ (fun _ => rfl) j
          change (r.dshift.subst (DSub.lift DSub.shift)).subst (DSub.single .zero) = r.dshift
          rw [Dim.subst_comp, Dim.subst_comp]; congr 1
        rw [hCapTyEq] at hp0
        have hA0r : TyEq S (ξ0 :: ξ01 :: φ_ext :: Φ.dshift) Γ.dshift
            (((A.dsubst1 .zero).dsubst1 r).dshift) ((A.dsubst DSub.swap01).dsubst1 r.dshift) := by
          have h := hA0eq.dsubst (DSub.single r.dshift)
          have hΦ1 : FaceCtx.dsubst (DSub.single r.dshift) (ψ0 :: Φ.dshift.dshift) = ξ0 :: Φ.dshift := by
            change (ξ0.dshift.dsubst1 r.dshift) :: (Φ.dshift.dshift.dsubst (DSub.single r.dshift)) = _
            rw [Cof.dsubst1_dshift, faceCtx_dsubst1_dshift]
          have hΓ1 : Γ.dshift.dshift.dsubst (DSub.single r.dshift) = Γ.dshift := by
            simp only [Ctx.dshift, Ctx.dsubst_comp]; congr 1
          rw [hΦ1, hΓ1] at h
          change TyEq S (ξ0 :: Φ.dshift) Γ.dshift (((A.dsubst1 .zero).dsubst DSub.wk1).dsubst1 r.dshift)
            ((A.dsubst DSub.swap01).dsubst1 r.dshift) at h
          rw [ty_single_dshift_wk1] at h
          exact h.faceWeaken fun _ hx => by cases hx with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ (.tail _ ht))
        rw [hty0] at hz
        have hbz : TmEq S (ξ0 :: ξ01 :: φ_ext :: Φ.dshift) Γ.dshift
            (.papp b.dshift (.var 0)) ((a0.dsubst1 r).dshift) ((A.dsubst DSub.swap01).dsubst1 r.dshift) :=
          .trans hp0 (.conv hz hA0r)
        exact .trans (hTubeR.faceCons _) (.trans hIn0 hbz.sym)
      · -- Under `var 0 = 1`
        have hIn1 : TmEq S (ξ1 :: ξ01 :: φ_ext :: Φ.dshift) Γ.dshift (inner.dsubst1 r.dshift)
            ((a1.dsubst1 r).dshift) ((A.dsubst DSub.swap01).dsubst1 r.dshift) := by
          have h := (TmEq.split_r (.head Φ.dshift.dshift ξ1.dshift) (hAsw.faceCons _)
            (ha0wk.faceWeaken fun _ h => by cases h with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
            (ha1wk.faceWeaken fun _ h => by cases h with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
            (hov01.faceWeaken fun _ h => by
              cases h with | head => exact .head _ | tail _ h2 => cases h2 with | head => exact .tail _ (.head _) | tail _ ht => exact .tail _ (.tail _ (.tail _ ht)))).dsubst1_face r.dshift
          rw [tm_single_dshift_wk1] at h
          exact h.faceWeaken fun _ hx => by cases hx with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ (.tail _ ht))
        have hb' := hb.dshift.faceWeaken (Ψ := ξ1 :: ξ01 :: φ_ext :: Φ.dshift) (fun _ hx => .tail _ (.tail _ (.tail _ hx)))
        have hp1 := TmEq.papp_cong (.refl hb') (.head _ _)
        have ho := TmEq.papp_one hb'
        have hty1 : ((A.dsubst (DSub.lift (DSub.single r))).dsubst (DSub.lift DSub.shift)).dsubst1 .one =
            ((A.dsubst1 .one).dsubst1 r).dshift := by
          simp only [Ty.dsubst1, Ty.dsubst_comp, Ty.dshift]
          congr 1; funext i; refine Fin.cases rfl (fun j => ?_) i
          refine Fin.cases ?_ (fun _ => rfl) j
          change (r.dshift.subst (DSub.lift DSub.shift)).subst (DSub.single .one) = r.dshift
          rw [Dim.subst_comp, Dim.subst_comp]; congr 1
        rw [hCapTyEq] at hp1
        have hA1r : TyEq S (ξ1 :: ξ01 :: φ_ext :: Φ.dshift) Γ.dshift
            (((A.dsubst1 .one).dsubst1 r).dshift) ((A.dsubst DSub.swap01).dsubst1 r.dshift) := by
          have h := hA1eq.dsubst (DSub.single r.dshift)
          have hΦ1 : FaceCtx.dsubst (DSub.single r.dshift) (ψ1 :: Φ.dshift.dshift) = ξ1 :: Φ.dshift := by
            change (ξ1.dshift.dsubst1 r.dshift) :: (Φ.dshift.dshift.dsubst (DSub.single r.dshift)) = _
            rw [Cof.dsubst1_dshift, faceCtx_dsubst1_dshift]
          have hΓ1 : Γ.dshift.dshift.dsubst (DSub.single r.dshift) = Γ.dshift := by
            simp only [Ctx.dshift, Ctx.dsubst_comp]; congr 1
          rw [hΦ1, hΓ1] at h
          change TyEq S (ξ1 :: Φ.dshift) Γ.dshift (((A.dsubst1 .one).dsubst DSub.wk1).dsubst1 r.dshift)
            ((A.dsubst DSub.swap01).dsubst1 r.dshift) at h
          rw [ty_single_dshift_wk1] at h
          exact h.faceWeaken fun _ hx => by cases hx with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ (.tail _ ht))
        rw [hty1] at ho
        have hbo : TmEq S (ξ1 :: ξ01 :: φ_ext :: Φ.dshift) Γ.dshift
            (.papp b.dshift (.var 0)) ((a1.dsubst1 r).dshift) ((A.dsubst DSub.swap01).dsubst1 r.dshift) :=
          .trans hp1 (.conv ho hA1r)
        exact .trans (hTubeR.faceCons _) (.trans hIn1 hbo.sym)
  -- Assemble the `com` body inside `plam`
  have hBody : HasType S Φ.dshift Γ.dshift
      (.com (A.dsubst DSub.swap01) r.dshift r'.dshift φ_ext tube (.papp b.dshift (.var 0)))
      ((A.dsubst DSub.swap01).dsubst1 r'.dshift) :=
    .com hAsw hTube hCap hCompat
  have hBodyTy : (A.dsubst DSub.swap01).dsubst1 r'.dshift = A.dsubst (DSub.lift (DSub.single r')) := by
    rw [Ty.dsubst1, Ty.dsubst_comp]
    congr 1; funext i; refine Fin.cases rfl (fun j => ?_) i
    refine Fin.cases rfl (fun _ => rfl) j
  have hA_r' : TyWf S Φ.dshift Γ.dshift (A.dsubst (DSub.lift (DSub.single r'))) := by
    rw [← hBodyTy]; exact hAsw.dsubst1 r'.dshift
  rw [hBodyTy] at hBody
  -- Endpoints of `plam` at `0` and `1`: prove under `ξ0`/`ξ1 :: Φ.dshift`, then instantiate `0`/`1`
  have hFaceCut0 : ∀ (ξ : Cof (d + 1)) (r0 : Dim d),
      CofEntails Φ (ξ.dsubst1 r0) → FaceEntails Φ (FaceCtx.dsubst (DSub.single r0) (ξ :: Φ.dshift)) := by
    intro ξ r0 hξ
    have heq : FaceCtx.dsubst (DSub.single r0) (ξ :: Φ.dshift) = (ξ.dsubst1 r0) :: Φ := by
      change (ξ.dsubst1 r0) :: (Φ.dshift.dsubst (DSub.single r0)) = _
      rw [faceCtx_dsubst1_dshift]
    rw [heq]
    intro χ hmem
    cases hmem with
    | head => exact hξ
    | tail _ hm => exact .hyp hm
  have hEnd0 : TmEq S Φ Γ
      ((Tm.com (A.dsubst DSub.swap01) r.dshift r'.dshift φ_ext tube (.papp b.dshift (.var 0))).dsubst1 .zero)
      (a0.dsubst1 r') ((A.dsubst (DSub.lift (DSub.single r'))).dsubst1 .zero) := by
    have hCom0 : TmEq S (ξ0 :: Φ.dshift) Γ.dshift
        (.com (A.dsubst DSub.swap01) r.dshift r'.dshift φ_ext tube (.papp b.dshift (.var 0)))
        (tube.dsubst1 r'.dshift) ((A.dsubst DSub.swap01).dsubst1 r'.dshift) :=
      .com_face (.or_r (.or_l (.head Φ.dshift ξ0)))
        (hAsw.faceCut (FaceEntails.tail _ _).lift)
        (hTube.faceCut (FaceEntails.tail _ _).lift.cons)
        (hCap.faceCons ξ0)
        (hCompat.faceCut (FaceEntails.tail _ _).cons)
    have hTubeR0 : TmEq S (ξ0 :: Φ.dshift) Γ.dshift (tube.dsubst1 r'.dshift) (inner.dsubst1 r'.dshift)
        ((A.dsubst DSub.swap01).dsubst1 r'.dshift) :=
      (TmEq.split_r (.or_l (.head Φ.dshift.dshift ξ0.dshift)) (hAsw.faceCons _)
        (htPapp.faceWeaken fun _ h => by cases h with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
        (hInner.faceWeaken fun _ h => by cases h with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
        (hovOuter.faceWeaken fun _ h => by
          cases h with | head => exact .head _ | tail _ h2 => cases h2 with | head => exact .tail _ (.head _) | tail _ ht => exact .tail _ (.tail _ (.tail _ ht)))).dsubst1_face r'.dshift
    have hIn0 : TmEq S (ξ0 :: Φ.dshift) Γ.dshift (inner.dsubst1 r'.dshift) ((a0.dsubst1 r').dshift)
        ((A.dsubst DSub.swap01).dsubst1 r'.dshift) := by
      have h := (TmEq.split_l (.head Φ.dshift.dshift ξ0.dshift) (hAsw.faceCons _)
        (ha0wk.faceWeaken fun _ h => by cases h with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
        (ha1wk.faceWeaken fun _ h => by cases h with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
        (hov01.faceWeaken fun _ h => by
          cases h with | head => exact .head _ | tail _ h2 => cases h2 with | head => exact .tail _ (.head _) | tail _ ht => exact .tail _ (.tail _ (.tail _ ht)))).dsubst1_face r'.dshift
      rw [tm_single_dshift_wk1] at h
      exact h
    have hAll : TmEq S (ξ0 :: Φ.dshift) Γ.dshift
        (.com (A.dsubst DSub.swap01) r.dshift r'.dshift φ_ext tube (.papp b.dshift (.var 0)))
        ((a0.dsubst1 r').dshift) (A.dsubst (DSub.lift (DSub.single r'))) := by
      rw [← hBodyTy]
      exact .trans hCom0 (.trans hTubeR0 hIn0)
    have hInst := (hAll.dsubst (DSub.single .zero)).faceCut (hFaceCut0 ξ0 .zero (.refl .zero))
    simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id, Tm.dsubst1_dshift] at hInst
    exact hInst
  have hEnd1 : TmEq S Φ Γ
      ((Tm.com (A.dsubst DSub.swap01) r.dshift r'.dshift φ_ext tube (.papp b.dshift (.var 0))).dsubst1 .one)
      (a1.dsubst1 r') ((A.dsubst (DSub.lift (DSub.single r'))).dsubst1 .one) := by
    have hCom1 : TmEq S (ξ1 :: Φ.dshift) Γ.dshift
        (.com (A.dsubst DSub.swap01) r.dshift r'.dshift φ_ext tube (.papp b.dshift (.var 0)))
        (tube.dsubst1 r'.dshift) ((A.dsubst DSub.swap01).dsubst1 r'.dshift) :=
      .com_face (.or_r (.or_r (.head Φ.dshift ξ1)))
        (hAsw.faceCut (FaceEntails.tail _ _).lift)
        (hTube.faceCut (FaceEntails.tail _ _).lift.cons)
        (hCap.faceCons ξ1)
        (hCompat.faceCut (FaceEntails.tail _ _).cons)
    have hTubeR1 : TmEq S (ξ1 :: Φ.dshift) Γ.dshift (tube.dsubst1 r'.dshift) (inner.dsubst1 r'.dshift)
        ((A.dsubst DSub.swap01).dsubst1 r'.dshift) :=
      (TmEq.split_r (.or_r (.head Φ.dshift.dshift ξ1.dshift)) (hAsw.faceCons _)
        (htPapp.faceWeaken fun _ h => by cases h with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
        (hInner.faceWeaken fun _ h => by cases h with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
        (hovOuter.faceWeaken fun _ h => by
          cases h with | head => exact .head _ | tail _ h2 => cases h2 with | head => exact .tail _ (.head _) | tail _ ht => exact .tail _ (.tail _ (.tail _ ht)))).dsubst1_face r'.dshift
    have hIn1 : TmEq S (ξ1 :: Φ.dshift) Γ.dshift (inner.dsubst1 r'.dshift) ((a1.dsubst1 r').dshift)
        ((A.dsubst DSub.swap01).dsubst1 r'.dshift) := by
      have h := (TmEq.split_r (.head Φ.dshift.dshift ξ1.dshift) (hAsw.faceCons _)
        (ha0wk.faceWeaken fun _ h => by cases h with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
        (ha1wk.faceWeaken fun _ h => by cases h with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
        (hov01.faceWeaken fun _ h => by
          cases h with | head => exact .head _ | tail _ h2 => cases h2 with | head => exact .tail _ (.head _) | tail _ ht => exact .tail _ (.tail _ (.tail _ ht)))).dsubst1_face r'.dshift
      rw [tm_single_dshift_wk1] at h
      exact h
    have hAll : TmEq S (ξ1 :: Φ.dshift) Γ.dshift
        (.com (A.dsubst DSub.swap01) r.dshift r'.dshift φ_ext tube (.papp b.dshift (.var 0)))
        ((a1.dsubst1 r').dshift) (A.dsubst (DSub.lift (DSub.single r'))) := by
      rw [← hBodyTy]
      exact .trans hCom1 (.trans hTubeR1 hIn1)
    have hInst := (hAll.dsubst (DSub.single .one)).faceCut (hFaceCut0 ξ1 .one (.refl .one))
    simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id, Tm.dsubst1_dshift] at hInst
    exact hInst
  exact .plam hA_r' hBody hEnd0 hEnd1

/-! ## 4b. Full Presupposition (`SigWf S → ...`) -/


private theorem CofEq.dshift {d : Nat} {Φ : FaceCtx d} {φ ψ : Cof d}
    (h : CofEq Φ φ ψ) : CofEq Φ.dshift φ.dshift ψ.dshift := by
  rw [faceCtx_dshift_eq]; exact h.dsubst DSub.shift

private theorem faceEntails_of_entails {d : Nat} {Φ : FaceCtx d} {φ : Cof d}
    (h : CofEntails Φ φ) : FaceEntails Φ (φ :: Φ) := by
  intro χ hm
  cases hm with
  | head => exact h
  | tail _ h' => exact .hyp h'

private theorem faceEntails_cons_of_cofEq {d : Nat} {Φ : FaceCtx d} {φ₁ φ₂ : Cof d}
    (h : CofEq Φ φ₁ φ₂) : FaceEntails (φ₂ :: Φ) (φ₁ :: Φ) := by
  intro χ hm
  cases hm with
  | head => exact h.2
  | tail _ h' => exact .hyp (List.mem_cons_of_mem _ h')

private theorem faceEntails_cons2_of_cofEq {d : Nat} {Φ : FaceCtx d} {φ₁ φ₂ ψ₁ ψ₂ : Cof d}
    (hφ : CofEq Φ φ₁ φ₂) (hψ : CofEq Φ ψ₁ ψ₂) : FaceEntails (φ₂ :: ψ₂ :: Φ) (φ₁ :: ψ₁ :: Φ) := by
  intro χ hm
  cases hm with
  | head =>
      exact hφ.2.weaken fun _ hx => by
        cases hx with
        | head => exact .head _
        | tail _ ht => exact .tail _ (.tail _ ht)
  | tail _ hm2 =>
      cases hm2 with
      | head => exact hψ.2.weaken fun _ hx => .tail _ hx
      | tail _ ht => exact .hyp (.tail _ (.tail _ ht))

private theorem cofEntails_or_of_cofEq {d : Nat} {Φ : FaceCtx d} {φ₁ φ₂ ψ₁ ψ₂ : Cof d}
    (hcov : CofEntails Φ (.cor φ₁ ψ₁)) (hφ : CofEq Φ φ₁ φ₂) (hψ : CofEq Φ ψ₁ ψ₂) :
    CofEntails Φ (.cor φ₂ ψ₂) :=
  .or_elim (.or_l hφ.1) (.or_r hψ.1) hcov

private theorem TyWf.inv_pi {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {B : Ty d (n + 1)} :
    TyWf S Φ Γ (.pi A B) → TyWf S Φ Γ A ∧ TyWf S Φ (.snoc Γ A) B
  | .pi hA hB => ⟨hA, hB⟩

private theorem TyWf.inv_sigma {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {B : Ty d (n + 1)} :
    TyWf S Φ Γ (.sigma A B) → TyWf S Φ Γ A ∧ TyWf S Φ (.snoc Γ A) B
  | .sigma hA hB => ⟨hA, hB⟩

private theorem TyWf.inv_sum {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B : Ty d n} :
    TyWf S Φ Γ (.sum A B) → TyWf S Φ Γ A ∧ TyWf S Φ Γ B
  | .sum hA hB => ⟨hA, hB⟩

private theorem TyWf.inv_pathP {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {a0 a1 : Tm d n} :
    TyWf S Φ Γ (.pathP A a0 a1) →
      TyWf S Φ.dshift Γ.dshift A ∧ HasType S Φ Γ a0 (A.dsubst1 .zero) ∧ HasType S Φ Γ a1 (A.dsubst1 .one)
  | .pathP hA h0 h1 => ⟨hA, h0, h1⟩

private theorem natRec_cong_presup {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {C C' : Ty d (n + 1)} {z z' : Tm d n} {s s' : Tm d (n + 2)} {t t' : Tm d n}
    (hC1 : TyWf S Φ (.snoc Γ .nat) C) (hC2 : TyWf S Φ (.snoc Γ .nat) C')
    (hCeq : TyEq S Φ (.snoc Γ .nat) C C')
    (hz1 : HasType S Φ Γ z (C.tsubst1 .zero)) (hz2 : HasType S Φ Γ z' (C.tsubst1 .zero))
    (hs1 : HasType S Φ (.snoc (.snoc Γ .nat) C) s (C.tsubst TSub.natStep))
    (hs2 : HasType S Φ (.snoc (.snoc Γ .nat) C) s' (C.tsubst TSub.natStep))
    (ht1 : HasType S Φ Γ t .nat) (ht2 : HasType S Φ Γ t' .nat)
    (hteq : TmEq S Φ Γ t t' .nat) :
    HasType S Φ Γ (.natRec C z s t) (C.tsubst1 t) ∧
    HasType S Φ Γ (.natRec C' z' s' t') (C.tsubst1 t) ∧
    TyWf S Φ Γ (C.tsubst1 t) := by
  have hΓ := ht1.ctxWf
  have hz2' : HasType S Φ Γ z' (C'.tsubst1 .zero) :=
    .conv hz2 (hCeq.tsubst hΓ (SubValid.single hΓ (.zero hΓ)))
  have hsub : SubValid S Φ (.snoc (.snoc Γ .nat) C') (.snoc Γ .nat) TSub.natStep := by
    intro x
    refine Fin.cases ?_ (fun j => ?_) x
    · change HasType S Φ _ (.succ (.var 1)) .nat
      exact .succ (.var (.snoc (.snoc hΓ (.nat hΓ)) hC2) 1)
    · change HasType S Φ _ (.var j.succ.succ) ((Γ.lookup j).tshift.tsubst TSub.natStep)
      have hrep : (Γ.lookup j).tshift.tsubst TSub.natStep = (Γ.lookup j).tshift.tshift := by
        rw [Ty.tshift, Ty.tshift, Ty.tsubst_tren, Ty.tren_comp]
        exact Ty.tsubst_ofRen (TRen.comp TRen.shift TRen.shift) _
      rw [hrep]
      exact .var (.snoc (.snoc hΓ (.nat hΓ)) hC2) j.succ.succ
  have hs2' : HasType S Φ (.snoc (.snoc Γ .nat) C') s' (C'.tsubst TSub.natStep) :=
    .conv (hs2.ctxConv1 hC2 hCeq.sym) (hCeq.tsubst (.snoc (.snoc hΓ (.nat hΓ)) hC2) hsub)
  have hTy : TyEq S Φ Γ (C'.tsubst1 t') (C.tsubst1 t) :=
    .trans (hCeq.sym.tsubst hΓ (SubValid.single hΓ ht2)) (TyEq.tsubst1_cong hΓ hC1 ht2 hteq.sym)
  exact ⟨.natRec hC1 hz1 hs1 ht1, .conv (.natRec hC2 hz2' hs2' ht2) hTy, hC1.tsubst1 hΓ ht1⟩

private theorem sumRec_cong_presup {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B : Ty d n} {C C' : Ty d (n + 1)} {u u' v v' : Tm d (n + 1)} {t t' : Tm d n}
    (hA : TyWf S Φ Γ A) (hB : TyWf S Φ Γ B)
    (hC1 : TyWf S Φ (.snoc Γ (.sum A B)) C) (hC2 : TyWf S Φ (.snoc Γ (.sum A B)) C')
    (hCeq : TyEq S Φ (.snoc Γ (.sum A B)) C C')
    (hu1 : HasType S Φ (.snoc Γ A) u (C.tsubst TSub.inlSub))
    (hu2 : HasType S Φ (.snoc Γ A) u' (C.tsubst TSub.inlSub))
    (hv1 : HasType S Φ (.snoc Γ B) v (C.tsubst TSub.inrSub))
    (hv2 : HasType S Φ (.snoc Γ B) v' (C.tsubst TSub.inrSub))
    (ht1 : HasType S Φ Γ t (.sum A B)) (ht2 : HasType S Φ Γ t' (.sum A B))
    (hteq : TmEq S Φ Γ t t' (.sum A B)) :
    HasType S Φ Γ (.sumRec C u v t) (C.tsubst1 t) ∧
    HasType S Φ Γ (.sumRec C' u' v' t') (C.tsubst1 t) ∧
    TyWf S Φ Γ (C.tsubst1 t) := by
  have hΓ := hA.ctxWf
  have hsubL : SubValid S Φ (.snoc Γ A) (.snoc Γ (.sum A B)) TSub.inlSub := by
    intro x
    refine Fin.cases ?_ (fun j => ?_) x
    · change HasType S Φ _ (.inl (.var 0)) ((Ty.sum A B).tshift.tsubst TSub.inlSub)
      have hrep : (Ty.sum A B).tshift.tsubst TSub.inlSub = .sum A.tshift B.tshift := by
        rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift (.sum A B)
      rw [hrep]
      exact .inl (TyWf.tshift hΓ hA hA) (TyWf.tshift hΓ hA hB) (.var (.snoc hΓ hA) 0)
    · change HasType S Φ _ (.var j.succ) ((Γ.lookup j).tshift.tsubst TSub.inlSub)
      have hrep : (Γ.lookup j).tshift.tsubst TSub.inlSub = (Γ.lookup j).tshift := by
        rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift _
      rw [hrep]
      exact .var (.snoc hΓ hA) j.succ
  have hsubR : SubValid S Φ (.snoc Γ B) (.snoc Γ (.sum A B)) TSub.inrSub := by
    intro x
    refine Fin.cases ?_ (fun j => ?_) x
    · change HasType S Φ _ (.inr (.var 0)) ((Ty.sum A B).tshift.tsubst TSub.inrSub)
      have hrep : (Ty.sum A B).tshift.tsubst TSub.inrSub = .sum A.tshift B.tshift := by
        rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift (.sum A B)
      rw [hrep]
      exact .inr (TyWf.tshift hΓ hB hA) (TyWf.tshift hΓ hB hB) (.var (.snoc hΓ hB) 0)
    · change HasType S Φ _ (.var j.succ) ((Γ.lookup j).tshift.tsubst TSub.inrSub)
      have hrep : (Γ.lookup j).tshift.tsubst TSub.inrSub = (Γ.lookup j).tshift := by
        rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift _
      rw [hrep]
      exact .var (.snoc hΓ hB) j.succ
  have hu2' : HasType S Φ (.snoc Γ A) u' (C'.tsubst TSub.inlSub) :=
    .conv hu2 (hCeq.tsubst (.snoc hΓ hA) hsubL)
  have hv2' : HasType S Φ (.snoc Γ B) v' (C'.tsubst TSub.inrSub) :=
    .conv hv2 (hCeq.tsubst (.snoc hΓ hB) hsubR)
  have hTy : TyEq S Φ Γ (C'.tsubst1 t') (C.tsubst1 t) :=
    .trans (hCeq.sym.tsubst hΓ (SubValid.single hΓ ht2)) (TyEq.tsubst1_cong hΓ hC1 ht2 hteq.sym)
  exact ⟨.sumRec hA hB hC1 hu1 hv1 ht1, .conv (.sumRec hA hB hC2 hu2' hv2' ht2) hTy, hC1.tsubst1 hΓ ht1⟩

private theorem split_cong_presup {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {φ₁ φ₂ ψ₁ ψ₂ : Cof d} {t₁ t₂ u₁ u₂ : Tm d n} {A : Ty d n}
    (hcov : CofEntails Φ (.cor φ₁ ψ₁)) (hA : TyWf S Φ Γ A)
    (hφ : CofEq Φ φ₁ φ₂) (hψ : CofEq Φ ψ₁ ψ₂)
    (ht : TmEq S (φ₁ :: Φ) Γ t₁ t₂ A) (ht1 : HasType S (φ₁ :: Φ) Γ t₁ A) (ht2 : HasType S (φ₁ :: Φ) Γ t₂ A)
    (hu : TmEq S (ψ₁ :: Φ) Γ u₁ u₂ A) (hu1 : HasType S (ψ₁ :: Φ) Γ u₁ A) (hu2 : HasType S (ψ₁ :: Φ) Γ u₂ A)
    (hov : TmEq S (φ₁ :: ψ₁ :: Φ) Γ t₁ u₁ A) :
    HasType S Φ Γ (.split φ₁ t₁ ψ₁ u₁) A ∧ HasType S Φ Γ (.split φ₂ t₂ ψ₂ u₂) A ∧ TyWf S Φ Γ A := by
  have hcov2 := cofEntails_or_of_cofEq hcov hφ hψ
  have ht2' : HasType S (φ₂ :: Φ) Γ t₂ A := ht2.faceCut (faceEntails_cons_of_cofEq hφ)
  have hu2' : HasType S (ψ₂ :: Φ) Γ u₂ A := hu2.faceCut (faceEntails_cons_of_cofEq hψ)
  have hov2' : TmEq S (φ₁ :: ψ₁ :: Φ) Γ t₂ u₂ A := by
    have ht' := ht.faceWeaken (Ψ := φ₁ :: ψ₁ :: Φ) (fun _ hm => by
      cases hm with | head => exact .head _ | tail _ h' => exact .tail _ (.tail _ h'))
    have hu' := hu.faceCons φ₁
    exact .trans ht'.sym (.trans hov hu')
  have hov2 : TmEq S (φ₂ :: ψ₂ :: Φ) Γ t₂ u₂ A := hov2'.faceCut (faceEntails_cons2_of_cofEq hφ hψ)
  exact ⟨.split hcov hA ht1 hu1 hov, .split hcov2 hA ht2' hu2' hov2, hA⟩

private theorem com_cong_presup {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A₁ A₂ : Ty (d + 1) n} {r₁ r₂ r₁' r₂' : Dim d} {φ₁ φ₂ : Cof d}
    {t₁ t₂ : Tm (d + 1) n} {b₁ b₂ : Tm d n}
    (hA : TyEq S Φ.dshift Γ.dshift A₁ A₂)
    (hA1 : TyWf S Φ.dshift Γ.dshift A₁) (hA2 : TyWf S Φ.dshift Γ.dshift A₂)
    (hr : CofEntails Φ (.ceq r₁ r₂)) (hr' : CofEntails Φ (.ceq r₁' r₂')) (hφ : CofEq Φ φ₁ φ₂)
    (ht : TmEq S (φ₁.dshift :: Φ.dshift) Γ.dshift t₁ t₂ A₁)
    (ht1 : HasType S (φ₁.dshift :: Φ.dshift) Γ.dshift t₁ A₁)
    (ht2 : HasType S (φ₁.dshift :: Φ.dshift) Γ.dshift t₂ A₁)
    (hb : TmEq S Φ Γ b₁ b₂ (A₁.dsubst1 r₁))
    (hb1 : HasType S Φ Γ b₁ (A₁.dsubst1 r₁)) (hb2 : HasType S Φ Γ b₂ (A₁.dsubst1 r₁))
    (hcap : TmEq S (φ₁ :: Φ) Γ (t₁.dsubst1 r₁) b₁ (A₁.dsubst1 r₁)) :
    HasType S Φ Γ (.com A₁ r₁ r₁' φ₁ t₁ b₁) (A₁.dsubst1 r₁') ∧
    HasType S Φ Γ (.com A₂ r₂ r₂' φ₂ t₂ b₂) (A₁.dsubst1 r₁') ∧
    TyWf S Φ Γ (A₁.dsubst1 r₁') := by
  have ht2' : HasType S (φ₂.dshift :: Φ.dshift) Γ.dshift t₂ A₂ :=
    (HasType.conv ht2 (hA.faceCons _)).faceCut (faceEntails_cons_of_cofEq hφ.dshift)
  have hA12r : TyEq S Φ Γ (A₁.dsubst1 r₁) (A₂.dsubst1 r₂) :=
    .trans (hA1.dsubst1_cong hr) (hA.dsubst1 r₂)
  have hA12r' : TyEq S Φ Γ (A₁.dsubst1 r₁') (A₂.dsubst1 r₂') :=
    .trans (hA1.dsubst1_cong hr') (hA.dsubst1 r₂')
  have hb2' : HasType S Φ Γ b₂ (A₂.dsubst1 r₂) := .conv hb2 hA12r
  have hcap2' : TmEq S (φ₁ :: Φ) Γ (t₂.dsubst1 r₂) b₂ (A₁.dsubst1 r₁) := by
    have htr : TmEq S (φ₁ :: Φ) Γ (t₂.dsubst1 r₁) (t₂.dsubst1 r₂) (A₁.dsubst1 r₁) :=
      ht2.dsubst1_face_cong (hr.weaken fun _ hm => .tail _ hm)
    exact .trans htr.sym (.trans (ht.dsubst1_face r₁).sym (.trans hcap (hb.faceCons _)))
  have hcap2 : TmEq S (φ₂ :: Φ) Γ (t₂.dsubst1 r₂) b₂ (A₂.dsubst1 r₂) :=
    (TmEq.conv hcap2' (hA12r.faceCons _)).faceCut (faceEntails_cons_of_cofEq hφ)
  exact ⟨.com hA1 ht1 hb1 hcap, .conv (.com hA2 ht2' hb2' hcap2) hA12r'.sym, hA1.dsubst1 r₁'⟩

private theorem fhcom_cong_presup {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A₁ A₂ : Ty d n} {r₁ r₂ r₁' r₂' : Dim d} {φ₁ φ₂ : Cof d}
    {t₁ t₂ : Tm (d + 1) n} {b₁ b₂ : Tm d n}
    (hd1 : A₁.isDiscreteHead = true) (hd2 : A₂.isDiscreteHead = true)
    (hA : TyEq S Φ Γ A₁ A₂) (hA1 : TyWf S Φ Γ A₁) (hA2 : TyWf S Φ Γ A₂)
    (hr : CofEntails Φ (.ceq r₁ r₂)) (hφ : CofEq Φ φ₁ φ₂)
    (ht : TmEq S (φ₁.dshift :: Φ.dshift) Γ.dshift t₁ t₂ A₁.dshift)
    (ht1 : HasType S (φ₁.dshift :: Φ.dshift) Γ.dshift t₁ A₁.dshift)
    (ht2 : HasType S (φ₁.dshift :: Φ.dshift) Γ.dshift t₂ A₁.dshift)
    (hb : TmEq S Φ Γ b₁ b₂ A₁) (hb1 : HasType S Φ Γ b₁ A₁) (hb2 : HasType S Φ Γ b₂ A₁)
    (hcap : TmEq S (φ₁ :: Φ) Γ (t₁.dsubst1 r₁) b₁ A₁) :
    HasType S Φ Γ (.fhcom A₁ r₁ r₁' φ₁ t₁ b₁) A₁ ∧
    HasType S Φ Γ (.fhcom A₂ r₂ r₂' φ₂ t₂ b₂) A₁ ∧
    TyWf S Φ Γ A₁ := by
  have ht2' : HasType S (φ₂.dshift :: Φ.dshift) Γ.dshift t₂ A₂.dshift :=
    (HasType.conv ht2 (hA.dshift.faceCons _)).faceCut (faceEntails_cons_of_cofEq hφ.dshift)
  have hb2' : HasType S Φ Γ b₂ A₂ := .conv hb2 hA
  have hcap2' : TmEq S (φ₁ :: Φ) Γ (t₂.dsubst1 r₂) b₂ A₁ := by
    have htr := ht2.dsubst1_face_cong (hr.weaken fun _ hm => .tail _ hm)
    rw [Ty.dsubst1_dshift] at htr
    have ht12 := ht.dsubst1_face r₁
    rw [Ty.dsubst1_dshift] at ht12
    exact .trans htr.sym (.trans ht12.sym (.trans hcap (hb.faceCons _)))
  have hcap2 : TmEq S (φ₂ :: Φ) Γ (t₂.dsubst1 r₂) b₂ A₂ :=
    (TmEq.conv hcap2' (hA.faceCons _)).faceCut (faceEntails_cons_of_cofEq hφ)
  exact ⟨.fhcom hd1 hA1 ht1 hb1 hcap, .conv (.fhcom hd2 hA2 ht2' hb2' hcap2) hA.sym, hA1⟩

set_option maxHeartbeats 600000 in
mutual
  theorem HasType.tyWf {S : Sig} (hSig : SigWf S) :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n},
        HasType S Φ Γ t A → TyWf S Φ Γ A
    | _, _, _, _, _, _, .var hΓ x => hΓ.lookup_tyWf x
    | _, _, _, _, _, _, .const hΓ hc => ((hSig.lookup_tyWf hc).closedShift hΓ)
    | _, _, _, _, _, _, .emptyRec hC ht => hC.tsubst1 ht.ctxWf ht
    | _, _, _, _, _, _, .tt hΓ => .unit hΓ
    | _, _, _, _, _, _, .true hΓ => .bool hΓ
    | _, _, _, _, _, _, .false hΓ => .bool hΓ
    | _, _, _, _, _, _, .boolRec hC ht _ _ => hC.tsubst1 ht.ctxWf ht
    | _, _, _, _, _, _, .zero hΓ => .nat hΓ
    | _, _, _, _, _, _, .succ ht => .nat ht.ctxWf
    | _, _, _, _, _, _, .natRec hC _ _ ht => hC.tsubst1 ht.ctxWf ht
    | _, _, _, _, _, _, .inl hA hB _ => .sum hA hB
    | _, _, _, _, _, _, .inr hA hB _ => .sum hA hB
    | _, _, _, _, _, _, .sumRec _ _ hC _ _ ht => hC.tsubst1 ht.ctxWf ht
    | _, _, _, _, _, _, .lam hA ht => .pi hA (ht.tyWf hSig)
    | _, _, _, _, _, _, .app hf hu => ((hf.tyWf hSig).inv_pi).2.tsubst1 hu.ctxWf hu
    | _, _, _, _, _, _, .pair hA hB _ _ => .sigma hA hB
    | _, _, _, _, _, _, .fst hp => ((hp.tyWf hSig).inv_sigma).1
    | _, _, _, _, _, _, .snd hp => ((hp.tyWf hSig).inv_sigma).2.tsubst1 hp.ctxWf (.fst hp)
    | _, _, _, _, _, _, .plam hA _ h0 h1 => .pathP hA (h0.presup hSig).2.1 (h1.presup hSig).2.1
    | _, _, _, _, _, _, .papp hp r => ((hp.tyWf hSig).inv_pathP).1.dsubst1 r
    | _, _, _, _, _, _, .abort _ hA => hA
    | _, _, _, _, _, _, .split _ hA _ _ _ => hA
    | _, _, _, _, _, _, .com hA _ _ _ => hA.dsubst1 _
    | _, _, _, _, _, _, .fhcom _ hA _ _ _ => hA
    | _, _, _, _, _, _, .ann hA _ => hA
    | _, _, _, _, _, _, .conv _ hAB => (hAB.tyWfs hSig).2

  theorem TyEq.tyWfs {S : Sig} (hSig : SigWf S) :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n},
        TyEq S Φ Γ A B → TyWf S Φ Γ A ∧ TyWf S Φ Γ B
    | _, _, _, _, _, _, .refl hA => ⟨hA, hA⟩
    | _, _, _, _, _, _, .sym h' => ⟨(h'.tyWfs hSig).2, (h'.tyWfs hSig).1⟩
    | _, _, _, _, _, _, .trans h1 h2 => ⟨(h1.tyWfs hSig).1, (h2.tyWfs hSig).2⟩
    | _, _, _, _, _, _, .absurd _ hA hB => ⟨hA, hB⟩
    | _, _, _, _, _, _, .split _ hA hB _ _ => ⟨hA, hB⟩
    | _, _, _, _, _, _, .sum hA hB =>
        let ⟨hA1, hA2⟩ := hA.tyWfs hSig
        let ⟨hB1, hB2⟩ := hB.tyWfs hSig
        ⟨.sum hA1 hB1, .sum hA2 hB2⟩
    | _, _, _, _, _, _, .pi _ hA hB =>
        let ⟨hA1, hA2⟩ := hA.tyWfs hSig
        let ⟨hB1, hB2⟩ := hB.tyWfs hSig
        ⟨.pi hA1 hB1, .pi hA2 (hB2.ctxConv1 hA2 hA.sym)⟩
    | _, _, _, _, _, _, .sigma _ hA hB =>
        let ⟨hA1, hA2⟩ := hA.tyWfs hSig
        let ⟨hB1, hB2⟩ := hB.tyWfs hSig
        ⟨.sigma hA1 hB1, .sigma hA2 (hB2.ctxConv1 hA2 hA.sym)⟩
    | _, _, _, _, _, _, .pathP hA h0 h1 =>
        let ⟨hA1, hA2⟩ := hA.tyWfs hSig
        let ⟨ha0, ha0', _⟩ := h0.presup hSig
        let ⟨ha1, ha1', _⟩ := h1.presup hSig
        ⟨.pathP hA1 ha0 ha1,
          .pathP hA2 (.conv ha0' (hA.dsubst1 .zero)) (.conv ha1' (hA.dsubst1 .one))⟩

  theorem TmEq.presup {S : Sig} (hSig : SigWf S) :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t u : Tm d n} {A : Ty d n},
        TmEq S Φ Γ t u A → HasType S Φ Γ t A ∧ HasType S Φ Γ u A ∧ TyWf S Φ Γ A
    | _, _, _, _, _, _, _, .refl ht => ⟨ht, ht, ht.tyWf hSig⟩
    | _, _, _, _, _, _, _, .sym h' =>
        let ⟨h1, h2, hA⟩ := h'.presup hSig
        ⟨h2, h1, hA⟩
    | _, _, _, _, _, _, _, .trans h1 h2 =>
        let ⟨ht, _, hA⟩ := h1.presup hSig
        let ⟨_, hv, _⟩ := h2.presup hSig
        ⟨ht, hv, hA⟩
    | _, _, _, _, _, _, _, .conv h' hAB =>
        let ⟨h1, h2, _⟩ := h'.presup hSig
        ⟨.conv h1 hAB, .conv h2 hAB, (hAB.tyWfs hSig).2⟩
    | _, _, _, _, _, _, _, .absurd _ ht hu => ⟨ht, hu, ht.tyWf hSig⟩
    | _, _, _, _, _, _, _, .split _ ht hu _ _ => ⟨ht, hu, ht.tyWf hSig⟩
    | _, _, _, _, _, _, _, .const_delta hΓ hc =>
        ⟨.const hΓ hc, (hSig.lookup_def_hasType hc).closedShift hΓ,
          (hSig.lookup_tyWf hc).closedShift hΓ⟩
    | _, _, _, _, _, _, _, .ann_beta hA ht => ⟨.ann hA ht, ht, hA⟩
    | _, _, _, _, _, _, _, .unit_eta ht hu => ⟨ht, hu, .unit ht.ctxWf⟩
    | _, _, _, _, _, _, _, .boolRec_true hC h0 h1 =>
        let hΓ := h0.ctxWf
        ⟨.boolRec hC (.true hΓ) h0 h1, h0, hC.tsubst1 hΓ (.true hΓ)⟩
    | _, _, _, _, _, _, _, .boolRec_false hC h0 h1 =>
        let hΓ := h0.ctxWf
        ⟨.boolRec hC (.false hΓ) h0 h1, h1, hC.tsubst1 hΓ (.false hΓ)⟩
    | _, _, _, _, _, _, _, .natRec_zero hC hz hs =>
        let hΓ := hz.ctxWf
        ⟨.natRec hC hz hs (.zero hΓ), hz, hC.tsubst1 hΓ (.zero hΓ)⟩
    | _, _, _, _, _, _, _, .natRec_succ hC hz hs ht =>
        let hΓ := ht.ctxWf
        let hrec := HasType.natRec hC hz hs ht
        let hstep := hs.tsubst2 hΓ ht hrec
        ⟨.natRec hC hz hs (.succ ht),
          by simp only [Ty.tsubst1, Ty.tsubst2, Ty.tsubst_comp, TSub.pair2_natStep] at hstep ⊢; exact hstep,
          hC.tsubst1 hΓ (.succ ht)⟩
    | _, _, _, _, _, _, _, .sumRec_inl hA hB hC hu hv ha =>
        let hΓ := hA.ctxWf
        let hstep := hu.tsubst1 hΓ ha
        ⟨.sumRec hA hB hC hu hv (.inl hA hB ha),
          by simp only [Ty.tsubst1, Ty.tsubst_comp, TSub.single_inlSub] at hstep ⊢; exact hstep,
          hC.tsubst1 hΓ (.inl hA hB ha)⟩
    | _, _, _, _, _, _, _, .sumRec_inr hA hB hC hu hv hb =>
        let hΓ := hA.ctxWf
        let hstep := hv.tsubst1 hΓ hb
        ⟨.sumRec hA hB hC hu hv (.inr hA hB hb),
          by simp only [Ty.tsubst1, Ty.tsubst_comp, TSub.single_inrSub] at hstep ⊢; exact hstep,
          hC.tsubst1 hΓ (.inr hA hB hb)⟩
    | _, _, _, _, _, _, _, .pi_beta hA ht hu =>
        ⟨.app (.lam hA ht) hu, ht.tsubst1 hu.ctxWf hu, (ht.tyWf hSig).tsubst1 hu.ctxWf hu⟩
    | _, _, _, _, _, _, _, .pi_eta _ hf hg _ => ⟨hf, hg, hf.tyWf hSig⟩
    | _, _, _, _, _, _, _, .sigma_fst_beta hA hB ht hu => ⟨.fst (.pair hA hB ht hu), ht, hA⟩
    | _, _, _, _, _, _, _, .sigma_snd_beta hA hB ht hu =>
        let hΓ := hA.ctxWf
        let hp := HasType.pair hA hB ht hu
        let hTy := TyEq.tsubst1_cong hΓ hB (.fst hp) (.sigma_fst_beta hA hB ht hu)
        ⟨.conv (.snd hp) hTy, hu, hB.tsubst1 hΓ ht⟩
    | _, _, _, _, _, _, _, .sigma_eta hp hq _ _ => ⟨hp, hq, hp.tyWf hSig⟩
    | _, _, _, _, _, _, _, .papp_plam r hA ht h0 h1 =>
        ⟨.papp (.plam hA ht h0 h1) r, ht.dsubst1 r, hA.dsubst1 r⟩
    | _, _, _, _, _, _, _, .papp_zero hp =>
        let ⟨hA, ha0, _⟩ := (hp.tyWf hSig).inv_pathP
        ⟨.papp hp .zero, ha0, hA.dsubst1 .zero⟩
    | _, _, _, _, _, _, _, .papp_one hp =>
        let ⟨hA, _, ha1⟩ := (hp.tyWf hSig).inv_pathP
        ⟨.papp hp .one, ha1, hA.dsubst1 .one⟩
    | _, _, _, _, _, _, _, .pathP_eta hp hq _ => ⟨hp, hq, hp.tyWf hSig⟩
    | _, _, _, _, _, _, _, .split_l hφ hA ht hu hov =>
        ⟨.split (.or_l hφ) hA ht hu hov, ht.faceCut (faceEntails_of_entails hφ), hA⟩
    | _, _, _, _, _, _, _, .split_r hψ hA ht hu hov =>
        ⟨.split (.or_r hψ) hA ht hu hov, hu.faceCut (faceEntails_of_entails hψ), hA⟩
    | _, _, _, _, _, _, _, .com_refl hrr' hA ht hb hcap =>
        ⟨.com hA ht hb hcap, .conv hb (hA.dsubst1_cong hrr'), hA.dsubst1 _⟩
    | _, _, _, _, _, _, _, .com_face hφ hA ht hb hcap =>
        ⟨.com hA ht hb hcap, (ht.dsubst1_face _).faceCut (faceEntails_of_entails hφ), hA.dsubst1 _⟩
    | _, _, _, _, _, _, _, .com_fhcom (r := r) (r' := r') hd hA ht hb hcap =>
        let h1 : HasType S _ _ (.com _ r r' _ _ _) _ := by
          have h := HasType.com (r := r) (r' := r') hA.dshift ht (by rw [Ty.dsubst1_dshift]; exact hb)
            (by rw [Ty.dsubst1_dshift]; exact hcap)
          rw [Ty.dsubst1_dshift] at h; exact h
        ⟨h1, .fhcom hd hA ht hb hcap, hA⟩
    | _, _, _, _, _, _, _, .com_pi hA hB ht hb hcap =>
        ⟨.com (.pi hA hB) ht hb hcap, comPiReduct_hasType hA hB ht hb hcap,
          .pi (hA.dsubst1 _) (hB.dsubst1_snoc _)⟩
    | _, _, _, _, _, _, _, .com_sigma hA hB ht hb hcap =>
        ⟨.com (.sigma hA hB) ht hb hcap, comSigmaReduct_hasType hA hB ht hb hcap,
          .sigma (hA.dsubst1 _) (hB.dsubst1_snoc _)⟩
    | _, _, _, _, _, _, _, .com_pathP hA ha0 ha1 ht hb hcap =>
        ⟨.com (.pathP hA ha0 ha1) ht hb hcap, comPathPReduct_hasType hA ha0 ha1 ht hb hcap,
          (TyWf.pathP hA ha0 ha1).dsubst1 _⟩
    | _, _, _, _, _, _, _, .com_sum_inl hA hB ht ht0 _ hb hb0 _ hcap hcap0 =>
        ⟨.com (.sum hA hB) ht hb hcap, .inl (hA.dsubst1 _) (hB.dsubst1 _) (.com hA ht0 hb0 hcap0),
          .sum (hA.dsubst1 _) (hB.dsubst1 _)⟩
    | _, _, _, _, _, _, _, .com_sum_inr hA hB ht ht0 _ hb hb0 _ hcap hcap0 =>
        ⟨.com (.sum hA hB) ht hb hcap, .inr (hA.dsubst1 _) (hB.dsubst1 _) (.com hB ht0 hb0 hcap0),
          .sum (hA.dsubst1 _) (hB.dsubst1 _)⟩
    | _, _, _, _, _, _, _, .fhcom_refl hd _ hA ht hb hcap =>
        ⟨.fhcom hd hA ht hb hcap, hb, hA⟩
    | _, _, _, _, _, _, _, .fhcom_face hd hφ hA ht hb hcap =>
        let htr := (ht.dsubst1_face _).faceCut (faceEntails_of_entails hφ)
        ⟨.fhcom hd hA ht hb hcap, by rw [Ty.dsubst1_dshift] at htr; exact htr, hA⟩
    | _, _, _, _, _, _, _, .fhcom_true ht hb hteq hbeq =>
        let hΓ := hb.ctxWf
        let hcap := TmEq.trans (hteq.dsubst1_face _) (hbeq.faceCons _).sym
        ⟨.fhcom rfl (.bool hΓ) ht hb hcap, .true hΓ, .bool hΓ⟩
    | _, _, _, _, _, _, _, .fhcom_false ht hb hteq hbeq =>
        let hΓ := hb.ctxWf
        let hcap := TmEq.trans (hteq.dsubst1_face _) (hbeq.faceCons _).sym
        ⟨.fhcom rfl (.bool hΓ) ht hb hcap, .false hΓ, .bool hΓ⟩
    | _, _, _, _, _, _, _, .fhcom_zero ht hb hteq hbeq =>
        let hΓ := hb.ctxWf
        let hcap := TmEq.trans (hteq.dsubst1_face _) (hbeq.faceCons _).sym
        ⟨.fhcom rfl (.nat hΓ) ht hb hcap, .zero hΓ, .nat hΓ⟩
    | _, _, _, _, _, _, _, .fhcom_succ ht ht0 _ hb hb0 _ hcap hcap0 =>
        let hΓ := hb.ctxWf
        ⟨.fhcom rfl (.nat hΓ) ht hb hcap, .succ (.fhcom rfl (.nat hΓ) ht0 hb0 hcap0), .nat hΓ⟩
    | _, _, _, _, _, _, _, .fhcom_inl (r := r) (r' := r') hA hB ht ht0 _ hb hb0 _ hcap hcap0 =>
        let hcom : HasType S _ _ (.com _ r r' _ _ _) _ := by
          have h := HasType.com (r := r) (r' := r') hA.dshift ht0 (by rw [Ty.dsubst1_dshift]; exact hb0)
            (by rw [Ty.dsubst1_dshift]; exact hcap0)
          rw [Ty.dsubst1_dshift] at h; exact h
        ⟨.fhcom rfl (.sum hA hB) ht hb hcap, .inl hA hB hcom, .sum hA hB⟩
    | _, _, _, _, _, _, _, .fhcom_inr (r := r) (r' := r') hA hB ht ht0 _ hb hb0 _ hcap hcap0 =>
        let hcom : HasType S _ _ (.com _ r r' _ _ _) _ := by
          have h := HasType.com (r := r) (r' := r') hB.dshift ht0 (by rw [Ty.dsubst1_dshift]; exact hb0)
            (by rw [Ty.dsubst1_dshift]; exact hcap0)
          rw [Ty.dsubst1_dshift] at h; exact h
        ⟨.fhcom rfl (.sum hA hB) ht hb hcap, .inr hA hB hcom, .sum hA hB⟩
    | _, _, _, _, _, _, _, .emptyRec_fhcom hC ht hb hcap =>
        let hΓ := hb.ctxWf
        let hfh := HasType.fhcom (A := .empty) rfl (.empty hΓ) ht hb hcap
        ⟨.emptyRec hC hfh, emptyRec_fhcom_hasType hC ht hb hcap, hC.tsubst1 hΓ hfh⟩
    | _, _, _, _, _, _, _, .boolRec_fhcom hC ht hb hcap h0 h1 =>
        let hΓ := hb.ctxWf
        let hfh := HasType.fhcom (A := .bool) rfl (.bool hΓ) ht hb hcap
        ⟨.boolRec hC hfh h0 h1, boolRec_fhcom_hasType hC ht hb hcap h0 h1, hC.tsubst1 hΓ hfh⟩
    | _, _, _, _, _, _, _, .natRec_fhcom hC hz hs ht hb hcap =>
        let hΓ := hb.ctxWf
        let hfh := HasType.fhcom (A := .nat) rfl (.nat hΓ) ht hb hcap
        ⟨.natRec hC hz hs hfh, natRec_fhcom_hasType hC hz hs ht hb hcap, hC.tsubst1 hΓ hfh⟩
    | _, _, _, _, _, _, _, .sumRec_fhcom (A := A) (B := B) hA hB hC hu hv ht hb hcap =>
        let hΓ := hA.ctxWf
        let hfh := HasType.fhcom (A := .sum A B) rfl (.sum hA hB) ht hb hcap
        ⟨.sumRec hA hB hC hu hv hfh, sumRec_fhcom_hasType hA hB hC hu hv ht hb hcap, hC.tsubst1 hΓ hfh⟩
    | _, _, _, _, _, _, _, .emptyRec_cong hC ht =>
        let ⟨hC1, hC2⟩ := hC.tyWfs hSig
        let ⟨ht1, ht2, _⟩ := ht.presup hSig
        let hΓ := ht1.ctxWf
        let hTy := TyEq.trans (hC.sym.tsubst hΓ (SubValid.single hΓ ht2))
          (TyEq.tsubst1_cong hΓ hC1 ht2 ht.sym)
        ⟨.emptyRec hC1 ht1, .conv (.emptyRec hC2 ht2) hTy, hC1.tsubst1 hΓ ht1⟩
    | _, _, _, _, _, _, _, .boolRec_cong hC ht h0 h1 =>
        let ⟨hC1, hC2⟩ := hC.tyWfs hSig
        let ⟨ht1, ht2, _⟩ := ht.presup hSig
        let ⟨hu0, hu0', _⟩ := h0.presup hSig
        let ⟨hu1, hu1', _⟩ := h1.presup hSig
        let hΓ := ht1.ctxWf
        let hu0'' := HasType.conv hu0' (hC.tsubst hΓ (SubValid.single hΓ (.true hΓ)))
        let hu1'' := HasType.conv hu1' (hC.tsubst hΓ (SubValid.single hΓ (.false hΓ)))
        let hTy := TyEq.trans (hC.sym.tsubst hΓ (SubValid.single hΓ ht2))
          (TyEq.tsubst1_cong hΓ hC1 ht2 ht.sym)
        ⟨.boolRec hC1 ht1 hu0 hu1, .conv (.boolRec hC2 ht2 hu0'' hu1'') hTy, hC1.tsubst1 hΓ ht1⟩
    | _, _, _, _, _, _, _, .succ_cong ht =>
        let ⟨ht1, ht2, hA⟩ := ht.presup hSig
        ⟨.succ ht1, .succ ht2, hA⟩
    | _, _, _, _, _, _, _, .natRec_cong hC1 hC hz hs ht =>
        let ⟨_, hC2⟩ := hC.tyWfs hSig
        let ⟨hz1, hz2, _⟩ := hz.presup hSig
        let ⟨hs1, hs2, _⟩ := hs.presup hSig
        let ⟨ht1, ht2, _⟩ := ht.presup hSig
        natRec_cong_presup hC1 hC2 hC hz1 hz2 hs1 hs2 ht1 ht2 ht
    | _, _, _, _, _, _, _, .inl_cong hA hB ht =>
        let ⟨ht1, ht2, _⟩ := ht.presup hSig
        ⟨.inl hA hB ht1, .inl hA hB ht2, .sum hA hB⟩
    | _, _, _, _, _, _, _, .inr_cong hA hB hu =>
        let ⟨hu1, hu2, _⟩ := hu.presup hSig
        ⟨.inr hA hB hu1, .inr hA hB hu2, .sum hA hB⟩
    | _, _, _, _, _, _, _, .sumRec_cong hA hB hC hu hv ht =>
        let ⟨hC1, hC2⟩ := hC.tyWfs hSig
        let ⟨hu1, hu2, _⟩ := hu.presup hSig
        let ⟨hv1, hv2, _⟩ := hv.presup hSig
        let ⟨ht1, ht2, _⟩ := ht.presup hSig
        sumRec_cong_presup hA hB hC1 hC2 hC hu1 hu2 hv1 hv2 ht1 ht2 ht
    | _, _, _, _, _, _, _, .lam_cong hA1 hA ht =>
        let ⟨_, hA2⟩ := hA.tyWfs hSig
        let ⟨ht1, ht2, hB⟩ := ht.presup hSig
        let h2 : HasType S _ _ (.lam _ _) (.pi _ _) :=
          .conv (.lam hA2 (ht2.ctxConv1 hA2 hA.sym)) (.pi hA2 hA.sym (.refl (hB.ctxConv1 hA2 hA.sym)))
        ⟨.lam hA1 ht1, h2, .pi hA1 hB⟩
    | _, _, _, _, _, _, _, .app_cong hf hu =>
        let ⟨hf1, hf2, hPi⟩ := hf.presup hSig
        let ⟨hu1, hu2, _⟩ := hu.presup hSig
        let ⟨_, hB⟩ := hPi.inv_pi
        let hΓ := hu1.ctxWf
        let hTy := TyEq.tsubst1_cong hΓ hB hu2 hu.sym
        ⟨.app hf1 hu1, .conv (.app hf2 hu2) hTy, hB.tsubst1 hΓ hu1⟩
    | _, _, _, _, _, _, _, .pair_cong hA hB ht hu =>
        let ⟨ht1, ht2, _⟩ := ht.presup hSig
        let ⟨hu1, hu2, _⟩ := hu.presup hSig
        let hTy := TyEq.tsubst1_cong hA.ctxWf hB ht1 ht
        ⟨.pair hA hB ht1 hu1, .pair hA hB ht2 (.conv hu2 hTy), .sigma hA hB⟩
    | _, _, _, _, _, _, _, .fst_cong hp =>
        let ⟨hp1, hp2, hSigTy⟩ := hp.presup hSig
        ⟨.fst hp1, .fst hp2, hSigTy.inv_sigma.1⟩
    | _, _, _, _, _, _, _, .snd_cong hp =>
        let ⟨hp1, hp2, hSigTy⟩ := hp.presup hSig
        let ⟨_, hB⟩ := hSigTy.inv_sigma
        let hΓ := hp1.ctxWf
        let hTy := TyEq.tsubst1_cong hΓ hB (.fst hp2) (.fst_cong hp.sym)
        ⟨.snd hp1, .conv (.snd hp2) hTy, hB.tsubst1 hΓ (.fst hp1)⟩
    | _, _, _, _, _, _, _, .plam_cong hA ht h0 h1 =>
        let ⟨ht1, ht2, _⟩ := ht.presup hSig
        let ⟨_, ha0, _⟩ := h0.presup hSig
        let ⟨_, ha1, _⟩ := h1.presup hSig
        let h0' := TmEq.trans (ht.dsubst1 .zero).sym h0
        let h1' := TmEq.trans (ht.dsubst1 .one).sym h1
        ⟨.plam hA ht1 h0 h1, .plam hA ht2 h0' h1', .pathP hA ha0 ha1⟩
    | _, _, _, _, _, _, _, .papp_cong hp hr =>
        let ⟨hp1, hp2, hPath⟩ := hp.presup hSig
        let ⟨hA, _, _⟩ := hPath.inv_pathP
        ⟨.papp hp1 _, .conv (.papp hp2 _) (hA.dsubst1_cong hr).sym, hA.dsubst1 _⟩
    | _, _, _, _, _, _, _, .split_cong hcov hA hφ hψ ht hu hov =>
        let ⟨ht1, ht2, _⟩ := ht.presup hSig
        let ⟨hu1, hu2, _⟩ := hu.presup hSig
        split_cong_presup hcov hA hφ hψ ht ht1 ht2 hu hu1 hu2 hov
    | _, _, _, _, _, _, _, .com_cong hA hr hr' hφ ht hb hcap =>
        let ⟨hA1, hA2⟩ := hA.tyWfs hSig
        let ⟨ht1, ht2, _⟩ := ht.presup hSig
        let ⟨hb1, hb2, _⟩ := hb.presup hSig
        com_cong_presup hA hA1 hA2 hr hr' hφ ht ht1 ht2 hb hb1 hb2 hcap
    | _, _, _, _, _, _, _, .fhcom_cong hd1 hd2 hA hr _ hφ ht hb hcap =>
        let ⟨hA1, hA2⟩ := hA.tyWfs hSig
        let ⟨ht1, ht2, _⟩ := ht.presup hSig
        let ⟨hb1, hb2, _⟩ := hb.presup hSig
        fhcom_cong_presup hd1 hd2 hA hA1 hA2 hr hφ ht ht1 ht2 hb hb1 hb2 hcap
    | _, _, _, _, _, _, _, .ann_cong hA ht =>
        let ⟨hA1, hA2⟩ := hA.tyWfs hSig
        let ⟨ht1, ht2, _⟩ := ht.presup hSig
        ⟨.ann hA1 ht1, .conv (.ann hA2 (.conv ht2 hA)) hA.sym, hA1⟩
end

theorem TmEq.hasTypes {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t u : Tm d n} {A : Ty d n} (h : TmEq S Φ Γ t u A) :
    HasType S Φ Γ t A ∧ HasType S Φ Γ u A :=
  let ⟨h1, h2, _⟩ := h.presup hSig; ⟨h1, h2⟩

/-! ## 5. Type Constructor Injectivity (Logical Relation on `TyEq`, Face-Aware) -/

/-- Structural injectivity predicate for `TyEq`: mismatched type formers are inhabited only
    when the face context entails `⊥` (`CofEntails Φ .cbot`), matching `TyEq.absurd` and
    `TyEq.split`. -/
private def TyEqInj (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) : Ty d n → Ty d n → Prop
  | .empty, .empty => True
  | .unit, .unit => True
  | .bool, .bool => True
  | .nat, .nat => True
  | .sum A1 B1, .sum A2 B2 => TyEq S Φ Γ A1 A2 ∧ TyEq S Φ Γ B1 B2
  | .pi A1 B1, .pi A2 B2 => TyEq S Φ Γ A1 A2 ∧ TyEq S Φ (.snoc Γ A1) B1 B2
  | .sigma A1 B1, .sigma A2 B2 => TyEq S Φ Γ A1 A2 ∧ TyEq S Φ (.snoc Γ A1) B1 B2
  | .pathP A1 a0 a1, .pathP A2 b0 b1 =>
      TyEq S Φ.dshift Γ.dshift A1 A2 ∧
      TmEq S Φ Γ a0 b0 (A1.dsubst1 .zero) ∧
      TmEq S Φ Γ a1 b1 (A1.dsubst1 .one)
  | _, _ => CofEntails Φ .cbot

private theorem tyEqInj_refl {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} :
    {A : Ty d n} → TyWf S Φ Γ A → TyEqInj S Φ Γ A A
  | .empty, _ => trivial
  | .unit, _ => trivial
  | .bool, _ => trivial
  | .nat, _ => trivial
  | .sum _ _, .sum hA hB => ⟨.refl hA, .refl hB⟩
  | .pi _ _, .pi hA hB => ⟨.refl hA, .refl hB⟩
  | .sigma _ _, .sigma hA hB => ⟨.refl hA, .refl hB⟩
  | .pathP _ _ _, .pathP hA h0 h1 => ⟨.refl hA, .refl h0, .refl h1⟩

private theorem tyEqInj_absurd {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    (hbot : CofEntails Φ .cbot) :
    {A B : Ty d n} → TyWf S Φ Γ A → TyWf S Φ Γ B → TyEqInj S Φ Γ A B
  | .empty, .empty, _, _ => trivial
  | .unit, .unit, _, _ => trivial
  | .bool, .bool, _, _ => trivial
  | .nat, .nat, _, _ => trivial
  | .sum _ _, .sum _ _, .sum hA1 hB1, .sum hA2 hB2 =>
      ⟨.absurd hbot hA1 hA2, .absurd hbot hB1 hB2⟩
  | .pi _ _, .pi _ _, .pi hA1 hB1, .pi hA2 hB2 =>
      let hAeq : TyEq S Φ Γ _ _ := .absurd hbot hA1 hA2
      ⟨hAeq, .absurd hbot hB1 (hB2.ctxConv1 hA1 hAeq)⟩
  | .sigma _ _, .sigma _ _, .sigma hA1 hB1, .sigma hA2 hB2 =>
      let hAeq : TyEq S Φ Γ _ _ := .absurd hbot hA1 hA2
      ⟨hAeq, .absurd hbot hB1 (hB2.ctxConv1 hA1 hAeq)⟩
  | .pathP _ _ _, .pathP _ _ _, .pathP hA1 ha0 ha1, .pathP hA2 hb0 hb1 =>
      let hAeq : TyEq S Φ.dshift Γ.dshift _ _ := .absurd hbot.dshift hA1 hA2
      ⟨hAeq, .absurd hbot ha0 (.conv hb0 (hAeq.dsubst1 .zero).sym),
        .absurd hbot ha1 (.conv hb1 (hAeq.dsubst1 .one).sym)⟩
  | .empty, .unit, _, _ | .empty, .bool, _, _ | .empty, .nat, _, _
  | .empty, .sum _ _, _, _ | .empty, .pi _ _, _, _ | .empty, .sigma _ _, _, _ | .empty, .pathP _ _ _, _, _
  | .unit, .empty, _, _ | .unit, .bool, _, _ | .unit, .nat, _, _
  | .unit, .sum _ _, _, _ | .unit, .pi _ _, _, _ | .unit, .sigma _ _, _, _ | .unit, .pathP _ _ _, _, _
  | .bool, .empty, _, _ | .bool, .unit, _, _ | .bool, .nat, _, _
  | .bool, .sum _ _, _, _ | .bool, .pi _ _, _, _ | .bool, .sigma _ _, _, _ | .bool, .pathP _ _ _, _, _
  | .nat, .empty, _, _ | .nat, .unit, _, _ | .nat, .bool, _, _
  | .nat, .sum _ _, _, _ | .nat, .pi _ _, _, _ | .nat, .sigma _ _, _, _ | .nat, .pathP _ _ _, _, _
  | .sum _ _, .empty, _, _ | .sum _ _, .unit, _, _ | .sum _ _, .bool, _, _ | .sum _ _, .nat, _, _
  | .sum _ _, .pi _ _, _, _ | .sum _ _, .sigma _ _, _, _ | .sum _ _, .pathP _ _ _, _, _
  | .pi _ _, .empty, _, _ | .pi _ _, .unit, _, _ | .pi _ _, .bool, _, _ | .pi _ _, .nat, _, _
  | .pi _ _, .sum _ _, _, _ | .pi _ _, .sigma _ _, _, _ | .pi _ _, .pathP _ _ _, _, _
  | .sigma _ _, .empty, _, _ | .sigma _ _, .unit, _, _ | .sigma _ _, .bool, _, _ | .sigma _ _, .nat, _, _
  | .sigma _ _, .sum _ _, _, _ | .sigma _ _, .pi _ _, _, _ | .sigma _ _, .pathP _ _ _, _, _
  | .pathP _ _ _, .empty, _, _ | .pathP _ _ _, .unit, _, _ | .pathP _ _ _, .bool, _, _ | .pathP _ _ _, .nat, _, _
  | .pathP _ _ _, .sum _ _, _, _ | .pathP _ _ _, .pi _ _, _, _ | .pathP _ _ _, .sigma _ _, _, _ => hbot

private theorem tyEqInj_split {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {φ ψ : Cof d} (hcov : CofEntails Φ (.cor φ ψ)) :
    {A B : Ty d n} → TyWf S Φ Γ A → TyWf S Φ Γ B →
      TyEqInj S (φ :: Φ) Γ A B → TyEqInj S (ψ :: Φ) Γ A B → TyEqInj S Φ Γ A B
  | .empty, .empty, _, _, _, _ => trivial
  | .unit, .unit, _, _, _, _ => trivial
  | .bool, .bool, _, _, _, _ => trivial
  | .nat, .nat, _, _, _, _ => trivial
  | .sum _ _, .sum _ _, .sum hA1 hB1, .sum hA2 hB2, h1, h2 =>
      ⟨.split hcov hA1 hA2 h1.1 h2.1, .split hcov hB1 hB2 h1.2 h2.2⟩
  | .pi _ _, .pi _ _, .pi hA1 hB1, .pi hA2 hB2, h1, h2 =>
      let hAeq := TyEq.split hcov hA1 hA2 h1.1 h2.1
      ⟨hAeq, .split hcov hB1 (hB2.ctxConv1 hA1 hAeq) h1.2 h2.2⟩
  | .sigma _ _, .sigma _ _, .sigma hA1 hB1, .sigma hA2 hB2, h1, h2 =>
      let hAeq := TyEq.split hcov hA1 hA2 h1.1 h2.1
      ⟨hAeq, .split hcov hB1 (hB2.ctxConv1 hA1 hAeq) h1.2 h2.2⟩
  | .pathP _ _ _, .pathP _ _ _, .pathP hA1 ha0 ha1, .pathP hA2 hb0 hb1, h1, h2 =>
      let hAeq := TyEq.split hcov.dshift hA1 hA2 h1.1 h2.1
      ⟨hAeq, .split hcov ha0 (.conv hb0 (hAeq.dsubst1 .zero).sym) h1.2.1 h2.2.1,
        .split hcov ha1 (.conv hb1 (hAeq.dsubst1 .one).sym) h1.2.2 h2.2.2⟩
  | .empty, .unit, _, _, h1, h2 | .empty, .bool, _, _, h1, h2 | .empty, .nat, _, _, h1, h2
  | .empty, .sum _ _, _, _, h1, h2 | .empty, .pi _ _, _, _, h1, h2 | .empty, .sigma _ _, _, _, h1, h2 | .empty, .pathP _ _ _, _, _, h1, h2
  | .unit, .empty, _, _, h1, h2 | .unit, .bool, _, _, h1, h2 | .unit, .nat, _, _, h1, h2
  | .unit, .sum _ _, _, _, h1, h2 | .unit, .pi _ _, _, _, h1, h2 | .unit, .sigma _ _, _, _, h1, h2 | .unit, .pathP _ _ _, _, _, h1, h2
  | .bool, .empty, _, _, h1, h2 | .bool, .unit, _, _, h1, h2 | .bool, .nat, _, _, h1, h2
  | .bool, .sum _ _, _, _, h1, h2 | .bool, .pi _ _, _, _, h1, h2 | .bool, .sigma _ _, _, _, h1, h2 | .bool, .pathP _ _ _, _, _, h1, h2
  | .nat, .empty, _, _, h1, h2 | .nat, .unit, _, _, h1, h2 | .nat, .bool, _, _, h1, h2
  | .nat, .sum _ _, _, _, h1, h2 | .nat, .pi _ _, _, _, h1, h2 | .nat, .sigma _ _, _, _, h1, h2 | .nat, .pathP _ _ _, _, _, h1, h2
  | .sum _ _, .empty, _, _, h1, h2 | .sum _ _, .unit, _, _, h1, h2 | .sum _ _, .bool, _, _, h1, h2 | .sum _ _, .nat, _, _, h1, h2
  | .sum _ _, .pi _ _, _, _, h1, h2 | .sum _ _, .sigma _ _, _, _, h1, h2 | .sum _ _, .pathP _ _ _, _, _, h1, h2
  | .pi _ _, .empty, _, _, h1, h2 | .pi _ _, .unit, _, _, h1, h2 | .pi _ _, .bool, _, _, h1, h2 | .pi _ _, .nat, _, _, h1, h2
  | .pi _ _, .sum _ _, _, _, h1, h2 | .pi _ _, .sigma _ _, _, _, h1, h2 | .pi _ _, .pathP _ _ _, _, _, h1, h2
  | .sigma _ _, .empty, _, _, h1, h2 | .sigma _ _, .unit, _, _, h1, h2 | .sigma _ _, .bool, _, _, h1, h2 | .sigma _ _, .nat, _, _, h1, h2
  | .sigma _ _, .sum _ _, _, _, h1, h2 | .sigma _ _, .pi _ _, _, _, h1, h2 | .sigma _ _, .pathP _ _ _, _, _, h1, h2
  | .pathP _ _ _, .empty, _, _, h1, h2 | .pathP _ _ _, .unit, _, _, h1, h2 | .pathP _ _ _, .bool, _, _, h1, h2 | .pathP _ _ _, .nat, _, _, h1, h2
  | .pathP _ _ _, .sum _ _, _, _, h1, h2 | .pathP _ _ _, .pi _ _, _, _, h1, h2 | .pathP _ _ _, .sigma _ _, _, _, h1, h2 =>
      .or_elim h1 h2 hcov

private theorem tyEqInj_sym {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} :
    {A B : Ty d n} → TyWf S Φ Γ A → TyWf S Φ Γ B → TyEqInj S Φ Γ A B → TyEqInj S Φ Γ B A
  | .empty, .empty, _, _, _ => trivial
  | .unit, .unit, _, _, _ => trivial
  | .bool, .bool, _, _, _ => trivial
  | .nat, .nat, _, _, _ => trivial
  | .sum _ _, .sum _ _, _, _, h => ⟨h.1.sym, h.2.sym⟩
  | .pi _ _, .pi _ _, _, .pi hA2 _, h => ⟨h.1.sym, h.2.sym.ctxConv1 hA2 h.1.sym⟩
  | .sigma _ _, .sigma _ _, _, .sigma hA2 _, h => ⟨h.1.sym, h.2.sym.ctxConv1 hA2 h.1.sym⟩
  | .pathP _ _ _, .pathP _ _ _, _, _, h =>
      ⟨h.1.sym, .conv h.2.1.sym (h.1.dsubst1 .zero), .conv h.2.2.sym (h.1.dsubst1 .one)⟩
  | .empty, .unit, _, _, h | .empty, .bool, _, _, h | .empty, .nat, _, _, h
  | .empty, .sum _ _, _, _, h | .empty, .pi _ _, _, _, h | .empty, .sigma _ _, _, _, h | .empty, .pathP _ _ _, _, _, h
  | .unit, .empty, _, _, h | .unit, .bool, _, _, h | .unit, .nat, _, _, h
  | .unit, .sum _ _, _, _, h | .unit, .pi _ _, _, _, h | .unit, .sigma _ _, _, _, h | .unit, .pathP _ _ _, _, _, h
  | .bool, .empty, _, _, h | .bool, .unit, _, _, h | .bool, .nat, _, _, h
  | .bool, .sum _ _, _, _, h | .bool, .pi _ _, _, _, h | .bool, .sigma _ _, _, _, h | .bool, .pathP _ _ _, _, _, h
  | .nat, .empty, _, _, h | .nat, .unit, _, _, h | .nat, .bool, _, _, h
  | .nat, .sum _ _, _, _, h | .nat, .pi _ _, _, _, h | .nat, .sigma _ _, _, _, h | .nat, .pathP _ _ _, _, _, h
  | .sum _ _, .empty, _, _, h | .sum _ _, .unit, _, _, h | .sum _ _, .bool, _, _, h | .sum _ _, .nat, _, _, h
  | .sum _ _, .pi _ _, _, _, h | .sum _ _, .sigma _ _, _, _, h | .sum _ _, .pathP _ _ _, _, _, h
  | .pi _ _, .empty, _, _, h | .pi _ _, .unit, _, _, h | .pi _ _, .bool, _, _, h | .pi _ _, .nat, _, _, h
  | .pi _ _, .sum _ _, _, _, h | .pi _ _, .sigma _ _, _, _, h | .pi _ _, .pathP _ _ _, _, _, h
  | .sigma _ _, .empty, _, _, h | .sigma _ _, .unit, _, _, h | .sigma _ _, .bool, _, _, h | .sigma _ _, .nat, _, _, h
  | .sigma _ _, .sum _ _, _, _, h | .sigma _ _, .pi _ _, _, _, h | .sigma _ _, .pathP _ _ _, _, _, h
  | .pathP _ _ _, .empty, _, _, h | .pathP _ _ _, .unit, _, _, h | .pathP _ _ _, .bool, _, _, h | .pathP _ _ _, .nat, _, _, h
  | .pathP _ _ _, .sum _ _, _, _, h | .pathP _ _ _, .pi _ _, _, _, h | .pathP _ _ _, .sigma _ _, _, _, h => h

private theorem tyEqInj_trans {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B C : Ty d n} (hA : TyWf S Φ Γ A) (hC : TyWf S Φ Γ C)
    (h1 : TyEqInj S Φ Γ A B) (h2 : TyEqInj S Φ Γ B C) : TyEqInj S Φ Γ A C := by
  cases A <;> cases B <;> cases C
  all_goals first
    | exact trivial
    | exact tyEqInj_absurd h1 hA hC
    | exact tyEqInj_absurd h2 hA hC
    | exact ⟨.trans h1.1 h2.1, .trans h1.2 h2.2⟩
    | exact (match hA with
        | .pi hA1 _ => ⟨.trans h1.1 h2.1, .trans h1.2 (h2.2.ctxConv1 hA1 h1.1)⟩)
    | exact (match hA with
        | .sigma hA1 _ => ⟨.trans h1.1 h2.1, .trans h1.2 (h2.2.ctxConv1 hA1 h1.1)⟩)
    | exact ⟨.trans h1.1 h2.1,
        .trans h1.2.1 (.conv h2.2.1 (h1.1.dsubst1 .zero).sym),
        .trans h1.2.2 (.conv h2.2.2 (h1.1.dsubst1 .one).sym)⟩

private theorem TyEq.toInj {S : Sig} (hSig : SigWf S) :
    ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n},
      TyEq S Φ Γ A B → TyEqInj S Φ Γ A B
  | _, _, _, _, _, _, .refl hA => tyEqInj_refl hA
  | _, _, _, _, _, _, .sym h' =>
      let ⟨hA, hB⟩ := h'.tyWfs hSig
      tyEqInj_sym hA hB (h'.toInj hSig)
  | _, _, _, _, _, _, .trans h1 h2 =>
      tyEqInj_trans (h1.tyWfs hSig).1 (h2.tyWfs hSig).2 (h1.toInj hSig) (h2.toInj hSig)
  | _, _, _, _, _, _, .absurd hbot hA hB => tyEqInj_absurd hbot hA hB
  | _, _, _, _, _, _, .split hcov hA hB h1 h2 =>
      tyEqInj_split hcov hA hB (h1.toInj hSig) (h2.toInj hSig)
  | _, _, _, _, _, _, .sum hA hB => ⟨hA, hB⟩
  | _, _, _, _, _, _, .pi _ hA hB => ⟨hA, hB⟩
  | _, _, _, _, _, _, .sigma _ hA hB => ⟨hA, hB⟩
  | _, _, _, _, _, _, .pathP hA h0 h1 => ⟨hA, h0, h1⟩

theorem TyEq.sum_inj {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A1 B1 A2 B2 : Ty d n} (h : TyEq S Φ Γ (.sum A1 B1) (.sum A2 B2)) :
    TyEq S Φ Γ A1 A2 ∧ TyEq S Φ Γ B1 B2 :=
  h.toInj hSig

theorem TyEq.pi_inj {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A1 A2 : Ty d n} {B1 B2 : Ty d (n + 1)} (h : TyEq S Φ Γ (.pi A1 B1) (.pi A2 B2)) :
    TyEq S Φ Γ A1 A2 ∧ TyEq S Φ (.snoc Γ A1) B1 B2 :=
  h.toInj hSig

theorem TyEq.sigma_inj {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A1 A2 : Ty d n} {B1 B2 : Ty d (n + 1)} (h : TyEq S Φ Γ (.sigma A1 B1) (.sigma A2 B2)) :
    TyEq S Φ Γ A1 A2 ∧ TyEq S Φ (.snoc Γ A1) B1 B2 :=
  h.toInj hSig

theorem TyEq.pathP_inj {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A1 A2 : Ty (d + 1) n} {a0 a1 b0 b1 : Tm d n}
    (h : TyEq S Φ Γ (.pathP A1 a0 a1) (.pathP A2 b0 b1)) :
    TyEq S Φ.dshift Γ.dshift A1 A2 ∧
    TmEq S Φ Γ a0 b0 (A1.dsubst1 .zero) ∧
    TmEq S Φ Γ a1 b1 (A1.dsubst1 .one) :=
  h.toInj hSig

/-! ## 6. Term Typing Inversion & Derived Rules (`com_unit`, `succ_inj`, `inl_inj`, `inr_inj`) -/

private def HasTypeHead (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) : Tm d n → Ty d n → Prop
  | .var x, T => TyEq S Φ Γ (Γ.lookup x) T
  | .const c, T => ∃ decl, S.lookup c = some decl ∧ TyEq S Φ Γ decl.ty.closedShift T
  | .emptyRec C t, T =>
      TyWf S Φ (.snoc Γ .empty) C ∧ HasType S Φ Γ t .empty ∧ TyEq S Φ Γ (C.tsubst1 t) T
  | .tt, T => TyEq S Φ Γ .unit T
  | .true, T => TyEq S Φ Γ .bool T
  | .false, T => TyEq S Φ Γ .bool T
  | .boolRec C t u0 u1, T =>
      TyWf S Φ (.snoc Γ .bool) C ∧ HasType S Φ Γ t .bool ∧
      HasType S Φ Γ u0 (C.tsubst1 .true) ∧ HasType S Φ Γ u1 (C.tsubst1 .false) ∧
      TyEq S Φ Γ (C.tsubst1 t) T
  | .zero, T => TyEq S Φ Γ .nat T
  | .succ t, T => HasType S Φ Γ t .nat ∧ TyEq S Φ Γ .nat T
  | .natRec C z s t, T =>
      TyWf S Φ (.snoc Γ .nat) C ∧ HasType S Φ Γ z (C.tsubst1 .zero) ∧
      HasType S Φ (.snoc (.snoc Γ .nat) C) s (C.tsubst TSub.natStep) ∧
      HasType S Φ Γ t .nat ∧ TyEq S Φ Γ (C.tsubst1 t) T
  | .inl t, T =>
      ∃ A B, TyWf S Φ Γ A ∧ TyWf S Φ Γ B ∧ HasType S Φ Γ t A ∧ TyEq S Φ Γ (.sum A B) T
  | .inr u, T =>
      ∃ A B, TyWf S Φ Γ A ∧ TyWf S Φ Γ B ∧ HasType S Φ Γ u B ∧ TyEq S Φ Γ (.sum A B) T
  | .sumRec C u v t, T =>
      ∃ A B, TyWf S Φ Γ A ∧ TyWf S Φ Γ B ∧ TyWf S Φ (.snoc Γ (.sum A B)) C ∧
        HasType S Φ (.snoc Γ A) u (C.tsubst TSub.inlSub) ∧
        HasType S Φ (.snoc Γ B) v (C.tsubst TSub.inrSub) ∧
        HasType S Φ Γ t (.sum A B) ∧ TyEq S Φ Γ (C.tsubst1 t) T
  | .lam A t, T =>
      ∃ B, TyWf S Φ Γ A ∧ HasType S Φ (.snoc Γ A) t B ∧ TyEq S Φ Γ (.pi A B) T
  | .app f u, T =>
      ∃ A B, HasType S Φ Γ f (.pi A B) ∧ HasType S Φ Γ u A ∧ TyEq S Φ Γ (B.tsubst1 u) T
  | .pair t u, T =>
      ∃ A B, TyWf S Φ Γ A ∧ TyWf S Φ (.snoc Γ A) B ∧
        HasType S Φ Γ t A ∧ HasType S Φ Γ u (B.tsubst1 t) ∧ TyEq S Φ Γ (.sigma A B) T
  | .fst p, T => ∃ A B, HasType S Φ Γ p (.sigma A B) ∧ TyEq S Φ Γ A T
  | .snd p, T => ∃ A B, HasType S Φ Γ p (.sigma A B) ∧ TyEq S Φ Γ (B.tsubst1 (.fst p)) T
  | .plam t, T =>
      ∃ A a0 a1, TyWf S Φ.dshift Γ.dshift A ∧ HasType S Φ.dshift Γ.dshift t A ∧
        TmEq S Φ Γ (t.dsubst1 .zero) a0 (A.dsubst1 .zero) ∧
        TmEq S Φ Γ (t.dsubst1 .one) a1 (A.dsubst1 .one) ∧
        TyEq S Φ Γ (.pathP A a0 a1) T
  | .papp p r, T =>
      ∃ A a0 a1, HasType S Φ Γ p (.pathP A a0 a1) ∧ TyEq S Φ Γ (A.dsubst1 r) T
  | .abort, T => CofEntails Φ .cbot ∧ TyWf S Φ Γ T
  | .split φ t ψ u, T =>
      CofEntails Φ (.cor φ ψ) ∧ TyWf S Φ Γ T ∧
      HasType S (φ :: Φ) Γ t T ∧ HasType S (ψ :: Φ) Γ u T ∧
      TmEq S (φ :: ψ :: Φ) Γ t u T
  | .com A r r' φ t b, T =>
      TyWf S Φ.dshift Γ.dshift A ∧
      HasType S (φ.dshift :: Φ.dshift) Γ.dshift t A ∧
      HasType S Φ Γ b (A.dsubst1 r) ∧
      TmEq S (φ :: Φ) Γ (t.dsubst1 r) b (A.dsubst1 r) ∧
      TyEq S Φ Γ (A.dsubst1 r') T
  | .fhcom A r _ φ t b, T =>
      A.isDiscreteHead = true ∧ TyWf S Φ Γ A ∧
      HasType S (φ.dshift :: Φ.dshift) Γ.dshift t A.dshift ∧
      HasType S Φ Γ b A ∧
      TmEq S (φ :: Φ) Γ (t.dsubst1 r) b A ∧
      TyEq S Φ Γ A T
  | .ann t A, T => TyWf S Φ Γ A ∧ HasType S Φ Γ t A ∧ TyEq S Φ Γ A T

private theorem hasTypeHead_conv {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t : Tm d n} {T1 T2 : Ty d n} (h : HasTypeHead S Φ Γ t T1) (hT : TyEq S Φ Γ T1 T2) :
    HasTypeHead S Φ Γ t T2 := by
  cases t with
  | var _ => exact .trans h hT
  | const _ => let ⟨decl, hl, heq⟩ := h; exact ⟨decl, hl, .trans heq hT⟩
  | emptyRec _ _ => exact ⟨h.1, h.2.1, .trans h.2.2 hT⟩
  | tt => exact .trans h hT
  | true => exact .trans h hT
  | false => exact .trans h hT
  | boolRec _ _ _ _ => exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, .trans h.2.2.2.2 hT⟩
  | zero => exact .trans h hT
  | succ _ => exact ⟨h.1, .trans h.2 hT⟩
  | natRec _ _ _ _ => exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, .trans h.2.2.2.2 hT⟩
  | inl _ => let ⟨A, B, hA, hB, ht, heq⟩ := h; exact ⟨A, B, hA, hB, ht, .trans heq hT⟩
  | inr _ => let ⟨A, B, hA, hB, hu, heq⟩ := h; exact ⟨A, B, hA, hB, hu, .trans heq hT⟩
  | sumRec _ _ _ _ =>
      let ⟨A, B, hA, hB, hC, hu, hv, ht, heq⟩ := h
      exact ⟨A, B, hA, hB, hC, hu, hv, ht, .trans heq hT⟩
  | lam _ _ => let ⟨B, hA, ht, heq⟩ := h; exact ⟨B, hA, ht, .trans heq hT⟩
  | app _ _ => let ⟨A, B, hf, hu, heq⟩ := h; exact ⟨A, B, hf, hu, .trans heq hT⟩
  | pair _ _ => let ⟨A, B, hA, hB, ht, hu, heq⟩ := h; exact ⟨A, B, hA, hB, ht, hu, .trans heq hT⟩
  | fst _ => let ⟨A, B, hp, heq⟩ := h; exact ⟨A, B, hp, .trans heq hT⟩
  | snd _ => let ⟨A, B, hp, heq⟩ := h; exact ⟨A, B, hp, .trans heq hT⟩
  | plam _ =>
      let ⟨A, a0, a1, hA, ht, h0, h1, heq⟩ := h
      exact ⟨A, a0, a1, hA, ht, h0, h1, .trans heq hT⟩
  | papp _ _ => let ⟨A, a0, a1, hp, heq⟩ := h; exact ⟨A, a0, a1, hp, .trans heq hT⟩
  | abort => exact ⟨h.1, (hT.tyWfs hSig).2⟩
  | split _ _ _ _ =>
      exact ⟨h.1, (hT.tyWfs hSig).2, .conv h.2.2.1 (hT.faceCons _),
        .conv h.2.2.2.1 (hT.faceCons _), .conv h.2.2.2.2 ((hT.faceCons _).faceCons _)⟩
  | com _ _ _ _ _ _ => exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, .trans h.2.2.2.2 hT⟩
  | fhcom _ _ _ _ _ _ => exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, .trans h.2.2.2.2.2 hT⟩
  | ann _ _ => exact ⟨h.1, h.2.1, .trans h.2.2 hT⟩

private theorem HasType.toHead {S : Sig} (hSig : SigWf S) :
    ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {T : Ty d n},
      HasType S Φ Γ t T → HasTypeHead S Φ Γ t T
  | _, _, _, _, _, _, .var hΓ x => .refl (hΓ.lookup_tyWf x)
  | _, _, _, _, _, _, .const hΓ hc => ⟨_, hc, .refl ((hSig.lookup_tyWf hc).closedShift hΓ)⟩
  | _, _, _, _, _, _, .emptyRec hC ht => ⟨hC, ht, .refl (hC.tsubst1 ht.ctxWf ht)⟩
  | _, _, _, _, _, _, .tt hΓ => .refl (.unit hΓ)
  | _, _, _, _, _, _, .true hΓ => .refl (.bool hΓ)
  | _, _, _, _, _, _, .false hΓ => .refl (.bool hΓ)
  | _, _, _, _, _, _, .boolRec hC ht h0 h1 => ⟨hC, ht, h0, h1, .refl (hC.tsubst1 ht.ctxWf ht)⟩
  | _, _, _, _, _, _, .zero hΓ => .refl (.nat hΓ)
  | _, _, _, _, _, _, .succ ht => ⟨ht, .refl (.nat ht.ctxWf)⟩
  | _, _, _, _, _, _, .natRec hC hz hs ht => ⟨hC, hz, hs, ht, .refl (hC.tsubst1 ht.ctxWf ht)⟩
  | _, _, _, _, _, _, .inl hA hB ht => ⟨_, _, hA, hB, ht, .refl (.sum hA hB)⟩
  | _, _, _, _, _, _, .inr hA hB hu => ⟨_, _, hA, hB, hu, .refl (.sum hA hB)⟩
  | _, _, _, _, _, _, .sumRec hA hB hC hu hv ht =>
      ⟨_, _, hA, hB, hC, hu, hv, ht, .refl (hC.tsubst1 ht.ctxWf ht)⟩
  | _, _, _, _, _, _, .lam hA ht => ⟨_, hA, ht, .refl (.pi hA (ht.tyWf hSig))⟩
  | _, _, _, _, _, _, .app hf hu =>
      ⟨_, _, hf, hu, .refl (((hf.tyWf hSig).inv_pi).2.tsubst1 hu.ctxWf hu)⟩
  | _, _, _, _, _, _, .pair hA hB ht hu => ⟨_, _, hA, hB, ht, hu, .refl (.sigma hA hB)⟩
  | _, _, _, _, _, _, .fst hp => ⟨_, _, hp, .refl ((hp.tyWf hSig).inv_sigma).1⟩
  | _, _, _, _, _, _, .snd hp =>
      ⟨_, _, hp, .refl (((hp.tyWf hSig).inv_sigma).2.tsubst1 hp.ctxWf (.fst hp))⟩
  | _, _, _, _, _, _, .plam hA ht h0 h1 =>
      ⟨_, _, _, hA, ht, h0, h1, .refl (.pathP hA (h0.presup hSig).2.1 (h1.presup hSig).2.1)⟩
  | _, _, _, _, _, _, .papp hp r =>
      ⟨_, _, _, hp, .refl (((hp.tyWf hSig).inv_pathP).1.dsubst1 r)⟩
  | _, _, _, _, _, _, .abort hbot hA => ⟨hbot, hA⟩
  | _, _, _, _, _, _, .split hcov hA ht hu hov => ⟨hcov, hA, ht, hu, hov⟩
  | _, _, _, _, _, _, .com hA ht hb hcap => ⟨hA, ht, hb, hcap, .refl (hA.dsubst1 _)⟩
  | _, _, _, _, _, _, .fhcom hd hA ht hb hcap => ⟨hd, hA, ht, hb, hcap, .refl hA⟩
  | _, _, _, _, _, _, .ann hA ht => ⟨hA, ht, .refl hA⟩
  | _, _, _, _, _, _, .conv ht hAB => hasTypeHead_conv hSig (ht.toHead hSig) hAB

theorem HasType.inv_var {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {x : Fin n} {T : Ty d n} (h : HasType S Φ Γ (.var x) T) : TyEq S Φ Γ (Γ.lookup x) T :=
  h.toHead hSig

theorem HasType.inv_const {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {c : DeclId} {T : Ty d n} (h : HasType S Φ Γ (.const c) T) :
    ∃ decl, S.lookup c = some decl ∧ TyEq S Φ Γ decl.ty.closedShift T :=
  h.toHead hSig

theorem HasType.inv_ann {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t : Tm d n} {A T : Ty d n} (h : HasType S Φ Γ (.ann t A) T) :
    TyWf S Φ Γ A ∧ HasType S Φ Γ t A ∧ TyEq S Φ Γ A T :=
  h.toHead hSig

theorem HasType.inv_lam {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {t : Tm d (n + 1)} {T : Ty d n} (h : HasType S Φ Γ (.lam A t) T) :
    ∃ B, TyWf S Φ Γ A ∧ HasType S Φ (.snoc Γ A) t B ∧ TyEq S Φ Γ (.pi A B) T :=
  h.toHead hSig

theorem HasType.inv_app {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {f u : Tm d n} {T : Ty d n} (h : HasType S Φ Γ (.app f u) T) :
    ∃ A B, HasType S Φ Γ f (.pi A B) ∧ HasType S Φ Γ u A ∧ TyEq S Φ Γ (B.tsubst1 u) T :=
  h.toHead hSig

theorem HasType.inv_pair {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t u : Tm d n} {T : Ty d n} (h : HasType S Φ Γ (.pair t u) T) :
    ∃ A B, TyWf S Φ Γ A ∧ TyWf S Φ (.snoc Γ A) B ∧
      HasType S Φ Γ t A ∧ HasType S Φ Γ u (B.tsubst1 t) ∧ TyEq S Φ Γ (.sigma A B) T :=
  h.toHead hSig

theorem HasType.inv_fst {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {p : Tm d n} {T : Ty d n} (h : HasType S Φ Γ (.fst p) T) :
    ∃ A B, HasType S Φ Γ p (.sigma A B) ∧ TyEq S Φ Γ A T :=
  h.toHead hSig

theorem HasType.inv_snd {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {p : Tm d n} {T : Ty d n} (h : HasType S Φ Γ (.snd p) T) :
    ∃ A B, HasType S Φ Γ p (.sigma A B) ∧ TyEq S Φ Γ (B.tsubst1 (.fst p)) T :=
  h.toHead hSig

theorem HasType.inv_inl {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t : Tm d n} {T : Ty d n} (h : HasType S Φ Γ (.inl t) T) :
    ∃ A B, TyWf S Φ Γ A ∧ TyWf S Φ Γ B ∧ HasType S Φ Γ t A ∧ TyEq S Φ Γ (.sum A B) T :=
  h.toHead hSig

theorem HasType.inv_inr {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {u : Tm d n} {T : Ty d n} (h : HasType S Φ Γ (.inr u) T) :
    ∃ A B, TyWf S Φ Γ A ∧ TyWf S Φ Γ B ∧ HasType S Φ Γ u B ∧ TyEq S Φ Γ (.sum A B) T :=
  h.toHead hSig

theorem HasType.inv_plam {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t : Tm (d + 1) n} {T : Ty d n} (h : HasType S Φ Γ (.plam t) T) :
    ∃ A a0 a1, TyWf S Φ.dshift Γ.dshift A ∧ HasType S Φ.dshift Γ.dshift t A ∧
      TmEq S Φ Γ (t.dsubst1 .zero) a0 (A.dsubst1 .zero) ∧
      TmEq S Φ Γ (t.dsubst1 .one) a1 (A.dsubst1 .one) ∧
      TyEq S Φ Γ (.pathP A a0 a1) T :=
  h.toHead hSig

theorem HasType.inv_papp {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {p : Tm d n} {r : Dim d} {T : Ty d n} (h : HasType S Φ Γ (.papp p r) T) :
    ∃ A a0 a1, HasType S Φ Γ p (.pathP A a0 a1) ∧ TyEq S Φ Γ (A.dsubst1 r) T :=
  h.toHead hSig

theorem HasType.inv_emptyRec {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {C : Ty d (n + 1)} {t : Tm d n} {T : Ty d n} (h : HasType S Φ Γ (.emptyRec C t) T) :
    TyWf S Φ (.snoc Γ .empty) C ∧ HasType S Φ Γ t .empty ∧ TyEq S Φ Γ (C.tsubst1 t) T :=
  h.toHead hSig

theorem HasType.inv_boolRec {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {C : Ty d (n + 1)} {t u0 u1 : Tm d n} {T : Ty d n} (h : HasType S Φ Γ (.boolRec C t u0 u1) T) :
    TyWf S Φ (.snoc Γ .bool) C ∧ HasType S Φ Γ t .bool ∧
    HasType S Φ Γ u0 (C.tsubst1 .true) ∧ HasType S Φ Γ u1 (C.tsubst1 .false) ∧
    TyEq S Φ Γ (C.tsubst1 t) T :=
  h.toHead hSig

theorem HasType.inv_natRec {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {C : Ty d (n + 1)} {z : Tm d n} {s : Tm d (n + 2)} {t : Tm d n} {T : Ty d n}
    (h : HasType S Φ Γ (.natRec C z s t) T) :
    TyWf S Φ (.snoc Γ .nat) C ∧ HasType S Φ Γ z (C.tsubst1 .zero) ∧
    HasType S Φ (.snoc (.snoc Γ .nat) C) s (C.tsubst TSub.natStep) ∧
    HasType S Φ Γ t .nat ∧ TyEq S Φ Γ (C.tsubst1 t) T :=
  h.toHead hSig

theorem HasType.inv_sumRec {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {C : Ty d (n + 1)} {u v : Tm d (n + 1)} {t : Tm d n} {T : Ty d n}
    (h : HasType S Φ Γ (.sumRec C u v t) T) :
    ∃ A B, TyWf S Φ Γ A ∧ TyWf S Φ Γ B ∧ TyWf S Φ (.snoc Γ (.sum A B)) C ∧
      HasType S Φ (.snoc Γ A) u (C.tsubst TSub.inlSub) ∧
      HasType S Φ (.snoc Γ B) v (C.tsubst TSub.inrSub) ∧
      HasType S Φ Γ t (.sum A B) ∧ TyEq S Φ Γ (C.tsubst1 t) T :=
  h.toHead hSig

theorem HasType.inv_succ {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t : Tm d n} {T : Ty d n} (h : HasType S Φ Γ (.succ t) T) :
    HasType S Φ Γ t .nat ∧ TyEq S Φ Γ .nat T :=
  h.toHead hSig

theorem HasType.inv_abort {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {T : Ty d n} (h : HasType S Φ Γ .abort T) :
    CofEntails Φ .cbot ∧ TyWf S Φ Γ T :=
  h.toHead hSig

theorem HasType.inv_split {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {φ ψ : Cof d} {t u : Tm d n} {T : Ty d n} (h : HasType S Φ Γ (.split φ t ψ u) T) :
    CofEntails Φ (.cor φ ψ) ∧ TyWf S Φ Γ T ∧
    HasType S (φ :: Φ) Γ t T ∧ HasType S (ψ :: Φ) Γ u T ∧
    TmEq S (φ :: ψ :: Φ) Γ t u T :=
  h.toHead hSig

theorem HasType.inv_com {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n} {T : Ty d n}
    (h : HasType S Φ Γ (.com A r r' φ t b) T) :
    TyWf S Φ.dshift Γ.dshift A ∧
    HasType S (φ.dshift :: Φ.dshift) Γ.dshift t A ∧
    HasType S Φ Γ b (A.dsubst1 r) ∧
    TmEq S (φ :: Φ) Γ (t.dsubst1 r) b (A.dsubst1 r) ∧
    TyEq S Φ Γ (A.dsubst1 r') T :=
  h.toHead hSig

theorem HasType.inv_fhcom {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n} {T : Ty d n}
    (h : HasType S Φ Γ (.fhcom A r r' φ t b) T) :
    A.isDiscreteHead = Bool.true ∧ TyWf S Φ Γ A ∧
    HasType S (φ.dshift :: Φ.dshift) Γ.dshift t A.dshift ∧
    HasType S Φ Γ b A ∧
    TmEq S (φ :: Φ) Γ (t.dsubst1 r) b A ∧
    TyEq S Φ Γ A T :=
  h.toHead hSig

/-! ### Derived Kan & Constructor Injectivity Rules -/

/-- `com` at `Unit` reduces to `tt` by `unit_eta`. -/
theorem TmEq.com_unit {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (ht : HasType S (φ.dshift :: Φ.dshift) Γ.dshift t .unit)
    (hb : HasType S Φ Γ b .unit)
    (hcap : TmEq S (φ :: Φ) Γ (t.dsubst1 r) b .unit) :
    TmEq S Φ Γ (.com .unit r r' φ t b) .tt .unit :=
  .unit_eta (.com (.unit hb.ctxWf.dshift) ht hb hcap) (.tt hb.ctxWf)

/-- Constructor injectivity for `Nat.succ` (derived via `natRec` predecessor). -/
theorem TmEq.succ_inj {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t u : Tm d n} (h : TmEq S Φ Γ (.succ t) (.succ u) .nat) :
    TmEq S Φ Γ t u .nat := by
  let ⟨ht', hu', _⟩ := h.presup hSig
  let ⟨ht, _⟩ := ht'.inv_succ hSig
  let ⟨hu, _⟩ := hu'.inv_succ hSig
  have hΓ := ht.ctxWf
  have hC : TyWf S Φ (.snoc Γ .nat) .nat := .nat (.snoc hΓ (.nat hΓ))
  have hz : HasType S Φ Γ .zero (Ty.nat.tsubst1 .zero) := .zero hΓ
  have hs : HasType S Φ (.snoc (.snoc Γ .nat) .nat) (.var 1) (Ty.nat.tsubst TSub.natStep) :=
    .var (.snoc (.snoc hΓ (.nat hΓ)) hC) 1
  have h1 : TmEq S Φ Γ (.natRec .nat .zero (.var 1) (.succ t)) t .nat :=
    .natRec_succ hC hz hs ht
  have h2 : TmEq S Φ Γ (.natRec .nat .zero (.var 1) (.succ u)) u .nat :=
    .natRec_succ hC hz hs hu
  have hcong : TmEq S Φ Γ (.natRec .nat .zero (.var 1) (.succ t)) (.natRec .nat .zero (.var 1) (.succ u)) .nat :=
    .natRec_cong hC (.refl hC) (.refl hz) (.refl hs) h
  exact .trans h1.sym (.trans hcong h2)

/-- Constructor injectivity for `Sum.inl` (derived via `sumRec` projection). -/
theorem TmEq.inl_inj {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B : Ty d n} {t u : Tm d n} (h : TmEq S Φ Γ (.inl t) (.inl u) (.sum A B)) :
    TmEq S Φ Γ t u A := by
  let ⟨ht', hu', hAB⟩ := h.presup hSig
  let ⟨hA, hB⟩ := hAB.inv_sum
  let ⟨_, _, _, _, ht0, hEq1⟩ := ht'.inv_inl hSig
  let ⟨_, _, _, _, hu0, hEq2⟩ := hu'.inv_inl hSig
  have ht : HasType S Φ Γ t A := .conv ht0 (hEq1.sum_inj hSig).1
  have hu : HasType S Φ Γ u A := .conv hu0 (hEq2.sum_inj hSig).1
  have hΓ := hA.ctxWf
  have hC : TyWf S Φ (.snoc Γ (.sum A B)) A.tshift := TyWf.tshift hΓ (.sum hA hB) hA
  have hInlTy : A.tshift.tsubst TSub.inlSub = A.tshift := by
    rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift A
  have hInrTy : A.tshift.tsubst TSub.inrSub = A.tshift := by
    rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift A
  have hSubTy : ∀ w : Tm d n, A.tshift.tsubst1 w = A := fun w => by
    rw [Ty.tshift, Ty.tsubst1, Ty.tsubst_tren]; exact Ty.tsubst_id A
  have hvL : HasType S Φ (.snoc Γ A) (.var 0) (A.tshift.tsubst TSub.inlSub) := by
    rw [hInlTy]; exact .var (.snoc hΓ hA) 0
  have hvR : HasType S Φ (.snoc Γ B) t.tshift (A.tshift.tsubst TSub.inrSub) := by
    rw [hInrTy]; exact ht.tshift hΓ hB
  have h1 : TmEq S Φ Γ (.sumRec A.tshift (.var 0) t.tshift (.inl t)) t A := by
    have hr := TmEq.sumRec_inl hA hB hC hvL hvR ht
    rw [hSubTy] at hr; exact hr
  have h2 : TmEq S Φ Γ (.sumRec A.tshift (.var 0) t.tshift (.inl u)) u A := by
    have hr := TmEq.sumRec_inl hA hB hC hvL hvR hu
    rw [hSubTy] at hr; exact hr
  have hcong : TmEq S Φ Γ (.sumRec A.tshift (.var 0) t.tshift (.inl t))
      (.sumRec A.tshift (.var 0) t.tshift (.inl u)) A := by
    have hr := TmEq.sumRec_cong hA hB (.refl hC) (.refl hvL) (.refl hvR) h
    rw [hSubTy] at hr; exact hr
  exact .trans h1.sym (.trans hcong h2)

/-- Constructor injectivity for `Sum.inr` (derived via `sumRec` projection). -/
theorem TmEq.inr_inj {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B : Ty d n} {t u : Tm d n} (h : TmEq S Φ Γ (.inr t) (.inr u) (.sum A B)) :
    TmEq S Φ Γ t u B := by
  let ⟨ht', hu', hAB⟩ := h.presup hSig
  let ⟨hA, hB⟩ := hAB.inv_sum
  let ⟨_, _, _, _, ht0, hEq1⟩ := ht'.inv_inr hSig
  let ⟨_, _, _, _, hu0, hEq2⟩ := hu'.inv_inr hSig
  have ht : HasType S Φ Γ t B := .conv ht0 (hEq1.sum_inj hSig).2
  have hu : HasType S Φ Γ u B := .conv hu0 (hEq2.sum_inj hSig).2
  have hΓ := hA.ctxWf
  have hC : TyWf S Φ (.snoc Γ (.sum A B)) B.tshift := TyWf.tshift hΓ (.sum hA hB) hB
  have hInlTy : B.tshift.tsubst TSub.inlSub = B.tshift := by
    rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift B
  have hInrTy : B.tshift.tsubst TSub.inrSub = B.tshift := by
    rw [Ty.tshift, Ty.tsubst_tren]; exact Ty.tsubst_ofRen TRen.shift B
  have hSubTy : ∀ w : Tm d n, B.tshift.tsubst1 w = B := fun w => by
    rw [Ty.tshift, Ty.tsubst1, Ty.tsubst_tren]; exact Ty.tsubst_id B
  have hvL : HasType S Φ (.snoc Γ A) t.tshift (B.tshift.tsubst TSub.inlSub) := by
    rw [hInlTy]; exact ht.tshift hΓ hA
  have hvR : HasType S Φ (.snoc Γ B) (.var 0) (B.tshift.tsubst TSub.inrSub) := by
    rw [hInrTy]; exact .var (.snoc hΓ hB) 0
  have h1 : TmEq S Φ Γ (.sumRec B.tshift t.tshift (.var 0) (.inr t)) t B := by
    have hr := TmEq.sumRec_inr hA hB hC hvL hvR ht
    rw [hSubTy] at hr; exact hr
  have h2 : TmEq S Φ Γ (.sumRec B.tshift t.tshift (.var 0) (.inr u)) u B := by
    have hr := TmEq.sumRec_inr hA hB hC hvL hvR hu
    rw [hSubTy] at hr; exact hr
  have hcong : TmEq S Φ Γ (.sumRec B.tshift t.tshift (.var 0) (.inr t))
      (.sumRec B.tshift t.tshift (.var 0) (.inr u)) B := by
    have hr := TmEq.sumRec_cong hA hB (.refl hC) (.refl hvL) (.refl hvR) h
    rw [hSubTy] at hr; exact hr
  exact .trans h1.sym (.trans hcong h2)

end Feijoa.Rules
