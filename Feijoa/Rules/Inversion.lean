import Feijoa.Rules.Stability

/-!
# Fragment `F1` Context Conversion, Functionality, Presupposition, and Inversion (`Feijoa.Rules.Inversion`)

Derives the core metatheoretic lemmas of Fragment `F1` directly from
`Feijoa.Rules.Judgments` and `Feijoa.Rules.Stability` (zero extra axioms,
strictly `[propext, Quot.sound]`):
1. Context well-formedness presupposition (`ctxWf`).
2. One-step context conversion (`ctxConv1`) via `Stability.tsubst`.
3. Parallel & single substitution functionality (`TyWf.tsubst_cong`, `HasType.tsubst_cong`,
   `TyEq.tsubst1_cong`).
4. Full presupposition (`SigWf S → HasType → TyWf`, `TyEq → TyWf ∧ TyWf`,
   `TmEq → HasType ∧ HasType`).
5. Type-former injectivity (`TyEq.sum_inj`, `TyEq.pi_inj`, `TyEq.sigma_inj`, `TyEq.pathP_inj`).
6. Term typing inversion (`HasType.inv_*`) used by `Feijoa.Kernel` subject reduction.
-/

namespace Feijoa.Rules

open Feijoa.Syntax

/-! ## 1. Context Well-Formedness Presupposition -/

mutual
  theorem TyWf.ctxWf {S : Sig} {d n : Nat} {Γ : Ctx d n} {A : Ty d n} (h : TyWf S Γ A) :
      CtxWf S Γ := by
    match h with
    | .empty hΓ => exact hΓ
    | .unit hΓ => exact hΓ
    | .bool hΓ => exact hΓ
    | .nat hΓ => exact hΓ
    | .sum hA _ => exact hA.ctxWf
    | .pi hA _ => exact hA.ctxWf
    | .sigma hA _ => exact hA.ctxWf
    | .pathP _ ha0 _ => exact ha0.ctxWf
  termination_by structural h

  theorem HasType.ctxWf {S : Sig} {d n : Nat} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n}
      (h : HasType S Γ t A) : CtxWf S Γ := by
    match h with
    | .var hΓ _ => exact hΓ
    | .const hΓ _ => exact hΓ
    | .emptyRec _ ht => exact ht.ctxWf
    | .tt hΓ => exact hΓ
    | .true hΓ => exact hΓ
    | .false hΓ => exact hΓ
    | .boolRec _ ht _ _ => exact ht.ctxWf
    | .zero hΓ => exact hΓ
    | .succ ht => exact ht.ctxWf
    | .natRec _ _ _ ht => exact ht.ctxWf
    | .inl hA _ _ => exact hA.ctxWf
    | .inr hA _ _ => exact hA.ctxWf
    | .sumRec hA _ _ _ _ _ => exact hA.ctxWf
    | .lam hA _ => exact hA.ctxWf
    | .app hf _ => exact hf.ctxWf
    | .pair hA _ _ _ => exact hA.ctxWf
    | .fst hp => exact hp.ctxWf
    | .snd hp => exact hp.ctxWf
    | .plam _ _ h0 _ => exact h0.ctxWf
    | .papp hp _ => exact hp.ctxWf
    | .ann hA _ => exact hA.ctxWf
    | .conv ht _ => exact ht.ctxWf
  termination_by structural h

  theorem TyEq.ctxWf {S : Sig} {d n : Nat} {Γ : Ctx d n} {A B : Ty d n} (h : TyEq S Γ A B) :
      CtxWf S Γ := by
    match h with
    | .refl hA => exact hA.ctxWf
    | .sym h' => exact h'.ctxWf
    | .trans h1 _ => exact h1.ctxWf
    | .sum hA _ => exact hA.ctxWf
    | .pi hAwf _ _ => exact hAwf.ctxWf
    | .sigma hAwf _ _ => exact hAwf.ctxWf
    | .pathP _ h0 _ => exact h0.ctxWf
  termination_by structural h

  theorem TmEq.ctxWf {S : Sig} {d n : Nat} {Γ : Ctx d n} {t u : Tm d n} {A : Ty d n}
      (h : TmEq S Γ t u A) : CtxWf S Γ := by
    match h with
    | .refl ht => exact ht.ctxWf
    | .sym h' => exact h'.ctxWf
    | .trans h1 _ => exact h1.ctxWf
    | .conv h' _ => exact h'.ctxWf
    | .const_delta hΓ _ => exact hΓ
    | .ann_beta hA _ => exact hA.ctxWf
    | .unit_eta ht _ => exact ht.ctxWf
    | .boolRec_true _ h0 _ => exact h0.ctxWf
    | .boolRec_false _ h0 _ => exact h0.ctxWf
    | .natRec_zero _ hz _ => exact hz.ctxWf
    | .natRec_succ _ hz _ _ => exact hz.ctxWf
    | .sumRec_inl hA _ _ _ _ _ => exact hA.ctxWf
    | .sumRec_inr hA _ _ _ _ _ => exact hA.ctxWf
    | .pi_beta hA _ _ => exact hA.ctxWf
    | .pi_eta hA _ _ _ => exact hA.ctxWf
    | .sigma_fst_beta hA _ _ _ => exact hA.ctxWf
    | .sigma_snd_beta hA _ _ _ => exact hA.ctxWf
    | .sigma_eta hp _ _ _ => exact hp.ctxWf
    | .papp_plam _ _ _ h0 _ => exact h0.ctxWf
    | .papp_zero hp => exact hp.ctxWf
    | .papp_one hp => exact hp.ctxWf
    | .pathP_eta hp _ _ => exact hp.ctxWf
    | .emptyRec_cong _ ht => exact ht.ctxWf
    | .boolRec_cong _ ht _ _ => exact ht.ctxWf
    | .succ_cong ht => exact ht.ctxWf
    | .natRec_cong _ _ hz _ _ => exact hz.ctxWf
    | .inl_cong hA _ _ => exact hA.ctxWf
    | .inr_cong hA _ _ => exact hA.ctxWf
    | .sumRec_cong hA _ _ _ _ _ => exact hA.ctxWf
    | .lam_cong hAwf _ _ => exact hAwf.ctxWf
    | .app_cong hf _ => exact hf.ctxWf
    | .pair_cong hA _ _ _ => exact hA.ctxWf
    | .fst_cong hp => exact hp.ctxWf
    | .snd_cong hp => exact hp.ctxWf
    | .plam_cong _ _ h0 _ => exact h0.ctxWf
    | .papp_cong _ hp => exact hp.ctxWf
    | .ann_cong hA _ => exact hA.ctxWf
  termination_by structural h
end

theorem CtxWf.inv_snoc {S : Sig} {d n : Nat} {Γ : Ctx d n} {A : Ty d n} :
    CtxWf S (.snoc Γ A) → CtxWf S Γ ∧ TyWf S Γ A
  | .snoc hΓ hA => ⟨hΓ, hA⟩

theorem CtxWf.lookup_tyWf {S : Sig} {d : Nat} :
    ∀ {n : Nat} {Γ : Ctx d n}, CtxWf S Γ → (x : Fin n) → TyWf S Γ (Γ.lookup x)
  | _ + 1, .snoc _ _, .snoc hΓ hA, ⟨0, _⟩ => TyWf.tshift hΓ hA hA
  | _ + 1, .snoc _ _, .snoc hΓ hA, ⟨k + 1, hk⟩ =>
      TyWf.tshift hΓ hA (hΓ.lookup_tyWf ⟨k, Nat.lt_of_succ_lt_succ hk⟩)

/-! ## 2. One-Step Context Conversion & Shift Corollaries -/

theorem SubValid.ctxConv1 {S : Sig} {d n : Nat} {Γ : Ctx d n} {A A' : Ty d n}
    (hΓ : CtxWf S Γ) (hA' : TyWf S Γ A') (hEq : TyEq S Γ A' A) :
    SubValid S (.snoc Γ A') (.snoc Γ A) TSub.id := by
  intro x
  refine Fin.cases ?_ (fun j => ?_) x
  · change HasType S (.snoc Γ A') (.var 0) (A.tshift.tsubst TSub.id)
    rw [Ty.tsubst_id]
    have hv : HasType S (.snoc Γ A') (.var 0) A'.tshift := .var (.snoc hΓ hA') 0
    have hEq' : TyEq S (.snoc Γ A') A'.tshift A.tshift :=
      hEq.tren (.snoc hΓ hA') (RenValid.shift Γ A')
    exact .conv hv hEq'
  · change HasType S (.snoc Γ A') (.var j.succ) ((Γ.lookup j).tshift.tsubst TSub.id)
    rw [Ty.tsubst_id]
    exact .var (.snoc hΓ hA') j.succ

theorem TyWf.ctxConv1 {S : Sig} {d n : Nat} {Γ : Ctx d n} {A A' : Ty d n} {B : Ty d (n + 1)}
    (hB : TyWf S (.snoc Γ A) B) (hA' : TyWf S Γ A') (hEq : TyEq S Γ A' A) :
    TyWf S (.snoc Γ A') B := by
  have h := hB.tsubst (.snoc hA'.ctxWf hA') (SubValid.ctxConv1 hA'.ctxWf hA' hEq)
  rw [Ty.tsubst_id] at h
  exact h

theorem HasType.ctxConv1 {S : Sig} {d n : Nat} {Γ : Ctx d n} {A A' : Ty d n}
    {t : Tm d (n + 1)} {B : Ty d (n + 1)}
    (ht : HasType S (.snoc Γ A) t B) (hA' : TyWf S Γ A') (hEq : TyEq S Γ A' A) :
    HasType S (.snoc Γ A') t B := by
  have h := ht.tsubst (.snoc hA'.ctxWf hA') (SubValid.ctxConv1 hA'.ctxWf hA' hEq)
  rw [Tm.tsubst_id, Ty.tsubst_id] at h
  exact h

theorem TyEq.ctxConv1 {S : Sig} {d n : Nat} {Γ : Ctx d n} {A A' : Ty d n}
    {B B' : Ty d (n + 1)}
    (hB : TyEq S (.snoc Γ A) B B') (hA' : TyWf S Γ A') (hEq : TyEq S Γ A' A) :
    TyEq S (.snoc Γ A') B B' := by
  have h := hB.tsubst (.snoc hA'.ctxWf hA') (SubValid.ctxConv1 hA'.ctxWf hA' hEq)
  rw [Ty.tsubst_id, Ty.tsubst_id] at h
  exact h

theorem TmEq.ctxConv1 {S : Sig} {d n : Nat} {Γ : Ctx d n} {A A' : Ty d n}
    {t u : Tm d (n + 1)} {B : Ty d (n + 1)}
    (h : TmEq S (.snoc Γ A) t u B) (hA' : TyWf S Γ A') (hEq : TyEq S Γ A' A) :
    TmEq S (.snoc Γ A') t u B := by
  have h' := h.tsubst (.snoc hA'.ctxWf hA') (SubValid.ctxConv1 hA'.ctxWf hA' hEq)
  rw [Tm.tsubst_id, Tm.tsubst_id, Ty.tsubst_id] at h'
  exact h'

theorem TyEq.tshift {S : Sig} {d n : Nat} {Γ : Ctx d n} {A B B' : Ty d n}
    (hΓ : CtxWf S Γ) (hA : TyWf S Γ A) (hB : TyEq S Γ B B') :
    TyEq S (.snoc Γ A) B.tshift B'.tshift :=
  hB.tren (.snoc hΓ hA) (RenValid.shift Γ A)

theorem TyEq.dsubst1 {S : Sig} {d n : Nat} {Γ : Ctx d n} {A A' : Ty (d + 1) n}
    (h : TyEq S Γ.dshift A A') (r : Dim d) : TyEq S Γ (A.dsubst1 r) (A'.dsubst1 r) := by
  have h' := h.dsubst (DSub.single r)
  simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id] at h'
  exact h'

theorem TyEq.tsubst1 {S : Sig} {d n : Nat} {Γ : Ctx d n} {A : Ty d n} {B B' : Ty d (n + 1)}
    {u : Tm d n} (hΓ : CtxWf S Γ) (hB : TyEq S (.snoc Γ A) B B') (hu : HasType S Γ u A) :
    TyEq S Γ (B.tsubst1 u) (B'.tsubst1 u) :=
  hB.tsubst hΓ (SubValid.single hΓ hu)

/-! ## 3. Parallel & Single Substitution Functionality (`tsubst_cong`, `tsubst1_cong`) -/

/-- Pointwise judgmental equality of two parallel term substitutions `γ, γ' : Δ → Γ`. -/
def SubEq (S : Sig) {d m n : Nat} (Δ : Ctx d m) (Γ : Ctx d n) (γ γ' : TSub d m n) : Prop :=
  ∀ x : Fin n, TmEq S Δ (γ x) (γ' x) ((Γ.lookup x).tsubst γ)

theorem SubEq.lift {S : Sig} {d m n : Nat} {Δ : Ctx d m} {Γ : Ctx d n} {γ γ' : TSub d m n}
    (hΔ : CtxWf S Δ) (hEq : SubEq S Δ Γ γ γ') (A : Ty d n) (hAγ : TyWf S Δ (A.tsubst γ)) :
    SubEq S (.snoc Δ (A.tsubst γ)) (.snoc Γ A) (TSub.lift γ) (TSub.lift γ') := by
  intro x
  refine Fin.cases ?_ (fun j => ?_) x
  · simp only [Ctx.lookup_zero, TSub.lift, Fin.cases_zero, ← Ty.tshift_tsubst]
    exact TmEq.refl (.var (.snoc hΔ hAγ) 0)
  · simp only [Ctx.lookup_succ, TSub.lift, Fin.cases_succ, ← Ty.tshift_tsubst]
    exact (hEq j).tren (.snoc hΔ hAγ) (RenValid.shift Δ (A.tsubst γ))

theorem SubEq.dshift {S : Sig} {d m n : Nat} {Δ : Ctx d m} {Γ : Ctx d n} {γ γ' : TSub d m n}
    (hEq : SubEq S Δ Γ γ γ') : SubEq S Δ.dshift Γ.dshift (TSub.dshift γ) (TSub.dshift γ') := by
  intro x
  simp only [Ctx.dshift, Ctx.lookup_dsubst, TSub.dshift, ← Ty.tsubst_dsubst_comm]
  exact (hEq x).dsubst DSub.shift

theorem SubEq.single {S : Sig} {d n : Nat} {Γ : Ctx d n} {A : Ty d n} {u u' : Tm d n}
    (hΓ : CtxWf S Γ) (hu : TmEq S Γ u u' A) :
    SubEq S Γ (.snoc Γ A) (TSub.single u) (TSub.single u') := by
  intro x
  refine Fin.cases ?_ (fun j => ?_) x
  · change TmEq S Γ u u' (A.tshift.tsubst1 u)
    rw [Ty.tsubst1_tshift]
    exact hu
  · change TmEq S Γ (.var j) (.var j) ((Γ.lookup j).tshift.tsubst1 u)
    rw [Ty.tsubst1_tshift]
    exact .refl (.var hΓ j)

mutual
  theorem TyWf.tsubst_cong {S : Sig} {d n : Nat} {Γ : Ctx d n} {A : Ty d n} (h : TyWf S Γ A) :
      ∀ {m : Nat} {Δ : Ctx d m} {γ γ' : TSub d m n},
        CtxWf S Δ → SubValid S Δ Γ γ → SubEq S Δ Γ γ γ' →
        TyEq S Δ (A.tsubst γ) (A.tsubst γ') := by
    intro m Δ γ γ' hΔ hγ hEq
    match h with
    | .empty _ => exact .refl (.empty hΔ)
    | .unit _ => exact .refl (.unit hΔ)
    | .bool _ => exact .refl (.bool hΔ)
    | .nat _ => exact .refl (.nat hΔ)
    | .sum hA hB => exact .sum (hA.tsubst_cong hΔ hγ hEq) (hB.tsubst_cong hΔ hγ hEq)
    | .pi hA hB =>
        let hAγ := hA.tsubst hΔ hγ
        exact .pi hAγ (hA.tsubst_cong hΔ hγ hEq)
          (hB.tsubst_cong (.snoc hΔ hAγ) (hγ.lift hΔ _ hAγ) (hEq.lift hΔ _ hAγ))
    | .sigma hA hB =>
        let hAγ := hA.tsubst hΔ hγ
        exact .sigma hAγ (hA.tsubst_cong hΔ hγ hEq)
          (hB.tsubst_cong (.snoc hΔ hAγ) (hγ.lift hΔ _ hAγ) (hEq.lift hΔ _ hAγ))
    | .pathP hA h0 h1 =>
        have hAeq := hA.tsubst_cong (hΔ.dsubst DSub.shift) hγ.dshift hEq.dshift
        have h0eq := h0.tsubst_cong hΔ hγ hEq; rw [Ty.dsubst1_tsubst] at h0eq
        have h1eq := h1.tsubst_cong hΔ hγ hEq; rw [Ty.dsubst1_tsubst] at h1eq
        exact .pathP hAeq h0eq h1eq
  termination_by structural h

  theorem HasType.tsubst_cong {S : Sig} {d n : Nat} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n}
      (h : HasType S Γ t A) :
      ∀ {m : Nat} {Δ : Ctx d m} {γ γ' : TSub d m n},
        CtxWf S Δ → SubValid S Δ Γ γ → SubEq S Δ Γ γ γ' →
        TmEq S Δ (t.tsubst γ) (t.tsubst γ') (A.tsubst γ) := by
    intro m Δ γ γ' hΔ hγ hEq
    match h with
    | .var _ x => exact hEq x
    | .const _ hc =>
        rw [Ty.closedShift_tsubst]
        exact .refl (.const hΔ hc)
    | .emptyRec hC ht =>
        rw [Ty.tsubst1_tsubst]
        exact .emptyRec_cong
          (hC.tsubst_cong (.snoc hΔ (.empty hΔ)) (hγ.lift hΔ .empty (.empty hΔ)) (hEq.lift hΔ .empty (.empty hΔ)))
          (ht.tsubst_cong hΔ hγ hEq)
    | .tt _ => exact .refl (.tt hΔ)
    | .true _ => exact .refl (.true hΔ)
    | .false _ => exact .refl (.false hΔ)
    | .boolRec hC ht h0 h1 =>
        rw [Ty.tsubst1_tsubst]
        have h0eq := h0.tsubst_cong hΔ hγ hEq; rw [Ty.tsubst1_tsubst] at h0eq
        have h1eq := h1.tsubst_cong hΔ hγ hEq; rw [Ty.tsubst1_tsubst] at h1eq
        exact .boolRec_cong
          (hC.tsubst_cong (.snoc hΔ (.bool hΔ)) (hγ.lift hΔ .bool (.bool hΔ)) (hEq.lift hΔ .bool (.bool hΔ)))
          (ht.tsubst_cong hΔ hγ hEq) h0eq h1eq
    | .zero _ => exact .refl (.zero hΔ)
    | .succ ht => exact .succ_cong (ht.tsubst_cong hΔ hγ hEq)
    | .natRec hC hz hs ht =>
        rw [Ty.tsubst1_tsubst]
        have hCγ := hC.tsubst (.snoc hΔ (.nat hΔ)) (hγ.lift hΔ .nat (.nat hΔ))
        have hCeq := hC.tsubst_cong (.snoc hΔ (.nat hΔ)) (hγ.lift hΔ .nat (.nat hΔ)) (hEq.lift hΔ .nat (.nat hΔ))
        have hzeq := hz.tsubst_cong hΔ hγ hEq; rw [Ty.tsubst1_tsubst] at hzeq
        have hseq := hs.tsubst_cong (.snoc (.snoc hΔ (.nat hΔ)) hCγ)
          ((hγ.lift hΔ .nat (.nat hΔ)).lift (.snoc hΔ (.nat hΔ)) _ hCγ)
          ((hEq.lift hΔ .nat (.nat hΔ)).lift (.snoc hΔ (.nat hΔ)) _ hCγ)
        change TmEq S _ (Tm.tsubst (TSub.lift2 γ) _) (Tm.tsubst (TSub.lift2 γ') _) (Ty.tsubst (TSub.lift2 γ) _) at hseq
        rw [Ty.natStep_tsubst] at hseq
        exact .natRec_cong hCγ hCeq hzeq hseq (ht.tsubst_cong hΔ hγ hEq)
    | .inl hA hB ht =>
        exact .inl_cong (hA.tsubst hΔ hγ) (hB.tsubst hΔ hγ) (ht.tsubst_cong hΔ hγ hEq)
    | .inr hA hB hu =>
        exact .inr_cong (hA.tsubst hΔ hγ) (hB.tsubst hΔ hγ) (hu.tsubst_cong hΔ hγ hEq)
    | .sumRec (A := A) (B := B) hA hB hC hu hv ht =>
        rw [Ty.tsubst1_tsubst]
        have hAγ := hA.tsubst hΔ hγ
        have hBγ := hB.tsubst hΔ hγ
        have hCeq := hC.tsubst_cong (.snoc hΔ (.sum hAγ hBγ))
          (hγ.lift hΔ (.sum A B) (.sum hAγ hBγ)) (hEq.lift hΔ (.sum A B) (.sum hAγ hBγ))
        have hueq := hu.tsubst_cong (.snoc hΔ hAγ) (hγ.lift hΔ A hAγ) (hEq.lift hΔ A hAγ)
        rw [Ty.inlSub_tsubst] at hueq
        have hveq := hv.tsubst_cong (.snoc hΔ hBγ) (hγ.lift hΔ B hBγ) (hEq.lift hΔ B hBγ)
        rw [Ty.inrSub_tsubst] at hveq
        exact .sumRec_cong hAγ hBγ hCeq hueq hveq (ht.tsubst_cong hΔ hγ hEq)
    | .lam hA ht =>
        let hAγ := hA.tsubst hΔ hγ
        exact .lam_cong hAγ (hA.tsubst_cong hΔ hγ hEq)
          (ht.tsubst_cong (.snoc hΔ hAγ) (hγ.lift hΔ _ hAγ) (hEq.lift hΔ _ hAγ))
    | .app hf hu =>
        rw [Ty.tsubst1_tsubst]
        exact .app_cong (hf.tsubst_cong hΔ hγ hEq) (hu.tsubst_cong hΔ hγ hEq)
    | .pair hA hB ht hu =>
        have hAγ := hA.tsubst hΔ hγ
        have hBγ := hB.tsubst (.snoc hΔ hAγ) (hγ.lift hΔ _ hAγ)
        have hueq := hu.tsubst_cong hΔ hγ hEq; rw [Ty.tsubst1_tsubst] at hueq
        exact .pair_cong hAγ hBγ (ht.tsubst_cong hΔ hγ hEq) hueq
    | .fst hp => exact .fst_cong (hp.tsubst_cong hΔ hγ hEq)
    | .snd hp =>
        rw [Ty.tsubst1_tsubst]
        exact .snd_cong (hp.tsubst_cong hΔ hγ hEq)
    | .plam hA ht h0 h1 =>
        have hAγ := hA.tsubst (hΔ.dsubst DSub.shift) hγ.dshift
        have hteq := ht.tsubst_cong (hΔ.dsubst DSub.shift) hγ.dshift hEq.dshift
        have h0γ := h0.tsubst hΔ hγ; rw [Tm.dsubst1_tsubst, Ty.dsubst1_tsubst] at h0γ
        have h1γ := h1.tsubst hΔ hγ; rw [Tm.dsubst1_tsubst, Ty.dsubst1_tsubst] at h1γ
        exact .plam_cong hAγ hteq h0γ h1γ
    | .papp hp r =>
        rw [Ty.dsubst1_tsubst]
        exact .papp_cong r (hp.tsubst_cong hΔ hγ hEq)
    | .ann hA ht => exact .ann_cong (hA.tsubst_cong hΔ hγ hEq) (ht.tsubst_cong hΔ hγ hEq)
    | .conv ht hAB => exact .conv (ht.tsubst_cong hΔ hγ hEq) (hAB.tsubst hΔ hγ)
  termination_by structural h
end

theorem TyEq.tsubst1_cong {S : Sig} {d n : Nat} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)}
    {t t' : Tm d n} (hΓ : CtxWf S Γ) (hB : TyWf S (.snoc Γ A) B)
    (ht : HasType S Γ t A) (htt' : TmEq S Γ t t' A) :
    TyEq S Γ (B.tsubst1 t) (B.tsubst1 t') :=
  hB.tsubst_cong hΓ (SubValid.single hΓ ht) (SubEq.single hΓ htt')

/-! ## 4. Full Presupposition (`SigWf S → ...`) -/

private theorem TyWf.inv_pi {S : Sig} {d n : Nat} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)} :
    TyWf S Γ (.pi A B) → TyWf S Γ A ∧ TyWf S (.snoc Γ A) B
  | .pi hA hB => ⟨hA, hB⟩

private theorem TyWf.inv_sigma {S : Sig} {d n : Nat} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)} :
    TyWf S Γ (.sigma A B) → TyWf S Γ A ∧ TyWf S (.snoc Γ A) B
  | .sigma hA hB => ⟨hA, hB⟩

private theorem TyWf.inv_pathP {S : Sig} {d n : Nat} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {a0 a1 : Tm d n} :
    TyWf S Γ (.pathP A a0 a1) →
      TyWf S Γ.dshift A ∧ HasType S Γ a0 (A.dsubst1 .zero) ∧ HasType S Γ a1 (A.dsubst1 .one)
  | .pathP hA h0 h1 => ⟨hA, h0, h1⟩

mutual
  theorem HasType.tyWf {S : Sig} (hSig : SigWf S) {d n : Nat} {Γ : Ctx d n} {t : Tm d n}
      {A : Ty d n} (h : HasType S Γ t A) : TyWf S Γ A := by
    match h with
    | .var hΓ x => exact hΓ.lookup_tyWf x
    | .const hΓ hc => exact (hSig.lookup_tyWf hc).closedShift hΓ
    | .emptyRec hC ht => exact hC.tsubst1 ht.ctxWf ht
    | .tt hΓ => exact .unit hΓ
    | .true hΓ => exact .bool hΓ
    | .false hΓ => exact .bool hΓ
    | .boolRec hC ht _ _ => exact hC.tsubst1 ht.ctxWf ht
    | .zero hΓ => exact .nat hΓ
    | .succ ht => exact .nat ht.ctxWf
    | .natRec hC _ _ ht => exact hC.tsubst1 ht.ctxWf ht
    | .inl hA hB _ => exact .sum hA hB
    | .inr hA hB _ => exact .sum hA hB
    | .sumRec _ _ hC _ _ ht => exact hC.tsubst1 ht.ctxWf ht
    | .lam hA ht => exact .pi hA (ht.tyWf hSig)
    | .app hf hu => exact ((hf.tyWf hSig).inv_pi).2.tsubst1 hu.ctxWf hu
    | .pair hA hB _ _ => exact .sigma hA hB
    | .fst hp => exact ((hp.tyWf hSig).inv_sigma).1
    | .snd hp => exact ((hp.tyWf hSig).inv_sigma).2.tsubst1 hp.ctxWf (.fst hp)
    | .plam hA _ h0 h1 => exact .pathP hA (h0.presup hSig).2.1 (h1.presup hSig).2.1
    | .papp hp r => exact ((hp.tyWf hSig).inv_pathP).1.dsubst1 r
    | .ann hA _ => exact hA
    | .conv _ hAB => exact (hAB.tyWfs hSig).2
  termination_by structural h

  theorem TyEq.tyWfs {S : Sig} (hSig : SigWf S) {d n : Nat} {Γ : Ctx d n} {A B : Ty d n}
      (h : TyEq S Γ A B) : TyWf S Γ A ∧ TyWf S Γ B := by
    match h with
    | .refl hA => exact ⟨hA, hA⟩
    | .sym h' => exact ⟨(h'.tyWfs hSig).2, (h'.tyWfs hSig).1⟩
    | .trans h1 h2 => exact ⟨(h1.tyWfs hSig).1, (h2.tyWfs hSig).2⟩
    | .sum hA hB =>
        let ⟨hA1, hA2⟩ := hA.tyWfs hSig
        let ⟨hB1, hB2⟩ := hB.tyWfs hSig
        exact ⟨.sum hA1 hB1, .sum hA2 hB2⟩
    | .pi _ hA hB =>
        let ⟨hA1, hA2⟩ := hA.tyWfs hSig
        let ⟨hB1, hB2⟩ := hB.tyWfs hSig
        exact ⟨.pi hA1 hB1, .pi hA2 (hB2.ctxConv1 hA2 hA.sym)⟩
    | .sigma _ hA hB =>
        let ⟨hA1, hA2⟩ := hA.tyWfs hSig
        let ⟨hB1, hB2⟩ := hB.tyWfs hSig
        exact ⟨.sigma hA1 hB1, .sigma hA2 (hB2.ctxConv1 hA2 hA.sym)⟩
    | .pathP hA h0 h1 =>
        let ⟨hA1, hA2⟩ := hA.tyWfs hSig
        let ⟨ha0, ha0', _⟩ := h0.presup hSig
        let ⟨ha1, ha1', _⟩ := h1.presup hSig
        exact ⟨.pathP hA1 ha0 ha1,
          .pathP hA2 (.conv ha0' (hA.dsubst1 .zero)) (.conv ha1' (hA.dsubst1 .one))⟩
  termination_by structural h

  theorem TmEq.presup {S : Sig} (hSig : SigWf S) {d n : Nat} {Γ : Ctx d n}
      {t u : Tm d n} {A : Ty d n} (h : TmEq S Γ t u A) :
      HasType S Γ t A ∧ HasType S Γ u A ∧ TyWf S Γ A := by
    match h with
    | .refl ht => exact ⟨ht, ht, ht.tyWf hSig⟩
    | .sym h' =>
        let ⟨ht, hu, hA⟩ := h'.presup hSig
        exact ⟨hu, ht, hA⟩
    | .trans h1 h2 =>
        let ⟨ht, _, hA⟩ := h1.presup hSig
        let ⟨_, hw, _⟩ := h2.presup hSig
        exact ⟨ht, hw, hA⟩
    | .conv h' hAB =>
        let ⟨ht, hu, _⟩ := h'.presup hSig
        let ⟨_, hB⟩ := hAB.tyWfs hSig
        exact ⟨.conv ht hAB, .conv hu hAB, hB⟩
    | .const_delta hΓ hc =>
        exact ⟨.const hΓ hc, (hSig.lookup_def_hasType hc).closedShift hΓ,
          (hSig.lookup_tyWf hc).closedShift hΓ⟩
    | .ann_beta hA ht => exact ⟨.ann hA ht, ht, hA⟩
    | .unit_eta ht hu => exact ⟨ht, hu, .unit ht.ctxWf⟩
    | .boolRec_true hC h0 h1 =>
        exact ⟨.boolRec hC (.true h0.ctxWf) h0 h1, h0, hC.tsubst1 h0.ctxWf (.true h0.ctxWf)⟩
    | .boolRec_false hC h0 h1 =>
        exact ⟨.boolRec hC (.false h0.ctxWf) h0 h1, h1, hC.tsubst1 h0.ctxWf (.false h0.ctxWf)⟩
    | .natRec_zero hC hz hs =>
        exact ⟨.natRec hC hz hs (.zero hz.ctxWf), hz, hC.tsubst1 hz.ctxWf (.zero hz.ctxWf)⟩
    | .natRec_succ hC hz hs ht =>
        have hr : HasType S Γ (.natRec _ _ _ _) _ := .natRec hC hz hs ht
        have hstep := hs.tsubst2 ht.ctxWf ht hr
        rw [Ty.tsubst2, Ty.tsubst_comp, TSub.pair2_natStep] at hstep
        exact ⟨.natRec hC hz hs (.succ ht), hstep, hC.tsubst1 ht.ctxWf (.succ ht)⟩
    | .sumRec_inl hA hB hC hu hv ha =>
        have hstep := hu.tsubst1 ha.ctxWf ha
        rw [Ty.tsubst1, Ty.tsubst_comp, TSub.single_inlSub] at hstep
        exact ⟨.sumRec hA hB hC hu hv (.inl hA hB ha), hstep, hC.tsubst1 ha.ctxWf (.inl hA hB ha)⟩
    | .sumRec_inr hA hB hC hu hv hb =>
        have hstep := hv.tsubst1 hb.ctxWf hb
        rw [Ty.tsubst1, Ty.tsubst_comp, TSub.single_inrSub] at hstep
        exact ⟨.sumRec hA hB hC hu hv (.inr hA hB hb), hstep, hC.tsubst1 hb.ctxWf (.inr hA hB hb)⟩
    | .pi_beta hA ht hu =>
        exact ⟨.app (.lam hA ht) hu, ht.tsubst1 hu.ctxWf hu, (ht.tyWf hSig).tsubst1 hu.ctxWf hu⟩
    | .pi_eta _ hf hg _ => exact ⟨hf, hg, hf.tyWf hSig⟩
    | .sigma_fst_beta hA hB ht hu => exact ⟨.fst (.pair hA hB ht hu), ht, hA⟩
    | .sigma_snd_beta hA hB ht hu =>
        have hsnd := HasType.snd (.pair hA hB ht hu)
        have hfstEq := TmEq.sigma_fst_beta hA hB ht hu
        have hBeq := TyEq.tsubst1_cong ht.ctxWf hB (.fst (.pair hA hB ht hu)) hfstEq
        exact ⟨.conv hsnd hBeq, hu, hB.tsubst1 ht.ctxWf ht⟩
    | .sigma_eta hp hq _ _ => exact ⟨hp, hq, hp.tyWf hSig⟩
    | .papp_plam r hA ht h0 h1 =>
        exact ⟨.papp (.plam hA ht h0 h1) r, ht.dsubst1 r, hA.dsubst1 r⟩
    | .papp_zero hp =>
        let ⟨hA, ha0, _⟩ := (hp.tyWf hSig).inv_pathP
        exact ⟨.papp hp .zero, ha0, hA.dsubst1 .zero⟩
    | .papp_one hp =>
        let ⟨hA, _, ha1⟩ := (hp.tyWf hSig).inv_pathP
        exact ⟨.papp hp .one, ha1, hA.dsubst1 .one⟩
    | .pathP_eta hp hq _ => exact ⟨hp, hq, hp.tyWf hSig⟩
    | .emptyRec_cong hC ht =>
        let ⟨hC1, hC2⟩ := hC.tyWfs hSig
        let ⟨ht1, ht2, _⟩ := ht.presup hSig
        have hΓ := ht1.ctxWf
        have hEq1 := hC.tsubst1 hΓ ht2
        have hEq2 := TyEq.tsubst1_cong hΓ hC1 ht1 ht
        exact ⟨.emptyRec hC1 ht1, .conv (.emptyRec hC2 ht2) (.trans hEq1.sym hEq2.sym),
          hC1.tsubst1 hΓ ht1⟩
    | .boolRec_cong hC ht h0 h1 =>
        let ⟨hC1, hC2⟩ := hC.tyWfs hSig
        let ⟨ht1, ht2, _⟩ := ht.presup hSig
        let ⟨hu0, hu0', _⟩ := h0.presup hSig
        let ⟨hu1, hu1', _⟩ := h1.presup hSig
        have hΓ := ht1.ctxWf
        have h0' : HasType S Γ _ _ := .conv hu0' (hC.tsubst1 hΓ (.true hΓ))
        have h1' : HasType S Γ _ _ := .conv hu1' (hC.tsubst1 hΓ (.false hΓ))
        have hEq1 := hC.tsubst1 hΓ ht2
        have hEq2 := TyEq.tsubst1_cong hΓ hC1 ht1 ht
        exact ⟨.boolRec hC1 ht1 hu0 hu1, .conv (.boolRec hC2 ht2 h0' h1') (.trans hEq1.sym hEq2.sym),
          hC1.tsubst1 hΓ ht1⟩
    | .succ_cong ht =>
        let ⟨ht1, ht2, _⟩ := ht.presup hSig
        exact ⟨.succ ht1, .succ ht2, .nat ht1.ctxWf⟩
    | .natRec_cong (C := C) (C' := C') _ hC hz hs ht =>
        let ⟨hC1, hC2⟩ := hC.tyWfs hSig
        let ⟨hz1, hz2, _⟩ := hz.presup hSig
        let ⟨hs1, hs2, _⟩ := hs.presup hSig
        let ⟨ht1, ht2, _⟩ := ht.presup hSig
        have hΓ := ht1.ctxWf
        have hz2' : HasType S Γ _ _ := .conv hz2 (hC.tsubst1 hΓ (.zero hΓ))
        have hStepEq : TyEq S (.snoc (.snoc Γ .nat) C') (C.tsubst TSub.natStep) (C'.tsubst TSub.natStep) := by
          have hsub : SubValid S (.snoc (.snoc Γ .nat) C') (.snoc Γ .nat) TSub.natStep := by
            intro x
            refine Fin.cases ?_ (fun j => ?_) x
            · change HasType S _ (.succ (.var 1)) .nat
              exact .succ (.var (.snoc (.snoc hΓ (.nat hΓ)) hC2) 1)
            · change HasType S _ (.var j.succ.succ) ((Γ.lookup j).tshift.tsubst TSub.natStep)
              rw [Ty.tshift, Ty.tsubst_tren]
              have hren : (fun z : Fin n => TSub.natStep (d := d) (n := n) (TRen.shift z)) =
                  TSub.ofRen (TRen.comp TRen.shift TRen.shift) := by funext z; rfl
              rw [hren, Ty.tsubst_ofRen, ← Ty.tren_comp]
              exact .var (.snoc (.snoc hΓ (.nat hΓ)) hC2) j.succ.succ
          exact hC.tsubst (.snoc (.snoc hΓ (.nat hΓ)) hC2) hsub
        have hs2' : HasType S (.snoc (.snoc Γ .nat) C') _ _ :=
          .conv (hs2.ctxConv1 hC2 hC.sym) hStepEq
        have hEq1 := hC.tsubst1 hΓ ht2
        have hEq2 := TyEq.tsubst1_cong hΓ hC1 ht1 ht
        exact ⟨.natRec hC1 hz1 hs1 ht1, .conv (.natRec hC2 hz2' hs2' ht2) (.trans hEq1.sym hEq2.sym),
          hC1.tsubst1 hΓ ht1⟩
    | .inl_cong hA hB ht =>
        let ⟨ht1, ht2, _⟩ := ht.presup hSig
        exact ⟨.inl hA hB ht1, .inl hA hB ht2, .sum hA hB⟩
    | .inr_cong hA hB hu =>
        let ⟨hu1, hu2, _⟩ := hu.presup hSig
        exact ⟨.inr hA hB hu1, .inr hA hB hu2, .sum hA hB⟩
    | .sumRec_cong (A := A0) (B := B0) (C := C0) (C' := C0') hA hB hC hu hv ht =>
        let ⟨hC1, hC2⟩ := hC.tyWfs hSig
        let ⟨hu1, hu2, _⟩ := hu.presup hSig
        let ⟨hv1, hv2, _⟩ := hv.presup hSig
        let ⟨ht1, ht2, _⟩ := ht.presup hSig
        have hΓ := hA.ctxWf
        have hInlEq : TyEq S (.snoc Γ A0) (C0.tsubst TSub.inlSub) (C0'.tsubst TSub.inlSub) := by
          have hsub : SubValid S (.snoc Γ A0) (.snoc Γ (.sum A0 B0)) TSub.inlSub := by
            intro x
            refine Fin.cases ?_ (fun j => ?_) x
            · change HasType S (.snoc Γ A0) (.inl (.var 0)) ((Ty.sum A0 B0).tshift.tsubst TSub.inlSub)
              rw [Ty.tshift, Ty.tsubst_tren]
              have hren : (fun z : Fin n => TSub.inlSub (d := d) (n := n) (TRen.shift z)) =
                  TSub.ofRen TRen.shift := by funext z; rfl
              rw [hren, Ty.tsubst_ofRen]
              exact .inl (TyWf.tshift hΓ hA hA) (TyWf.tshift hΓ hA hB) (.var (.snoc hΓ hA) 0)
            · change HasType S (.snoc Γ A0) (.var j.succ) ((Γ.lookup j).tshift.tsubst TSub.inlSub)
              rw [Ty.tshift, Ty.tsubst_tren]
              have hren : (fun z : Fin n => TSub.inlSub (d := d) (n := n) (TRen.shift z)) =
                  TSub.ofRen TRen.shift := by funext z; rfl
              rw [hren, Ty.tsubst_ofRen]
              exact .var (.snoc hΓ hA) j.succ
          exact hC.tsubst (.snoc hΓ hA) hsub
        have hInrEq : TyEq S (.snoc Γ B0) (C0.tsubst TSub.inrSub) (C0'.tsubst TSub.inrSub) := by
          have hsub : SubValid S (.snoc Γ B0) (.snoc Γ (.sum A0 B0)) TSub.inrSub := by
            intro x
            refine Fin.cases ?_ (fun j => ?_) x
            · change HasType S (.snoc Γ B0) (.inr (.var 0)) ((Ty.sum A0 B0).tshift.tsubst TSub.inrSub)
              rw [Ty.tshift, Ty.tsubst_tren]
              have hren : (fun z : Fin n => TSub.inrSub (d := d) (n := n) (TRen.shift z)) =
                  TSub.ofRen TRen.shift := by funext z; rfl
              rw [hren, Ty.tsubst_ofRen]
              exact .inr (TyWf.tshift hΓ hB hA) (TyWf.tshift hΓ hB hB) (.var (.snoc hΓ hB) 0)
            · change HasType S (.snoc Γ B0) (.var j.succ) ((Γ.lookup j).tshift.tsubst TSub.inrSub)
              rw [Ty.tshift, Ty.tsubst_tren]
              have hren : (fun z : Fin n => TSub.inrSub (d := d) (n := n) (TRen.shift z)) =
                  TSub.ofRen TRen.shift := by funext z; rfl
              rw [hren, Ty.tsubst_ofRen]
              exact .var (.snoc hΓ hB) j.succ
          exact hC.tsubst (.snoc hΓ hB) hsub
        have hEq1 := hC.tsubst1 hΓ ht2
        have hEq2 := TyEq.tsubst1_cong hΓ hC1 ht1 ht
        exact ⟨.sumRec hA hB hC1 hu1 hv1 ht1,
          .conv (.sumRec hA hB hC2 (.conv hu2 hInlEq) (.conv hv2 hInrEq) ht2) (.trans hEq1.sym hEq2.sym),
          hC1.tsubst1 hΓ ht1⟩
    | .lam_cong hAwf hA ht =>
        let ⟨_, hA2⟩ := hA.tyWfs hSig
        let ⟨ht1, ht2, hBwf⟩ := ht.presup hSig
        have hlam2 : HasType S Γ (.lam _ _) (.pi _ _) := .lam hA2 (ht2.ctxConv1 hA2 hA.sym)
        exact ⟨.lam hAwf ht1, .conv hlam2 (.sym (.pi hAwf hA (.refl hBwf))), .pi hAwf hBwf⟩
    | .app_cong hf hu =>
        let ⟨hf1, hf2, hPiWf⟩ := hf.presup hSig
        let ⟨hu1, hu2, _⟩ := hu.presup hSig
        have hBwf := hPiWf.inv_pi.2
        have hBeq := TyEq.tsubst1_cong hu1.ctxWf hBwf hu1 hu
        exact ⟨.app hf1 hu1, .conv (.app hf2 hu2) hBeq.sym, hBwf.tsubst1 hu1.ctxWf hu1⟩
    | .pair_cong hA hB ht hu =>
        let ⟨ht1, ht2, _⟩ := ht.presup hSig
        let ⟨hu1, hu2, _⟩ := hu.presup hSig
        have hBeq := TyEq.tsubst1_cong ht1.ctxWf hB ht1 ht
        exact ⟨.pair hA hB ht1 hu1, .pair hA hB ht2 (.conv hu2 hBeq), .sigma hA hB⟩
    | .fst_cong hp =>
        let ⟨hp1, hp2, hSigWf⟩ := hp.presup hSig
        exact ⟨.fst hp1, .fst hp2, hSigWf.inv_sigma.1⟩
    | .snd_cong hp =>
        let ⟨hp1, hp2, hSigWf⟩ := hp.presup hSig
        have hBwf := hSigWf.inv_sigma.2
        have hBeq := TyEq.tsubst1_cong hp1.ctxWf hBwf (.fst hp1) (.fst_cong hp)
        exact ⟨.snd hp1, .conv (.snd hp2) hBeq.sym, hBwf.tsubst1 hp1.ctxWf (.fst hp1)⟩
    | .plam_cong hA ht h0 h1 =>
        let ⟨ht1, ht2, _⟩ := ht.presup hSig
        let ⟨_, ha0, _⟩ := h0.presup hSig
        let ⟨_, ha1, _⟩ := h1.presup hSig
        have h0' := TmEq.trans (ht.dsubst1 .zero).sym h0
        have h1' := TmEq.trans (ht.dsubst1 .one).sym h1
        exact ⟨.plam hA ht1 h0 h1, .plam hA ht2 h0' h1', .pathP hA ha0 ha1⟩
    | .papp_cong r hp =>
        let ⟨hp1, hp2, hPathWf⟩ := hp.presup hSig
        exact ⟨.papp hp1 r, .papp hp2 r, hPathWf.inv_pathP.1.dsubst1 r⟩
    | .ann_cong hA ht =>
        let ⟨hA1, hA2⟩ := hA.tyWfs hSig
        let ⟨ht1, ht2, _⟩ := ht.presup hSig
        exact ⟨.ann hA1 ht1, .conv (.ann hA2 (.conv ht2 hA)) hA.sym, hA1⟩
  termination_by structural h
end

theorem TmEq.hasTypes {S : Sig} (hSig : SigWf S) {d n : Nat} {Γ : Ctx d n}
    {t u : Tm d n} {A : Ty d n} (h : TmEq S Γ t u A) :
    HasType S Γ t A ∧ HasType S Γ u A :=
  let ⟨ht, hu, _⟩ := h.presup hSig; ⟨ht, hu⟩

/-! ## 5. Type-Former Injectivity (`TyEq.*_inj`) -/

private def TyEqInj (S : Sig) {d n : Nat} (Γ : Ctx d n) : Ty d n → Ty d n → Prop
  | .empty, .empty => True
  | .unit, .unit => True
  | .bool, .bool => True
  | .nat, .nat => True
  | .sum A B, .sum A' B' => TyEq S Γ A A' ∧ TyEq S Γ B B'
  | .pi A B, .pi A' B' => TyEq S Γ A A' ∧ TyEq S (.snoc Γ A) B B'
  | .sigma A B, .sigma A' B' => TyEq S Γ A A' ∧ TyEq S (.snoc Γ A) B B'
  | .pathP A a0 a1, .pathP A' a0' a1' =>
      TyEq S Γ.dshift A A' ∧ TmEq S Γ a0 a0' (A.dsubst1 .zero) ∧ TmEq S Γ a1 a1' (A.dsubst1 .one)
  | _, _ => False

private theorem tyEqInj_refl {S : Sig} {d n : Nat} {Γ : Ctx d n} :
    ∀ {A : Ty d n}, TyWf S Γ A → TyEqInj S Γ A A
  | .empty, _ => trivial
  | .unit, _ => trivial
  | .bool, _ => trivial
  | .nat, _ => trivial
  | .sum _ _, .sum hA hB => ⟨.refl hA, .refl hB⟩
  | .pi _ _, .pi hA hB => ⟨.refl hA, .refl hB⟩
  | .sigma _ _, .sigma hA hB => ⟨.refl hA, .refl hB⟩
  | .pathP _ _ _, .pathP hA h0 h1 => ⟨.refl hA, .refl h0, .refl h1⟩

private theorem tyEqInj_sym {S : Sig} (hSig : SigWf S) {d n : Nat} {Γ : Ctx d n}
    {A B : Ty d n} (h : TyEqInj S Γ A B) : TyEqInj S Γ B A := by
  cases A <;> cases B <;> simp only [TyEqInj] at h ⊢
  all_goals first
    | exact trivial
    | exact False.elim h
    | exact ⟨h.1.sym, h.2.sym⟩
    | exact ⟨h.1.sym, (h.2.ctxConv1 (h.1.tyWfs hSig).2 h.1.sym).sym⟩
    | exact ⟨h.1.sym, (TmEq.conv h.2.1 (h.1.dsubst1 .zero)).sym, (TmEq.conv h.2.2 (h.1.dsubst1 .one)).sym⟩

private theorem tyEqInj_trans {S : Sig} (hSig : SigWf S) {d n : Nat} {Γ : Ctx d n}
    {A B C : Ty d n} (h1 : TyEqInj S Γ A B) (h2 : TyEqInj S Γ B C) : TyEqInj S Γ A C := by
  cases A <;> cases B <;> cases C <;> simp only [TyEqInj] at h1 h2 ⊢
  all_goals first
    | exact trivial
    | exact False.elim h1
    | exact False.elim h2
    | exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
    | exact ⟨h1.1.trans h2.1, h1.2.trans (h2.2.ctxConv1 (h1.1.tyWfs hSig).1 h1.1)⟩
    | exact ⟨h1.1.trans h2.1,
        h1.2.1.trans (.conv h2.2.1 (h1.1.dsubst1 .zero).sym),
        h1.2.2.trans (.conv h2.2.2 (h1.1.dsubst1 .one).sym)⟩

private theorem TyEq.toInj {S : Sig} (hSig : SigWf S) {d n : Nat} {Γ : Ctx d n}
    {A B : Ty d n} (h : TyEq S Γ A B) : TyEqInj S Γ A B := by
  match h with
  | .refl hA => exact tyEqInj_refl hA
  | .sym h' => exact tyEqInj_sym hSig (h'.toInj hSig)
  | .trans h1 h2 => exact tyEqInj_trans hSig (h1.toInj hSig) (h2.toInj hSig)
  | .sum hA hB => exact ⟨hA, hB⟩
  | .pi _ hA hB => exact ⟨hA, hB⟩
  | .sigma _ hA hB => exact ⟨hA, hB⟩
  | .pathP hA h0 h1 => exact ⟨hA, h0, h1⟩
  termination_by structural h

theorem TyEq.sum_inj {S : Sig} (hSig : SigWf S) {d n : Nat} {Γ : Ctx d n}
    {A B A' B' : Ty d n} (h : TyEq S Γ (.sum A B) (.sum A' B')) :
    TyEq S Γ A A' ∧ TyEq S Γ B B' :=
  h.toInj hSig

theorem TyEq.pi_inj {S : Sig} (hSig : SigWf S) {d n : Nat} {Γ : Ctx d n}
    {A A' : Ty d n} {B B' : Ty d (n + 1)} (h : TyEq S Γ (.pi A B) (.pi A' B')) :
    TyEq S Γ A A' ∧ TyEq S (.snoc Γ A) B B' :=
  h.toInj hSig

theorem TyEq.sigma_inj {S : Sig} (hSig : SigWf S) {d n : Nat} {Γ : Ctx d n}
    {A A' : Ty d n} {B B' : Ty d (n + 1)} (h : TyEq S Γ (.sigma A B) (.sigma A' B')) :
    TyEq S Γ A A' ∧ TyEq S (.snoc Γ A) B B' :=
  h.toInj hSig

theorem TyEq.pathP_inj {S : Sig} (hSig : SigWf S) {d n : Nat} {Γ : Ctx d n}
    {A A' : Ty (d + 1) n} {a0 a1 a0' a1' : Tm d n}
    (h : TyEq S Γ (.pathP A a0 a1) (.pathP A' a0' a1')) :
    TyEq S Γ.dshift A A' ∧ TmEq S Γ a0 a0' (A.dsubst1 .zero) ∧ TmEq S Γ a1 a1' (A.dsubst1 .one) :=
  h.toInj hSig

/-! ## 6. Term Typing Inversion (`HasType.inv_*`) -/

private def HasTypeHead (S : Sig) {d n : Nat} (Γ : Ctx d n) : Tm d n → Ty d n → Prop
  | .var x, T => TyEq S Γ (Γ.lookup x) T
  | .const c, T => ∃ decl, S.lookup c = some decl ∧ TyEq S Γ decl.ty.closedShift T
  | .emptyRec C t, T => TyWf S (.snoc Γ .empty) C ∧ HasType S Γ t .empty ∧ TyEq S Γ (C.tsubst1 t) T
  | .tt, T => TyEq S Γ .unit T
  | .true, T => TyEq S Γ .bool T
  | .false, T => TyEq S Γ .bool T
  | .boolRec C t u0 u1, T =>
      TyWf S (.snoc Γ .bool) C ∧ HasType S Γ t .bool ∧
      HasType S Γ u0 (C.tsubst1 .true) ∧ HasType S Γ u1 (C.tsubst1 .false) ∧
      TyEq S Γ (C.tsubst1 t) T
  | .zero, T => TyEq S Γ .nat T
  | .succ t, T => HasType S Γ t .nat ∧ TyEq S Γ .nat T
  | .natRec C z s t, T =>
      TyWf S (.snoc Γ .nat) C ∧ HasType S Γ z (C.tsubst1 .zero) ∧
      HasType S (.snoc (.snoc Γ .nat) C) s (C.tsubst TSub.natStep) ∧
      HasType S Γ t .nat ∧ TyEq S Γ (C.tsubst1 t) T
  | .inl t, T => ∃ A B, TyWf S Γ A ∧ TyWf S Γ B ∧ HasType S Γ t A ∧ TyEq S Γ (.sum A B) T
  | .inr u, T => ∃ A B, TyWf S Γ A ∧ TyWf S Γ B ∧ HasType S Γ u B ∧ TyEq S Γ (.sum A B) T
  | .sumRec C u v t, T =>
      ∃ A B, TyWf S Γ A ∧ TyWf S Γ B ∧ TyWf S (.snoc Γ (.sum A B)) C ∧
        HasType S (.snoc Γ A) u (C.tsubst TSub.inlSub) ∧
        HasType S (.snoc Γ B) v (C.tsubst TSub.inrSub) ∧
        HasType S Γ t (.sum A B) ∧ TyEq S Γ (C.tsubst1 t) T
  | .lam A t, T => ∃ B, TyWf S Γ A ∧ HasType S (.snoc Γ A) t B ∧ TyEq S Γ (.pi A B) T
  | .app f u, T => ∃ A B, HasType S Γ f (.pi A B) ∧ HasType S Γ u A ∧ TyEq S Γ (B.tsubst1 u) T
  | .pair t u, T =>
      ∃ A B, TyWf S Γ A ∧ TyWf S (.snoc Γ A) B ∧
        HasType S Γ t A ∧ HasType S Γ u (B.tsubst1 t) ∧ TyEq S Γ (.sigma A B) T
  | .fst p, T => ∃ A B, HasType S Γ p (.sigma A B) ∧ TyEq S Γ A T
  | .snd p, T => ∃ A B, HasType S Γ p (.sigma A B) ∧ TyEq S Γ (B.tsubst1 (.fst p)) T
  | .plam t, T =>
      ∃ A a0 a1, TyWf S Γ.dshift A ∧ HasType S Γ.dshift t A ∧
        TmEq S Γ (t.dsubst1 .zero) a0 (A.dsubst1 .zero) ∧
        TmEq S Γ (t.dsubst1 .one) a1 (A.dsubst1 .one) ∧
        TyEq S Γ (.pathP A a0 a1) T
  | .papp p r, T => ∃ A a0 a1, HasType S Γ p (.pathP A a0 a1) ∧ TyEq S Γ (A.dsubst1 r) T
  | .ann t A, T => TyWf S Γ A ∧ HasType S Γ t A ∧ TyEq S Γ A T

private theorem hasTypeHead_conv {S : Sig} {d n : Nat} {Γ : Ctx d n}
    {t : Tm d n} {A B : Ty d n} (h : HasTypeHead S Γ t A) (hAB : TyEq S Γ A B) :
    HasTypeHead S Γ t B := by
  cases t with
  | var _ | tt | true | false | zero => exact h.trans hAB
  | const _ => let ⟨decl, hc, hEq⟩ := h; exact ⟨decl, hc, hEq.trans hAB⟩
  | emptyRec _ _ => exact ⟨h.1, h.2.1, h.2.2.trans hAB⟩
  | boolRec _ _ _ _ => exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.trans hAB⟩
  | succ _ => exact ⟨h.1, h.2.trans hAB⟩
  | natRec _ _ _ _ => exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.trans hAB⟩
  | inl _ => let ⟨A', B', hA, hB, ht, hEq⟩ := h; exact ⟨A', B', hA, hB, ht, hEq.trans hAB⟩
  | inr _ => let ⟨A', B', hA, hB, hu, hEq⟩ := h; exact ⟨A', B', hA, hB, hu, hEq.trans hAB⟩
  | sumRec _ _ _ _ =>
      let ⟨A', B', hA, hB, hC, hu, hv, ht, hEq⟩ := h
      exact ⟨A', B', hA, hB, hC, hu, hv, ht, hEq.trans hAB⟩
  | lam _ _ => let ⟨B', hA, ht, hEq⟩ := h; exact ⟨B', hA, ht, hEq.trans hAB⟩
  | app _ _ => let ⟨A', B', hf, hu, hEq⟩ := h; exact ⟨A', B', hf, hu, hEq.trans hAB⟩
  | pair _ _ => let ⟨A', B', hA, hB, ht, hu, hEq⟩ := h; exact ⟨A', B', hA, hB, ht, hu, hEq.trans hAB⟩
  | fst _ => let ⟨A', B', hp, hEq⟩ := h; exact ⟨A', B', hp, hEq.trans hAB⟩
  | snd _ => let ⟨A', B', hp, hEq⟩ := h; exact ⟨A', B', hp, hEq.trans hAB⟩
  | plam _ =>
      let ⟨A', a0, a1, hA, ht, h0, h1, hEq⟩ := h
      exact ⟨A', a0, a1, hA, ht, h0, h1, hEq.trans hAB⟩
  | papp _ _ => let ⟨A', a0, a1, hp, hEq⟩ := h; exact ⟨A', a0, a1, hp, hEq.trans hAB⟩
  | ann _ _ => exact ⟨h.1, h.2.1, h.2.2.trans hAB⟩

private theorem HasType.toHead {S : Sig} (hSig : SigWf S) {d n : Nat} {Γ : Ctx d n}
    {t : Tm d n} {T : Ty d n} (h : HasType S Γ t T) : HasTypeHead S Γ t T := by
  match h with
  | .var hΓ x => exact .refl (hΓ.lookup_tyWf x)
  | .const hΓ hc => exact ⟨_, hc, .refl ((hSig.lookup_tyWf hc).closedShift hΓ)⟩
  | .emptyRec hC ht => exact ⟨hC, ht, .refl (hC.tsubst1 ht.ctxWf ht)⟩
  | .tt hΓ => exact .refl (.unit hΓ)
  | .true hΓ => exact .refl (.bool hΓ)
  | .false hΓ => exact .refl (.bool hΓ)
  | .boolRec hC ht h0 h1 => exact ⟨hC, ht, h0, h1, .refl (hC.tsubst1 ht.ctxWf ht)⟩
  | .zero hΓ => exact .refl (.nat hΓ)
  | .succ ht => exact ⟨ht, .refl (.nat ht.ctxWf)⟩
  | .natRec hC hz hs ht => exact ⟨hC, hz, hs, ht, .refl (hC.tsubst1 ht.ctxWf ht)⟩
  | .inl hA hB ht => exact ⟨_, _, hA, hB, ht, .refl (.sum hA hB)⟩
  | .inr hA hB hu => exact ⟨_, _, hA, hB, hu, .refl (.sum hA hB)⟩
  | .sumRec hA hB hC hu hv ht => exact ⟨_, _, hA, hB, hC, hu, hv, ht, .refl (hC.tsubst1 ht.ctxWf ht)⟩
  | .lam hA ht => exact ⟨_, hA, ht, .refl (.pi hA (ht.tyWf hSig))⟩
  | .app hf hu => exact ⟨_, _, hf, hu, .refl (((hf.tyWf hSig).inv_pi).2.tsubst1 hu.ctxWf hu)⟩
  | .pair hA hB ht hu => exact ⟨_, _, hA, hB, ht, hu, .refl (.sigma hA hB)⟩
  | .fst hp => exact ⟨_, _, hp, .refl ((hp.tyWf hSig).inv_sigma).1⟩
  | .snd hp => exact ⟨_, _, hp, .refl (((hp.tyWf hSig).inv_sigma).2.tsubst1 hp.ctxWf (.fst hp))⟩
  | .plam hA ht h0 h1 =>
      exact ⟨_, _, _, hA, ht, h0, h1, .refl (.pathP hA (h0.hasTypes hSig).2 (h1.hasTypes hSig).2)⟩
  | .papp hp r => exact ⟨_, _, _, hp, .refl (((hp.tyWf hSig).inv_pathP).1.dsubst1 r)⟩
  | .ann hA ht => exact ⟨hA, ht, .refl hA⟩
  | .conv ht hAB => exact hasTypeHead_conv (ht.toHead hSig) hAB
  termination_by structural h

theorem HasType.inv_var {S : Sig} (hSig : SigWf S) {d n : Nat} {Γ : Ctx d n}
    {x : Fin n} {T : Ty d n} (h : HasType S Γ (.var x) T) : TyEq S Γ (Γ.lookup x) T :=
  h.toHead hSig

theorem HasType.inv_const {S : Sig} (hSig : SigWf S) {d n : Nat} {Γ : Ctx d n}
    {c : DeclId} {T : Ty d n} (h : HasType S Γ (.const c) T) :
    ∃ decl, S.lookup c = some decl ∧ TyEq S Γ decl.ty.closedShift T :=
  h.toHead hSig

theorem HasType.inv_ann {S : Sig} (hSig : SigWf S) {d n : Nat} {Γ : Ctx d n}
    {t : Tm d n} {A T : Ty d n} (h : HasType S Γ (.ann t A) T) :
    TyWf S Γ A ∧ HasType S Γ t A ∧ TyEq S Γ A T :=
  h.toHead hSig

theorem HasType.inv_lam {S : Sig} (hSig : SigWf S) {d n : Nat} {Γ : Ctx d n}
    {A : Ty d n} {t : Tm d (n + 1)} {T : Ty d n} (h : HasType S Γ (.lam A t) T) :
    ∃ B, TyWf S Γ A ∧ HasType S (.snoc Γ A) t B ∧ TyEq S Γ (.pi A B) T :=
  h.toHead hSig

theorem HasType.inv_app {S : Sig} (hSig : SigWf S) {d n : Nat} {Γ : Ctx d n}
    {f u : Tm d n} {T : Ty d n} (h : HasType S Γ (.app f u) T) :
    ∃ A B, HasType S Γ f (.pi A B) ∧ HasType S Γ u A ∧ TyEq S Γ (B.tsubst1 u) T :=
  h.toHead hSig

theorem HasType.inv_pair {S : Sig} (hSig : SigWf S) {d n : Nat} {Γ : Ctx d n}
    {t u : Tm d n} {T : Ty d n} (h : HasType S Γ (.pair t u) T) :
    ∃ A B, TyWf S Γ A ∧ TyWf S (.snoc Γ A) B ∧
      HasType S Γ t A ∧ HasType S Γ u (B.tsubst1 t) ∧ TyEq S Γ (.sigma A B) T :=
  h.toHead hSig

theorem HasType.inv_fst {S : Sig} (hSig : SigWf S) {d n : Nat} {Γ : Ctx d n}
    {p : Tm d n} {T : Ty d n} (h : HasType S Γ (.fst p) T) :
    ∃ A B, HasType S Γ p (.sigma A B) ∧ TyEq S Γ A T :=
  h.toHead hSig

theorem HasType.inv_snd {S : Sig} (hSig : SigWf S) {d n : Nat} {Γ : Ctx d n}
    {p : Tm d n} {T : Ty d n} (h : HasType S Γ (.snd p) T) :
    ∃ A B, HasType S Γ p (.sigma A B) ∧ TyEq S Γ (B.tsubst1 (.fst p)) T :=
  h.toHead hSig

theorem HasType.inv_inl {S : Sig} (hSig : SigWf S) {d n : Nat} {Γ : Ctx d n}
    {t : Tm d n} {T : Ty d n} (h : HasType S Γ (.inl t) T) :
    ∃ A B, TyWf S Γ A ∧ TyWf S Γ B ∧ HasType S Γ t A ∧ TyEq S Γ (.sum A B) T :=
  h.toHead hSig

theorem HasType.inv_inr {S : Sig} (hSig : SigWf S) {d n : Nat} {Γ : Ctx d n}
    {u : Tm d n} {T : Ty d n} (h : HasType S Γ (.inr u) T) :
    ∃ A B, TyWf S Γ A ∧ TyWf S Γ B ∧ HasType S Γ u B ∧ TyEq S Γ (.sum A B) T :=
  h.toHead hSig

theorem HasType.inv_plam {S : Sig} (hSig : SigWf S) {d n : Nat} {Γ : Ctx d n}
    {t : Tm (d + 1) n} {T : Ty d n} (h : HasType S Γ (.plam t) T) :
    ∃ A a0 a1, TyWf S Γ.dshift A ∧ HasType S Γ.dshift t A ∧
      TmEq S Γ (t.dsubst1 .zero) a0 (A.dsubst1 .zero) ∧
      TmEq S Γ (t.dsubst1 .one) a1 (A.dsubst1 .one) ∧
      TyEq S Γ (.pathP A a0 a1) T :=
  h.toHead hSig

theorem HasType.inv_papp {S : Sig} (hSig : SigWf S) {d n : Nat} {Γ : Ctx d n}
    {p : Tm d n} {r : Dim d} {T : Ty d n} (h : HasType S Γ (.papp p r) T) :
    ∃ A a0 a1, HasType S Γ p (.pathP A a0 a1) ∧ TyEq S Γ (A.dsubst1 r) T :=
  h.toHead hSig

theorem HasType.inv_emptyRec {S : Sig} (hSig : SigWf S) {d n : Nat} {Γ : Ctx d n}
    {C : Ty d (n + 1)} {t : Tm d n} {T : Ty d n} (h : HasType S Γ (.emptyRec C t) T) :
    TyWf S (.snoc Γ .empty) C ∧ HasType S Γ t .empty ∧ TyEq S Γ (C.tsubst1 t) T :=
  h.toHead hSig

theorem HasType.inv_boolRec {S : Sig} (hSig : SigWf S) {d n : Nat} {Γ : Ctx d n}
    {C : Ty d (n + 1)} {t u0 u1 : Tm d n} {T : Ty d n} (h : HasType S Γ (.boolRec C t u0 u1) T) :
    TyWf S (.snoc Γ .bool) C ∧ HasType S Γ t .bool ∧
    HasType S Γ u0 (C.tsubst1 .true) ∧ HasType S Γ u1 (C.tsubst1 .false) ∧
    TyEq S Γ (C.tsubst1 t) T :=
  h.toHead hSig

theorem HasType.inv_natRec {S : Sig} (hSig : SigWf S) {d n : Nat} {Γ : Ctx d n}
    {C : Ty d (n + 1)} {z : Tm d n} {s : Tm d (n + 2)} {t : Tm d n} {T : Ty d n}
    (h : HasType S Γ (.natRec C z s t) T) :
    TyWf S (.snoc Γ .nat) C ∧ HasType S Γ z (C.tsubst1 .zero) ∧
    HasType S (.snoc (.snoc Γ .nat) C) s (C.tsubst TSub.natStep) ∧
    HasType S Γ t .nat ∧ TyEq S Γ (C.tsubst1 t) T :=
  h.toHead hSig

theorem HasType.inv_sumRec {S : Sig} (hSig : SigWf S) {d n : Nat} {Γ : Ctx d n}
    {C : Ty d (n + 1)} {u v : Tm d (n + 1)} {t : Tm d n} {T : Ty d n}
    (h : HasType S Γ (.sumRec C u v t) T) :
    ∃ A B, TyWf S Γ A ∧ TyWf S Γ B ∧ TyWf S (.snoc Γ (.sum A B)) C ∧
      HasType S (.snoc Γ A) u (C.tsubst TSub.inlSub) ∧
      HasType S (.snoc Γ B) v (C.tsubst TSub.inrSub) ∧
      HasType S Γ t (.sum A B) ∧ TyEq S Γ (C.tsubst1 t) T :=
  h.toHead hSig

theorem HasType.inv_succ {S : Sig} (hSig : SigWf S) {d n : Nat} {Γ : Ctx d n}
    {t : Tm d n} {T : Ty d n} (h : HasType S Γ (.succ t) T) :
    HasType S Γ t .nat ∧ TyEq S Γ .nat T :=
  h.toHead hSig

end Feijoa.Rules
