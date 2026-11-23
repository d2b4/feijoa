import Feijoa.Model.Interp.Base

/-!
# Semantic Soundness of Core `F1`/`F2` Term Rules, Eliminators, β/η & Systems (`Feijoa.Model.Interp.Core`)
-/

namespace Feijoa.Model

open Feijoa.Syntax
open Feijoa.Rules

/-! ## 3. Core Term Typing, Eliminators, β/η & Partial Systems -/

theorem termOk_var {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (x : Fin n) :
    TermOk S Φ Γ (.var x) (Γ.lookup x) := by
  intro k ρ σ1 σ2 _ hΓ l R hA
  obtain ⟨l', R', hA', hx⟩ := ctxRel_lookup hΓ x
  have h1 := semTyAt_mono (Nat.le_max_left l l') hA
  have h2 := semTyAt_mono (Nat.le_max_right l l') hA'
  have hEq : R = R' := semTyAt_unique_left h1 h2
  subst hEq; exact hx

theorem termOk_const {S_top S : Sig} (hPref : SigPrefix S S_top) (hSigOk : SigOk S_top S)
    {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {c : DeclId} {decl : Decl}
    (hlook : S.lookup c = some decl) :
    TermOk S_top Φ Γ (.const c) decl.ty.closedShift := by
  intro k ρ σ1 σ2 _ _ l R hA
  obtain ⟨_, body, hkind, hbody⟩ := hSigOk c decl hlook
  have htop : S_top.lookup c = some decl := hPref c decl hlook
  rw [ty_eval_closedShift, ty_eval_closedShift] at hA
  have hA0 : SemTyAt S_top l ((decl.ty.dsubst (DSub.closed (d := k))).tsubst TSub.id)
      ((decl.ty.dsubst (DSub.closed (d := k))).tsubst TSub.id) R := by
    rwa [ty_closedShift_dsubst0]
  have hb := hbody (k := k) (ρ := DSub.closed) (σ1 := TSub.id) (σ2 := TSub.id) (faceSat_nil _) trivial hA0
  rw [tm_closedShift_dsubst0] at hb
  have hStep : ∀ {m : Nat} (τ : DSub m k), Steps S_top ((Tm.const c).dsubst τ) (body.closedShift.dsubst τ) := by
    intro m τ
    rcases hkind with hdef | hopq
    · have hdecl : decl = ⟨decl.ty, .defDecl body⟩ := by cases decl; cases hdef; rfl
      rw [hdecl] at htop
      simpa only [Tm.dsubst, Tm.closedShift_dsubst] using Steps.single (Step.const_def htop)
    · have hdecl : decl = ⟨decl.ty, .opaqueDecl body⟩ := by cases decl; cases hopq; rfl
      rw [hdecl] at htop
      simpa only [Tm.dsubst, Tm.closedShift_dsubst] using Steps.single (Step.const_opaque htop)
  exact (semTyAt_valid hA).coh_exp_step_both hb hStep hStep

theorem tmEqOk_const_delta {S_top S : Sig} (hPref : SigPrefix S S_top) (hSigOk : SigOk S_top S)
    {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {c : DeclId} {A : Ty 0 0} {body : Tm 0 0}
    (hlook : S.lookup c = some ⟨A, .defDecl body⟩) :
    TmEqOk S_top Φ Γ (.const c) body.closedShift A.closedShift := by
  intro k ρ σ1 σ2 _ _ l R hA
  obtain ⟨_, body', hkind, hbody⟩ := hSigOk c ⟨A, .defDecl body⟩ hlook
  have hbeq : body' = body := by rcases hkind with h | h <;> cases h; rfl
  subst hbeq
  have htop : S_top.lookup c = some ⟨A, .defDecl body'⟩ := hPref c _ hlook
  rw [ty_eval_closedShift, ty_eval_closedShift] at hA
  have hA0 : SemTyAt S_top l ((A.dsubst (DSub.closed (d := k))).tsubst TSub.id)
      ((A.dsubst (DSub.closed (d := k))).tsubst TSub.id) R := by
    rwa [ty_closedShift_dsubst0]
  have hb := hbody (k := k) (ρ := DSub.closed) (σ1 := TSub.id) (σ2 := TSub.id) (faceSat_nil _) trivial hA0
  rw [tm_closedShift_dsubst0] at hb
  simp only [Tm.dsubst, Tm.tsubst, tm_eval_closedShift]
  refine (semTyAt_valid hA).coh_exp_step_left hb fun τ => ?_
  simpa only [Tm.dsubst, Tm.closedShift_dsubst] using Steps.single (Step.const_def htop)

theorem tmEqOk_ann_beta {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t : Tm d n} {A : Ty d n} (ht : TermOk S Φ Γ t A) :
    TmEqOk S Φ Γ (.ann t A) t A := by
  intro k ρ σ1 σ2 hΦ hΓ l R hA
  exact (semTyAt_valid hA).coh_exp_step_left (ht hΦ hΓ hA) fun _ => Steps.single (.ann _ _)

theorem tmEqOk_ann_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t t' : Tm d n} {A A' : Ty d n} (ht : TmEqOk S Φ Γ t t' A) :
    TmEqOk S Φ Γ (.ann t A) (.ann t' A') A := by
  intro k ρ σ1 σ2 hΦ hΓ l R hA
  exact (semTyAt_valid hA).coh_exp_step_both (ht hΦ hΓ hA)
    (fun _ => Steps.single (.ann _ _)) (fun _ => Steps.single (.ann _ _))

theorem termOk_tt {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} :
    TermOk S Φ Γ .tt .unit := by
  intro k ρ σ1 σ2 _ _ l R hA
  have hEq : R = UnitPer S := semTyAt_unique_left hA semTyAt_unit
  subst hEq; exact fun {_} _ => ⟨.refl, .refl⟩

theorem tmEqOk_unit_eta {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t u : Tm d n} (ht : TermOk S Φ Γ t .unit) (hu : TermOk S Φ Γ u .unit) :
    TmEqOk S Φ Γ t u .unit := by
  intro k ρ σ1 σ2 hΦ hΓ l R hA
  have hEq : R = UnitPer S := semTyAt_unique_left hA semTyAt_unit
  subst hEq
  have ht' : (UnitPer S).rel DSub.id ((t.dsubst ρ).tsubst σ1) ((t.dsubst ρ).tsubst σ1) :=
    ht hΦ (ctxRel_refl_left hΓ) (semTyAt_unit (l := 0))
  have hu' : (UnitPer S).rel DSub.id ((u.dsubst ρ).tsubst σ2) ((u.dsubst ρ).tsubst σ2) :=
    hu hΦ (ctxRel_refl_right hΓ) (semTyAt_unit (l := 0))
  exact fun {_} τ => ⟨(ht' τ).1, (hu' τ).2⟩

theorem termOk_true {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} :
    TermOk S Φ Γ .true .bool := by
  intro k ρ σ1 σ2 _ _ l R hA
  have hEq : R = BoolPer S := semTyAt_unique_left hA semTyAt_bool
  subst hEq; exact Or.inl fun _ => ⟨.refl, .refl⟩

theorem termOk_false {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} :
    TermOk S Φ Γ .false .bool := by
  intro k ρ σ1 σ2 _ _ l R hA
  have hEq : R = BoolPer S := semTyAt_unique_left hA semTyAt_bool
  subst hEq; exact Or.inr fun _ => ⟨.refl, .refl⟩

theorem termOk_zero {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} :
    TermOk S Φ Γ .zero .nat := by
  intro k ρ σ1 σ2 _ _ l R hA
  have hEq : R = NatPer S := semTyAt_unique_left hA semTyAt_nat
  subst hEq; exact ⟨0, fun _ => ⟨.refl, .refl⟩⟩

theorem tmEqOk_succ_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t t' : Tm d n} (ht : TmEqOk S Φ Γ t t' .nat) :
    TmEqOk S Φ Γ (.succ t) (.succ t') .nat := by
  intro k ρ σ1 σ2 hΦ hΓ l R hA
  have hEq : R = NatPer S := semTyAt_unique_left hA semTyAt_nat
  subst hEq
  obtain ⟨m, hm⟩ := ht hΦ hΓ (semTyAt_nat (l := 0))
  refine ⟨m + 1, fun τ => ⟨_, _, .refl, .refl, ?_⟩⟩
  have hres := (perValid_natPerN (S := S) m (d := k)).res τ hm
  cases m <;> exact fun {_} => hres

theorem tmEqOk_emptyRec_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {C C' : Ty d (n + 1)} {t t' : Tm d n} (ht : TmEqOk S Φ Γ t t' .empty) :
    TmEqOk S Φ Γ (.emptyRec C t) (.emptyRec C' t') (C.tsubst1 t) := by
  intro k ρ σ1 σ2 hΦ hΓ _ _ _
  exact False.elim (ht hΦ hΓ (semTyAt_empty (l := 0)))

theorem tmEqOk_boolRec_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {C C' : Ty d (n + 1)} {t t' u0 u0' u1 u1' : Tm d n}
    (hC : TyEqOk S Φ (.snoc Γ .bool) C C')
    (ht : TmEqOk S Φ Γ t t' .bool)
    (hu0 : TmEqOk S Φ Γ u0 u0' (C.tsubst1 .true))
    (hu1 : TmEqOk S Φ Γ u1 u1' (C.tsubst1 .false)) :
    TmEqOk S Φ Γ (.boolRec C t u0 u1) (.boolRec C' t' u0' u1') (C.tsubst1 t) := by
  have hCC := tyEqOk_refl_left hC
  obtain ⟨lC, hCC⟩ := hCC
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  have hRv := semTyAt_valid hR
  have hbool := ht hΦ hΓ (semTyAt_bool (l := 0))
  rcases hbool with hT | hF
  · have htTrue : (BoolPer S).rel DSub.id ((t.dsubst ρ).tsubst σ1) .true :=
      Or.inl fun τ => ⟨(hT τ).1, .refl⟩
    have hCT : ∃ RT, SemTyAt S lC (((C.tsubst1 .true).dsubst ρ).tsubst σ1)
        (((C.tsubst1 .true).dsubst ρ).tsubst σ2) RT := by
      obtain ⟨RT, hRT⟩ := hCC hΦ (ctxRel_snoc_ext hΓ (semTyAt_bool (l := 0)) (a1 := .true) (a2 := .true)
        (Or.inl fun _ => ⟨.refl, .refl⟩))
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRT
      refine ⟨RT, ?_⟩
      simpa only [ty_eval_tsubst1, Tm.dsubst, Tm.tsubst] using hRT
    obtain ⟨RT, hRT⟩ := hCT
    obtain ⟨Rmid, hRmid⟩ := hCC hΦ (ctxRel_snoc_ext (ctxRel_refl_left hΓ) (semTyAt_bool (l := 0)) htTrue)
    rw [ty_tsubst_cons, ty_tsubst_cons, ← ty_eval_tsubst1] at hRmid
    have hEq1 : R = Rmid := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lC) hR)
      (semTyAt_mono (Nat.le_max_right l lC) hRmid)
    have hEq2 : Rmid = RT := semTyAt_unique_mid hRmid (by simpa only [ty_eval_tsubst1, Tm.dsubst, Tm.tsubst] using hRT)
    subst hEq1; subst hEq2
    have hu := hu0 hΦ hΓ hRT
    refine hRv.coh_exp hu fun τ => ⟨((u0.dsubst ρ).tsubst σ1).dsubst τ,
      ((u0'.dsubst ρ).tsubst σ2).dsubst τ, ?_, ?_, hRv.res τ (hRv.refl_left hu), hRv.res τ (hRv.refl_right hu)⟩
    · simp only [Tm.dsubst, Tm.tsubst]
      exact (steps_boolRec (hT τ).1).trans (Steps.single (.boolRec_true _ _ _))
    · simp only [Tm.dsubst, Tm.tsubst]
      exact (steps_boolRec (hT τ).2).trans (Steps.single (.boolRec_true _ _ _))
  · have htFalse : (BoolPer S).rel DSub.id ((t.dsubst ρ).tsubst σ1) .false :=
      Or.inr fun τ => ⟨(hF τ).1, .refl⟩
    have hCF : ∃ RF, SemTyAt S lC (((C.tsubst1 .false).dsubst ρ).tsubst σ1)
        (((C.tsubst1 .false).dsubst ρ).tsubst σ2) RF := by
      obtain ⟨RF, hRF⟩ := hCC hΦ (ctxRel_snoc_ext hΓ (semTyAt_bool (l := 0)) (a1 := .false) (a2 := .false)
        (Or.inr fun _ => ⟨.refl, .refl⟩))
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRF
      refine ⟨RF, ?_⟩
      simpa only [ty_eval_tsubst1, Tm.dsubst, Tm.tsubst] using hRF
    obtain ⟨RF, hRF⟩ := hCF
    obtain ⟨Rmid, hRmid⟩ := hCC hΦ (ctxRel_snoc_ext (ctxRel_refl_left hΓ) (semTyAt_bool (l := 0)) htFalse)
    rw [ty_tsubst_cons, ty_tsubst_cons, ← ty_eval_tsubst1] at hRmid
    have hEq1 : R = Rmid := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lC) hR)
      (semTyAt_mono (Nat.le_max_right l lC) hRmid)
    have hEq2 : Rmid = RF := semTyAt_unique_mid hRmid (by simpa only [ty_eval_tsubst1, Tm.dsubst, Tm.tsubst] using hRF)
    subst hEq1; subst hEq2
    have hu := hu1 hΦ hΓ hRF
    refine hRv.coh_exp hu fun τ => ⟨((u1.dsubst ρ).tsubst σ1).dsubst τ,
      ((u1'.dsubst ρ).tsubst σ2).dsubst τ, ?_, ?_, hRv.res τ (hRv.refl_left hu), hRv.res τ (hRv.refl_right hu)⟩
    · simp only [Tm.dsubst, Tm.tsubst]
      exact (steps_boolRec (hF τ).1).trans (Steps.single (.boolRec_false _ _ _))
    · simp only [Tm.dsubst, Tm.tsubst]
      exact (steps_boolRec (hF τ).2).trans (Steps.single (.boolRec_false _ _ _))

theorem tmEqOk_boolRec_true {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {C : Ty d (n + 1)} {u0 u1 : Tm d n} (hu0 : TermOk S Φ Γ u0 (C.tsubst1 .true)) :
    TmEqOk S Φ Γ (.boolRec C .true u0 u1) u0 (C.tsubst1 .true) := by
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  exact (semTyAt_valid hR).coh_exp_step_left (hu0 hΦ hΓ hR) fun _ => Steps.single (.boolRec_true _ _ _)

theorem tmEqOk_boolRec_false {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {C : Ty d (n + 1)} {u0 u1 : Tm d n} (hu1 : TermOk S Φ Γ u1 (C.tsubst1 .false)) :
    TmEqOk S Φ Γ (.boolRec C .false u0 u1) u1 (C.tsubst1 .false) := by
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  exact (semTyAt_valid hR).coh_exp_step_left (hu1 hΦ hΓ hR) fun _ => Steps.single (.boolRec_false _ _ _)

/-- Closed canonical numeral `n : Nat` at open dimension `d`. -/
private def numTm {d : Nat} : Nat → Tm d 0
  | 0 => .zero
  | m + 1 => .succ (numTm m)

private theorem numTm_dsubst {m k : Nat} (τ : DSub m k) : ∀ n : Nat, (numTm n).dsubst τ = numTm n
  | 0 => rfl
  | n + 1 => congrArg Tm.succ (numTm_dsubst τ n)

private theorem numTm_natPerN {S : Sig} : ∀ (n : Nat) {d k : Nat} {ψ : DSub k d},
    (NatPerN S n).rel ψ (numTm n) (numTm n)
  | 0, _, _, _ => fun τ => by rw [numTm_dsubst]; exact ⟨.refl, .refl⟩
  | n + 1, _, _, _ => fun τ => by
      rw [numTm_dsubst]
      exact ⟨numTm n, numTm n, .refl, .refl, numTm_natPerN n⟩

/-- Key property of `NatPerN S n`: every `NatPerN S n` is a subsingleton PER
    (any two terms evaluating to numeral `n` are related at every restriction). -/
private theorem natPerN_subsingleton {S : Sig} :
    ∀ (n : Nat) {d1 d2 d3 k : Nat} {ψ1 : DSub k d1} {ψ2 : DSub k d2} {ψ3 : DSub k d3}
      {u1 u2 : Tm k 0},
      (NatPerN S n).rel ψ1 u1 u1 → (NatPerN S n).rel ψ2 u2 u2 → (NatPerN S n).rel ψ3 u1 u2
  | 0, _, _, _, _, _, _, _, _, _, h1, h2 => fun τ => ⟨(h1 τ).1, (h2 τ).1⟩
  | n + 1, _, _, _, _, _, _, _, _, _, h1, h2 => fun τ => by
      obtain ⟨v1, _, hs1, _, hv1⟩ := h1 τ
      obtain ⟨v2, _, hs2, _, hv2⟩ := h2 τ
      have hv1' := (perValid_natPerN (S := S) n (d := _)).refl_left hv1
      have hv2' := (perValid_natPerN (S := S) n (d := _)).refl_left hv2
      exact ⟨v1, v2, hs1, hs2, natPerN_subsingleton n hv1' hv2'⟩

theorem tmEqOk_natRec_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {C C' : Ty d (n + 1)} {z z' : Tm d n} {s s' : Tm d (n + 2)} {t t' : Tm d n}
    (hC : TyOk S Φ (.snoc Γ .nat) C)
    (hz : TmEqOk S Φ Γ z z' (C.tsubst1 .zero))
    (hs : TmEqOk S Φ (.snoc (.snoc Γ .nat) C) s s' (C.tsubst TSub.natStep))
    (ht : TmEqOk S Φ Γ t t' .nat) :
    TmEqOk S Φ Γ (.natRec C z s t) (.natRec C' z' s' t') (C.tsubst1 t) := by
  obtain ⟨lC, hC⟩ := hC
  have hInd : ∀ (m : Nat) {C_l C_r : Ty d (n + 1)} {z z' : Tm d n} {s s' : Tm d (n + 2)},
      TmEqOk S Φ Γ z z' (C.tsubst1 .zero) →
      TmEqOk S Φ (.snoc (.snoc Γ .nat) C) s s' (C.tsubst TSub.natStep) →
      ∀ {k : Nat} {ρ : DSub k d} {σ1 σ2 : TSub k 0 n} {u1 u2 : Tm k 0},
        FaceSat ρ Φ → CtxRel S Γ ρ σ1 σ2 →
        (NatPerN S m (d := k)).rel DSub.id u1 u2 →
        ∀ {l : Nat} {Trhs : Ty k 0} {R : CubPer k},
          SemTyAt S l (((C.dsubst ρ).tsubst (TSub.lift σ1)).tsubst1 u1) Trhs R →
          R.rel DSub.id
            (.natRec ((C_l.dsubst ρ).tsubst (TSub.lift σ1)) ((z.dsubst ρ).tsubst σ1) ((s.dsubst ρ).tsubst (TSub.lift2 σ1)) u1)
            (.natRec ((C_r.dsubst ρ).tsubst (TSub.lift σ2)) ((z'.dsubst ρ).tsubst σ2) ((s'.dsubst ρ).tsubst (TSub.lift2 σ2)) u2) := by
    intro m
    induction m with
    | zero =>
      intro C_l C_r z z' s s' hz _ k ρ σ1 σ2 u1 u2 hΦ hΓ hu l Trhs R hR
      have hRv := semTyAt_valid hR
      have hu0 : (NatPer S).rel DSub.id u1 .zero := ⟨0, fun τ => ⟨(hu τ).1, .refl⟩⟩
      obtain ⟨RZ, hRZ⟩ := hC hΦ (ctxRel_snoc_ext hΓ (semTyAt_nat (l := 0)) (a1 := .zero) (a2 := .zero)
        ⟨0, fun _ => ⟨.refl, .refl⟩⟩)
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRZ
      obtain ⟨Rmid, hRmid⟩ := hC hΦ (ctxRel_snoc_ext (ctxRel_refl_left hΓ) (semTyAt_nat (l := 0)) hu0)
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRmid
      have hEq1 : R = Rmid := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lC) hR)
        (semTyAt_mono (Nat.le_max_right l lC) hRmid)
      have hEq2 : Rmid = RZ := semTyAt_unique_mid hRmid hRZ
      subst hEq1; subst hEq2
      have hz' := hz hΦ hΓ (by simpa only [ty_eval_tsubst1, Tm.dsubst, Tm.tsubst] using hRZ)
      refine hRv.coh_exp hz' fun τ => ⟨((z.dsubst ρ).tsubst σ1).dsubst τ,
        ((z'.dsubst ρ).tsubst σ2).dsubst τ, ?_, ?_, hRv.res τ (hRv.refl_left hz'), hRv.res τ (hRv.refl_right hz')⟩
      · simp only [Tm.dsubst]
        exact (steps_natRec (hu τ).1).trans (Steps.single (.natRec_zero _ _ _))
      · simp only [Tm.dsubst]
        exact (steps_natRec (hu τ).2).trans (Steps.single (.natRec_zero _ _ _))
    | succ m ih =>
      intro C_l C_r z z' s s' hz hs k ρ σ1 σ2 u1 u2 hΦ hΓ hu l Trhs R hR
      have hRv := semTyAt_valid hR
      let C1 := (C_l.dsubst ρ).tsubst (TSub.lift σ1)
      let C2 := (C_r.dsubst ρ).tsubst (TSub.lift σ2)
      let z1 := (z.dsubst ρ).tsubst σ1
      let z2 := (z'.dsubst ρ).tsubst σ2
      let s1 := (s.dsubst ρ).tsubst (TSub.lift2 σ1)
      let s2 := (s'.dsubst ρ).tsubst (TSub.lift2 σ2)
      let rec1 := Tm.natRec C1 z1 s1 (numTm m)
      let rec2 := Tm.natRec C2 z2 s2 (numTm m)
      let w1 := s1.tsubst2 (numTm m) rec1
      let w2 := s2.tsubst2 (numTm m) rec2
      have hNumM : (NatPerN S m (d := k)).rel DSub.id (numTm m) (numTm m) := numTm_natPerN m
      have hSuccNum : (NatPer S).rel DSub.id u1 (.succ (numTm m)) :=
        ⟨m + 1, natPerN_subsingleton (m + 1) (d1 := k) (d2 := k) (d3 := k)
          (ψ1 := DSub.id) (ψ2 := DSub.id) (ψ3 := DSub.id)
          ((perValid_natPerN (m + 1) (d := k)).refl_left (ψ := DSub.id) hu)
          (numTm_natPerN (m + 1) (d := k) (ψ := DSub.id))⟩
      obtain ⟨RCm, hRCm⟩ := hC hΦ (ctxRel_snoc_ext (A := .nat) hΓ (semTyAt_nat (l := 0)) ⟨m, hNumM⟩)
      have hRec : RCm.rel DSub.id rec1 rec2 := by
        rw [ty_tsubst_cons, ty_tsubst_cons] at hRCm
        exact ih hz hs hΦ hΓ hNumM hRCm
      have hΓ2 := ctxRel_snoc_ext (ctxRel_snoc_ext (A := .nat) hΓ (semTyAt_nat (l := 0)) ⟨m, hNumM⟩) hRCm hRec
      obtain ⟨Rmid, hRmid⟩ := hC hΦ (ctxRel_snoc_ext (A := .nat) (ctxRel_refl_left hΓ) (semTyAt_nat (l := 0)) hSuccNum)
      obtain ⟨Rstep, hRstep⟩ := hC hΦ (ctxRel_snoc_ext (A := .nat) hΓ (semTyAt_nat (l := 0)) ⟨m + 1, numTm_natPerN (m + 1) (d := k) (ψ := DSub.id)⟩)
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRmid hRstep
      have hEq1 : R = Rmid := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lC) hR)
        (semTyAt_mono (Nat.le_max_right l lC) hRmid)
      have hEq2 : Rmid = Rstep := semTyAt_unique_mid hRmid hRstep
      subst hEq1; subst hEq2
      have hNatStepEq : ∀ {p : Nat} (ρ' : DSub p d) (σ' : TSub p 0 n) (a b : Tm p 0),
          ((C.tsubst TSub.natStep).dsubst ρ').tsubst (tsubCons b (tsubCons a σ')) =
          ((C.dsubst ρ').tsubst (TSub.lift σ')).tsubst1 (.succ a) := by
        intro p ρ' σ' a b
        rw [Ty.tsubst_dsubst_comm, TSub.natStep_dsubst, ty_tsubst_cons2, Ty.natStep_tsubst,
          Ty.tsubst2, Ty.tsubst_comp, TSub.pair2_natStep, Ty.tsubst1]
      have hw12 : R.rel DSub.id w1 w2 := by
        have hSt : SemTyAt S lC
            (((C.tsubst TSub.natStep).dsubst ρ).tsubst (tsubCons rec1 (tsubCons (numTm m) σ1)))
            (((C.tsubst TSub.natStep).dsubst ρ).tsubst (tsubCons rec2 (tsubCons (numTm m) σ2))) R := by
          rw [hNatStepEq, hNatStepEq]; exact hRstep
        have h0 := hs hΦ hΓ2 hSt
        rwa [tm_tsubst_cons2, tm_tsubst_cons2] at h0
      refine hRv.coh_exp hw12 fun {p} τ => ?_
      obtain ⟨v1, v2, hs1, hs2, hv12⟩ := hu τ
      have hv1 : (NatPerN S m (d := p)).rel DSub.id v1 (numTm m) :=
        natPerN_subsingleton m ((perValid_natPerN m).refl_left hv12) (numTm_natPerN m (d := p) (ψ := DSub.id))
      have hv2 : (NatPerN S m (d := p)).rel DSub.id v2 (numTm m) :=
        natPerN_subsingleton m ((perValid_natPerN m).refl_right hv12) (numTm_natPerN m (d := p) (ψ := DSub.id))
      have hv1s : (NatPer S).rel DSub.id (.succ v1) (.succ (numTm m)) :=
        ⟨m + 1, fun η => ⟨v1.dsubst η, numTm m, .refl, by simp only [Tm.dsubst, numTm_dsubst]; exact .refl, by
          have hres := (perValid_natPerN (S := S) m (d := p)).res η hv1
          rw [numTm_dsubst] at hres
          cases m <;> exact fun {_} => hres⟩⟩
      have hv2s : (NatPer S).rel DSub.id (.succ v2) (.succ (numTm m)) :=
        ⟨m + 1, fun η => ⟨v2.dsubst η, numTm m, .refl, by simp only [Tm.dsubst, numTm_dsubst]; exact .refl, by
          have hres := (perValid_natPerN (S := S) m (d := p)).res η hv2
          rw [numTm_dsubst] at hres
          cases m <;> exact fun {_} => hres⟩⟩
      have hΦτ := faceSat_mono τ hΦ
      have hΓτ := ctxRel_res τ hΓ
      have hStepτ : SemTyAt S lC
          (((C.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ1))).tsubst1 (.succ (numTm m)))
          (((C.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ2))).tsubst1 (.succ (numTm m)))
          (R.res τ) := by
        have h0 := semTyAt_dsubst τ hRstep
        rw [Ty.tsubst1_dsubst, Ty.tsubst1_dsubst, Ty.tsubst_dsubst_comm, Ty.tsubst_dsubst_comm,
          Ty.dsubst_comp, TSub.dsubst_lift, TSub.dsubst_lift] at h0
        simpa only [numTm, Tm.dsubst, numTm_dsubst] using h0
      have hEval1 : ∀ (X : Ty d (n + 1)), (X.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ1)) =
          ((X.dsubst ρ).tsubst (TSub.lift σ1)).dsubst τ := fun X => by
        rw [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift]
      have hEval2 : ∀ (X : Ty d (n + 1)), (X.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ2)) =
          ((X.dsubst ρ).tsubst (TSub.lift σ2)).dsubst τ := fun X => by
        rw [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift]
      -- Left branch: `s1[τ][v1, natRec ... v1] ~ w1[τ]`
      have hΓ1τ := ctxRel_refl_left hΓτ
      obtain ⟨R1v, hR1v⟩ := hC hΦτ (ctxRel_snoc_ext (A := .nat) hΓ1τ (semTyAt_nat (l := 0)) ⟨m, hv1⟩)
      have hRec1v : R1v.rel DSub.id
          (.natRec (C1.dsubst τ) (z1.dsubst τ) (s1.dsubst τ) v1) (rec1.dsubst τ) := by
        have h0 := ih (C_l := C_l) (C_r := C_l) (tmEqOk_refl_left hz) (tmEqOk_refl_left hs)
          hΦτ hΓ1τ hv1 (by rwa [ty_tsubst_cons, ty_tsubst_cons] at hR1v)
        rw [hEval1 C_l, ← TSub.dsubst_lift2, ← Tm.dsubst_comp, ← Tm.dsubst_comp,
          ← Tm.tsubst_dsubst_comm, ← Tm.tsubst_dsubst_comm] at h0
        simpa only [rec1, Tm.dsubst, numTm_dsubst] using h0
      obtain ⟨R1s, hR1s⟩ := hC hΦτ (ctxRel_snoc_ext (A := .nat) hΓ1τ (semTyAt_nat (l := 0)) hv1s)
      rw [ty_tsubst_cons, ty_tsubst_cons] at hR1s
      have hR1sEq : R1s = R.res τ := semTyAt_unique_mid hR1s hStepτ
      subst hR1sEq
      have hΓ1v2 := ctxRel_snoc_ext (ctxRel_snoc_ext (A := .nat) hΓ1τ (semTyAt_nat (l := 0)) ⟨m, hv1⟩) hR1v hRec1v
      have hLeftRel : R.rel τ ((s1.dsubst τ).tsubst2 v1 (.natRec (C1.dsubst τ) (z1.dsubst τ) (s1.dsubst τ) v1))
          (w1.dsubst τ) := by
        have h0 := (tmEqOk_refl_left hs) hΦτ hΓ1v2 (by rw [hNatStepEq, hNatStepEq]; exact hR1s)
        rw [tm_tsubst_cons2, tm_tsubst_cons2, ← TSub.dsubst_lift2, ← Tm.dsubst_comp,
          ← Tm.tsubst_dsubst_comm] at h0
        simpa only [CubPer.res_rel, DSub.id_comp, w1, Tm.tsubst2_dsubst, numTm_dsubst] using h0
      -- Right branch: `s2[τ][v2, natRec ... v2] ~ w2[τ]`
      have hΓ2τ := ctxRel_refl_right hΓτ
      obtain ⟨R2v, hR2v⟩ := hC hΦτ (ctxRel_snoc_ext (A := .nat) hΓ2τ (semTyAt_nat (l := 0)) ⟨m, hv2⟩)
      have hRec2v : R2v.rel DSub.id
          (.natRec (C2.dsubst τ) (z2.dsubst τ) (s2.dsubst τ) v2) (rec2.dsubst τ) := by
        have h0 := ih (C_l := C_r) (C_r := C_r) (tmEqOk_refl_right hz) (tmEqOk_refl_right hs)
          hΦτ hΓ2τ hv2 (by rwa [ty_tsubst_cons, ty_tsubst_cons] at hR2v)
        rw [hEval2 C_r, ← TSub.dsubst_lift2, ← Tm.dsubst_comp, ← Tm.dsubst_comp,
          ← Tm.tsubst_dsubst_comm, ← Tm.tsubst_dsubst_comm] at h0
        simpa only [rec2, Tm.dsubst, numTm_dsubst] using h0
      obtain ⟨R2s, hR2s⟩ := hC hΦτ (ctxRel_snoc_ext (A := .nat) hΓ2τ (semTyAt_nat (l := 0)) hv2s)
      rw [ty_tsubst_cons, ty_tsubst_cons] at hR2s
      have hR2sEq : R2s = R.res τ := semTyAt_unique_right hR2s hStepτ
      subst hR2sEq
      have hΓ2v2 := ctxRel_snoc_ext (ctxRel_snoc_ext (A := .nat) hΓ2τ (semTyAt_nat (l := 0)) ⟨m, hv2⟩) hR2v hRec2v
      have hRightRel : R.rel τ ((s2.dsubst τ).tsubst2 v2 (.natRec (C2.dsubst τ) (z2.dsubst τ) (s2.dsubst τ) v2))
          (w2.dsubst τ) := by
        have h0 := (tmEqOk_refl_right hs) hΦτ hΓ2v2 (by rw [hNatStepEq, hNatStepEq]; exact hR2s)
        rw [tm_tsubst_cons2, tm_tsubst_cons2, ← TSub.dsubst_lift2, ← Tm.dsubst_comp,
          ← Tm.tsubst_dsubst_comm] at h0
        simpa only [CubPer.res_rel, DSub.id_comp, w2, Tm.tsubst2_dsubst, numTm_dsubst] using h0
      exact ⟨(s1.dsubst τ).tsubst2 v1 (.natRec (C1.dsubst τ) (z1.dsubst τ) (s1.dsubst τ) v1),
        (s2.dsubst τ).tsubst2 v2 (.natRec (C2.dsubst τ) (z2.dsubst τ) (s2.dsubst τ) v2),
        (steps_natRec hs1).trans (Steps.single (.natRec_succ _ _ _ _)),
        (steps_natRec hs2).trans (Steps.single (.natRec_succ _ _ _ _)),
        hLeftRel, hRightRel⟩
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨m, hm⟩ := ht hΦ hΓ (semTyAt_nat (l := 0))
  rw [ty_eval_tsubst1, ty_eval_tsubst1] at hR
  exact hInd m hz hs hΦ hΓ hm hR

theorem tmEqOk_natRec_zero {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {C : Ty d (n + 1)} {z : Tm d n} {s : Tm d (n + 2)}
    (hz : TermOk S Φ Γ z (C.tsubst1 .zero)) :
    TmEqOk S Φ Γ (.natRec C z s .zero) z (C.tsubst1 .zero) := by
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  exact (semTyAt_valid hR).coh_exp_step_left (hz hΦ hΓ hR) fun _ => Steps.single (.natRec_zero _ _ _)

theorem tmEqOk_natRec_succ {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {C : Ty d (n + 1)} {z : Tm d n} {s : Tm d (n + 2)} {t : Tm d n}
    (hC : TyOk S Φ (.snoc Γ .nat) C)
    (hz : TermOk S Φ Γ z (C.tsubst1 .zero))
    (hs : TermOk S Φ (.snoc (.snoc Γ .nat) C) s (C.tsubst TSub.natStep))
    (ht : TermOk S Φ Γ t .nat) :
    TmEqOk S Φ Γ (.natRec C z s (.succ t)) (s.tsubst2 t (.natRec C z s t)) (C.tsubst1 (.succ t)) := by
  have hRec : TermOk S Φ Γ (.natRec C z s t) (C.tsubst1 t) := tmEqOk_natRec_cong hC hz hs ht
  obtain ⟨lC, hC⟩ := hC
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  have ht' := ht hΦ hΓ (semTyAt_nat (l := 0))
  obtain ⟨RCt, hRCt⟩ := hC hΦ (ctxRel_snoc_ext (A := .nat) hΓ (semTyAt_nat (l := 0)) ht')
  rw [ty_tsubst_cons, ty_tsubst_cons, ← ty_eval_tsubst1, ← ty_eval_tsubst1] at hRCt
  have hRec' := hRec hΦ hΓ hRCt
  have hΓ2 := ctxRel_snoc_ext (ctxRel_snoc_ext (A := .nat) hΓ (semTyAt_nat (l := 0)) ht')
    (by rwa [ty_eval_tsubst1, ty_eval_tsubst1, ← ty_tsubst_cons, ← ty_tsubst_cons] at hRCt) hRec'
  have hSt : SemTyAt S l
      (((C.tsubst TSub.natStep).dsubst ρ).tsubst (tsubCons ((Tm.natRec C z s t).dsubst ρ |>.tsubst σ1)
        (tsubCons ((t.dsubst ρ).tsubst σ1) σ1)))
      (((C.tsubst TSub.natStep).dsubst ρ).tsubst (tsubCons ((Tm.natRec C z s t).dsubst ρ |>.tsubst σ2)
        (tsubCons ((t.dsubst ρ).tsubst σ2) σ2))) R := by
    have hEq : ∀ (σ : TSub k 0 n) (b : Tm k 0),
        ((C.tsubst TSub.natStep).dsubst ρ).tsubst (tsubCons b (tsubCons ((t.dsubst ρ).tsubst σ) σ)) =
        (((C.tsubst1 (.succ t)).dsubst ρ).tsubst σ) := fun σ b => by
      rw [Ty.tsubst_dsubst_comm, TSub.natStep_dsubst, ty_tsubst_cons2, Ty.natStep_tsubst,
        Ty.tsubst2, Ty.tsubst_comp, TSub.pair2_natStep, Ty.tsubst1, ty_eval_tsubst1]
      rfl
    rwa [hEq, hEq]
  have hs' := hs hΦ hΓ2 hSt
  rw [tm_tsubst_cons2, tm_tsubst_cons2] at hs'
  have hRhs : ((s.tsubst2 t (.natRec C z s t)).dsubst ρ).tsubst σ2 =
      ((s.dsubst ρ).tsubst (TSub.lift2 σ2)).tsubst2 ((t.dsubst ρ).tsubst σ2)
        (((Tm.natRec C z s t).dsubst ρ).tsubst σ2) := by
    rw [Tm.tsubst2_dsubst, Tm.tsubst2_tsubst]
  rw [hRhs]
  refine (semTyAt_valid hR).coh_exp_step_left hs' fun τ => ?_
  simp only [Tm.dsubst, Tm.tsubst, Tm.tsubst2_dsubst]
  exact Steps.single (.natRec_succ _ _ _ _)

theorem tmEqOk_inl_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B : Ty d n} {t t' : Tm d n} (ht : TmEqOk S Φ Γ t t' A) :
    TmEqOk S Φ Γ (.inl t) (.inl t') (.sum A B) := by
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨RA, RB, hA, _, hEq⟩ := semTyAt_sum_inj hR
  subst hEq
  have ha := ht hΦ hΓ hA
  have hAv := semTyAt_valid hA
  exact Or.inl ⟨_, _, ha, fun τ => ⟨_, _, .refl, .refl, hAv.res τ (hAv.refl_left ha), hAv.res τ (hAv.refl_right ha)⟩⟩

theorem tmEqOk_inr_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B : Ty d n} {u u' : Tm d n} (hu : TmEqOk S Φ Γ u u' B) :
    TmEqOk S Φ Γ (.inr u) (.inr u') (.sum A B) := by
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨RA, RB, _, hB, hEq⟩ := semTyAt_sum_inj hR
  subst hEq
  have hb := hu hΦ hΓ hB
  have hBv := semTyAt_valid hB
  exact Or.inr ⟨_, _, hb, fun τ => ⟨_, _, .refl, .refl, hBv.res τ (hBv.refl_left hb), hBv.res τ (hBv.refl_right hb)⟩⟩

theorem tmEqOk_sumRec_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B : Ty d n} {C C' : Ty d (n + 1)} {u u' v v' : Tm d (n + 1)} {t t' : Tm d n}
    (hA : TyOk S Φ Γ A) (hB : TyOk S Φ Γ B)
    (hC : TyOk S Φ (.snoc Γ (.sum A B)) C)
    (hu : TmEqOk S Φ (.snoc Γ A) u u' (C.tsubst TSub.inlSub))
    (hv : TmEqOk S Φ (.snoc Γ B) v v' (C.tsubst TSub.inrSub))
    (ht : TmEqOk S Φ Γ t t' (.sum A B)) :
    TmEqOk S Φ Γ (.sumRec C u v t) (.sumRec C' u' v' t') (C.tsubst1 t) := by
  obtain ⟨lA, hA⟩ := hA
  obtain ⟨lB, hB⟩ := hB
  obtain ⟨lC, hC⟩ := hC
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  have hRv := semTyAt_valid hR
  obtain ⟨RA, hRA⟩ := hA hΦ hΓ
  obtain ⟨RB, hRB⟩ := hB hΦ hΓ
  have hAv := semTyAt_valid hRA
  have hBv := semTyAt_valid hRB
  have hSum := semTyAt_sum (semTyAt_mono (Nat.le_max_left lA lB) hRA)
    (semTyAt_mono (Nat.le_max_right lA lB) hRB)
  have ht' := ht hΦ hΓ hSum
  rcases ht' with ⟨a1, a2, ha12, hst⟩ | ⟨b1, b2, hb12, hst⟩
  · have htInl : (SumPer S RA RB).rel DSub.id ((t.dsubst ρ).tsubst σ1) (.inl a1) :=
      Or.inl ⟨a1, a1, hAv.refl_left ha12, fun τ => by
        obtain ⟨w1, _, hs1, _, hw1, _⟩ := hst τ
        exact ⟨w1, a1.dsubst τ, hs1, .refl, hw1, hAv.res τ (hAv.refl_left ha12)⟩⟩
    have hInl12 : (SumPer S RA RB).rel DSub.id (.inl a1) (.inl a2) :=
      Or.inl ⟨a1, a2, ha12, fun τ => ⟨a1.dsubst τ, a2.dsubst τ, .refl, .refl,
        hAv.res τ (hAv.refl_left ha12), hAv.res τ (hAv.refl_right ha12)⟩⟩
    obtain ⟨Rmid, hRmid⟩ := hC hΦ (ctxRel_snoc_ext (ctxRel_refl_left hΓ) (semTyAt_refl_left hSum) htInl)
    obtain ⟨Rinl, hRinl⟩ := hC hΦ (ctxRel_snoc_ext hΓ hSum hInl12)
    rw [ty_tsubst_cons, ty_tsubst_cons] at hRmid hRinl
    rw [ty_eval_tsubst1, ty_eval_tsubst1] at hR
    have hEq1 : R = Rmid := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lC) hR)
      (semTyAt_mono (Nat.le_max_right l lC) hRmid)
    have hEq2 : Rmid = Rinl := semTyAt_unique_mid hRmid hRinl
    subst hEq1; subst hEq2
    have hInlEq : ∀ {p : Nat} (ρ' : DSub p d) (σ : TSub p 0 n) (a : Tm p 0),
        ((C.tsubst TSub.inlSub).dsubst ρ').tsubst (tsubCons a σ) =
        ((C.dsubst ρ').tsubst (TSub.lift σ)).tsubst1 (.inl a) := fun ρ' σ a => by
      rw [Ty.tsubst_dsubst_comm, TSub.inlSub_dsubst, ty_tsubst_cons, Ty.inlSub_tsubst,
        Ty.tsubst1, Ty.tsubst_comp, TSub.single_inlSub, Ty.tsubst1]
    have hu' := hu hΦ (ctxRel_snoc_ext hΓ hRA ha12) (by rw [hInlEq, hInlEq]; exact hRinl)
    rw [tm_tsubst_cons, tm_tsubst_cons] at hu'
    refine hRv.coh_exp hu' fun {p} τ => ?_
    obtain ⟨w1, w2, hs1, hs2, hw1, hw2⟩ := hst τ
    rw [DSub.comp_id] at hw1 hw2
    have hΦτ := faceSat_mono τ hΦ
    have hΓτ := ctxRel_res τ hΓ
    have hRinlτ : SemTyAt S lC
        (((C.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ1))).tsubst1 (.inl (a1.dsubst τ)))
        (((C.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ2))).tsubst1 (.inl (a2.dsubst τ)))
        (R.res τ) := by
      have h0 := semTyAt_dsubst τ hRinl
      rw [Ty.tsubst1_dsubst, Ty.tsubst1_dsubst] at h0
      simpa only [Tm.dsubst, Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift] using h0
    have hRAτ : SemTyAt S lA ((A.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1))
        ((A.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2)) (RA.res τ) := by
      have h0 := semTyAt_dsubst τ hRA; simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] using h0
    have hSumτ : SemTyAt S (max lA lB)
        (((Ty.sum A B).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1))
        (((Ty.sum A B).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2)) ((SumPer S RA RB).res τ) := by
      have h0 := semTyAt_dsubst τ hSum
      simpa only [Ty.dsubst, Ty.tsubst, Ty.tsubst_dsubst_comm, Ty.dsubst_comp] using h0
    have hw1' : (RA.res τ).rel DSub.id w1 (a1.dsubst τ) := by simpa only [CubPer.res_rel, DSub.id_comp] using hw1
    have hw2' : (RA.res τ).rel DSub.id w2 (a2.dsubst τ) := by simpa only [CubPer.res_rel, DSub.id_comp] using hw2
    have hInlW1 : ((SumPer S RA RB).res τ).rel DSub.id (.inl w1) (.inl (a1.dsubst τ)) := by
      rw [sumPer_res]
      have hAvτ := hAv.res_valid τ
      exact Or.inl ⟨w1, a1.dsubst τ, hw1', fun η => ⟨w1.dsubst η, (a1.dsubst τ).dsubst η, .refl, .refl,
        hAvτ.res η (hAvτ.refl_left hw1'), hAvτ.res η (hAvτ.refl_right hw1')⟩⟩
    have hInlW2 : ((SumPer S RA RB).res τ).rel DSub.id (.inl w2) (.inl (a2.dsubst τ)) := by
      rw [sumPer_res]
      have hAvτ := hAv.res_valid τ
      exact Or.inl ⟨w2, a2.dsubst τ, hw2', fun η => ⟨w2.dsubst η, (a2.dsubst τ).dsubst η, .refl, .refl,
        hAvτ.res η (hAvτ.refl_left hw2'), hAvτ.res η (hAvτ.refl_right hw2')⟩⟩
    obtain ⟨R1w, hR1w⟩ := hC hΦτ (ctxRel_snoc_ext (ctxRel_refl_left hΓτ) (semTyAt_refl_left hSumτ) hInlW1)
    rw [ty_tsubst_cons, ty_tsubst_cons] at hR1w
    have hR1wEq : R1w = R.res τ := semTyAt_unique_mid hR1w hRinlτ
    subst hR1wEq
    have hL : R.rel τ (((u.dsubst ρ).tsubst (TSub.lift σ1) |>.dsubst τ).tsubst1 w1)
        ((((u.dsubst ρ).tsubst (TSub.lift σ1)).tsubst1 a1).dsubst τ) := by
      have h0 := (tmEqOk_refl_left hu) hΦτ (ctxRel_snoc_ext (ctxRel_refl_left hΓτ) (semTyAt_refl_left hRAτ) hw1')
        (by rw [hInlEq, hInlEq]; exact hR1w)
      rw [tm_tsubst_cons, tm_tsubst_cons] at h0
      rw [Tm.tsubst1_dsubst]
      simpa only [CubPer.res_rel, DSub.id_comp, Tm.tsubst_dsubst_comm, Tm.dsubst_comp, TSub.dsubst_lift] using h0
    obtain ⟨R2w, hR2w⟩ := hC hΦτ (ctxRel_snoc_ext (ctxRel_refl_right hΓτ) (semTyAt_refl_right hSumτ) hInlW2)
    rw [ty_tsubst_cons, ty_tsubst_cons] at hR2w
    have hR2wEq : R2w = R.res τ := semTyAt_unique_right hR2w hRinlτ
    subst hR2wEq
    have hRhs : R.rel τ (((u'.dsubst ρ).tsubst (TSub.lift σ2) |>.dsubst τ).tsubst1 w2)
        ((((u'.dsubst ρ).tsubst (TSub.lift σ2)).tsubst1 a2).dsubst τ) := by
      have h0 := (tmEqOk_refl_right hu) hΦτ (ctxRel_snoc_ext (ctxRel_refl_right hΓτ) (semTyAt_refl_right hRAτ) hw2')
        (by rw [hInlEq, hInlEq]; exact hR2w)
      rw [tm_tsubst_cons, tm_tsubst_cons] at h0
      rw [Tm.tsubst1_dsubst]
      simpa only [CubPer.res_rel, DSub.id_comp, Tm.tsubst_dsubst_comm, Tm.dsubst_comp, TSub.dsubst_lift] using h0
    exact ⟨_, _, (steps_sumRec hs1).trans (Steps.single (.sumRec_inl _ _ _ _)),
      (steps_sumRec hs2).trans (Steps.single (.sumRec_inl _ _ _ _)), hL, hRhs⟩
  · have htInr : (SumPer S RA RB).rel DSub.id ((t.dsubst ρ).tsubst σ1) (.inr b1) :=
      Or.inr ⟨b1, b1, hBv.refl_left hb12, fun τ => by
        obtain ⟨w1, _, hs1, _, hw1, _⟩ := hst τ
        exact ⟨w1, b1.dsubst τ, hs1, .refl, hw1, hBv.res τ (hBv.refl_left hb12)⟩⟩
    have hInr12 : (SumPer S RA RB).rel DSub.id (.inr b1) (.inr b2) :=
      Or.inr ⟨b1, b2, hb12, fun τ => ⟨b1.dsubst τ, b2.dsubst τ, .refl, .refl,
        hBv.res τ (hBv.refl_left hb12), hBv.res τ (hBv.refl_right hb12)⟩⟩
    obtain ⟨Rmid, hRmid⟩ := hC hΦ (ctxRel_snoc_ext (ctxRel_refl_left hΓ) (semTyAt_refl_left hSum) htInr)
    obtain ⟨Rinr, hRinr⟩ := hC hΦ (ctxRel_snoc_ext hΓ hSum hInr12)
    rw [ty_tsubst_cons, ty_tsubst_cons] at hRmid hRinr
    rw [ty_eval_tsubst1, ty_eval_tsubst1] at hR
    have hEq1 : R = Rmid := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lC) hR)
      (semTyAt_mono (Nat.le_max_right l lC) hRmid)
    have hEq2 : Rmid = Rinr := semTyAt_unique_mid hRmid hRinr
    subst hEq1; subst hEq2
    have hInrEq : ∀ {p : Nat} (ρ' : DSub p d) (σ : TSub p 0 n) (b : Tm p 0),
        ((C.tsubst TSub.inrSub).dsubst ρ').tsubst (tsubCons b σ) =
        ((C.dsubst ρ').tsubst (TSub.lift σ)).tsubst1 (.inr b) := fun ρ' σ b => by
      rw [Ty.tsubst_dsubst_comm, TSub.inrSub_dsubst, ty_tsubst_cons, Ty.inrSub_tsubst,
        Ty.tsubst1, Ty.tsubst_comp, TSub.single_inrSub, Ty.tsubst1]
    have hv' := hv hΦ (ctxRel_snoc_ext hΓ hRB hb12) (by rw [hInrEq, hInrEq]; exact hRinr)
    rw [tm_tsubst_cons, tm_tsubst_cons] at hv'
    refine hRv.coh_exp hv' fun {p} τ => ?_
    obtain ⟨w1, w2, hs1, hs2, hw1, hw2⟩ := hst τ
    rw [DSub.comp_id] at hw1 hw2
    have hΦτ := faceSat_mono τ hΦ
    have hΓτ := ctxRel_res τ hΓ
    have hRinrτ : SemTyAt S lC
        (((C.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ1))).tsubst1 (.inr (b1.dsubst τ)))
        (((C.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ2))).tsubst1 (.inr (b2.dsubst τ)))
        (R.res τ) := by
      have h0 := semTyAt_dsubst τ hRinr
      rw [Ty.tsubst1_dsubst, Ty.tsubst1_dsubst] at h0
      simpa only [Tm.dsubst, Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift] using h0
    have hRBτ : SemTyAt S lB ((B.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1))
        ((B.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2)) (RB.res τ) := by
      have h0 := semTyAt_dsubst τ hRB; simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] using h0
    have hSumτ : SemTyAt S (max lA lB)
        (((Ty.sum A B).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1))
        (((Ty.sum A B).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2)) ((SumPer S RA RB).res τ) := by
      have h0 := semTyAt_dsubst τ hSum
      simpa only [Ty.dsubst, Ty.tsubst, Ty.tsubst_dsubst_comm, Ty.dsubst_comp] using h0
    have hw1' : (RB.res τ).rel DSub.id w1 (b1.dsubst τ) := by simpa only [CubPer.res_rel, DSub.id_comp] using hw1
    have hw2' : (RB.res τ).rel DSub.id w2 (b2.dsubst τ) := by simpa only [CubPer.res_rel, DSub.id_comp] using hw2
    have hInrW1 : ((SumPer S RA RB).res τ).rel DSub.id (.inr w1) (.inr (b1.dsubst τ)) := by
      rw [sumPer_res]
      have hBvτ := hBv.res_valid τ
      exact Or.inr ⟨w1, b1.dsubst τ, hw1', fun η => ⟨w1.dsubst η, (b1.dsubst τ).dsubst η, .refl, .refl,
        hBvτ.res η (hBvτ.refl_left hw1'), hBvτ.res η (hBvτ.refl_right hw1')⟩⟩
    have hInrW2 : ((SumPer S RA RB).res τ).rel DSub.id (.inr w2) (.inr (b2.dsubst τ)) := by
      rw [sumPer_res]
      have hBvτ := hBv.res_valid τ
      exact Or.inr ⟨w2, b2.dsubst τ, hw2', fun η => ⟨w2.dsubst η, (b2.dsubst τ).dsubst η, .refl, .refl,
        hBvτ.res η (hBvτ.refl_left hw2'), hBvτ.res η (hBvτ.refl_right hw2')⟩⟩
    obtain ⟨R1w, hR1w⟩ := hC hΦτ (ctxRel_snoc_ext (ctxRel_refl_left hΓτ) (semTyAt_refl_left hSumτ) hInrW1)
    rw [ty_tsubst_cons, ty_tsubst_cons] at hR1w
    have hR1wEq : R1w = R.res τ := semTyAt_unique_mid hR1w hRinrτ
    subst hR1wEq
    have hL : R.rel τ (((v.dsubst ρ).tsubst (TSub.lift σ1) |>.dsubst τ).tsubst1 w1)
        ((((v.dsubst ρ).tsubst (TSub.lift σ1)).tsubst1 b1).dsubst τ) := by
      have h0 := (tmEqOk_refl_left hv) hΦτ (ctxRel_snoc_ext (ctxRel_refl_left hΓτ) (semTyAt_refl_left hRBτ) hw1')
        (by rw [hInrEq, hInrEq]; exact hR1w)
      rw [tm_tsubst_cons, tm_tsubst_cons] at h0
      rw [Tm.tsubst1_dsubst]
      simpa only [CubPer.res_rel, DSub.id_comp, Tm.tsubst_dsubst_comm, Tm.dsubst_comp, TSub.dsubst_lift] using h0
    obtain ⟨R2w, hR2w⟩ := hC hΦτ (ctxRel_snoc_ext (ctxRel_refl_right hΓτ) (semTyAt_refl_right hSumτ) hInrW2)
    rw [ty_tsubst_cons, ty_tsubst_cons] at hR2w
    have hR2wEq : R2w = R.res τ := semTyAt_unique_right hR2w hRinrτ
    subst hR2wEq
    have hRhs : R.rel τ (((v'.dsubst ρ).tsubst (TSub.lift σ2) |>.dsubst τ).tsubst1 w2)
        ((((v'.dsubst ρ).tsubst (TSub.lift σ2)).tsubst1 b2).dsubst τ) := by
      have h0 := (tmEqOk_refl_right hv) hΦτ (ctxRel_snoc_ext (ctxRel_refl_right hΓτ) (semTyAt_refl_right hRBτ) hw2')
        (by rw [hInrEq, hInrEq]; exact hR2w)
      rw [tm_tsubst_cons, tm_tsubst_cons] at h0
      rw [Tm.tsubst1_dsubst]
      simpa only [CubPer.res_rel, DSub.id_comp, Tm.tsubst_dsubst_comm, Tm.dsubst_comp, TSub.dsubst_lift] using h0
    exact ⟨_, _, (steps_sumRec hs1).trans (Steps.single (.sumRec_inr _ _ _ _)),
      (steps_sumRec hs2).trans (Steps.single (.sumRec_inr _ _ _ _)), hL, hRhs⟩

theorem tmEqOk_sumRec_inl {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {C : Ty d (n + 1)} {u v : Tm d (n + 1)} {a : Tm d n}
    (hA : TyOk S Φ Γ A)
    (hu : TermOk S Φ (.snoc Γ A) u (C.tsubst TSub.inlSub))
    (ha : TermOk S Φ Γ a A) :
    TmEqOk S Φ Γ (.sumRec C u v (.inl a)) (u.tsubst1 a) (C.tsubst1 (.inl a)) := by
  obtain ⟨lA, hA⟩ := hA
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨RA, hRA⟩ := hA hΦ hΓ
  have ha' := ha hΦ hΓ hRA
  have hInlEq : ∀ (σ : TSub k 0 n),
      ((C.tsubst TSub.inlSub).dsubst ρ).tsubst (tsubCons ((a.dsubst ρ).tsubst σ) σ) =
      ((C.tsubst1 (.inl a)).dsubst ρ).tsubst σ := fun σ => by
    rw [Ty.tsubst_dsubst_comm, TSub.inlSub_dsubst, ty_tsubst_cons, Ty.inlSub_tsubst,
      Ty.tsubst1, Ty.tsubst_comp, TSub.single_inlSub, Ty.tsubst1, ty_eval_tsubst1]
    rfl
  have hu' := hu hΦ (ctxRel_snoc_ext hΓ hRA ha') (by rwa [hInlEq, hInlEq])
  rw [tm_tsubst_cons, tm_tsubst_cons, ← tm_eval_tsubst1, ← tm_eval_tsubst1] at hu'
  refine (semTyAt_valid hR).coh_exp_step_left hu' fun τ => ?_
  rw [tm_eval_tsubst1, Tm.tsubst1_dsubst]
  exact Steps.single (.sumRec_inl _ _ _ _)

theorem tmEqOk_sumRec_inr {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {B : Ty d n} {C : Ty d (n + 1)} {u v : Tm d (n + 1)} {b : Tm d n}
    (hB : TyOk S Φ Γ B)
    (hv : TermOk S Φ (.snoc Γ B) v (C.tsubst TSub.inrSub))
    (hb : TermOk S Φ Γ b B) :
    TmEqOk S Φ Γ (.sumRec C u v (.inr b)) (v.tsubst1 b) (C.tsubst1 (.inr b)) := by
  obtain ⟨lB, hB⟩ := hB
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨RB, hRB⟩ := hB hΦ hΓ
  have hb' := hb hΦ hΓ hRB
  have hInrEq : ∀ (σ : TSub k 0 n),
      ((C.tsubst TSub.inrSub).dsubst ρ).tsubst (tsubCons ((b.dsubst ρ).tsubst σ) σ) =
      ((C.tsubst1 (.inr b)).dsubst ρ).tsubst σ := fun σ => by
    rw [Ty.tsubst_dsubst_comm, TSub.inrSub_dsubst, ty_tsubst_cons, Ty.inrSub_tsubst,
      Ty.tsubst1, Ty.tsubst_comp, TSub.single_inrSub, Ty.tsubst1, ty_eval_tsubst1]
    rfl
  have hv' := hv hΦ (ctxRel_snoc_ext hΓ hRB hb') (by rwa [hInrEq, hInrEq])
  rw [tm_tsubst_cons, tm_tsubst_cons, ← tm_eval_tsubst1, ← tm_eval_tsubst1] at hv'
  refine (semTyAt_valid hR).coh_exp_step_left hv' fun τ => ?_
  rw [tm_eval_tsubst1, Tm.tsubst1_dsubst]
  exact Steps.single (.sumRec_inr _ _ _ _)

theorem tmEqOk_lam_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A A' : Ty d n} {B : Ty d (n + 1)} {t t' : Tm d (n + 1)}
    (ht : TmEqOk S Φ (.snoc Γ A) t t' B) :
    TmEqOk S Φ Γ (.lam A t) (.lam A' t') (.pi A B) := by
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨RA, RB, hA, hB, hEq⟩ := semTyAt_pi_inj hR
  subst hEq
  refine lam_ok (fun ha => semTyAt_valid (hB _ ha)) fun {m} τ {a1 a2} ha => ?_
  rw [DSub.comp_id] at ha
  have hΦτ := faceSat_mono τ hΦ
  have hΓτ := ctxRel_res τ hΓ
  have hAτ : SemTyAt S l ((A.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1))
      ((A.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2)) (RA.res τ) := by
    have h0 := semTyAt_dsubst τ hA
    simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] using h0
  have ha' : (RA.res τ).rel DSub.id a1 a2 := by simpa only [CubPer.res_rel, DSub.id_comp] using ha
  have hBτ := hB τ ha
  have hB' : SemTyAt S l ((B.dsubst (DSub.comp τ ρ)).tsubst (tsubCons a1 (TSub.dsubst τ σ1)))
      ((B.dsubst (DSub.comp τ ρ)).tsubst (tsubCons a2 (TSub.dsubst τ σ2))) (RB.at τ a1) := by
    rw [ty_tsubst_cons, ty_tsubst_cons]
    simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift] using hBτ
  have ht' := ht hΦτ (ctxRel_snoc_ext hΓτ hAτ ha') hB'
  rw [tm_tsubst_cons, tm_tsubst_cons] at ht'
  simpa only [Tm.tsubst_dsubst_comm, Tm.dsubst_comp, TSub.dsubst_lift, DSub.comp_id] using ht'

theorem tmEqOk_app_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {B : Ty d (n + 1)} {f f' u u' : Tm d n}
    (hPi : TyOk S Φ Γ (.pi A B))
    (hf : TmEqOk S Φ Γ f f' (.pi A B)) (hu : TmEqOk S Φ Γ u u' A) :
    TmEqOk S Φ Γ (.app f u) (.app f' u') (B.tsubst1 u) := by
  obtain ⟨lP, hPi⟩ := hPi
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨RP, hRP⟩ := hPi hΦ hΓ
  obtain ⟨RA, RB, hA, hB, hEq⟩ := semTyAt_pi_inj hRP
  subst hEq
  have hf' : (PiPer RA RB).rel DSub.id ((f.dsubst ρ).tsubst σ1) ((f'.dsubst ρ).tsubst σ2) := hf hΦ hΓ hRP
  have hu' := hu hΦ hΓ hA
  have hCod := hB DSub.id hu'
  rw [Ty.dsubst_id, Ty.dsubst_id, ← ty_eval_tsubst1, ← ty_eval_tsubst1] at hCod
  have hREq : R = RB.at DSub.id ((u.dsubst ρ).tsubst σ1) :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lP) hR) (semTyAt_mono (Nat.le_max_right l lP) hCod)
  subst R
  exact app_ok hf' hu'

theorem tmEqOk_pi_beta {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {B : Ty d (n + 1)} {t : Tm d (n + 1)} {u : Tm d n}
    (hA : TyOk S Φ Γ A) (ht : TermOk S Φ (.snoc Γ A) t B) (hu : TermOk S Φ Γ u A) :
    TmEqOk S Φ Γ (.app (.lam A t) u) (t.tsubst1 u) (B.tsubst1 u) := by
  obtain ⟨lA, hA⟩ := hA
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨RA, hRA⟩ := hA hΦ hΓ
  have hu' := hu hΦ hΓ hRA
  have hB : SemTyAt S l ((B.dsubst ρ).tsubst (tsubCons ((u.dsubst ρ).tsubst σ1) σ1))
      ((B.dsubst ρ).tsubst (tsubCons ((u.dsubst ρ).tsubst σ2) σ2)) R := by
    rwa [ty_tsubst_cons, ty_tsubst_cons, ← ty_eval_tsubst1, ← ty_eval_tsubst1]
  have ht' := ht hΦ (ctxRel_snoc_ext hΓ hRA hu') hB
  rw [tm_tsubst_cons, tm_tsubst_cons, ← tm_eval_tsubst1, ← tm_eval_tsubst1] at ht'
  refine (semTyAt_valid hR).coh_exp_step_left ht' fun τ => ?_
  rw [tm_eval_tsubst1, Tm.tsubst1_dsubst]
  exact Steps.single (.app_lam _ _ _)

theorem tmEqOk_pi_eta {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {B : Ty d (n + 1)} {f g : Tm d n}
    (heq : TmEqOk S Φ (.snoc Γ A) (.app f.tshift (.var 0)) (.app g.tshift (.var 0)) B) :
    TmEqOk S Φ Γ f g (.pi A B) := by
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨RA, RB, hA, hB, hEq⟩ := semTyAt_pi_inj hR
  subst hEq
  intro m τ a1 a2 ha
  rw [DSub.comp_id] at ha
  have hΦτ := faceSat_mono τ hΦ
  have hΓτ := ctxRel_res τ hΓ
  have hAτ : SemTyAt S l ((A.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1))
      ((A.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2)) (RA.res τ) := by
    have h0 := semTyAt_dsubst τ hA
    simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] using h0
  have ha' : (RA.res τ).rel DSub.id a1 a2 := by simpa only [CubPer.res_rel, DSub.id_comp] using ha
  have hB' : SemTyAt S l ((B.dsubst (DSub.comp τ ρ)).tsubst (tsubCons a1 (TSub.dsubst τ σ1)))
      ((B.dsubst (DSub.comp τ ρ)).tsubst (tsubCons a2 (TSub.dsubst τ σ2))) (RB.at τ a1) := by
    rw [ty_tsubst_cons, ty_tsubst_cons]
    simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift] using hB τ ha
  have h0 := heq hΦτ (ctxRel_snoc_ext hΓτ hAτ ha') hB'
  simp only [Tm.dsubst, Tm.tsubst, Tm.tshift, Tm.dsubst_tren_comm] at h0
  rw [← Tm.tshift, ← Tm.tshift, tm_tshift_tsubst_cons, tm_tshift_tsubst_cons,
    tsub_cons_tail, tsub_cons_tail, tsub_cons_zero, tsub_cons_zero,
    ← Tm.dsubst_comp, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm, ← Tm.tsubst_dsubst_comm] at h0
  simpa only [FamPer.at_rel, DSub.id_comp, DSub.comp_id, Tm.dsubst_id] using h0

theorem tmEqOk_pair_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {B : Ty d (n + 1)} {t t' u u' : Tm d n}
    (ht : TmEqOk S Φ Γ t t' A) (hu : TmEqOk S Φ Γ u u' (B.tsubst1 t)) :
    TmEqOk S Φ Γ (.pair t u) (.pair t' u') (.sigma A B) := by
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨RA, RB, hA, hB, hEq⟩ := semTyAt_sigma_inj hR
  subst hEq
  have ht' := ht hΦ hΓ hA
  have htSelf := (tmEqOk_refl_left ht) hΦ hΓ hA
  have hCod := hB DSub.id htSelf
  rw [Ty.dsubst_id, Ty.dsubst_id, ← ty_eval_tsubst1, ← ty_eval_tsubst1] at hCod
  have hu' := hu hΦ hΓ hCod
  have hBeq : ∀ {m : Nat} {τ : DSub m k} {a1 a2 : Tm m 0}, RA.rel τ a1 a2 → RB.at τ a1 = RB.at τ a2 := by
    intro m τ a1 a2 ha
    exact semTyAt_unique_right (hB τ ha) (hB τ ((semTyAt_valid hA).refl_right ha))
  exact pair_ok (semTyAt_valid hA) (fun ha => semTyAt_valid (hB _ ha)) hBeq ht' hu'

theorem tmEqOk_fst_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {B : Ty d (n + 1)} {p p' : Tm d n}
    (hSig : TyOk S Φ Γ (.sigma A B)) (hp : TmEqOk S Φ Γ p p' (.sigma A B)) :
    TmEqOk S Φ Γ (.fst p) (.fst p') A := by
  obtain ⟨lS, hSig⟩ := hSig
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨RS, hRS⟩ := hSig hΦ hΓ
  obtain ⟨RA, RB, hA, _, hEq⟩ := semTyAt_sigma_inj hRS
  subst hEq
  have hREq : R = RA := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lS) hR)
    (semTyAt_mono (Nat.le_max_right l lS) hA)
  subst R
  exact fst_ok (hp hΦ hΓ hRS)

theorem tmEqOk_snd_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {B : Ty d (n + 1)} {p p' : Tm d n}
    (hSig : TyOk S Φ Γ (.sigma A B)) (hp : TmEqOk S Φ Γ p p' (.sigma A B)) :
    TmEqOk S Φ Γ (.snd p) (.snd p') (B.tsubst1 (.fst p)) := by
  obtain ⟨lS, hSig⟩ := hSig
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨RS, hRS⟩ := hSig hΦ hΓ
  obtain ⟨RA, RB, _, hB, hEq⟩ := semTyAt_sigma_inj hRS
  subst hEq
  have hp' := hp hΦ hΓ hRS
  have hpSelf := (tmEqOk_refl_left hp) hΦ hΓ hRS
  have hCod := hB DSub.id (fst_ok hpSelf)
  rw [Ty.dsubst_id, Ty.dsubst_id] at hCod
  have hREq : R = RB.at DSub.id (.fst ((p.dsubst ρ).tsubst σ1)) :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lS) hR)
      (semTyAt_mono (Nat.le_max_right l lS) (by simpa only [ty_eval_tsubst1, Tm.dsubst, Tm.tsubst] using hCod))
  subst R
  exact snd_ok hp'

theorem tmEqOk_sigma_fst_beta {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {t u : Tm d n} (ht : TermOk S Φ Γ t A) :
    TmEqOk S Φ Γ (.fst (.pair t u)) t A := by
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  exact (semTyAt_valid hR).coh_exp_step_left (ht hΦ hΓ hR) fun _ => Steps.single (.fst_pair _ _)

theorem tmEqOk_sigma_snd_beta {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {B : Ty d (n + 1)} {t u : Tm d n} (hu : TermOk S Φ Γ u (B.tsubst1 t)) :
    TmEqOk S Φ Γ (.snd (.pair t u)) u (B.tsubst1 t) := by
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  exact (semTyAt_valid hR).coh_exp_step_left (hu hΦ hΓ hR) fun _ => Steps.single (.snd_pair _ _)

theorem tmEqOk_sigma_eta {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {B : Ty d (n + 1)} {p q : Tm d n}
    (hfst : TmEqOk S Φ Γ (.fst p) (.fst q) A)
    (hsnd : TmEqOk S Φ Γ (.snd p) (.snd q) (B.tsubst1 (.fst p))) :
    TmEqOk S Φ Γ p q (.sigma A B) := by
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨RA, RB, hA, hB, hEq⟩ := semTyAt_sigma_inj hR
  subst hEq
  have h1 := hfst hΦ hΓ hA
  have h1l := hfst hΦ (ctxRel_refl_left hΓ) (semTyAt_refl_left hA)
  have h1r := hfst hΦ (ctxRel_refl_right hΓ) (semTyAt_refl_right hA)
  have hAv := semTyAt_valid hA
  have hp1q1 : RA.rel DSub.id (.fst ((p.dsubst ρ).tsubst σ1)) (.fst ((p.dsubst ρ).tsubst σ2)) :=
    hAv.trans h1 (hAv.sym h1r)
  have hCod := hB DSub.id hp1q1
  rw [Ty.dsubst_id, Ty.dsubst_id] at hCod
  have h2 := hsnd hΦ hΓ (by simpa only [ty_eval_tsubst1, Tm.dsubst, Tm.tsubst] using hCod)
  exact ⟨h1, by simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id, Tm.dsubst, Tm.tsubst] using h2⟩

theorem tmEqOk_plam_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {t t' : Tm (d + 1) n} {a0 a1 : Tm d n}
    (ht : TmEqOk S Φ.dshift Γ.dshift t t' A)
    (h0 : TmEqOk S Φ Γ (t.dsubst1 .zero) a0 (A.dsubst1 .zero))
    (h1 : TmEqOk S Φ Γ (t.dsubst1 .one) a1 (A.dsubst1 .one)) :
    TmEqOk S Φ Γ (.plam t) (.plam t') (.pathP A a0 a1) := by
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨RA, hA, _, _, hEq⟩ := semTyAt_pathP_inj hR
  subst hEq
  have hAv := semTyAt_valid hA
  have ht' : RA.rel (DSub.lift DSub.id)
      ((t.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1))
      ((t'.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)) := by
    rw [DSub.lift_id]
    exact ht (faceSat_dshift_lift hΦ) (ctxRel_dshift_lift hΓ) hA
  have hA0 : SemTyAt S l (((A.dsubst1 .zero).dsubst ρ).tsubst σ1) (((A.dsubst1 .zero).dsubst ρ).tsubst σ1)
      (RA.res (DSub.single .zero)) := by
    have hD := semTyAt_dsubst (DSub.single .zero) (semTyAt_refl_left hA)
    rw [ty_eval_dsubst1]; exact hD
  have hA1 : SemTyAt S l (((A.dsubst1 .one).dsubst ρ).tsubst σ1) (((A.dsubst1 .one).dsubst ρ).tsubst σ1)
      (RA.res (DSub.single .one)) := by
    have hD := semTyAt_dsubst (DSub.single .one) (semTyAt_refl_left hA)
    rw [ty_eval_dsubst1]; exact hD
  have h0' := h0 hΦ (ctxRel_refl_left hΓ) hA0
  have h1' := h1 hΦ (ctxRel_refl_left hΓ) hA1
  rw [tm_eval_dsubst1] at h0' h1'
  exact plam_ok hAv ht'
    (by simpa only [dsubExt_id, CubPer.res_rel, DSub.id_comp, Tm.dsubst_id, Dim.subst] using h0')
    (by simpa only [dsubExt_id, CubPer.res_rel, DSub.id_comp, Tm.dsubst_id, Dim.subst] using h1')

theorem tmEqOk_papp_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {a0 a1 p p' : Tm d n} {r r' : Dim d}
    (hPath : TyOk S Φ Γ (.pathP A a0 a1))
    (hp : TmEqOk S Φ Γ p p' (.pathP A a0 a1))
    (hrr : CofEntails Φ (.ceq r r')) :
    TmEqOk S Φ Γ (.papp p r) (.papp p' r') (A.dsubst1 r) := by
  obtain ⟨lP, hPath⟩ := hPath
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨RP, hRP⟩ := hPath hΦ hΓ
  obtain ⟨RA, hA, _, _, hEq⟩ := semTyAt_pathP_inj hRP
  subst hEq
  have hrr' : r.subst ρ = r'.subst ρ := cofEntails_models hrr ρ hΦ
  have hD := semTyAt_dsubst (DSub.single (r.subst ρ)) hA
  rw [← Ty.dsubst1, ← Ty.dsubst1, ← ty_eval_dsubst1, ← ty_eval_dsubst1] at hD
  have hREq : R = RA.res (DSub.single (r.subst ρ)) :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lP) hR)
      (semTyAt_mono (Nat.le_max_right l lP) hD)
  subst R
  have hp' := papp_ok (hp hΦ hΓ hRP) (r.subst ρ)
  simp only [Tm.dsubst, Tm.tsubst, ← hrr', CubPer.res_rel, DSub.id_comp]
  simpa only [dsubExt_id] using hp'

theorem tmEqOk_papp_plam {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {t : Tm (d + 1) n} (r : Dim d)
    (ht : TermOk S Φ.dshift Γ.dshift t A) :
    TmEqOk S Φ Γ (.papp (.plam t) r) (t.dsubst1 r) (A.dsubst1 r) := by
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  have hΦr : FaceSat (dsubExt ρ (r.subst ρ)) Φ.dshift := by
    rw [faceSat_dshift_iff, dsubExt_comp_shift]; exact hΦ
  have hΓr : CtxRel S Γ.dshift (dsubExt ρ (r.subst ρ)) σ1 σ2 := by
    rw [ctxRel_dshift_iff, dsubExt_comp_shift]; exact hΓ
  have hAr : SemTyAt S l ((A.dsubst (dsubExt ρ (r.subst ρ))).tsubst σ1)
      ((A.dsubst (dsubExt ρ (r.subst ρ))).tsubst σ2) R := by
    have hEq : ∀ (σ : TSub k 0 n),
        (A.dsubst (dsubExt ρ (r.subst ρ))).tsubst σ = ((A.dsubst1 r).dsubst ρ).tsubst σ := fun σ => by
      rw [Ty.dsubst1, Ty.dsubst_comp, dsub_comp_single]
    rwa [hEq, hEq]
  have ht' := ht hΦr hΓr hAr
  have htrEq : ∀ (σ : TSub k 0 n),
      (t.dsubst (dsubExt ρ (r.subst ρ))).tsubst σ = ((t.dsubst1 r).dsubst ρ).tsubst σ := fun σ => by
    rw [Tm.dsubst1, Tm.dsubst_comp, dsub_comp_single]
  rw [htrEq, htrEq] at ht'
  refine (semTyAt_valid hR).coh_exp_step_left ht' fun τ => ?_
  rw [tm_eval_dsubst1, Tm.dsubst1_dsubst]
  exact Steps.single (.papp_plam _ _)

theorem tmEqOk_papp_zero {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {a0 a1 p : Tm d n}
    (hPath : TyOk S Φ Γ (.pathP A a0 a1))
    (hp : TermOk S Φ Γ p (.pathP A a0 a1)) :
    TmEqOk S Φ Γ (.papp p .zero) a0 (A.dsubst1 .zero) := by
  obtain ⟨lP, hPath⟩ := hPath
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨RP, hRP⟩ := hPath hΦ hΓ
  obtain ⟨RA, hA, ha0, _, hEq⟩ := semTyAt_pathP_inj hRP
  subst hEq
  have hD : SemTyAt S lP (((A.dsubst1 .zero).dsubst ρ).tsubst σ1)
      (((A.dsubst1 .zero).dsubst ρ).tsubst σ2) (RA.res (DSub.single .zero)) := by
    rw [ty_eval_dsubst1, ty_eval_dsubst1]; exact semTyAt_dsubst (DSub.single .zero) hA
  have hREq : R = RA.res (DSub.single .zero) :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lP) hR)
      (semTyAt_mono (Nat.le_max_right l lP) hD)
  subst R
  have hp' := papp_zero_eq (hp hΦ hΓ hRP)
  simpa only [CubPer.res_rel, DSub.id_comp, Tm.dsubst, Tm.tsubst, Dim.subst] using (semTyAt_valid hA).trans hp' ha0

theorem tmEqOk_papp_one {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {a0 a1 p : Tm d n}
    (hPath : TyOk S Φ Γ (.pathP A a0 a1))
    (hp : TermOk S Φ Γ p (.pathP A a0 a1)) :
    TmEqOk S Φ Γ (.papp p .one) a1 (A.dsubst1 .one) := by
  obtain ⟨lP, hPath⟩ := hPath
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨RP, hRP⟩ := hPath hΦ hΓ
  obtain ⟨RA, hA, _, ha1, hEq⟩ := semTyAt_pathP_inj hRP
  subst hEq
  have hD : SemTyAt S lP (((A.dsubst1 .one).dsubst ρ).tsubst σ1)
      (((A.dsubst1 .one).dsubst ρ).tsubst σ2) (RA.res (DSub.single .one)) := by
    rw [ty_eval_dsubst1, ty_eval_dsubst1]; exact semTyAt_dsubst (DSub.single .one) hA
  have hREq : R = RA.res (DSub.single .one) :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lP) hR)
      (semTyAt_mono (Nat.le_max_right l lP) hD)
  subst R
  have hp' := papp_one_eq (hp hΦ hΓ hRP)
  simpa only [CubPer.res_rel, DSub.id_comp, Tm.dsubst, Tm.tsubst, Dim.subst] using (semTyAt_valid hA).trans hp' ha1

theorem tmEqOk_pathP_eta {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {a0 a1 p q : Tm d n}
    (hp : TermOk S Φ Γ p (.pathP A a0 a1))
    (heq : TmEqOk S Φ.dshift Γ.dshift (.papp p.dshift (.var 0)) (.papp q.dshift (.var 0)) A) :
    TmEqOk S Φ Γ p q (.pathP A a0 a1) := by
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨RA, hA, _, _, hEq⟩ := semTyAt_pathP_inj hR
  subst hEq
  have hp1 := hp hΦ (ctxRel_refl_left hΓ) (semTyAt_refl_left hR)
  refine ⟨fun {m} τ r => ?_, hp1.2.1, hp1.2.2⟩
  have hΦ' : FaceSat (dsubExt (DSub.comp τ ρ) r) Φ.dshift := by
    rw [faceSat_dshift_iff, dsubExt_comp_shift]; exact faceSat_mono τ hΦ
  have hΓ' : CtxRel S Γ.dshift (dsubExt (DSub.comp τ ρ) r) (TSub.dsubst τ σ1) (TSub.dsubst τ σ2) := by
    rw [ctxRel_dshift_iff, dsubExt_comp_shift]; exact ctxRel_res τ hΓ
  have hComp : DSub.comp (dsubExt τ r) (DSub.lift ρ) = dsubExt (DSub.comp τ ρ) r := by
    rw [dsubExt_comp_lift]
  have hA' : SemTyAt S l ((A.dsubst (dsubExt (DSub.comp τ ρ) r)).tsubst (TSub.dsubst τ σ1))
      ((A.dsubst (dsubExt (DSub.comp τ ρ) r)).tsubst (TSub.dsubst τ σ2)) (RA.res (dsubExt τ r)) := by
    have h0 := semTyAt_dsubst (dsubExt τ r) hA
    simp only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, hComp] at h0
    have hSub : ∀ (σ : TSub k 0 n), TSub.dsubst (dsubExt τ r) (TSub.dshift σ) = TSub.dsubst τ σ := fun σ => by
      funext x; simp only [TSub.dsubst, TSub.dshift, Tm.dsubst_comp, dsubExt_comp_shift]
    rwa [hSub, hSub] at h0
  have h0 := heq hΦ' hΓ' hA'
  simp only [Tm.dsubst, Tm.tsubst, Dim.subst, dsubExt_zero, Tm.dshift, Tm.dsubst_comp,
    dsubExt_comp_shift, CubPer.res_rel, DSub.id_comp] at h0
  rw [← Tm.dsubst_comp τ ρ p, ← Tm.dsubst_comp τ ρ q,
    ← Tm.tsubst_dsubst_comm τ σ1, ← Tm.tsubst_dsubst_comm τ σ2] at h0
  simpa only [DSub.comp_id] using h0

theorem termOk_abort {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}
    (hbot : CofEntails Φ .cbot) : TermOk S Φ Γ .abort A :=
  fun hΦ _ _ => False.elim (by simpa [CofSat] using cofEntails_models hbot _ hΦ)

theorem tmEqOk_absurd {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t u : Tm d n} {A : Ty d n} (hbot : CofEntails Φ .cbot) : TmEqOk S Φ Γ t u A :=
  fun hΦ _ _ => False.elim (by simpa [CofSat] using cofEntails_models hbot _ hΦ)

theorem tmEqOk_split {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {φ ψ : Cof d} {t u : Tm d n} {A : Ty d n}
    (hcov : CofEntails Φ (.cor φ ψ))
    (h1 : TmEqOk S (φ :: Φ) Γ t u A) (h2 : TmEqOk S (ψ :: Φ) Γ t u A) :
    TmEqOk S Φ Γ t u A := by
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  rcases cofEntails_models hcov ρ hΦ with hφ | hψ
  · exact h1 (faceSat_cons hφ hΦ) hΓ hR
  · exact h2 (faceSat_cons hψ hΦ) hΓ hR

theorem tmEqOk_split_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {φ1 φ2 ψ1 ψ2 : Cof d} {t1 t2 u1 u2 : Tm d n} {A : Ty d n}
    (hcov : CofEntails Φ (.cor φ1 ψ1))
    (hφ : CofEq Φ φ1 φ2) (hψ : CofEq Φ ψ1 ψ2)
    (ht : TmEqOk S (φ1 :: Φ) Γ t1 t2 A)
    (hu : TmEqOk S (ψ1 :: Φ) Γ u1 u2 A)
    (hov : TmEqOk S (φ1 :: ψ1 :: Φ) Γ t1 u1 A) :
    TmEqOk S Φ Γ (.split φ1 t1 ψ1 u1) (.split φ2 t2 ψ2 u2) A := by
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  refine split_ok (semTyAt_valid hR) (ψ := DSub.id)
    (fun τ => by
      rw [cofSat_dsubst, cofSat_dsubst]
      exact cofEq_models hφ _ (faceSat_mono τ hΦ))
    (fun τ => by
      rw [cofSat_dsubst, cofSat_dsubst]
      exact cofEq_models hψ _ (faceSat_mono τ hΦ))
    (by
      have h0 := cofEntails_models hcov ρ hΦ
      simpa only [CofSat, cofSat_dsubst, DSub.id_comp] using h0)
    (fun τ hτ => by
      rw [cofSat_dsubst] at hτ
      have hAτ := semTyAt_dsubst τ hR
      simp only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] at hAτ
      have h0 := ht (faceSat_cons hτ (faceSat_mono τ hΦ)) (ctxRel_res τ hΓ) hAτ
      simp only [← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm] at h0
      simpa only [CubPer.res_rel, DSub.id_comp, DSub.comp_id] using h0)
    (fun τ hτ => by
      rw [cofSat_dsubst] at hτ
      have hAτ := semTyAt_dsubst τ hR
      simp only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] at hAτ
      have h0 := hu (faceSat_cons hτ (faceSat_mono τ hΦ)) (ctxRel_res τ hΓ) hAτ
      simp only [← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm] at h0
      simpa only [CubPer.res_rel, DSub.id_comp, DSub.comp_id] using h0)
    (fun τ hτ1 hτ2 => by
      rw [cofSat_dsubst] at hτ1 hτ2
      have hAτ := semTyAt_dsubst τ (semTyAt_refl_left hR)
      simp only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] at hAτ
      have h0 := hov (faceSat_cons hτ1 (faceSat_cons hτ2 (faceSat_mono τ hΦ)))
        (ctxRel_refl_left (ctxRel_res τ hΓ)) hAτ
      simp only [← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm] at h0
      simpa only [CubPer.res_rel, DSub.id_comp, DSub.comp_id] using h0)

theorem tmEqOk_split_l {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {φ ψ : Cof d} {t u : Tm d n} {A : Ty d n}
    (hφ : CofEntails Φ φ) (ht : TermOk S (φ :: Φ) Γ t A) :
    TmEqOk S Φ Γ (.split φ t ψ u) t A := by
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  have hRv := semTyAt_valid hR
  have hφρ : CofSat ρ φ := cofEntails_models hφ ρ hΦ
  have ht12 := ht (faceSat_cons hφρ hΦ) hΓ hR
  have hφId : CofSat DSub.id (φ.dsubst ρ) :=
    (cofSat_dsubst DSub.id ρ φ).mpr (by simpa only [DSub.id_comp] using hφρ)
  exact hRv.trans (split_l_eq hRv hφId (hRv.refl_left ht12)) ht12

theorem tmEqOk_split_r {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {φ ψ : Cof d} {t u : Tm d n} {A : Ty d n}
    (hψ : CofEntails Φ ψ) (hu : TermOk S (ψ :: Φ) Γ u A)
    (hov : TmEqOk S (φ :: ψ :: Φ) Γ t u A) :
    TmEqOk S Φ Γ (.split φ t ψ u) u A := by
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  have hRv := semTyAt_valid hR
  have hψρ : CofSat ρ ψ := cofEntails_models hψ ρ hΦ
  have hu12 := hu (faceSat_cons hψρ hΦ) hΓ hR
  have hψId : CofSat DSub.id (ψ.dsubst ρ) :=
    (cofSat_dsubst DSub.id ρ ψ).mpr (by simpa only [DSub.id_comp] using hψρ)
  have hSp := split_r_eq hRv (ψ := DSub.id) hψId (hRv.refl_left hu12) fun τ hτ => by
    rw [cofSat_dsubst] at hτ
    have hAτ := semTyAt_dsubst τ (semTyAt_refl_left hR)
    simp only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] at hAτ
    have h0 := hov (faceSat_cons hτ (faceSat_cons (cofSat_mono τ ρ ψ hψρ) (faceSat_mono τ hΦ)))
      (ctxRel_refl_left (ctxRel_res τ hΓ)) hAτ
    simp only [← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm] at h0
    simpa only [CubPer.res_rel, DSub.id_comp, DSub.comp_id] using h0
  exact hRv.trans hSp hu12


/-! ### 3B. Polymorphic `List A` Constructors & Eliminator (`nil`, `cons`, `listRec`) -/

theorem termOk_nil {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} :
    TermOk S Φ Γ .nil (.list A) := by
  intro k ρ σ1 σ2 _ _ l R hR
  obtain ⟨RA, _, hEq⟩ := semTyAt_list_inj hR
  subst hEq
  exact ⟨0, fun _ => ⟨.refl, .refl⟩⟩

theorem tmEqOk_cons_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {h h' t t' : Tm d n}
    (hh : TmEqOk S Φ Γ h h' A) (ht : TmEqOk S Φ Γ t t' (.list A)) :
    TmEqOk S Φ Γ (.cons h t) (.cons h' t') (.list A) := by
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨RA, hA, hEq⟩ := semTyAt_list_inj hR
  subst hEq
  have hAv := semTyAt_valid hA
  have hh' := hh hΦ hΓ hA
  obtain ⟨m, hm⟩ := ht hΦ hΓ (semTyAt_list hA)
  have hTm := perValid_listPerN m hAv
  exact ⟨m + 1, _, _, _, _, hh', hm, fun τ =>
    ⟨_, _, _, _, .refl, .refl,
      hAv.res τ (hAv.refl_left hh'), hAv.res τ (hAv.refl_right hh'),
      hTm.res τ (hTm.refl_left hm), hTm.res τ (hTm.refl_right hm)⟩⟩

theorem tmEqOk_listRec_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {C C' : Ty d (n + 1)} {z z' : Tm d n} {c c' : Tm d (n + 3)} {xs xs' : Tm d n}
    (hA : TyOk S Φ Γ A)
    (hC : TyOk S Φ (.snoc Γ (.list A)) C)
    (hz : TmEqOk S Φ Γ z z' (C.tsubst1 .nil))
    (hc : TmEqOk S Φ (.snoc (.snoc (.snoc Γ A) (.list A.tshift)) (C.tren TRen.listMotive))
      c c' (C.tsubst TSub.listStep))
    (hxs : TmEqOk S Φ Γ xs xs' (.list A)) :
    TmEqOk S Φ Γ (.listRec C z c xs) (.listRec C' z' c' xs') (C.tsubst1 xs) := by
  obtain ⟨lA, hA⟩ := hA
  obtain ⟨lC, hC⟩ := hC
  have hListMotiveEq : ∀ {p : Nat} (ρ' : DSub p d) (σ' : TSub p 0 n) (h r : Tm p 0),
      ((C.tren TRen.listMotive).dsubst ρ').tsubst (tsubCons r (tsubCons h σ')) =
      ((C.dsubst ρ').tsubst (TSub.lift σ')).tsubst1 r := fun ρ' σ' h r => by
    rw [Ty.listMotive_dsubst, ty_tsubst_cons2, Ty.listMotive_tsubst, Ty.listMotive_tsubst2]
  have hListStepEq : ∀ {p : Nat} (ρ' : DSub p d) (σ' : TSub p 0 n) (h r rec : Tm p 0),
      ((C.tsubst TSub.listStep).dsubst ρ').tsubst (tsubCons rec (tsubCons r (tsubCons h σ'))) =
      ((C.dsubst ρ').tsubst (TSub.lift σ')).tsubst1 (.cons h r) := fun ρ' σ' h r rec => by
    rw [Ty.listStep_dsubst, ty_tsubst_cons3, Ty.listStep_tsubst, Ty.tsubst3, Ty.tsubst_comp,
      TSub.pair3_listStep, Ty.tsubst1]
  have hAtshiftEq : ∀ {p : Nat} (ρ' : DSub p d) (σ' : TSub p 0 n) (h : Tm p 0),
      (((Ty.list A.tshift).dsubst ρ').tsubst (tsubCons h σ')) =
      .list ((A.dsubst ρ').tsubst σ') := fun ρ' σ' h => by
    simp only [Ty.dsubst, Ty.tsubst, Ty.tshift, Ty.dsubst_tren_comm, Ty.tsubst_tren]; rfl
  have hInd : ∀ (m : Nat) {C_l C_r : Ty d (n + 1)} {z z' : Tm d n} {c c' : Tm d (n + 3)},
      TmEqOk S Φ Γ z z' (C.tsubst1 .nil) →
      TmEqOk S Φ (.snoc (.snoc (.snoc Γ A) (.list A.tshift)) (C.tren TRen.listMotive))
        c c' (C.tsubst TSub.listStep) →
      ∀ {k : Nat} {ρ : DSub k d} {σ1 σ2 : TSub k 0 n} {RA : CubPer k} {u1 u2 : Tm k 0},
        FaceSat ρ Φ → CtxRel S Γ ρ σ1 σ2 →
        SemTyAt S lA ((A.dsubst ρ).tsubst σ1) ((A.dsubst ρ).tsubst σ2) RA →
        (ListPerN S m RA).rel DSub.id u1 u2 →
        ∀ {l : Nat} {Trhs : Ty k 0} {R : CubPer k},
          SemTyAt S l (((C.dsubst ρ).tsubst (TSub.lift σ1)).tsubst1 u1) Trhs R →
          R.rel DSub.id
            (.listRec ((C_l.dsubst ρ).tsubst (TSub.lift σ1)) ((z.dsubst ρ).tsubst σ1) ((c.dsubst ρ).tsubst (TSub.lift3 σ1)) u1)
            (.listRec ((C_r.dsubst ρ).tsubst (TSub.lift σ2)) ((z'.dsubst ρ).tsubst σ2) ((c'.dsubst ρ).tsubst (TSub.lift3 σ2)) u2) := by
    intro m
    induction m with
    | zero =>
      intro C_l C_r z z' c c' hz _ k ρ σ1 σ2 RA u1 u2 hΦ hΓ hRA hu l Trhs R hR
      have hRv := semTyAt_valid hR
      have hList := semTyAt_list hRA
      have hu0 : (ListPer S RA).rel DSub.id u1 .nil := ⟨0, fun τ => ⟨(hu τ).1, .refl⟩⟩
      obtain ⟨RZ, hRZ⟩ := hC hΦ (ctxRel_snoc_ext (A := .list A) hΓ hList (a1 := .nil) (a2 := .nil)
        ⟨0, fun _ => ⟨.refl, .refl⟩⟩)
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRZ
      obtain ⟨Rmid, hRmid⟩ := hC hΦ (ctxRel_snoc_ext (A := .list A) (ctxRel_refl_left hΓ) (semTyAt_refl_left hList) hu0)
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRmid
      have hEq1 : R = Rmid := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lC) hR)
        (semTyAt_mono (Nat.le_max_right l lC) hRmid)
      have hEq2 : Rmid = RZ := semTyAt_unique_mid hRmid hRZ
      subst hEq1; subst hEq2
      have hz' := hz hΦ hΓ (by simpa only [ty_eval_tsubst1, Tm.dsubst, Tm.tsubst] using hRZ)
      refine hRv.coh_exp hz' fun τ => ⟨((z.dsubst ρ).tsubst σ1).dsubst τ,
        ((z'.dsubst ρ).tsubst σ2).dsubst τ, ?_, ?_, hRv.res τ (hRv.refl_left hz'), hRv.res τ (hRv.refl_right hz')⟩
      · simp only [Tm.dsubst]
        exact (steps_listRec (hu τ).1).trans (Steps.single (.listRec_nil _ _ _))
      · simp only [Tm.dsubst]
        exact (steps_listRec (hu τ).2).trans (Steps.single (.listRec_nil _ _ _))
    | succ m ih =>
      intro C_l C_r z z' c c' hz hc k ρ σ1 σ2 RA u1 u2 hΦ hΓ hRA hu l Trhs R hR
      have hAv := semTyAt_valid hRA
      have hTm := perValid_listPerN m hAv
      have hRv := semTyAt_valid hR
      have hList := semTyAt_list hRA
      obtain ⟨h1, h2, r1, r2, hh12, hr12, hst⟩ := hu
      let C1 := (C_l.dsubst ρ).tsubst (TSub.lift σ1)
      let C2 := (C_r.dsubst ρ).tsubst (TSub.lift σ2)
      let z1 := (z.dsubst ρ).tsubst σ1
      let z2 := (z'.dsubst ρ).tsubst σ2
      let c1 := (c.dsubst ρ).tsubst (TSub.lift3 σ1)
      let c2 := (c'.dsubst ρ).tsubst (TSub.lift3 σ2)
      let rec1 := Tm.listRec C1 z1 c1 r1
      let rec2 := Tm.listRec C2 z2 c2 r2
      let w1 := c1.tsubst3 h1 r1 rec1
      let w2 := c2.tsubst3 h2 r2 rec2
      have huCons : (ListPer S RA).rel DSub.id u1 (.cons h1 r1) :=
        ⟨m + 1, h1, h1, r1, r1, hAv.refl_left hh12, hTm.refl_left hr12, fun τ => by
          obtain ⟨vh1, _, vr1, _, hs1, _, hvh1, _, hvr1, _⟩ := hst τ
          exact ⟨vh1, h1.dsubst τ, vr1, r1.dsubst τ, hs1, .refl,
            hvh1, hAv.res τ (hAv.refl_left hh12), hvr1, hTm.res τ (hTm.refl_left hr12)⟩⟩
      have hCons12 : (ListPer S RA).rel DSub.id (.cons h1 r1) (.cons h2 r2) :=
        ⟨m + 1, h1, h2, r1, r2, hh12, hr12, fun τ =>
          ⟨h1.dsubst τ, h2.dsubst τ, r1.dsubst τ, r2.dsubst τ, .refl, .refl,
            hAv.res τ (hAv.refl_left hh12), hAv.res τ (hAv.refl_right hh12),
            hTm.res τ (hTm.refl_left hr12), hTm.res τ (hTm.refl_right hr12)⟩⟩
      obtain ⟨RCr, hRCr⟩ := hC hΦ (ctxRel_snoc_ext (A := .list A) hΓ hList ⟨m, hr12⟩)
      have hRec : RCr.rel DSub.id rec1 rec2 := by
        rw [ty_tsubst_cons, ty_tsubst_cons] at hRCr
        exact ih hz hc hΦ hΓ hRA hr12 hRCr
      have hΓ1 := ctxRel_snoc_ext (A := A) hΓ hRA hh12
      have hΓ2 := ctxRel_snoc_ext (A := .list A.tshift) (R := ListPer S RA) hΓ1
        (by rw [hAtshiftEq, hAtshiftEq]; exact hList) ⟨m, hr12⟩
      have hΓ3 := ctxRel_snoc_ext (A := C.tren TRen.listMotive) hΓ2
        (by rw [hListMotiveEq, hListMotiveEq]; rwa [ty_tsubst_cons, ty_tsubst_cons] at hRCr) hRec
      obtain ⟨Rmid, hRmid⟩ := hC hΦ (ctxRel_snoc_ext (A := .list A) (ctxRel_refl_left hΓ) (semTyAt_refl_left hList) huCons)
      obtain ⟨Rcons, hRcons⟩ := hC hΦ (ctxRel_snoc_ext (A := .list A) hΓ hList hCons12)
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRmid hRcons
      have hEq1 : R = Rmid := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lC) hR)
        (semTyAt_mono (Nat.le_max_right l lC) hRmid)
      have hEq2 : Rmid = Rcons := semTyAt_unique_mid hRmid hRcons
      subst hEq1; subst hEq2
      have hw12 : R.rel DSub.id w1 w2 := by
        have h0 := hc hΦ hΓ3 (by rw [hListStepEq, hListStepEq]; exact hRcons)
        rwa [tm_tsubst_cons3, tm_tsubst_cons3] at h0
      refine hRv.coh_exp hw12 fun {p} τ => ?_
      obtain ⟨vh1, vh2, vr1, vr2, hs1, hs2, hvh1, hvh2, hvr1, hvr2⟩ := hst τ
      rw [DSub.comp_id] at hvh1 hvh2 hvr1 hvr2
      have hΦτ := faceSat_mono τ hΦ
      have hΓτ := ctxRel_res τ hΓ
      have hRAτ : SemTyAt S lA ((A.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1))
          ((A.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2)) (RA.res τ) := by
        have h0 := semTyAt_dsubst τ hRA; simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] using h0
      have hListτ : SemTyAt S lA (((Ty.list A).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1))
          (((Ty.list A).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2)) ((ListPer S RA).res τ) := by
        have h0 := semTyAt_dsubst τ hList
        simpa only [Ty.dsubst, Ty.tsubst, Ty.tsubst_dsubst_comm, Ty.dsubst_comp] using h0
      have hRconsτ : SemTyAt S lC
          (((C.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ1))).tsubst1 (.cons (h1.dsubst τ) (r1.dsubst τ)))
          (((C.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ2))).tsubst1 (.cons (h2.dsubst τ) (r2.dsubst τ)))
          (R.res τ) := by
        have h0 := semTyAt_dsubst τ hRcons
        rw [Ty.tsubst1_dsubst, Ty.tsubst1_dsubst] at h0
        simpa only [Tm.dsubst, Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift] using h0
      have hEval1 : ∀ (X : Ty d (n + 1)), (X.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ1)) =
          ((X.dsubst ρ).tsubst (TSub.lift σ1)).dsubst τ := fun X => by
        rw [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift]
      have hEval2 : ∀ (X : Ty d (n + 1)), (X.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ2)) =
          ((X.dsubst ρ).tsubst (TSub.lift σ2)).dsubst τ := fun X => by
        rw [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift]
      have hvh1' : (RA.res τ).rel DSub.id vh1 (h1.dsubst τ) := by simpa only [CubPer.res_rel, DSub.id_comp] using hvh1
      have hvh2' : (RA.res τ).rel DSub.id vh2 (h2.dsubst τ) := by simpa only [CubPer.res_rel, DSub.id_comp] using hvh2
      have hvr1' : (ListPerN S m (RA.res τ)).rel DSub.id vr1 (r1.dsubst τ) := by
        rw [← listPerN_res]; simpa only [CubPer.res_rel, DSub.id_comp] using hvr1
      have hvr2' : (ListPerN S m (RA.res τ)).rel DSub.id vr2 (r2.dsubst τ) := by
        rw [← listPerN_res]; simpa only [CubPer.res_rel, DSub.id_comp] using hvr2
      have hAvτ := hAv.res_valid τ
      have hTmτ := perValid_listPerN m hAvτ
      have hConsW1 : ((ListPer S RA).res τ).rel DSub.id (.cons vh1 vr1) (.cons (h1.dsubst τ) (r1.dsubst τ)) := by
        rw [listPer_res]
        exact ⟨m + 1, vh1, h1.dsubst τ, vr1, r1.dsubst τ, hvh1', hvr1', fun η =>
          ⟨vh1.dsubst η, (h1.dsubst τ).dsubst η, vr1.dsubst η, (r1.dsubst τ).dsubst η, .refl, .refl,
            hAvτ.res η (hAvτ.refl_left hvh1'), hAvτ.res η (hAvτ.refl_right hvh1'),
            hTmτ.res η (hTmτ.refl_left hvr1'), hTmτ.res η (hTmτ.refl_right hvr1')⟩⟩
      have hConsW2 : ((ListPer S RA).res τ).rel DSub.id (.cons vh2 vr2) (.cons (h2.dsubst τ) (r2.dsubst τ)) := by
        rw [listPer_res]
        exact ⟨m + 1, vh2, h2.dsubst τ, vr2, r2.dsubst τ, hvh2', hvr2', fun η =>
          ⟨vh2.dsubst η, (h2.dsubst τ).dsubst η, vr2.dsubst η, (r2.dsubst τ).dsubst η, .refl, .refl,
            hAvτ.res η (hAvτ.refl_left hvh2'), hAvτ.res η (hAvτ.refl_right hvh2'),
            hTmτ.res η (hTmτ.refl_left hvr2'), hTmτ.res η (hTmτ.refl_right hvr2')⟩⟩
      -- Left branch
      have hΓ1τ := ctxRel_refl_left hΓτ
      have hList1τ := semTyAt_refl_left hListτ
      have hvr1L : ((ListPer S RA).res τ).rel DSub.id vr1 (r1.dsubst τ) := by
        rw [listPer_res]; exact ⟨m, hvr1'⟩
      obtain ⟨R1r, hR1r⟩ := hC hΦτ (ctxRel_snoc_ext (A := .list A) hΓ1τ hList1τ hvr1L)
      have hRec1v : R1r.rel DSub.id (.listRec (C1.dsubst τ) (z1.dsubst τ) (c1.dsubst τ) vr1) (rec1.dsubst τ) := by
        have h0 := ih (C_l := C_l) (C_r := C_l) (tmEqOk_refl_left hz) (tmEqOk_refl_left hc)
          hΦτ hΓ1τ (semTyAt_refl_left hRAτ) hvr1' (by rwa [ty_tsubst_cons, ty_tsubst_cons] at hR1r)
        rw [hEval1 C_l, ← TSub.dsubst_lift3, ← Tm.dsubst_comp, ← Tm.dsubst_comp,
          ← Tm.tsubst_dsubst_comm, ← Tm.tsubst_dsubst_comm] at h0
        simpa only [rec1, Tm.dsubst] using h0
      obtain ⟨R1c, hR1c⟩ := hC hΦτ (ctxRel_snoc_ext (A := .list A) hΓ1τ hList1τ hConsW1)
      rw [ty_tsubst_cons, ty_tsubst_cons] at hR1c
      have hR1cEq : R1c = R.res τ := semTyAt_unique_mid hR1c hRconsτ
      subst hR1cEq
      have hΓ1v1 := ctxRel_snoc_ext (A := A) hΓ1τ (semTyAt_refl_left hRAτ) hvh1'
      have hΓ1v2 := ctxRel_snoc_ext (A := .list A.tshift) hΓ1v1
        (by rw [hAtshiftEq, hAtshiftEq]; exact hList1τ) hvr1L
      have hΓ1v3 := ctxRel_snoc_ext (A := C.tren TRen.listMotive) hΓ1v2
        (by rw [hListMotiveEq, hListMotiveEq]; rwa [ty_tsubst_cons, ty_tsubst_cons] at hR1r) hRec1v
      have hLeftRel : R.rel τ
          ((c1.dsubst τ).tsubst3 vh1 vr1 (.listRec (C1.dsubst τ) (z1.dsubst τ) (c1.dsubst τ) vr1))
          (w1.dsubst τ) := by
        have h0 := (tmEqOk_refl_left hc) hΦτ hΓ1v3 (by rw [hListStepEq, hListStepEq]; exact hR1c)
        rw [tm_tsubst_cons3, tm_tsubst_cons3, ← TSub.dsubst_lift3, ← Tm.dsubst_comp,
          ← Tm.tsubst_dsubst_comm] at h0
        simpa only [CubPer.res_rel, DSub.id_comp, w1, Tm.tsubst3_dsubst] using h0
      -- Right branch
      have hΓ2τ := ctxRel_refl_right hΓτ
      have hList2τ := semTyAt_refl_right hListτ
      have hvr2L : ((ListPer S RA).res τ).rel DSub.id vr2 (r2.dsubst τ) := by
        rw [listPer_res]; exact ⟨m, hvr2'⟩
      obtain ⟨R2r, hR2r⟩ := hC hΦτ (ctxRel_snoc_ext (A := .list A) hΓ2τ hList2τ hvr2L)
      have hRec2v : R2r.rel DSub.id (.listRec (C2.dsubst τ) (z2.dsubst τ) (c2.dsubst τ) vr2) (rec2.dsubst τ) := by
        have h0 := ih (C_l := C_r) (C_r := C_r) (tmEqOk_refl_right hz) (tmEqOk_refl_right hc)
          hΦτ hΓ2τ (semTyAt_refl_right hRAτ) hvr2' (by rwa [ty_tsubst_cons, ty_tsubst_cons] at hR2r)
        rw [hEval2 C_r, ← TSub.dsubst_lift3, ← Tm.dsubst_comp, ← Tm.dsubst_comp,
          ← Tm.tsubst_dsubst_comm, ← Tm.tsubst_dsubst_comm] at h0
        simpa only [rec2, Tm.dsubst] using h0
      obtain ⟨R2c, hR2c⟩ := hC hΦτ (ctxRel_snoc_ext (A := .list A) hΓ2τ hList2τ hConsW2)
      rw [ty_tsubst_cons, ty_tsubst_cons] at hR2c
      have hR2cEq : R2c = R.res τ := semTyAt_unique_right hR2c hRconsτ
      subst hR2cEq
      have hΓ2v1 := ctxRel_snoc_ext (A := A) hΓ2τ (semTyAt_refl_right hRAτ) hvh2'
      have hΓ2v2 := ctxRel_snoc_ext (A := .list A.tshift) hΓ2v1
        (by rw [hAtshiftEq, hAtshiftEq]; exact hList2τ) hvr2L
      have hΓ2v3 := ctxRel_snoc_ext (A := C.tren TRen.listMotive) hΓ2v2
        (by rw [hListMotiveEq, hListMotiveEq]; rwa [ty_tsubst_cons, ty_tsubst_cons] at hR2r) hRec2v
      have hRightRel : R.rel τ
          ((c2.dsubst τ).tsubst3 vh2 vr2 (.listRec (C2.dsubst τ) (z2.dsubst τ) (c2.dsubst τ) vr2))
          (w2.dsubst τ) := by
        have h0 := (tmEqOk_refl_right hc) hΦτ hΓ2v3 (by rw [hListStepEq, hListStepEq]; exact hR2c)
        rw [tm_tsubst_cons3, tm_tsubst_cons3, ← TSub.dsubst_lift3, ← Tm.dsubst_comp,
          ← Tm.tsubst_dsubst_comm] at h0
        simpa only [CubPer.res_rel, DSub.id_comp, w2, Tm.tsubst3_dsubst] using h0
      exact ⟨(c1.dsubst τ).tsubst3 vh1 vr1 (.listRec (C1.dsubst τ) (z1.dsubst τ) (c1.dsubst τ) vr1),
        (c2.dsubst τ).tsubst3 vh2 vr2 (.listRec (C2.dsubst τ) (z2.dsubst τ) (c2.dsubst τ) vr2),
        (steps_listRec hs1).trans (Steps.single (.listRec_cons _ _ _ _ _)),
        (steps_listRec hs2).trans (Steps.single (.listRec_cons _ _ _ _ _)),
        hLeftRel, hRightRel⟩
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨RA, hRA⟩ := hA hΦ hΓ
  obtain ⟨m, hm⟩ := hxs hΦ hΓ (semTyAt_list hRA)
  rw [ty_eval_tsubst1, ty_eval_tsubst1] at hR
  exact hInd m hz hc hΦ hΓ hRA hm hR

theorem tmEqOk_listRec_nil {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {C : Ty d (n + 1)} {z : Tm d n} {c : Tm d (n + 3)}
    (hz : TermOk S Φ Γ z (C.tsubst1 .nil)) :
    TmEqOk S Φ Γ (.listRec C z c .nil) z (C.tsubst1 .nil) := by
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  exact (semTyAt_valid hR).coh_exp_step_left (hz hΦ hΓ hR) fun _ => Steps.single (.listRec_nil _ _ _)

theorem tmEqOk_listRec_cons {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {C : Ty d (n + 1)} {z : Tm d n} {c : Tm d (n + 3)} {h t : Tm d n}
    (hA : TyOk S Φ Γ A)
    (hC : TyOk S Φ (.snoc Γ (.list A)) C)
    (hz : TermOk S Φ Γ z (C.tsubst1 .nil))
    (hc : TermOk S Φ (.snoc (.snoc (.snoc Γ A) (.list A.tshift)) (C.tren TRen.listMotive))
      c (C.tsubst TSub.listStep))
    (hh : TermOk S Φ Γ h A) (ht : TermOk S Φ Γ t (.list A)) :
    TmEqOk S Φ Γ (.listRec C z c (.cons h t)) (c.tsubst3 h t (.listRec C z c t)) (C.tsubst1 (.cons h t)) := by
  have hRec : TermOk S Φ Γ (.listRec C z c t) (C.tsubst1 t) := tmEqOk_listRec_cong hA hC hz hc ht
  obtain ⟨lA, hA⟩ := hA
  obtain ⟨lC, hC⟩ := hC
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨RA, hRA⟩ := hA hΦ hΓ
  have hList := semTyAt_list hRA
  have hh' := hh hΦ hΓ hRA
  have ht' := ht hΦ hΓ hList
  obtain ⟨RCt, hRCt⟩ := hC hΦ (ctxRel_snoc_ext (A := .list A) hΓ hList ht')
  rw [ty_tsubst_cons, ty_tsubst_cons, ← ty_eval_tsubst1, ← ty_eval_tsubst1] at hRCt
  have hRec' := hRec hΦ hΓ hRCt
  have hAtshiftEq : ∀ (σ : TSub k 0 n) (a : Tm k 0),
      (((Ty.list A.tshift).dsubst ρ).tsubst (tsubCons a σ)) = .list ((A.dsubst ρ).tsubst σ) := fun σ a => by
    simp only [Ty.dsubst, Ty.tsubst, Ty.tshift, Ty.dsubst_tren_comm, Ty.tsubst_tren]; rfl
  have hListMotiveEq : ∀ (σ : TSub k 0 n) (a b : Tm k 0),
      ((C.tren TRen.listMotive).dsubst ρ).tsubst (tsubCons b (tsubCons a σ)) =
      ((C.dsubst ρ).tsubst (TSub.lift σ)).tsubst1 b := fun σ a b => by
    rw [Ty.listMotive_dsubst, ty_tsubst_cons2, Ty.listMotive_tsubst, Ty.listMotive_tsubst2]
  have hΓ1 := ctxRel_snoc_ext (A := A) hΓ hRA hh'
  have hΓ2 := ctxRel_snoc_ext (A := .list A.tshift) hΓ1
    (by rw [hAtshiftEq, hAtshiftEq]; exact hList) ht'
  have hΓ3 := ctxRel_snoc_ext (A := C.tren TRen.listMotive) hΓ2
    (by rw [hListMotiveEq, hListMotiveEq]; rwa [ty_eval_tsubst1, ty_eval_tsubst1] at hRCt) hRec'
  have hSt : SemTyAt S l
      (((C.tsubst TSub.listStep).dsubst ρ).tsubst (tsubCons ((Tm.listRec C z c t).dsubst ρ |>.tsubst σ1)
        (tsubCons ((t.dsubst ρ).tsubst σ1) (tsubCons ((h.dsubst ρ).tsubst σ1) σ1))))
      (((C.tsubst TSub.listStep).dsubst ρ).tsubst (tsubCons ((Tm.listRec C z c t).dsubst ρ |>.tsubst σ2)
        (tsubCons ((t.dsubst ρ).tsubst σ2) (tsubCons ((h.dsubst ρ).tsubst σ2) σ2)))) R := by
    have hEq : ∀ (σ : TSub k 0 n) (b : Tm k 0),
        ((C.tsubst TSub.listStep).dsubst ρ).tsubst
          (tsubCons b (tsubCons ((t.dsubst ρ).tsubst σ) (tsubCons ((h.dsubst ρ).tsubst σ) σ))) =
        (((C.tsubst1 (.cons h t)).dsubst ρ).tsubst σ) := fun σ b => by
      rw [Ty.listStep_dsubst, ty_tsubst_cons3, Ty.listStep_tsubst, Ty.tsubst3, Ty.tsubst_comp,
        TSub.pair3_listStep, Ty.tsubst1, ty_eval_tsubst1]
      rfl
    rwa [hEq, hEq]
  have hc' := hc hΦ hΓ3 hSt
  rw [tm_tsubst_cons3, tm_tsubst_cons3] at hc'
  have hRhs : ((c.tsubst3 h t (.listRec C z c t)).dsubst ρ).tsubst σ2 =
      ((c.dsubst ρ).tsubst (TSub.lift3 σ2)).tsubst3 ((h.dsubst ρ).tsubst σ2) ((t.dsubst ρ).tsubst σ2)
        (((Tm.listRec C z c t).dsubst ρ).tsubst σ2) := by
    rw [Tm.tsubst3_dsubst, Tm.tsubst3_tsubst]
  rw [hRhs]
  refine (semTyAt_valid hR).coh_exp_step_left hc' fun τ => ?_
  simp only [Tm.dsubst, Tm.tsubst, Tm.tsubst3_dsubst]
  exact Steps.single (.listRec_cons _ _ _ _ _)

end Feijoa.Model
