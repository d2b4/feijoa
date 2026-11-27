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
    {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {c : DeclId} {ls : List Lvl} {decl : Decl}
    (hlook : S.lookup c = some decl) (hlen : ls.length = decl.levelParams) :
    TermOk S_top Φ Γ (.const c ls) (decl.ty.lsubst ls).closedShift := by
  intro k ρ σ1 σ2 _ _ l R hA
  obtain ⟨_, body, hkind, hbody⟩ := hSigOk c decl hlook
  have htop : S_top.lookup c = some decl := hPref c decl hlook
  rw [ty_eval_closedShift, ty_eval_closedShift] at hA
  have hA0 : SemTyAt S_top l (((decl.ty.lsubst ls).dsubst (DSub.closed (d := k))).tsubst TSub.id)
      (((decl.ty.lsubst ls).dsubst (DSub.closed (d := k))).tsubst TSub.id) R := by
    rwa [ty_closedShift_dsubst0]
  have hb := hbody ls ls hlen (Lvl.ListEqv.refl ls)
    (k := k) (ρ := DSub.closed) (σ1 := TSub.id) (σ2 := TSub.id) (faceSat_nil _) trivial hA0
  rw [tm_closedShift_dsubst0] at hb
  have hStep : ∀ {m : Nat} (τ : DSub m k),
      Steps S_top ((Tm.const c ls).dsubst τ) ((body.lsubst ls).closedShift.dsubst τ) := by
    intro m τ
    rcases hkind with hdef | hopq
    · have hdecl : decl = ⟨decl.ty, .defDecl body, decl.levelParams⟩ := by cases decl; cases hdef; rfl
      rw [hdecl] at htop
      simpa only [Tm.dsubst, Tm.closedShift_dsubst] using Steps.single (Step.const_def htop hlen)
    · have hdecl : decl = ⟨decl.ty, .opaqueDecl body, decl.levelParams⟩ := by cases decl; cases hopq; rfl
      rw [hdecl] at htop
      simpa only [Tm.dsubst, Tm.closedShift_dsubst] using Steps.single (Step.const_opaque htop hlen)
  exact (semTyAt_valid hA).coh_exp_step_both hb hStep hStep

theorem tmEqOk_const_delta {S_top S : Sig} (hPref : SigPrefix S S_top) (hSigOk : SigOk S_top S)
    {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {c : DeclId} {ls : List Lvl}
    {A : Ty 0 0} {body : Tm 0 0} {u : Nat}
    (hlook : S.lookup c = some ⟨A, .defDecl body, u⟩) (hlen : ls.length = u) :
    TmEqOk S_top Φ Γ (.const c ls) (body.lsubst ls).closedShift (A.lsubst ls).closedShift := by
  intro k ρ σ1 σ2 _ _ l R hA
  obtain ⟨_, body', hkind, hbody⟩ := hSigOk c ⟨A, .defDecl body, u⟩ hlook
  have hbeq : body' = body := by rcases hkind with h | h <;> cases h; rfl
  subst hbeq
  have htop : S_top.lookup c = some ⟨A, .defDecl body', u⟩ := hPref c _ hlook
  rw [ty_eval_closedShift, ty_eval_closedShift] at hA
  have hA0 : SemTyAt S_top l (((A.lsubst ls).dsubst (DSub.closed (d := k))).tsubst TSub.id)
      (((A.lsubst ls).dsubst (DSub.closed (d := k))).tsubst TSub.id) R := by
    rwa [ty_closedShift_dsubst0]
  have hb := hbody ls ls hlen (Lvl.ListEqv.refl ls)
    (k := k) (ρ := DSub.closed) (σ1 := TSub.id) (σ2 := TSub.id) (faceSat_nil _) trivial hA0
  rw [tm_closedShift_dsubst0] at hb
  simp only [Tm.dsubst, Tm.tsubst, tm_eval_closedShift]
  refine (semTyAt_valid hA).coh_exp_step_left hb fun τ => ?_
  simpa only [Tm.dsubst, Tm.closedShift_dsubst] using Steps.single (Step.const_def htop hlen)

theorem tmEqOk_const_cong {S_top S : Sig} (hPref : SigPrefix S S_top) (hSigOk : SigOk S_top S)
    {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {c : DeclId} {ls1 ls2 : List Lvl} {decl : Decl}
    (hlook : S.lookup c = some decl) (hlen : ls1.length = decl.levelParams)
    (hls : Lvl.ListEqv ls1 ls2) :
    TmEqOk S_top Φ Γ (.const c ls1) (.const c ls2) (decl.ty.lsubst ls1).closedShift := by
  intro k ρ σ1 σ2 _ _ l R hA
  obtain ⟨_, body, hkind, hbody⟩ := hSigOk c decl hlook
  have htop : S_top.lookup c = some decl := hPref c decl hlook
  have hlen2 : ls2.length = decl.levelParams := hls.length_eq.symm.trans hlen
  rw [ty_eval_closedShift, ty_eval_closedShift] at hA
  have hA0 : SemTyAt S_top l (((decl.ty.lsubst ls1).dsubst (DSub.closed (d := k))).tsubst TSub.id)
      (((decl.ty.lsubst ls1).dsubst (DSub.closed (d := k))).tsubst TSub.id) R := by
    rwa [ty_closedShift_dsubst0]
  have hb := hbody ls1 ls2 hlen hls
    (k := k) (ρ := DSub.closed) (σ1 := TSub.id) (σ2 := TSub.id) (faceSat_nil _) trivial hA0
  rw [tm_closedShift_dsubst0, tm_closedShift_dsubst0] at hb
  have hStep : ∀ (ls : List Lvl), ls.length = decl.levelParams →
      ∀ {m : Nat} (τ : DSub m k),
        Steps S_top ((Tm.const c ls).dsubst τ) ((body.lsubst ls).closedShift.dsubst τ) := by
    intro ls hlen' m τ
    rcases hkind with hdef | hopq
    · have hdecl : decl = ⟨decl.ty, .defDecl body, decl.levelParams⟩ := by cases decl; cases hdef; rfl
      rw [hdecl] at htop
      simpa only [Tm.dsubst, Tm.closedShift_dsubst] using Steps.single (Step.const_def htop hlen')
    · have hdecl : decl = ⟨decl.ty, .opaqueDecl body, decl.levelParams⟩ := by cases decl; cases hopq; rfl
      rw [hdecl] at htop
      simpa only [Tm.dsubst, Tm.closedShift_dsubst] using Steps.single (Step.const_opaque htop hlen')
  exact (semTyAt_valid hA).coh_exp_step_both hb (hStep ls1 hlen) (hStep ls2 hlen2)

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

/-- A literal `natLit k` is the numeral `k` of the model (`M10.0n`): it steps to `zero` or to
    `succ (natLit (k - 1))` (`Step.natLit_zero`, `Step.natLit_succ`). -/
theorem natLit_natPerN {S : Sig} : ∀ (k : Nat) {d j : Nat} {ψ : DSub j d},
    (NatPerN S k).rel ψ (.natLit k) (.natLit k)
  | 0, _, _, _ => fun _ => ⟨Steps.single .natLit_zero, Steps.single .natLit_zero⟩
  | k + 1, _, _, _ => fun _ =>
      ⟨.natLit k, .natLit k, Steps.single (.natLit_succ k), Steps.single (.natLit_succ k),
        natLit_natPerN k⟩

theorem termOk_natLit {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (k : Nat) :
    TermOk S Φ Γ (.natLit k) .nat := by
  intro j ρ σ1 σ2 _ _ l R hA
  have hEq : R = NatPer S := semTyAt_unique_left hA semTyAt_nat
  subst hEq; exact ⟨k, natLit_natPerN k⟩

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

theorem tmEqOk_natLit_zero {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} :
    TmEqOk S Φ Γ (.natLit 0) .zero .nat := by
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  exact (semTyAt_valid hR).coh_exp_step_left (termOk_zero hΦ hΓ hR) fun _ => Steps.single .natLit_zero

theorem tmEqOk_natLit_succ {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (m : Nat) :
    TmEqOk S Φ Γ (.natLit (m + 1)) (.succ (.natLit m)) .nat := by
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  exact (semTyAt_valid hR).coh_exp_step_left (tmEqOk_succ_cong (termOk_natLit m) hΦ hΓ hR)
    fun _ => Steps.single (.natLit_succ m)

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

/-! ## 4. Circle HIT (`S¹`) Constructors & Eliminator (`s1Rec`) -/

private theorem dsubExt_shift_var0 {m k : Nat} (τ : DSub m k) :
    dsubExt (DSub.comp DSub.shift τ) (.var 0) = DSub.lift τ := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  simp only [dsubExt, DSub.comp, DSub.lift, Fin.cases_succ, Dim.subst_comp, DSub.comp_assoc,
    DSub.single_shift, DSub.id_comp]

private theorem dsubExt_comp_wk1 {m k : Nat} (τ : DSub m (k + 1)) (s : Dim m) :
    DSub.comp (dsubExt τ s) DSub.wk1 = dsubExt (DSub.comp τ DSub.shift) s := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  simp only [dsubExt, DSub.comp, DSub.wk1, DSub.lift, DSub.shift, Fin.cases_succ, Dim.subst]

private theorem dsub_lift_lift_wk1_eq {m k : Nat} (τ : DSub m k) :
    DSub.comp (DSub.lift (DSub.lift τ)) DSub.wk1 = DSub.lift (DSub.comp DSub.shift τ) := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  simp only [DSub.comp, DSub.wk1, DSub.lift, DSub.shift, Fin.cases_succ, Dim.subst]

private theorem dsub_comp_single_eq {m k : Nat} (τ : DSub m k) {r r' : Dim k}
    (hrr : r.subst τ = r'.subst τ) :
    DSub.comp τ (DSub.single r) = DSub.comp τ (DSub.single r') := by
  funext i
  refine Fin.cases ?_ (fun _ => rfl) i
  simpa only [DSub.comp, DSub.single, Fin.cases_zero] using hrr

private theorem s1_fhcom_ok {S : Sig} {k : Nat} {r r' : Dim k} {φ1 φ2 : Cof k}
    {t1 t2 : Tm (k + 1) 0} {a1 a2 : Tm k 0}
    (hφ : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 ↔ CofSat τ φ2)
    (ht : ∀ {m : Nat} (τ : DSub m k) (s : Dim m), CofSat τ φ1 →
      S1Rel S (t1.dsubst (dsubExt τ s)) (t2.dsubst (dsubExt τ s)))
    (ha : S1Rel S a1 a2)
    (hbd : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
      S1Rel S ((t1.dsubst1 r).dsubst τ) (a1.dsubst τ)) :
    S1Rel S (.fhcom .s1 r r' φ1 t1 a1) (.fhcom .s1 r r' φ2 t2 a2) := by
  have hCom : S1Rel S (.com .s1 r r' φ1 t1 a1) (.com .s1 r r' φ2 t2 a2) := by
    have hK : KanTy S 0 (.s1 : Ty k 0) .s1 (S1Per S) := kanTy_s1 (fun {_} _ => ⟨.refl, .refl⟩)
    exact hK DSub.shift (semTyAt_s1 (l := 0)) (semTyAt_s1 (l := 0)) r r' φ1 φ2 t1 t2 a1 a2 hφ
      (fun τ hτ => by
        rw [← dsubExt_shift_var0 τ]
        exact ht (DSub.comp DSub.shift τ) (.var 0) (cofSat_mono DSub.shift τ φ1 hτ))
      ha hbd
  exact (perValid_s1 (d := k)).coh_exp_step_both (ψ := DSub.id) hCom
    (fun _ => Steps.single (.fhcom_to_com _ _ _ _ _ _ rfl))
    (fun _ => Steps.single (.fhcom_to_com _ _ _ _ _ _ rfl))

private theorem s1_fhcomFill_ok {S : Sig} {k : Nat} {r : Dim k} {φ1 φ2 : Cof k}
    {t1 t2 : Tm (k + 1) 0} {a1 a2 : Tm k 0}
    (hφ : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 ↔ CofSat τ φ2)
    (ht : ∀ {m : Nat} (τ : DSub m k) (s : Dim m), CofSat τ φ1 →
      S1Rel S (t1.dsubst (dsubExt τ s)) (t2.dsubst (dsubExt τ s)))
    (ha : S1Rel S a1 a2)
    (hbd : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
      S1Rel S ((t1.dsubst1 r).dsubst τ) (a1.dsubst τ)) :
    S1Rel S (fhcomFill .s1 r φ1 t1 a1) (fhcomFill .s1 r φ2 t2 a2) := by
  refine s1_fhcom_ok
    (fun τ => by simp only [Cof.dshift, cofSat_dsubst]; exact hφ (DSub.comp τ DSub.shift))
    (fun τ s hτ => by
      simp only [Cof.dshift, cofSat_dsubst] at hτ
      rw [Tm.dsubst_comp, Tm.dsubst_comp, dsubExt_comp_wk1]
      exact ht (DSub.comp τ DSub.shift) s hτ)
    (ha.res DSub.shift)
    (fun τ hτ => by
      simp only [Cof.dshift, cofSat_dsubst] at hτ
      have h0 : ((t1.dsubst DSub.wk1).dsubst1 r.dshift).dsubst τ =
          (t1.dsubst1 r).dsubst (DSub.comp τ DSub.shift) := by
        simp only [Tm.dsubst1, Tm.dsubst_comp, dsub_single_dshift_wk1, DSub.comp_assoc]
      have h1 : (a1.dshift).dsubst τ = a1.dsubst (DSub.comp τ DSub.shift) := by
        rw [Tm.dshift, Tm.dsubst_comp]
      rw [h0, h1]
      exact hbd (DSub.comp τ DSub.shift) hτ)

private theorem s1_fhcomFill_at_r {S : Sig} {k : Nat} {r : Dim k} {φ : Cof k}
    {t : Tm (k + 1) 0} {a : Tm k 0} (ha : S1Rel S a a) :
    S1Rel S ((fhcomFill .s1 r φ t a).dsubst1 r) a := by
  have hEq : (fhcomFill .s1 r φ t a).dsubst1 r = .fhcom .s1 r r φ t a := by
    simp only [fhcomFill, Tm.dsubst1, Tm.dsubst, Ty.dsubst, Dim.dshift, Cof.dshift, Tm.dshift,
      Dim.subst_comp, Cof.dsubst_comp, Tm.dsubst_comp, DSub.single_shift, dsub_lift_single_wk1,
      Dim.subst_id, Cof.dsubst_id, Tm.dsubst_id]
    rfl
  rw [hEq]
  exact (perValid_s1 (d := k)).coh_exp_step_left (ψ := DSub.id) ha fun _ =>
    (Steps.single (.fhcom_to_com _ _ _ _ _ _ rfl)).trans (Steps.single (.com_refl _ _ _ _ _ _ rfl))

private theorem s1_fhcomFill_at_r' {S : Sig} {k : Nat} {r r' : Dim k} {φ : Cof k}
    {t : Tm (k + 1) 0} {a : Tm k 0}
    (hCom : S1Rel S (.com .s1 r r' φ t a) (.com .s1 r r' φ t a)) :
    S1Rel S ((fhcomFill .s1 r φ t a).dsubst1 r') (.com .s1 r r' φ t a) := by
  have hEq : (fhcomFill .s1 r φ t a).dsubst1 r' = .fhcom .s1 r r' φ t a := by
    simp only [fhcomFill, Tm.dsubst1, Tm.dsubst, Ty.dsubst, Dim.dshift, Cof.dshift, Tm.dshift,
      Dim.subst_comp, Cof.dsubst_comp, Tm.dsubst_comp, DSub.single_shift, dsub_lift_single_wk1,
      Dim.subst_id, Cof.dsubst_id, Tm.dsubst_id]
    rfl
  rw [hEq]
  exact (perValid_s1 (d := k)).coh_exp_step_left (ψ := DSub.id) hCom fun _ =>
    Steps.single (.fhcom_to_com _ _ _ _ _ _ rfl)

private theorem s1_fhcomFill_face {S : Sig} {m k : Nat} (τ : DSub m k)
    {r : Dim k} {φ : Cof k} {t : Tm (k + 1) 0} {a : Tm k 0}
    (hφτ : CofSat τ φ)
    (ht : S1Rel S (t.dsubst (DSub.lift τ)) (t.dsubst (DSub.lift τ)))
    (hbd : ∀ {p : Nat} (σ : DSub p k), CofSat σ φ →
      S1Rel S ((t.dsubst1 r).dsubst σ) (a.dsubst σ)) :
    S1Rel S ((fhcomFill .s1 r φ t a).dsubst (DSub.lift τ)) (t.dsubst (DSub.lift τ)) := by
  have hStep : ∀ {p : Nat} (ρ : DSub p (m + 1)),
      Steps S (((fhcomFill .s1 r φ t a).dsubst (DSub.lift τ)).dsubst ρ)
        ((Tm.com .s1 (r.subst τ).dshift (.var 0) (φ.dsubst τ).dshift
          ((t.dsubst DSub.wk1).dsubst (DSub.lift (DSub.lift τ))) (a.dsubst τ).dshift).dsubst ρ) := by
    intro p ρ
    have hEq : (fhcomFill .s1 r φ t a).dsubst (DSub.lift τ) =
        .fhcom .s1 (r.subst τ).dshift (.var 0) (φ.dsubst τ).dshift
          ((t.dsubst DSub.wk1).dsubst (DSub.lift (DSub.lift τ))) (a.dsubst τ).dshift := by
      simp only [fhcomFill, Tm.dsubst, Ty.dsubst, Dim.dshift, Dim.subst_comp, DSub.shift_lift,
        Cof.dshift, Cof.dsubst_comp, Tm.dshift, Tm.dsubst_comp]
      rfl
    rw [hEq]
    exact Steps.single (.fhcom_to_com _ _ _ _ _ _ rfl)
  have hT_var0 : ((t.dsubst DSub.wk1).dsubst (DSub.lift (DSub.lift τ))).dsubst1 (.var 0) =
      t.dsubst (DSub.lift τ) := by
    rw [Tm.dsubst1, Tm.dsubst_comp, Tm.dsubst_comp, ← DSub.comp_assoc, dsub_lift_lift_wk1_eq,
      ← dsubExt, dsubExt_shift_var0]
  have hComFace : S1Rel S
      (.com .s1 (r.subst τ).dshift (.var 0) (φ.dsubst τ).dshift
        ((t.dsubst DSub.wk1).dsubst (DSub.lift (DSub.lift τ))) (a.dsubst τ).dshift)
      (t.dsubst (DSub.lift τ)) := by
    rw [← hT_var0]
    refine com_face_eq (perValid_s1 (d := m + 1)) (ψ := DSub.id)
      (by
        rw [Cof.dshift, cofSat_dsubst, DSub.id_comp, cofSat_dsubst]
        exact cofSat_mono DSub.shift τ φ hφτ)
      (by simpa only [S1Per, hT_var0] using ht)
      (fun {p} ρ hrrρ => ?_)
    have hsatρ : CofSat (DSub.comp ρ (DSub.comp DSub.shift τ)) φ :=
      cofSat_mono ρ (DSub.comp DSub.shift τ) φ (cofSat_mono DSub.shift τ φ hφτ)
    have h0 := hbd (DSub.comp ρ (DSub.comp DSub.shift τ)) hsatρ
    have hL : ((a.dsubst τ).dshift).dsubst ρ = a.dsubst (DSub.comp ρ (DSub.comp DSub.shift τ)) := by
      simp only [Tm.dshift, Tm.dsubst_comp, DSub.comp_assoc]
    have hR : (t.dsubst (DSub.lift τ)).dsubst ρ =
        (t.dsubst1 r).dsubst (DSub.comp ρ (DSub.comp DSub.shift τ)) := by
      rw [Tm.dsubst1, Tm.dsubst_comp, Tm.dsubst_comp]
      congr 1
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · change ρ 0 = r.subst (DSub.comp ρ (DSub.comp DSub.shift τ))
        rw [← Dim.subst_comp, ← Dim.subst_comp]
        exact hrrρ.symm
      · simp only [DSub.comp, DSub.lift, DSub.single, DSub.shift, Fin.cases_succ, Dim.subst]
    rw [hT_var0, hL, hR]
    exact h0.sym
  exact (perValid_s1 (d := m + 1)).coh_exp_step_left (ψ := DSub.id) hComFace hStep

theorem termOk_base {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} :
    TermOk S Φ Γ .base .s1 := by
  intro k ρ σ1 σ2 _ _ l R hR
  have hEq : R = S1Per S := semTyAt_unique_left hR semTyAt_s1
  subst hEq; exact S1Rel.base

theorem tmEqOk_loop_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {r r' : Dim d} (hrr : CofEntails Φ (.ceq r r')) :
    TmEqOk S Φ Γ (.loop r) (.loop r') .s1 := by
  intro k ρ σ1 σ2 hΦ _ l R hR
  have hEq : R = S1Per S := semTyAt_unique_left hR semTyAt_s1
  subst hEq
  have hrr' : r.subst ρ = r'.subst ρ := cofEntails_models hrr ρ hΦ
  simp only [Tm.dsubst, Tm.tsubst, hrr']
  cases hr : r'.subst ρ with
  | zero =>
    exact S1Rel.coh_exp S1Rel.base fun _ =>
      .mk (Steps.single .loop_zero) (Steps.single .loop_zero) S1Rel.base S1Rel.base
  | one =>
    exact S1Rel.coh_exp S1Rel.base fun _ =>
      .mk (Steps.single .loop_one) (Steps.single .loop_one) S1Rel.base S1Rel.base
  | var i => exact S1Rel.loop i

theorem termOk_loop {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (r : Dim d) :
    TermOk S Φ Γ (.loop r) .s1 :=
  tmEqOk_loop_cong (CofEntails.refl r)

theorem tmEqOk_loop_zero {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} :
    TmEqOk S Φ Γ (.loop .zero) .base .s1 := by
  intro k ρ σ1 σ2 _ _ l R hR
  have hEq : R = S1Per S := semTyAt_unique_left hR semTyAt_s1
  subst hEq
  exact S1Rel.coh_exp S1Rel.base fun _ =>
    .mk (Steps.single .loop_zero) .refl S1Rel.base S1Rel.base

theorem tmEqOk_loop_one {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} :
    TmEqOk S Φ Γ (.loop .one) .base .s1 := by
  intro k ρ σ1 σ2 _ _ l R hR
  have hEq : R = S1Per S := semTyAt_unique_left hR semTyAt_s1
  subst hEq
  exact S1Rel.coh_exp S1Rel.base fun _ =>
    .mk (Steps.single .loop_one) .refl S1Rel.base S1Rel.base

private theorem tsub_dsubst_single_dshift {k n : Nat} (r : Dim k) (σ : TSub k 0 n) :
    TSub.dsubst (DSub.single r) (TSub.dshift σ) = σ := by
  funext x
  simp only [TSub.dsubst, TSub.dshift, Tm.dsubst_comp, DSub.single_shift, Tm.dsubst_id]

theorem tyEqOk_tsubst1 {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {C1 C2 : Ty d (n + 1)} {t1 t2 : Tm d n}
    (hA : TyOk S Φ Γ A) (hC : TyEqOk S Φ (.snoc Γ A) C1 C2) (ht : TmEqOk S Φ Γ t1 t2 A) :
    TyEqOk S Φ Γ (C1.tsubst1 t1) (C2.tsubst1 t2) := by
  obtain ⟨lA, hA⟩ := hA
  obtain ⟨lC, hC⟩ := hC
  refine ⟨lC, fun {k ρ σ1 σ2} hΦ hΓ => ?_⟩
  obtain ⟨RA, hRA⟩ := hA hΦ hΓ
  have ht' := ht hΦ hΓ hRA
  obtain ⟨RC, hRC⟩ := hC hΦ (ctxRel_snoc_ext hΓ hRA ht')
  rw [ty_tsubst_cons, ty_tsubst_cons, ← ty_eval_tsubst1, ← ty_eval_tsubst1] at hRC
  exact ⟨RC, hRC⟩

private theorem tmEqOk_dsubst1_dshift {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t1 t2 : Tm (d + 1) n} {A : Ty (d + 1) n} (r : Dim d)
    (ht : TmEqOk S Φ.dshift Γ.dshift t1 t2 A) :
    TmEqOk S Φ Γ (t1.dsubst1 r) (t2.dsubst1 r) (A.dsubst1 r) := by
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  have hΦ' : FaceSat (dsubExt ρ (r.subst ρ)) Φ.dshift := by
    intro φ hφ
    obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hφ
    rw [Cof.dshift, cofSat_dsubst, dsubExt_shift]
    exact hΦ ψ hψ
  have hΓ' : CtxRel S Γ.dshift (dsubExt ρ (r.subst ρ)) σ1 σ2 := by
    rw [ctxRel_dshift_iff, dsubExt_shift]; exact hΓ
  have hR' : SemTyAt S l ((A.dsubst (dsubExt ρ (r.subst ρ))).tsubst σ1)
      ((A.dsubst (dsubExt ρ (r.subst ρ))).tsubst σ2) R := by
    rw [ty_eval_dsubst1, ty_eval_dsubst1] at hR
    have hE : ∀ (σ : TSub k 0 n),
        (A.dsubst (dsubExt ρ (r.subst ρ))).tsubst σ =
        ((A.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ)).dsubst1 (r.subst ρ) := fun σ => by
      rw [dsubExt, ← Ty.dsubst_comp, Ty.dsubst1, Ty.tsubst_dsubst_comm, tsub_dsubst_single_dshift]
    rwa [hE σ1, hE σ2]
  have h0 := ht hΦ' hΓ' hR'
  have hTm : ∀ (t : Tm (d + 1) n) (σ : TSub k 0 n),
      (t.dsubst (dsubExt ρ (r.subst ρ))).tsubst σ = ((t.dsubst1 r).dsubst ρ).tsubst σ := fun t σ => by
    rw [tm_eval_dsubst1, dsubExt, ← Tm.dsubst_comp, Tm.dsubst1, Tm.tsubst_dsubst_comm,
      tsub_dsubst_single_dshift]
  rwa [hTm t1 σ1, hTm t2 σ2] at h0

private theorem ty_dshift_tsubst1_loop_dsubst1 {d n : Nat} (C : Ty d (n + 1)) (r : Dim d) :
    (C.dshift.tsubst1 (.loop (.var 0))).dsubst1 r = C.tsubst1 (.loop r) := by
  simp only [Ty.dsubst1, Ty.tsubst1_dsubst, Ty.dshift, Ty.dsubst_comp, DSub.single_shift,
    Ty.dsubst_id, Tm.dsubst, Dim.subst, DSub.single, Fin.cases_zero]

private theorem tmEqOk_s1Rec_boundary_right {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {C1 C2 : Ty d (n + 1)} {b1 b2 : Tm d n} {l1 l2 : Tm (d + 1) n}
    (hC : TyEqOk S Φ (.snoc Γ .s1) C1 C2)
    (hb : TmEqOk S Φ Γ b1 b2 (C1.tsubst1 .base))
    (hl : TmEqOk S Φ.dshift Γ.dshift l1 l2 (C1.dshift.tsubst1 (.loop (.var 0))))
    (hl0 : TmEqOk S Φ Γ (l1.dsubst1 .zero) b1 (C1.tsubst1 .base))
    (hl1 : TmEqOk S Φ Γ (l1.dsubst1 .one) b1 (C1.tsubst1 .base)) :
    TmEqOk S Φ Γ (l2.dsubst1 .zero) b2 (C2.tsubst1 .base) ∧
    TmEqOk S Φ Γ (l2.dsubst1 .one) b2 (C2.tsubst1 .base) := by
  have hCb : TyEqOk S Φ Γ (C1.tsubst1 .base) (C2.tsubst1 .base) :=
    tyEqOk_tsubst1 tyOk_s1 hC termOk_base
  have h0l : TmEqOk S Φ Γ (l1.dsubst1 .zero) (l2.dsubst1 .zero) (C1.tsubst1 .base) := by
    have h0 : TmEqOk S Φ Γ (l1.dsubst1 .zero) (l2.dsubst1 .zero) (C1.tsubst1 (.loop .zero)) := by
      rw [← ty_dshift_tsubst1_loop_dsubst1]
      exact tmEqOk_dsubst1_dshift .zero hl
    intro k ρ σ1 σ2 hΦ hΓ l R hR
    exact tmEqOk_conv h0 (tyEqOk_tsubst1 tyOk_s1 (tyEqOk_refl_left hC) tmEqOk_loop_zero) hΦ hΓ hR
  have h1l : TmEqOk S Φ Γ (l1.dsubst1 .one) (l2.dsubst1 .one) (C1.tsubst1 .base) := by
    have h1 : TmEqOk S Φ Γ (l1.dsubst1 .one) (l2.dsubst1 .one) (C1.tsubst1 (.loop .one)) := by
      rw [← ty_dshift_tsubst1_loop_dsubst1]
      exact tmEqOk_dsubst1_dshift .one hl
    intro k ρ σ1 σ2 hΦ hΓ l R hR
    exact tmEqOk_conv h1 (tyEqOk_tsubst1 tyOk_s1 (tyEqOk_refl_left hC) tmEqOk_loop_one) hΦ hΓ hR
  exact ⟨tmEqOk_conv (tmEqOk_trans (tmEqOk_sym h0l) (tmEqOk_trans hl0 hb)) hCb,
         tmEqOk_conv (tmEqOk_trans (tmEqOk_sym h1l) (tmEqOk_trans hl1 hb)) hCb⟩

private theorem s1Rec_com_step_left {S : Sig} {k l : Nat}
    {C : Ty k 1} {b : Tm k 0} {l_tm : Tm (k + 1) 0}
    {r r' : Dim k} {φ : Cof k} {t : Tm (k + 1) 0} {a rhs : Tm k 0}
    {RC_line : CubPer (k + 1)}
    (hC_line : SemTyAt S l (C.dshift.tsubst1 (fhcomFill .s1 r φ t a))
      (C.dshift.tsubst1 (fhcomFill .s1 r φ t a)) RC_line)
    (hRed : RC_line.rel (DSub.single r') (s1RecFhcomReduct C b l_tm r r' φ t a) rhs)
    (hCap : RC_line.rel (DSub.single r) (.s1Rec C b l_tm a) (.s1Rec C b l_tm a))
    (hTube : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ →
      RC_line.rel (DSub.lift τ)
        ((Tm.s1Rec C.dshift b.dshift (l_tm.dsubst DSub.wk1) t).dsubst (DSub.lift τ))
        ((Tm.s1Rec C.dshift b.dshift (l_tm.dsubst DSub.wk1) t).dsubst (DSub.lift τ)))
    (hCompat : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ →
      RC_line.rel (DSub.comp τ (DSub.single r))
        (((Tm.s1Rec C.dshift b.dshift (l_tm.dsubst DSub.wk1) t).dsubst1 r).dsubst τ)
        ((Tm.s1Rec C b l_tm a).dsubst τ)) :
    RC_line.rel (DSub.single r') (.s1Rec C b l_tm (.com .s1 r r' φ t a)) rhs := by
  have hRv := semTyAt_valid hC_line
  refine hRv.coh_exp_left hRed fun {m} τ => ?_
  by_cases hrrτ : r.subst τ = r'.subst τ
  · refine ⟨(Tm.s1Rec C b l_tm a).dsubst τ,
      steps_s1Rec (Steps.single (.com_refl _ _ _ _ _ _ hrrτ)), ?_⟩
    have hSub : DSub.comp τ (DSub.single r') = DSub.comp τ (DSub.single r) :=
      (dsub_comp_single_eq τ hrrτ).symm
    have hCapτ : RC_line.rel (DSub.comp τ (DSub.single r'))
        ((Tm.s1Rec C b l_tm a).dsubst τ) ((Tm.s1Rec C b l_tm a).dsubst τ) := by
      rw [hSub]; exact hRv.res τ hCap
    have hComRefl := com_refl_eq hRv (A := (C.dshift.tsubst1 (fhcomFill .s1 r φ t a)).dsubst (DSub.lift τ))
      (φ := φ.dsubst τ)
      (t := (Tm.s1Rec C.dshift b.dshift (l_tm.dsubst DSub.wk1) t).dsubst (DSub.lift τ))
      (ψ := DSub.comp τ (DSub.single r')) hrrτ hCapτ
    simpa only [s1RecFhcomReduct_dsubst, s1RecFhcomReduct, Tm.dsubst, Ty.dsubst,
      Ty.tsubst1_dsubst, Ty.dshift_dsubst, fhcomFill_dsubst, Tm.dshift_dsubst,
      dsub_lift_lift_wk1] using hRv.sym hComRefl
  · by_cases hφτ : CofSat τ φ
    · have hTubeEq : ((Tm.s1Rec C.dshift b.dshift (l_tm.dsubst DSub.wk1) t).dsubst (DSub.lift τ)).dsubst1 (r'.subst τ) =
          .s1Rec (C.dsubst τ) (b.dsubst τ) (l_tm.dsubst (DSub.lift τ)) ((t.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ)) := by
        have hSub1 : DSub.comp (DSub.single (r'.subst τ)) (DSub.comp (DSub.lift τ) DSub.shift) = τ := by
          rw [DSub.shift_lift, DSub.comp_assoc, DSub.single_shift, DSub.id_comp]
        have hSub2 : DSub.comp (DSub.lift (DSub.single (r'.subst τ))) (DSub.comp (DSub.lift (DSub.lift τ)) DSub.wk1) = DSub.lift τ := by
          rw [dsub_lift_lift_wk1_eq, DSub.lift_comp, DSub.comp_assoc, DSub.single_shift, DSub.id_comp]
        simp only [Tm.dsubst1, Tm.dsubst, Ty.dshift, Tm.dshift, Ty.dsubst_comp, Tm.dsubst_comp,
          hSub1, hSub2]
      refine ⟨((Tm.s1Rec C.dshift b.dshift (l_tm.dsubst DSub.wk1) t).dsubst (DSub.lift τ)).dsubst1 (r'.subst τ), ?_, ?_⟩
      · rw [hTubeEq]
        exact steps_s1Rec (Steps.single (.com_face _ _ _ _ _ _ hrrτ ((cofEvalId_dsubst_iff τ φ).mpr hφτ)))
      · have hTubeR' : RC_line.rel (DSub.comp τ (DSub.single r'))
            (((Tm.s1Rec C.dshift b.dshift (l_tm.dsubst DSub.wk1) t).dsubst (DSub.lift τ)).dsubst1 (r'.subst τ))
            (((Tm.s1Rec C.dshift b.dshift (l_tm.dsubst DSub.wk1) t).dsubst (DSub.lift τ)).dsubst1 (r'.subst τ)) := by
          have h0 := hRv.res (DSub.single (r'.subst τ)) (hTube τ hφτ)
          simpa only [Tm.dsubst1, dsub_single_comp_lift] using h0
        have hComFace := com_face_eq hRv (A := (C.dshift.tsubst1 (fhcomFill .s1 r φ t a)).dsubst (DSub.lift τ))
          (r := r.subst τ) (r' := r'.subst τ) (φ := φ.dsubst τ)
          (t := (Tm.s1Rec C.dshift b.dshift (l_tm.dsubst DSub.wk1) t).dsubst (DSub.lift τ))
          (b := (Tm.s1Rec C b l_tm a).dsubst τ)
          (ψ := DSub.comp τ (DSub.single r'))
          ((cofSat_dsubst DSub.id τ φ).mpr (by rwa [DSub.id_comp]))
          hTubeR'
          (fun {p} ρ hrrρ => by
            have hsatρ := cofSat_mono ρ τ φ hφτ
            have h0 := hCompat (DSub.comp ρ τ) hsatρ
            have hSub : DSub.comp ρ (DSub.comp τ (DSub.single r')) =
                DSub.comp (DSub.comp ρ τ) (DSub.single r) := by
              rw [DSub.comp_assoc]
              exact (dsub_comp_single_eq (DSub.comp ρ τ) (by simpa only [Dim.subst_comp] using hrrρ)).symm
            have hR : (((Tm.s1Rec C.dshift b.dshift (l_tm.dsubst DSub.wk1) t).dsubst (DSub.lift τ)).dsubst1 (r'.subst τ)).dsubst ρ =
                (((Tm.s1Rec C.dshift b.dshift (l_tm.dsubst DSub.wk1) t).dsubst1 r).dsubst (DSub.comp ρ τ)) := by
              rw [Tm.dsubst1_dsubst, ← hrrρ, Tm.dsubst_comp, DSub.lift_comp, Dim.subst_comp, ← Tm.dsubst1_dsubst]
            rw [hSub, Tm.dsubst_comp, hR]
            exact hRv.sym h0)
        simpa only [s1RecFhcomReduct_dsubst, s1RecFhcomReduct, Tm.dsubst, Ty.dsubst,
          Ty.tsubst1_dsubst, Ty.dshift_dsubst, fhcomFill_dsubst, Tm.dshift_dsubst,
          dsub_lift_lift_wk1] using hRv.sym hComFace
    · refine ⟨(s1RecFhcomReduct C b l_tm r r' φ t a).dsubst τ, ?_,
        hRv.res τ (hRv.refl_left hRed)⟩
      rw [s1RecFhcomReduct_dsubst]
      exact Steps.single (.s1Rec_com _ _ _ _ _ _ _ _ hrrτ ((cofEvalId_dsubst_false_iff τ φ).mpr hφτ))

private theorem tsub_dsubst_comp {p m k q n : Nat} (τ : DSub p m) (ρ : DSub m k) (σ : TSub k q n) :
    TSub.dsubst τ (TSub.dsubst ρ σ) = TSub.dsubst (DSub.comp τ ρ) σ := by
  funext x
  simp only [TSub.dsubst, Tm.dsubst_comp]

private theorem tsub_dsubst_lift_dshift {m k n : Nat} (θ : DSub m k) (σ : TSub k 0 n) :
    TSub.dsubst (DSub.lift θ) (TSub.dshift σ) = TSub.dshift (TSub.dsubst θ σ) := by
  funext x
  simp only [TSub.dsubst, TSub.dshift, Tm.dsubst_comp, DSub.shift_lift]

private theorem s1Rec_dshift_dsubst_lift {m k d n : Nat}
    (C : Ty d (n + 1)) (b : Tm d n) (l : Tm (d + 1) n)
    (ρ : DSub k d) (σ : TSub k 0 n) (τ : DSub m k) (t : Tm (k + 1) 0) :
    (Tm.s1Rec ((C.dsubst ρ).tsubst (TSub.lift σ)).dshift ((b.dsubst ρ).tsubst σ).dshift
      (((l.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ)).dsubst DSub.wk1) t).dsubst (DSub.lift τ) =
    Tm.s1Rec ((C.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst
        (TSub.lift (TSub.dsubst (DSub.comp DSub.shift τ) σ)))
      ((b.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst
        (TSub.dsubst (DSub.comp DSub.shift τ) σ))
      ((l.dsubst (DSub.lift (DSub.comp (DSub.comp DSub.shift τ) ρ))).tsubst
        (TSub.dshift (TSub.dsubst (DSub.comp DSub.shift τ) σ)))
      (t.dsubst (DSub.lift τ)) := by
  simp only [Tm.dsubst, Ty.dshift, Tm.dshift, Ty.dsubst_comp, Tm.dsubst_comp,
    Ty.tsubst_dsubst_comm, Tm.tsubst_dsubst_comm, tsub_dsubst_comp, DSub.shift_lift,
    dsub_lift_lift_wk1_eq, TSub.dsubst_lift, tsub_dsubst_lift_dshift, DSub.lift_comp, DSub.comp_assoc]

private theorem s1Rec_dshift_dsubst1 {k : Nat}
    (C : Ty k 1) (b : Tm k 0) (l : Tm (k + 1) 0) (t : Tm (k + 1) 0) (r : Dim k) :
    (Tm.s1Rec C.dshift b.dshift (l.dsubst DSub.wk1) t).dsubst1 r =
    Tm.s1Rec C b l (t.dsubst1 r) := by
  simp only [Tm.dsubst1, Tm.dsubst, Ty.dshift, Tm.dshift, Ty.dsubst_comp, Tm.dsubst_comp,
    DSub.single_shift, Ty.dsubst_id, Tm.dsubst_id, dsub_lift_single_wk1]

private theorem s1Rec_dsubst_eval {m k d n : Nat}
    (C : Ty d (n + 1)) (b : Tm d n) (l : Tm (d + 1) n)
    (ρ : DSub k d) (σ : TSub k 0 n) (τ : DSub m k) (u : Tm k 0) :
    (Tm.s1Rec ((C.dsubst ρ).tsubst (TSub.lift σ)) ((b.dsubst ρ).tsubst σ)
      ((l.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ)) u).dsubst τ =
    Tm.s1Rec ((C.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ)))
      ((b.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ))
      ((l.dsubst (DSub.lift (DSub.comp τ ρ))).tsubst (TSub.dshift (TSub.dsubst τ σ)))
      (u.dsubst τ) := by
  simp only [Tm.dsubst, Ty.tsubst_dsubst_comm, Tm.tsubst_dsubst_comm,
    Ty.dsubst_comp, Tm.dsubst_comp, TSub.dsubst_lift, tsub_dsubst_lift_dshift, DSub.lift_comp]

set_option maxHeartbeats 800000 in
private theorem s1Rec_ind_ok {S : Sig} {m : Nat} {u1 u2 : Tm m 0} (hu : S1Rel S u1 u2) :
    ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
      {C1 C2 : Ty d (n + 1)} {b1 b2 : Tm d n} {l1 l2 : Tm (d + 1) n},
      TyEqOk S Φ (.snoc Γ .s1) C1 C2 →
      TmEqOk S Φ Γ b1 b2 (C1.tsubst1 .base) →
      TmEqOk S Φ.dshift Γ.dshift l1 l2 (C1.dshift.tsubst1 (.loop (.var 0))) →
      TmEqOk S Φ Γ (l1.dsubst1 .zero) b1 (C1.tsubst1 .base) →
      TmEqOk S Φ Γ (l1.dsubst1 .one) b1 (C1.tsubst1 .base) →
      ∀ (ρ : DSub m d) (σ1 σ2 : TSub m 0 n),
        FaceSat ρ Φ → CtxRel S Γ ρ σ1 σ2 →
        ∀ {lR : Nat} {R : CubPer m},
          SemTyAt S lR (((C1.dsubst ρ).tsubst (TSub.lift σ1)).tsubst1 u1)
                       (((C2.dsubst ρ).tsubst (TSub.lift σ2)).tsubst1 u2) R →
          R.rel DSub.id
            (.s1Rec ((C1.dsubst ρ).tsubst (TSub.lift σ1)) ((b1.dsubst ρ).tsubst σ1)
              ((l1.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1)) u1)
            (.s1Rec ((C2.dsubst ρ).tsubst (TSub.lift σ2)) ((b2.dsubst ρ).tsubst σ2)
              ((l2.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)) u2) := by
  refine S1Rel.ind
    (fun {k} u1 u2 =>
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {C1 C2 : Ty d (n + 1)} {b1 b2 : Tm d n} {l1 l2 : Tm (d + 1) n},
        TyEqOk S Φ (.snoc Γ .s1) C1 C2 →
        TmEqOk S Φ Γ b1 b2 (C1.tsubst1 .base) →
        TmEqOk S Φ.dshift Γ.dshift l1 l2 (C1.dshift.tsubst1 (.loop (.var 0))) →
        TmEqOk S Φ Γ (l1.dsubst1 .zero) b1 (C1.tsubst1 .base) →
        TmEqOk S Φ Γ (l1.dsubst1 .one) b1 (C1.tsubst1 .base) →
        ∀ (ρ : DSub k d) (σ1 σ2 : TSub k 0 n),
          FaceSat ρ Φ → CtxRel S Γ ρ σ1 σ2 →
          ∀ {lR : Nat} {R : CubPer k},
            SemTyAt S lR (((C1.dsubst ρ).tsubst (TSub.lift σ1)).tsubst1 u1)
                         (((C2.dsubst ρ).tsubst (TSub.lift σ2)).tsubst1 u2) R →
            R.rel DSub.id
              (.s1Rec ((C1.dsubst ρ).tsubst (TSub.lift σ1)) ((b1.dsubst ρ).tsubst σ1)
                ((l1.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1)) u1)
              (.s1Rec ((C2.dsubst ρ).tsubst (TSub.lift σ2)) ((b2.dsubst ρ).tsubst σ2)
                ((l2.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)) u2))
    ?_ ?_ ?_ ?_ ?_ ?_ hu
  · -- base
    intro k d n Φ Γ C1 C2 b1 b2 l1 l2 hC hb _ _ _ ρ σ1 σ2 hΦ hΓ lR R hR
    obtain ⟨lC, hC'⟩ := tyEqOk_refl_left hC
    obtain ⟨R1, hR1⟩ := hC' hΦ (ctxRel_snoc_ext hΓ (semTyAt_s1 (l := 0)) S1Rel.base)
    rw [ty_tsubst_cons, ty_tsubst_cons] at hR1
    have hEq : R1 = R := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC lR) hR1)
      (semTyAt_mono (Nat.le_max_right lC lR) hR)
    subst R1
    have hR1' : SemTyAt S lC (((C1.tsubst1 .base).dsubst ρ).tsubst σ1)
        (((C1.tsubst1 .base).dsubst ρ).tsubst σ2) R := by
      simpa only [ty_eval_tsubst1, Tm.dsubst, Tm.tsubst] using hR1
    have hb' := hb hΦ hΓ hR1'
    exact (semTyAt_valid hR).coh_exp_step_both hb'
      (fun _ => Steps.single (.s1Rec_base _ _ _))
      (fun _ => Steps.single (.s1Rec_base _ _ _))
  · -- loop i
    intro k i d n Φ Γ C1 C2 b1 b2 l1 l2 hC hb hl hl0 hl1 ρ σ1 σ2 hΦ hΓ lR R hR
    have hRv := semTyAt_valid hR
    obtain ⟨hl0_2, hl1_2⟩ := tmEqOk_s1Rec_boundary_right hC hb hl hl0 hl1
    obtain ⟨lC, hC'⟩ := hC
    have hC1' := (tyEqOk_refl_left ⟨lC, hC'⟩)
    have hC2' := (tyEqOk_refl_right ⟨lC, hC'⟩)
    obtain ⟨lC1, hC1⟩ := hC1'
    obtain ⟨lC2, hC2⟩ := hC2'
    -- Evaluate `l1, l2` at `dsubExt ρ (.var i)`
    have hΦi : FaceSat (dsubExt ρ (.var i)) Φ.dshift := by
      intro φ hφ
      obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hφ
      rw [Cof.dshift, cofSat_dsubst, dsubExt_shift]
      exact hΦ ψ hψ
    have hΓi : CtxRel S Γ.dshift (dsubExt ρ (.var i)) σ1 σ2 := by
      rw [ctxRel_dshift_iff, dsubExt_shift]; exact hΓ
    obtain ⟨R1, hR1⟩ := hC1 hΦ (ctxRel_snoc_ext hΓ (semTyAt_s1 (l := 0)) (S1Rel.loop i))
    rw [ty_tsubst_cons, ty_tsubst_cons] at hR1
    have hEqR : R = R1 := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lR lC1) hR)
      (semTyAt_mono (Nat.le_max_right lR lC1) hR1)
    subst hEqR
    have hR1_loop : SemTyAt S lC1
        (((C1.dshift.tsubst1 (.loop (.var 0))).dsubst (dsubExt ρ (.var i))).tsubst σ1)
        (((C1.dshift.tsubst1 (.loop (.var 0))).dsubst (dsubExt ρ (.var i))).tsubst σ2) R := by
      have hE : ∀ (σ : TSub k 0 n),
          ((C1.dshift.tsubst1 (.loop (.var 0))).dsubst (dsubExt ρ (.var i))).tsubst σ =
          ((C1.dsubst ρ).tsubst (TSub.lift σ)).tsubst1 (.loop (.var i)) := fun σ => by
        rw [ty_eval_tsubst1, Ty.dshift, Ty.dsubst_comp, dsubExt_shift]
        simp only [Tm.dsubst, Tm.tsubst, Dim.subst, dsubExt_zero]
      rwa [hE σ1, hE σ2]
    have hli : R.rel DSub.id
        (((l1.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1)).dsubst1 (.var i))
        (((l2.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)).dsubst1 (.var i)) := by
      have h0 := hl hΦi hΓi hR1_loop
      have hL : ∀ (t : Tm (d + 1) n) (σ : TSub k 0 n),
          (t.dsubst (dsubExt ρ (.var i))).tsubst σ =
          ((t.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ)).dsubst1 (.var i) := fun t σ => by
        rw [dsubExt, ← Tm.dsubst_comp, Tm.dsubst1, Tm.tsubst_dsubst_comm, tsub_dsubst_single_dshift]
      rwa [hL l1 σ1, hL l2 σ2] at h0
    refine hRv.coh_exp hli fun {p} τ => ?_
    have hΦτ := faceSat_mono τ hΦ
    have hΓτ := ctxRel_res τ hΓ
    have hRτ : SemTyAt S lR
        (((C1.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ1))).tsubst1 (.loop (τ i)))
        (((C2.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ2))).tsubst1 (.loop (τ i)))
        (R.res τ) := by
      have h0 := semTyAt_dsubst τ hR
      rw [Ty.tsubst1_dsubst, Ty.tsubst1_dsubst] at h0
      simpa only [Tm.dsubst, Dim.subst, Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift] using h0
    cases hτi : τ i with
    | var j =>
      refine ⟨(((l1.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1)).dsubst (DSub.lift τ)).dsubst1 (.var j),
              (((l2.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)).dsubst (DSub.lift τ)).dsubst1 (.var j),
              ?_, ?_, ?_, ?_⟩
      · simp only [Tm.dsubst, Dim.subst, hτi]
        exact Steps.single (.s1Rec_loop _ _ _ j)
      · simp only [Tm.dsubst, Dim.subst, hτi]
        exact Steps.single (.s1Rec_loop _ _ _ j)
      · rw [Tm.dsubst1_dsubst, Dim.subst, hτi]
        exact hRv.res τ (hRv.refl_left hli) |> fun h0 => by
          simpa only [Tm.dsubst1_dsubst, Dim.subst, hτi] using h0
      · rw [Tm.dsubst1_dsubst, Dim.subst, hτi]
        exact hRv.res τ (hRv.refl_right hli) |> fun h0 => by
          simpa only [Tm.dsubst1_dsubst, Dim.subst, hτi] using h0
    | zero =>
      rw [hτi] at hRτ
      have hLoop0 : S1Rel S (k := p) (.loop .zero) .base :=
        S1Rel.coh_exp S1Rel.base fun _ => .mk (Steps.single .loop_zero) .refl S1Rel.base S1Rel.base
      obtain ⟨Rb1, hRb1⟩ := hC1 hΦτ (ctxRel_snoc_ext (ctxRel_refl_left hΓτ) (semTyAt_s1 (l := 0)) hLoop0)
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRb1
      have hEq1 : Rb1 = R.res τ := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC1 lR) hRb1)
        (semTyAt_mono (Nat.le_max_right lC1 lR) (semTyAt_refl_left hRτ))
      subst hEq1
      obtain ⟨Rb2, hRb2⟩ := hC2 hΦτ (ctxRel_snoc_ext (ctxRel_refl_right hΓτ) (semTyAt_s1 (l := 0)) hLoop0)
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRb2
      have hEq2 : Rb2 = R.res τ := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC2 lR) hRb2)
        (semTyAt_mono (Nat.le_max_right lC2 lR) (semTyAt_refl_right hRτ))
      subst hEq2
      have hB1 : R.rel τ (((b1.dsubst ρ).tsubst σ1).dsubst τ)
          ((((l1.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1)).dsubst1 (.var i)).dsubst τ) := by
        have h0 := hl0 hΦτ (ctxRel_refl_left hΓτ)
          (by simpa only [ty_eval_tsubst1, Tm.dsubst, Tm.tsubst] using semTyAt_refl_right hRb1)
        have hL0 : ((l1.dsubst1 .zero).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1) =
            ((((l1.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1)).dsubst1 (.var i)).dsubst τ) := by
          rw [tm_eval_dsubst1, Tm.dsubst1_dsubst, Tm.tsubst_dsubst_comm,
            Tm.dsubst_comp, DSub.lift_comp, tsub_dsubst_lift_dshift]
          simp only [Dim.subst, hτi]
        have hB0 : ((b1.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1)) =
            ((b1.dsubst ρ).tsubst σ1).dsubst τ := by
          rw [Tm.tsubst_dsubst_comm, Tm.dsubst_comp]
        rw [hL0, hB0, CubPer.res_rel_id] at h0
        exact hRv.sym h0
      have hB2 : R.rel τ (((b2.dsubst ρ).tsubst σ2).dsubst τ)
          ((((l2.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)).dsubst1 (.var i)).dsubst τ) := by
        have h0 := hl0_2 hΦτ (ctxRel_refl_right hΓτ)
          (by simpa only [ty_eval_tsubst1, Tm.dsubst, Tm.tsubst] using semTyAt_refl_right hRb2)
        have hL0 : ((l2.dsubst1 .zero).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2) =
            ((((l2.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)).dsubst1 (.var i)).dsubst τ) := by
          rw [tm_eval_dsubst1, Tm.dsubst1_dsubst, Tm.tsubst_dsubst_comm,
            Tm.dsubst_comp, DSub.lift_comp, tsub_dsubst_lift_dshift]
          simp only [Dim.subst, hτi]
        have hB0 : ((b2.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2)) =
            ((b2.dsubst ρ).tsubst σ2).dsubst τ := by
          rw [Tm.tsubst_dsubst_comm, Tm.dsubst_comp]
        rw [hL0, hB0, CubPer.res_rel_id] at h0
        exact hRv.sym h0
      refine ⟨((b1.dsubst ρ).tsubst σ1).dsubst τ, ((b2.dsubst ρ).tsubst σ2).dsubst τ, ?_, ?_, hB1, hB2⟩
      · simp only [Tm.dsubst, Dim.subst, hτi]
        exact (steps_s1Rec (Steps.single .loop_zero)).trans (Steps.single (.s1Rec_base _ _ _))
      · simp only [Tm.dsubst, Dim.subst, hτi]
        exact (steps_s1Rec (Steps.single .loop_zero)).trans (Steps.single (.s1Rec_base _ _ _))
    | one =>
      rw [hτi] at hRτ
      have hLoop1 : S1Rel S (k := p) (.loop .one) .base :=
        S1Rel.coh_exp S1Rel.base fun _ => .mk (Steps.single .loop_one) .refl S1Rel.base S1Rel.base
      obtain ⟨Rb1, hRb1⟩ := hC1 hΦτ (ctxRel_snoc_ext (ctxRel_refl_left hΓτ) (semTyAt_s1 (l := 0)) hLoop1)
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRb1
      have hEq1 : Rb1 = R.res τ := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC1 lR) hRb1)
        (semTyAt_mono (Nat.le_max_right lC1 lR) (semTyAt_refl_left hRτ))
      subst hEq1
      obtain ⟨Rb2, hRb2⟩ := hC2 hΦτ (ctxRel_snoc_ext (ctxRel_refl_right hΓτ) (semTyAt_s1 (l := 0)) hLoop1)
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRb2
      have hEq2 : Rb2 = R.res τ := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC2 lR) hRb2)
        (semTyAt_mono (Nat.le_max_right lC2 lR) (semTyAt_refl_right hRτ))
      subst hEq2
      have hB1 : R.rel τ (((b1.dsubst ρ).tsubst σ1).dsubst τ)
          ((((l1.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1)).dsubst1 (.var i)).dsubst τ) := by
        have h0 := hl1 hΦτ (ctxRel_refl_left hΓτ)
          (by simpa only [ty_eval_tsubst1, Tm.dsubst, Tm.tsubst] using semTyAt_refl_right hRb1)
        have hL0 : ((l1.dsubst1 .one).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1) =
            ((((l1.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1)).dsubst1 (.var i)).dsubst τ) := by
          rw [tm_eval_dsubst1, Tm.dsubst1_dsubst, Tm.tsubst_dsubst_comm,
            Tm.dsubst_comp, DSub.lift_comp, tsub_dsubst_lift_dshift]
          simp only [Dim.subst, hτi]
        have hB0 : ((b1.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1)) =
            ((b1.dsubst ρ).tsubst σ1).dsubst τ := by
          rw [Tm.tsubst_dsubst_comm, Tm.dsubst_comp]
        rw [hL0, hB0, CubPer.res_rel_id] at h0
        exact hRv.sym h0
      have hB2 : R.rel τ (((b2.dsubst ρ).tsubst σ2).dsubst τ)
          ((((l2.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)).dsubst1 (.var i)).dsubst τ) := by
        have h0 := hl1_2 hΦτ (ctxRel_refl_right hΓτ)
          (by simpa only [ty_eval_tsubst1, Tm.dsubst, Tm.tsubst] using semTyAt_refl_right hRb2)
        have hL0 : ((l2.dsubst1 .one).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2) =
            ((((l2.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)).dsubst1 (.var i)).dsubst τ) := by
          rw [tm_eval_dsubst1, Tm.dsubst1_dsubst, Tm.tsubst_dsubst_comm,
            Tm.dsubst_comp, DSub.lift_comp, tsub_dsubst_lift_dshift]
          simp only [Dim.subst, hτi]
        have hB0 : ((b2.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2)) =
            ((b2.dsubst ρ).tsubst σ2).dsubst τ := by
          rw [Tm.tsubst_dsubst_comm, Tm.dsubst_comp]
        rw [hL0, hB0, CubPer.res_rel_id] at h0
        exact hRv.sym h0
      refine ⟨((b1.dsubst ρ).tsubst σ1).dsubst τ, ((b2.dsubst ρ).tsubst σ2).dsubst τ, ?_, ?_, hB1, hB2⟩
      · simp only [Tm.dsubst, Dim.subst, hτi]
        exact (steps_s1Rec (Steps.single .loop_one)).trans (Steps.single (.s1Rec_base _ _ _))
      · simp only [Tm.dsubst, Dim.subst, hτi]
        exact (steps_s1Rec (Steps.single .loop_one)).trans (Steps.single (.s1Rec_base _ _ _))
  · -- com
    intro k r r' φ1 φ2 t1 t2 a1 a2 hne hφ1 hφ iht ha iha ihbd1 ihbd2
      d n Φ Γ C1 C2 b1 b2 l1 l2 hC hb hl hl0 hl1 ρ σ1 σ2 hΦ hΓ lR R hR
    obtain ⟨hl0_2, hl1_2⟩ := tmEqOk_s1Rec_boundary_right hC hb hl hl0 hl1
    let C1' : Ty k 1 := (C1.dsubst ρ).tsubst (TSub.lift σ1)
    let C2' : Ty k 1 := (C2.dsubst ρ).tsubst (TSub.lift σ2)
    let b1' : Tm k 0 := (b1.dsubst ρ).tsubst σ1
    let b2' : Tm k 0 := (b2.dsubst ρ).tsubst σ2
    let l1' : Tm (k + 1) 0 := (l1.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1)
    let l2' : Tm (k + 1) 0 := (l2.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)
    let fill1 : Tm (k + 1) 0 := fhcomFill .s1 r φ1 t1 a1
    let fill2 : Tm (k + 1) 0 := fhcomFill .s1 r φ2 t2 a2
    have hFill : S1Rel S fill1 fill2 :=
      s1_fhcomFill_ok hφ (fun τ s hτ => (iht τ s hτ).1) ha (fun τ hτ => (ihbd1 τ hτ).1)
    have hComRel : S1Rel S (.com .s1 r r' φ1 t1 a1) (.com .s1 r r' φ2 t2 a2) :=
      S1Rel.com hne hφ1 hφ (fun τ s hτ => (iht τ s hτ).1) ha
        (fun τ hτ => (ihbd1 τ hτ).1) (fun τ hτ => (ihbd2 τ hτ).1)
    have hC1_ok := tyEqOk_refl_left hC
    have hC2_ok := tyEqOk_refl_right hC
    obtain ⟨lC, hC'⟩ := hC
    obtain ⟨lC1, hC1⟩ := hC1_ok
    obtain ⟨lC2, hC2⟩ := hC2_ok
    have hΦsh := faceSat_mono DSub.shift hΦ
    have hΓsh := ctxRel_res DSub.shift hΓ
    obtain ⟨RC_line, hC_line⟩ := hC' hΦsh (ctxRel_snoc_ext hΓsh (semTyAt_s1 (l := 0)) hFill)
    have hLineEq : ∀ (C : Ty d (n + 1)) (σ : TSub k 0 n) (u : Tm (k + 1) 0),
        (C.dsubst (DSub.comp DSub.shift ρ)).tsubst (tsubCons u (TSub.dsubst DSub.shift σ)) =
        ((C.dsubst ρ).tsubst (TSub.lift σ)).dshift.tsubst1 u := fun C σ u => by
      rw [ty_tsubst_cons, Ty.dshift, Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift]
    rw [hLineEq C1 σ1 fill1, hLineEq C2 σ2 fill2] at hC_line
    have hRCv := semTyAt_valid hC_line
    -- Show `RC_line.res (DSub.single r') = R`
    have hRC_r' : RC_line.res (DSub.single r') = R := by
      have h0 := semTyAt_dsubst (DSub.single r') hC_line
      simp only [Ty.tsubst1_dsubst, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id] at h0
      obtain ⟨Rt, hRt⟩ := hC1 hΦ (ctxRel_snoc_ext (ctxRel_refl_left hΓ) (semTyAt_s1 (l := 0))
        (s1_fhcomFill_at_r' hComRel.refl_left))
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRt
      have h1 : RC_line.res (DSub.single r') = Rt :=
        semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC lC1) h0)
          (semTyAt_mono (Nat.le_max_right lC lC1) hRt)
      have h2 : Rt = R :=
        semTyAt_unique_mid (semTyAt_mono (Nat.le_max_left lC1 lR) hRt)
          (semTyAt_mono (Nat.le_max_right lC1 lR) hR)
      exact h1.trans h2
    -- Tube relation for `(tube1, tube2)`
    have hTube12 : ∀ {p : Nat} (τ : DSub p k), CofSat τ φ1 →
        RC_line.rel (DSub.lift τ)
          ((Tm.s1Rec C1'.dshift b1'.dshift (l1'.dsubst DSub.wk1) t1).dsubst (DSub.lift τ))
          ((Tm.s1Rec C2'.dshift b2'.dshift (l2'.dsubst DSub.wk1) t2).dsubst (DSub.lift τ)) := by
      intro p τ hτ
      have hSh : CofSat (DSub.comp DSub.shift τ) φ1 := cofSat_mono DSub.shift τ φ1 hτ
      have hθ := (iht (DSub.comp DSub.shift τ) (.var 0) hSh)
      rw [dsubExt_shift_var0] at hθ
      have hLineτ : SemTyAt S lC
          ((C1'.dshift.dsubst (DSub.lift τ)).tsubst1 (fill1.dsubst (DSub.lift τ)))
          ((C2'.dshift.dsubst (DSub.lift τ)).tsubst1 (fill2.dsubst (DSub.lift τ)))
          (RC_line.res (DSub.lift τ)) := by
        have h0 := semTyAt_dsubst (DSub.lift τ) hC_line
        simpa only [Ty.tsubst1_dsubst] using h0
      have hFill1_t1 : S1Rel S (fill1.dsubst (DSub.lift τ)) (t1.dsubst (DSub.lift τ)) :=
        s1_fhcomFill_face τ hτ hθ.1.refl_left (fun σ hσ => (ihbd1 σ hσ).1)
      have hFill2_t2 : S1Rel S (fill2.dsubst (DSub.lift τ)) (t2.dsubst (DSub.lift τ)) :=
        s1_fhcomFill_face τ ((hφ τ).mp hτ) hθ.1.refl_right
          (fun σ hσ => (ihbd2 σ ((hφ σ).mpr hσ)).1)
      have hΦt := faceSat_mono (DSub.comp DSub.shift τ) hΦ
      have hΓt := ctxRel_res (DSub.comp DSub.shift τ) hΓ
      have hC_eq : ∀ (C : Ty d (n + 1)) (σ : TSub k 0 n),
          ((C.dsubst ρ).tsubst (TSub.lift σ)).dshift.dsubst (DSub.lift τ) =
          (C.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst
            (TSub.lift (TSub.dsubst (DSub.comp DSub.shift τ) σ)) := fun C σ => by
        rw [Ty.dshift, Ty.tsubst_dsubst_comm, Ty.tsubst_dsubst_comm, Ty.dsubst_comp, Ty.dsubst_comp,
          tsub_dsubst_comp, DSub.shift_lift, TSub.dsubst_lift]
      obtain ⟨Rt1, hRt1⟩ := hC1 hΦt (ctxRel_snoc_ext (ctxRel_refl_left hΓt) (semTyAt_s1 (l := 0)) hFill1_t1)
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRt1
      rw [hC_eq C1 σ1, hC_eq C2 σ2] at hLineτ
      have hEqRt1 : Rt1 = RC_line.res (DSub.lift τ) :=
        semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC1 lC) hRt1)
          (semTyAt_mono (Nat.le_max_right lC1 lC) hLineτ)
      subst hEqRt1
      obtain ⟨Rt2, hRt2⟩ := hC2 hΦt (ctxRel_snoc_ext (ctxRel_refl_right hΓt) (semTyAt_s1 (l := 0)) hFill2_t2)
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRt2
      have hEqRt2 : Rt2 = RC_line.res (DSub.lift τ) :=
        semTyAt_unique_mid (semTyAt_mono (Nat.le_max_left lC2 lC) (semTyAt_sym hRt2))
          (semTyAt_mono (Nat.le_max_right lC2 lC) (semTyAt_sym hLineτ))
      subst hEqRt2
      have hT12Ty : SemTyAt S (max (max lC1 lC) lC2)
          (((C1.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst
            (TSub.lift (TSub.dsubst (DSub.comp DSub.shift τ) σ1))).tsubst1 (t1.dsubst (DSub.lift τ)))
          (((C2.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst
            (TSub.lift (TSub.dsubst (DSub.comp DSub.shift τ) σ2))).tsubst1 (t2.dsubst (DSub.lift τ)))
          (RC_line.res (DSub.lift τ)) :=
        semTyAt_trans
          (semTyAt_mono (Nat.le_trans (Nat.le_max_left lC1 lC) (Nat.le_max_left _ lC2)) (semTyAt_sym hRt1))
          (semTyAt_trans
            (semTyAt_mono (Nat.le_trans (Nat.le_max_right lC1 lC) (Nat.le_max_left _ lC2)) hLineτ)
            (semTyAt_mono (Nat.le_max_right _ lC2) hRt2))
      have hCall := hθ.2 ⟨lC, hC'⟩ hb hl hl0 hl1
        (DSub.comp (DSub.comp DSub.shift τ) ρ)
        (TSub.dsubst (DSub.comp DSub.shift τ) σ1)
        (TSub.dsubst (DSub.comp DSub.shift τ) σ2)
        hΦt hΓt hT12Ty
      rw [CubPer.res_rel_id] at hCall
      simpa only [C1', C2', b1', b2', l1', l2', s1Rec_dshift_dsubst_lift] using hCall
    -- Cap relation for `(cap1, cap2)`
    have hCap12 : RC_line.rel (DSub.single r) (.s1Rec C1' b1' l1' a1) (.s1Rec C2' b2' l2' a2) := by
      have hLine_r : SemTyAt S lC (C1'.tsubst1 (fill1.dsubst1 r)) (C2'.tsubst1 (fill2.dsubst1 r))
          (RC_line.res (DSub.single r)) := by
        have h0 := semTyAt_dsubst (DSub.single r) hC_line
        simpa only [Ty.tsubst1_dsubst, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id] using h0
      obtain ⟨Ra1, hRa1⟩ := hC1 hΦ (ctxRel_snoc_ext (ctxRel_refl_left hΓ) (semTyAt_s1 (l := 0)) (s1_fhcomFill_at_r ha.refl_left))
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRa1
      have hEq1 : Ra1 = RC_line.res (DSub.single r) :=
        semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC1 lC) hRa1)
          (semTyAt_mono (Nat.le_max_right lC1 lC) hLine_r)
      subst hEq1
      obtain ⟨Ra2, hRa2⟩ := hC2 hΦ (ctxRel_snoc_ext (ctxRel_refl_right hΓ) (semTyAt_s1 (l := 0)) (s1_fhcomFill_at_r ha.refl_right))
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRa2
      have hEq2 : Ra2 = RC_line.res (DSub.single r) :=
        semTyAt_unique_mid (semTyAt_mono (Nat.le_max_left lC2 lC) (semTyAt_sym hRa2))
          (semTyAt_mono (Nat.le_max_right lC2 lC) (semTyAt_sym hLine_r))
      subst hEq2
      have hCa : SemTyAt S (max (max lC1 lC) lC2) (C1'.tsubst1 a1) (C2'.tsubst1 a2)
          (RC_line.res (DSub.single r)) :=
        semTyAt_trans
          (semTyAt_mono (Nat.le_trans (Nat.le_max_left lC1 lC) (Nat.le_max_left _ lC2)) (semTyAt_sym hRa1))
          (semTyAt_trans
            (semTyAt_mono (Nat.le_trans (Nat.le_max_right lC1 lC) (Nat.le_max_left _ lC2)) hLine_r)
            (semTyAt_mono (Nat.le_max_right _ lC2) hRa2))
      have hCall := iha ⟨lC, hC'⟩ hb hl hl0 hl1 ρ σ1 σ2 hΦ hΓ hCa
      simpa only [CubPer.res_rel_id] using hCall
    -- Compatibility on left & right
    have hCompat1 : ∀ {p : Nat} (τ : DSub p k), CofSat τ φ1 →
        RC_line.rel (DSub.comp τ (DSub.single r))
          (((Tm.s1Rec C1'.dshift b1'.dshift (l1'.dsubst DSub.wk1) t1).dsubst1 r).dsubst τ)
          ((Tm.s1Rec C1' b1' l1' a1).dsubst τ) := by
      intro p τ hτ
      have hLine_rτ : SemTyAt S lC
          ((C1'.dsubst τ).tsubst1 ((fill1.dsubst1 r).dsubst τ))
          ((C1'.dsubst τ).tsubst1 ((fill1.dsubst1 r).dsubst τ))
          (RC_line.res (DSub.comp τ (DSub.single r))) := by
        have h0 := semTyAt_dsubst (DSub.comp τ (DSub.single r)) (semTyAt_refl_left hC_line)
        simpa only [Ty.tsubst1_dsubst, Ty.dshift, Ty.dsubst_comp, ← DSub.comp_assoc,
          DSub.single_shift, DSub.comp_id, Tm.dsubst1, Tm.dsubst_comp] using h0
      have hC1_eq : C1'.dsubst τ = (C1.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ1)) := by
        simp only [C1', Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift]
      rw [hC1_eq] at hLine_rτ
      have hΦτ := faceSat_mono τ hΦ
      have hΓ1τ := ctxRel_refl_left (ctxRel_res τ hΓ)
      have hFillR1 : S1Rel S ((fill1.dsubst1 r).dsubst τ) (a1.dsubst τ) :=
        (s1_fhcomFill_at_r ha.refl_left).res τ
      obtain ⟨Ra1, hRa1⟩ := hC1 hΦτ (ctxRel_snoc_ext hΓ1τ (semTyAt_s1 (l := 0)) hFillR1)
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRa1
      have hEq1 : Ra1 = RC_line.res (DSub.comp τ (DSub.single r)) :=
        semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC1 lC) hRa1)
          (semTyAt_mono (Nat.le_max_right lC1 lC) hLine_rτ)
      subst hEq1
      obtain ⟨Rta1, hRta1⟩ := hC1 hΦτ (ctxRel_snoc_ext hΓ1τ (semTyAt_s1 (l := 0)) (ihbd1 τ hτ).1)
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRta1
      have hEq2 : Rta1 = RC_line.res (DSub.comp τ (DSub.single r)) :=
        semTyAt_unique_right hRta1 (semTyAt_refl_right hRa1)
      subst hEq2
      have hCall := (ihbd1 τ hτ).2 (tyEqOk_refl_left ⟨lC, hC'⟩) (tmEqOk_refl_left hb)
        (tmEqOk_refl_left hl) hl0 hl1 (DSub.comp τ ρ) (TSub.dsubst τ σ1) (TSub.dsubst τ σ1)
        hΦτ hΓ1τ hRta1
      rw [CubPer.res_rel_id] at hCall
      simpa only [s1Rec_dshift_dsubst1, C1', b1', l1', s1Rec_dsubst_eval] using hCall
    have hCompat2 : ∀ {p : Nat} (τ : DSub p k), CofSat τ φ2 →
        RC_line.rel (DSub.comp τ (DSub.single r))
          (((Tm.s1Rec C2'.dshift b2'.dshift (l2'.dsubst DSub.wk1) t2).dsubst1 r).dsubst τ)
          ((Tm.s1Rec C2' b2' l2' a2).dsubst τ) := by
      intro p τ hτ2
      have hτ := (hφ τ).mpr hτ2
      have hLine_rτ : SemTyAt S lC
          ((C2'.dsubst τ).tsubst1 ((fill2.dsubst1 r).dsubst τ))
          ((C2'.dsubst τ).tsubst1 ((fill2.dsubst1 r).dsubst τ))
          (RC_line.res (DSub.comp τ (DSub.single r))) := by
        have h0 := semTyAt_dsubst (DSub.comp τ (DSub.single r)) (semTyAt_refl_right hC_line)
        simpa only [Ty.tsubst1_dsubst, Ty.dshift, Ty.dsubst_comp, ← DSub.comp_assoc,
          DSub.single_shift, DSub.comp_id, Tm.dsubst1, Tm.dsubst_comp] using h0
      have hC2_eq : C2'.dsubst τ = (C2.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ2)) := by
        simp only [C2', Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift]
      rw [hC2_eq] at hLine_rτ
      have hΦτ := faceSat_mono τ hΦ
      have hΓ2τ := ctxRel_refl_right (ctxRel_res τ hΓ)
      have hFillR2 : S1Rel S ((fill2.dsubst1 r).dsubst τ) (a2.dsubst τ) :=
        (s1_fhcomFill_at_r ha.refl_right).res τ
      obtain ⟨Ra2, hRa2⟩ := hC2 hΦτ (ctxRel_snoc_ext hΓ2τ (semTyAt_s1 (l := 0)) hFillR2)
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRa2
      have hEq1 : Ra2 = RC_line.res (DSub.comp τ (DSub.single r)) :=
        semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC2 lC) hRa2)
          (semTyAt_mono (Nat.le_max_right lC2 lC) hLine_rτ)
      subst hEq1
      obtain ⟨Rta2, hRta2⟩ := hC2 hΦτ (ctxRel_snoc_ext hΓ2τ (semTyAt_s1 (l := 0)) (ihbd2 τ hτ).1)
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRta2
      have hEq2 : Rta2 = RC_line.res (DSub.comp τ (DSub.single r)) :=
        semTyAt_unique_right hRta2 (semTyAt_refl_right hRa2)
      subst hEq2
      have hCb : TyEqOk S Φ Γ (C1.tsubst1 .base) (C2.tsubst1 .base) :=
        tyEqOk_tsubst1 tyOk_s1 ⟨lC, hC'⟩ termOk_base
      have hCl : TyEqOk S Φ.dshift Γ.dshift (C1.dshift.tsubst1 (.loop (.var 0)))
          (C2.dshift.tsubst1 (.loop (.var 0))) := by
        refine ⟨lC, fun {q θ τ1 τ2} hΦq hΓq => ?_⟩
        have hΦ0 : FaceSat (DSub.comp θ DSub.shift) Φ := fun ψ hψ => by
          have := hΦq ψ.dshift (List.mem_map.mpr ⟨ψ, hψ, rfl⟩)
          rwa [Cof.dshift, cofSat_dsubst] at this
        have hΓ0 : CtxRel S Γ (DSub.comp θ DSub.shift) τ1 τ2 := (ctxRel_dshift_iff.mp hΓq)
        have hLoopθ : S1Rel S (.loop (θ 0)) (.loop (θ 0)) := by
          cases hθ0 : θ 0 with
          | zero => exact S1Rel.coh_exp S1Rel.base fun _ => .mk (Steps.single .loop_zero) (Steps.single .loop_zero) S1Rel.base S1Rel.base
          | one => exact S1Rel.coh_exp S1Rel.base fun _ => .mk (Steps.single .loop_one) (Steps.single .loop_one) S1Rel.base S1Rel.base
          | var j => exact S1Rel.loop j
        obtain ⟨Rl, hRl⟩ := hC' hΦ0 (ctxRel_snoc_ext hΓ0 (semTyAt_s1 (l := 0)) hLoopθ)
        rw [ty_tsubst_cons, ty_tsubst_cons] at hRl
        refine ⟨Rl, ?_⟩
        have hE : ∀ (C : Ty d (n + 1)) (τ : TSub q 0 n),
            ((C.dshift.tsubst1 (.loop (.var 0))).dsubst θ).tsubst τ =
            ((C.dsubst (DSub.comp θ DSub.shift)).tsubst (TSub.lift τ)).tsubst1 (.loop (θ 0)) := fun C τ => by
          rw [ty_eval_tsubst1, Ty.dshift, Ty.dsubst_comp]
          simp only [Tm.dsubst, Tm.tsubst, Dim.subst]
        rwa [hE C1 τ1, hE C2 τ2]
      have hCall := (ihbd2 τ hτ).2 (tyEqOk_refl_right ⟨lC, hC'⟩)
        (tmEqOk_conv (tmEqOk_refl_right hb) hCb)
        (tmEqOk_conv (tmEqOk_refl_right hl) hCl)
        hl0_2 hl1_2 (DSub.comp τ ρ) (TSub.dsubst τ σ2) (TSub.dsubst τ σ2)
        hΦτ hΓ2τ hRta2
      rw [CubPer.res_rel_id] at hCall
      simpa only [s1Rec_dshift_dsubst1, C2', b2', l2', s1Rec_dsubst_eval] using hCall
    have hRed12 : RC_line.rel (DSub.single r')
        (s1RecFhcomReduct C1' b1' l1' r r' φ1 t1 a1)
        (s1RecFhcomReduct C2' b2' l2' r r' φ2 t2 a2) :=
      KanTy.com hC_line (semTyAt_kanTy lC hC_line) r r' φ1 φ2 _ _ _ _ hφ hTube12 hCap12 hCompat1
    have hLeft := s1Rec_com_step_left (semTyAt_refl_left hC_line) hRed12
      (hRCv.refl_left hCap12)
      (fun τ hτ => hRCv.refl_left (hTube12 τ hτ))
      hCompat1
    have hRight := s1Rec_com_step_left (semTyAt_refl_right hC_line) (hRCv.sym hLeft)
      (hRCv.refl_right hCap12)
      (fun τ hτ2 => hRCv.refl_right (hTube12 τ ((hφ τ).mpr hτ2)))
      hCompat2
    have hFinal : (RC_line.res (DSub.single r')).rel DSub.id
        (.s1Rec C1' b1' l1' (.com .s1 r r' φ1 t1 a1))
        (.s1Rec C2' b2' l2' (.com .s1 r r' φ2 t2 a2)) := by
      simpa only [CubPer.res_rel_id] using hRCv.sym hRight
    rwa [hRC_r'] at hFinal
  · -- coh_exp
    intro k v1 v2 v1' v2' hv' ih' hexp
      d n Φ Γ C1 C2 b1 b2 l1 l2 hC hb hl hl0 hl1 ρ σ1 σ2 hΦ hΓ lR R hR
    have hRv := semTyAt_valid hR
    obtain ⟨hl0_2, hl1_2⟩ := tmEqOk_s1Rec_boundary_right hC hb hl hl0 hl1
    have hv1_eq : S1Rel S v1 v1' :=
      S1Rel.coh_exp hv'.refl_left fun τ => by
        obtain ⟨w1, _, hs1, _, hw1, _, _, _⟩ := hexp τ
        exact .mk hs1 .refl hw1 (hv'.refl_left.res τ)
    have hv2_eq : S1Rel S v2 v2' :=
      S1Rel.coh_exp hv'.refl_right fun τ => by
        obtain ⟨_, w2, _, hs2, _, _, hw2, _⟩ := hexp τ
        exact .mk hs2 .refl hw2 (hv'.refl_right.res τ)
    obtain ⟨lC, hC'⟩ := hC
    obtain ⟨lC1, hC1⟩ := tyEqOk_refl_left ⟨lC, hC'⟩
    obtain ⟨lC2, hC2⟩ := tyEqOk_refl_right ⟨lC, hC'⟩
    obtain ⟨R1, hR1⟩ := hC1 hΦ (ctxRel_snoc_ext (ctxRel_refl_left hΓ) (semTyAt_s1 (l := 0)) hv1_eq)
    rw [ty_tsubst_cons, ty_tsubst_cons] at hR1
    have hEq1 : R1 = R := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC1 lR) hR1)
      (semTyAt_mono (Nat.le_max_right lC1 lR) (semTyAt_refl_left hR))
    subst R1
    obtain ⟨R2, hR2⟩ := hC2 hΦ (ctxRel_snoc_ext (ctxRel_refl_right hΓ) (semTyAt_s1 (l := 0)) hv2_eq)
    rw [ty_tsubst_cons, ty_tsubst_cons] at hR2
    have hEq2 : R2 = R := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC2 lR) hR2)
      (semTyAt_mono (Nat.le_max_right lC2 lR) (semTyAt_refl_right hR))
    subst R2
    have hRv' : SemTyAt S (max (max lC1 lR) lC2)
        (((C1.dsubst ρ).tsubst (TSub.lift σ1)).tsubst1 v1')
        (((C2.dsubst ρ).tsubst (TSub.lift σ2)).tsubst1 v2') R :=
      semTyAt_trans
        (semTyAt_mono (Nat.le_trans (Nat.le_max_left lC1 lR) (Nat.le_max_left _ lC2)) (semTyAt_sym hR1))
        (semTyAt_trans
          (semTyAt_mono (Nat.le_trans (Nat.le_max_right lC1 lR) (Nat.le_max_left _ lC2)) hR)
          (semTyAt_mono (Nat.le_max_right _ lC2) hR2))
    have hBase := ih' ⟨lC, hC'⟩ hb hl hl0 hl1 ρ σ1 σ2 hΦ hΓ hRv'
    have hCb : TyEqOk S Φ Γ (C1.tsubst1 .base) (C2.tsubst1 .base) :=
      tyEqOk_tsubst1 tyOk_s1 ⟨lC, hC'⟩ termOk_base
    have hCl : TyEqOk S Φ.dshift Γ.dshift (C1.dshift.tsubst1 (.loop (.var 0)))
        (C2.dshift.tsubst1 (.loop (.var 0))) := by
      refine ⟨lC, fun {q θ τ1 τ2} hΦq hΓq => ?_⟩
      have hΦ0 : FaceSat (DSub.comp θ DSub.shift) Φ := fun ψ hψ => by
        have := hΦq ψ.dshift (List.mem_map.mpr ⟨ψ, hψ, rfl⟩)
        rwa [Cof.dshift, cofSat_dsubst] at this
      have hΓ0 : CtxRel S Γ (DSub.comp θ DSub.shift) τ1 τ2 := ctxRel_dshift_iff.mp hΓq
      have hLoopθ : S1Rel S (.loop (θ 0)) (.loop (θ 0)) := by
        cases hθ0 : θ 0 with
        | zero => exact S1Rel.coh_exp S1Rel.base fun _ => .mk (Steps.single .loop_zero) (Steps.single .loop_zero) S1Rel.base S1Rel.base
        | one => exact S1Rel.coh_exp S1Rel.base fun _ => .mk (Steps.single .loop_one) (Steps.single .loop_one) S1Rel.base S1Rel.base
        | var j => exact S1Rel.loop j
      obtain ⟨Rl, hRl⟩ := hC' hΦ0 (ctxRel_snoc_ext hΓ0 (semTyAt_s1 (l := 0)) hLoopθ)
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRl
      refine ⟨Rl, ?_⟩
      have hE : ∀ (C : Ty d (n + 1)) (τ : TSub q 0 n),
          ((C.dshift.tsubst1 (.loop (.var 0))).dsubst θ).tsubst τ =
          ((C.dsubst (DSub.comp θ DSub.shift)).tsubst (TSub.lift τ)).tsubst1 (.loop (θ 0)) := fun C τ => by
        rw [ty_eval_tsubst1, Ty.dshift, Ty.dsubst_comp]
        simp only [Tm.dsubst, Tm.tsubst, Dim.subst]
      rwa [hE C1 τ1, hE C2 τ2]
    refine hRv.coh_exp hBase fun {p} τ => ?_
    obtain ⟨w1, w2, hs1, hs2, hw1, ihw1, hw2, ihw2⟩ := hexp τ
    have hΦτ := faceSat_mono τ hΦ
    have hΓτ := ctxRel_res τ hΓ
    have hR1τ : SemTyAt S lC1
        (((C1.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ1))).tsubst1 (v1'.dsubst τ))
        (((C1.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ1))).tsubst1 (v1'.dsubst τ))
        (R.res τ) := by
      have h0 := semTyAt_dsubst τ (semTyAt_refl_right hR1)
      rw [Ty.tsubst1_dsubst] at h0
      simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift] using h0
    obtain ⟨Rw1, hRw1⟩ := hC1 hΦτ (ctxRel_snoc_ext (ctxRel_refl_left hΓτ) (semTyAt_s1 (l := 0)) hw1)
    rw [ty_tsubst_cons, ty_tsubst_cons] at hRw1
    have hEqw1 : Rw1 = R.res τ := semTyAt_unique_right hRw1 hR1τ
    subst hEqw1
    have hL := ihw1 (tyEqOk_refl_left ⟨lC, hC'⟩) (tmEqOk_refl_left hb) (tmEqOk_refl_left hl) hl0 hl1
      (DSub.comp τ ρ) (TSub.dsubst τ σ1) (TSub.dsubst τ σ1) hΦτ (ctxRel_refl_left hΓτ) hRw1
    have hR2τ : SemTyAt S lC2
        (((C2.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ2))).tsubst1 (v2'.dsubst τ))
        (((C2.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ2))).tsubst1 (v2'.dsubst τ))
        (R.res τ) := by
      have h0 := semTyAt_dsubst τ (semTyAt_refl_right hR2)
      rw [Ty.tsubst1_dsubst] at h0
      simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift] using h0
    obtain ⟨Rw2, hRw2⟩ := hC2 hΦτ (ctxRel_snoc_ext (ctxRel_refl_right hΓτ) (semTyAt_s1 (l := 0)) hw2)
    rw [ty_tsubst_cons, ty_tsubst_cons] at hRw2
    have hEqw2 : Rw2 = R.res τ := semTyAt_unique_right hRw2 hR2τ
    subst hEqw2
    have hRhs := ihw2 (tyEqOk_refl_right ⟨lC, hC'⟩)
      (tmEqOk_conv (tmEqOk_refl_right hb) hCb)
      (tmEqOk_conv (tmEqOk_refl_right hl) hCl)
      hl0_2 hl1_2 (DSub.comp τ ρ) (TSub.dsubst τ σ2) (TSub.dsubst τ σ2) hΦτ (ctxRel_refl_right hΓτ) hRw2
    rw [CubPer.res_rel_id] at hL hRhs
    refine ⟨_, _, steps_s1Rec hs1, steps_s1Rec hs2, ?_, ?_⟩
    · simpa only [s1Rec_dsubst_eval, DSub.comp_id, Ty.tsubst_dsubst_comm, Ty.dsubst_comp,
        TSub.dsubst_lift, Tm.tsubst_dsubst_comm, Tm.dsubst_comp, tsub_dsubst_lift_dshift,
        DSub.lift_comp] using hL
    · simpa only [s1Rec_dsubst_eval, DSub.comp_id, Ty.tsubst_dsubst_comm, Ty.dsubst_comp,
        TSub.dsubst_lift, Tm.tsubst_dsubst_comm, Tm.dsubst_comp, tsub_dsubst_lift_dshift,
        DSub.lift_comp] using hRhs
  · -- sym
    intro k v1 v2 _ ih d n Φ Γ C1 C2 b1 b2 l1 l2 hC hb hl hl0 hl1 ρ σ1 σ2 hΦ hΓ lR R hR
    obtain ⟨hl0_2, hl1_2⟩ := tmEqOk_s1Rec_boundary_right hC hb hl hl0 hl1
    have hCb : TyEqOk S Φ Γ (C1.tsubst1 .base) (C2.tsubst1 .base) :=
      tyEqOk_tsubst1 tyOk_s1 hC termOk_base
    obtain ⟨lC, hC'⟩ := hC
    have hCl : TyEqOk S Φ.dshift Γ.dshift (C1.dshift.tsubst1 (.loop (.var 0)))
        (C2.dshift.tsubst1 (.loop (.var 0))) := by
      refine ⟨lC, fun {q θ τ1 τ2} hΦq hΓq => ?_⟩
      have hΦ0 : FaceSat (DSub.comp θ DSub.shift) Φ := fun ψ hψ => by
        have := hΦq ψ.dshift (List.mem_map.mpr ⟨ψ, hψ, rfl⟩)
        rwa [Cof.dshift, cofSat_dsubst] at this
      have hΓ0 : CtxRel S Γ (DSub.comp θ DSub.shift) τ1 τ2 := ctxRel_dshift_iff.mp hΓq
      have hLoopθ : S1Rel S (.loop (θ 0)) (.loop (θ 0)) := by
        cases hθ0 : θ 0 with
        | zero => exact S1Rel.coh_exp S1Rel.base fun _ => .mk (Steps.single .loop_zero) (Steps.single .loop_zero) S1Rel.base S1Rel.base
        | one => exact S1Rel.coh_exp S1Rel.base fun _ => .mk (Steps.single .loop_one) (Steps.single .loop_one) S1Rel.base S1Rel.base
        | var j => exact S1Rel.loop j
      obtain ⟨Rl, hRl⟩ := hC' hΦ0 (ctxRel_snoc_ext hΓ0 (semTyAt_s1 (l := 0)) hLoopθ)
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRl
      refine ⟨Rl, ?_⟩
      have hE : ∀ (C : Ty d (n + 1)) (τ : TSub q 0 n),
          ((C.dshift.tsubst1 (.loop (.var 0))).dsubst θ).tsubst τ =
          ((C.dsubst (DSub.comp θ DSub.shift)).tsubst (TSub.lift τ)).tsubst1 (.loop (θ 0)) := fun C τ => by
        rw [ty_eval_tsubst1, Ty.dshift, Ty.dsubst_comp]
        simp only [Tm.dsubst, Tm.tsubst, Dim.subst]
      rwa [hE C1 τ1, hE C2 τ2]
    exact (semTyAt_valid hR).sym (ih (tyEqOk_sym ⟨lC, hC'⟩) (tmEqOk_conv (tmEqOk_sym hb) hCb)
      (tmEqOk_conv (tmEqOk_sym hl) hCl) hl0_2 hl1_2 ρ σ2 σ1 hΦ (ctxRel_sym hΓ) (semTyAt_sym hR))
  · -- trans
    intro k v1 v2 v3 hv12 _ ih12 ih23 d n Φ Γ C1 C2 b1 b2 l1 l2 hC hb hl hl0 hl1 ρ σ1 σ2 hΦ hΓ lR R hR
    obtain ⟨lC1, hC1⟩ := tyEqOk_refl_left hC
    obtain ⟨Rmid, hRmid⟩ := hC1 hΦ (ctxRel_snoc_ext (ctxRel_refl_left hΓ) (semTyAt_s1 (l := 0)) hv12)
    rw [ty_tsubst_cons, ty_tsubst_cons] at hRmid
    have hEq : Rmid = R := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC1 lR) hRmid)
      (semTyAt_mono (Nat.le_max_right lC1 lR) hR)
    subst Rmid
    have hR23 : SemTyAt S (max lC1 lR)
        (((C1.dsubst ρ).tsubst (TSub.lift σ1)).tsubst1 v2)
        (((C2.dsubst ρ).tsubst (TSub.lift σ2)).tsubst1 v3) R :=
      semTyAt_trans (semTyAt_mono (Nat.le_max_left lC1 lR) (semTyAt_sym hRmid))
        (semTyAt_mono (Nat.le_max_right lC1 lR) hR)
    have h1 := ih12 (tyEqOk_refl_left hC) (tmEqOk_refl_left hb) (tmEqOk_refl_left hl) hl0 hl1
      ρ σ1 σ1 hΦ (ctxRel_refl_left hΓ) hRmid
    have h2 := ih23 hC hb hl hl0 hl1 ρ σ1 σ2 hΦ hΓ hR23
    exact (semTyAt_valid hR).trans h1 h2

theorem tmEqOk_s1Rec_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {C1 C2 : Ty d (n + 1)} {b1 b2 : Tm d n} {l1 l2 : Tm (d + 1) n} {x1 x2 : Tm d n}
    (hC : TyEqOk S Φ (.snoc Γ .s1) C1 C2)
    (hb : TmEqOk S Φ Γ b1 b2 (C1.tsubst1 .base))
    (hl : TmEqOk S Φ.dshift Γ.dshift l1 l2 (C1.dshift.tsubst1 (.loop (.var 0))))
    (hl0 : TmEqOk S Φ Γ (l1.dsubst1 .zero) b1 (C1.tsubst1 .base))
    (hl1 : TmEqOk S Φ Γ (l1.dsubst1 .one) b1 (C1.tsubst1 .base))
    (hx : TmEqOk S Φ Γ x1 x2 .s1) :
    TmEqOk S Φ Γ (.s1Rec C1 b1 l1 x1) (.s1Rec C2 b2 l2 x2) (C1.tsubst1 x1) := by
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  have hx' : S1Rel S ((x1.dsubst ρ).tsubst σ1) ((x2.dsubst ρ).tsubst σ2) := hx hΦ hΓ (semTyAt_s1 (l := 0))
  obtain ⟨lC, hC'⟩ := hC
  obtain ⟨RC, hRC⟩ := hC' hΦ (ctxRel_snoc_ext hΓ (semTyAt_s1 (l := 0)) hx')
  rw [ty_tsubst_cons, ty_tsubst_cons] at hRC
  rw [ty_eval_tsubst1, ty_eval_tsubst1] at hR
  have hEq : RC = R := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC l) hRC)
    (semTyAt_mono (Nat.le_max_right lC l) hR)
  subst RC
  exact s1Rec_ind_ok hx' ⟨lC, hC'⟩ hb hl hl0 hl1 ρ σ1 σ2 hΦ hΓ hRC

theorem tmEqOk_s1Rec_base {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {C : Ty d (n + 1)} {b : Tm d n} {l : Tm (d + 1) n}
    (hb : TermOk S Φ Γ b (C.tsubst1 .base)) :
    TmEqOk S Φ Γ (.s1Rec C b l .base) b (C.tsubst1 .base) := by
  intro k ρ σ1 σ2 hΦ hΓ lR R hR
  exact (semTyAt_valid hR).coh_exp_step_left (hb hΦ hΓ hR) fun _ => Steps.single (.s1Rec_base _ _ _)

theorem tmEqOk_s1Rec_loop {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {C : Ty d (n + 1)} {b : Tm d n} {l : Tm (d + 1) n} (r : Dim d)
    (hC : TyOk S Φ (.snoc Γ .s1) C)
    (_hb : TermOk S Φ Γ b (C.tsubst1 .base))
    (hl : TermOk S Φ.dshift Γ.dshift l (C.dshift.tsubst1 (.loop (.var 0))))
    (hl0 : TmEqOk S Φ Γ (l.dsubst1 .zero) b (C.tsubst1 .base))
    (hl1 : TmEqOk S Φ Γ (l.dsubst1 .one) b (C.tsubst1 .base)) :
    TmEqOk S Φ Γ (.s1Rec C b l (.loop r)) (l.dsubst1 r) (C.tsubst1 (.loop r)) := by
  intro k ρ σ1 σ2 hΦ hΓ lR R hR
  have hRv := semTyAt_valid hR
  have hlr : R.rel DSub.id (((l.dsubst1 r).dsubst ρ).tsubst σ1) (((l.dsubst1 r).dsubst ρ).tsubst σ2) := by
    have h0 : TmEqOk S Φ Γ (l.dsubst1 r) (l.dsubst1 r)
        ((C.dshift.tsubst1 (.loop (.var 0))).dsubst1 r) := tmEqOk_dsubst1_dshift r hl
    rw [ty_dshift_tsubst1_loop_dsubst1] at h0
    exact h0 hΦ hΓ hR
  obtain ⟨lC, hC'⟩ := hC
  refine hRv.coh_exp_left hlr fun {p} τ => ?_
  have hΦτ := faceSat_mono τ hΦ
  have hΓτ := ctxRel_res τ hΓ
  have hRτ : SemTyAt S lR
      (((C.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ1))).tsubst1 (.loop ((r.subst ρ).subst τ)))
      (((C.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ2))).tsubst1 (.loop ((r.subst ρ).subst τ)))
      (R.res τ) := by
    have h0 := semTyAt_dsubst τ hR
    rw [ty_eval_tsubst1, ty_eval_tsubst1, Ty.tsubst1_dsubst, Ty.tsubst1_dsubst] at h0
    simpa only [Tm.dsubst, Tm.tsubst, Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift] using h0
  cases hrt : (r.subst ρ).subst τ with
  | var j =>
    refine ⟨(((l.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1)).dsubst (DSub.lift τ)).dsubst1 (.var j), ?_, ?_⟩
    · simp only [Tm.dsubst, Tm.tsubst, hrt]
      exact Steps.single (.s1Rec_loop _ _ _ j)
    · have hL_eq : (((l.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1)).dsubst (DSub.lift τ)).dsubst1 (.var j) =
          (((l.dsubst1 r).dsubst ρ).tsubst σ1).dsubst τ := by
        rw [tm_eval_dsubst1, Tm.dsubst1_dsubst, hrt]
      rw [hL_eq]
      exact hRv.res τ (hRv.refl_left hlr)
  | zero =>
    rw [hrt] at hRτ
    have hLoop0 : S1Rel S (k := p) (.loop .zero) .base :=
      S1Rel.coh_exp S1Rel.base fun _ => .mk (Steps.single .loop_zero) .refl S1Rel.base S1Rel.base
    obtain ⟨Rb, hRb⟩ := hC' hΦτ (ctxRel_snoc_ext (ctxRel_refl_left hΓτ) (semTyAt_s1 (l := 0)) hLoop0)
    rw [ty_tsubst_cons, ty_tsubst_cons] at hRb
    have hEq : Rb = R.res τ := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC lR) hRb)
      (semTyAt_mono (Nat.le_max_right lC lR) (semTyAt_refl_left hRτ))
    subst hEq
    have hB : R.rel τ (((b.dsubst ρ).tsubst σ1).dsubst τ) ((((l.dsubst1 r).dsubst ρ).tsubst σ1).dsubst τ) := by
      have h0 := hl0 hΦτ (ctxRel_refl_left hΓτ)
        (by simpa only [ty_eval_tsubst1, Tm.dsubst, Tm.tsubst] using semTyAt_refl_right hRb)
      have hL0 : ((l.dsubst1 .zero).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1) =
          ((((l.dsubst1 r).dsubst ρ).tsubst σ1).dsubst τ) := by
        rw [tm_eval_dsubst1, tm_eval_dsubst1, Tm.dsubst1_dsubst, hrt, Tm.tsubst_dsubst_comm,
          Tm.dsubst_comp, DSub.lift_comp, tsub_dsubst_lift_dshift]
        rfl
      have hB0 : ((b.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1)) = ((b.dsubst ρ).tsubst σ1).dsubst τ := by
        rw [Tm.tsubst_dsubst_comm, Tm.dsubst_comp]
      rw [hL0, hB0, CubPer.res_rel_id] at h0
      exact hRv.sym h0
    refine ⟨((b.dsubst ρ).tsubst σ1).dsubst τ, ?_, hB⟩
    simp only [Tm.dsubst, Tm.tsubst, hrt]
    exact (steps_s1Rec (Steps.single .loop_zero)).trans (Steps.single (.s1Rec_base _ _ _))
  | one =>
    rw [hrt] at hRτ
    have hLoop1 : S1Rel S (k := p) (.loop .one) .base :=
      S1Rel.coh_exp S1Rel.base fun _ => .mk (Steps.single .loop_one) .refl S1Rel.base S1Rel.base
    obtain ⟨Rb, hRb⟩ := hC' hΦτ (ctxRel_snoc_ext (ctxRel_refl_left hΓτ) (semTyAt_s1 (l := 0)) hLoop1)
    rw [ty_tsubst_cons, ty_tsubst_cons] at hRb
    have hEq : Rb = R.res τ := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC lR) hRb)
      (semTyAt_mono (Nat.le_max_right lC lR) (semTyAt_refl_left hRτ))
    subst hEq
    have hB : R.rel τ (((b.dsubst ρ).tsubst σ1).dsubst τ) ((((l.dsubst1 r).dsubst ρ).tsubst σ1).dsubst τ) := by
      have h0 := hl1 hΦτ (ctxRel_refl_left hΓτ)
        (by simpa only [ty_eval_tsubst1, Tm.dsubst, Tm.tsubst] using semTyAt_refl_right hRb)
      have hL0 : ((l.dsubst1 .one).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1) =
          ((((l.dsubst1 r).dsubst ρ).tsubst σ1).dsubst τ) := by
        rw [tm_eval_dsubst1, tm_eval_dsubst1, Tm.dsubst1_dsubst, hrt, Tm.tsubst_dsubst_comm,
          Tm.dsubst_comp, DSub.lift_comp, tsub_dsubst_lift_dshift]
        rfl
      have hB0 : ((b.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1)) = ((b.dsubst ρ).tsubst σ1).dsubst τ := by
        rw [Tm.tsubst_dsubst_comm, Tm.dsubst_comp]
      rw [hL0, hB0, CubPer.res_rel_id] at h0
      exact hRv.sym h0
    refine ⟨((b.dsubst ρ).tsubst σ1).dsubst τ, ?_, hB⟩
    simp only [Tm.dsubst, Tm.tsubst, hrt]
    exact (steps_s1Rec (Steps.single .loop_one)).trans (Steps.single (.s1Rec_base _ _ _))

theorem tmEqOk_s1Rec_fhcom {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {C : Ty d (n + 1)} {b : Tm d n} {l : Tm (d + 1) n}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {a : Tm d n}
    (hC : TyOk S Φ (.snoc Γ .s1) C)
    (hb : TermOk S Φ Γ b (C.tsubst1 .base))
    (hl : TermOk S Φ.dshift Γ.dshift l (C.dshift.tsubst1 (.loop (.var 0))))
    (hl0 : TmEqOk S Φ Γ (l.dsubst1 .zero) b (C.tsubst1 .base))
    (hl1 : TmEqOk S Φ Γ (l.dsubst1 .one) b (C.tsubst1 .base))
    (ht : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift t .s1)
    (ha : TermOk S Φ Γ a .s1)
    (hbd : TmEqOk S (φ :: Φ) Γ (t.dsubst1 r) a .s1) :
    TmEqOk S Φ Γ (.s1Rec C b l (.fhcom .s1 r r' φ t a))
      (s1RecFhcomReduct C b l r r' φ t a) (C.tsubst1 (.fhcom .s1 r r' φ t a)) := by
  intro k ρ σ1 σ2 hΦ hΓ lR R hR
  let C1' : Ty k 1 := (C.dsubst ρ).tsubst (TSub.lift σ1)
  let C2' : Ty k 1 := (C.dsubst ρ).tsubst (TSub.lift σ2)
  let b1' : Tm k 0 := (b.dsubst ρ).tsubst σ1
  let b2' : Tm k 0 := (b.dsubst ρ).tsubst σ2
  let l1' : Tm (k + 1) 0 := (l.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1)
  let l2' : Tm (k + 1) 0 := (l.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)
  let t1 : Tm (k + 1) 0 := (t.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1)
  let t2 : Tm (k + 1) 0 := (t.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)
  let a1 : Tm k 0 := (a.dsubst ρ).tsubst σ1
  let a2 : Tm k 0 := (a.dsubst ρ).tsubst σ2
  let rk : Dim k := r.subst ρ
  let rk' : Dim k := r'.subst ρ
  let φk : Cof k := φ.dsubst ρ
  have ha12 : S1Rel S a1 a2 := ha hΦ hΓ (semTyAt_s1 (l := 0))
  have ht12 : ∀ {p : Nat} (τ : DSub p k) (s : Dim p), CofSat τ φk →
      S1Rel S (t1.dsubst (dsubExt τ s)) (t2.dsubst (dsubExt τ s)) := by
    intro p τ s hτ
    have hΦ' : FaceSat (dsubExt (DSub.comp τ ρ) s) (φ.dshift :: Φ.dshift) := by
      refine faceSat_cons ?_ fun ψ hψ => ?_
      · rw [Cof.dshift, cofSat_dsubst, dsubExt_shift]
        rwa [cofSat_dsubst] at hτ
      · obtain ⟨χ, hχ, rfl⟩ := List.mem_map.mp hψ
        rw [Cof.dshift, cofSat_dsubst, dsubExt_shift]
        exact faceSat_mono τ hΦ χ hχ
    have hΓ' : CtxRel S Γ.dshift (dsubExt (DSub.comp τ ρ) s) (TSub.dsubst τ σ1) (TSub.dsubst τ σ2) := by
      rw [ctxRel_dshift_iff, dsubExt_shift]; exact ctxRel_res τ hΓ
    have h0 := ht hΦ' hΓ' (semTyAt_s1 (l := 0))
    have hE : ∀ (σ : TSub k 0 n),
        (t.dsubst (dsubExt (DSub.comp τ ρ) s)).tsubst (TSub.dsubst τ σ) =
        ((t.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ)).dsubst (dsubExt τ s) := fun σ => by
      rw [Tm.tsubst_dsubst_comm, Tm.dsubst_comp, dsubExt_comp_lift]
      congr 1
      funext x
      simp only [TSub.dsubst, TSub.dshift, Tm.dsubst_comp, dsubExt_shift]
    rwa [hE σ1, hE σ2] at h0
  have hbd1 : ∀ {p : Nat} (τ : DSub p k), CofSat τ φk →
      S1Rel S ((t1.dsubst1 rk).dsubst τ) (a1.dsubst τ) := by
    intro p τ hτ
    have hΦτ : FaceSat (DSub.comp τ ρ) (φ :: Φ) :=
      faceSat_cons (by rwa [cofSat_dsubst] at hτ) (faceSat_mono τ hΦ)
    have h0 := hbd hΦτ (ctxRel_refl_left (ctxRel_res τ hΓ)) (semTyAt_s1 (l := 0))
    have hL : ((t.dsubst1 r).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1) =
        (t1.dsubst1 rk).dsubst τ := by
      rw [tm_eval_dsubst1, Tm.dsubst1_dsubst, Tm.tsubst_dsubst_comm, Tm.dsubst_comp,
        DSub.lift_comp, tsub_dsubst_lift_dshift, ← Dim.subst_comp]
    have hR0 : (a.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1) = a1.dsubst τ := by
      rw [Tm.tsubst_dsubst_comm, Tm.dsubst_comp]
    rwa [hL, hR0] at h0
  let fill1 : Tm (k + 1) 0 := fhcomFill .s1 rk φk t1 a1
  let fill2 : Tm (k + 1) 0 := fhcomFill .s1 rk φk t2 a2
  have hFill : S1Rel S fill1 fill2 := s1_fhcomFill_ok (fun _ => Iff.rfl) ht12 ha12 hbd1
  obtain ⟨lC, hC'⟩ := hC
  have hΦsh := faceSat_mono DSub.shift hΦ
  have hΓsh := ctxRel_res DSub.shift hΓ
  obtain ⟨RC_line, hC_line⟩ := hC' hΦsh (ctxRel_snoc_ext hΓsh (semTyAt_s1 (l := 0)) hFill)
  have hLineEq : ∀ (σ : TSub k 0 n) (u : Tm (k + 1) 0),
      (C.dsubst (DSub.comp DSub.shift ρ)).tsubst (tsubCons u (TSub.dsubst DSub.shift σ)) =
      ((C.dsubst ρ).tsubst (TSub.lift σ)).dshift.tsubst1 u := fun σ u => by
    rw [ty_tsubst_cons, Ty.dshift, Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift]
  rw [hLineEq σ1 fill1, hLineEq σ2 fill2] at hC_line
  have hRCv := semTyAt_valid hC_line
  have hRC_r' : RC_line.res (DSub.single rk') = R := by
    have h0 := semTyAt_dsubst (DSub.single rk') hC_line
    simp only [Ty.tsubst1_dsubst, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id] at h0
    have hFillR' : fill1.dsubst1 rk' = .fhcom .s1 rk rk' φk t1 a1 := by
      simp only [fill1, fhcomFill, Tm.dsubst1, Tm.dsubst, Ty.dsubst, Dim.dshift, Cof.dshift,
        Tm.dshift, Dim.subst_comp, Cof.dsubst_comp, Tm.dsubst_comp, DSub.single_shift,
        dsub_lift_single_wk1, Dim.subst_id, Cof.dsubst_id, Tm.dsubst_id]
      rfl
    rw [← Tm.dsubst1, hFillR'] at h0
    rw [ty_eval_tsubst1, ty_eval_tsubst1] at hR
    exact semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC lR) h0)
      (semTyAt_mono (Nat.le_max_right lC lR) hR)
  have hTube12 : ∀ {p : Nat} (τ : DSub p k), CofSat τ φk →
      RC_line.rel (DSub.lift τ)
        ((Tm.s1Rec C1'.dshift b1'.dshift (l1'.dsubst DSub.wk1) t1).dsubst (DSub.lift τ))
        ((Tm.s1Rec C2'.dshift b2'.dshift (l2'.dsubst DSub.wk1) t2).dsubst (DSub.lift τ)) := by
    intro p τ hτ
    have hθ : S1Rel S (t1.dsubst (DSub.lift τ)) (t2.dsubst (DSub.lift τ)) := by
      rw [← dsubExt_shift_var0 τ]
      exact ht12 (DSub.comp DSub.shift τ) (.var 0) (cofSat_mono DSub.shift τ φk hτ)
    have hLineτ : SemTyAt S lC
        ((C1'.dshift.dsubst (DSub.lift τ)).tsubst1 (fill1.dsubst (DSub.lift τ)))
        ((C2'.dshift.dsubst (DSub.lift τ)).tsubst1 (fill2.dsubst (DSub.lift τ)))
        (RC_line.res (DSub.lift τ)) := by
      have h0 := semTyAt_dsubst (DSub.lift τ) hC_line
      simpa only [Ty.tsubst1_dsubst] using h0
    have hFill1_t1 : S1Rel S (fill1.dsubst (DSub.lift τ)) (t1.dsubst (DSub.lift τ)) :=
      s1_fhcomFill_face τ hτ hθ.refl_left hbd1
    have hbd2 : ∀ {q : Nat} (σ : DSub q k), CofSat σ φk →
        S1Rel S ((t2.dsubst1 rk).dsubst σ) (a2.dsubst σ) := fun σ hσ => by
      have ht_r : S1Rel S ((t1.dsubst1 rk).dsubst σ) ((t2.dsubst1 rk).dsubst σ) := by
        have h0 := ht12 σ (rk.subst σ) hσ
        simpa only [Tm.dsubst1_dsubst, Tm.dsubst1, Tm.dsubst_comp, dsubExt, dsub_single_comp_lift] using h0
      exact ht_r.sym.trans ((hbd1 σ hσ).trans (ha12.res σ))
    have hFill2_t2 : S1Rel S (fill2.dsubst (DSub.lift τ)) (t2.dsubst (DSub.lift τ)) :=
      s1_fhcomFill_face τ hτ hθ.refl_right hbd2
    have hΦt := faceSat_mono (DSub.comp DSub.shift τ) hΦ
    have hΓt := ctxRel_res (DSub.comp DSub.shift τ) hΓ
    have hC_eq : ∀ (σ : TSub k 0 n),
        ((C.dsubst ρ).tsubst (TSub.lift σ)).dshift.dsubst (DSub.lift τ) =
        (C.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst
          (TSub.lift (TSub.dsubst (DSub.comp DSub.shift τ) σ)) := fun σ => by
      rw [Ty.dshift, Ty.tsubst_dsubst_comm, Ty.tsubst_dsubst_comm, Ty.dsubst_comp, Ty.dsubst_comp,
        tsub_dsubst_comp, DSub.shift_lift, TSub.dsubst_lift]
    rw [hC_eq σ1, hC_eq σ2] at hLineτ
    obtain ⟨Rt1, hRt1⟩ := hC' hΦt (ctxRel_snoc_ext (ctxRel_refl_left hΓt) (semTyAt_s1 (l := 0)) hFill1_t1)
    rw [ty_tsubst_cons, ty_tsubst_cons] at hRt1
    have hEq1 : Rt1 = RC_line.res (DSub.lift τ) := semTyAt_unique_left hRt1 hLineτ
    subst hEq1
    obtain ⟨Rt2, hRt2⟩ := hC' hΦt (ctxRel_snoc_ext (ctxRel_refl_right hΓt) (semTyAt_s1 (l := 0)) hFill2_t2)
    rw [ty_tsubst_cons, ty_tsubst_cons] at hRt2
    have hEq2 : Rt2 = RC_line.res (DSub.lift τ) := semTyAt_unique_mid (semTyAt_sym hRt2) (semTyAt_sym hLineτ)
    subst hEq2
    have hT12Ty : SemTyAt S lC
        (((C.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst
          (TSub.lift (TSub.dsubst (DSub.comp DSub.shift τ) σ1))).tsubst1 (t1.dsubst (DSub.lift τ)))
        (((C.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst
          (TSub.lift (TSub.dsubst (DSub.comp DSub.shift τ) σ2))).tsubst1 (t2.dsubst (DSub.lift τ)))
        (RC_line.res (DSub.lift τ)) :=
      semTyAt_trans (semTyAt_sym hRt1) (semTyAt_trans hLineτ hRt2)
    have hCall := s1Rec_ind_ok hθ ⟨lC, hC'⟩ hb hl hl0 hl1
      (DSub.comp (DSub.comp DSub.shift τ) ρ)
      (TSub.dsubst (DSub.comp DSub.shift τ) σ1)
      (TSub.dsubst (DSub.comp DSub.shift τ) σ2)
      hΦt hΓt hT12Ty
    rw [CubPer.res_rel_id] at hCall
    simpa only [C1', C2', b1', b2', l1', l2', s1Rec_dshift_dsubst_lift] using hCall
  have hCap12 : RC_line.rel (DSub.single rk) (.s1Rec C1' b1' l1' a1) (.s1Rec C2' b2' l2' a2) := by
    have hLine_r : SemTyAt S lC (C1'.tsubst1 (fill1.dsubst1 rk)) (C2'.tsubst1 (fill2.dsubst1 rk))
        (RC_line.res (DSub.single rk)) := by
      have h0 := semTyAt_dsubst (DSub.single rk) hC_line
      simpa only [Ty.tsubst1_dsubst, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id] using h0
    obtain ⟨Ra1, hRa1⟩ := hC' hΦ (ctxRel_snoc_ext (ctxRel_refl_left hΓ) (semTyAt_s1 (l := 0)) (s1_fhcomFill_at_r ha12.refl_left))
    rw [ty_tsubst_cons, ty_tsubst_cons] at hRa1
    have hEq1 : Ra1 = RC_line.res (DSub.single rk) := semTyAt_unique_left hRa1 hLine_r
    subst hEq1
    obtain ⟨Ra2, hRa2⟩ := hC' hΦ (ctxRel_snoc_ext (ctxRel_refl_right hΓ) (semTyAt_s1 (l := 0)) (s1_fhcomFill_at_r ha12.refl_right))
    rw [ty_tsubst_cons, ty_tsubst_cons] at hRa2
    have hEq2 : Ra2 = RC_line.res (DSub.single rk) := semTyAt_unique_mid (semTyAt_sym hRa2) (semTyAt_sym hLine_r)
    subst hEq2
    have hCa : SemTyAt S lC (C1'.tsubst1 a1) (C2'.tsubst1 a2) (RC_line.res (DSub.single rk)) :=
      semTyAt_trans (semTyAt_sym hRa1) (semTyAt_trans hLine_r hRa2)
    have hCall := s1Rec_ind_ok ha12 ⟨lC, hC'⟩ hb hl hl0 hl1 ρ σ1 σ2 hΦ hΓ hCa
    simpa only [CubPer.res_rel_id] using hCall
  have hCompat1 : ∀ {p : Nat} (τ : DSub p k), CofSat τ φk →
      RC_line.rel (DSub.comp τ (DSub.single rk))
        (((Tm.s1Rec C1'.dshift b1'.dshift (l1'.dsubst DSub.wk1) t1).dsubst1 rk).dsubst τ)
        ((Tm.s1Rec C1' b1' l1' a1).dsubst τ) := by
    intro p τ hτ
    have hLine_rτ : SemTyAt S lC
        ((C1'.dsubst τ).tsubst1 ((fill1.dsubst1 rk).dsubst τ))
        ((C1'.dsubst τ).tsubst1 ((fill1.dsubst1 rk).dsubst τ))
        (RC_line.res (DSub.comp τ (DSub.single rk))) := by
      have h0 := semTyAt_dsubst (DSub.comp τ (DSub.single rk)) (semTyAt_refl_left hC_line)
      simpa only [Ty.tsubst1_dsubst, Ty.dshift, Ty.dsubst_comp, ← DSub.comp_assoc,
        DSub.single_shift, DSub.comp_id, Tm.dsubst1, Tm.dsubst_comp] using h0
    have hC1_eq : C1'.dsubst τ = (C.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ1)) := by
      simp only [C1', Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift]
    rw [hC1_eq] at hLine_rτ
    have hΦτ := faceSat_mono τ hΦ
    have hΓ1τ := ctxRel_refl_left (ctxRel_res τ hΓ)
    obtain ⟨Ra1, hRa1⟩ := hC' hΦτ (ctxRel_snoc_ext hΓ1τ (semTyAt_s1 (l := 0)) ((s1_fhcomFill_at_r ha12.refl_left).res τ))
    rw [ty_tsubst_cons, ty_tsubst_cons] at hRa1
    have hEq1 : Ra1 = RC_line.res (DSub.comp τ (DSub.single rk)) := semTyAt_unique_left hRa1 hLine_rτ
    subst hEq1
    obtain ⟨Rta1, hRta1⟩ := hC' hΦτ (ctxRel_snoc_ext hΓ1τ (semTyAt_s1 (l := 0)) (hbd1 τ hτ))
    rw [ty_tsubst_cons, ty_tsubst_cons] at hRta1
    have hEq2 : Rta1 = RC_line.res (DSub.comp τ (DSub.single rk)) :=
      semTyAt_unique_right hRta1 (semTyAt_refl_right hRa1)
    subst hEq2
    have hCall := s1Rec_ind_ok (hbd1 τ hτ) ⟨lC, hC'⟩ hb hl hl0 hl1
      (DSub.comp τ ρ) (TSub.dsubst τ σ1) (TSub.dsubst τ σ1) hΦτ hΓ1τ hRta1
    rw [CubPer.res_rel_id] at hCall
    simpa only [s1Rec_dshift_dsubst1, C1', b1', l1', s1Rec_dsubst_eval] using hCall
  have hRed12 : RC_line.rel (DSub.single rk')
      (s1RecFhcomReduct C1' b1' l1' rk rk' φk t1 a1)
      (s1RecFhcomReduct C2' b2' l2' rk rk' φk t2 a2) :=
    KanTy.com hC_line (semTyAt_kanTy lC hC_line) rk rk' φk φk _ _ _ _ (fun _ => Iff.rfl) hTube12 hCap12 hCompat1
  have hComStep := s1Rec_com_step_left (semTyAt_refl_left hC_line) hRed12
    (hRCv.refl_left hCap12)
    (fun τ hτ => hRCv.refl_left (hTube12 τ hτ))
    hCompat1
  have hFhcomStep : (RC_line.res (DSub.single rk')).rel DSub.id
      (.s1Rec C1' b1' l1' (.fhcom .s1 rk rk' φk t1 a1))
      (s1RecFhcomReduct C2' b2' l2' rk rk' φk t2 a2) := by
    refine (hRCv.res_valid (DSub.single rk')).coh_exp_step_left
      (by simpa only [CubPer.res_rel_id] using hComStep) fun τ => ?_
    exact steps_s1Rec (Steps.single (.fhcom_to_com _ _ _ _ _ _ rfl))
  rw [hRC_r'] at hFhcomStep
  simpa only [Tm.dsubst, Tm.tsubst, Ty.dsubst, Ty.tsubst, s1RecFhcomReduct_dsubst,
    s1RecFhcomReduct_tsubst, C1', C2', b1', b2', l1', l2', t1, t2, a1, a2, rk, rk', φk] using hFhcomStep

end Feijoa.Model
