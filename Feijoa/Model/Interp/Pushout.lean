import Feijoa.Model.Interp.Quot

/-!
# Semantic Interpretation of Homotopy Pushouts (`Pushout A B C f g`) — Part 1 (`Feijoa.Model.Interp.Pushout`)

Proves semantic soundness (`TyEqOk` / `TermOk` / `TmEqOk`) for `F6b` `Pushout A B C f g`:
- Type formation (`tyEqOk_pushout`), injectivity (`tyEqOk_pushout_inj_{A,B,C}`,
  `tmEqOk_pushout_inj_{f,g}`), universe code `cPushout`, and `lift_cPushout`
- Constructors `inlP`, `inrP`, `glueP` and endpoints `glueP_zero`, `glueP_one`
- Coercion `coePushout` congruence and computation (`refl`, `inlP`, `inrP`, `glueP`, `fhcom`)
- Kan `com_pushout` decomposition

Eliminator `pushoutRec` soundness lives in `Feijoa.Model.Interp.PushoutRec`.
-/

namespace Feijoa.Model

open Feijoa.Syntax
open Feijoa.Rules

/-! ## 1. Arrow-Type Helpers -/

theorem semTyAt_arrow {S : Sig} {l d : Nat} {C1 C2 A1 A2 : Ty d 0} {RC RA : CubPer d}
    (hC : SemTyAt S l C1 C2 RC) (hA : SemTyAt S l A1 A2 RA) :
    SemTyAt S l (.pi C1 A1.tshift) (.pi C2 A2.tshift) (ArrowPer RC RA) :=
  semTyAt_pi hC fun ψ _ _ _ => by
    rw [Ty.tshift, Ty.tshift, Ty.dsubst_tren_comm, Ty.dsubst_tren_comm]
    change SemTyAt S l ((A1.dsubst ψ).tshift.tsubst1 _) ((A2.dsubst ψ).tshift.tsubst1 _) _
    rw [Ty.tsubst1_tshift, Ty.tsubst1_tshift]
    exact semTyAt_dsubst ψ hA

private theorem ty_eval_pi_tshift {k d n : Nat} (C A : Ty d n) (ρ : DSub k d) (σ : TSub k 0 n) :
    ((Ty.pi C A.tshift).dsubst ρ).tsubst σ =
      .pi ((C.dsubst ρ).tsubst σ) ((A.dsubst ρ).tsubst σ).tshift := by
  simp only [Ty.dsubst, Ty.tsubst]
  congr 1
  rw [Ty.tshift, Ty.dsubst_tren_comm, Ty.tsubst_tren, Ty.tshift, Ty.tren_tsubst]
  rfl

private theorem ty_eval_pushout_dsubst1 {k d n : Nat}
    (A B C : Ty (d + 1) n) (f g : Tm (d + 1) n) (r : Dim d)
    (ρ : DSub k d) (σ : TSub k 0 n) :
    ((Ty.pushout (A.dsubst1 r) (B.dsubst1 r) (C.dsubst1 r) (f.dsubst1 r) (g.dsubst1 r)).dsubst ρ).tsubst σ =
      ((Ty.pushout A B C f g).dsubst (DSub.lift ρ) |>.tsubst (TSub.dshift σ)).dsubst1 (r.subst ρ) := by
  simp only [Ty.dsubst, Ty.tsubst, ty_eval_dsubst1, tm_eval_dsubst1, Ty.dsubst1]

private theorem arrowPer_dsubst_eval {S : Sig} {l d n k m : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A C : Ty d n} {f f' : Tm d n} {ρ : DSub k d} {σ1 σ2 : TSub k 0 n}
    {RA RC : CubPer k}
    (hΦ : FaceSat ρ Φ) (hΓ : CtxRel S Γ ρ σ1 σ2)
    (hA : SemTyAt S l ((A.dsubst ρ).tsubst σ1) ((A.dsubst ρ).tsubst σ2) RA)
    (hC : SemTyAt S l ((C.dsubst ρ).tsubst σ1) ((C.dsubst ρ).tsubst σ2) RC)
    (hf : TmEqOk S Φ Γ f f' (.pi C A.tshift))
    (τ : DSub m k) {a1 a2 : Tm m 0} (ha : RC.rel (DSub.comp τ DSub.id) a1 a2) :
    RA.rel (DSub.comp τ DSub.id) (.app (((f.dsubst ρ).tsubst σ1).dsubst τ) a1)
      (.app (((f'.dsubst ρ).tsubst σ2).dsubst τ) a2) := by
  have hPi : SemTyAt S l (((Ty.pi C A.tshift).dsubst ρ).tsubst σ1)
      (((Ty.pi C A.tshift).dsubst ρ).tsubst σ2) (ArrowPer RC RA) := by
    rw [ty_eval_pi_tshift, ty_eval_pi_tshift]
    exact semTyAt_arrow hC hA
  exact hf hΦ hΓ hPi τ a1 a2 ha

private theorem termOk_arrow_dsubst1 {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A C : Ty (d + 1) n} {f : Tm (d + 1) n} (r : Dim d)
    (hA : TyOk S Φ.dshift Γ.dshift A) (hC : TyOk S Φ.dshift Γ.dshift C)
    (hf : TermOk S Φ.dshift Γ.dshift f (.pi C A.tshift)) :
    TermOk S Φ Γ (f.dsubst1 r) (.pi (C.dsubst1 r) (A.dsubst1 r).tshift) := by
  obtain ⟨lA, hA⟩ := hA; obtain ⟨lC, hC⟩ := hC
  let lm := max lA lC
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  have hΦd := faceSat_dshift_lift hΦ
  have hΓd := ctxRel_dshift_lift hΓ
  obtain ⟨RA, hRA⟩ := hA hΦd hΓd
  obtain ⟨RC, hRC⟩ := hC hΦd hΓd
  have hRAm : SemTyAt S lm _ _ RA := semTyAt_mono (l2 := lm) (by omega) hRA
  have hRCm : SemTyAt S lm _ _ RC := semTyAt_mono (l2 := lm) (by omega) hRC
  have hPi : SemTyAt S lm (((Ty.pi C A.tshift).dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1))
      (((Ty.pi C A.tshift).dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)) (ArrowPer RC RA) := by
    rw [ty_eval_pi_tshift, ty_eval_pi_tshift]; exact semTyAt_arrow hRCm hRAm
  have hPi_r : SemTyAt S lm (((Ty.pi (C.dsubst1 r) (A.dsubst1 r).tshift).dsubst ρ).tsubst σ1)
      (((Ty.pi (C.dsubst1 r) (A.dsubst1 r).tshift).dsubst ρ).tsubst σ2)
      ((ArrowPer RC RA).res (DSub.single (r.subst ρ))) := by
    have hD := semTyAt_dsubst (DSub.single (r.subst ρ)) hPi
    rw [ty_eval_pi_tshift, ty_eval_pi_tshift] at hD
    rw [ty_eval_pi_tshift, ty_eval_pi_tshift, ty_eval_dsubst1, ty_eval_dsubst1,
      ty_eval_dsubst1, ty_eval_dsubst1]
    simpa only [Ty.dsubst, Ty.dsubst1, Ty.tshift, Ty.dsubst_tren_comm] using hD
  have hEq : R = (ArrowPer RC RA).res (DSub.single (r.subst ρ)) :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lm) (semTyAt_refl_left hR))
      (semTyAt_mono (Nat.le_max_right l lm) (semTyAt_refl_left hPi_r))
  subst R
  intro _ τ a1 a2 ha
  have h0 := hf hΦd hΓd hPi (DSub.comp τ (DSub.single (r.subst ρ))) a1 a2
    (by simpa only [CubPer.res_rel, DSub.id_comp, DSub.comp_id, DSub.comp_assoc] using ha)
  rw [DSub.id_comp, tm_eval_dsubst1, tm_eval_dsubst1]
  simpa only [DSub.comp_id, DSub.comp_assoc, Tm.dsubst1, Tm.dsubst_comp] using h0

/-! ## 2. Type Former, Injectivity & Universe Codes (`Pushout`, `cPushout`, `lift_cPushout`) -/

theorem tyEqOk_pushout {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A A' B B' C C' : Ty d n} {f f' g g' : Tm d n}
    (hA : TyEqOk S Φ Γ A A') (hB : TyEqOk S Φ Γ B B') (hC : TyEqOk S Φ Γ C C')
    (hf : TmEqOk S Φ Γ f f' (.pi C A.tshift))
    (hg : TmEqOk S Φ Γ g g' (.pi C B.tshift)) :
    TyEqOk S Φ Γ (.pushout A B C f g) (.pushout A' B' C' f' g') := by
  have hAA := tyEqOk_refl_left hA
  have hBB := tyEqOk_refl_left hB
  have hCC := tyEqOk_refl_left hC
  obtain ⟨lA, hA⟩ := hA; obtain ⟨lA1, hAA⟩ := hAA
  obtain ⟨lB, hB⟩ := hB; obtain ⟨lB1, hBB⟩ := hBB
  obtain ⟨lC, hC⟩ := hC; obtain ⟨lC1, hCC⟩ := hCC
  let lm := max (max lA lA1) (max (max lB lB1) (max lC lC1))
  refine ⟨lm, fun hΦ hΓ => ?_⟩
  obtain ⟨RA, hRA⟩ := hA hΦ hΓ; obtain ⟨RA1, hRA1⟩ := hAA hΦ hΓ
  obtain ⟨RB, hRB⟩ := hB hΦ hΓ; obtain ⟨RB1, hRB1⟩ := hBB hΦ hΓ
  obtain ⟨RC, hRC⟩ := hC hΦ hΓ; obtain ⟨RC1, hRC1⟩ := hCC hΦ hΓ
  have hRAm : SemTyAt S lm _ _ RA := semTyAt_mono (l2 := lm) (by omega) hRA
  have hRA1m : SemTyAt S lm _ _ RA1 := semTyAt_mono (l2 := lm) (by omega) hRA1
  have hRBm : SemTyAt S lm _ _ RB := semTyAt_mono (l2 := lm) (by omega) hRB
  have hRB1m : SemTyAt S lm _ _ RB1 := semTyAt_mono (l2 := lm) (by omega) hRB1
  have hRCm : SemTyAt S lm _ _ RC := semTyAt_mono (l2 := lm) (by omega) hRC
  have hRC1m : SemTyAt S lm _ _ RC1 := semTyAt_mono (l2 := lm) (by omega) hRC1
  rw [semTyAt_unique_left hRA1m hRAm] at hRA1m
  rw [semTyAt_unique_left hRB1m hRBm] at hRB1m
  rw [semTyAt_unique_left hRC1m hRCm] at hRC1m
  have hf' : (ArrowPer RC RA).rel DSub.id _ _ :=
    fun {_} τ _ _ ha => arrowPer_dsubst_eval hΦ hΓ hRA1m hRC1m hf τ ha
  have hg' : (ArrowPer RC RB).rel DSub.id _ _ :=
    fun {_} τ _ _ ha => arrowPer_dsubst_eval hΦ hΓ hRB1m hRC1m hg τ ha
  exact ⟨PushoutPer S RA RB RC ((f.dsubst _).tsubst _) ((g.dsubst _).tsubst _),
    semTyAt_pushout hRAm hRBm hRCm hf' hg'⟩

theorem tyEqOk_pushout_inj_A {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A1 A2 B1 B2 C1 C2 : Ty d n} {f1 f2 g1 g2 : Tm d n}
    (h : TyEqOk S Φ Γ (.pushout A1 B1 C1 f1 g1) (.pushout A2 B2 C2 f2 g2)) :
    TyEqOk S Φ Γ A1 A2 := by
  obtain ⟨l, h⟩ := h
  refine ⟨l, fun hΦ hΓ => ?_⟩
  obtain ⟨_, hP⟩ := h hΦ hΓ
  obtain ⟨RA, _, _, hA, _, _, _, _, _⟩ := semTyAt_pushout_inj hP
  exact ⟨RA, hA⟩

theorem tyEqOk_pushout_inj_B {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A1 A2 B1 B2 C1 C2 : Ty d n} {f1 f2 g1 g2 : Tm d n}
    (h : TyEqOk S Φ Γ (.pushout A1 B1 C1 f1 g1) (.pushout A2 B2 C2 f2 g2)) :
    TyEqOk S Φ Γ B1 B2 := by
  obtain ⟨l, h⟩ := h
  refine ⟨l, fun hΦ hΓ => ?_⟩
  obtain ⟨_, hP⟩ := h hΦ hΓ
  obtain ⟨_, RB, _, _, hB, _, _, _, _⟩ := semTyAt_pushout_inj hP
  exact ⟨RB, hB⟩

theorem tyEqOk_pushout_inj_C {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A1 A2 B1 B2 C1 C2 : Ty d n} {f1 f2 g1 g2 : Tm d n}
    (h : TyEqOk S Φ Γ (.pushout A1 B1 C1 f1 g1) (.pushout A2 B2 C2 f2 g2)) :
    TyEqOk S Φ Γ C1 C2 := by
  obtain ⟨l, h⟩ := h
  refine ⟨l, fun hΦ hΓ => ?_⟩
  obtain ⟨_, hP⟩ := h hΦ hΓ
  obtain ⟨_, _, RC, _, _, hC, _, _, _⟩ := semTyAt_pushout_inj hP
  exact ⟨RC, hC⟩

theorem tmEqOk_pushout_inj_f {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A1 A2 B1 B2 C1 C2 : Ty d n} {f1 f2 g1 g2 : Tm d n}
    (h : TyEqOk S Φ Γ (.pushout A1 B1 C1 f1 g1) (.pushout A2 B2 C2 f2 g2)) :
    TmEqOk S Φ Γ f1 f2 (.pi C1 A1.tshift) := by
  obtain ⟨lP, hP⟩ := h
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨_, hPS⟩ := hP hΦ hΓ
  obtain ⟨RA, _, RC, hA, _, hC, hf, _, _⟩ := semTyAt_pushout_inj hPS
  have hPi1 : SemTyAt S lP (((Ty.pi C1 A1.tshift).dsubst ρ).tsubst σ1)
      (((Ty.pi C1 A1.tshift).dsubst ρ).tsubst σ1) (ArrowPer RC RA) := by
    rw [ty_eval_pi_tshift]
    exact semTyAt_arrow (semTyAt_refl_left hC) (semTyAt_refl_left hA)
  have hEqR : R = ArrowPer RC RA :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lP) (semTyAt_refl_left hR))
      (semTyAt_mono (Nat.le_max_right l lP) hPi1)
  subst R
  exact fun {_} τ a1 a2 ha => hf τ a1 a2 ha

theorem tmEqOk_pushout_inj_g {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A1 A2 B1 B2 C1 C2 : Ty d n} {f1 f2 g1 g2 : Tm d n}
    (h : TyEqOk S Φ Γ (.pushout A1 B1 C1 f1 g1) (.pushout A2 B2 C2 f2 g2)) :
    TmEqOk S Φ Γ g1 g2 (.pi C1 B1.tshift) := by
  obtain ⟨lP, hP⟩ := h
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨_, hPS⟩ := hP hΦ hΓ
  obtain ⟨_, RB, RC, _, hB, hC, _, hg, _⟩ := semTyAt_pushout_inj hPS
  have hPi1 : SemTyAt S lP (((Ty.pi C1 B1.tshift).dsubst ρ).tsubst σ1)
      (((Ty.pi C1 B1.tshift).dsubst ρ).tsubst σ1) (ArrowPer RC RB) := by
    rw [ty_eval_pi_tshift]
    exact semTyAt_arrow (semTyAt_refl_left hC) (semTyAt_refl_left hB)
  have hEqR : R = ArrowPer RC RB :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lP) (semTyAt_refl_left hR))
      (semTyAt_mono (Nat.le_max_right l lP) hPi1)
  subst R
  exact fun {_} τ a1 a2 ha => hg τ a1 a2 ha

theorem tyEqOk_el_cPushout {S : Sig} {d n : Nat} {l1 l2 l3 : Lvl} {Φ : FaceCtx d} {Γ : Ctx d n}
    {a b c f g : Tm d n}
    (ha : TermOk S Φ Γ a (.u l1)) (hb : TermOk S Φ Γ b (.u l2)) (hc : TermOk S Φ Γ c (.u l3))
    (hf : TermOk S Φ Γ f (.pi (.el c) (Ty.el a).tshift))
    (hg : TermOk S Φ Γ g (.pi (.el c) (Ty.el b).tshift)) :
    TyEqOk S Φ Γ (.el (.cPushout a b c f g)) (.pushout (.el a) (.el b) (.el c) f g) := by
  obtain ⟨lP, hP⟩ := tyEqOk_pushout (tyEqOk_el ha) (tyEqOk_el hb) (tyEqOk_el hc) hf hg
  refine ⟨lP, fun hΦ hΓ => ?_⟩
  obtain ⟨R, hR⟩ := hP hΦ hΓ
  exact ⟨R, semTyAt_step_left hR fun _ => .el_cPushout _ _ _ _ _⟩

theorem tmEqOk_cPushout_cong {S : Sig} {d n : Nat} {l1 l2 l3 : Lvl} {Φ : FaceCtx d} {Γ : Ctx d n}
    {a a' b b' c c' f f' g g' : Tm d n}
    (ha : TmEqOk S Φ Γ a a' (.u l1)) (hb : TmEqOk S Φ Γ b b' (.u l2)) (hc : TmEqOk S Φ Γ c c' (.u l3))
    (hf : TmEqOk S Φ Γ f f' (.pi (.el c) (Ty.el a).tshift))
    (hg : TmEqOk S Φ Γ g g' (.pi (.el c) (Ty.el b).tshift)) :
    TmEqOk S Φ Γ (.cPushout a b c f g) (.cPushout a' b' c' f' g') (.u (.lmax l1 (.lmax l2 l3))) := by
  intro k ρ σ1 σ2 hΦ hΓ l0 R hR
  obtain ⟨_, _, hEq⟩ := semTyAt_u_inj hR
  subst hEq
  let lm := (Lvl.lmax l1 (.lmax l2 l3)).eval0
  obtain ⟨RA, hRA⟩ := ha hΦ hΓ (semTyAt_u (l := l1.eval0 + 1) (Nat.lt_succ_self l1.eval0))
  obtain ⟨RB, hRB⟩ := hb hΦ hΓ (semTyAt_u (l := l2.eval0 + 1) (Nat.lt_succ_self l2.eval0))
  obtain ⟨RC, hRC⟩ := hc hΦ hΓ (semTyAt_u (l := l3.eval0 + 1) (Nat.lt_succ_self l3.eval0))
  obtain ⟨RA1, hRA1⟩ := (tmEqOk_refl_left ha) hΦ hΓ (semTyAt_u (l := l1.eval0 + 1) (Nat.lt_succ_self l1.eval0))
  obtain ⟨RB1, hRB1⟩ := (tmEqOk_refl_left hb) hΦ hΓ (semTyAt_u (l := l2.eval0 + 1) (Nat.lt_succ_self l2.eval0))
  obtain ⟨RC1, hRC1⟩ := (tmEqOk_refl_left hc) hΦ hΓ (semTyAt_u (l := l3.eval0 + 1) (Nat.lt_succ_self l3.eval0))
  rw [semTyAt_unique_left hRA1 hRA] at hRA1
  rw [semTyAt_unique_left hRB1 hRB] at hRB1
  rw [semTyAt_unique_left hRC1 hRC] at hRC1
  have hRAm : SemTyAt S lm _ _ RA := semTyAt_mono (Nat.le_max_left l1.eval0 _) hRA
  have hRBm : SemTyAt S lm _ _ RB := semTyAt_mono (Nat.le_trans (Nat.le_max_left l2.eval0 l3.eval0) (Nat.le_max_right l1.eval0 _)) hRB
  have hRCm : SemTyAt S lm _ _ RC := semTyAt_mono (Nat.le_trans (Nat.le_max_right l2.eval0 l3.eval0) (Nat.le_max_right l1.eval0 _)) hRC
  have hRA1m : SemTyAt S lm _ _ RA := semTyAt_mono (Nat.le_max_left l1.eval0 _) hRA1
  have hRB1m : SemTyAt S lm _ _ RB := semTyAt_mono (Nat.le_trans (Nat.le_max_left l2.eval0 l3.eval0) (Nat.le_max_right l1.eval0 _)) hRB1
  have hRC1m : SemTyAt S lm _ _ RC := semTyAt_mono (Nat.le_trans (Nat.le_max_right l2.eval0 l3.eval0) (Nat.le_max_right l1.eval0 _)) hRC1
  have hf' : (ArrowPer RC RA).rel DSub.id _ _ :=
    fun {_} τ _ _ h0 => arrowPer_dsubst_eval hΦ hΓ hRA1m hRC1m hf τ h0
  have hg' : (ArrowPer RC RB).rel DSub.id _ _ :=
    fun {_} τ _ _ h0 => arrowPer_dsubst_eval hΦ hΓ hRB1m hRC1m hg τ h0
  exact ⟨PushoutPer S RA RB RC ((f.dsubst ρ).tsubst σ1) ((g.dsubst ρ).tsubst σ1),
    semTyAt_steps_both (semTyAt_pushout hRAm hRBm hRCm hf' hg')
      (fun _ => TySteps.head (.el_cPushout _ _ _ _ _) .refl)
      (fun _ => TySteps.head (.el_cPushout _ _ _ _ _) .refl)⟩

theorem tmEqOk_lift_cPushout {S : Sig} {d n : Nat} {l1 l2 l3 : Lvl} {Φ : FaceCtx d} {Γ : Ctx d n}
    {a b c f g : Tm d n}
    (ha : TermOk S Φ Γ a (.u l1)) (hb : TermOk S Φ Γ b (.u l2)) (hc : TermOk S Φ Γ c (.u l3))
    (hf : TermOk S Φ Γ f (.pi (.el c) (Ty.el a).tshift))
    (hg : TermOk S Φ Γ g (.pi (.el c) (Ty.el b).tshift)) :
    TmEqOk S Φ Γ (.lift (.cPushout a b c f g))
      (.cPushout (.lift a) (.lift b) (.lift c) f g) (.u (.succ (.lmax l1 (.lmax l2 l3)))) := by
  intro k ρ σ1 σ2 hΦ hΓ l0 R hR
  obtain ⟨_, _, hEq⟩ := semTyAt_u_inj hR
  subst hEq
  let lm := (Lvl.succ (.lmax l1 (.lmax l2 l3))).eval0
  obtain ⟨RA, hRA⟩ := ha hΦ hΓ (semTyAt_u (l := l1.eval0 + 1) (Nat.lt_succ_self l1.eval0))
  obtain ⟨RB, hRB⟩ := hb hΦ hΓ (semTyAt_u (l := l2.eval0 + 1) (Nat.lt_succ_self l2.eval0))
  obtain ⟨RC, hRC⟩ := hc hΦ hΓ (semTyAt_u (l := l3.eval0 + 1) (Nat.lt_succ_self l3.eval0))
  have hRAm : SemTyAt S lm _ _ RA :=
    semTyAt_mono (Nat.le_trans (Nat.le_max_left l1.eval0 _) (Nat.le_succ _)) hRA
  have hRBm : SemTyAt S lm _ _ RB :=
    semTyAt_mono (Nat.le_trans (Nat.le_trans (Nat.le_max_left l2.eval0 l3.eval0) (Nat.le_max_right l1.eval0 _)) (Nat.le_succ _)) hRB
  have hRCm : SemTyAt S lm _ _ RC :=
    semTyAt_mono (Nat.le_trans (Nat.le_trans (Nat.le_max_right l2.eval0 l3.eval0) (Nat.le_max_right l1.eval0 _)) (Nat.le_succ _)) hRC
  have hf' : (ArrowPer RC RA).rel DSub.id _ _ :=
    fun {_} τ _ _ h0 => arrowPer_dsubst_eval hΦ hΓ hRAm hRCm hf τ h0
  have hg' : (ArrowPer RC RB).rel DSub.id _ _ :=
    fun {_} τ _ _ h0 => arrowPer_dsubst_eval hΦ hΓ hRBm hRCm hg τ h0
  have hRA' := semTyAt_step_right (T2 := .el (.lift ((a.dsubst ρ).tsubst σ2))) hRAm fun _ => .el_lift _
  have hRB' := semTyAt_step_right (T2 := .el (.lift ((b.dsubst ρ).tsubst σ2))) hRBm fun _ => .el_lift _
  have hRC' := semTyAt_step_right (T2 := .el (.lift ((c.dsubst ρ).tsubst σ2))) hRCm fun _ => .el_lift _
  exact ⟨PushoutPer S RA RB RC ((f.dsubst ρ).tsubst σ1) ((g.dsubst ρ).tsubst σ1),
    semTyAt_steps_both (semTyAt_pushout hRA' hRB' hRC' hf' hg')
      (fun _ => TySteps.head (.el_lift _) (TySteps.head (.el_cPushout _ _ _ _ _) .refl))
      (fun _ => TySteps.head (.el_cPushout _ _ _ _ _) .refl)⟩

/-! ## 3. Constructors (`inlP`, `inrP`, `glueP`) & Endpoints -/

theorem tmEqOk_inlP_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B C : Ty d n} {f g a a' : Tm d n}
    (ha : TmEqOk S Φ Γ a a' A) :
    TmEqOk S Φ Γ (.inlP a) (.inlP a') (.pushout A B C f g) := by
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨RA, _, _, hRA, _, _, _, _, rfl⟩ := semTyAt_pushout_inj hR
  exact .inlP (ha hΦ hΓ hRA)

theorem tmEqOk_inrP_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B C : Ty d n} {f g b b' : Tm d n}
    (hb : TmEqOk S Φ Γ b b' B) :
    TmEqOk S Φ Γ (.inrP b) (.inrP b') (.pushout A B C f g) := by
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨_, RB, _, _, hRB, _, _, _, rfl⟩ := semTyAt_pushout_inj hR
  exact .inrP (hb hΦ hΓ hRB)

theorem tmEqOk_glueP_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B C : Ty d n} {f f' g g' c c' : Tm d n} {r r' : Dim d}
    (hf : TmEqOk S Φ Γ f f' (.pi C A.tshift))
    (hg : TmEqOk S Φ Γ g g' (.pi C B.tshift))
    (hc : TmEqOk S Φ Γ c c' C)
    (hrr : CofEntails Φ (.ceq r r')) :
    TmEqOk S Φ Γ (.glueP f g c r) (.glueP f' g' c' r') (.pushout A B C f g) := by
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨RA, RB, RC, hRA, hRB, hRC, _, _, rfl⟩ := semTyAt_pushout_inj hR
  have hAv := semTyAt_valid hRA
  have hBv := semTyAt_valid hRB
  have hCv := semTyAt_valid hRC
  have hEq : r.subst ρ = r'.subst ρ := cofEntails_models hrr ρ hΦ
  simp only [Tm.dsubst, Tm.tsubst, ← hEq]
  exact glueP_ok hAv hBv hCv (r.subst ρ)
    (fun {_} τ _ _ h0 => by
      rw [Tm.dsubst_id]
      have h1 := arrowPer_dsubst_eval hΦ hΓ hRA hRC hf τ (hCv.refl_left h0)
      have h2 := arrowPer_dsubst_eval hΦ hΓ hRA hRC hf τ (hCv.sym h0)
      exact hAv.trans h1 (hAv.sym h2))
    (fun {_} τ _ _ h0 => by
      rw [Tm.dsubst_id]
      exact hAv.sym (arrowPer_dsubst_eval hΦ hΓ hRA hRC hf τ (hCv.sym h0)))
    (fun {_} τ _ _ h0 => by
      rw [Tm.dsubst_id]
      have h1 := arrowPer_dsubst_eval hΦ hΓ hRB hRC hg τ (hCv.refl_left h0)
      have h2 := arrowPer_dsubst_eval hΦ hΓ hRB hRC hg τ (hCv.sym h0)
      exact hBv.trans h1 (hBv.sym h2))
    (fun {_} τ _ _ h0 => by
      rw [Tm.dsubst_id]
      exact hBv.sym (arrowPer_dsubst_eval hΦ hΓ hRB hRC hg τ (hCv.sym h0)))
    (hc hΦ hΓ hRC)

theorem tmEqOk_glueP_zero {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B C : Ty d n} {f g c : Tm d n}
    (hf : TermOk S Φ Γ f (.pi C A.tshift))
    (hc : TermOk S Φ Γ c C) :
    TmEqOk S Φ Γ (.glueP f g c .zero) (.inlP (.app f c)) (.pushout A B C f g) := by
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨RA, RB, RC, hRA, hRB, hRC, _, _, rfl⟩ := semTyAt_pushout_inj hR
  have hAv := semTyAt_valid hRA
  have hc12 := hc hΦ hΓ hRC
  have happ : RA.rel DSub.id (.app ((f.dsubst ρ).tsubst σ1) ((c.dsubst ρ).tsubst σ1))
      (.app ((f.dsubst ρ).tsubst σ2) ((c.dsubst ρ).tsubst σ2)) := by
    have h0 := arrowPer_dsubst_eval hΦ hΓ hRA hRC hf DSub.id (by rwa [DSub.comp_id])
    rwa [DSub.comp_id, Tm.dsubst_id, Tm.dsubst_id] at h0
  exact (glueP_zero_eq hAv (hAv.refl_left happ)).trans (.inlP happ)

theorem tmEqOk_glueP_one {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B C : Ty d n} {f g c : Tm d n}
    (hg : TermOk S Φ Γ g (.pi C B.tshift))
    (hc : TermOk S Φ Γ c C) :
    TmEqOk S Φ Γ (.glueP f g c .one) (.inrP (.app g c)) (.pushout A B C f g) := by
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨RA, RB, RC, hRA, hRB, hRC, _, _, rfl⟩ := semTyAt_pushout_inj hR
  have hBv := semTyAt_valid hRB
  have hc12 := hc hΦ hΓ hRC
  have happ : RB.rel DSub.id (.app ((g.dsubst ρ).tsubst σ1) ((c.dsubst ρ).tsubst σ1))
      (.app ((g.dsubst ρ).tsubst σ2) ((c.dsubst ρ).tsubst σ2)) := by
    have h0 := arrowPer_dsubst_eval hΦ hΓ hRB hRC hg DSub.id (by rwa [DSub.comp_id])
    rwa [DSub.comp_id, Tm.dsubst_id, Tm.dsubst_id] at h0
  exact (glueP_one_eq hBv (hBv.refl_left happ)).trans (.inrP happ)

/-! ## 4. Coercion (`coePushout`) & Kan Composition (`com_pushout`) -/

theorem tmEqOk_coePushout_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A A' B B' C C' : Ty (d + 1) n} {f f' g g' : Tm (d + 1) n}
    {r1 r2 r1' r2' : Dim d} {b1 b2 : Tm d n}
    (hA : TyEqOk S Φ.dshift Γ.dshift A A')
    (hB : TyEqOk S Φ.dshift Γ.dshift B B')
    (hC : TyEqOk S Φ.dshift Γ.dshift C C')
    (hf : TmEqOk S Φ.dshift Γ.dshift f f' (.pi C A.tshift))
    (hg : TmEqOk S Φ.dshift Γ.dshift g g' (.pi C B.tshift))
    (hrr : CofEntails Φ (.ceq r1 r2)) (hrr' : CofEntails Φ (.ceq r1' r2'))
    (hb : TmEqOk S Φ Γ b1 b2 (.pushout (A.dsubst1 r1) (B.dsubst1 r1) (C.dsubst1 r1) (f.dsubst1 r1) (g.dsubst1 r1))) :
    TmEqOk S Φ Γ (.coePushout A B C f g r1 r1' b1) (.coePushout A' B' C' f' g' r2 r2' b2)
      (.pushout (A.dsubst1 r1') (B.dsubst1 r1') (C.dsubst1 r1') (f.dsubst1 r1') (g.dsubst1 r1')) := by
  have hAA := tyEqOk_refl_left hA
  have hBB := tyEqOk_refl_left hB
  have hCC := tyEqOk_refl_left hC
  have hff : TermOk S Φ.dshift Γ.dshift f (.pi C A.tshift) := tmEqOk_refl_left hf
  have hgg : TermOk S Φ.dshift Γ.dshift g (.pi C B.tshift) := tmEqOk_refl_left hg
  obtain ⟨lA, hA⟩ := hA; obtain ⟨lA1, hAA⟩ := hAA
  obtain ⟨lB, hB⟩ := hB; obtain ⟨lB1, hBB⟩ := hBB
  obtain ⟨lC, hC⟩ := hC; obtain ⟨lC1, hCC⟩ := hCC
  let lm := max (max lA lA1) (max (max lB lB1) (max lC lC1))
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  have hΦd := faceSat_dshift_lift hΦ
  have hΓd := ctxRel_dshift_lift hΓ
  obtain ⟨RA, hRA⟩ := hA hΦd hΓd; obtain ⟨RA1, hRA1⟩ := hAA hΦd hΓd
  obtain ⟨RB, hRB⟩ := hB hΦd hΓd; obtain ⟨RB1, hRB1⟩ := hBB hΦd hΓd
  obtain ⟨RC, hRC⟩ := hC hΦd hΓd; obtain ⟨RC1, hRC1⟩ := hCC hΦd hΓd
  have hRAm : SemTyAt S lm _ _ RA := semTyAt_mono (l2 := lm) (by omega) hRA
  have hRA1m : SemTyAt S lm _ _ RA1 := semTyAt_mono (l2 := lm) (by omega) hRA1
  have hRBm : SemTyAt S lm _ _ RB := semTyAt_mono (l2 := lm) (by omega) hRB
  have hRB1m : SemTyAt S lm _ _ RB1 := semTyAt_mono (l2 := lm) (by omega) hRB1
  have hRCm : SemTyAt S lm _ _ RC := semTyAt_mono (l2 := lm) (by omega) hRC
  have hRC1m : SemTyAt S lm _ _ RC1 := semTyAt_mono (l2 := lm) (by omega) hRC1
  rw [semTyAt_unique_left hRA1m hRAm] at hRA1m
  rw [semTyAt_unique_left hRB1m hRBm] at hRB1m
  rw [semTyAt_unique_left hRC1m hRCm] at hRC1m
  have hAv := semTyAt_valid hRAm
  have hBv := semTyAt_valid hRBm
  have hCv := semTyAt_valid hRCm
  have hf11 : (ArrowPer RC RA).rel DSub.id _ _ :=
    fun {_} τ _ _ h0 => arrowPer_dsubst_eval hΦd hΓd hRA1m hRC1m hff τ h0
  have hg11 : (ArrowPer RC RB).rel DSub.id _ _ :=
    fun {_} τ _ _ h0 => arrowPer_dsubst_eval hΦd hΓd hRB1m hRC1m hgg τ h0
  have hP1 := semTyAt_pushout hRA1m hRB1m hRC1m hf11 hg11
  have hPr1 : SemTyAt S lm
      (((Ty.pushout (A.dsubst1 r1) (B.dsubst1 r1) (C.dsubst1 r1) (f.dsubst1 r1) (g.dsubst1 r1)).dsubst ρ).tsubst σ1)
      (((Ty.pushout (A.dsubst1 r1) (B.dsubst1 r1) (C.dsubst1 r1) (f.dsubst1 r1) (g.dsubst1 r1)).dsubst ρ).tsubst σ2)
      ((PushoutPer S RA RB RC ((f.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1))
        ((g.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1))).res (DSub.single (r1.subst ρ))) := by
    rw [ty_eval_pushout_dsubst1, ty_eval_pushout_dsubst1]
    exact semTyAt_dsubst (DSub.single (r1.subst ρ)) hP1
  have hPr1' : SemTyAt S lm
      (((Ty.pushout (A.dsubst1 r1') (B.dsubst1 r1') (C.dsubst1 r1') (f.dsubst1 r1') (g.dsubst1 r1')).dsubst ρ).tsubst σ1)
      (((Ty.pushout (A.dsubst1 r1') (B.dsubst1 r1') (C.dsubst1 r1') (f.dsubst1 r1') (g.dsubst1 r1')).dsubst ρ).tsubst σ2)
      ((PushoutPer S RA RB RC ((f.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1))
        ((g.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1))).res (DSub.single (r1'.subst ρ))) := by
    rw [ty_eval_pushout_dsubst1, ty_eval_pushout_dsubst1]
    exact semTyAt_dsubst (DSub.single (r1'.subst ρ)) hP1
  have hREq : R = (PushoutPer S RA RB RC ((f.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1))
      ((g.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1))).res (DSub.single (r1'.subst ρ)) :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lm) hR)
      (semTyAt_mono (Nat.le_max_right l lm) hPr1')
  subst R
  have hb' : PushoutRel S RA RB RC ((f.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1))
      ((g.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1)) (DSub.single (r1.subst ρ))
      ((b1.dsubst ρ).tsubst σ1) ((b2.dsubst ρ).tsubst σ2) := by
    have h0 := hb hΦ hΓ hPr1
    rwa [CubPer.res_rel, DSub.id_comp] at h0
  have hEq1 : r1.subst ρ = r2.subst ρ := cofEntails_models hrr ρ hΦ
  have hEq2 : r1'.subst ρ = r2'.subst ρ := cofEntails_models hrr' ρ hΦ
  simp only [Tm.dsubst, Tm.tsubst, Ty.dsubst, Ty.tsubst, ← hEq1, ← hEq2]
  have hRes := coePushout_ok hRAm (semTyAt_kanTy lm hRAm) hRBm (semTyAt_kanTy lm hRBm)
    hRCm (semTyAt_kanTy lm hRCm) (σ := DSub.id)
    (by simpa only [Ty.dsubst_id, CubPer.res_id] using semTyAt_refl_left hRAm)
    (by simpa only [Ty.dsubst_id, CubPer.res_id] using semTyAt_refl_right hRAm)
    (by simpa only [Ty.dsubst_id, CubPer.res_id] using semTyAt_refl_left hRBm)
    (by simpa only [Ty.dsubst_id, CubPer.res_id] using semTyAt_refl_right hRBm)
    (by simpa only [Ty.dsubst_id, CubPer.res_id] using semTyAt_refl_left hRCm)
    (by simpa only [Ty.dsubst_id, CubPer.res_id] using semTyAt_refl_right hRCm)
    (fun {_} τ _ _ h0 => by
      rw [Tm.dsubst_id]
      have h1 := arrowPer_dsubst_eval hΦd hΓd hRA1m hRC1m hf τ (hCv.refl_left h0)
      have h2 := arrowPer_dsubst_eval hΦd hΓd hRA1m hRC1m hf τ (hCv.sym h0)
      exact hAv.trans h1 (hAv.sym h2))
    (fun {_} τ _ _ h0 => by
      rw [Tm.dsubst_id]
      exact hAv.sym (arrowPer_dsubst_eval hΦd hΓd hRA1m hRC1m hf τ (hCv.sym h0)))
    (fun {_} τ _ _ h0 => by
      rw [Tm.dsubst_id]
      have h1 := arrowPer_dsubst_eval hΦd hΓd hRB1m hRC1m hg τ (hCv.refl_left h0)
      have h2 := arrowPer_dsubst_eval hΦd hΓd hRB1m hRC1m hg τ (hCv.sym h0)
      exact hBv.trans h1 (hBv.sym h2))
    (fun {_} τ _ _ h0 => by
      rw [Tm.dsubst_id]
      exact hBv.sym (arrowPer_dsubst_eval hΦd hΓd hRB1m hRC1m hg τ (hCv.sym h0)))
    (r1.subst ρ) (r1'.subst ρ) (by rwa [DSub.comp_id])
  rw [DSub.comp_id] at hRes
  rw [CubPer.res_rel, DSub.id_comp]
  exact hRes

theorem tmEqOk_coePushout_refl {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B C : Ty (d + 1) n} {f g : Tm (d + 1) n} {r r' : Dim d} {b : Tm d n}
    (hrr : CofEntails Φ (.ceq r r'))
    (hA : TyOk S Φ.dshift Γ.dshift A) (hB : TyOk S Φ.dshift Γ.dshift B) (hC : TyOk S Φ.dshift Γ.dshift C)
    (hf : TermOk S Φ.dshift Γ.dshift f (.pi C A.tshift))
    (hg : TermOk S Φ.dshift Γ.dshift g (.pi C B.tshift))
    (hb : TermOk S Φ Γ b (.pushout (A.dsubst1 r) (B.dsubst1 r) (C.dsubst1 r) (f.dsubst1 r) (g.dsubst1 r))) :
    TmEqOk S Φ Γ (.coePushout A B C f g r r' b) b
      (.pushout (A.dsubst1 r') (B.dsubst1 r') (C.dsubst1 r') (f.dsubst1 r') (g.dsubst1 r')) := by
  obtain ⟨lA, hA⟩ := hA; obtain ⟨lB, hB⟩ := hB; obtain ⟨lC, hC⟩ := hC
  let lm := max lA (max lB lC)
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  have hRv := semTyAt_valid hR
  have hEq : r.subst ρ = r'.subst ρ := cofEntails_models hrr ρ hΦ
  have hR_r : SemTyAt S l
      (((Ty.pushout (A.dsubst1 r) (B.dsubst1 r) (C.dsubst1 r) (f.dsubst1 r) (g.dsubst1 r)).dsubst ρ).tsubst σ1)
      (((Ty.pushout (A.dsubst1 r) (B.dsubst1 r) (C.dsubst1 r) (f.dsubst1 r) (g.dsubst1 r)).dsubst ρ).tsubst σ2) R := by
    simpa only [Ty.dsubst, Ty.tsubst, ty_eval_dsubst1, tm_eval_dsubst1, hEq] using hR
  have hb12 := hb hΦ hΓ hR_r
  have hΦd := faceSat_dshift_lift hΦ
  have hΓ1d := ctxRel_dshift_lift (ctxRel_refl_left hΓ)
  obtain ⟨RA, hRA⟩ := hA hΦd hΓ1d
  obtain ⟨RB, hRB⟩ := hB hΦd hΓ1d
  obtain ⟨RC, hRC⟩ := hC hΦd hΓ1d
  have hRAm : SemTyAt S lm _ _ RA := semTyAt_mono (l2 := lm) (by omega) hRA
  have hRBm : SemTyAt S lm _ _ RB := semTyAt_mono (l2 := lm) (by omega) hRB
  have hRCm : SemTyAt S lm _ _ RC := semTyAt_mono (l2 := lm) (by omega) hRC
  have hf1 : (ArrowPer RC RA).rel DSub.id _ _ :=
    fun {_} τ _ _ h0 => arrowPer_dsubst_eval hΦd hΓ1d hRAm hRCm hf τ h0
  have hg1 : (ArrowPer RC RB).rel DSub.id _ _ :=
    fun {_} τ _ _ h0 => arrowPer_dsubst_eval hΦd hΓ1d hRBm hRCm hg τ h0
  have hP1 := semTyAt_pushout hRAm hRBm hRCm hf1 hg1
  have hPr' : SemTyAt S lm
      (((Ty.pushout (A.dsubst1 r') (B.dsubst1 r') (C.dsubst1 r') (f.dsubst1 r') (g.dsubst1 r')).dsubst ρ).tsubst σ1)
      (((Ty.pushout (A.dsubst1 r') (B.dsubst1 r') (C.dsubst1 r') (f.dsubst1 r') (g.dsubst1 r')).dsubst ρ).tsubst σ1)
      ((PushoutPer S RA RB RC ((f.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1))
        ((g.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1))).res (DSub.single (r'.subst ρ))) := by
    rw [ty_eval_pushout_dsubst1]
    exact semTyAt_dsubst (DSub.single (r'.subst ρ)) hP1
  have hREq : R = (PushoutPer S RA RB RC ((f.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1))
      ((g.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1))).res (DSub.single (r'.subst ρ)) :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lm) (semTyAt_refl_left hR))
      (semTyAt_mono (Nat.le_max_right l lm) hPr')
  subst R
  have hb11 : PushoutRel S RA RB RC ((f.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1))
      ((g.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1)) (DSub.single (r'.subst ρ))
      ((b.dsubst ρ).tsubst σ1) ((b.dsubst ρ).tsubst σ1) := by
    have h0 := hRv.refl_left hb12
    rwa [CubPer.res_rel, DSub.id_comp] at h0
  have hCoe := coePushout_refl_eq (semTyAt_valid hRAm) (semTyAt_valid hRBm) (semTyAt_valid hRCm)
    (σ := DSub.id)
    (A := (A.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1))
    (B := (B.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1))
    (C := (C.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1))
    (f0 := (f.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1))
    (g0 := (g.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1))
    hEq (by rwa [DSub.comp_id])
  rw [DSub.comp_id] at hCoe
  have hCoe' : ((PushoutPer S RA RB RC ((f.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1))
      ((g.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1))).res (DSub.single (r'.subst ρ))).rel DSub.id
      (((Tm.coePushout A B C f g r r' b).dsubst ρ).tsubst σ1) ((b.dsubst ρ).tsubst σ1) := by
    rw [CubPer.res_rel, DSub.id_comp]
    exact hCoe
  exact hRv.trans hCoe' hb12

theorem tmEqOk_coePushout_inlP {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B C : Ty (d + 1) n} {f g : Tm (d + 1) n} {r r' : Dim d} {a : Tm d n}
    (hA : TyOk S Φ.dshift Γ.dshift A) (hB : TyOk S Φ.dshift Γ.dshift B) (hC : TyOk S Φ.dshift Γ.dshift C)
    (hf : TermOk S Φ.dshift Γ.dshift f (.pi C A.tshift))
    (hg : TermOk S Φ.dshift Γ.dshift g (.pi C B.tshift))
    (ha : TermOk S Φ Γ a (A.dsubst1 r)) :
    TmEqOk S Φ Γ (.coePushout A B C f g r r' (.inlP a)) (.inlP (Tm.coe A r r' a))
      (.pushout (A.dsubst1 r') (B.dsubst1 r') (C.dsubst1 r') (f.dsubst1 r') (g.dsubst1 r')) := by
  have hCong : TermOk S Φ Γ (.coePushout A B C f g r r' (.inlP a))
      (.pushout (A.dsubst1 r') (B.dsubst1 r') (C.dsubst1 r') (f.dsubst1 r') (g.dsubst1 r')) :=
    tmEqOk_coePushout_cong hA hB hC hf hg (CofEntails.refl r) (CofEntails.refl r') (tmEqOk_inlP_cong ha)
  obtain ⟨lA, hA⟩ := hA; obtain ⟨lB, hB⟩ := hB; obtain ⟨lC, hC⟩ := hC
  let lm := max lA (max lB lC)
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  have hRv := semTyAt_valid hR
  have h12 := hCong hΦ hΓ hR
  have hΓ2 := ctxRel_refl_right hΓ
  have hΦd := faceSat_dshift_lift hΦ
  have hΓ2d := ctxRel_dshift_lift hΓ2
  obtain ⟨RA, hRA⟩ := hA hΦd hΓ2d
  obtain ⟨RB, hRB⟩ := hB hΦd hΓ2d
  obtain ⟨RC, hRC⟩ := hC hΦd hΓ2d
  have hRAm : SemTyAt S lm _ _ RA := semTyAt_mono (l2 := lm) (by omega) hRA
  have hRBm : SemTyAt S lm _ _ RB := semTyAt_mono (l2 := lm) (by omega) hRB
  have hRCm : SemTyAt S lm _ _ RC := semTyAt_mono (l2 := lm) (by omega) hRC
  have hf2 : (ArrowPer RC RA).rel DSub.id _ _ :=
    fun {_} τ _ _ h0 => arrowPer_dsubst_eval hΦd hΓ2d hRAm hRCm hf τ h0
  have hg2 : (ArrowPer RC RB).rel DSub.id _ _ :=
    fun {_} τ _ _ h0 => arrowPer_dsubst_eval hΦd hΓ2d hRBm hRCm hg τ h0
  have hP2 := semTyAt_pushout hRAm hRBm hRCm hf2 hg2
  have hPr' : SemTyAt S lm
      (((Ty.pushout (A.dsubst1 r') (B.dsubst1 r') (C.dsubst1 r') (f.dsubst1 r') (g.dsubst1 r')).dsubst ρ).tsubst σ2)
      (((Ty.pushout (A.dsubst1 r') (B.dsubst1 r') (C.dsubst1 r') (f.dsubst1 r') (g.dsubst1 r')).dsubst ρ).tsubst σ2)
      ((PushoutPer S RA RB RC ((f.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
        ((g.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))).res (DSub.single (r'.subst ρ))) := by
    rw [ty_eval_pushout_dsubst1]
    exact semTyAt_dsubst (DSub.single (r'.subst ρ)) hP2
  have hREq : R = (PushoutPer S RA RB RC ((f.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
      ((g.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))).res (DSub.single (r'.subst ρ)) :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lm) (semTyAt_refl_right hR))
      (semTyAt_mono (Nat.le_max_right l lm) hPr')
  subst R
  have hRAr : SemTyAt S lm (((A.dsubst1 r).dsubst ρ).tsubst σ2) (((A.dsubst1 r).dsubst ρ).tsubst σ2)
      (RA.res (DSub.single (r.subst ρ))) := by
    rw [ty_eval_dsubst1]; exact semTyAt_dsubst (DSub.single (r.subst ρ)) hRAm
  have ha2 : RA.rel (DSub.single (r.subst ρ)) ((a.dsubst ρ).tsubst σ2) ((a.dsubst ρ).tsubst σ2) := by
    simpa only [CubPer.res_rel, DSub.id_comp] using ha hΦ hΓ2 hRAr
  have hEq2 := coePushout_inlP_eq (RB := RB) (RC := RC)
    (f := (f.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
    (g := (g.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
    hRAm (semTyAt_kanTy lm hRAm) (σ := DSub.id)
    (B := (B.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
    (C := (C.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
    (f0 := (f.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
    (g0 := (g.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
    (by simpa only [Ty.dsubst_id, CubPer.res_id] using hRAm)
    (r.subst ρ) (r'.subst ρ) (by rwa [DSub.comp_id])
  rw [DSub.comp_id] at hEq2
  have hEq2' : ((PushoutPer S RA RB RC ((f.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
      ((g.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))).res (DSub.single (r'.subst ρ))).rel DSub.id
      (((Tm.coePushout A B C f g r r' (.inlP a)).dsubst ρ).tsubst σ2)
      (((Tm.inlP (Tm.coe A r r' a)).dsubst ρ).tsubst σ2) := by
    rw [CubPer.res_rel, DSub.id_comp]
    simp only [Tm.dsubst, Tm.tsubst, Ty.dsubst, Ty.tsubst, Tm.coe, Cof.dsubst]
    exact hEq2
  exact hRv.trans h12 hEq2'

theorem tmEqOk_coePushout_inrP {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B C : Ty (d + 1) n} {f g : Tm (d + 1) n} {r r' : Dim d} {b : Tm d n}
    (hA : TyOk S Φ.dshift Γ.dshift A) (hB : TyOk S Φ.dshift Γ.dshift B) (hC : TyOk S Φ.dshift Γ.dshift C)
    (hf : TermOk S Φ.dshift Γ.dshift f (.pi C A.tshift))
    (hg : TermOk S Φ.dshift Γ.dshift g (.pi C B.tshift))
    (hb : TermOk S Φ Γ b (B.dsubst1 r)) :
    TmEqOk S Φ Γ (.coePushout A B C f g r r' (.inrP b)) (.inrP (Tm.coe B r r' b))
      (.pushout (A.dsubst1 r') (B.dsubst1 r') (C.dsubst1 r') (f.dsubst1 r') (g.dsubst1 r')) := by
  have hCong : TermOk S Φ Γ (.coePushout A B C f g r r' (.inrP b))
      (.pushout (A.dsubst1 r') (B.dsubst1 r') (C.dsubst1 r') (f.dsubst1 r') (g.dsubst1 r')) :=
    tmEqOk_coePushout_cong hA hB hC hf hg (CofEntails.refl r) (CofEntails.refl r') (tmEqOk_inrP_cong hb)
  obtain ⟨lA, hA⟩ := hA; obtain ⟨lB, hB⟩ := hB; obtain ⟨lC, hC⟩ := hC
  let lm := max lA (max lB lC)
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  have hRv := semTyAt_valid hR
  have h12 := hCong hΦ hΓ hR
  have hΓ2 := ctxRel_refl_right hΓ
  have hΦd := faceSat_dshift_lift hΦ
  have hΓ2d := ctxRel_dshift_lift hΓ2
  obtain ⟨RA, hRA⟩ := hA hΦd hΓ2d
  obtain ⟨RB, hRB⟩ := hB hΦd hΓ2d
  obtain ⟨RC, hRC⟩ := hC hΦd hΓ2d
  have hRAm : SemTyAt S lm _ _ RA := semTyAt_mono (l2 := lm) (by omega) hRA
  have hRBm : SemTyAt S lm _ _ RB := semTyAt_mono (l2 := lm) (by omega) hRB
  have hRCm : SemTyAt S lm _ _ RC := semTyAt_mono (l2 := lm) (by omega) hRC
  have hf2 : (ArrowPer RC RA).rel DSub.id _ _ :=
    fun {_} τ _ _ h0 => arrowPer_dsubst_eval hΦd hΓ2d hRAm hRCm hf τ h0
  have hg2 : (ArrowPer RC RB).rel DSub.id _ _ :=
    fun {_} τ _ _ h0 => arrowPer_dsubst_eval hΦd hΓ2d hRBm hRCm hg τ h0
  have hP2 := semTyAt_pushout hRAm hRBm hRCm hf2 hg2
  have hPr' : SemTyAt S lm
      (((Ty.pushout (A.dsubst1 r') (B.dsubst1 r') (C.dsubst1 r') (f.dsubst1 r') (g.dsubst1 r')).dsubst ρ).tsubst σ2)
      (((Ty.pushout (A.dsubst1 r') (B.dsubst1 r') (C.dsubst1 r') (f.dsubst1 r') (g.dsubst1 r')).dsubst ρ).tsubst σ2)
      ((PushoutPer S RA RB RC ((f.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
        ((g.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))).res (DSub.single (r'.subst ρ))) := by
    rw [ty_eval_pushout_dsubst1]
    exact semTyAt_dsubst (DSub.single (r'.subst ρ)) hP2
  have hREq : R = (PushoutPer S RA RB RC ((f.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
      ((g.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))).res (DSub.single (r'.subst ρ)) :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lm) (semTyAt_refl_right hR))
      (semTyAt_mono (Nat.le_max_right l lm) hPr')
  subst R
  have hRBr : SemTyAt S lm (((B.dsubst1 r).dsubst ρ).tsubst σ2) (((B.dsubst1 r).dsubst ρ).tsubst σ2)
      (RB.res (DSub.single (r.subst ρ))) := by
    rw [ty_eval_dsubst1]; exact semTyAt_dsubst (DSub.single (r.subst ρ)) hRBm
  have hb2 : RB.rel (DSub.single (r.subst ρ)) ((b.dsubst ρ).tsubst σ2) ((b.dsubst ρ).tsubst σ2) := by
    simpa only [CubPer.res_rel, DSub.id_comp] using hb hΦ hΓ2 hRBr
  have hEq2 := coePushout_inrP_eq (RA := RA) (RC := RC)
    (f := (f.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
    (g := (g.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
    hRBm (semTyAt_kanTy lm hRBm) (σ := DSub.id)
    (A := (A.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
    (C := (C.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
    (f0 := (f.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
    (g0 := (g.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
    (by simpa only [Ty.dsubst_id, CubPer.res_id] using hRBm)
    (r.subst ρ) (r'.subst ρ) (by rwa [DSub.comp_id])
  rw [DSub.comp_id] at hEq2
  have hEq2' : ((PushoutPer S RA RB RC ((f.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
      ((g.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))).res (DSub.single (r'.subst ρ))).rel DSub.id
      (((Tm.coePushout A B C f g r r' (.inrP b)).dsubst ρ).tsubst σ2)
      (((Tm.inrP (Tm.coe B r r' b)).dsubst ρ).tsubst σ2) := by
    rw [CubPer.res_rel, DSub.id_comp]
    simp only [Tm.dsubst, Tm.tsubst, Ty.dsubst, Ty.tsubst, Tm.coe, Cof.dsubst]
    exact hEq2
  exact hRv.trans h12 hEq2'

theorem tmEqOk_coePushout_glueP {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B C : Ty (d + 1) n} {f g : Tm (d + 1) n} {r r' s : Dim d} {c : Tm d n}
    (hA : TyOk S Φ.dshift Γ.dshift A) (hB : TyOk S Φ.dshift Γ.dshift B) (hC : TyOk S Φ.dshift Γ.dshift C)
    (hf : TermOk S Φ.dshift Γ.dshift f (.pi C A.tshift))
    (hg : TermOk S Φ.dshift Γ.dshift g (.pi C B.tshift))
    (hc : TermOk S Φ Γ c (C.dsubst1 r)) :
    TmEqOk S Φ Γ (.coePushout A B C f g r r' (.glueP (f.dsubst1 r) (g.dsubst1 r) c s))
      (coePushoutGlueReduct A B C f g r r' c s)
      (.pushout (A.dsubst1 r') (B.dsubst1 r') (C.dsubst1 r') (f.dsubst1 r') (g.dsubst1 r')) := by
  have hfr : TermOk S Φ Γ (f.dsubst1 r) (.pi (C.dsubst1 r) (A.dsubst1 r).tshift) :=
    termOk_arrow_dsubst1 r hA hC hf
  have hgr : TermOk S Φ Γ (g.dsubst1 r) (.pi (C.dsubst1 r) (B.dsubst1 r).tshift) :=
    termOk_arrow_dsubst1 r hB hC hg
  have hCong : TermOk S Φ Γ (.coePushout A B C f g r r' (.glueP (f.dsubst1 r) (g.dsubst1 r) c s))
      (.pushout (A.dsubst1 r') (B.dsubst1 r') (C.dsubst1 r') (f.dsubst1 r') (g.dsubst1 r')) :=
    tmEqOk_coePushout_cong hA hB hC hf hg (CofEntails.refl r) (CofEntails.refl r')
      (tmEqOk_glueP_cong hfr hgr hc (CofEntails.refl s))
  obtain ⟨lA, hA⟩ := hA; obtain ⟨lB, hB⟩ := hB; obtain ⟨lC, hC⟩ := hC
  let lm := max lA (max lB lC)
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  have hRv := semTyAt_valid hR
  have h12 := hCong hΦ hΓ hR
  have hΓ2 := ctxRel_refl_right hΓ
  have hΦd := faceSat_dshift_lift hΦ
  have hΓ2d := ctxRel_dshift_lift hΓ2
  obtain ⟨RA, hRA⟩ := hA hΦd hΓ2d
  obtain ⟨RB, hRB⟩ := hB hΦd hΓ2d
  obtain ⟨RC, hRC⟩ := hC hΦd hΓ2d
  have hRAm : SemTyAt S lm _ _ RA := semTyAt_mono (l2 := lm) (by omega) hRA
  have hRBm : SemTyAt S lm _ _ RB := semTyAt_mono (l2 := lm) (by omega) hRB
  have hRCm : SemTyAt S lm _ _ RC := semTyAt_mono (l2 := lm) (by omega) hRC
  have hf2 : (ArrowPer RC RA).rel DSub.id _ _ :=
    fun {_} τ _ _ h0 => arrowPer_dsubst_eval hΦd hΓ2d hRAm hRCm hf τ h0
  have hg2 : (ArrowPer RC RB).rel DSub.id _ _ :=
    fun {_} τ _ _ h0 => arrowPer_dsubst_eval hΦd hΓ2d hRBm hRCm hg τ h0
  have hP2 := semTyAt_pushout hRAm hRBm hRCm hf2 hg2
  have hPr' : SemTyAt S lm
      (((Ty.pushout (A.dsubst1 r') (B.dsubst1 r') (C.dsubst1 r') (f.dsubst1 r') (g.dsubst1 r')).dsubst ρ).tsubst σ2)
      (((Ty.pushout (A.dsubst1 r') (B.dsubst1 r') (C.dsubst1 r') (f.dsubst1 r') (g.dsubst1 r')).dsubst ρ).tsubst σ2)
      ((PushoutPer S RA RB RC ((f.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
        ((g.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))).res (DSub.single (r'.subst ρ))) := by
    rw [ty_eval_pushout_dsubst1]
    exact semTyAt_dsubst (DSub.single (r'.subst ρ)) hP2
  have hREq : R = (PushoutPer S RA RB RC ((f.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
      ((g.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))).res (DSub.single (r'.subst ρ)) :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lm) (semTyAt_refl_right hR))
      (semTyAt_mono (Nat.le_max_right l lm) hPr')
  subst R
  have hRCr : SemTyAt S lm (((C.dsubst1 r).dsubst ρ).tsubst σ2) (((C.dsubst1 r).dsubst ρ).tsubst σ2)
      (RC.res (DSub.single (r.subst ρ))) := by
    rw [ty_eval_dsubst1]; exact semTyAt_dsubst (DSub.single (r.subst ρ)) hRCm
  have hc2 : RC.rel (DSub.single (r.subst ρ)) ((c.dsubst ρ).tsubst σ2) ((c.dsubst ρ).tsubst σ2) := by
    simpa only [CubPer.res_rel, DSub.id_comp] using hc hΦ hΓ2 hRCr
  have hEq2 := coePushout_glueP_eq
    hRAm (semTyAt_kanTy lm hRAm) hRBm (semTyAt_kanTy lm hRBm) hRCm (semTyAt_kanTy lm hRCm)
    (σ := DSub.id)
    (by simpa only [Ty.dsubst_id, CubPer.res_id] using hRAm)
    (by simpa only [Ty.dsubst_id, CubPer.res_id] using hRBm)
    (by simpa only [Ty.dsubst_id, CubPer.res_id] using hRCm)
    (fun {_} τ _ _ h0 => by rw [Tm.dsubst_id]; exact hf2 τ _ _ h0)
    (fun {_} τ _ _ h0 => by rw [Tm.dsubst_id]; exact hg2 τ _ _ h0)
    (r.subst ρ) (r'.subst ρ) (s.subst ρ)
    (f0 := ((f.dsubst1 r).dsubst ρ).tsubst σ2)
    (g0 := ((g.dsubst1 r).dsubst ρ).tsubst σ2)
    (fun {_} τ _ _ h0 => by
      have h1 := hf2 (DSub.comp τ (DSub.single (r.subst ρ))) _ _
        (by simpa only [DSub.comp_id, DSub.comp_assoc] using h0)
      rw [tm_eval_dsubst1]
      simpa only [DSub.comp_id, DSub.comp_assoc, Tm.dsubst1, Tm.dsubst_comp] using h1)
    (fun {_} τ _ _ h0 => by
      have h1 := hg2 (DSub.comp τ (DSub.single (r.subst ρ))) _ _
        (by simpa only [DSub.comp_id, DSub.comp_assoc] using h0)
      rw [tm_eval_dsubst1]
      simpa only [DSub.comp_id, DSub.comp_assoc, Tm.dsubst1, Tm.dsubst_comp] using h1)
    (by rwa [DSub.comp_id])
  rw [DSub.comp_id] at hEq2
  have hEq2' : ((PushoutPer S RA RB RC ((f.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
      ((g.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))).res (DSub.single (r'.subst ρ))).rel DSub.id
      (((Tm.coePushout A B C f g r r' (.glueP (f.dsubst1 r) (g.dsubst1 r) c s)).dsubst ρ).tsubst σ2)
      (((coePushoutGlueReduct A B C f g r r' c s).dsubst ρ).tsubst σ2) := by
    rw [coePushoutGlueReduct_dsubst, coePushoutGlueReduct_tsubst, CubPer.res_rel, DSub.id_comp]
    exact hEq2
  exact hRv.trans h12 hEq2'

theorem tmEqOk_coePushout_fhcom {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B C : Ty (d + 1) n} {f g : Tm (d + 1) n} {r r' s s' : Dim d} {ψ : Cof d}
    {v : Tm (d + 1) n} {c : Tm d n}
    (hA : TyOk S Φ.dshift Γ.dshift A) (hB : TyOk S Φ.dshift Γ.dshift B) (hC : TyOk S Φ.dshift Γ.dshift C)
    (hf : TermOk S Φ.dshift Γ.dshift f (.pi C A.tshift))
    (hg : TermOk S Φ.dshift Γ.dshift g (.pi C B.tshift))
    (hv : TermOk S (ψ.dshift :: Φ.dshift) Γ.dshift v
      (.pushout (A.dsubst1 r).dshift (B.dsubst1 r).dshift (C.dsubst1 r).dshift
        (f.dsubst1 r).dshift (g.dsubst1 r).dshift))
    (hc : TermOk S Φ Γ c (.pushout (A.dsubst1 r) (B.dsubst1 r) (C.dsubst1 r) (f.dsubst1 r) (g.dsubst1 r)))
    (hbd : TmEqOk S (ψ :: Φ) Γ (v.dsubst1 s) c
      (.pushout (A.dsubst1 r) (B.dsubst1 r) (C.dsubst1 r) (f.dsubst1 r) (g.dsubst1 r))) :
    TmEqOk S Φ Γ (.coePushout A B C f g r r'
        (.fhcom (.pushout (A.dsubst1 r) (B.dsubst1 r) (C.dsubst1 r) (f.dsubst1 r) (g.dsubst1 r)) s s' ψ v c))
      (coePushoutFhcomReduct A B C f g r r' s s' ψ v c)
      (.pushout (A.dsubst1 r') (B.dsubst1 r') (C.dsubst1 r') (f.dsubst1 r') (g.dsubst1 r')) := by
  have hfr : TermOk S Φ Γ (f.dsubst1 r) (.pi (C.dsubst1 r) (A.dsubst1 r).tshift) :=
    termOk_arrow_dsubst1 r hA hC hf
  have hgr : TermOk S Φ Γ (g.dsubst1 r) (.pi (C.dsubst1 r) (B.dsubst1 r).tshift) :=
    termOk_arrow_dsubst1 r hB hC hg
  have hFh : TermOk S Φ Γ
      (.fhcom (.pushout (A.dsubst1 r) (B.dsubst1 r) (C.dsubst1 r) (f.dsubst1 r) (g.dsubst1 r)) s s' ψ v c)
      (.pushout (A.dsubst1 r) (B.dsubst1 r) (C.dsubst1 r) (f.dsubst1 r) (g.dsubst1 r)) :=
    tmEqOk_fhcom_cong rfl rfl (tyEqOk_pushout (tyOk_dsubst1 r hA) (tyOk_dsubst1 r hB) (tyOk_dsubst1 r hC) hfr hgr)
      (CofEntails.refl s) (CofEntails.refl s') ⟨CofEntails.head _ _, CofEntails.head _ _⟩ hv hc hbd
  have hCong : TermOk S Φ Γ (.coePushout A B C f g r r'
        (.fhcom (.pushout (A.dsubst1 r) (B.dsubst1 r) (C.dsubst1 r) (f.dsubst1 r) (g.dsubst1 r)) s s' ψ v c))
      (.pushout (A.dsubst1 r') (B.dsubst1 r') (C.dsubst1 r') (f.dsubst1 r') (g.dsubst1 r')) :=
    tmEqOk_coePushout_cong hA hB hC hf hg (CofEntails.refl r) (CofEntails.refl r') hFh
  obtain ⟨lA, hA⟩ := hA; obtain ⟨lB, hB⟩ := hB; obtain ⟨lC, hC⟩ := hC
  let lm := max lA (max lB lC)
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  have hRv := semTyAt_valid hR
  have h12 := hCong hΦ hΓ hR
  have hΓ2 := ctxRel_refl_right hΓ
  have hΦd := faceSat_dshift_lift hΦ
  have hΓ2d := ctxRel_dshift_lift hΓ2
  obtain ⟨RA, hRA⟩ := hA hΦd hΓ2d
  obtain ⟨RB, hRB⟩ := hB hΦd hΓ2d
  obtain ⟨RC, hRC⟩ := hC hΦd hΓ2d
  have hRAm : SemTyAt S lm _ _ RA := semTyAt_mono (l2 := lm) (by omega) hRA
  have hRBm : SemTyAt S lm _ _ RB := semTyAt_mono (l2 := lm) (by omega) hRB
  have hRCm : SemTyAt S lm _ _ RC := semTyAt_mono (l2 := lm) (by omega) hRC
  have hf2 : (ArrowPer RC RA).rel DSub.id _ _ :=
    fun {_} τ _ _ h0 => arrowPer_dsubst_eval hΦd hΓ2d hRAm hRCm hf τ h0
  have hg2 : (ArrowPer RC RB).rel DSub.id _ _ :=
    fun {_} τ _ _ h0 => arrowPer_dsubst_eval hΦd hΓ2d hRBm hRCm hg τ h0
  have hP2 := semTyAt_pushout hRAm hRBm hRCm hf2 hg2
  have hPr : SemTyAt S lm
      (((Ty.pushout (A.dsubst1 r) (B.dsubst1 r) (C.dsubst1 r) (f.dsubst1 r) (g.dsubst1 r)).dsubst ρ).tsubst σ2)
      (((Ty.pushout (A.dsubst1 r) (B.dsubst1 r) (C.dsubst1 r) (f.dsubst1 r) (g.dsubst1 r)).dsubst ρ).tsubst σ2)
      ((PushoutPer S RA RB RC ((f.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
        ((g.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))).res (DSub.single (r.subst ρ))) := by
    rw [ty_eval_pushout_dsubst1]
    exact semTyAt_dsubst (DSub.single (r.subst ρ)) hP2
  have hPr' : SemTyAt S lm
      (((Ty.pushout (A.dsubst1 r') (B.dsubst1 r') (C.dsubst1 r') (f.dsubst1 r') (g.dsubst1 r')).dsubst ρ).tsubst σ2)
      (((Ty.pushout (A.dsubst1 r') (B.dsubst1 r') (C.dsubst1 r') (f.dsubst1 r') (g.dsubst1 r')).dsubst ρ).tsubst σ2)
      ((PushoutPer S RA RB RC ((f.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
        ((g.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))).res (DSub.single (r'.subst ρ))) := by
    rw [ty_eval_pushout_dsubst1]
    exact semTyAt_dsubst (DSub.single (r'.subst ρ)) hP2
  have hREq : R = (PushoutPer S RA RB RC ((f.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
      ((g.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))).res (DSub.single (r'.subst ρ)) :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lm) (semTyAt_refl_right hR))
      (semTyAt_mono (Nat.le_max_right l lm) hPr')
  subst R
  have hEq2 := coePushout_fhcom_eq
    hRAm (semTyAt_kanTy lm hRAm) hRBm (semTyAt_kanTy lm hRBm) hRCm (semTyAt_kanTy lm hRCm)
    (σ := DSub.id)
    (XA := ((A.dsubst1 r).dsubst ρ).tsubst σ2) (XB := ((B.dsubst1 r).dsubst ρ).tsubst σ2)
    (XC := ((C.dsubst1 r).dsubst ρ).tsubst σ2) (xf := ((f.dsubst1 r).dsubst ρ).tsubst σ2)
    (xg := ((g.dsubst1 r).dsubst ρ).tsubst σ2)
    (by simpa only [Ty.dsubst_id, CubPer.res_id] using hRAm)
    (by simpa only [Ty.dsubst_id, CubPer.res_id] using hRBm)
    (by simpa only [Ty.dsubst_id, CubPer.res_id] using hRCm)
    (fun {_} τ _ _ h0 => by rw [Tm.dsubst_id]; exact hf2 τ _ _ h0)
    (fun {_} τ _ _ h0 => by rw [Tm.dsubst_id]; exact hg2 τ _ _ h0)
    (r.subst ρ) (r'.subst ρ) (s.subst ρ) (s'.subst ρ) (ψ.dsubst ρ)
    ((v.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)) ((c.dsubst ρ).tsubst σ2)
    (fun {m} τ u hτ => by
      rw [cofSat_dsubst] at hτ
      have hΦ' : FaceSat (dsubExt (DSub.comp τ ρ) u) (ψ.dshift :: Φ.dshift) := by
        refine faceSat_cons ?_ (fun χ hχ => ?_)
        · rw [Cof.dshift, cofSat_dsubst, dsubExt_comp_shift]; exact hτ
        · obtain ⟨χ0, hχ0, rfl⟩ := List.mem_map.mp hχ
          rw [Cof.dshift, cofSat_dsubst, dsubExt_comp_shift]
          exact faceSat_mono τ hΦ χ0 hχ0
      have hΓ' : CtxRel S Γ.dshift (dsubExt (DSub.comp τ ρ) u) (TSub.dsubst τ σ2) (TSub.dsubst τ σ2) := by
        rw [ctxRel_dshift_iff, dsubExt_comp_shift]; exact ctxRel_res τ hΓ2
      have hTy' : SemTyAt S lm
          (((Ty.pushout (A.dsubst1 r).dshift (B.dsubst1 r).dshift (C.dsubst1 r).dshift
            (f.dsubst1 r).dshift (g.dsubst1 r).dshift).dsubst (dsubExt (DSub.comp τ ρ) u)).tsubst (TSub.dsubst τ σ2))
          (((Ty.pushout (A.dsubst1 r).dshift (B.dsubst1 r).dshift (C.dsubst1 r).dshift
            (f.dsubst1 r).dshift (g.dsubst1 r).dshift).dsubst (dsubExt (DSub.comp τ ρ) u)).tsubst (TSub.dsubst τ σ2))
          (((PushoutPer S RA RB RC ((f.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
            ((g.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))).res (DSub.single (r.subst ρ))).res τ) := by
        have h0 := semTyAt_dsubst τ hPr
        rw [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] at h0
        simpa only [Ty.dsubst, Ty.tsubst, Ty.dshift, Tm.dshift, Ty.dsubst_comp, Tm.dsubst_comp,
          DSub.comp_assoc, dsubExt_comp_shift] using h0
      have h0 := hv hΦ' hΓ' hTy'
      have hE : (v.dsubst (dsubExt (DSub.comp τ ρ) u)).tsubst (TSub.dsubst τ σ2) =
          ((v.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)).dsubst (dsubExt τ u) := by
        rw [Tm.tsubst_dsubst_comm, Tm.dsubst_comp, dsubExt_comp_lift]
        congr 1; funext x
        simp only [TSub.dsubst, TSub.dshift, Tm.dsubst_comp, dsub_dsubExt_comp_shift]
      rw [hE, CubPer.res_rel, CubPer.res_rel, DSub.id_comp] at h0
      rwa [DSub.comp_id])
    (by
      have h0 := hc hΦ hΓ2 hPr
      rw [CubPer.res_rel, DSub.id_comp] at h0
      rwa [DSub.comp_id])
    (fun {m} τ hτ => by
      rw [cofSat_dsubst] at hτ
      have hPτ := semTyAt_dsubst τ hPr
      rw [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] at hPτ
      have h0 := hbd (faceSat_cons hτ (faceSat_mono τ hΦ)) (ctxRel_res τ hΓ2) hPτ
      rw [← Tm.dsubst_comp, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm, ← Tm.tsubst_dsubst_comm,
        tm_eval_dsubst1, CubPer.res_rel, CubPer.res_rel, DSub.id_comp] at h0
      rwa [DSub.comp_id])
  rw [DSub.comp_id] at hEq2
  have hEq2' : ((PushoutPer S RA RB RC ((f.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
      ((g.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))).res (DSub.single (r'.subst ρ))).rel DSub.id
      (((Tm.coePushout A B C f g r r'
        (.fhcom (.pushout (A.dsubst1 r) (B.dsubst1 r) (C.dsubst1 r) (f.dsubst1 r) (g.dsubst1 r)) s s' ψ v c)).dsubst ρ).tsubst σ2)
      (((coePushoutFhcomReduct A B C f g r r' s s' ψ v c).dsubst ρ).tsubst σ2) := by
    rw [coePushoutFhcomReduct_dsubst, coePushoutFhcomReduct_tsubst, CubPer.res_rel, DSub.id_comp]
    exact hEq2
  exact hRv.trans h12 hEq2'

theorem tmEqOk_com_pushout {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B C : Ty (d + 1) n} {f g : Tm (d + 1) n} {r r' : Dim d} {φ : Cof d}
    {u : Tm (d + 1) n} {b : Tm d n}
    (hA : TyOk S Φ.dshift Γ.dshift A) (hB : TyOk S Φ.dshift Γ.dshift B) (hC : TyOk S Φ.dshift Γ.dshift C)
    (hf : TermOk S Φ.dshift Γ.dshift f (.pi C A.tshift))
    (hg : TermOk S Φ.dshift Γ.dshift g (.pi C B.tshift))
    (hu : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift u (.pushout A B C f g))
    (hb : TermOk S Φ Γ b (.pushout (A.dsubst1 r) (B.dsubst1 r) (C.dsubst1 r) (f.dsubst1 r) (g.dsubst1 r)))
    (hbd : TmEqOk S (φ :: Φ) Γ (u.dsubst1 r) b
      (.pushout (A.dsubst1 r) (B.dsubst1 r) (C.dsubst1 r) (f.dsubst1 r) (g.dsubst1 r))) :
    TmEqOk S Φ Γ (.com (.pushout A B C f g) r r' φ u b)
      (comPushoutReduct A B C f g r r' φ u b)
      (.pushout (A.dsubst1 r') (B.dsubst1 r') (C.dsubst1 r') (f.dsubst1 r') (g.dsubst1 r')) := by
  have hCong : TermOk S Φ Γ (.com (.pushout A B C f g) r r' φ u b)
      (.pushout (A.dsubst1 r') (B.dsubst1 r') (C.dsubst1 r') (f.dsubst1 r') (g.dsubst1 r')) :=
    tmEqOk_com_cong (tyEqOk_pushout hA hB hC hf hg) (CofEntails.refl r) (CofEntails.refl r')
      ⟨CofEntails.head _ _, CofEntails.head _ _⟩ hu hb hbd
  obtain ⟨lA, hA⟩ := hA; obtain ⟨lB, hB⟩ := hB; obtain ⟨lC, hC⟩ := hC
  let lm := max lA (max lB lC)
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  have hRv := semTyAt_valid hR
  have h12 := hCong hΦ hΓ hR
  have hΓ2 := ctxRel_refl_right hΓ
  have hΦd := faceSat_dshift_lift hΦ
  have hΓ2d := ctxRel_dshift_lift hΓ2
  obtain ⟨RA, hRA⟩ := hA hΦd hΓ2d
  obtain ⟨RB, hRB⟩ := hB hΦd hΓ2d
  obtain ⟨RC, hRC⟩ := hC hΦd hΓ2d
  have hRAm : SemTyAt S lm _ _ RA := semTyAt_mono (l2 := lm) (by omega) hRA
  have hRBm : SemTyAt S lm _ _ RB := semTyAt_mono (l2 := lm) (by omega) hRB
  have hRCm : SemTyAt S lm _ _ RC := semTyAt_mono (l2 := lm) (by omega) hRC
  have hf2 : (ArrowPer RC RA).rel DSub.id _ _ :=
    fun {_} τ _ _ h0 => arrowPer_dsubst_eval hΦd hΓ2d hRAm hRCm hf τ h0
  have hg2 : (ArrowPer RC RB).rel DSub.id _ _ :=
    fun {_} τ _ _ h0 => arrowPer_dsubst_eval hΦd hΓ2d hRBm hRCm hg τ h0
  have hP2 := semTyAt_pushout hRAm hRBm hRCm hf2 hg2
  have hPr : SemTyAt S lm
      (((Ty.pushout (A.dsubst1 r) (B.dsubst1 r) (C.dsubst1 r) (f.dsubst1 r) (g.dsubst1 r)).dsubst ρ).tsubst σ2)
      (((Ty.pushout (A.dsubst1 r) (B.dsubst1 r) (C.dsubst1 r) (f.dsubst1 r) (g.dsubst1 r)).dsubst ρ).tsubst σ2)
      ((PushoutPer S RA RB RC ((f.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
        ((g.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))).res (DSub.single (r.subst ρ))) := by
    rw [ty_eval_pushout_dsubst1]
    exact semTyAt_dsubst (DSub.single (r.subst ρ)) hP2
  have hPr' : SemTyAt S lm
      (((Ty.pushout (A.dsubst1 r') (B.dsubst1 r') (C.dsubst1 r') (f.dsubst1 r') (g.dsubst1 r')).dsubst ρ).tsubst σ2)
      (((Ty.pushout (A.dsubst1 r') (B.dsubst1 r') (C.dsubst1 r') (f.dsubst1 r') (g.dsubst1 r')).dsubst ρ).tsubst σ2)
      ((PushoutPer S RA RB RC ((f.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
        ((g.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))).res (DSub.single (r'.subst ρ))) := by
    rw [ty_eval_pushout_dsubst1]
    exact semTyAt_dsubst (DSub.single (r'.subst ρ)) hP2
  have hREq : R = (PushoutPer S RA RB RC ((f.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
      ((g.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))).res (DSub.single (r'.subst ρ)) :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lm) (semTyAt_refl_right hR))
      (semTyAt_mono (Nat.le_max_right l lm) hPr')
  subst R
  have hEq2 := semTyAt_com_pushout_eq hRAm hRBm hRCm hf2 hg2 (r.subst ρ) (r'.subst ρ) (φ.dsubst ρ)
    ((u.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)) ((b.dsubst ρ).tsubst σ2)
    (fun τ hτ => by
      rw [cofSat_dsubst] at hτ
      have hPτ := semTyAt_dsubst (DSub.lift τ) hP2
      change SemTyAt S lm
        ((((Ty.pushout A B C f g).dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)).dsubst (DSub.lift τ))
        ((((Ty.pushout A B C f g).dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)).dsubst (DSub.lift τ)) _ at hPτ
      rw [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, DSub.lift_comp, TSub.dsubst_dshift] at hPτ
      have h0 := hu (faceSat_dshift_cons_lift (faceSat_mono τ hΦ) hτ)
        (ctxRel_dshift_lift (ctxRel_res τ hΓ2)) hPτ
      rw [← TSub.dsubst_dshift, ← DSub.lift_comp, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm,
        CubPer.res_rel, DSub.id_comp] at h0
      exact h0)
    (by
      have h0 := hb hΦ hΓ2 hPr
      rwa [CubPer.res_rel, DSub.id_comp] at h0)
    (fun τ hτ => by
      rw [cofSat_dsubst] at hτ
      have hPrτ := semTyAt_dsubst τ hPr
      rw [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, CubPer.res_comp] at hPrτ
      have h0 := hbd (faceSat_cons hτ (faceSat_mono τ hΦ)) (ctxRel_res τ hΓ2) hPrτ
      rw [← Tm.dsubst_comp, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm, ← Tm.tsubst_dsubst_comm,
        tm_eval_dsubst1, CubPer.res_rel, DSub.id_comp] at h0
      exact h0)
  rw [comPushoutReduct_dsubst, comPushoutReduct_tsubst]
  have hEq2' : ((PushoutPer S RA RB RC ((f.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
      ((g.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))).res (DSub.single (r'.subst ρ))).rel DSub.id
      (((Tm.com (.pushout A B C f g) r r' φ u b).dsubst ρ).tsubst σ2)
      (comPushoutReduct ((A.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
        ((B.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
        ((C.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
        ((f.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
        ((g.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
        (r.subst ρ) (r'.subst ρ) (φ.dsubst ρ)
        ((u.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)) ((b.dsubst ρ).tsubst σ2)) := by
    rw [CubPer.res_rel, DSub.id_comp]
    exact hEq2
  exact hRv.trans h12 hEq2'

end Feijoa.Model
