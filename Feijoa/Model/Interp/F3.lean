import Feijoa.Model.Interp.Core

/-!
# Semantic Soundness of `F3` Codes, `lift`, `Glue`, `com` & `fhcom` (`Feijoa.Model.Interp.F3`)
-/

namespace Feijoa.Model

open Feijoa.Syntax
open Feijoa.Rules

/-! ## 4. Fragment `F3` Term Rules: Universe Codes, `lift`, `Glue`, `com`, `fhcom` -/

theorem semTyAt_steps_both {S : Sig} {l d : Nat} {T1 T1' T2 T2' : Ty d 0} {R : CubPer d}
    (h : SemTyAt S l T1' T2' R)
    (hs1 : ∀ {k : Nat} (ψ : DSub k d), TySteps S (T1.dsubst ψ) (T1'.dsubst ψ))
    (hs2 : ∀ {k : Nat} (ψ : DSub k d), TySteps S (T2.dsubst ψ) (T2'.dsubst ψ)) :
    SemTyAt S l T1 T2 R :=
  semTyAt_coh_exp h fun ψ =>
    ⟨T1'.dsubst ψ, T2'.dsubst ψ, R.res ψ, R.res ψ, hs1 ψ, hs2 ψ,
      semTyAt_dsubst ψ (semTyAt_refl_left h), semTyAt_dsubst ψ (semTyAt_refl_right h)⟩

theorem semTyAt_step_right {S : Sig} {l d : Nat} {T1 T2 T2' : Ty d 0} {R : CubPer d}
    (h : SemTyAt S l T1 T2' R)
    (hs : ∀ {k : Nat} (ψ : DSub k d), TyStep S (T2.dsubst ψ) (T2'.dsubst ψ)) :
    SemTyAt S l T1 T2 R :=
  semTyAt_sym (semTyAt_step_left (semTyAt_sym h) hs)

/-- Helper: construct `GluePer` witness for `(Ty.glue φ T e B)[ρ][σ1] ~ (Ty.glue φ T e B)[ρ][σ2]`. -/
private theorem semTyAt_glue_eval {S : Sig} {d n k lT lB : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {φ : Cof d} {T B : Ty d n} {e : Tm d n}
    {ρ : DSub k d} {σ1 σ2 : TSub k 0 n}
    (hΦ : FaceSat ρ Φ) (hΓ : CtxRel S Γ ρ σ1 σ2)
    (hT : ∀ {k' : Nat} {ρ' : DSub k' d} {s1 s2 : TSub k' 0 n},
      FaceSat ρ' (φ :: Φ) → CtxRel S Γ ρ' s1 s2 →
      ∃ RT : CubPer k', SemTyAt S lT ((T.dsubst ρ').tsubst s1) ((T.dsubst ρ').tsubst s2) RT)
    (hB : ∀ {k' : Nat} {ρ' : DSub k' d} {s1 s2 : TSub k' 0 n},
      FaceSat ρ' Φ → CtxRel S Γ ρ' s1 s2 →
      ∃ RB : CubPer k', SemTyAt S lB ((B.dsubst ρ').tsubst s1) ((B.dsubst ρ').tsubst s2) RB)
    (he : TermOk S (φ :: Φ) Γ e (equivTy T B)) :
    ∃ RB : CubPer k,
      let l := max lT lB
      let φ' := φ.dsubst ρ
      let T1 := (T.dsubst ρ).tsubst σ1
      let T2 := (T.dsubst ρ).tsubst σ2
      let B1 := (B.dsubst ρ).tsubst σ1
      let B2 := (B.dsubst ρ).tsubst σ2
      let e1 := (e.dsubst ρ).tsubst σ1
      let e2 := (e.dsubst ρ).tsubst σ2
      let RT := SplitTyPer S l T1
      SemTyAt S l B1 B2 RB ∧
      (∀ {m : Nat} (ψ : DSub m k), CofSat ψ φ' →
        SemTyAt S l (T1.dsubst ψ) (T2.dsubst ψ) (RT.res ψ)) ∧
      (∀ {m : Nat} (ψ : DSub m k), CofSat ψ φ' →
        (EquivPer (RT.res ψ) (RB.res ψ)).rel DSub.id (e1.dsubst ψ) (e2.dsubst ψ)) ∧
      SemTyAt S l (.glue φ' T1 e1 B1) (.glue φ' T2 e2 B2) (GluePer φ' e1 RT RB) := by
  obtain ⟨RB, hRB⟩ := hB hΦ hΓ
  let l := max lT lB
  have hRB' := semTyAt_mono (Nat.le_max_right lT lB) hRB
  let φ' := φ.dsubst ρ
  let T1 := (T.dsubst ρ).tsubst σ1
  let T2 := (T.dsubst ρ).tsubst σ2
  let B1 := (B.dsubst ρ).tsubst σ1
  let B2 := (B.dsubst ρ).tsubst σ2
  let e1 := (e.dsubst ρ).tsubst σ1
  let e2 := (e.dsubst ρ).tsubst σ2
  let RT := SplitTyPer S l T1
  have hG : ∀ {m : Nat} (ψ : DSub m k), CofSat ψ φ' →
      SemTyAt S l (T1.dsubst ψ) (T2.dsubst ψ) (RT.res ψ) := fun ψ hψ => by
    rw [cofSat_dsubst] at hψ
    obtain ⟨R, hR⟩ := hT (faceSat_cons hψ (faceSat_mono ψ hΦ)) (ctxRel_res ψ hΓ)
    have hR' := semTyAt_mono (Nat.le_max_left lT lB) hR
    simp only [← Ty.dsubst_comp, ← Ty.tsubst_dsubst_comm] at hR'
    rwa [splitTyPer_res_eq hR']
  have he' : ∀ {m : Nat} (ψ : DSub m k), CofSat ψ φ' →
      (EquivPer (RT.res ψ) (RB.res ψ)).rel DSub.id (e1.dsubst ψ) (e2.dsubst ψ) := fun ψ hψ => by
    rw [cofSat_dsubst] at hψ
    have hΦψ := faceSat_cons hψ (faceSat_mono ψ hΦ)
    have hΓψ := ctxRel_res ψ hΓ
    have hTψ := hG ψ (by rwa [cofSat_dsubst])
    have hBψ := semTyAt_dsubst ψ hRB'
    have hEqvTy := semTyAt_equivTy hTψ hBψ
    have h0 := he hΦψ hΓψ (by
      rw [equivTy_dsubst, equivTy_tsubst, equivTy_tsubst]
      simpa only [T1, T2, B1, B2, Ty.tsubst_dsubst_comm, Ty.dsubst_comp] using hEqvTy)
    simpa only [e1, e2, Tm.tsubst_dsubst_comm, Tm.dsubst_comp] using h0
  exact ⟨RB, hRB', hG, he', semTyAt_glue (fun _ => Iff.rfl) hG hRB' he'⟩

/-! ### 4A. Predicative Tarski Universe Codes & Cumulative `lift` -/

theorem termOk_cEmpty {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Lvl) :
    TermOk S Φ Γ (.cEmpty l) (.u l) := by
  intro k ρ σ1 σ2 _ _ l0 R hR
  obtain ⟨_, _, hEq⟩ := semTyAt_u_inj hR
  subst hEq
  exact ⟨EmptyPer, semTyAt_steps_both semTyAt_empty
    (fun _ => TySteps.head (.el_cEmpty l) .refl) (fun _ => TySteps.head (.el_cEmpty l) .refl)⟩

theorem termOk_cUnit {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Lvl) :
    TermOk S Φ Γ (.cUnit l) (.u l) := by
  intro k ρ σ1 σ2 _ _ l0 R hR
  obtain ⟨_, _, hEq⟩ := semTyAt_u_inj hR
  subst hEq
  exact ⟨UnitPer S, semTyAt_steps_both semTyAt_unit
    (fun _ => TySteps.head (.el_cUnit l) .refl) (fun _ => TySteps.head (.el_cUnit l) .refl)⟩

theorem termOk_cBool {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Lvl) :
    TermOk S Φ Γ (.cBool l) (.u l) := by
  intro k ρ σ1 σ2 _ _ l0 R hR
  obtain ⟨_, _, hEq⟩ := semTyAt_u_inj hR
  subst hEq
  exact ⟨BoolPer S, semTyAt_steps_both semTyAt_bool
    (fun _ => TySteps.head (.el_cBool l) .refl) (fun _ => TySteps.head (.el_cBool l) .refl)⟩

theorem termOk_cNat {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Lvl) :
    TermOk S Φ Γ (.cNat l) (.u l) := by
  intro k ρ σ1 σ2 _ _ l0 R hR
  obtain ⟨_, _, hEq⟩ := semTyAt_u_inj hR
  subst hEq
  exact ⟨NatPer S, semTyAt_steps_both semTyAt_nat
    (fun _ => TySteps.head (.el_cNat l) .refl) (fun _ => TySteps.head (.el_cNat l) .refl)⟩

theorem termOk_cS1 {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Lvl) :
    TermOk S Φ Γ (.cS1 l) (.u l) := by
  intro k ρ σ1 σ2 _ _ l0 R hR
  obtain ⟨_, _, hEq⟩ := semTyAt_u_inj hR
  subst hEq
  exact ⟨S1Per S, semTyAt_steps_both semTyAt_s1
    (fun _ => TySteps.head (.el_cS1 l) .refl) (fun _ => TySteps.head (.el_cS1 l) .refl)⟩

theorem termOk_cU {S : Sig} {d n : Nat} {l j : Lvl} {Φ : FaceCtx d} {Γ : Ctx d n}
    (hjl : Lvl.Lt j l) : TermOk S Φ Γ (.cU l j) (.u l) := by
  intro k ρ σ1 σ2 _ _ l0 R hR
  obtain ⟨_, _, hEq⟩ := semTyAt_u_inj hR
  subst hEq
  exact ⟨UnivPer S j.eval0, semTyAt_steps_both (semTyAt_u (hjl (fun _ => 0)))
    (fun _ => TySteps.head (.el_cU l j) .refl) (fun _ => TySteps.head (.el_cU l j) .refl)⟩

theorem tmEqOk_cEmpty_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l1 l2 : Lvl} :
    TmEqOk S Φ Γ (.cEmpty l1) (.cEmpty l2) (.u l1) := by
  intro k ρ σ1 σ2 _ _ l0 R hR
  obtain ⟨_, _, hEq⟩ := semTyAt_u_inj hR; subst hEq
  exact ⟨EmptyPer, semTyAt_steps_both semTyAt_empty
    (fun _ => TySteps.head (.el_cEmpty l1) .refl) (fun _ => TySteps.head (.el_cEmpty l2) .refl)⟩

theorem tmEqOk_cUnit_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l1 l2 : Lvl} :
    TmEqOk S Φ Γ (.cUnit l1) (.cUnit l2) (.u l1) := by
  intro k ρ σ1 σ2 _ _ l0 R hR
  obtain ⟨_, _, hEq⟩ := semTyAt_u_inj hR; subst hEq
  exact ⟨UnitPer S, semTyAt_steps_both semTyAt_unit
    (fun _ => TySteps.head (.el_cUnit l1) .refl) (fun _ => TySteps.head (.el_cUnit l2) .refl)⟩

theorem tmEqOk_cBool_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l1 l2 : Lvl} :
    TmEqOk S Φ Γ (.cBool l1) (.cBool l2) (.u l1) := by
  intro k ρ σ1 σ2 _ _ l0 R hR
  obtain ⟨_, _, hEq⟩ := semTyAt_u_inj hR; subst hEq
  exact ⟨BoolPer S, semTyAt_steps_both semTyAt_bool
    (fun _ => TySteps.head (.el_cBool l1) .refl) (fun _ => TySteps.head (.el_cBool l2) .refl)⟩

theorem tmEqOk_cNat_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l1 l2 : Lvl} :
    TmEqOk S Φ Γ (.cNat l1) (.cNat l2) (.u l1) := by
  intro k ρ σ1 σ2 _ _ l0 R hR
  obtain ⟨_, _, hEq⟩ := semTyAt_u_inj hR; subst hEq
  exact ⟨NatPer S, semTyAt_steps_both semTyAt_nat
    (fun _ => TySteps.head (.el_cNat l1) .refl) (fun _ => TySteps.head (.el_cNat l2) .refl)⟩

theorem tmEqOk_cS1_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l1 l2 : Lvl} :
    TmEqOk S Φ Γ (.cS1 l1) (.cS1 l2) (.u l1) := by
  intro k ρ σ1 σ2 _ _ l0 R hR
  obtain ⟨_, _, hEq⟩ := semTyAt_u_inj hR; subst hEq
  exact ⟨S1Per S, semTyAt_steps_both semTyAt_s1
    (fun _ => TySteps.head (.el_cS1 l1) .refl) (fun _ => TySteps.head (.el_cS1 l2) .refl)⟩

theorem tmEqOk_cU_cong {S : Sig} {d n : Nat} {l1 l2 j1 j2 : Lvl} {Φ : FaceCtx d} {Γ : Ctx d n}
    (hjl : Lvl.Lt j1 l1) (hj : Lvl.Eqv j1 j2) :
    TmEqOk S Φ Γ (.cU l1 j1) (.cU l2 j2) (.u l1) := by
  intro k ρ σ1 σ2 _ _ l0 R hR
  obtain ⟨_, _, hEq⟩ := semTyAt_u_inj hR; subst hEq
  exact ⟨UnivPer S j1.eval0, semTyAt_steps_both (semTyAt_u_eq (hj (fun _ => 0)) (hjl (fun _ => 0)))
    (fun _ => TySteps.head (.el_cU l1 j1) .refl) (fun _ => TySteps.head (.el_cU l2 j2) .refl)⟩

theorem tmEqOk_cSum_cong {S : Sig} {d n : Nat} {l1 l2 : Lvl} {Φ : FaceCtx d} {Γ : Ctx d n}
    {a a' b b' : Tm d n}
    (ha : TmEqOk S Φ Γ a a' (.u l1)) (hb : TmEqOk S Φ Γ b b' (.u l2)) :
    TmEqOk S Φ Γ (.cSum a b) (.cSum a' b') (.u (.lmax l1 l2)) := by
  intro k ρ σ1 σ2 hΦ hΓ l0 R hR
  obtain ⟨_, _, hEq⟩ := semTyAt_u_inj hR
  subst hEq
  obtain ⟨RA, hRA⟩ := ha hΦ hΓ (semTyAt_u (l := l1.eval0 + 1) (Nat.lt_succ_self l1.eval0))
  obtain ⟨RB, hRB⟩ := hb hΦ hΓ (semTyAt_u (l := l2.eval0 + 1) (Nat.lt_succ_self l2.eval0))
  have hRA' : SemTyAt S (Lvl.lmax l1 l2).eval0 _ _ RA := semTyAt_mono (Nat.le_max_left l1.eval0 l2.eval0) hRA
  have hRB' : SemTyAt S (Lvl.lmax l1 l2).eval0 _ _ RB := semTyAt_mono (Nat.le_max_right l1.eval0 l2.eval0) hRB
  exact ⟨SumPer S RA RB, semTyAt_steps_both (semTyAt_sum hRA' hRB')
    (fun _ => TySteps.head (.el_cSum _ _) .refl) (fun _ => TySteps.head (.el_cSum _ _) .refl)⟩

theorem tmEqOk_cList_cong {S : Sig} {d n : Nat} {l : Lvl} {Φ : FaceCtx d} {Γ : Ctx d n}
    {a a' : Tm d n} (ha : TmEqOk S Φ Γ a a' (.u l)) :
    TmEqOk S Φ Γ (.cList a) (.cList a') (.u l) := by
  intro k ρ σ1 σ2 hΦ hΓ l0 R hR
  obtain ⟨_, _, hEq⟩ := semTyAt_u_inj hR
  subst hEq
  obtain ⟨RA, hRA⟩ := ha hΦ hΓ (semTyAt_u (l := l.eval0 + 1) (Nat.lt_succ_self l.eval0))
  exact ⟨ListPer S RA, semTyAt_steps_both (semTyAt_list hRA)
    (fun _ => TySteps.head (.el_cList _) .refl) (fun _ => TySteps.head (.el_cList _) .refl)⟩

theorem tmEqOk_cPi_cong {S : Sig} {d n : Nat} {l1 l2 : Lvl} {Φ : FaceCtx d} {Γ : Ctx d n}
    {a a' : Tm d n} {b b' : Tm d (n + 1)}
    (ha : TmEqOk S Φ Γ a a' (.u l1)) (hb : TmEqOk S Φ (.snoc Γ (.el a)) b b' (.u l2)) :
    TmEqOk S Φ Γ (.cPi a b) (.cPi a' b') (.u (.lmax l1 l2)) := by
  intro k ρ σ1 σ2 hΦ hΓ l0 R hR
  obtain ⟨_, _, hEq⟩ := semTyAt_u_inj hR
  subst hEq
  obtain ⟨RA, hRA⟩ := ha hΦ hΓ (semTyAt_u (l := l1.eval0 + 1) (Nat.lt_succ_self l1.eval0))
  have hRA' : SemTyAt S (Lvl.lmax l1 l2).eval0 _ _ RA := semTyAt_mono (Nat.le_max_left l1.eval0 l2.eval0) hRA
  let B1 : Ty k 1 := .el ((b.dsubst ρ).tsubst (TSub.lift σ1))
  let RB : FamPer k := elFamPer S (Lvl.lmax l1 l2).eval0 B1
  have hB : ∀ {m : Nat} (τ : DSub m k) {x1 x2 : Tm m 0}, RA.rel τ x1 x2 →
      SemTyAt S (Lvl.lmax l1 l2).eval0 ((B1.dsubst τ).tsubst1 x1)
        ((((Ty.el ((b'.dsubst ρ).tsubst (TSub.lift σ2))).dsubst τ).tsubst1 x2)) (RB.at τ x1) := by
    intro m τ x1 x2 hx
    have hΦτ := faceSat_mono τ hΦ
    have hΓτ := ctxRel_res τ hΓ
    have hAτ : SemTyAt S l1.eval0 (((Ty.el a).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1))
        (((Ty.el a).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2)) (RA.res τ) := by
      obtain ⟨RA1, hRA1⟩ := (tmEqOk_refl_left ha) hΦ hΓ (semTyAt_u (l := l1.eval0 + 1) (Nat.lt_succ_self l1.eval0))
      have hEqA : RA1 = RA := semTyAt_unique_left hRA1 hRA
      rw [hEqA] at hRA1
      have hD := semTyAt_dsubst τ hRA1
      simpa only [Ty.dsubst, Ty.tsubst, Tm.tsubst_dsubst_comm, Tm.dsubst_comp] using hD
    have hx' : (RA.res τ).rel DSub.id x1 x2 := by simpa only [CubPer.res_rel, DSub.id_comp] using hx
    obtain ⟨Rx, hRx⟩ := hb hΦτ (ctxRel_snoc_ext hΓτ hAτ hx') (semTyAt_u (l := l2.eval0 + 1) (Nat.lt_succ_self l2.eval0))
    rw [tm_tsubst_cons, tm_tsubst_cons] at hRx
    have hRx' : SemTyAt S (Lvl.lmax l1 l2).eval0 ((B1.dsubst τ).tsubst1 x1)
        (((Ty.el ((b'.dsubst ρ).tsubst (TSub.lift σ2))).dsubst τ).tsubst1 x2) Rx := by
      have hM : SemTyAt S (Lvl.lmax l1 l2).eval0 _ _ Rx := semTyAt_mono (Nat.le_max_right l1.eval0 l2.eval0) hRx
      simpa only [B1, Ty.dsubst, Ty.tsubst1, Ty.tsubst, Tm.tsubst1, Tm.tsubst_dsubst_comm,
        Tm.dsubst_comp, TSub.dsubst_lift] using hM
    rwa [elFamPer_at_eq hRx']
  exact ⟨PiPer RA RB, semTyAt_steps_both (semTyAt_pi hRA' hB)
    (fun _ => TySteps.head (.el_cPi _ _) .refl) (fun _ => TySteps.head (.el_cPi _ _) .refl)⟩

theorem tmEqOk_cSigma_cong {S : Sig} {d n : Nat} {l1 l2 : Lvl} {Φ : FaceCtx d} {Γ : Ctx d n}
    {a a' : Tm d n} {b b' : Tm d (n + 1)}
    (ha : TmEqOk S Φ Γ a a' (.u l1)) (hb : TmEqOk S Φ (.snoc Γ (.el a)) b b' (.u l2)) :
    TmEqOk S Φ Γ (.cSigma a b) (.cSigma a' b') (.u (.lmax l1 l2)) := by
  intro k ρ σ1 σ2 hΦ hΓ l0 R hR
  obtain ⟨_, _, hEq⟩ := semTyAt_u_inj hR
  subst hEq
  obtain ⟨RA, hRA⟩ := ha hΦ hΓ (semTyAt_u (l := l1.eval0 + 1) (Nat.lt_succ_self l1.eval0))
  have hRA' : SemTyAt S (Lvl.lmax l1 l2).eval0 _ _ RA := semTyAt_mono (Nat.le_max_left l1.eval0 l2.eval0) hRA
  let B1 : Ty k 1 := .el ((b.dsubst ρ).tsubst (TSub.lift σ1))
  let RB : FamPer k := elFamPer S (Lvl.lmax l1 l2).eval0 B1
  have hB : ∀ {m : Nat} (τ : DSub m k) {x1 x2 : Tm m 0}, RA.rel τ x1 x2 →
      SemTyAt S (Lvl.lmax l1 l2).eval0 ((B1.dsubst τ).tsubst1 x1)
        ((((Ty.el ((b'.dsubst ρ).tsubst (TSub.lift σ2))).dsubst τ).tsubst1 x2)) (RB.at τ x1) := by
    intro m τ x1 x2 hx
    have hΦτ := faceSat_mono τ hΦ
    have hΓτ := ctxRel_res τ hΓ
    have hAτ : SemTyAt S l1.eval0 (((Ty.el a).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1))
        (((Ty.el a).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2)) (RA.res τ) := by
      obtain ⟨RA1, hRA1⟩ := (tmEqOk_refl_left ha) hΦ hΓ (semTyAt_u (l := l1.eval0 + 1) (Nat.lt_succ_self l1.eval0))
      have hEqA : RA1 = RA := semTyAt_unique_left hRA1 hRA
      rw [hEqA] at hRA1
      have hD := semTyAt_dsubst τ hRA1
      simpa only [Ty.dsubst, Ty.tsubst, Tm.tsubst_dsubst_comm, Tm.dsubst_comp] using hD
    have hx' : (RA.res τ).rel DSub.id x1 x2 := by simpa only [CubPer.res_rel, DSub.id_comp] using hx
    obtain ⟨Rx, hRx⟩ := hb hΦτ (ctxRel_snoc_ext hΓτ hAτ hx') (semTyAt_u (l := l2.eval0 + 1) (Nat.lt_succ_self l2.eval0))
    rw [tm_tsubst_cons, tm_tsubst_cons] at hRx
    have hRx' : SemTyAt S (Lvl.lmax l1 l2).eval0 ((B1.dsubst τ).tsubst1 x1)
        (((Ty.el ((b'.dsubst ρ).tsubst (TSub.lift σ2))).dsubst τ).tsubst1 x2) Rx := by
      have hM : SemTyAt S (Lvl.lmax l1 l2).eval0 _ _ Rx := semTyAt_mono (Nat.le_max_right l1.eval0 l2.eval0) hRx
      simpa only [B1, Ty.dsubst, Ty.tsubst1, Ty.tsubst, Tm.tsubst1, Tm.tsubst_dsubst_comm,
        Tm.dsubst_comp, TSub.dsubst_lift] using hM
    rwa [elFamPer_at_eq hRx']
  exact ⟨SigmaPer RA RB, semTyAt_steps_both (semTyAt_sigma hRA' hB)
    (fun _ => TySteps.head (.el_cSigma _ _) .refl) (fun _ => TySteps.head (.el_cSigma _ _) .refl)⟩

theorem tmEqOk_cPathP_cong {S : Sig} {d n : Nat} {l : Lvl} {Φ : FaceCtx d} {Γ : Ctx d n}
    {a a' : Tm (d + 1) n} {a0 a0' a1 a1' : Tm d n}
    (ha : TmEqOk S Φ.dshift Γ.dshift a a' (.u l))
    (ha0 : TmEqOk S Φ Γ a0 a0' (.el (a.dsubst1 .zero)))
    (ha1 : TmEqOk S Φ Γ a1 a1' (.el (a.dsubst1 .one))) :
    TmEqOk S Φ Γ (.cPathP a a0 a1) (.cPathP a' a0' a1') (.u l) := by
  intro k ρ σ1 σ2 hΦ hΓ l0 R hR
  obtain ⟨_, _, hEq⟩ := semTyAt_u_inj hR
  subst hEq
  obtain ⟨RA, hRA⟩ := ha (faceSat_dshift_lift hΦ) (ctxRel_dshift_lift hΓ)
    (semTyAt_u (l := l.eval0 + 1) (Nat.lt_succ_self l.eval0))
  obtain ⟨RA1, hRA1⟩ := (tmEqOk_refl_left ha) (faceSat_dshift_lift hΦ) (ctxRel_dshift_lift hΓ)
    (semTyAt_u (l := l.eval0 + 1) (Nat.lt_succ_self l.eval0))
  have hEqA : RA1 = RA := semTyAt_unique_left hRA1 hRA
  rw [hEqA] at hRA1
  have hA0 : SemTyAt S l.eval0 (((Ty.el (a.dsubst1 .zero)).dsubst ρ).tsubst σ1)
      (((Ty.el (a.dsubst1 .zero)).dsubst ρ).tsubst σ2) (RA.res (DSub.single .zero)) := by
    have hD := semTyAt_dsubst (DSub.single .zero) hRA1
    simp only [Ty.dsubst, Ty.tsubst, tm_eval_dsubst1, Dim.subst]
    exact hD
  have hA1 : SemTyAt S l.eval0 (((Ty.el (a.dsubst1 .one)).dsubst ρ).tsubst σ1)
      (((Ty.el (a.dsubst1 .one)).dsubst ρ).tsubst σ2) (RA.res (DSub.single .one)) := by
    have hD := semTyAt_dsubst (DSub.single .one) hRA1
    simp only [Ty.dsubst, Ty.tsubst, tm_eval_dsubst1, Dim.subst]
    exact hD
  have h0' : RA.rel (DSub.single .zero) ((a0.dsubst ρ).tsubst σ1) ((a0'.dsubst ρ).tsubst σ2) := by
    simpa only [CubPer.res_rel, DSub.id_comp] using ha0 hΦ hΓ hA0
  have h1' : RA.rel (DSub.single .one) ((a1.dsubst ρ).tsubst σ1) ((a1'.dsubst ρ).tsubst σ2) := by
    simpa only [CubPer.res_rel, DSub.id_comp] using ha1 hΦ hΓ hA1
  exact ⟨PathPPer RA ((a0.dsubst ρ).tsubst σ1) ((a1.dsubst ρ).tsubst σ1),
    semTyAt_steps_both (semTyAt_pathP hRA h0' h1')
      (fun _ => TySteps.head (.el_cPathP _ _ _) .refl) (fun _ => TySteps.head (.el_cPathP _ _ _) .refl)⟩

theorem tmEqOk_cGlue_cong {S : Sig} {d n : Nat} {l : Lvl} {Φ : FaceCtx d} {Γ : Ctx d n}
    {φ1 φ2 : Cof d} {t1 t2 e1 e2 b1 b2 : Tm d n}
    (hφ : CofEq Φ φ1 φ2)
    (ht : TmEqOk S (φ1 :: Φ) Γ t1 t2 (.u l))
    (hb : TmEqOk S Φ Γ b1 b2 (.u l))
    (he : TmEqOk S (φ1 :: Φ) Γ e1 e2 (equivTy (.el t1) (.el b1))) :
    TmEqOk S Φ Γ (.cGlue φ1 t1 e1 b1) (.cGlue φ2 t2 e2 b2) (.u l) := by
  intro k ρ σ1 σ2 hΦ hΓ l0 R hR
  obtain ⟨_, _, hEq⟩ := semTyAt_u_inj hR
  subst hEq
  obtain ⟨RB, hRB⟩ := hb hΦ hΓ (semTyAt_u (l := l.eval0 + 1) (Nat.lt_succ_self l.eval0))
  obtain ⟨RB1, hRB1⟩ := (tmEqOk_refl_left hb) hΦ hΓ (semTyAt_u (l := l.eval0 + 1) (Nat.lt_succ_self l.eval0))
  have hEqB : RB1 = RB := semTyAt_unique_left hRB1 hRB
  subst hEqB
  refine cGlue_ok
    (fun ψ => by rw [cofSat_dsubst, cofSat_dsubst]; exact cofEq_models hφ _ (faceSat_mono ψ hΦ))
    (fun ψ hψ => by
      rw [cofSat_dsubst] at hψ
      obtain ⟨RT, hRT⟩ := ht (faceSat_cons hψ (faceSat_mono ψ hΦ)) (ctxRel_res ψ hΓ)
        (semTyAt_u (l := l.eval0 + 1) (Nat.lt_succ_self l.eval0))
      simp only [← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm] at hRT
      exact ⟨RT, hRT⟩)
    hRB
    (fun ψ hψ => by
      rw [cofSat_dsubst] at hψ
      have hΦψ := faceSat_cons hψ (faceSat_mono ψ hΦ)
      have hΓψ := ctxRel_res ψ hΓ
      obtain ⟨RT, hRT⟩ := (tmEqOk_refl_left ht) hΦψ hΓψ (semTyAt_u (l := l.eval0 + 1) (Nat.lt_succ_self l.eval0))
      simp only [← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm] at hRT
      have hSp := splitElPer_res_eq hRT
      rw [hSp]
      have hBψ := semTyAt_dsubst ψ hRB1
      have hEqvTy := semTyAt_equivTy hRT hBψ
      have h0 := he hΦψ hΓψ (by
        rw [equivTy_dsubst, equivTy_tsubst, equivTy_tsubst]
        simpa only [Ty.dsubst, Ty.tsubst, Tm.tsubst_dsubst_comm, Tm.dsubst_comp] using hEqvTy)
      simpa only [Tm.tsubst_dsubst_comm, Tm.dsubst_comp] using h0)

theorem tmEqOk_lift_cong {S : Sig} {d n : Nat} {l : Lvl} {Φ : FaceCtx d} {Γ : Ctx d n}
    {a a' : Tm d n} (ha : TmEqOk S Φ Γ a a' (.u l)) :
    TmEqOk S Φ Γ (.lift a) (.lift a') (.u (.succ l)) := by
  intro k ρ σ1 σ2 hΦ hΓ l0 R hR
  obtain ⟨_, _, hEq⟩ := semTyAt_u_inj hR
  subst hEq
  obtain ⟨RA, hRA⟩ := ha hΦ hΓ (semTyAt_u (l := l.eval0 + 1) (Nat.lt_succ_self l.eval0))
  exact ⟨RA, semTyAt_steps_both (semTyAt_mono (Nat.le_succ l.eval0) hRA)
    (fun _ => TySteps.head (.el_lift _) .refl) (fun _ => TySteps.head (.el_lift _) .refl)⟩

/-! ### 4B. Lift Commutation & `cGlue` Face Equations -/

theorem tmEqOk_lift_cEmpty {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Lvl) :
    TmEqOk S Φ Γ (.lift (.cEmpty l)) (.cEmpty (.succ l)) (.u (.succ l)) := by
  intro k ρ σ1 σ2 _ _ l0 R hR
  obtain ⟨_, _, hEq⟩ := semTyAt_u_inj hR
  subst hEq
  exact ⟨EmptyPer, semTyAt_steps_both semTyAt_empty
    (fun _ => TySteps.head (.el_lift _) (TySteps.head (.el_cEmpty l) .refl))
    (fun _ => TySteps.head (.el_cEmpty (.succ l)) .refl)⟩

theorem tmEqOk_lift_cUnit {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Lvl) :
    TmEqOk S Φ Γ (.lift (.cUnit l)) (.cUnit (.succ l)) (.u (.succ l)) := by
  intro k ρ σ1 σ2 _ _ l0 R hR
  obtain ⟨_, _, hEq⟩ := semTyAt_u_inj hR
  subst hEq
  exact ⟨UnitPer S, semTyAt_steps_both semTyAt_unit
    (fun _ => TySteps.head (.el_lift _) (TySteps.head (.el_cUnit l) .refl))
    (fun _ => TySteps.head (.el_cUnit (.succ l)) .refl)⟩

theorem tmEqOk_lift_cBool {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Lvl) :
    TmEqOk S Φ Γ (.lift (.cBool l)) (.cBool (.succ l)) (.u (.succ l)) := by
  intro k ρ σ1 σ2 _ _ l0 R hR
  obtain ⟨_, _, hEq⟩ := semTyAt_u_inj hR
  subst hEq
  exact ⟨BoolPer S, semTyAt_steps_both semTyAt_bool
    (fun _ => TySteps.head (.el_lift _) (TySteps.head (.el_cBool l) .refl))
    (fun _ => TySteps.head (.el_cBool (.succ l)) .refl)⟩

theorem tmEqOk_lift_cNat {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Lvl) :
    TmEqOk S Φ Γ (.lift (.cNat l)) (.cNat (.succ l)) (.u (.succ l)) := by
  intro k ρ σ1 σ2 _ _ l0 R hR
  obtain ⟨_, _, hEq⟩ := semTyAt_u_inj hR
  subst hEq
  exact ⟨NatPer S, semTyAt_steps_both semTyAt_nat
    (fun _ => TySteps.head (.el_lift _) (TySteps.head (.el_cNat l) .refl))
    (fun _ => TySteps.head (.el_cNat (.succ l)) .refl)⟩

theorem tmEqOk_lift_cS1 {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Lvl) :
    TmEqOk S Φ Γ (.lift (.cS1 l)) (.cS1 (.succ l)) (.u (.succ l)) := by
  intro k ρ σ1 σ2 _ _ l0 R hR
  obtain ⟨_, _, hEq⟩ := semTyAt_u_inj hR
  subst hEq
  exact ⟨S1Per S, semTyAt_steps_both semTyAt_s1
    (fun _ => TySteps.head (.el_lift _) (TySteps.head (.el_cS1 l) .refl))
    (fun _ => TySteps.head (.el_cS1 (.succ l)) .refl)⟩

theorem tmEqOk_lift_cU {S : Sig} {d n : Nat} {l j : Lvl} {Φ : FaceCtx d} {Γ : Ctx d n}
    (hjl : Lvl.Lt j l) :
    TmEqOk S Φ Γ (.lift (.cU l j)) (.cU (.succ l) j) (.u (.succ l)) := by
  intro k ρ σ1 σ2 _ _ l0 R hR
  obtain ⟨_, _, hEq⟩ := semTyAt_u_inj hR
  subst hEq
  exact ⟨UnivPer S j.eval0, semTyAt_steps_both (semTyAt_u (Nat.lt_trans (hjl (fun _ => 0)) (Nat.lt_succ_self l.eval0)))
    (fun _ => TySteps.head (.el_lift _) (TySteps.head (.el_cU l j) .refl))
    (fun _ => TySteps.head (.el_cU (.succ l) j) .refl)⟩

theorem tmEqOk_lift_cSum {S : Sig} {d n : Nat} {l1 l2 : Lvl} {Φ : FaceCtx d} {Γ : Ctx d n}
    {a b : Tm d n} (ha : TermOk S Φ Γ a (.u l1)) (hb : TermOk S Φ Γ b (.u l2)) :
    TmEqOk S Φ Γ (.lift (.cSum a b)) (.cSum (.lift a) (.lift b)) (.u (.succ (.lmax l1 l2))) := by
  intro k ρ σ1 σ2 hΦ hΓ l0 R hR
  obtain ⟨_, _, hEq⟩ := semTyAt_u_inj hR
  subst hEq
  obtain ⟨RA, hRA⟩ := ha hΦ hΓ (semTyAt_u (l := l1.eval0 + 1) (Nat.lt_succ_self l1.eval0))
  obtain ⟨RB, hRB⟩ := hb hΦ hΓ (semTyAt_u (l := l2.eval0 + 1) (Nat.lt_succ_self l2.eval0))
  have hRA' := semTyAt_step_right (T2 := .el (.lift ((a.dsubst ρ).tsubst σ2)))
    (semTyAt_mono (Nat.le_trans (Nat.le_max_left l1.eval0 l2.eval0) (Nat.le_succ _)) hRA) fun _ => .el_lift _
  have hRB' := semTyAt_step_right (T2 := .el (.lift ((b.dsubst ρ).tsubst σ2)))
    (semTyAt_mono (Nat.le_trans (Nat.le_max_right l1.eval0 l2.eval0) (Nat.le_succ _)) hRB) fun _ => .el_lift _
  exact ⟨SumPer S RA RB, semTyAt_steps_both (semTyAt_sum hRA' hRB')
    (fun _ => TySteps.head (.el_lift _) (TySteps.head (.el_cSum _ _) .refl))
    (fun _ => TySteps.head (.el_cSum _ _) .refl)⟩

theorem tmEqOk_lift_cList {S : Sig} {d n : Nat} {l : Lvl} {Φ : FaceCtx d} {Γ : Ctx d n}
    {a : Tm d n} (ha : TermOk S Φ Γ a (.u l)) :
    TmEqOk S Φ Γ (.lift (.cList a)) (.cList (.lift a)) (.u (.succ l)) := by
  intro k ρ σ1 σ2 hΦ hΓ l0 R hR
  obtain ⟨_, _, hEq⟩ := semTyAt_u_inj hR
  subst hEq
  obtain ⟨RA, hRA⟩ := ha hΦ hΓ (semTyAt_u (l := l.eval0 + 1) (Nat.lt_succ_self l.eval0))
  have hRA' := semTyAt_step_right (T2 := .el (.lift ((a.dsubst ρ).tsubst σ2)))
    (semTyAt_mono (Nat.le_succ l.eval0) hRA) fun _ => .el_lift _
  exact ⟨ListPer S RA, semTyAt_steps_both (semTyAt_list hRA')
    (fun _ => TySteps.head (.el_lift _) (TySteps.head (.el_cList _) .refl))
    (fun _ => TySteps.head (.el_cList _) .refl)⟩

theorem tmEqOk_lift_cPi {S : Sig} {d n : Nat} {l1 l2 : Lvl} {Φ : FaceCtx d} {Γ : Ctx d n}
    {a : Tm d n} {b : Tm d (n + 1)}
    (ha : TermOk S Φ Γ a (.u l1)) (hb : TermOk S Φ (.snoc Γ (.el a)) b (.u l2)) :
    TmEqOk S Φ Γ (.lift (.cPi a b)) (.cPi (.lift a) (.lift b)) (.u (.succ (.lmax l1 l2))) := by
  intro k ρ σ1 σ2 hΦ hΓ l0 R hR
  obtain ⟨_, _, hEq⟩ := semTyAt_u_inj hR
  subst hEq
  obtain ⟨RA, hRA⟩ := ha hΦ hΓ (semTyAt_u (l := l1.eval0 + 1) (Nat.lt_succ_self l1.eval0))
  have hRA' := semTyAt_step_right (T2 := .el (.lift ((a.dsubst ρ).tsubst σ2)))
    (semTyAt_mono (Nat.le_trans (Nat.le_max_left l1.eval0 l2.eval0) (Nat.le_succ _)) hRA) fun _ => .el_lift _
  let B1 : Ty k 1 := .el ((b.dsubst ρ).tsubst (TSub.lift σ1))
  let RB : FamPer k := elFamPer S (Lvl.succ (.lmax l1 l2)).eval0 B1
  have hB : ∀ {m : Nat} (τ : DSub m k) {x1 x2 : Tm m 0}, RA.rel τ x1 x2 →
      SemTyAt S (Lvl.succ (.lmax l1 l2)).eval0 ((B1.dsubst τ).tsubst1 x1)
        (((Ty.el ((Tm.lift b |>.dsubst ρ).tsubst (TSub.lift σ2))).dsubst τ).tsubst1 x2) (RB.at τ x1) := by
    intro m τ x1 x2 hx
    have hΦτ := faceSat_mono τ hΦ
    have hΓτ := ctxRel_res τ hΓ
    have hAτ : SemTyAt S l1.eval0 (((Ty.el a).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1))
        (((Ty.el a).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2)) (RA.res τ) := by
      have hD := semTyAt_dsubst τ hRA
      simpa only [Ty.dsubst, Ty.tsubst, Tm.tsubst_dsubst_comm, Tm.dsubst_comp] using hD
    have hx' : (RA.res τ).rel DSub.id x1 x2 := by simpa only [CubPer.res_rel, DSub.id_comp] using hx
    obtain ⟨Rx, hRx⟩ := hb hΦτ (ctxRel_snoc_ext hΓτ hAτ hx') (semTyAt_u (l := l2.eval0 + 1) (Nat.lt_succ_self l2.eval0))
    rw [tm_tsubst_cons, tm_tsubst_cons] at hRx
    have hRx0 : SemTyAt S l2.eval0 ((B1.dsubst τ).tsubst1 x1)
        (((Ty.el ((b.dsubst ρ).tsubst (TSub.lift σ2))).dsubst τ).tsubst1 x2) Rx := by
      simpa only [B1, Ty.dsubst, Ty.tsubst1, Ty.tsubst, Tm.tsubst1, Tm.tsubst_dsubst_comm,
        Tm.dsubst_comp, TSub.dsubst_lift] using hRx
    have hRx' : SemTyAt S (Lvl.succ (.lmax l1 l2)).eval0 ((B1.dsubst τ).tsubst1 x1)
        (((Ty.el ((Tm.lift b |>.dsubst ρ).tsubst (TSub.lift σ2))).dsubst τ).tsubst1 x2) Rx :=
      semTyAt_step_right (semTyAt_mono (Nat.le_trans (Nat.le_max_right l1.eval0 l2.eval0) (Nat.le_succ _)) hRx0)
        fun _ => .el_lift _
    rwa [elFamPer_at_eq hRx']
  exact ⟨PiPer RA RB, semTyAt_steps_both (semTyAt_pi hRA' hB)
    (fun _ => TySteps.head (.el_lift _) (TySteps.head (.el_cPi _ _) .refl))
    (fun _ => TySteps.head (.el_cPi _ _) .refl)⟩

theorem tmEqOk_lift_cSigma {S : Sig} {d n : Nat} {l1 l2 : Lvl} {Φ : FaceCtx d} {Γ : Ctx d n}
    {a : Tm d n} {b : Tm d (n + 1)}
    (ha : TermOk S Φ Γ a (.u l1)) (hb : TermOk S Φ (.snoc Γ (.el a)) b (.u l2)) :
    TmEqOk S Φ Γ (.lift (.cSigma a b)) (.cSigma (.lift a) (.lift b)) (.u (.succ (.lmax l1 l2))) := by
  intro k ρ σ1 σ2 hΦ hΓ l0 R hR
  obtain ⟨_, _, hEq⟩ := semTyAt_u_inj hR
  subst hEq
  obtain ⟨RA, hRA⟩ := ha hΦ hΓ (semTyAt_u (l := l1.eval0 + 1) (Nat.lt_succ_self l1.eval0))
  have hRA' := semTyAt_step_right (T2 := .el (.lift ((a.dsubst ρ).tsubst σ2)))
    (semTyAt_mono (Nat.le_trans (Nat.le_max_left l1.eval0 l2.eval0) (Nat.le_succ _)) hRA) fun _ => .el_lift _
  let B1 : Ty k 1 := .el ((b.dsubst ρ).tsubst (TSub.lift σ1))
  let RB : FamPer k := elFamPer S (Lvl.succ (.lmax l1 l2)).eval0 B1
  have hB : ∀ {m : Nat} (τ : DSub m k) {x1 x2 : Tm m 0}, RA.rel τ x1 x2 →
      SemTyAt S (Lvl.succ (.lmax l1 l2)).eval0 ((B1.dsubst τ).tsubst1 x1)
        (((Ty.el ((Tm.lift b |>.dsubst ρ).tsubst (TSub.lift σ2))).dsubst τ).tsubst1 x2) (RB.at τ x1) := by
    intro m τ x1 x2 hx
    have hΦτ := faceSat_mono τ hΦ
    have hΓτ := ctxRel_res τ hΓ
    have hAτ : SemTyAt S l1.eval0 (((Ty.el a).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1))
        (((Ty.el a).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2)) (RA.res τ) := by
      have hD := semTyAt_dsubst τ hRA
      simpa only [Ty.dsubst, Ty.tsubst, Tm.tsubst_dsubst_comm, Tm.dsubst_comp] using hD
    have hx' : (RA.res τ).rel DSub.id x1 x2 := by simpa only [CubPer.res_rel, DSub.id_comp] using hx
    obtain ⟨Rx, hRx⟩ := hb hΦτ (ctxRel_snoc_ext hΓτ hAτ hx') (semTyAt_u (l := l2.eval0 + 1) (Nat.lt_succ_self l2.eval0))
    rw [tm_tsubst_cons, tm_tsubst_cons] at hRx
    have hRx0 : SemTyAt S l2.eval0 ((B1.dsubst τ).tsubst1 x1)
        (((Ty.el ((b.dsubst ρ).tsubst (TSub.lift σ2))).dsubst τ).tsubst1 x2) Rx := by
      simpa only [B1, Ty.dsubst, Ty.tsubst1, Ty.tsubst, Tm.tsubst1, Tm.tsubst_dsubst_comm,
        Tm.dsubst_comp, TSub.dsubst_lift] using hRx
    have hRx' : SemTyAt S (Lvl.succ (.lmax l1 l2)).eval0 ((B1.dsubst τ).tsubst1 x1)
        (((Ty.el ((Tm.lift b |>.dsubst ρ).tsubst (TSub.lift σ2))).dsubst τ).tsubst1 x2) Rx :=
      semTyAt_step_right (semTyAt_mono (Nat.le_trans (Nat.le_max_right l1.eval0 l2.eval0) (Nat.le_succ _)) hRx0)
        fun _ => .el_lift _
    rwa [elFamPer_at_eq hRx']
  exact ⟨SigmaPer RA RB, semTyAt_steps_both (semTyAt_sigma hRA' hB)
    (fun _ => TySteps.head (.el_lift _) (TySteps.head (.el_cSigma _ _) .refl))
    (fun _ => TySteps.head (.el_cSigma _ _) .refl)⟩

theorem tmEqOk_lift_cPathP {S : Sig} {d n : Nat} {l : Lvl} {Φ : FaceCtx d} {Γ : Ctx d n}
    {a : Tm (d + 1) n} {a0 a1 : Tm d n}
    (ha : TermOk S Φ.dshift Γ.dshift a (.u l))
    (ha0 : TermOk S Φ Γ a0 (.el (a.dsubst1 .zero)))
    (ha1 : TermOk S Φ Γ a1 (.el (a.dsubst1 .one))) :
    TmEqOk S Φ Γ (.lift (.cPathP a a0 a1)) (.cPathP (.lift a) a0 a1) (.u (.succ l)) := by
  intro k ρ σ1 σ2 hΦ hΓ l0 R hR
  obtain ⟨_, _, hEq⟩ := semTyAt_u_inj hR
  subst hEq
  obtain ⟨RA, hRA⟩ := ha (faceSat_dshift_lift hΦ) (ctxRel_dshift_lift hΓ)
    (semTyAt_u (l := l.eval0 + 1) (Nat.lt_succ_self l.eval0))
  have hRA' : SemTyAt S (l.eval0 + 1) (.el ((a.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1)))
      (.el ((Tm.lift a |>.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))) RA :=
    semTyAt_step_right (semTyAt_mono (Nat.le_succ l.eval0) hRA) fun _ => .el_lift _
  have hA0 : SemTyAt S l.eval0 (((Ty.el (a.dsubst1 .zero)).dsubst ρ).tsubst σ1)
      (((Ty.el (a.dsubst1 .zero)).dsubst ρ).tsubst σ2) (RA.res (DSub.single .zero)) := by
    have hD := semTyAt_dsubst (DSub.single .zero) hRA
    simp only [Ty.dsubst, Ty.tsubst, tm_eval_dsubst1, Dim.subst]
    exact hD
  have hA1 : SemTyAt S l.eval0 (((Ty.el (a.dsubst1 .one)).dsubst ρ).tsubst σ1)
      (((Ty.el (a.dsubst1 .one)).dsubst ρ).tsubst σ2) (RA.res (DSub.single .one)) := by
    have hD := semTyAt_dsubst (DSub.single .one) hRA
    simp only [Ty.dsubst, Ty.tsubst, tm_eval_dsubst1, Dim.subst]
    exact hD
  have h0' : RA.rel (DSub.single .zero) ((a0.dsubst ρ).tsubst σ1) ((a0.dsubst ρ).tsubst σ2) := by
    simpa only [CubPer.res_rel, DSub.id_comp] using ha0 hΦ hΓ hA0
  have h1' : RA.rel (DSub.single .one) ((a1.dsubst ρ).tsubst σ1) ((a1.dsubst ρ).tsubst σ2) := by
    simpa only [CubPer.res_rel, DSub.id_comp] using ha1 hΦ hΓ hA1
  exact ⟨PathPPer RA ((a0.dsubst ρ).tsubst σ1) ((a1.dsubst ρ).tsubst σ1),
    semTyAt_steps_both (semTyAt_pathP hRA' h0' h1')
      (fun _ => TySteps.head (.el_lift _) (TySteps.head (.el_cPathP _ _ _) .refl))
      (fun _ => TySteps.head (.el_cPathP _ _ _) .refl)⟩

theorem tmEqOk_lift_cGlue {S : Sig} {d n : Nat} {l : Lvl} {Φ : FaceCtx d} {Γ : Ctx d n}
    {φ : Cof d} {t e b : Tm d n}
    (ht : TermOk S (φ :: Φ) Γ t (.u l))
    (hb : TermOk S Φ Γ b (.u l))
    (he : TermOk S (φ :: Φ) Γ e (equivTy (.el t) (.el b))) :
    TmEqOk S Φ Γ (.lift (.cGlue φ t e b)) (.cGlue φ (.lift t) e (.lift b)) (.u (.succ l)) := by
  intro k ρ σ1 σ2 hΦ hΓ l0 R hR
  obtain ⟨_, _, hEq⟩ := semTyAt_u_inj hR
  subst hEq
  obtain ⟨RB, hRB⟩ := hb hΦ hΓ (semTyAt_u (l := l.eval0 + 1) (Nat.lt_succ_self l.eval0))
  have hRB' : SemTyAt S (l.eval0 + 1) (.el ((b.dsubst ρ).tsubst σ1))
      (.el (((Tm.lift b).dsubst ρ).tsubst σ2)) RB :=
    semTyAt_step_right (semTyAt_mono (Nat.le_succ l.eval0) hRB) fun _ => .el_lift _
  have hGlue := semTyAt_el_cGlue (S := S) (j := l.eval0 + 1)
    (φ1 := φ.dsubst ρ) (φ2 := φ.dsubst ρ)
    (t1 := (t.dsubst ρ).tsubst σ1) (t2 := ((Tm.lift t).dsubst ρ).tsubst σ2)
    (e1 := (e.dsubst ρ).tsubst σ1) (e2 := (e.dsubst ρ).tsubst σ2)
    (b1 := (b.dsubst ρ).tsubst σ1) (b2 := ((Tm.lift b).dsubst ρ).tsubst σ2)
    (fun _ => Iff.rfl)
    (fun ψ hψ => by
      rw [cofSat_dsubst] at hψ
      obtain ⟨RT, hRT⟩ := ht (faceSat_cons hψ (faceSat_mono ψ hΦ)) (ctxRel_res ψ hΓ)
        (semTyAt_u (l := l.eval0 + 1) (Nat.lt_succ_self l.eval0))
      simp only [← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm] at hRT
      exact ⟨RT, semTyAt_step_right (semTyAt_mono (Nat.le_succ l.eval0) hRT) fun _ => .el_lift _⟩)
    hRB'
    (fun ψ hψ => by
      rw [cofSat_dsubst] at hψ
      have hΦψ := faceSat_cons hψ (faceSat_mono ψ hΦ)
      have hΓψ := ctxRel_res ψ hΓ
      obtain ⟨RT, hRT⟩ := ht hΦψ hΓψ (semTyAt_u (l := l.eval0 + 1) (Nat.lt_succ_self l.eval0))
      simp only [← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm] at hRT
      have hSp := splitElPer_res_eq (semTyAt_mono (Nat.le_succ l.eval0) hRT)
      rw [hSp]
      have hBψ := semTyAt_dsubst ψ hRB
      have hEqvTy := semTyAt_equivTy hRT hBψ
      have h0 := he hΦψ hΓψ (by
        rw [equivTy_dsubst, equivTy_tsubst, equivTy_tsubst]
        simpa only [Ty.dsubst, Ty.tsubst, Tm.tsubst_dsubst_comm, Tm.dsubst_comp] using hEqvTy)
      simpa only [Tm.tsubst_dsubst_comm, Tm.dsubst_comp] using h0)
  exact ⟨_, semTyAt_step_left hGlue fun _ => .el_lift _⟩

theorem tmEqOk_cGlue_face {S : Sig} {d n : Nat} {l : Lvl} {Φ : FaceCtx d} {Γ : Ctx d n}
    {φ : Cof d} {t e b : Tm d n}
    (hφ : CofEntails Φ φ) (ht : TermOk S (φ :: Φ) Γ t (.u l)) :
    TmEqOk S Φ Γ (.cGlue φ t e b) t (.u l) := by
  intro k ρ σ1 σ2 hΦ hΓ l0 R hR
  obtain ⟨_, _, hEq⟩ := semTyAt_u_inj hR
  subst hEq
  have hφρ : CofSat ρ φ := cofEntails_models hφ ρ hΦ
  have ht12 := ht (faceSat_cons hφρ hΦ) hΓ (semTyAt_u (l := l.eval0 + 1) (Nat.lt_succ_self l.eval0))
  have hUv : PerValid S (UnivPer S l.eval0 (d := k)) := perValid_univ
  have hφId : CofSat DSub.id (φ.dsubst ρ) :=
    (cofSat_dsubst DSub.id ρ φ).mpr (by simpa only [DSub.id_comp] using hφρ)
  exact hUv.trans (cGlue_face_ok hφId (hUv.refl_left ht12)) ht12

/-! ### 4C. `Glue` Introduction, Elimination, β & Typed η -/

theorem tmEqOk_glueTm_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {φ1 φ2 : Cof d} {T1 T2 B1 B2 : Ty d n} {e1 e2 t1 t2 a1 a2 : Tm d n}
    (hφ : CofEq Φ φ1 φ2)
    (hT : TyEqOk S (φ1 :: Φ) Γ T1 T2)
    (hB : TyEqOk S Φ Γ B1 B2)
    (he : TmEqOk S (φ1 :: Φ) Γ e1 e2 (equivTy T1 B1))
    (ht : TmEqOk S (φ1 :: Φ) Γ t1 t2 T1)
    (ha : TmEqOk S Φ Γ a1 a2 B1)
    (hcoh : TmEqOk S (φ1 :: Φ) Γ (.app (.fst e1) t1) a1 B1) :
    TmEqOk S Φ Γ (.glueTm φ1 T1 e1 B1 t1 a1) (.glueTm φ2 T2 e2 B2 t2 a2) (.glue φ1 T1 e1 B1) := by
  obtain ⟨lT, hT1⟩ := tyEqOk_refl_left hT
  obtain ⟨lB, hB1⟩ := tyEqOk_refl_left hB
  have he1 : TermOk S (φ1 :: Φ) Γ e1 (equivTy T1 B1) := tmEqOk_refl_left he
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨RB, hRB, hG, he1', hGlue⟩ := semTyAt_glue_eval hΦ hΓ hT1 hB1 he1
  have hREq : R = GluePer (φ1.dsubst ρ) ((e1.dsubst ρ).tsubst σ1) (SplitTyPer S (max lT lB) ((T1.dsubst ρ).tsubst σ1)) RB :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l (max lT lB)) hR)
      (semTyAt_mono (Nat.le_max_right l (max lT lB)) hGlue)
  subst R
  have hBv := semTyAt_valid hRB
  refine glueTm_ok (fun h => semTyAt_valid (hG _ h)) hBv (ψ := DSub.id)
    (fun τ => by rw [DSub.comp_id])
    (fun τ => by
      rw [DSub.comp_id, cofSat_dsubst, cofSat_dsubst]
      exact (cofEq_models hφ _ (faceSat_mono τ hΦ)).symm)
    (fun τ hτ => by
      rw [DSub.comp_id] at hτ ⊢
      have hTτ := hG τ hτ
      rw [cofSat_dsubst] at hτ
      have h0 := ht (faceSat_cons hτ (faceSat_mono τ hΦ)) (ctxRel_res τ hΓ)
        (by simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] using hTτ)
      simp only [← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm] at h0
      simpa only [CubPer.res_rel, DSub.id_comp] using h0)
    (ha hΦ hΓ hRB)
    (fun τ hτ => by
      rw [DSub.comp_id] at hτ ⊢
      rw [cofSat_dsubst] at hτ
      have hBτ := semTyAt_dsubst τ (semTyAt_refl_left hRB)
      simp only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] at hBτ
      have h0 := hcoh (faceSat_cons hτ (faceSat_mono τ hΦ)) (ctxRel_refl_left (ctxRel_res τ hΓ)) hBτ
      simp only [Tm.dsubst, Tm.tsubst] at h0
      rw [← Tm.dsubst_comp, ← Tm.dsubst_comp, ← Tm.dsubst_comp,
        ← Tm.tsubst_dsubst_comm, ← Tm.tsubst_dsubst_comm, ← Tm.tsubst_dsubst_comm] at h0
      simpa only [CubPer.res_rel, DSub.id_comp] using h0)
    (fun τ hτ => by
      rw [DSub.comp_id] at hτ ⊢
      have hTτ := hG τ hτ
      have hTv := semTyAt_valid hTτ
      have hEqv := he1' τ hτ
      rw [cofSat_dsubst] at hτ
      have hΦτ := faceSat_cons hτ (faceSat_mono τ hΦ)
      have hΓτ := ctxRel_res τ hΓ
      have ht12 : (SplitTyPer S (max lT lB) ((T1.dsubst ρ).tsubst σ1) |>.res τ).rel DSub.id
          (((t1.dsubst ρ).tsubst σ1).dsubst τ) (((t2.dsubst ρ).tsubst σ2).dsubst τ) := by
        have h0 := ht hΦτ hΓτ (by simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] using hTτ)
        rwa [← Tm.dsubst_comp, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm, ← Tm.tsubst_dsubst_comm] at h0
      have happ12 : RB.rel τ
          (.app (.fst (((e1.dsubst ρ).tsubst σ1).dsubst τ)) (((t1.dsubst ρ).tsubst σ1).dsubst τ))
          (.app (.fst (((e1.dsubst ρ).tsubst σ1).dsubst τ)) (((t2.dsubst ρ).tsubst σ2).dsubst τ)) := by
        have h0 := (perValid_equiv hTv (hBv.res_valid τ)).refl_left hEqv |>.1 DSub.id _ _ ht12
        simpa only [CubPer.res_rel, DSub.id_comp, Tm.dsubst_id] using h0
      have hBτ1 := semTyAt_dsubst τ (semTyAt_refl_left hRB)
      simp only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] at hBτ1
      have hcoh1 : RB.rel τ
          (.app (.fst (((e1.dsubst ρ).tsubst σ1).dsubst τ)) (((t1.dsubst ρ).tsubst σ1).dsubst τ))
          (((a1.dsubst ρ).tsubst σ1).dsubst τ) := by
        have h0 := hcoh hΦτ (ctxRel_refl_left hΓτ) hBτ1
        simp only [Tm.dsubst, Tm.tsubst] at h0
        rw [← Tm.dsubst_comp, ← Tm.dsubst_comp, ← Tm.dsubst_comp,
          ← Tm.tsubst_dsubst_comm, ← Tm.tsubst_dsubst_comm, ← Tm.tsubst_dsubst_comm] at h0
        simpa only [CubPer.res_rel, DSub.id_comp] using h0
      have ha12 : RB.rel τ (((a1.dsubst ρ).tsubst σ1).dsubst τ) (((a2.dsubst ρ).tsubst σ2).dsubst τ) :=
        hBv.res τ (ha hΦ hΓ hRB)
      exact hBv.trans (hBv.sym happ12) (hBv.trans hcoh1 ha12))

theorem tmEqOk_unglue_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {φ1 φ2 : Cof d} {T B1 B2 : Ty d n} {e1 e2 g1 g2 : Tm d n}
    (hφ : CofEq Φ φ1 φ2)
    (hT : TyOk S (φ1 :: Φ) Γ T)
    (hB : TyEqOk S Φ Γ B1 B2)
    (he : TmEqOk S (φ1 :: Φ) Γ e1 e2 (equivTy T B1))
    (hg : TmEqOk S Φ Γ g1 g2 (.glue φ1 T e1 B1)) :
    TmEqOk S Φ Γ (.unglue φ1 e1 B1 g1) (.unglue φ2 e2 B2 g2) B1 := by
  obtain ⟨lT, hT⟩ := hT
  obtain ⟨lB, hB1⟩ := tyEqOk_refl_left hB
  have he1 : TermOk S (φ1 :: Φ) Γ e1 (equivTy T B1) := tmEqOk_refl_left he
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨RB, hRB, hG, he1', hGlue⟩ := semTyAt_glue_eval hΦ hΓ hT hB1 he1
  have hREq : R = RB :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l (max lT lB)) hR)
      (semTyAt_mono (Nat.le_max_right l (max lT lB)) hRB)
  subst R
  have hBv := semTyAt_valid hRB
  refine unglue_ok (fun h => semTyAt_valid (hG _ h)) hBv (ψ := DSub.id)
    (fun τ => by rw [DSub.comp_id])
    (fun τ => by
      rw [DSub.comp_id, cofSat_dsubst, cofSat_dsubst]
      exact (cofEq_models hφ _ (faceSat_mono τ hΦ)).symm)
    (fun τ hτ => by
      rw [DSub.comp_id] at hτ ⊢
      exact (perValid_equiv (semTyAt_valid (hG τ hτ)) (hBv.res_valid τ)).refl_left (he1' τ hτ))
    (fun τ hτ => by
      rw [DSub.comp_id] at hτ ⊢
      have hTτ := hG τ hτ
      have hBτ := semTyAt_dsubst τ hRB
      have hEqvTy := semTyAt_equivTy hTτ hBτ
      rw [cofSat_dsubst] at hτ
      have h0 := he (faceSat_cons hτ (faceSat_mono τ hΦ)) (ctxRel_res τ hΓ) (by
        rw [equivTy_dsubst, equivTy_tsubst, equivTy_tsubst]
        simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] using hEqvTy)
      simp only [← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm] at h0
      exact (perValid_equiv (semTyAt_valid hTτ) (hBv.res_valid τ)).sym h0)
    (hg hΦ hΓ hGlue)

theorem tmEqOk_glueTm_face {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {φ : Cof d} {T B : Ty d n} {e t a : Tm d n}
    (hφ : CofEntails Φ φ)
    (hT : TyOk S (φ :: Φ) Γ T) (hB : TyOk S Φ Γ B) (he : TermOk S (φ :: Φ) Γ e (equivTy T B))
    (ht : TermOk S (φ :: Φ) Γ t T) :
    TmEqOk S Φ Γ (.glueTm φ T e B t a) t (.glue φ T e B) := by
  obtain ⟨lT, hT⟩ := hT
  obtain ⟨lB, hB⟩ := hB
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨RB, _, hG, _, hGlue⟩ := semTyAt_glue_eval hΦ hΓ hT hB he
  have hREq : R = GluePer (φ.dsubst ρ) ((e.dsubst ρ).tsubst σ1) (SplitTyPer S (max lT lB) ((T.dsubst ρ).tsubst σ1)) RB :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l (max lT lB)) hR)
      (semTyAt_mono (Nat.le_max_right l (max lT lB)) hGlue)
  subst R
  have hφρ : CofSat ρ φ := cofEntails_models hφ ρ hΦ
  have hφId : CofSat DSub.id (φ.dsubst ρ) :=
    (cofSat_dsubst DSub.id ρ φ).mpr (by simpa only [DSub.id_comp] using hφρ)
  have hT0 := hG DSub.id hφId
  have hTv := semTyAt_valid hT0
  rw [Ty.dsubst_id, Ty.dsubst_id] at hT0
  have ht12 := ht (faceSat_cons hφρ hΦ) hΓ hT0
  simp only [GluePer, hφId, ↓reduceIte]
  have hFace : (SplitTyPer S (max lT lB) ((T.dsubst ρ).tsubst σ1) |>.res DSub.id).rel DSub.id
      (((Tm.glueTm φ T e B t a).dsubst ρ).tsubst σ1) ((t.dsubst ρ).tsubst σ1) :=
    glueTm_face_eq hTv hφId (hTv.refl_left ht12)
  simpa only [CubPer.res_rel, DSub.id_comp] using hTv.trans hFace ht12

theorem tmEqOk_unglue_face {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {φ : Cof d} {T B : Ty d n} {e g : Tm d n}
    (hφ : CofEntails Φ φ)
    (hT : TyOk S (φ :: Φ) Γ T) (hB : TyOk S Φ Γ B) (he : TermOk S (φ :: Φ) Γ e (equivTy T B))
    (hg : TermOk S Φ Γ g (.glue φ T e B)) :
    TmEqOk S Φ Γ (.unglue φ e B g) (.app (.fst e) g) B := by
  obtain ⟨lT, hT⟩ := hT
  obtain ⟨lB, hB⟩ := hB
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨RB, hRB, hG, he', hGlue⟩ := semTyAt_glue_eval hΦ hΓ hT hB he
  have hREq : R = RB :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l (max lT lB)) hR)
      (semTyAt_mono (Nat.le_max_right l (max lT lB)) hRB)
  subst R
  have hBv := semTyAt_valid hRB
  have hφρ : CofSat ρ φ := cofEntails_models hφ ρ hΦ
  have hφId : CofSat DSub.id (φ.dsubst ρ) :=
    (cofSat_dsubst DSub.id ρ φ).mpr (by simpa only [DSub.id_comp] using hφρ)
  have hg12 := hg hΦ hΓ hGlue
  simp only [GluePer, hφId, ↓reduceIte] at hg12
  have he0 := he' DSub.id hφId
  rw [Tm.dsubst_id, Tm.dsubst_id] at he0
  have happ : RB.rel DSub.id (.app (.fst ((e.dsubst ρ).tsubst σ1)) ((g.dsubst ρ).tsubst σ1))
      (.app (.fst ((e.dsubst ρ).tsubst σ2)) ((g.dsubst ρ).tsubst σ2)) := by
    have h0 := he0.1 DSub.id _ _ (by simpa only [CubPer.res_rel, DSub.id_comp] using hg12)
    simpa only [CubPer.res_rel, DSub.id_comp, Tm.dsubst_id] using h0
  exact hBv.trans (unglue_face_eq hBv hφId (hBv.refl_left happ)) happ

theorem tmEqOk_unglue_beta {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {φ : Cof d} {T B : Ty d n} {e t a : Tm d n}
    (hT : TyOk S (φ :: Φ) Γ T) (hB : TyOk S Φ Γ B) (he : TermOk S (φ :: Φ) Γ e (equivTy T B))
    (ht : TermOk S (φ :: Φ) Γ t T) (ha : TermOk S Φ Γ a B)
    (hcoh : TmEqOk S (φ :: Φ) Γ (.app (.fst e) t) a B) :
    TmEqOk S Φ Γ (.unglue φ e B (.glueTm φ T e B t a)) a B := by
  obtain ⟨lT, hT⟩ := hT
  obtain ⟨lB, hB⟩ := hB
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨RB, hRB, hG, he', _⟩ := semTyAt_glue_eval hΦ hΓ hT hB he
  have hREq : R = RB :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l (max lT lB)) hR)
      (semTyAt_mono (Nat.le_max_right l (max lT lB)) hRB)
  subst R
  have hBv := semTyAt_valid hRB
  have ha12 := ha hΦ hΓ hRB
  have hBeta := unglue_beta_eq (ψ := DSub.id)
    (T' := (T.dsubst ρ).tsubst σ1) (B1 := (B.dsubst ρ).tsubst σ1)
    (B' := (B.dsubst ρ).tsubst σ1) (e' := (e.dsubst ρ).tsubst σ1)
    (RT := SplitTyPer S (max lT lB) ((T.dsubst ρ).tsubst σ1)) (RB := RB)
    (fun hτ => semTyAt_valid (hG _ (by rwa [DSub.comp_id]))) hBv
    (fun _ => Iff.rfl)
    (fun τ hτ => by
      have hTτ := semTyAt_refl_left (hG τ hτ)
      rw [cofSat_dsubst] at hτ
      have h0 := ht (faceSat_cons hτ (faceSat_mono τ hΦ)) (ctxRel_refl_left (ctxRel_res τ hΓ))
        (by simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] using hTτ)
      rw [← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm] at h0
      simpa only [CubPer.res_rel, DSub.id_comp, DSub.comp_id] using h0)
    (fun τ hτ => by
      rw [DSub.comp_id]
      exact (perValid_equiv (semTyAt_valid (hG τ hτ)) (hBv.res_valid τ)).refl_left (he' τ hτ))
    (hBv.refl_left ha12)
    (fun τ hτ => by
      rw [DSub.comp_id]
      rw [cofSat_dsubst] at hτ
      have hBτ := semTyAt_dsubst τ (semTyAt_refl_left hRB)
      simp only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] at hBτ
      have h0 := hcoh (faceSat_cons hτ (faceSat_mono τ hΦ)) (ctxRel_refl_left (ctxRel_res τ hΓ)) hBτ
      simp only [Tm.dsubst, Tm.tsubst] at h0
      rw [← Tm.dsubst_comp, ← Tm.dsubst_comp, ← Tm.dsubst_comp,
        ← Tm.tsubst_dsubst_comm, ← Tm.tsubst_dsubst_comm, ← Tm.tsubst_dsubst_comm] at h0
      simpa only [CubPer.res_rel, DSub.id_comp] using h0)
  exact hBv.trans hBeta ha12

theorem tmEqOk_glue_eta {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {φ : Cof d} {T B : Ty d n} {e g1 g2 : Tm d n}
    (hT : TyOk S (φ :: Φ) Γ T) (hB : TyOk S Φ Γ B) (he : TermOk S (φ :: Φ) Γ e (equivTy T B))
    (hg1 : TermOk S Φ Γ g1 (.glue φ T e B)) (hg2 : TermOk S Φ Γ g2 (.glue φ T e B))
    (hgT : TmEqOk S (φ :: Φ) Γ g1 g2 T)
    (hu : TmEqOk S Φ Γ (.unglue φ e B g1) (.unglue φ e B g2) B) :
    TmEqOk S Φ Γ g1 g2 (.glue φ T e B) := by
  obtain ⟨lT, hT⟩ := hT
  obtain ⟨lB, hB⟩ := hB
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨RB, hRB, hG, he', hGlue⟩ := semTyAt_glue_eval hΦ hΓ hT hB he
  have hREq : R = GluePer (φ.dsubst ρ) ((e.dsubst ρ).tsubst σ1) (SplitTyPer S (max lT lB) ((T.dsubst ρ).tsubst σ1)) RB :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l (max lT lB)) hR)
      (semTyAt_mono (Nat.le_max_right l (max lT lB)) hGlue)
  subst R
  have hBv := semTyAt_valid hRB
  have hGv := semTyAt_valid hGlue
  have hg1l := hg1 hΦ (ctxRel_refl_left hΓ) (semTyAt_refl_left hGlue)
  have hg2r := hg2 hΦ (ctxRel_refl_right hΓ) (semTyAt_refl_right hGlue)
  have heta1 := glue_eta_eq (fun h => semTyAt_valid (hG _ h)) hBv (ψ := DSub.id)
    (T1 := (T.dsubst ρ).tsubst σ1) (B1 := (B.dsubst ρ).tsubst σ1)
    (fun τ => by rw [DSub.comp_id])
    (fun τ hτ => by
      rw [DSub.comp_id] at hτ ⊢
      exact (perValid_equiv (semTyAt_valid (hG τ hτ)) (hBv.res_valid τ)).refl_left (he' τ hτ))
    hg1l
  have heta2 := glue_eta_eq (fun h => semTyAt_valid (hG _ h)) hBv (ψ := DSub.id)
    (T1 := (T.dsubst ρ).tsubst σ2) (B1 := (B.dsubst ρ).tsubst σ2)
    (fun τ => by rw [DSub.comp_id])
    (fun τ hτ => by
      rw [DSub.comp_id] at hτ ⊢
      exact (perValid_equiv (semTyAt_valid (hG τ hτ)) (hBv.res_valid τ)).sym (he' τ hτ))
    hg2r
  have hGlue12 : (GluePer (φ.dsubst ρ) ((e.dsubst ρ).tsubst σ1)
      (SplitTyPer S (max lT lB) ((T.dsubst ρ).tsubst σ1)) RB).rel DSub.id
      (.glueTm (φ.dsubst ρ) ((T.dsubst ρ).tsubst σ1) ((e.dsubst ρ).tsubst σ1) ((B.dsubst ρ).tsubst σ1)
        ((g1.dsubst ρ).tsubst σ1) (.unglue (φ.dsubst ρ) ((e.dsubst ρ).tsubst σ1) ((B.dsubst ρ).tsubst σ1) ((g1.dsubst ρ).tsubst σ1)))
      (.glueTm (φ.dsubst ρ) ((T.dsubst ρ).tsubst σ2) ((e.dsubst ρ).tsubst σ2) ((B.dsubst ρ).tsubst σ2)
        ((g2.dsubst ρ).tsubst σ2) (.unglue (φ.dsubst ρ) ((e.dsubst ρ).tsubst σ2) ((B.dsubst ρ).tsubst σ2) ((g2.dsubst ρ).tsubst σ2))) := by
    refine glueTm_ok (fun h => semTyAt_valid (hG _ h)) hBv (ψ := DSub.id)
      (fun τ => by rw [DSub.comp_id]) (fun τ => by rw [DSub.comp_id])
      (fun τ hτ => by
        rw [DSub.comp_id] at hτ ⊢
        have hTτ := hG τ hτ
        rw [cofSat_dsubst] at hτ
        have h0 := hgT (faceSat_cons hτ (faceSat_mono τ hΦ)) (ctxRel_res τ hΓ)
          (by simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] using hTτ)
        simp only [← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm] at h0
        simpa only [CubPer.res_rel, DSub.id_comp] using h0)
      (hu hΦ hΓ hRB)
      (fun τ hτ => by
        rw [DSub.comp_id] at hτ ⊢
        have hTτ := hG τ hτ
        have hTv := semTyAt_valid hTτ
        have hg1τ : (SplitTyPer S (max lT lB) ((T.dsubst ρ).tsubst σ1) |>.res τ).rel DSub.id
            (((g1.dsubst ρ).tsubst σ1).dsubst τ) (((g1.dsubst ρ).tsubst σ1).dsubst τ) := by
          have h0 := hGv.res τ hg1l
          rw [DSub.comp_id] at h0
          simp only [GluePer, hτ, ↓reduceIte] at h0
          simpa only [CubPer.res_rel, DSub.id_comp] using h0
        have happ : RB.rel τ
            (.app (.fst (((e.dsubst ρ).tsubst σ1).dsubst τ)) (((g1.dsubst ρ).tsubst σ1).dsubst τ))
            (.app (.fst (((e.dsubst ρ).tsubst σ1).dsubst τ)) (((g1.dsubst ρ).tsubst σ1).dsubst τ)) := by
          have h0 := (perValid_equiv hTv (hBv.res_valid τ)).refl_left (he' τ hτ) |>.1 DSub.id _ _ hg1τ
          simpa only [CubPer.res_rel, DSub.id_comp, Tm.dsubst_id] using h0
        have huf := unglue_face_eq hBv (ψ := τ) (B1 := ((B.dsubst ρ).tsubst σ1).dsubst τ)
          ((cofSat_dsubst DSub.id τ (φ.dsubst ρ)).mpr (by simpa only [DSub.id_comp] using hτ)) happ
        exact hBv.sym huf)
      (fun τ hτ => by
        rw [DSub.comp_id] at hτ ⊢
        have hTτ := hG τ hτ
        have hTv := semTyAt_valid hTτ
        have hg2τ : (SplitTyPer S (max lT lB) ((T.dsubst ρ).tsubst σ1) |>.res τ).rel DSub.id
            (((g2.dsubst ρ).tsubst σ2).dsubst τ) (((g2.dsubst ρ).tsubst σ2).dsubst τ) := by
          have h0 := hGv.res τ hg2r
          rw [DSub.comp_id] at h0
          simp only [GluePer, hτ, ↓reduceIte] at h0
          simpa only [CubPer.res_rel, DSub.id_comp] using h0
        have happ12 : RB.rel τ
            (.app (.fst (((e.dsubst ρ).tsubst σ1).dsubst τ)) (((g2.dsubst ρ).tsubst σ2).dsubst τ))
            (.app (.fst (((e.dsubst ρ).tsubst σ2).dsubst τ)) (((g2.dsubst ρ).tsubst σ2).dsubst τ)) := by
          have h0 := (he' τ hτ).1 DSub.id _ _ hg2τ
          simpa only [CubPer.res_rel, DSub.id_comp, Tm.dsubst_id] using h0
        have huf := unglue_face_eq hBv (ψ := τ) (B1 := ((B.dsubst ρ).tsubst σ2).dsubst τ)
          ((cofSat_dsubst DSub.id τ (φ.dsubst ρ)).mpr (by simpa only [DSub.id_comp] using hτ))
          (hBv.refl_right happ12)
        exact hBv.trans happ12 (hBv.sym huf))
  exact hGv.trans heta1 (hGv.trans hGlue12 (hGv.sym heta2))

/-! ### 4D. Dependent Kan Composition (`com`) & `fhcom` Rules -/

theorem tmEqOk_com_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A A' : Ty (d + 1) n} {r1 r2 r1' r2' : Dim d} {φ1 φ2 : Cof d}
    {t1 t2 : Tm (d + 1) n} {b1 b2 : Tm d n}
    (hA : TyEqOk S Φ.dshift Γ.dshift A A')
    (hrr : CofEntails Φ (.ceq r1 r2)) (hrr' : CofEntails Φ (.ceq r1' r2'))
    (hφ : CofEq Φ φ1 φ2)
    (ht : TmEqOk S (φ1.dshift :: Φ.dshift) Γ.dshift t1 t2 A)
    (hb : TmEqOk S Φ Γ b1 b2 (A.dsubst1 r1))
    (hbd : TmEqOk S (φ1 :: Φ) Γ (t1.dsubst1 r1) b1 (A.dsubst1 r1)) :
    TmEqOk S Φ Γ (.com A r1 r1' φ1 t1 b1) (.com A' r2 r2' φ2 t2 b2) (A.dsubst1 r1') := by
  have hAA := tyEqOk_refl_left hA
  obtain ⟨lA, hA⟩ := hA
  obtain ⟨lA1, hAA⟩ := hAA
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨RA, hRA⟩ := hA (faceSat_dshift_lift hΦ) (ctxRel_dshift_lift hΓ)
  obtain ⟨RA1, hRA1⟩ := hAA (faceSat_dshift_lift hΦ) (ctxRel_dshift_lift hΓ)
  let lm := max lA lA1
  have hRAm := semTyAt_mono (Nat.le_max_left lA lA1) hRA
  have hRA1m := semTyAt_mono (Nat.le_max_right lA lA1) hRA1
  have hEqRA : RA1 = RA := semTyAt_unique_left hRA1m hRAm
  rw [hEqRA] at hRA1m
  have hRAt := semTyAt_dsubst (DSub.single (r1'.subst ρ)) hRA1m
  rw [← Ty.dsubst1, ← Ty.dsubst1, ← ty_eval_dsubst1, ← ty_eval_dsubst1] at hRAt
  have hREq : R = RA.res (DSub.single (r1'.subst ρ)) :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lm) hR)
      (semTyAt_mono (Nat.le_max_right l lm) hRAt)
  subst R
  have hrrEq : r1.subst ρ = r2.subst ρ := cofEntails_models hrr ρ hΦ
  have hrr'Eq : r1'.subst ρ = r2'.subst ρ := cofEntails_models hrr' ρ hΦ
  have hCom := semTyAt_com hRAm (r1.subst ρ) (r1'.subst ρ) (φ1.dsubst ρ) (φ2.dsubst ρ)
    ((t1.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1))
    ((t2.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
    ((b1.dsubst ρ).tsubst σ1) ((b2.dsubst ρ).tsubst σ2)
    (fun τ => by rw [cofSat_dsubst, cofSat_dsubst]; exact cofEq_models hφ _ (faceSat_mono τ hΦ))
    (fun τ hτ => by
      rw [cofSat_dsubst] at hτ
      have hΦτ := faceSat_dshift_cons_lift (faceSat_mono τ hΦ) hτ
      have hΓτ := ctxRel_dshift_lift (ctxRel_res τ hΓ)
      have hAτ := semTyAt_dsubst (DSub.lift τ) hRA1m
      simp only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, DSub.lift_comp, TSub.dsubst_dshift] at hAτ
      have h0 := ht hΦτ hΓτ hAτ
      rw [← TSub.dsubst_dshift, ← TSub.dsubst_dshift, ← DSub.lift_comp,
        ← Tm.dsubst_comp, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm, ← Tm.tsubst_dsubst_comm] at h0
      simpa only [CubPer.res_rel, DSub.id_comp] using h0)
    (by
      have hAr := semTyAt_dsubst (DSub.single (r1.subst ρ)) hRA1m
      rw [← Ty.dsubst1, ← Ty.dsubst1, ← ty_eval_dsubst1, ← ty_eval_dsubst1] at hAr
      simpa only [CubPer.res_rel, DSub.id_comp] using hb hΦ hΓ hAr)
    (fun τ hτ => by
      rw [cofSat_dsubst] at hτ
      have hAr := semTyAt_dsubst (DSub.single (r1.subst ρ)) (semTyAt_refl_left hRA1m)
      rw [← Ty.dsubst1, ← ty_eval_dsubst1] at hAr
      have hArτ := semTyAt_dsubst τ hAr
      rw [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, CubPer.res_comp] at hArτ
      have h0 := hbd (faceSat_cons hτ (faceSat_mono τ hΦ)) (ctxRel_refl_left (ctxRel_res τ hΓ)) hArτ
      rw [← Tm.dsubst_comp, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm, ← Tm.tsubst_dsubst_comm,
        tm_eval_dsubst1] at h0
      simpa only [CubPer.res_rel, DSub.id_comp] using h0)
  simp only [Tm.dsubst, Tm.tsubst, CubPer.res_rel, DSub.id_comp, ← hrrEq, ← hrr'Eq]
  exact hCom

private theorem semTyAt_dshift_lift_eval {S : Sig} {l k m d n : Nat}
    {A : Ty d n} {ρ : DSub k d} {σ1 σ2 : TSub k 0 n} {R : CubPer k}
    (τ : DSub m k)
    (hA : SemTyAt S l ((A.dsubst ρ).tsubst σ1) ((A.dsubst ρ).tsubst σ2) R) :
    SemTyAt S l
      ((A.dshift.dsubst (DSub.lift (DSub.comp τ ρ))).tsubst (TSub.dshift (TSub.dsubst τ σ1)))
      ((A.dshift.dsubst (DSub.lift (DSub.comp τ ρ))).tsubst (TSub.dshift (TSub.dsubst τ σ2)))
      (R.res (DSub.comp DSub.shift τ)) := by
  have hD := semTyAt_dsubst (DSub.comp DSub.shift τ) hA
  have h1 : ∀ (σ : TSub k 0 n),
      ((A.dsubst ρ).tsubst σ).dsubst (DSub.comp DSub.shift τ) =
      (A.dshift.dsubst (DSub.lift (DSub.comp τ ρ))).tsubst (TSub.dshift (TSub.dsubst τ σ)) := fun σ => by
    rw [ty_dshift_dsubst_eval, Ty.dshift, ← Ty.dsubst_comp, Ty.tsubst_dsubst_comm, Ty.dsubst_comp]
  rwa [h1, h1] at hD

theorem tmEqOk_fhcom_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A A' : Ty d n} {r1 r2 r1' r2' : Dim d} {φ1 φ2 : Cof d}
    {t1 t2 : Tm (d + 1) n} {b1 b2 : Tm d n}
    (hf1 : A.hasFhcom = true) (hf2 : A'.hasFhcom = true)
    (hA : TyEqOk S Φ Γ A A')
    (hrr : CofEntails Φ (.ceq r1 r2)) (hrr' : CofEntails Φ (.ceq r1' r2'))
    (hφ : CofEq Φ φ1 φ2)
    (ht : TmEqOk S (φ1.dshift :: Φ.dshift) Γ.dshift t1 t2 A.dshift)
    (hb : TmEqOk S Φ Γ b1 b2 A)
    (hbd : TmEqOk S (φ1 :: Φ) Γ (t1.dsubst1 r1) b1 A) :
    TmEqOk S Φ Γ (.fhcom A r1 r1' φ1 t1 b1) (.fhcom A' r2 r2' φ2 t2 b2) A := by
  have hAA := tyEqOk_refl_left hA
  obtain ⟨lA, hA⟩ := hA
  obtain ⟨lA1, hAA⟩ := hAA
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨RA, hRA⟩ := hA hΦ hΓ
  obtain ⟨RA1, hRA1⟩ := hAA hΦ hΓ
  let lm := max lA lA1
  have hRAm := semTyAt_mono (Nat.le_max_left lA lA1) hRA
  have hRA1m := semTyAt_mono (Nat.le_max_right lA lA1) hRA1
  have hEqRA : RA1 = RA := semTyAt_unique_left hRA1m hRAm
  rw [hEqRA] at hRA1m
  have hREq : R = RA :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lm) hR)
      (semTyAt_mono (Nat.le_max_right l lm) hRA1m)
  subst R
  have hrrEq : r1.subst ρ = r2.subst ρ := cofEntails_models hrr ρ hΦ
  have hrr'Eq : r1'.subst ρ = r2'.subst ρ := cofEntails_models hrr' ρ hΦ
  have hFh := semTyAt_fhcom hRAm
    (by simpa only [Ty.hasFhcom_tsubst, Ty.hasFhcom_dsubst] using hf1)
    (by simpa only [Ty.hasFhcom_tsubst, Ty.hasFhcom_dsubst] using hf2)
    (r1.subst ρ) (r1'.subst ρ) (φ1.dsubst ρ) (φ2.dsubst ρ)
    ((t1.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1))
    ((t2.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
    ((b1.dsubst ρ).tsubst σ1) ((b2.dsubst ρ).tsubst σ2)
    (fun τ => by rw [cofSat_dsubst, cofSat_dsubst]; exact cofEq_models hφ _ (faceSat_mono τ hΦ))
    (fun τ hτ => by
      rw [cofSat_dsubst] at hτ
      have h0 := ht (faceSat_dshift_cons_lift (faceSat_mono τ hΦ) hτ)
        (ctxRel_dshift_lift (ctxRel_res τ hΓ)) (semTyAt_dshift_lift_eval τ hRA1m)
      rw [← TSub.dsubst_dshift, ← TSub.dsubst_dshift, ← DSub.lift_comp,
        ← Tm.dsubst_comp, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm, ← Tm.tsubst_dsubst_comm] at h0
      simpa only [CubPer.res_rel, DSub.id_comp] using h0)
    (hb hΦ hΓ hRA1m)
    (fun τ hτ => by
      rw [cofSat_dsubst] at hτ
      have hAτ := semTyAt_dsubst τ (semTyAt_refl_left hRA1m)
      simp only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] at hAτ
      have h0 := hbd (faceSat_cons hτ (faceSat_mono τ hΦ)) (ctxRel_refl_left (ctxRel_res τ hΓ)) hAτ
      rw [← Tm.dsubst_comp, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm, ← Tm.tsubst_dsubst_comm,
        tm_eval_dsubst1] at h0
      simpa only [CubPer.res_rel, DSub.id_comp] using h0)
  simp only [Tm.dsubst, Tm.tsubst, ← hrrEq, ← hrr'Eq]
  exact hFh

theorem tmEqOk_com_refl {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hrr : CofEntails Φ (.ceq r r'))
    (hb : TermOk S Φ Γ b (A.dsubst1 r)) :
    TmEqOk S Φ Γ (.com A r r' φ t b) b (A.dsubst1 r') := by
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  have hrrEq : r.subst ρ = r'.subst ρ := cofEntails_models hrr ρ hΦ
  have hR' : SemTyAt S l (((A.dsubst1 r).dsubst ρ).tsubst σ1) (((A.dsubst1 r).dsubst ρ).tsubst σ2) R := by
    rw [ty_eval_dsubst1, ty_eval_dsubst1, hrrEq, ← ty_eval_dsubst1, ← ty_eval_dsubst1]; exact hR
  have hb12 := hb hΦ hΓ hR'
  have hRv := semTyAt_valid hR
  exact hRv.trans (com_refl_eq hRv hrrEq (hRv.refl_left hb12)) hb12

theorem tmEqOk_com_face {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hφ : CofEntails Φ φ)
    (ht : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift t A)
    (hbd : TmEqOk S (φ :: Φ) Γ (t.dsubst1 r) b (A.dsubst1 r)) :
    TmEqOk S Φ Γ (.com A r r' φ t b) (t.dsubst1 r') (A.dsubst1 r') := by
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  have hRv := semTyAt_valid hR
  have hφρ : CofSat ρ φ := cofEntails_models hφ ρ hΦ
  have hφId : CofSat DSub.id (φ.dsubst ρ) :=
    (cofSat_dsubst DSub.id ρ φ).mpr (by simpa only [DSub.id_comp] using hφρ)
  have hΦr' : FaceSat (dsubExt ρ (r'.subst ρ)) (φ.dshift :: Φ.dshift) := by
    refine faceSat_cons ?_ (by rw [faceSat_dshift_iff, dsubExt_comp_shift]; exact hΦ)
    rw [Cof.dshift, cofSat_dsubst, dsubExt_comp_shift]; exact hφρ
  have hΓr' : CtxRel S Γ.dshift (dsubExt ρ (r'.subst ρ)) σ1 σ2 := by
    rw [ctxRel_dshift_iff, dsubExt_comp_shift]; exact hΓ
  have hAr' : SemTyAt S l ((A.dsubst (dsubExt ρ (r'.subst ρ))).tsubst σ1)
      ((A.dsubst (dsubExt ρ (r'.subst ρ))).tsubst σ2) R := by
    have hEq : ∀ (σ : TSub k 0 n),
        (A.dsubst (dsubExt ρ (r'.subst ρ))).tsubst σ = ((A.dsubst1 r').dsubst ρ).tsubst σ := fun σ => by
      rw [Ty.dsubst1, Ty.dsubst_comp, dsub_comp_single]
    rwa [hEq, hEq]
  have ht12 := ht hΦr' hΓr' hAr'
  have htrEq : ∀ (σ : TSub k 0 n),
      (t.dsubst (dsubExt ρ (r'.subst ρ))).tsubst σ = ((t.dsubst1 r').dsubst ρ).tsubst σ := fun σ => by
    rw [Tm.dsubst1, Tm.dsubst_comp, dsub_comp_single]
  rw [htrEq, htrEq] at ht12
  have hFace := com_face_eq hRv (ψ := DSub.id)
    (A := (A.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1))
    (r := r.subst ρ) (r' := r'.subst ρ) (φ := φ.dsubst ρ)
    (t := (t.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1))
    (b := (b.dsubst ρ).tsubst σ1)
    hφId (by rw [← tm_eval_dsubst1]; exact hRv.refl_left ht12)
    (fun τ hrrτ => by
      have hArτ : SemTyAt S l (((A.dsubst1 r).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1))
          (((A.dsubst1 r).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1)) (R.res τ) := by
        have hD := semTyAt_dsubst τ (semTyAt_refl_left hR)
        rw [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, ty_eval_dsubst1] at hD
        rw [ty_eval_dsubst1, ← Dim.subst_comp, hrrτ, Dim.subst_comp]
        exact hD
      have h0 := hbd (faceSat_cons (cofSat_mono τ ρ φ hφρ) (faceSat_mono τ hΦ))
        (ctxRel_refl_left (ctxRel_res τ hΓ)) hArτ
      rw [tm_eval_dsubst1, ← Dim.subst_comp, hrrτ, Dim.subst_comp, ← tm_eval_dsubst1,
        ← Tm.dsubst_comp, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm, ← Tm.tsubst_dsubst_comm] at h0
      rw [← tm_eval_dsubst1, DSub.comp_id]
      exact hRv.sym (by simpa only [CubPer.res_rel, DSub.id_comp] using h0))
  rw [← tm_eval_dsubst1] at hFace
  exact hRv.trans hFace ht12

theorem tmEqOk_com_fhcom {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hd : A.isDiscreteHead = true)
    (hA : TyOk S Φ Γ A)
    (ht : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift t A.dshift)
    (hb : TermOk S Φ Γ b A)
    (hbd : TmEqOk S (φ :: Φ) Γ (t.dsubst1 r) b A) :
    TmEqOk S Φ Γ (.com A.dshift r r' φ t b) (.fhcom A r r' φ t b) A := by
  have hf : A.hasFhcom = true := Ty.hasFhcom_of_isDiscreteHead hd
  have hCong : TermOk S Φ Γ (.fhcom A r r' φ t b) A :=
    tmEqOk_fhcom_cong hf hf hA (CofEntails.refl r) (CofEntails.refl r')
      ⟨CofEntails.head _ _, CofEntails.head _ _⟩ ht hb hbd
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  have hRv := semTyAt_valid hR
  have hFh12 := hCong hΦ hΓ hR
  have hA1 := semTyAt_refl_left hR
  have hEq1 := semTyAt_com_fhcom_eq hA1
    (by simpa only [Ty.isDiscreteHead_tsubst, Ty.isDiscreteHead_dsubst] using hd)
    (r.subst ρ) (r'.subst ρ) (φ.dsubst ρ)
    ((t.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1)) ((b.dsubst ρ).tsubst σ1)
    (fun τ hτ => by
      rw [cofSat_dsubst] at hτ
      have h0 := ht (faceSat_dshift_cons_lift (faceSat_mono τ hΦ) hτ)
        (ctxRel_dshift_lift (ctxRel_refl_left (ctxRel_res τ hΓ))) (semTyAt_dshift_lift_eval τ hA1)
      rw [← TSub.dsubst_dshift, ← DSub.lift_comp, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm] at h0
      simpa only [CubPer.res_rel, DSub.id_comp] using h0)
    (hb hΦ (ctxRel_refl_left hΓ) hA1)
    (fun τ hτ => by
      rw [cofSat_dsubst] at hτ
      have hAτ := semTyAt_dsubst τ hA1
      rw [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] at hAτ
      have h0 := hbd (faceSat_cons hτ (faceSat_mono τ hΦ)) (ctxRel_refl_left (ctxRel_res τ hΓ)) hAτ
      rw [← Tm.dsubst_comp, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm, ← Tm.tsubst_dsubst_comm,
        tm_eval_dsubst1] at h0
      simpa only [CubPer.res_rel, DSub.id_comp] using h0)
  rw [← ty_dshift_dsubst_eval] at hEq1
  exact hRv.trans hEq1 hFh12

theorem tmEqOk_com_pi {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {B : Ty (d + 1) (n + 1)}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hA : TyOk S Φ.dshift Γ.dshift A)
    (hB : TyOk S Φ.dshift (.snoc Γ.dshift A) B)
    (ht : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift t (.pi A B))
    (hb : TermOk S Φ Γ b (.pi (A.dsubst1 r) (B.dsubst1 r)))
    (hbd : TmEqOk S (φ :: Φ) Γ (t.dsubst1 r) b (.pi (A.dsubst1 r) (B.dsubst1 r))) :
    TmEqOk S Φ Γ (.com (.pi A B) r r' φ t b) (comPiReduct A B r r' φ t b)
      (.pi (A.dsubst1 r') (B.dsubst1 r')) := by
  have hPi : TyOk S Φ.dshift Γ.dshift (.pi A B) := tyEqOk_pi hA hB
  have hCong : TermOk S Φ Γ (.com (.pi A B) r r' φ t b) (.pi (A.dsubst1 r') (B.dsubst1 r')) :=
    tmEqOk_com_cong hPi (CofEntails.refl r) (CofEntails.refl r')
      ⟨CofEntails.head _ _, CofEntails.head _ _⟩ ht hb hbd
  obtain ⟨lA, hA⟩ := hA
  obtain ⟨lB, hB⟩ := hB
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  have hRv := semTyAt_valid hR
  have hCom12 := hCong hΦ hΓ hR
  have hΓ2 := ctxRel_refl_right hΓ
  obtain ⟨RA, hRA⟩ := hA (faceSat_dshift_lift hΦ) (ctxRel_dshift_lift hΓ2)
  let lm := max lA lB
  have hRAm := semTyAt_mono (Nat.le_max_left lA lB) hRA
  let A2 := (A.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)
  let B2 := (B.dsubst (DSub.lift ρ)).tsubst (TSub.lift (TSub.dshift σ2))
  let RB : FamPer (k + 1) := elFamPer S lm B2
  have hBfam : ∀ {m : Nat} (ψ : DSub m (k + 1)) {a1 a2 : Tm m 0}, RA.rel ψ a1 a2 →
      SemTyAt S lm ((B2.dsubst ψ).tsubst1 a1) ((B2.dsubst ψ).tsubst1 a2) (RB.at ψ a1) := by
    intro m ψ a1 a2 ha
    have hΦψ : FaceSat (DSub.comp ψ (DSub.lift ρ)) Φ.dshift := faceSat_mono ψ (faceSat_dshift_lift hΦ)
    have hΓψ : CtxRel S Γ.dshift (DSub.comp ψ (DSub.lift ρ)) (TSub.dsubst ψ (TSub.dshift σ2)) (TSub.dsubst ψ (TSub.dshift σ2)) :=
      ctxRel_res ψ (ctxRel_dshift_lift hΓ2)
    have hAψ : SemTyAt S lm ((A.dsubst (DSub.comp ψ (DSub.lift ρ))).tsubst (TSub.dsubst ψ (TSub.dshift σ2)))
        ((A.dsubst (DSub.comp ψ (DSub.lift ρ))).tsubst (TSub.dsubst ψ (TSub.dshift σ2))) (RA.res ψ) := by
      have hD := semTyAt_dsubst ψ hRAm
      rwa [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] at hD
    have ha' : (RA.res ψ).rel DSub.id a1 a2 := by simpa only [CubPer.res_rel, DSub.id_comp] using ha
    obtain ⟨Rx, hRx⟩ := hB hΦψ (ctxRel_snoc_ext hΓψ hAψ ha')
    have hRxm := semTyAt_mono (Nat.le_max_right lA lB) hRx
    have hRxm' : SemTyAt S lm ((B2.dsubst ψ).tsubst1 a1) ((B2.dsubst ψ).tsubst1 a2) Rx := by
      simpa only [B2, ty_tsubst_cons, Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift] using hRxm
    rwa [elFamPer_at_eq hRxm']
  have hPi2 := semTyAt_pi hRAm hBfam
  have hPi2r' : SemTyAt S lm ((((Ty.pi A B).dsubst1 r').dsubst ρ).tsubst σ2)
      ((((Ty.pi A B).dsubst1 r').dsubst ρ).tsubst σ2) ((PiPer RA RB).res (DSub.single (r'.subst ρ))) := by
    rw [ty_eval_dsubst1]; exact semTyAt_dsubst (DSub.single (r'.subst ρ)) hPi2
  have hREq : R = (PiPer RA RB).res (DSub.single (r'.subst ρ)) :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lm) (semTyAt_refl_right hR))
      (semTyAt_mono (Nat.le_max_right l lm) hPi2r')
  subst R
  have hEq2 : (PiPer RA RB).rel (DSub.single (r'.subst ρ))
      (Tm.com (.pi ((A.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)) B2)
        (r.subst ρ) (r'.subst ρ) (φ.dsubst ρ)
        ((t.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
        ((b.dsubst ρ).tsubst σ2))
      (comPiReduct ((A.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)) B2
        (r.subst ρ) (r'.subst ρ) (φ.dsubst ρ)
        ((t.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
        ((b.dsubst ρ).tsubst σ2)) :=
    semTyAt_com_pi_eq hRAm hBfam (r.subst ρ) (r'.subst ρ) (φ.dsubst ρ)
    ((t.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)) ((b.dsubst ρ).tsubst σ2)
    (fun τ hτ => by
      rw [cofSat_dsubst] at hτ
      have hPiτ := semTyAt_dsubst (DSub.lift τ) hPi2
      have hPiτ' : SemTyAt S lm
          (((Ty.pi A B).dsubst (DSub.lift (DSub.comp τ ρ))).tsubst (TSub.dshift (TSub.dsubst τ σ2)))
          (((Ty.pi A B).dsubst (DSub.lift (DSub.comp τ ρ))).tsubst (TSub.dshift (TSub.dsubst τ σ2)))
          ((PiPer RA RB).res (DSub.lift τ)) := by
        simpa only [B2, Ty.dsubst, Ty.tsubst, Ty.tsubst_dsubst_comm, Ty.dsubst_comp,
          DSub.lift_comp, TSub.dsubst_lift, TSub.dsubst_dshift] using hPiτ
      have h0 : ((PiPer RA RB).res (DSub.lift τ)).rel DSub.id
          ((t.dsubst (DSub.lift (DSub.comp τ ρ))).tsubst (TSub.dshift (TSub.dsubst τ σ2)))
          ((t.dsubst (DSub.lift (DSub.comp τ ρ))).tsubst (TSub.dshift (TSub.dsubst τ σ2))) :=
        ht (faceSat_dshift_cons_lift (faceSat_mono τ hΦ) hτ) (ctxRel_dshift_lift (ctxRel_res τ hΓ2)) hPiτ'
      rw [← TSub.dsubst_dshift, ← DSub.lift_comp, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm,
        CubPer.res_rel, DSub.id_comp] at h0
      exact @h0)
    (by
      have hPir : SemTyAt S lm ((((Ty.pi A B).dsubst1 r).dsubst ρ).tsubst σ2)
          ((((Ty.pi A B).dsubst1 r).dsubst ρ).tsubst σ2) ((PiPer RA RB).res (DSub.single (r.subst ρ))) := by
        rw [ty_eval_dsubst1]; exact semTyAt_dsubst (DSub.single (r.subst ρ)) hPi2
      have h0 : ((PiPer RA RB).res (DSub.single (r.subst ρ))).rel DSub.id
          ((b.dsubst ρ).tsubst σ2) ((b.dsubst ρ).tsubst σ2) := hb hΦ hΓ2 hPir
      rw [CubPer.res_rel, DSub.id_comp] at h0
      exact @h0)
    (fun τ hτ => by
      rw [cofSat_dsubst] at hτ
      have hPir : SemTyAt S lm ((((Ty.pi A B).dsubst1 r).dsubst ρ).tsubst σ2)
          ((((Ty.pi A B).dsubst1 r).dsubst ρ).tsubst σ2) ((PiPer RA RB).res (DSub.single (r.subst ρ))) := by
        rw [ty_eval_dsubst1]; exact semTyAt_dsubst (DSub.single (r.subst ρ)) hPi2
      have hPirτ := semTyAt_dsubst τ hPir
      rw [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, CubPer.res_comp] at hPirτ
      have h0 : ((PiPer RA RB).res (DSub.comp τ (DSub.single (r.subst ρ)))).rel DSub.id
          (((t.dsubst1 r).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2))
          ((b.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2)) :=
        hbd (faceSat_cons hτ (faceSat_mono τ hΦ)) (ctxRel_res τ hΓ2) hPirτ
      rw [← Tm.dsubst_comp, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm, ← Tm.tsubst_dsubst_comm,
        tm_eval_dsubst1, CubPer.res_rel, DSub.id_comp] at h0
      exact @h0)
  rw [comPiReduct_dsubst, comPiReduct_tsubst]
  have hEq2' : ((PiPer RA RB).res (DSub.single (r'.subst ρ))).rel DSub.id
      (((Tm.com (.pi A B) r r' φ t b).dsubst ρ).tsubst σ2)
      (comPiReduct ((A.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
        ((B.dsubst (DSub.lift ρ)).tsubst (TSub.lift (TSub.dshift σ2)))
        (r.subst ρ) (r'.subst ρ) (φ.dsubst ρ)
        ((t.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
        ((b.dsubst ρ).tsubst σ2)) := by
    rw [CubPer.res_rel, DSub.id_comp]; exact @hEq2
  exact fun {m} => hRv.trans @hCom12 @hEq2'

theorem tmEqOk_com_sigma {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {B : Ty (d + 1) (n + 1)}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hA : TyOk S Φ.dshift Γ.dshift A)
    (hB : TyOk S Φ.dshift (.snoc Γ.dshift A) B)
    (ht : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift t (.sigma A B))
    (hb : TermOk S Φ Γ b (.sigma (A.dsubst1 r) (B.dsubst1 r)))
    (hbd : TmEqOk S (φ :: Φ) Γ (t.dsubst1 r) b (.sigma (A.dsubst1 r) (B.dsubst1 r))) :
    TmEqOk S Φ Γ (.com (.sigma A B) r r' φ t b) (comSigmaReduct A B r r' φ t b)
      (.sigma (A.dsubst1 r') (B.dsubst1 r')) := by
  have hSig : TyOk S Φ.dshift Γ.dshift (.sigma A B) := tyEqOk_sigma hA hB
  have hCong : TermOk S Φ Γ (.com (.sigma A B) r r' φ t b) (.sigma (A.dsubst1 r') (B.dsubst1 r')) :=
    tmEqOk_com_cong hSig (CofEntails.refl r) (CofEntails.refl r')
      ⟨CofEntails.head _ _, CofEntails.head _ _⟩ ht hb hbd
  obtain ⟨lA, hA⟩ := hA
  obtain ⟨lB, hB⟩ := hB
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  have hRv := semTyAt_valid hR
  have hCom12 := hCong hΦ hΓ hR
  have hΓ2 := ctxRel_refl_right hΓ
  obtain ⟨RA, hRA⟩ := hA (faceSat_dshift_lift hΦ) (ctxRel_dshift_lift hΓ2)
  let lm := max lA lB
  have hRAm := semTyAt_mono (Nat.le_max_left lA lB) hRA
  let B2 := (B.dsubst (DSub.lift ρ)).tsubst (TSub.lift (TSub.dshift σ2))
  let RB : FamPer (k + 1) := elFamPer S lm B2
  have hBfam : ∀ {m : Nat} (ψ : DSub m (k + 1)) {a1 a2 : Tm m 0}, RA.rel ψ a1 a2 →
      SemTyAt S lm ((B2.dsubst ψ).tsubst1 a1) ((B2.dsubst ψ).tsubst1 a2) (RB.at ψ a1) := by
    intro m ψ a1 a2 ha
    have hΦψ : FaceSat (DSub.comp ψ (DSub.lift ρ)) Φ.dshift := faceSat_mono ψ (faceSat_dshift_lift hΦ)
    have hΓψ := ctxRel_res ψ (ctxRel_dshift_lift hΓ2)
    have hAψ : SemTyAt S lm ((A.dsubst (DSub.comp ψ (DSub.lift ρ))).tsubst (TSub.dsubst ψ (TSub.dshift σ2)))
        ((A.dsubst (DSub.comp ψ (DSub.lift ρ))).tsubst (TSub.dsubst ψ (TSub.dshift σ2))) (RA.res ψ) := by
      have hD := semTyAt_dsubst ψ hRAm
      rwa [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] at hD
    have ha' : (RA.res ψ).rel DSub.id a1 a2 := by simpa only [CubPer.res_rel, DSub.id_comp] using ha
    obtain ⟨Rx, hRx⟩ := hB hΦψ (ctxRel_snoc_ext hΓψ hAψ ha')
    have hRxm := semTyAt_mono (Nat.le_max_right lA lB) hRx
    have hRxm' : SemTyAt S lm ((B2.dsubst ψ).tsubst1 a1) ((B2.dsubst ψ).tsubst1 a2) Rx := by
      simpa only [B2, ty_tsubst_cons, Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift] using hRxm
    rwa [elFamPer_at_eq hRxm']
  have hSig2 := semTyAt_sigma hRAm hBfam
  have hSig2r' : SemTyAt S lm ((((Ty.sigma A B).dsubst1 r').dsubst ρ).tsubst σ2)
      ((((Ty.sigma A B).dsubst1 r').dsubst ρ).tsubst σ2) ((SigmaPer RA RB).res (DSub.single (r'.subst ρ))) := by
    rw [ty_eval_dsubst1]; exact semTyAt_dsubst (DSub.single (r'.subst ρ)) hSig2
  have hREq : R = (SigmaPer RA RB).res (DSub.single (r'.subst ρ)) :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lm) (semTyAt_refl_right hR))
      (semTyAt_mono (Nat.le_max_right l lm) hSig2r')
  subst R
  have hEq2 := semTyAt_com_sigma_eq hRAm hBfam (r.subst ρ) (r'.subst ρ) (φ.dsubst ρ)
    ((t.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)) ((b.dsubst ρ).tsubst σ2)
    (fun τ hτ => by
      rw [cofSat_dsubst] at hτ
      have hSigτ := semTyAt_dsubst (DSub.lift τ) hSig2
      have hSigτ' : SemTyAt S lm
          (((Ty.sigma A B).dsubst (DSub.lift (DSub.comp τ ρ))).tsubst (TSub.dshift (TSub.dsubst τ σ2)))
          (((Ty.sigma A B).dsubst (DSub.lift (DSub.comp τ ρ))).tsubst (TSub.dshift (TSub.dsubst τ σ2)))
          ((SigmaPer RA RB).res (DSub.lift τ)) := by
        simpa only [B2, Ty.dsubst, Ty.tsubst, Ty.tsubst_dsubst_comm, Ty.dsubst_comp,
          DSub.lift_comp, TSub.dsubst_lift, TSub.dsubst_dshift] using hSigτ
      have h0 := ht (faceSat_dshift_cons_lift (faceSat_mono τ hΦ) hτ)
        (ctxRel_dshift_lift (ctxRel_res τ hΓ2)) hSigτ'
      rw [← TSub.dsubst_dshift, ← DSub.lift_comp, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm] at h0
      simpa only [CubPer.res_rel, DSub.id_comp] using h0)
    (by
      have hSigr : SemTyAt S lm ((((Ty.sigma A B).dsubst1 r).dsubst ρ).tsubst σ2)
          ((((Ty.sigma A B).dsubst1 r).dsubst ρ).tsubst σ2) ((SigmaPer RA RB).res (DSub.single (r.subst ρ))) := by
        rw [ty_eval_dsubst1]; exact semTyAt_dsubst (DSub.single (r.subst ρ)) hSig2
      simpa only [CubPer.res_rel, DSub.id_comp] using hb hΦ hΓ2 hSigr)
    (fun τ hτ => by
      rw [cofSat_dsubst] at hτ
      have hSigr : SemTyAt S lm ((((Ty.sigma A B).dsubst1 r).dsubst ρ).tsubst σ2)
          ((((Ty.sigma A B).dsubst1 r).dsubst ρ).tsubst σ2) ((SigmaPer RA RB).res (DSub.single (r.subst ρ))) := by
        rw [ty_eval_dsubst1]; exact semTyAt_dsubst (DSub.single (r.subst ρ)) hSig2
      have hSigrτ := semTyAt_dsubst τ hSigr
      rw [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, CubPer.res_comp] at hSigrτ
      have h0 := hbd (faceSat_cons hτ (faceSat_mono τ hΦ)) (ctxRel_res τ hΓ2) hSigrτ
      rw [← Tm.dsubst_comp, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm, ← Tm.tsubst_dsubst_comm,
        tm_eval_dsubst1] at h0
      simpa only [CubPer.res_rel, DSub.id_comp] using h0)
  rw [comSigmaReduct_dsubst, comSigmaReduct_tsubst]
  exact hRv.trans hCom12 (by simpa only [B2, Ty.dsubst, Ty.tsubst, Tm.dsubst, Tm.tsubst, CubPer.res_rel, DSub.id_comp] using hEq2)

theorem tmEqOk_com_pathP {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 2) n} {a0 a1 : Tm (d + 1) n}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hA : TyOk S Φ.dshift.dshift Γ.dshift.dshift A)
    (ha0 : TermOk S Φ.dshift Γ.dshift a0 (A.dsubst1 .zero))
    (ha1 : TermOk S Φ.dshift Γ.dshift a1 (A.dsubst1 .one))
    (ht : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift t (.pathP A a0 a1))
    (hb : TermOk S Φ Γ b ((Ty.pathP A a0 a1).dsubst1 r))
    (hbd : TmEqOk S (φ :: Φ) Γ (t.dsubst1 r) b ((Ty.pathP A a0 a1).dsubst1 r)) :
    TmEqOk S Φ Γ (.com (.pathP A a0 a1) r r' φ t b) (comPathPReduct A a0 a1 r r' φ t b)
      ((Ty.pathP A a0 a1).dsubst1 r') := by
  have hPath : TyOk S Φ.dshift Γ.dshift (.pathP A a0 a1) := tyEqOk_pathP hA ha0 ha1
  have hCong : TermOk S Φ Γ (.com (.pathP A a0 a1) r r' φ t b) ((Ty.pathP A a0 a1).dsubst1 r') :=
    tmEqOk_com_cong hPath (CofEntails.refl r) (CofEntails.refl r')
      ⟨CofEntails.head _ _, CofEntails.head _ _⟩ ht hb hbd
  obtain ⟨lA, hA⟩ := hA
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  have hRv := semTyAt_valid hR
  have hCom12 := hCong hΦ hΓ hR
  have hΓ2 := ctxRel_refl_right hΓ
  obtain ⟨RA, hRA⟩ := hA (faceSat_dshift_lift (faceSat_dshift_lift hΦ))
    (ctxRel_dshift_lift (ctxRel_dshift_lift hΓ2))
  have hA0 : SemTyAt S lA (((A.dsubst1 .zero).dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
      (((A.dsubst1 .zero).dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)) (RA.res (DSub.single .zero)) := by
    rw [ty_eval_dsubst1]; exact semTyAt_dsubst (DSub.single .zero) hRA
  have hA1 : SemTyAt S lA (((A.dsubst1 .one).dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
      (((A.dsubst1 .one).dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)) (RA.res (DSub.single .one)) := by
    rw [ty_eval_dsubst1]; exact semTyAt_dsubst (DSub.single .one) hRA
  have ha0' : RA.rel (DSub.single .zero) ((a0.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
      ((a0.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)) := by
    simpa only [CubPer.res_rel, DSub.id_comp] using ha0 (faceSat_dshift_lift hΦ) (ctxRel_dshift_lift hΓ2) hA0
  have ha1' : RA.rel (DSub.single .one) ((a1.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
      ((a1.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)) := by
    simpa only [CubPer.res_rel, DSub.id_comp] using ha1 (faceSat_dshift_lift hΦ) (ctxRel_dshift_lift hΓ2) hA1
  have hP2 := semTyAt_pathP hRA ha0' ha1'
  have hP2r' : SemTyAt S lA ((((Ty.pathP A a0 a1).dsubst1 r').dsubst ρ).tsubst σ2)
      ((((Ty.pathP A a0 a1).dsubst1 r').dsubst ρ).tsubst σ2)
      ((PathPPer RA ((a0.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
        ((a1.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))).res (DSub.single (r'.subst ρ))) := by
    rw [ty_eval_dsubst1]; exact semTyAt_dsubst (DSub.single (r'.subst ρ)) hP2
  have hREq : R = (PathPPer RA ((a0.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
      ((a1.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))).res (DSub.single (r'.subst ρ)) :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lA) (semTyAt_refl_right hR))
      (semTyAt_mono (Nat.le_max_right l lA) hP2r')
  subst R
  have hEq2 := semTyAt_com_pathP_eq hRA ha0' ha1' (r.subst ρ) (r'.subst ρ) (φ.dsubst ρ)
    ((t.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)) ((b.dsubst ρ).tsubst σ2)
    (fun τ hτ => by
      rw [cofSat_dsubst] at hτ
      have hPτ := semTyAt_dsubst (DSub.lift τ) hP2
      have hPτ' : SemTyAt S lA
          (((Ty.pathP A a0 a1).dsubst (DSub.lift (DSub.comp τ ρ))).tsubst (TSub.dshift (TSub.dsubst τ σ2)))
          (((Ty.pathP A a0 a1).dsubst (DSub.lift (DSub.comp τ ρ))).tsubst (TSub.dshift (TSub.dsubst τ σ2)))
          ((PathPPer RA ((a0.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
            ((a1.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))).res (DSub.lift τ)) := by
        simpa only [Ty.dsubst, Ty.tsubst, Ty.tsubst_dsubst_comm, Tm.tsubst_dsubst_comm,
          Ty.dsubst_comp, Tm.dsubst_comp, DSub.lift_comp, TSub.dsubst_dshift] using hPτ
      have h0 := ht (faceSat_dshift_cons_lift (faceSat_mono τ hΦ) hτ)
        (ctxRel_dshift_lift (ctxRel_res τ hΓ2)) hPτ'
      rw [← TSub.dsubst_dshift, ← DSub.lift_comp, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm] at h0
      simpa only [CubPer.res_rel, DSub.id_comp] using h0)
    (by
      have hPr : SemTyAt S lA ((((Ty.pathP A a0 a1).dsubst1 r).dsubst ρ).tsubst σ2)
          ((((Ty.pathP A a0 a1).dsubst1 r).dsubst ρ).tsubst σ2)
          ((PathPPer RA ((a0.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
            ((a1.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))).res (DSub.single (r.subst ρ))) := by
        rw [ty_eval_dsubst1]; exact semTyAt_dsubst (DSub.single (r.subst ρ)) hP2
      simpa only [CubPer.res_rel, DSub.id_comp] using hb hΦ hΓ2 hPr)
    (fun τ hτ => by
      rw [cofSat_dsubst] at hτ
      have hPr : SemTyAt S lA ((((Ty.pathP A a0 a1).dsubst1 r).dsubst ρ).tsubst σ2)
          ((((Ty.pathP A a0 a1).dsubst1 r).dsubst ρ).tsubst σ2)
          ((PathPPer RA ((a0.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
            ((a1.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))).res (DSub.single (r.subst ρ))) := by
        rw [ty_eval_dsubst1]; exact semTyAt_dsubst (DSub.single (r.subst ρ)) hP2
      have hPrτ := semTyAt_dsubst τ hPr
      rw [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, CubPer.res_comp] at hPrτ
      have h0 := hbd (faceSat_cons hτ (faceSat_mono τ hΦ)) (ctxRel_res τ hΓ2) hPrτ
      rw [← Tm.dsubst_comp, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm, ← Tm.tsubst_dsubst_comm,
        tm_eval_dsubst1] at h0
      simpa only [CubPer.res_rel, DSub.id_comp] using h0)
  rw [comPathPReduct_dsubst, comPathPReduct_tsubst]
  exact hRv.trans hCom12 (by simpa only [Ty.dsubst, Ty.tsubst, Tm.dsubst, Tm.tsubst, CubPer.res_rel, DSub.id_comp] using hEq2)

theorem tmEqOk_com_sum_inl {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d} {t t0 : Tm (d + 1) n} {b b0 : Tm d n}
    (hA : TyOk S Φ.dshift Γ.dshift A) (hB : TyOk S Φ.dshift Γ.dshift B)
    (ht : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift t (.sum A B))
    (ht0 : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift t0 A)
    (hteq : TmEqOk S (φ.dshift :: Φ.dshift) Γ.dshift t (.inl t0) (.sum A B))
    (hb : TermOk S Φ Γ b (.sum (A.dsubst1 r) (B.dsubst1 r)))
    (hb0 : TermOk S Φ Γ b0 (A.dsubst1 r))
    (hbeq : TmEqOk S Φ Γ b (.inl b0) (.sum (A.dsubst1 r) (B.dsubst1 r)))
    (hbd : TmEqOk S (φ :: Φ) Γ (t.dsubst1 r) b (.sum (A.dsubst1 r) (B.dsubst1 r)))
    (hbd0 : TmEqOk S (φ :: Φ) Γ (t0.dsubst1 r) b0 (A.dsubst1 r)) :
    TmEqOk S Φ Γ (.com (.sum A B) r r' φ t b) (.inl (.com A r r' φ t0 b0))
      (.sum (A.dsubst1 r') (B.dsubst1 r')) := by
  have hCong : TermOk S Φ Γ (.com (.sum A B) r r' φ t b) (.sum (A.dsubst1 r') (B.dsubst1 r')) :=
    tmEqOk_com_cong (tyEqOk_sum hA hB) (CofEntails.refl r) (CofEntails.refl r')
      ⟨CofEntails.head _ _, CofEntails.head _ _⟩ ht hb hbd
  obtain ⟨lA, hA⟩ := hA
  obtain ⟨lB, hB⟩ := hB
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  have hRv := semTyAt_valid hR
  have hCom12 := hCong hΦ hΓ hR
  have hΓ2 := ctxRel_refl_right hΓ
  obtain ⟨RA, hRA⟩ := hA (faceSat_dshift_lift hΦ) (ctxRel_dshift_lift hΓ2)
  obtain ⟨RB, hRB⟩ := hB (faceSat_dshift_lift hΦ) (ctxRel_dshift_lift hΓ2)
  let lm := max lA lB
  have hRAm := semTyAt_mono (Nat.le_max_left lA lB) hRA
  have hRBm := semTyAt_mono (Nat.le_max_right lA lB) hRB
  have hSum2 := semTyAt_sum hRAm hRBm
  have hSum2r' : SemTyAt S lm ((((Ty.sum A B).dsubst1 r').dsubst ρ).tsubst σ2)
      ((((Ty.sum A B).dsubst1 r').dsubst ρ).tsubst σ2) ((SumPer S RA RB).res (DSub.single (r'.subst ρ))) := by
    rw [ty_eval_dsubst1]; exact semTyAt_dsubst (DSub.single (r'.subst ρ)) hSum2
  have hREq : R = (SumPer S RA RB).res (DSub.single (r'.subst ρ)) :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lm) (semTyAt_refl_right hR))
      (semTyAt_mono (Nat.le_max_right l lm) hSum2r')
  subst R
  have hEq2 := semTyAt_com_sum_inl_eq hRAm hRBm (r.subst ρ) (r'.subst ρ) (φ.dsubst ρ)
    ((t.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
    ((t0.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
    ((b.dsubst ρ).tsubst σ2) ((b0.dsubst ρ).tsubst σ2)
    (fun τ hτ => by
      rw [cofSat_dsubst] at hτ
      have hAτ := semTyAt_dsubst (DSub.lift τ) hRAm
      rw [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, DSub.lift_comp, TSub.dsubst_dshift] at hAτ
      have h0 := ht0 (faceSat_dshift_cons_lift (faceSat_mono τ hΦ) hτ)
        (ctxRel_dshift_lift (ctxRel_res τ hΓ2)) hAτ
      rw [← TSub.dsubst_dshift, ← DSub.lift_comp, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm] at h0
      simpa only [CubPer.res_rel, DSub.id_comp] using h0)
    (fun τ hτ => by
      rw [cofSat_dsubst] at hτ
      have hSτ := semTyAt_dsubst (DSub.lift τ) hSum2
      have hSτ' : SemTyAt S lm
          (((Ty.sum A B).dsubst (DSub.lift (DSub.comp τ ρ))).tsubst (TSub.dshift (TSub.dsubst τ σ2)))
          (((Ty.sum A B).dsubst (DSub.lift (DSub.comp τ ρ))).tsubst (TSub.dshift (TSub.dsubst τ σ2)))
          ((SumPer S RA RB).res (DSub.lift τ)) := by
        simpa only [Ty.dsubst, Ty.tsubst, Ty.tsubst_dsubst_comm, Ty.dsubst_comp,
          DSub.lift_comp, TSub.dsubst_dshift] using hSτ
      have h0 := hteq (faceSat_dshift_cons_lift (faceSat_mono τ hΦ) hτ)
        (ctxRel_dshift_lift (ctxRel_res τ hΓ2)) hSτ'
      simp only [Tm.dsubst, Tm.tsubst] at h0
      rw [← TSub.dsubst_dshift, ← DSub.lift_comp, ← Tm.dsubst_comp, ← Tm.dsubst_comp,
        ← Tm.tsubst_dsubst_comm, ← Tm.tsubst_dsubst_comm] at h0
      simpa only [CubPer.res_rel, DSub.id_comp] using h0)
    (by
      have hAr := semTyAt_dsubst (DSub.single (r.subst ρ)) hRAm
      rw [← Ty.dsubst1, ← ty_eval_dsubst1] at hAr
      simpa only [CubPer.res_rel, DSub.id_comp] using hb0 hΦ hΓ2 hAr)
    (by
      have hSr : SemTyAt S lm ((((Ty.sum A B).dsubst1 r).dsubst ρ).tsubst σ2)
          ((((Ty.sum A B).dsubst1 r).dsubst ρ).tsubst σ2) ((SumPer S RA RB).res (DSub.single (r.subst ρ))) := by
        rw [ty_eval_dsubst1]; exact semTyAt_dsubst (DSub.single (r.subst ρ)) hSum2
      simpa only [CubPer.res_rel, DSub.id_comp, Tm.dsubst, Tm.tsubst] using hbeq hΦ hΓ2 hSr)
    (fun τ hτ => by
      rw [cofSat_dsubst] at hτ
      have hAr := semTyAt_dsubst (DSub.single (r.subst ρ)) hRAm
      rw [← Ty.dsubst1, ← ty_eval_dsubst1] at hAr
      have hArτ := semTyAt_dsubst τ hAr
      rw [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, CubPer.res_comp] at hArτ
      have h0 := hbd0 (faceSat_cons hτ (faceSat_mono τ hΦ)) (ctxRel_res τ hΓ2) hArτ
      rw [← Tm.dsubst_comp, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm, ← Tm.tsubst_dsubst_comm,
        tm_eval_dsubst1] at h0
      simpa only [CubPer.res_rel, DSub.id_comp] using h0)
  exact hRv.trans hCom12 (by simpa only [Ty.dsubst, Ty.tsubst, Tm.dsubst, Tm.tsubst, CubPer.res_rel, DSub.id_comp] using hEq2)

theorem tmEqOk_com_sum_inr {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d} {t t0 : Tm (d + 1) n} {b b0 : Tm d n}
    (hA : TyOk S Φ.dshift Γ.dshift A) (hB : TyOk S Φ.dshift Γ.dshift B)
    (ht : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift t (.sum A B))
    (ht0 : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift t0 B)
    (hteq : TmEqOk S (φ.dshift :: Φ.dshift) Γ.dshift t (.inr t0) (.sum A B))
    (hb : TermOk S Φ Γ b (.sum (A.dsubst1 r) (B.dsubst1 r)))
    (hb0 : TermOk S Φ Γ b0 (B.dsubst1 r))
    (hbeq : TmEqOk S Φ Γ b (.inr b0) (.sum (A.dsubst1 r) (B.dsubst1 r)))
    (hbd : TmEqOk S (φ :: Φ) Γ (t.dsubst1 r) b (.sum (A.dsubst1 r) (B.dsubst1 r)))
    (hbd0 : TmEqOk S (φ :: Φ) Γ (t0.dsubst1 r) b0 (B.dsubst1 r)) :
    TmEqOk S Φ Γ (.com (.sum A B) r r' φ t b) (.inr (.com B r r' φ t0 b0))
      (.sum (A.dsubst1 r') (B.dsubst1 r')) := by
  have hCong : TermOk S Φ Γ (.com (.sum A B) r r' φ t b) (.sum (A.dsubst1 r') (B.dsubst1 r')) :=
    tmEqOk_com_cong (tyEqOk_sum hA hB) (CofEntails.refl r) (CofEntails.refl r')
      ⟨CofEntails.head _ _, CofEntails.head _ _⟩ ht hb hbd
  obtain ⟨lA, hA⟩ := hA
  obtain ⟨lB, hB⟩ := hB
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  have hRv := semTyAt_valid hR
  have hCom12 := hCong hΦ hΓ hR
  have hΓ2 := ctxRel_refl_right hΓ
  obtain ⟨RA, hRA⟩ := hA (faceSat_dshift_lift hΦ) (ctxRel_dshift_lift hΓ2)
  obtain ⟨RB, hRB⟩ := hB (faceSat_dshift_lift hΦ) (ctxRel_dshift_lift hΓ2)
  let lm := max lA lB
  have hRAm := semTyAt_mono (Nat.le_max_left lA lB) hRA
  have hRBm := semTyAt_mono (Nat.le_max_right lA lB) hRB
  have hSum2 := semTyAt_sum hRAm hRBm
  have hSum2r' : SemTyAt S lm ((((Ty.sum A B).dsubst1 r').dsubst ρ).tsubst σ2)
      ((((Ty.sum A B).dsubst1 r').dsubst ρ).tsubst σ2) ((SumPer S RA RB).res (DSub.single (r'.subst ρ))) := by
    rw [ty_eval_dsubst1]; exact semTyAt_dsubst (DSub.single (r'.subst ρ)) hSum2
  have hREq : R = (SumPer S RA RB).res (DSub.single (r'.subst ρ)) :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lm) (semTyAt_refl_right hR))
      (semTyAt_mono (Nat.le_max_right l lm) hSum2r')
  subst R
  have hEq2 := semTyAt_com_sum_inr_eq hRAm hRBm (r.subst ρ) (r'.subst ρ) (φ.dsubst ρ)
    ((t.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
    ((t0.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
    ((b.dsubst ρ).tsubst σ2) ((b0.dsubst ρ).tsubst σ2)
    (fun τ hτ => by
      rw [cofSat_dsubst] at hτ
      have hBτ := semTyAt_dsubst (DSub.lift τ) hRBm
      rw [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, DSub.lift_comp, TSub.dsubst_dshift] at hBτ
      have h0 := ht0 (faceSat_dshift_cons_lift (faceSat_mono τ hΦ) hτ)
        (ctxRel_dshift_lift (ctxRel_res τ hΓ2)) hBτ
      rw [← TSub.dsubst_dshift, ← DSub.lift_comp, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm] at h0
      simpa only [CubPer.res_rel, DSub.id_comp] using h0)
    (fun τ hτ => by
      rw [cofSat_dsubst] at hτ
      have hSτ := semTyAt_dsubst (DSub.lift τ) hSum2
      have hSτ' : SemTyAt S lm
          (((Ty.sum A B).dsubst (DSub.lift (DSub.comp τ ρ))).tsubst (TSub.dshift (TSub.dsubst τ σ2)))
          (((Ty.sum A B).dsubst (DSub.lift (DSub.comp τ ρ))).tsubst (TSub.dshift (TSub.dsubst τ σ2)))
          ((SumPer S RA RB).res (DSub.lift τ)) := by
        simpa only [Ty.dsubst, Ty.tsubst, Ty.tsubst_dsubst_comm, Ty.dsubst_comp,
          DSub.lift_comp, TSub.dsubst_dshift] using hSτ
      have h0 := hteq (faceSat_dshift_cons_lift (faceSat_mono τ hΦ) hτ)
        (ctxRel_dshift_lift (ctxRel_res τ hΓ2)) hSτ'
      simp only [Tm.dsubst, Tm.tsubst] at h0
      rw [← TSub.dsubst_dshift, ← DSub.lift_comp, ← Tm.dsubst_comp, ← Tm.dsubst_comp,
        ← Tm.tsubst_dsubst_comm, ← Tm.tsubst_dsubst_comm] at h0
      simpa only [CubPer.res_rel, DSub.id_comp] using h0)
    (by
      have hBr := semTyAt_dsubst (DSub.single (r.subst ρ)) hRBm
      rw [← Ty.dsubst1, ← ty_eval_dsubst1] at hBr
      simpa only [CubPer.res_rel, DSub.id_comp] using hb0 hΦ hΓ2 hBr)
    (by
      have hSr : SemTyAt S lm ((((Ty.sum A B).dsubst1 r).dsubst ρ).tsubst σ2)
          ((((Ty.sum A B).dsubst1 r).dsubst ρ).tsubst σ2) ((SumPer S RA RB).res (DSub.single (r.subst ρ))) := by
        rw [ty_eval_dsubst1]; exact semTyAt_dsubst (DSub.single (r.subst ρ)) hSum2
      simpa only [CubPer.res_rel, DSub.id_comp, Tm.dsubst, Tm.tsubst] using hbeq hΦ hΓ2 hSr)
    (fun τ hτ => by
      rw [cofSat_dsubst] at hτ
      have hBr := semTyAt_dsubst (DSub.single (r.subst ρ)) hRBm
      rw [← Ty.dsubst1, ← ty_eval_dsubst1] at hBr
      have hBrτ := semTyAt_dsubst τ hBr
      rw [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, CubPer.res_comp] at hBrτ
      have h0 := hbd0 (faceSat_cons hτ (faceSat_mono τ hΦ)) (ctxRel_res τ hΓ2) hBrτ
      rw [← Tm.dsubst_comp, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm, ← Tm.tsubst_dsubst_comm,
        tm_eval_dsubst1] at h0
      simpa only [CubPer.res_rel, DSub.id_comp] using h0)
  exact hRv.trans hCom12 (by simpa only [Ty.dsubst, Ty.tsubst, Tm.dsubst, Tm.tsubst, CubPer.res_rel, DSub.id_comp] using hEq2)

theorem tmEqOk_com_glue {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {α : Cof (d + 1)} {T B : Ty (d + 1) n} {e : Tm (d + 1) n}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hT : TyOk S (α :: Φ.dshift) Γ.dshift T)
    (hB : TyOk S Φ.dshift Γ.dshift B)
    (he : TermOk S (α :: Φ.dshift) Γ.dshift e (equivTy T B))
    (ht : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift t (.glue α T e B))
    (hb : TermOk S Φ Γ b ((Ty.glue α T e B).dsubst1 r))
    (hbd : TmEqOk S (φ :: Φ) Γ (t.dsubst1 r) b ((Ty.glue α T e B).dsubst1 r)) :
    TmEqOk S Φ Γ (.com (.glue α T e B) r r' φ t b)
      (comGlueReduct α T e B r r' φ t b) ((Ty.glue α T e B).dsubst1 r') := by
  have hGlueTy : TyOk S Φ.dshift Γ.dshift (.glue α T e B) :=
    tyEqOk_glue ⟨CofEntails.head _ _, CofEntails.head _ _⟩ hT hB he
  have hCong : TermOk S Φ Γ (.com (.glue α T e B) r r' φ t b) ((Ty.glue α T e B).dsubst1 r') :=
    tmEqOk_com_cong hGlueTy (CofEntails.refl r) (CofEntails.refl r')
      ⟨CofEntails.head _ _, CofEntails.head _ _⟩ ht hb hbd
  obtain ⟨lT, hT⟩ := hT
  obtain ⟨lB, hB⟩ := hB
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  have hRv := semTyAt_valid hR
  have hCom12 := hCong hΦ hΓ hR
  have hΓ2 := ctxRel_refl_right hΓ
  obtain ⟨RB, hRB, hG, he', hGlue2⟩ :=
    semTyAt_glue_eval (faceSat_dshift_lift hΦ) (ctxRel_dshift_lift hΓ2) hT hB he
  let lm := max lT lB
  have hGlue2r' : SemTyAt S lm ((((Ty.glue α T e B).dsubst1 r').dsubst ρ).tsubst σ2)
      ((((Ty.glue α T e B).dsubst1 r').dsubst ρ).tsubst σ2)
      ((GluePer (α.dsubst (DSub.lift ρ)) ((e.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
        (SplitTyPer S lm ((T.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))) RB).res (DSub.single (r'.subst ρ))) := by
    rw [ty_eval_dsubst1]; exact semTyAt_dsubst (DSub.single (r'.subst ρ)) hGlue2
  have hREq : R = (GluePer (α.dsubst (DSub.lift ρ)) ((e.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
      (SplitTyPer S lm ((T.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))) RB).res (DSub.single (r'.subst ρ)) :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lm) (semTyAt_refl_right hR))
      (semTyAt_mono (Nat.le_max_right l lm) hGlue2r')
  subst R
  have hEq2 := semTyAt_com_glue_eq hG hRB he' (r.subst ρ) (r'.subst ρ) (φ.dsubst ρ)
    ((t.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)) ((b.dsubst ρ).tsubst σ2)
    (fun τ hτ => by
      rw [cofSat_dsubst] at hτ
      have hGτ := semTyAt_dsubst (DSub.lift τ) hGlue2
      have hGτ' : SemTyAt S lm
          (((Ty.glue α T e B).dsubst (DSub.lift (DSub.comp τ ρ))).tsubst (TSub.dshift (TSub.dsubst τ σ2)))
          (((Ty.glue α T e B).dsubst (DSub.lift (DSub.comp τ ρ))).tsubst (TSub.dshift (TSub.dsubst τ σ2)))
          ((GluePer (α.dsubst (DSub.lift ρ)) ((e.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
            (SplitTyPer S lm ((T.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))) RB).res (DSub.lift τ)) := by
        simpa only [Ty.dsubst, Ty.tsubst, Cof.dsubst_comp, Ty.tsubst_dsubst_comm, Tm.tsubst_dsubst_comm,
          Ty.dsubst_comp, Tm.dsubst_comp, DSub.lift_comp, TSub.dsubst_dshift] using hGτ
      have h0 := ht (faceSat_dshift_cons_lift (faceSat_mono τ hΦ) hτ)
        (ctxRel_dshift_lift (ctxRel_res τ hΓ2)) hGτ'
      rw [← TSub.dsubst_dshift, ← DSub.lift_comp, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm] at h0
      simpa only [CubPer.res_rel, DSub.id_comp] using h0)
    (by
      have hGr : SemTyAt S lm ((((Ty.glue α T e B).dsubst1 r).dsubst ρ).tsubst σ2)
          ((((Ty.glue α T e B).dsubst1 r).dsubst ρ).tsubst σ2)
          ((GluePer (α.dsubst (DSub.lift ρ)) ((e.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
            (SplitTyPer S lm ((T.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))) RB).res (DSub.single (r.subst ρ))) := by
        rw [ty_eval_dsubst1]; exact semTyAt_dsubst (DSub.single (r.subst ρ)) hGlue2
      simpa only [CubPer.res_rel, DSub.id_comp] using hb hΦ hΓ2 hGr)
    (fun τ hτ => by
      rw [cofSat_dsubst] at hτ
      have hGr : SemTyAt S lm ((((Ty.glue α T e B).dsubst1 r).dsubst ρ).tsubst σ2)
          ((((Ty.glue α T e B).dsubst1 r).dsubst ρ).tsubst σ2)
          ((GluePer (α.dsubst (DSub.lift ρ)) ((e.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
            (SplitTyPer S lm ((T.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))) RB).res (DSub.single (r.subst ρ))) := by
        rw [ty_eval_dsubst1]; exact semTyAt_dsubst (DSub.single (r.subst ρ)) hGlue2
      have hGrτ := semTyAt_dsubst τ hGr
      rw [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, CubPer.res_comp] at hGrτ
      have h0 := hbd (faceSat_cons hτ (faceSat_mono τ hΦ)) (ctxRel_res τ hΓ2) hGrτ
      rw [← Tm.dsubst_comp, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm, ← Tm.tsubst_dsubst_comm,
        tm_eval_dsubst1] at h0
      simpa only [CubPer.res_rel, DSub.id_comp] using h0)
  rw [comGlueReduct_dsubst, comGlueReduct_tsubst]
  exact hRv.trans hCom12 (by simpa only [Ty.dsubst, Ty.tsubst, Tm.dsubst, Tm.tsubst, CubPer.res_rel, DSub.id_comp] using hEq2)

theorem tmEqOk_com_u {S : Sig} {d n : Nat} {j : Lvl} {Φ : FaceCtx d} {Γ : Ctx d n}
    {r r' : Dim d} {α : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (ht : TermOk S (α.dshift :: Φ.dshift) Γ.dshift t (.u j))
    (hb : TermOk S Φ Γ b (.u j))
    (hbd : TmEqOk S (α :: Φ) Γ (t.dsubst1 r) b (.u j)) :
    TmEqOk S Φ Γ (.com (.u j) r r' α t b) (comUReduct r r' α t b) (.u j) := by
  have hCong : TermOk S Φ Γ (.com (.u j) r r' α t b) (.u j) :=
    tmEqOk_com_cong (tyOk_u j) (CofEntails.refl r) (CofEntails.refl r')
      ⟨CofEntails.head _ _, CofEntails.head _ _⟩ ht hb hbd
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨_, _, hEq⟩ := semTyAt_u_inj hR
  subst hEq
  have hUv : PerValid S (UnivPer S j.eval0 (d := k)) := perValid_univ
  have hCom12 := hCong hΦ hΓ hR
  have hΓ2 := ctxRel_refl_right hΓ
  have hEq2 := semTyAt_com_u_eq (S := S) (j := j) (r.subst ρ) (r'.subst ρ) (α.dsubst ρ)
    ((t.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)) ((b.dsubst ρ).tsubst σ2)
    (fun τ hτ => by
      rw [cofSat_dsubst] at hτ
      have h0 := ht (faceSat_dshift_cons_lift (faceSat_mono τ hΦ) hτ)
        (ctxRel_dshift_lift (ctxRel_res τ hΓ2)) (semTyAt_u (l := j.eval0 + 1) (Nat.lt_succ_self j.eval0))
      rw [← TSub.dsubst_dshift, ← DSub.lift_comp, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm] at h0
      exact h0)
    (hb hΦ hΓ2 (semTyAt_u (l := j.eval0 + 1) (Nat.lt_succ_self j.eval0)))
    (fun τ hτ => by
      rw [cofSat_dsubst] at hτ
      have h0 := hbd (faceSat_cons hτ (faceSat_mono τ hΦ)) (ctxRel_res τ hΓ2)
        (semTyAt_u (l := j.eval0 + 1) (Nat.lt_succ_self j.eval0))
      rw [← Tm.dsubst_comp, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm, ← Tm.tsubst_dsubst_comm,
        tm_eval_dsubst1] at h0
      exact h0)
  rw [comUReduct_dsubst, comUReduct_tsubst]
  exact hUv.trans hCom12 hEq2

theorem tmEqOk_fhcom_refl {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hf : A.hasFhcom = true)
    (hrr : CofEntails Φ (.ceq r r'))
    (ht : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift t A.dshift)
    (hb : TermOk S Φ Γ b A)
    (hbd : TmEqOk S (φ :: Φ) Γ (t.dsubst1 r) b A) :
    TmEqOk S Φ Γ (.fhcom A r r' φ t b) b A := by
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  have hRv := semTyAt_valid hR
  have hb12 := hb hΦ hΓ hR
  have hA1 := semTyAt_refl_left hR
  have hEq1 := semTyAt_fhcom_refl_eq hA1
    (by simpa only [Ty.hasFhcom_tsubst, Ty.hasFhcom_dsubst] using hf)
    (r.subst ρ) (r'.subst ρ) (φ.dsubst ρ)
    ((t.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1)) ((b.dsubst ρ).tsubst σ1)
    (cofEntails_models hrr ρ hΦ)
    (fun τ hτ => by
      rw [cofSat_dsubst] at hτ
      have h0 := ht (faceSat_dshift_cons_lift (faceSat_mono τ hΦ) hτ)
        (ctxRel_dshift_lift (ctxRel_refl_left (ctxRel_res τ hΓ))) (semTyAt_dshift_lift_eval τ hA1)
      rw [← TSub.dsubst_dshift, ← DSub.lift_comp, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm] at h0
      simpa only [CubPer.res_rel, DSub.id_comp] using h0)
    (hRv.refl_left hb12)
    (fun τ hτ => by
      rw [cofSat_dsubst] at hτ
      have hAτ := semTyAt_dsubst τ hA1
      rw [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] at hAτ
      have h0 := hbd (faceSat_cons hτ (faceSat_mono τ hΦ)) (ctxRel_refl_left (ctxRel_res τ hΓ)) hAτ
      rw [← Tm.dsubst_comp, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm, ← Tm.tsubst_dsubst_comm,
        tm_eval_dsubst1] at h0
      simpa only [CubPer.res_rel, DSub.id_comp] using h0)
  exact hRv.trans hEq1 hb12

theorem tmEqOk_fhcom_face {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hf : A.hasFhcom = true)
    (hφ : CofEntails Φ φ)
    (ht : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift t A.dshift)
    (hb : TermOk S Φ Γ b A)
    (hbd : TmEqOk S (φ :: Φ) Γ (t.dsubst1 r) b A) :
    TmEqOk S Φ Γ (.fhcom A r r' φ t b) (t.dsubst1 r') A := by
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  have hRv := semTyAt_valid hR
  have hφρ : CofSat ρ φ := cofEntails_models hφ ρ hΦ
  have hφId : CofSat DSub.id (φ.dsubst ρ) :=
    (cofSat_dsubst DSub.id ρ φ).mpr (by simpa only [DSub.id_comp] using hφρ)
  have hΦr' : FaceSat (dsubExt ρ (r'.subst ρ)) (φ.dshift :: Φ.dshift) := by
    refine faceSat_cons ?_ (by rw [faceSat_dshift_iff, dsubExt_comp_shift]; exact hΦ)
    rw [Cof.dshift, cofSat_dsubst, dsubExt_comp_shift]; exact hφρ
  have hΓr' : CtxRel S Γ.dshift (dsubExt ρ (r'.subst ρ)) σ1 σ2 := by
    rw [ctxRel_dshift_iff, dsubExt_comp_shift]; exact hΓ
  have hAr' : SemTyAt S l ((A.dshift.dsubst (dsubExt ρ (r'.subst ρ))).tsubst σ1)
      ((A.dshift.dsubst (dsubExt ρ (r'.subst ρ))).tsubst σ2) R := by
    rw [Ty.dshift, Ty.dsubst_comp, dsubExt_comp_shift]; exact hR
  have ht12 := ht hΦr' hΓr' hAr'
  have htrEq : ∀ (σ : TSub k 0 n),
      (t.dsubst (dsubExt ρ (r'.subst ρ))).tsubst σ = ((t.dsubst1 r').dsubst ρ).tsubst σ := fun σ => by
    rw [Tm.dsubst1, Tm.dsubst_comp, dsub_comp_single]
  rw [htrEq, htrEq] at ht12
  have hA1 := semTyAt_refl_left hR
  have hEq1 := semTyAt_fhcom_face_eq hA1
    (by simpa only [Ty.hasFhcom_tsubst, Ty.hasFhcom_dsubst] using hf)
    (r.subst ρ) (r'.subst ρ) (φ.dsubst ρ)
    ((t.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1)) ((b.dsubst ρ).tsubst σ1)
    hφId
    (fun τ hτ => by
      rw [cofSat_dsubst] at hτ
      have h0 := ht (faceSat_dshift_cons_lift (faceSat_mono τ hΦ) hτ)
        (ctxRel_dshift_lift (ctxRel_refl_left (ctxRel_res τ hΓ))) (semTyAt_dshift_lift_eval τ hA1)
      rw [← TSub.dsubst_dshift, ← DSub.lift_comp, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm] at h0
      simpa only [CubPer.res_rel, DSub.id_comp] using h0)
    (hb hΦ (ctxRel_refl_left hΓ) hA1)
    (fun τ hτ => by
      rw [cofSat_dsubst] at hτ
      have hAτ := semTyAt_dsubst τ hA1
      rw [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] at hAτ
      have h0 := hbd (faceSat_cons hτ (faceSat_mono τ hΦ)) (ctxRel_refl_left (ctxRel_res τ hΓ)) hAτ
      rw [← Tm.dsubst_comp, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm, ← Tm.tsubst_dsubst_comm,
        tm_eval_dsubst1] at h0
      simpa only [CubPer.res_rel, DSub.id_comp] using h0)
  rw [← tm_eval_dsubst1] at hEq1
  exact hRv.trans hEq1 ht12

theorem tmEqOk_fhcom_true {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (ht : TmEqOk S (φ.dshift :: Φ.dshift) Γ.dshift t .true .bool)
    (hb : TmEqOk S Φ Γ b .true .bool) :
    TmEqOk S Φ Γ (.fhcom .bool r r' φ t b) .true .bool := by
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  have hREq : R = BoolPer S := semTyAt_unique_left hR semTyAt_bool
  subst R
  exact semTyAt_fhcom_true_eq (r.subst ρ) (r'.subst ρ) (φ.dsubst ρ)
    ((t.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1)) ((b.dsubst ρ).tsubst σ1)
    (fun τ hτ => by
      rw [cofSat_dsubst] at hτ
      have h0 := ht (faceSat_dshift_cons_lift (faceSat_mono τ hΦ) hτ)
        (ctxRel_dshift_lift (ctxRel_refl_left (ctxRel_res τ hΓ))) (semTyAt_bool (l := 0))
      rw [← TSub.dsubst_dshift, ← DSub.lift_comp, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm] at h0
      exact h0)
    (hb hΦ (ctxRel_refl_left hΓ) (semTyAt_bool (l := 0)))

theorem tmEqOk_fhcom_false {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (ht : TmEqOk S (φ.dshift :: Φ.dshift) Γ.dshift t .false .bool)
    (hb : TmEqOk S Φ Γ b .false .bool) :
    TmEqOk S Φ Γ (.fhcom .bool r r' φ t b) .false .bool := by
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  have hREq : R = BoolPer S := semTyAt_unique_left hR semTyAt_bool
  subst R
  exact semTyAt_fhcom_false_eq (r.subst ρ) (r'.subst ρ) (φ.dsubst ρ)
    ((t.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1)) ((b.dsubst ρ).tsubst σ1)
    (fun τ hτ => by
      rw [cofSat_dsubst] at hτ
      have h0 := ht (faceSat_dshift_cons_lift (faceSat_mono τ hΦ) hτ)
        (ctxRel_dshift_lift (ctxRel_refl_left (ctxRel_res τ hΓ))) (semTyAt_bool (l := 0))
      rw [← TSub.dsubst_dshift, ← DSub.lift_comp, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm] at h0
      exact h0)
    (hb hΦ (ctxRel_refl_left hΓ) (semTyAt_bool (l := 0)))

theorem tmEqOk_fhcom_zero {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (ht : TmEqOk S (φ.dshift :: Φ.dshift) Γ.dshift t .zero .nat)
    (hb : TmEqOk S Φ Γ b .zero .nat) :
    TmEqOk S Φ Γ (.fhcom .nat r r' φ t b) .zero .nat := by
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  have hREq : R = NatPer S := semTyAt_unique_left hR semTyAt_nat
  subst R
  exact semTyAt_fhcom_zero_eq (r.subst ρ) (r'.subst ρ) (φ.dsubst ρ)
    ((t.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1)) ((b.dsubst ρ).tsubst σ1)
    (fun τ hτ => by
      rw [cofSat_dsubst] at hτ
      have h0 := ht (faceSat_dshift_cons_lift (faceSat_mono τ hΦ) hτ)
        (ctxRel_dshift_lift (ctxRel_refl_left (ctxRel_res τ hΓ))) (semTyAt_nat (l := 0))
      rw [← TSub.dsubst_dshift, ← DSub.lift_comp, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm] at h0
      obtain ⟨m, hm⟩ := h0; exact ⟨m, by cases m <;> exact hm⟩)
    (hb hΦ (ctxRel_refl_left hΓ) (semTyAt_nat (l := 0)))

theorem tmEqOk_fhcom_succ {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {r r' : Dim d} {φ : Cof d} {t t0 : Tm (d + 1) n} {b b0 : Tm d n}
    (ht : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift t .nat)
    (ht0 : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift t0 .nat)
    (hteq : TmEqOk S (φ.dshift :: Φ.dshift) Γ.dshift t (.succ t0) .nat)
    (hb : TermOk S Φ Γ b .nat) (hb0 : TermOk S Φ Γ b0 .nat)
    (hbeq : TmEqOk S Φ Γ b (.succ b0) .nat)
    (hbd : TmEqOk S (φ :: Φ) Γ (t.dsubst1 r) b .nat)
    (hbd0 : TmEqOk S (φ :: Φ) Γ (t0.dsubst1 r) b0 .nat) :
    TmEqOk S Φ Γ (.fhcom .nat r r' φ t b) (.succ (.fhcom .nat r r' φ t0 b0)) .nat := by
  have hCong : TermOk S Φ Γ (.fhcom .nat r r' φ t b) .nat :=
    tmEqOk_fhcom_cong rfl rfl tyOk_nat (CofEntails.refl r) (CofEntails.refl r')
      ⟨CofEntails.head _ _, CofEntails.head _ _⟩ ht hb hbd
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  have hREq : R = NatPer S := semTyAt_unique_left hR semTyAt_nat
  subst R
  have hNv : PerValid S (NatPer S (d := k)) := perValid_nat
  have hFh12 := hCong hΦ hΓ (semTyAt_nat (l := 0))
  have hΓ2 := ctxRel_refl_right hΓ
  have hEq2 := semTyAt_fhcom_succ_eq (r.subst ρ) (r'.subst ρ) (φ.dsubst ρ)
    ((t.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
    ((t0.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
    ((b.dsubst ρ).tsubst σ2) ((b0.dsubst ρ).tsubst σ2)
    (fun τ hτ => by
      rw [cofSat_dsubst] at hτ
      have h0 := ht0 (faceSat_dshift_cons_lift (faceSat_mono τ hΦ) hτ)
        (ctxRel_dshift_lift (ctxRel_res τ hΓ2)) (semTyAt_nat (l := 0))
      rw [← TSub.dsubst_dshift, ← DSub.lift_comp, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm] at h0
      obtain ⟨m, hm⟩ := h0; exact ⟨m, by cases m <;> exact hm⟩)
    (fun τ hτ => by
      rw [cofSat_dsubst] at hτ
      have h0 := hteq (faceSat_dshift_cons_lift (faceSat_mono τ hΦ) hτ)
        (ctxRel_dshift_lift (ctxRel_res τ hΓ2)) (semTyAt_nat (l := 0))
      simp only [Tm.dsubst, Tm.tsubst] at h0
      rw [← TSub.dsubst_dshift, ← DSub.lift_comp, ← Tm.dsubst_comp, ← Tm.dsubst_comp,
        ← Tm.tsubst_dsubst_comm, ← Tm.tsubst_dsubst_comm] at h0
      obtain ⟨m, hm⟩ := h0; exact ⟨m, by cases m <;> exact hm⟩)
    (hb0 hΦ hΓ2 (semTyAt_nat (l := 0)))
    (hbeq hΦ hΓ2 (semTyAt_nat (l := 0)))
    (fun τ hτ => by
      rw [cofSat_dsubst] at hτ
      have h0 := hbd0 (faceSat_cons hτ (faceSat_mono τ hΦ)) (ctxRel_res τ hΓ2) (semTyAt_nat (l := 0))
      rw [← Tm.dsubst_comp, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm, ← Tm.tsubst_dsubst_comm,
        tm_eval_dsubst1] at h0
      obtain ⟨m, hm⟩ := h0; exact ⟨m, by cases m <;> exact hm⟩)
  exact hNv.trans hFh12 hEq2

theorem tmEqOk_fhcom_inl {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B : Ty d n} {r r' : Dim d} {φ : Cof d} {t t0 : Tm (d + 1) n} {b b0 : Tm d n}
    (hA : TyOk S Φ Γ A) (hB : TyOk S Φ Γ B)
    (ht : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift t (Ty.sum A B).dshift)
    (ht0 : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift t0 A.dshift)
    (hteq : TmEqOk S (φ.dshift :: Φ.dshift) Γ.dshift t (.inl t0) (Ty.sum A B).dshift)
    (hb : TermOk S Φ Γ b (.sum A B)) (hb0 : TermOk S Φ Γ b0 A)
    (hbeq : TmEqOk S Φ Γ b (.inl b0) (.sum A B))
    (hbd : TmEqOk S (φ :: Φ) Γ (t.dsubst1 r) b (.sum A B))
    (hbd0 : TmEqOk S (φ :: Φ) Γ (t0.dsubst1 r) b0 A) :
    TmEqOk S Φ Γ (.fhcom (.sum A B) r r' φ t b) (.inl (.com A.dshift r r' φ t0 b0)) (.sum A B) := by
  have hCong : TermOk S Φ Γ (.fhcom (.sum A B) r r' φ t b) (.sum A B) :=
    tmEqOk_fhcom_cong rfl rfl (tyEqOk_sum hA hB) (CofEntails.refl r) (CofEntails.refl r')
      ⟨CofEntails.head _ _, CofEntails.head _ _⟩ ht hb hbd
  obtain ⟨lA, hA⟩ := hA
  obtain ⟨lB, hB⟩ := hB
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  have hRv := semTyAt_valid hR
  have hFh12 := hCong hΦ hΓ hR
  have hΓ2 := ctxRel_refl_right hΓ
  obtain ⟨RA, hRA⟩ := hA hΦ hΓ2
  obtain ⟨RB, hRB⟩ := hB hΦ hΓ2
  let lm := max lA lB
  have hRAm := semTyAt_mono (Nat.le_max_left lA lB) hRA
  have hRBm := semTyAt_mono (Nat.le_max_right lA lB) hRB
  have hSum2 := semTyAt_sum hRAm hRBm
  have hREq : R = SumPer S RA RB :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lm) (semTyAt_refl_right hR))
      (semTyAt_mono (Nat.le_max_right l lm) hSum2)
  subst R
  have hEq2 := semTyAt_fhcom_inl_eq hRAm hRBm (r.subst ρ) (r'.subst ρ) (φ.dsubst ρ)
    ((t.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
    ((t0.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
    ((b.dsubst ρ).tsubst σ2) ((b0.dsubst ρ).tsubst σ2)
    (fun τ hτ => by
      rw [cofSat_dsubst] at hτ
      have h0 := ht0 (faceSat_dshift_cons_lift (faceSat_mono τ hΦ) hτ)
        (ctxRel_dshift_lift (ctxRel_res τ hΓ2)) (semTyAt_dshift_lift_eval τ hRAm)
      rw [← TSub.dsubst_dshift, ← DSub.lift_comp, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm] at h0
      simpa only [CubPer.res_rel, DSub.id_comp] using h0)
    (fun τ hτ => by
      rw [cofSat_dsubst] at hτ
      have h0 := hteq (faceSat_dshift_cons_lift (faceSat_mono τ hΦ) hτ)
        (ctxRel_dshift_lift (ctxRel_res τ hΓ2))
        (semTyAt_dshift_lift_eval (A := .sum A B) τ (by simpa only [Ty.dsubst, Ty.tsubst] using hSum2))
      simp only [Tm.dsubst, Tm.tsubst] at h0
      rw [← TSub.dsubst_dshift, ← DSub.lift_comp, ← Tm.dsubst_comp, ← Tm.dsubst_comp,
        ← Tm.tsubst_dsubst_comm, ← Tm.tsubst_dsubst_comm] at h0
      simpa only [CubPer.res_rel, DSub.id_comp] using h0)
    (hb0 hΦ hΓ2 hRAm)
    (hbeq hΦ hΓ2 hSum2)
    (fun τ hτ => by
      rw [cofSat_dsubst] at hτ
      have hAτ := semTyAt_dsubst τ hRAm
      rw [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] at hAτ
      have h0 := hbd0 (faceSat_cons hτ (faceSat_mono τ hΦ)) (ctxRel_res τ hΓ2) hAτ
      rw [← Tm.dsubst_comp, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm, ← Tm.tsubst_dsubst_comm,
        tm_eval_dsubst1] at h0
      simpa only [CubPer.res_rel, DSub.id_comp] using h0)
  rw [← ty_dshift_dsubst_eval] at hEq2
  exact hRv.trans hFh12 hEq2

theorem tmEqOk_fhcom_inr {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B : Ty d n} {r r' : Dim d} {φ : Cof d} {t t0 : Tm (d + 1) n} {b b0 : Tm d n}
    (hA : TyOk S Φ Γ A) (hB : TyOk S Φ Γ B)
    (ht : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift t (Ty.sum A B).dshift)
    (ht0 : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift t0 B.dshift)
    (hteq : TmEqOk S (φ.dshift :: Φ.dshift) Γ.dshift t (.inr t0) (Ty.sum A B).dshift)
    (hb : TermOk S Φ Γ b (.sum A B)) (hb0 : TermOk S Φ Γ b0 B)
    (hbeq : TmEqOk S Φ Γ b (.inr b0) (.sum A B))
    (hbd : TmEqOk S (φ :: Φ) Γ (t.dsubst1 r) b (.sum A B))
    (hbd0 : TmEqOk S (φ :: Φ) Γ (t0.dsubst1 r) b0 B) :
    TmEqOk S Φ Γ (.fhcom (.sum A B) r r' φ t b) (.inr (.com B.dshift r r' φ t0 b0)) (.sum A B) := by
  have hCong : TermOk S Φ Γ (.fhcom (.sum A B) r r' φ t b) (.sum A B) :=
    tmEqOk_fhcom_cong rfl rfl (tyEqOk_sum hA hB) (CofEntails.refl r) (CofEntails.refl r')
      ⟨CofEntails.head _ _, CofEntails.head _ _⟩ ht hb hbd
  obtain ⟨lA, hA⟩ := hA
  obtain ⟨lB, hB⟩ := hB
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  have hRv := semTyAt_valid hR
  have hFh12 := hCong hΦ hΓ hR
  have hΓ2 := ctxRel_refl_right hΓ
  obtain ⟨RA, hRA⟩ := hA hΦ hΓ2
  obtain ⟨RB, hRB⟩ := hB hΦ hΓ2
  let lm := max lA lB
  have hRAm := semTyAt_mono (Nat.le_max_left lA lB) hRA
  have hRBm := semTyAt_mono (Nat.le_max_right lA lB) hRB
  have hSum2 := semTyAt_sum hRAm hRBm
  have hREq : R = SumPer S RA RB :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lm) (semTyAt_refl_right hR))
      (semTyAt_mono (Nat.le_max_right l lm) hSum2)
  subst R
  have hEq2 := semTyAt_fhcom_inr_eq hRAm hRBm (r.subst ρ) (r'.subst ρ) (φ.dsubst ρ)
    ((t.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
    ((t0.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
    ((b.dsubst ρ).tsubst σ2) ((b0.dsubst ρ).tsubst σ2)
    (fun τ hτ => by
      rw [cofSat_dsubst] at hτ
      have h0 := ht0 (faceSat_dshift_cons_lift (faceSat_mono τ hΦ) hτ)
        (ctxRel_dshift_lift (ctxRel_res τ hΓ2)) (semTyAt_dshift_lift_eval τ hRBm)
      rw [← TSub.dsubst_dshift, ← DSub.lift_comp, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm] at h0
      simpa only [CubPer.res_rel, DSub.id_comp] using h0)
    (fun τ hτ => by
      rw [cofSat_dsubst] at hτ
      have h0 := hteq (faceSat_dshift_cons_lift (faceSat_mono τ hΦ) hτ)
        (ctxRel_dshift_lift (ctxRel_res τ hΓ2))
        (semTyAt_dshift_lift_eval (A := .sum A B) τ (by simpa only [Ty.dsubst, Ty.tsubst] using hSum2))
      simp only [Tm.dsubst, Tm.tsubst] at h0
      rw [← TSub.dsubst_dshift, ← DSub.lift_comp, ← Tm.dsubst_comp, ← Tm.dsubst_comp,
        ← Tm.tsubst_dsubst_comm, ← Tm.tsubst_dsubst_comm] at h0
      simpa only [CubPer.res_rel, DSub.id_comp] using h0)
    (hb0 hΦ hΓ2 hRBm)
    (hbeq hΦ hΓ2 hSum2)
    (fun τ hτ => by
      rw [cofSat_dsubst] at hτ
      have hBτ := semTyAt_dsubst τ hRBm
      rw [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] at hBτ
      have h0 := hbd0 (faceSat_cons hτ (faceSat_mono τ hΦ)) (ctxRel_res τ hΓ2) hBτ
      rw [← Tm.dsubst_comp, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm, ← Tm.tsubst_dsubst_comm,
        tm_eval_dsubst1] at h0
      simpa only [CubPer.res_rel, DSub.id_comp] using h0)
  rw [← ty_dshift_dsubst_eval] at hEq2
  exact hRv.trans hFh12 hEq2

theorem tmEqOk_com_list_nil {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hA : TyOk S Φ.dshift Γ.dshift A)
    (ht : TmEqOk S (φ.dshift :: Φ.dshift) Γ.dshift t .nil (.list A))
    (hb : TmEqOk S Φ Γ b .nil (.list (A.dsubst1 r))) :
    TmEqOk S Φ Γ (.com (.list A) r r' φ t b) .nil (.list (A.dsubst1 r')) := by
  obtain ⟨lA, hA⟩ := hA
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  have hΓ1 := ctxRel_refl_left hΓ
  obtain ⟨RA, hRA⟩ := hA (faceSat_dshift_lift hΦ) (ctxRel_dshift_lift hΓ1)
  have hList1 := semTyAt_list hRA
  have hList1r' : SemTyAt S lA ((((Ty.list A).dsubst1 r').dsubst ρ).tsubst σ1)
      ((((Ty.list A).dsubst1 r').dsubst ρ).tsubst σ1) ((ListPer S RA).res (DSub.single (r'.subst ρ))) := by
    rw [ty_eval_dsubst1]; exact semTyAt_dsubst (DSub.single (r'.subst ρ)) hList1
  have hREq : R = (ListPer S RA).res (DSub.single (r'.subst ρ)) :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lA) (semTyAt_refl_left hR))
      (semTyAt_mono (Nat.le_max_right l lA) hList1r')
  subst R
  have hEq1 := semTyAt_com_list_nil_eq hRA (r.subst ρ) (r'.subst ρ) (φ.dsubst ρ)
    ((t.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1)) ((b.dsubst ρ).tsubst σ1)
    (fun τ hτ => by
      rw [cofSat_dsubst] at hτ
      have hLτ := semTyAt_dsubst (DSub.lift τ) hList1
      have hLτ' : SemTyAt S lA
          (((Ty.list A).dsubst (DSub.lift (DSub.comp τ ρ))).tsubst (TSub.dshift (TSub.dsubst τ σ1)))
          (((Ty.list A).dsubst (DSub.lift (DSub.comp τ ρ))).tsubst (TSub.dshift (TSub.dsubst τ σ1)))
          ((ListPer S RA).res (DSub.lift τ)) := by
        simpa only [Ty.dsubst, Ty.tsubst, Ty.tsubst_dsubst_comm, Ty.dsubst_comp,
          DSub.lift_comp, TSub.dsubst_dshift] using hLτ
      have h0 := ht (faceSat_dshift_cons_lift (faceSat_mono τ hΦ) hτ)
        (ctxRel_dshift_lift (ctxRel_res τ hΓ1)) hLτ'
      simp only [Tm.dsubst, Tm.tsubst] at h0
      rw [← TSub.dsubst_dshift, ← DSub.lift_comp, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm] at h0
      simpa only [CubPer.res_rel, DSub.id_comp] using h0)
    (by
      have hLr : SemTyAt S lA ((((Ty.list A).dsubst1 r).dsubst ρ).tsubst σ1)
          ((((Ty.list A).dsubst1 r).dsubst ρ).tsubst σ1) ((ListPer S RA).res (DSub.single (r.subst ρ))) := by
        rw [ty_eval_dsubst1]; exact semTyAt_dsubst (DSub.single (r.subst ρ)) hList1
      simpa only [CubPer.res_rel, DSub.id_comp, Tm.dsubst, Tm.tsubst] using hb hΦ hΓ1 hLr)
  simpa only [Ty.dsubst, Ty.tsubst, Tm.dsubst, Tm.tsubst, CubPer.res_rel, DSub.id_comp] using hEq1

theorem tmEqOk_com_list_cons {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d}
    {t th tt : Tm (d + 1) n} {b bh bt : Tm d n}
    (hA : TyOk S Φ.dshift Γ.dshift A)
    (ht : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift t (.list A))
    (hth : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift th A)
    (htt : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift tt (.list A))
    (hteq : TmEqOk S (φ.dshift :: Φ.dshift) Γ.dshift t (.cons th tt) (.list A))
    (hb : TermOk S Φ Γ b (.list (A.dsubst1 r)))
    (hbh : TermOk S Φ Γ bh (A.dsubst1 r))
    (hbt : TermOk S Φ Γ bt (.list (A.dsubst1 r)))
    (hbeq : TmEqOk S Φ Γ b (.cons bh bt) (.list (A.dsubst1 r)))
    (hbd : TmEqOk S (φ :: Φ) Γ (t.dsubst1 r) b (.list (A.dsubst1 r)))
    (hbdh : TmEqOk S (φ :: Φ) Γ (th.dsubst1 r) bh (A.dsubst1 r))
    (hbdt : TmEqOk S (φ :: Φ) Γ (tt.dsubst1 r) bt (.list (A.dsubst1 r))) :
    TmEqOk S Φ Γ (.com (.list A) r r' φ t b)
      (.cons (.com A r r' φ th bh) (.com (.list A) r r' φ tt bt)) (.list (A.dsubst1 r')) := by
  have hCong : TermOk S Φ Γ (.com (.list A) r r' φ t b) (.list (A.dsubst1 r')) :=
    tmEqOk_com_cong (tyEqOk_list hA) (CofEntails.refl r) (CofEntails.refl r')
      ⟨CofEntails.head _ _, CofEntails.head _ _⟩ ht hb hbd
  obtain ⟨lA, hA⟩ := hA
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  have hRv := semTyAt_valid hR
  have hCom12 := hCong hΦ hΓ hR
  have hΓ2 := ctxRel_refl_right hΓ
  obtain ⟨RA, hRA⟩ := hA (faceSat_dshift_lift hΦ) (ctxRel_dshift_lift hΓ2)
  have hList2 := semTyAt_list hRA
  have hList2r' : SemTyAt S lA ((((Ty.list A).dsubst1 r').dsubst ρ).tsubst σ2)
      ((((Ty.list A).dsubst1 r').dsubst ρ).tsubst σ2) ((ListPer S RA).res (DSub.single (r'.subst ρ))) := by
    rw [ty_eval_dsubst1]; exact semTyAt_dsubst (DSub.single (r'.subst ρ)) hList2
  have hREq : R = (ListPer S RA).res (DSub.single (r'.subst ρ)) :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lA) (semTyAt_refl_right hR))
      (semTyAt_mono (Nat.le_max_right l lA) hList2r')
  subst R
  have hEq2 := semTyAt_com_list_cons_eq hRA (r.subst ρ) (r'.subst ρ) (φ.dsubst ρ)
    ((t.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
    ((th.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
    ((tt.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
    ((b.dsubst ρ).tsubst σ2) ((bh.dsubst ρ).tsubst σ2) ((bt.dsubst ρ).tsubst σ2)
    (fun τ hτ => by
      rw [cofSat_dsubst] at hτ
      have hAτ := semTyAt_dsubst (DSub.lift τ) hRA
      rw [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, DSub.lift_comp, TSub.dsubst_dshift] at hAτ
      have h0 := hth (faceSat_dshift_cons_lift (faceSat_mono τ hΦ) hτ)
        (ctxRel_dshift_lift (ctxRel_res τ hΓ2)) hAτ
      rw [← TSub.dsubst_dshift, ← DSub.lift_comp, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm] at h0
      simpa only [CubPer.res_rel, DSub.id_comp] using h0)
    (fun τ hτ => by
      rw [cofSat_dsubst] at hτ
      have hLτ := semTyAt_dsubst (DSub.lift τ) hList2
      have hLτ' : SemTyAt S lA
          (((Ty.list A).dsubst (DSub.lift (DSub.comp τ ρ))).tsubst (TSub.dshift (TSub.dsubst τ σ2)))
          (((Ty.list A).dsubst (DSub.lift (DSub.comp τ ρ))).tsubst (TSub.dshift (TSub.dsubst τ σ2)))
          ((ListPer S RA).res (DSub.lift τ)) := by
        simpa only [Ty.dsubst, Ty.tsubst, Ty.tsubst_dsubst_comm, Ty.dsubst_comp,
          DSub.lift_comp, TSub.dsubst_dshift] using hLτ
      have h0 := htt (faceSat_dshift_cons_lift (faceSat_mono τ hΦ) hτ)
        (ctxRel_dshift_lift (ctxRel_res τ hΓ2)) hLτ'
      rw [← TSub.dsubst_dshift, ← DSub.lift_comp, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm] at h0
      simpa only [CubPer.res_rel, DSub.id_comp] using h0)
    (fun τ hτ => by
      rw [cofSat_dsubst] at hτ
      have hLτ := semTyAt_dsubst (DSub.lift τ) hList2
      have hLτ' : SemTyAt S lA
          (((Ty.list A).dsubst (DSub.lift (DSub.comp τ ρ))).tsubst (TSub.dshift (TSub.dsubst τ σ2)))
          (((Ty.list A).dsubst (DSub.lift (DSub.comp τ ρ))).tsubst (TSub.dshift (TSub.dsubst τ σ2)))
          ((ListPer S RA).res (DSub.lift τ)) := by
        simpa only [Ty.dsubst, Ty.tsubst, Ty.tsubst_dsubst_comm, Ty.dsubst_comp,
          DSub.lift_comp, TSub.dsubst_dshift] using hLτ
      have h0 := hteq (faceSat_dshift_cons_lift (faceSat_mono τ hΦ) hτ)
        (ctxRel_dshift_lift (ctxRel_res τ hΓ2)) hLτ'
      simp only [Tm.dsubst, Tm.tsubst] at h0
      rw [← TSub.dsubst_dshift, ← DSub.lift_comp, ← Tm.dsubst_comp, ← Tm.dsubst_comp, ← Tm.dsubst_comp,
        ← Tm.tsubst_dsubst_comm, ← Tm.tsubst_dsubst_comm, ← Tm.tsubst_dsubst_comm] at h0
      simpa only [CubPer.res_rel, DSub.id_comp] using h0)
    (by
      have hAr := semTyAt_dsubst (DSub.single (r.subst ρ)) hRA
      rw [← Ty.dsubst1, ← ty_eval_dsubst1] at hAr
      simpa only [CubPer.res_rel, DSub.id_comp] using hbh hΦ hΓ2 hAr)
    (by
      have hLr : SemTyAt S lA ((((Ty.list A).dsubst1 r).dsubst ρ).tsubst σ2)
          ((((Ty.list A).dsubst1 r).dsubst ρ).tsubst σ2) ((ListPer S RA).res (DSub.single (r.subst ρ))) := by
        rw [ty_eval_dsubst1]; exact semTyAt_dsubst (DSub.single (r.subst ρ)) hList2
      simpa only [CubPer.res_rel, DSub.id_comp] using hbt hΦ hΓ2 hLr)
    (by
      have hLr : SemTyAt S lA ((((Ty.list A).dsubst1 r).dsubst ρ).tsubst σ2)
          ((((Ty.list A).dsubst1 r).dsubst ρ).tsubst σ2) ((ListPer S RA).res (DSub.single (r.subst ρ))) := by
        rw [ty_eval_dsubst1]; exact semTyAt_dsubst (DSub.single (r.subst ρ)) hList2
      simpa only [CubPer.res_rel, DSub.id_comp, Tm.dsubst, Tm.tsubst] using hbeq hΦ hΓ2 hLr)
    (fun τ hτ => by
      rw [cofSat_dsubst] at hτ
      have hAr := semTyAt_dsubst (DSub.single (r.subst ρ)) hRA
      rw [← Ty.dsubst1, ← ty_eval_dsubst1] at hAr
      have hArτ := semTyAt_dsubst τ hAr
      rw [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, CubPer.res_comp] at hArτ
      have h0 := hbdh (faceSat_cons hτ (faceSat_mono τ hΦ)) (ctxRel_res τ hΓ2) hArτ
      rw [← Tm.dsubst_comp, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm, ← Tm.tsubst_dsubst_comm,
        tm_eval_dsubst1] at h0
      simpa only [CubPer.res_rel, DSub.id_comp] using h0)
    (fun τ hτ => by
      rw [cofSat_dsubst] at hτ
      have hLr : SemTyAt S lA ((((Ty.list A).dsubst1 r).dsubst ρ).tsubst σ2)
          ((((Ty.list A).dsubst1 r).dsubst ρ).tsubst σ2) ((ListPer S RA).res (DSub.single (r.subst ρ))) := by
        rw [ty_eval_dsubst1]; exact semTyAt_dsubst (DSub.single (r.subst ρ)) hList2
      have hLrτ := semTyAt_dsubst τ hLr
      rw [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, CubPer.res_comp] at hLrτ
      have h0 := hbdt (faceSat_cons hτ (faceSat_mono τ hΦ)) (ctxRel_res τ hΓ2) hLrτ
      rw [← Tm.dsubst_comp, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm, ← Tm.tsubst_dsubst_comm,
        tm_eval_dsubst1] at h0
      simpa only [CubPer.res_rel, DSub.id_comp] using h0)
  exact hRv.trans hCom12 (by simpa only [Ty.dsubst, Ty.tsubst, Tm.dsubst, Tm.tsubst, CubPer.res_rel, DSub.id_comp] using hEq2)

theorem tmEqOk_fhcom_nil {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hA : TyOk S Φ Γ A)
    (ht : TmEqOk S (φ.dshift :: Φ.dshift) Γ.dshift t .nil (Ty.list A).dshift)
    (hb : TmEqOk S Φ Γ b .nil (.list A)) :
    TmEqOk S Φ Γ (.fhcom (.list A) r r' φ t b) .nil (.list A) := by
  obtain ⟨lA, hA⟩ := hA
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  have hΓ1 := ctxRel_refl_left hΓ
  obtain ⟨RA, hRA⟩ := hA hΦ hΓ1
  have hList1 := semTyAt_list hRA
  have hREq : R = ListPer S RA :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lA) (semTyAt_refl_left hR))
      (semTyAt_mono (Nat.le_max_right l lA) hList1)
  subst R
  exact semTyAt_fhcom_list_nil_eq hRA (r.subst ρ) (r'.subst ρ) (φ.dsubst ρ)
    ((t.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1)) ((b.dsubst ρ).tsubst σ1)
    (fun τ hτ => by
      rw [cofSat_dsubst] at hτ
      have h0 := ht (faceSat_dshift_cons_lift (faceSat_mono τ hΦ) hτ)
        (ctxRel_dshift_lift (ctxRel_res τ hΓ1))
        (semTyAt_dshift_lift_eval (A := .list A) τ (by simpa only [Ty.dsubst, Ty.tsubst] using hList1))
      simp only [Tm.dsubst, Tm.tsubst] at h0
      rw [← TSub.dsubst_dshift, ← DSub.lift_comp, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm] at h0
      simpa only [CubPer.res_rel, DSub.id_comp] using h0)
    (hb hΦ hΓ1 hList1)

theorem tmEqOk_fhcom_cons {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {r r' : Dim d} {φ : Cof d}
    {t th tt : Tm (d + 1) n} {b bh bt : Tm d n}
    (hA : TyOk S Φ Γ A)
    (ht : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift t (Ty.list A).dshift)
    (hth : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift th A.dshift)
    (htt : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift tt (Ty.list A).dshift)
    (hteq : TmEqOk S (φ.dshift :: Φ.dshift) Γ.dshift t (.cons th tt) (Ty.list A).dshift)
    (hb : TermOk S Φ Γ b (.list A))
    (hbh : TermOk S Φ Γ bh A)
    (hbt : TermOk S Φ Γ bt (.list A))
    (hbeq : TmEqOk S Φ Γ b (.cons bh bt) (.list A))
    (hbd : TmEqOk S (φ :: Φ) Γ (t.dsubst1 r) b (.list A))
    (hbdh : TmEqOk S (φ :: Φ) Γ (th.dsubst1 r) bh A)
    (hbdt : TmEqOk S (φ :: Φ) Γ (tt.dsubst1 r) bt (.list A)) :
    TmEqOk S Φ Γ (.fhcom (.list A) r r' φ t b)
      (.cons (.com A.dshift r r' φ th bh) (.fhcom (.list A) r r' φ tt bt)) (.list A) := by
  have hCong : TermOk S Φ Γ (.fhcom (.list A) r r' φ t b) (.list A) :=
    tmEqOk_fhcom_cong rfl rfl (tyEqOk_list hA) (CofEntails.refl r) (CofEntails.refl r')
      ⟨CofEntails.head _ _, CofEntails.head _ _⟩ ht hb hbd
  obtain ⟨lA, hA⟩ := hA
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  have hRv := semTyAt_valid hR
  have hFh12 := hCong hΦ hΓ hR
  have hΓ2 := ctxRel_refl_right hΓ
  obtain ⟨RA, hRA⟩ := hA hΦ hΓ2
  have hList2 := semTyAt_list hRA
  have hREq : R = ListPer S RA :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lA) (semTyAt_refl_right hR))
      (semTyAt_mono (Nat.le_max_right l lA) hList2)
  subst R
  have hEq2 := semTyAt_fhcom_list_cons_eq hRA (r.subst ρ) (r'.subst ρ) (φ.dsubst ρ)
    ((t.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
    ((th.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
    ((tt.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))
    ((b.dsubst ρ).tsubst σ2) ((bh.dsubst ρ).tsubst σ2) ((bt.dsubst ρ).tsubst σ2)
    (fun τ hτ => by
      rw [cofSat_dsubst] at hτ
      have h0 := hth (faceSat_dshift_cons_lift (faceSat_mono τ hΦ) hτ)
        (ctxRel_dshift_lift (ctxRel_res τ hΓ2)) (semTyAt_dshift_lift_eval τ hRA)
      rw [← TSub.dsubst_dshift, ← DSub.lift_comp, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm] at h0
      simpa only [CubPer.res_rel, DSub.id_comp] using h0)
    (fun τ hτ => by
      rw [cofSat_dsubst] at hτ
      have h0 := htt (faceSat_dshift_cons_lift (faceSat_mono τ hΦ) hτ)
        (ctxRel_dshift_lift (ctxRel_res τ hΓ2))
        (semTyAt_dshift_lift_eval (A := .list A) τ (by simpa only [Ty.dsubst, Ty.tsubst] using hList2))
      rw [← TSub.dsubst_dshift, ← DSub.lift_comp, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm] at h0
      simpa only [CubPer.res_rel, DSub.id_comp] using h0)
    (fun τ hτ => by
      rw [cofSat_dsubst] at hτ
      have h0 := hteq (faceSat_dshift_cons_lift (faceSat_mono τ hΦ) hτ)
        (ctxRel_dshift_lift (ctxRel_res τ hΓ2))
        (semTyAt_dshift_lift_eval (A := .list A) τ (by simpa only [Ty.dsubst, Ty.tsubst] using hList2))
      simp only [Tm.dsubst, Tm.tsubst] at h0
      rw [← TSub.dsubst_dshift, ← DSub.lift_comp, ← Tm.dsubst_comp, ← Tm.dsubst_comp, ← Tm.dsubst_comp,
        ← Tm.tsubst_dsubst_comm, ← Tm.tsubst_dsubst_comm, ← Tm.tsubst_dsubst_comm] at h0
      simpa only [CubPer.res_rel, DSub.id_comp] using h0)
    (hbh hΦ hΓ2 hRA)
    (hbt hΦ hΓ2 hList2)
    (hbeq hΦ hΓ2 hList2)
    (fun τ hτ => by
      rw [cofSat_dsubst] at hτ
      have hAτ := semTyAt_dsubst τ hRA
      rw [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] at hAτ
      have h0 := hbdh (faceSat_cons hτ (faceSat_mono τ hΦ)) (ctxRel_res τ hΓ2) hAτ
      rw [← Tm.dsubst_comp, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm, ← Tm.tsubst_dsubst_comm,
        tm_eval_dsubst1] at h0
      simpa only [CubPer.res_rel, DSub.id_comp] using h0)
    (fun τ hτ => by
      rw [cofSat_dsubst] at hτ
      have hLτ := semTyAt_dsubst τ hList2
      simp only [Ty.dsubst, Ty.tsubst_dsubst_comm, Ty.dsubst_comp] at hLτ
      have h0 := hbdt (faceSat_cons hτ (faceSat_mono τ hΦ)) (ctxRel_res τ hΓ2) hLτ
      rw [← Tm.dsubst_comp, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm, ← Tm.tsubst_dsubst_comm,
        tm_eval_dsubst1] at h0
      simpa only [CubPer.res_rel, DSub.id_comp] using h0)
  rw [← ty_dshift_dsubst_eval] at hEq2
  exact hRv.trans hFh12 hEq2

end Feijoa.Model
