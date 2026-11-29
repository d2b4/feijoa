import Feijoa.Model.Interp.Pushout

/-!
# Semantic Interpretation of Homotopy Pushout Eliminator (`Feijoa.Model.Interp.PushoutRec`)

Proves semantic soundness (`TmEqOk`) for `F6b` `pushoutRec`:
- `pushoutRec_ind_ok` (induction over `PushoutRel`)
- `tmEqOk_pushoutRec_cong`
- `tmEqOk_pushoutRec_inlP`, `tmEqOk_pushoutRec_inrP`, `tmEqOk_pushoutRec_glueP`, `tmEqOk_pushoutRec_fhcom`
-/

namespace Feijoa.Model

open Feijoa.Syntax
open Feijoa.Rules

/-! ## 1. Substitution & Evaluation Helpers -/

private theorem tsub_dsubst_comp_p {p m k q n : Nat} (τ : DSub p m) (ρ : DSub m k) (σ : TSub k q n) :
    TSub.dsubst τ (TSub.dsubst ρ σ) = TSub.dsubst (DSub.comp τ ρ) σ := by
  funext x
  simp only [TSub.dsubst, Tm.dsubst_comp]

private theorem tsub_dsubst_lift_dshift_p {m k n : Nat} (θ : DSub m k) (σ : TSub k 0 n) :
    TSub.dsubst (DSub.lift θ) (TSub.dshift σ) = TSub.dshift (TSub.dsubst θ σ) := by
  funext x
  simp only [TSub.dsubst, TSub.dshift, Tm.dsubst_comp, DSub.shift_lift]

private theorem tsub_dsubst_lift_dshift_lift_p {m k n : Nat} (θ : DSub m k) (σ : TSub k 0 n) :
    TSub.dsubst (DSub.lift θ) (TSub.lift (TSub.dshift σ)) =
      TSub.lift (TSub.dshift (TSub.dsubst θ σ)) := by
  funext x
  refine Fin.cases rfl (fun j => ?_) x
  simp only [TSub.dsubst, TSub.lift, TSub.dshift, Fin.cases_succ, Tm.dsubst_tren_comm,
    Tm.dsubst_comp, DSub.shift_lift]

private theorem dsub_comp_single_eq_p {m k : Nat} (τ : DSub m k) {r r' : Dim k}
    (hrr : r.subst τ = r'.subst τ) :
    DSub.comp τ (DSub.single r) = DSub.comp τ (DSub.single r') := by
  funext i
  refine Fin.cases ?_ (fun _ => rfl) i
  simpa only [DSub.comp, DSub.single, Fin.cases_zero] using hrr

private theorem dsub_lift_lift_wk1_eq_p {m k : Nat} (τ : DSub m k) :
    DSub.comp (DSub.lift (DSub.lift τ)) DSub.wk1 = DSub.lift (DSub.comp DSub.shift τ) := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  simp only [DSub.comp, DSub.wk1, DSub.lift, DSub.shift, Fin.cases_succ, Dim.subst]

private theorem dsubExt_shift_var0_p {m k : Nat} (τ : DSub m k) :
    dsubExt (DSub.comp DSub.shift τ) (.var 0) = DSub.lift τ := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  simp only [dsubExt, DSub.comp, DSub.lift, Fin.cases_succ, Dim.subst_comp, DSub.comp_assoc,
    DSub.single_shift, DSub.id_comp]

private theorem ty_eval_pi_tshift_p {k d n : Nat} (C A : Ty d n) (ρ : DSub k d) (σ : TSub k 0 n) :
    ((Ty.pi C A.tshift).dsubst ρ).tsubst σ =
      .pi ((C.dsubst ρ).tsubst σ) ((A.dsubst ρ).tsubst σ).tshift := by
  simp only [Ty.dsubst, Ty.tsubst]
  congr 1
  rw [Ty.tshift, Ty.dsubst_tren_comm, Ty.tsubst_tren, Ty.tshift, Ty.tren_tsubst]
  rfl

private theorem ty_eval_inlPSub {k d n : Nat} (M : Ty d (n + 1)) (ρ : DSub k d)
    (a : Tm k 0) (σ : TSub k 0 n) :
    ((M.tsubst TSub.inlPSub).dsubst ρ).tsubst (tsubCons a σ) =
      ((M.dsubst ρ).tsubst (TSub.lift σ)).tsubst1 (.inlP a) := by
  rw [Ty.tsubst_dsubst_comm, TSub.inlPSub_dsubst, Ty.tsubst_comp, Ty.tsubst1, Ty.tsubst_comp]
  congr 1
  funext x
  refine Fin.cases ?_ (fun j => ?_) x
  · simp only [TSub.comp, TSub.inlPSub, TSub.single, TSub.lift, tsubCons, Fin.cases_zero, Tm.tsubst]
  · simp only [TSub.comp, TSub.inlPSub, TSub.single, TSub.lift, tsubCons, Fin.cases_succ,
      Tm.tsubst, Tm.tsubst_tren]
    have hId : (fun x : Fin 0 => Fin.cases (.inlP a) Tm.var (TRen.shift x)) = TSub.id :=
      funext fun x => Fin.elim0 x
    rw [hId, Tm.tsubst_id]

private theorem ty_eval_inrPSub {k d n : Nat} (M : Ty d (n + 1)) (ρ : DSub k d)
    (b : Tm k 0) (σ : TSub k 0 n) :
    ((M.tsubst TSub.inrPSub).dsubst ρ).tsubst (tsubCons b σ) =
      ((M.dsubst ρ).tsubst (TSub.lift σ)).tsubst1 (.inrP b) := by
  rw [Ty.tsubst_dsubst_comm, TSub.inrPSub_dsubst, Ty.tsubst_comp, Ty.tsubst1, Ty.tsubst_comp]
  congr 1
  funext x
  refine Fin.cases ?_ (fun j => ?_) x
  · simp only [TSub.comp, TSub.inrPSub, TSub.single, TSub.lift, tsubCons, Fin.cases_zero, Tm.tsubst]
  · simp only [TSub.comp, TSub.inrPSub, TSub.single, TSub.lift, tsubCons, Fin.cases_succ,
      Tm.tsubst, Tm.tsubst_tren]
    have hId : (fun x : Fin 0 => Fin.cases (.inrP b) Tm.var (TRen.shift x)) = TSub.id :=
      funext fun x => Fin.elim0 x
    rw [hId, Tm.tsubst_id]

private theorem ty_eval_gluePSub {k d n : Nat} (M : Ty d (n + 1)) (f g : Tm d n)
    (θ : DSub k (d + 1)) (c : Tm k 0) (σ : TSub k 0 n) :
    ((M.dshift.tsubst (TSub.gluePSub f g)).dsubst θ).tsubst (tsubCons c σ) =
      ((M.dsubst (DSub.comp θ DSub.shift)).tsubst (TSub.lift σ)).tsubst1
        (.glueP ((f.dsubst (DSub.comp θ DSub.shift)).tsubst σ)
                ((g.dsubst (DSub.comp θ DSub.shift)).tsubst σ) c (θ 0)) := by
  rw [Ty.tsubst_dsubst_comm, Ty.dshift, Ty.dsubst_comp, Ty.tsubst_comp, Ty.tsubst1, Ty.tsubst_comp]
  congr 1
  funext x
  refine Fin.cases ?_ (fun j => ?_) x
  · simp only [TSub.comp, TSub.dsubst, TSub.gluePSub, TSub.single, TSub.lift, tsubCons,
      Fin.cases_zero, Tm.dsubst, Tm.tsubst, Dim.subst, Tm.tshift, Tm.dshift,
      Tm.dsubst_tren_comm, Tm.dsubst_comp, Tm.tsubst_tren]
    rfl
  · simp only [TSub.comp, TSub.dsubst, TSub.gluePSub, TSub.single, TSub.lift, tsubCons,
      Fin.cases_succ, Tm.dsubst, Tm.tsubst, Tm.tsubst_tren]
    have hId : (fun x : Fin 0 =>
        Fin.cases (.glueP ((f.dsubst (DSub.comp θ DSub.shift)).tsubst σ)
                          ((g.dsubst (DSub.comp θ DSub.shift)).tsubst σ) c (θ 0))
          Tm.var (TRen.shift x)) = TSub.id := funext fun x => Fin.elim0 x
    rw [hId, Tm.tsubst_id]

private theorem ty_eval_appVarSub {k d n : Nat} (T : Ty d (n + 1)) (f : Tm d n)
    (ρ : DSub k d) (c : Tm k 0) (σ : TSub k 0 n) :
    ((T.tsubst (TSub.appVarSub f)).dsubst ρ).tsubst (tsubCons c σ) =
      (T.dsubst ρ).tsubst (tsubCons (.app ((f.dsubst ρ).tsubst σ) c) σ) := by
  rw [Ty.tsubst_dsubst_comm, TSub.appVarSub_dsubst, Ty.tsubst_comp]
  congr 1
  funext x
  refine Fin.cases ?_ (fun j => ?_) x
  · simp only [TSub.comp, TSub.appVarSub, tsubCons, Fin.cases_zero, Tm.tsubst,
      Tm.tshift, Tm.tsubst_tren]
    rfl
  · simp only [TSub.comp, TSub.appVarSub, tsubCons, Fin.cases_succ, Tm.tsubst]

private theorem tm_eval_appVarSub {k d n : Nat} (t : Tm d (n + 1)) (f : Tm d n)
    (ρ : DSub k d) (c : Tm k 0) (σ : TSub k 0 n) :
    ((t.tsubst (TSub.appVarSub f)).dsubst ρ).tsubst (tsubCons c σ) =
      ((t.dsubst ρ).tsubst (TSub.lift σ)).tsubst1 (.app ((f.dsubst ρ).tsubst σ) c) := by
  rw [Tm.tsubst_dsubst_comm, TSub.appVarSub_dsubst, Tm.tsubst_comp, Tm.tsubst1, Tm.tsubst_comp]
  congr 1
  funext x
  refine Fin.cases ?_ (fun j => ?_) x
  · simp only [TSub.comp, TSub.appVarSub, TSub.single, TSub.lift, tsubCons, Fin.cases_zero,
      Tm.tsubst, Tm.tshift, Tm.tsubst_tren]
    rfl
  · simp only [TSub.comp, TSub.appVarSub, TSub.single, TSub.lift, tsubCons, Fin.cases_succ,
      Tm.tsubst, Tm.tsubst_tren]
    have hId : (fun x : Fin 0 => Fin.cases (.app ((f.dsubst ρ).tsubst σ) c) Tm.var (TRen.shift x)) = TSub.id :=
      funext fun x => Fin.elim0 x
    rw [hId, Tm.tsubst_id]

private theorem tm_eval_fg_dsubst1_tsubst1 {k d n : Nat} (fg : Tm (d + 1) (n + 1))
    (ρ : DSub k d) (σ : TSub k 0 n) (r : Dim k) (c : Tm k 0) :
    (fg.dsubst (dsubExt ρ r)).tsubst (tsubCons c σ) =
      (((fg.dsubst (DSub.lift ρ)).tsubst (TSub.lift (TSub.dshift σ))).dsubst1 r).tsubst1 c := by
  rw [Tm.dsubst1, Tm.tsubst1, Tm.tsubst_dsubst_comm, Tm.dsubst_comp, Tm.tsubst_comp]
  have hD : DSub.comp (DSub.single r) (DSub.lift ρ) = dsubExt ρ r := by
    rw [← dsubExt_id, dsubExt_comp_lift, DSub.id_comp]
  rw [hD]
  congr 1
  funext x
  refine Fin.cases rfl (fun j => ?_) x
  simp only [TSub.comp, TSub.dsubst, TSub.lift, TSub.dshift, TSub.single, tsubCons, Fin.cases_succ,
    Tm.dsubst_tren_comm, Tm.dsubst_comp, DSub.single_shift, Tm.dsubst_id, Tm.tsubst_tren]
  exact (Tm.tsubst_id _).symm

private theorem tm_eval_fg_dsubst1_const {k d n : Nat} (fg : Tm (d + 1) (n + 1))
    (ρ : DSub k d) (σ : TSub k 0 n) (r0 : Dim d) (c : Tm k 0) :
    ((fg.dsubst1 r0).dsubst ρ).tsubst (tsubCons c σ) =
      (((fg.dsubst (DSub.lift ρ)).tsubst (TSub.lift (TSub.dshift σ))).dsubst1 (r0.subst ρ)).tsubst1 c := by
  rw [Tm.dsubst1, Tm.dsubst_comp, dsub_comp_single, tm_eval_fg_dsubst1_tsubst1]

private theorem pushoutRec_dshift_dsubst_lift {m k d n : Nat}
    (M : Ty d (n + 1)) (fl fr : Tm d (n + 1)) (fg : Tm (d + 1) (n + 1))
    (ρ : DSub k d) (σ : TSub k 0 n) (τ : DSub m k) (t : Tm (k + 1) 0) :
    (Tm.pushoutRec ((M.dsubst ρ).tsubst (TSub.lift σ)).dshift
      ((fl.dsubst ρ).tsubst (TSub.lift σ)).dshift
      ((fr.dsubst ρ).tsubst (TSub.lift σ)).dshift
      (((fg.dsubst (DSub.lift ρ)).tsubst (TSub.lift (TSub.dshift σ))).dsubst DSub.wk1) t).dsubst (DSub.lift τ) =
    Tm.pushoutRec ((M.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst
        (TSub.lift (TSub.dsubst (DSub.comp DSub.shift τ) σ)))
      ((fl.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst
        (TSub.lift (TSub.dsubst (DSub.comp DSub.shift τ) σ)))
      ((fr.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst
        (TSub.lift (TSub.dsubst (DSub.comp DSub.shift τ) σ)))
      ((fg.dsubst (DSub.lift (DSub.comp (DSub.comp DSub.shift τ) ρ))).tsubst
        (TSub.lift (TSub.dshift (TSub.dsubst (DSub.comp DSub.shift τ) σ))))
      (t.dsubst (DSub.lift τ)) := by
  simp only [Tm.dsubst, Ty.dshift, Tm.dshift, Ty.dsubst_comp, Tm.dsubst_comp,
    Ty.tsubst_dsubst_comm, Tm.tsubst_dsubst_comm, tsub_dsubst_comp_p, DSub.shift_lift,
    dsub_lift_lift_wk1_eq_p, TSub.dsubst_lift, tsub_dsubst_lift_dshift_p, DSub.lift_comp, DSub.comp_assoc]

private theorem pushoutRec_dshift_dsubst1 {k : Nat}
    (M : Ty k 1) (fl fr : Tm k 1) (fg : Tm (k + 1) 1) (t : Tm (k + 1) 0) (r : Dim k) :
    (Tm.pushoutRec M.dshift fl.dshift fr.dshift (fg.dsubst DSub.wk1) t).dsubst1 r =
      Tm.pushoutRec M fl fr fg (t.dsubst1 r) := by
  simp only [Tm.dsubst1, Tm.dsubst, Ty.dshift, Tm.dshift, Ty.dsubst_comp, Tm.dsubst_comp,
    DSub.single_shift, Ty.dsubst_id, Tm.dsubst_id, dsub_lift_single_wk1]

private theorem pushoutRec_dsubst_eval {m k d n : Nat}
    (M : Ty d (n + 1)) (fl fr : Tm d (n + 1)) (fg : Tm (d + 1) (n + 1))
    (ρ : DSub k d) (σ : TSub k 0 n) (τ : DSub m k) (u : Tm k 0) :
    (Tm.pushoutRec ((M.dsubst ρ).tsubst (TSub.lift σ)) ((fl.dsubst ρ).tsubst (TSub.lift σ))
      ((fr.dsubst ρ).tsubst (TSub.lift σ))
      ((fg.dsubst (DSub.lift ρ)).tsubst (TSub.lift (TSub.dshift σ))) u).dsubst τ =
    Tm.pushoutRec ((M.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ)))
      ((fl.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ)))
      ((fr.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ)))
      ((fg.dsubst (DSub.lift (DSub.comp τ ρ))).tsubst (TSub.lift (TSub.dshift (TSub.dsubst τ σ))))
      (u.dsubst τ) := by
  simp only [Tm.dsubst, Ty.tsubst_dsubst_comm, Tm.tsubst_dsubst_comm,
    Ty.dsubst_comp, Tm.dsubst_comp, TSub.dsubst_lift, tsub_dsubst_lift_dshift_p, DSub.lift_comp]

private theorem arrow_eval_p {S : Sig} {l d n k m : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {C A : Ty d n} {f f' : Tm d n} {ρ : DSub k d} {σ1 σ2 : TSub k 0 n}
    {RC RA : CubPer k}
    (hΦ : FaceSat ρ Φ) (hΓ : CtxRel S Γ ρ σ1 σ2)
    (hC : SemTyAt S l ((C.dsubst ρ).tsubst σ1) ((C.dsubst ρ).tsubst σ2) RC)
    (hA : SemTyAt S l ((A.dsubst ρ).tsubst σ1) ((A.dsubst ρ).tsubst σ2) RA)
    (hf : TmEqOk S Φ Γ f f' (.pi C A.tshift))
    (τ : DSub m k) {a1 a2 : Tm m 0} (ha : RC.rel (DSub.comp τ DSub.id) a1 a2) :
    RA.rel (DSub.comp τ DSub.id) (.app (((f.dsubst ρ).tsubst σ1).dsubst τ) a1)
      (.app (((f'.dsubst ρ).tsubst σ2).dsubst τ) a2) := by
  have hPi : SemTyAt S l (((Ty.pi C A.tshift).dsubst ρ).tsubst σ1)
      (((Ty.pi C A.tshift).dsubst ρ).tsubst σ2) (ArrowPer RC RA) := by
    rw [ty_eval_pi_tshift_p, ty_eval_pi_tshift_p]
    exact semTyAt_arrow hC hA
  exact hf hΦ hΓ hPi τ a1 a2 ha

private theorem semTyAt_pushout_at_res {S : Sig} {lA lB lC d k : Nat}
    {A1 A2 B1 B2 C1 C2 : Ty k 0} {f1 f2 g1 g2 : Tm k 0}
    {RA RB RC : CubPer d} {f0 g0 : Tm d 0} {ψ : DSub k d}
    (hA : SemTyAt S lA A1 A2 (RA.res ψ))
    (hB : SemTyAt S lB B1 B2 (RB.res ψ))
    (hC : SemTyAt S lC C1 C2 (RC.res ψ))
    (hf12 : (ArrowPer (RC.res ψ) (RA.res ψ)).rel DSub.id f1 f2)
    (hg12 : (ArrowPer (RC.res ψ) (RB.res ψ)).rel DSub.id g1 g2)
    (hf10 : (ArrowPer RC RA).rel ψ f1 (f0.dsubst ψ))
    (hg10 : (ArrowPer RC RB).rel ψ g1 (g0.dsubst ψ)) :
    SemTyAt S (max lA (max lB lC)) (.pushout A1 B1 C1 f1 g1) (.pushout A2 B2 C2 f2 g2)
      ((PushoutPer S RA RB RC f0 g0).res ψ) := by
  have hAm : SemTyAt S (max lA (max lB lC)) A1 A2 (RA.res ψ) :=
    semTyAt_mono (l2 := max lA (max lB lC)) (by omega) hA
  have hBm : SemTyAt S (max lA (max lB lC)) B1 B2 (RB.res ψ) :=
    semTyAt_mono (l2 := max lA (max lB lC)) (by omega) hB
  have hCm : SemTyAt S (max lA (max lB lC)) C1 C2 (RC.res ψ) :=
    semTyAt_mono (l2 := max lA (max lB lC)) (by omega) hC
  have hP := semTyAt_pushout hAm hBm hCm hf12 hg12
  have hEq : PushoutPer S (RA.res ψ) (RB.res ψ) (RC.res ψ) f1 g1 =
      (PushoutPer S RA RB RC f0 g0).res ψ := by
    rw [pushoutPer_res]
    exact pushoutPer_eq (semTyAt_valid hA) (semTyAt_valid hB) (semTyAt_valid hC)
      (fun {_} τ _ _ ha => by
        simpa only [CubPer.res_rel, DSub.comp_id] using
          hf10 τ _ _ (by simpa only [CubPer.res_rel, DSub.comp_id] using ha))
      (fun {_} τ _ _ ha => by
        simpa only [CubPer.res_rel, DSub.comp_id] using
          hg10 τ _ _ (by simpa only [CubPer.res_rel, DSub.comp_id] using ha))
  rwa [hEq] at hP

/-! ## 2. Motive-Substitution & Right-Boundary Lemmas -/

private theorem tyEqOk_inlPSub {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B C : Ty d n} {f g : Tm d n} {M1 M2 : Ty d (n + 1)}
    (hA : TyOk S Φ Γ A) (hB : TyOk S Φ Γ B) (hC : TyOk S Φ Γ C)
    (hf : TermOk S Φ Γ f (.pi C A.tshift)) (hg : TermOk S Φ Γ g (.pi C B.tshift))
    (hM : TyEqOk S Φ (.snoc Γ (.pushout A B C f g)) M1 M2) :
    TyEqOk S Φ (.snoc Γ A) (M1.tsubst TSub.inlPSub) (M2.tsubst TSub.inlPSub) := by
  obtain ⟨lP, hP⟩ := tyEqOk_pushout hA hB hC hf hg
  obtain ⟨lM, hM'⟩ := hM
  refine ⟨lM, fun {k ρ σ1 σ2} hΦ hΓ => ?_⟩
  obtain ⟨RP, hRP⟩ := hP hΦ hΓ.1
  obtain ⟨RA, RB, RC, hRA, _, _, _, _, rfl⟩ := semTyAt_pushout_inj hRP
  obtain ⟨lA0, RA0, hRA0, ha0⟩ := hΓ.2
  have hEqA : RA0 = RA := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lA0 lP) hRA0)
    (semTyAt_mono (Nat.le_max_right lA0 lP) hRA)
  subst RA0
  obtain ⟨Rm, hRm⟩ := hM' hΦ (ctxRel_snoc_ext hΓ.1 hRP (.inlP ha0))
  rw [ty_tsubst_cons, ty_tsubst_cons] at hRm
  have hCons1 : tsubCons (σ1 0) (tsubTail σ1) = σ1 := by funext x; refine Fin.cases rfl (fun _ => rfl) x
  have hCons2 : tsubCons (σ2 0) (tsubTail σ2) = σ2 := by funext x; refine Fin.cases rfl (fun _ => rfl) x
  refine ⟨Rm, ?_⟩
  rw [← hCons1, ← hCons2, ty_eval_inlPSub, ty_eval_inlPSub]
  exact hRm

private theorem tyEqOk_inrPSub {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B C : Ty d n} {f g : Tm d n} {M1 M2 : Ty d (n + 1)}
    (hA : TyOk S Φ Γ A) (hB : TyOk S Φ Γ B) (hC : TyOk S Φ Γ C)
    (hf : TermOk S Φ Γ f (.pi C A.tshift)) (hg : TermOk S Φ Γ g (.pi C B.tshift))
    (hM : TyEqOk S Φ (.snoc Γ (.pushout A B C f g)) M1 M2) :
    TyEqOk S Φ (.snoc Γ B) (M1.tsubst TSub.inrPSub) (M2.tsubst TSub.inrPSub) := by
  obtain ⟨lP, hP⟩ := tyEqOk_pushout hA hB hC hf hg
  obtain ⟨lM, hM'⟩ := hM
  refine ⟨lM, fun {k ρ σ1 σ2} hΦ hΓ => ?_⟩
  obtain ⟨RP, hRP⟩ := hP hΦ hΓ.1
  obtain ⟨RA, RB, RC, _, hRB, _, _, _, rfl⟩ := semTyAt_pushout_inj hRP
  obtain ⟨lB0, RB0, hRB0, hb0⟩ := hΓ.2
  have hEqB : RB0 = RB := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lB0 lP) hRB0)
    (semTyAt_mono (Nat.le_max_right lB0 lP) hRB)
  subst RB0
  obtain ⟨Rm, hRm⟩ := hM' hΦ (ctxRel_snoc_ext hΓ.1 hRP (.inrP hb0))
  rw [ty_tsubst_cons, ty_tsubst_cons] at hRm
  have hCons1 : tsubCons (σ1 0) (tsubTail σ1) = σ1 := by funext x; refine Fin.cases rfl (fun _ => rfl) x
  have hCons2 : tsubCons (σ2 0) (tsubTail σ2) = σ2 := by funext x; refine Fin.cases rfl (fun _ => rfl) x
  refine ⟨Rm, ?_⟩
  rw [← hCons1, ← hCons2, ty_eval_inrPSub, ty_eval_inrPSub]
  exact hRm

private theorem tyEqOk_gluePSub {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B C : Ty d n} {f g : Tm d n} {M1 M2 : Ty d (n + 1)}
    (hA : TyOk S Φ Γ A) (hB : TyOk S Φ Γ B) (hC : TyOk S Φ Γ C)
    (hf : TermOk S Φ Γ f (.pi C A.tshift)) (hg : TermOk S Φ Γ g (.pi C B.tshift))
    (hM : TyEqOk S Φ (.snoc Γ (.pushout A B C f g)) M1 M2) :
    TyEqOk S Φ.dshift (.snoc Γ.dshift C.dshift)
      (M1.dshift.tsubst (TSub.gluePSub f g)) (M2.dshift.tsubst (TSub.gluePSub f g)) := by
  obtain ⟨lP, hP⟩ := tyEqOk_pushout hA hB hC hf hg
  obtain ⟨lM, hM'⟩ := hM
  refine ⟨lM, fun {q θ τ1 τ2} hΦq hΓq => ?_⟩
  have hΦ0 : FaceSat (DSub.comp θ DSub.shift) Φ := fun ψ hψ => by
    have := hΦq ψ.dshift (List.mem_map.mpr ⟨ψ, hψ, rfl⟩)
    rwa [Cof.dshift, cofSat_dsubst] at this
  have hΓ0 : CtxRel S Γ (DSub.comp θ DSub.shift) (tsubTail τ1) (tsubTail τ2) :=
    ctxRel_dshift_iff.mp hΓq.1
  obtain ⟨RP, hRP⟩ := hP hΦ0 hΓ0
  obtain ⟨RA, RB, RC, hRA, hRB, hRC, hf12, hg12, rfl⟩ := semTyAt_pushout_inj hRP
  obtain ⟨lC0, RC0, hRC0, hc0⟩ := hΓq.2
  have hCeq : (C.dshift.dsubst θ).tsubst (tsubTail τ1) = (C.dsubst (DSub.comp θ DSub.shift)).tsubst (tsubTail τ1) := by
    rw [Ty.dshift, Ty.dsubst_comp]
  rw [hCeq] at hRC0
  have hEqRC : RC0 = RC := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC0 lP) hRC0)
    (semTyAt_mono (Nat.le_max_right lC0 lP) hRC)
  subst RC0
  have hAv := semTyAt_valid hRA; have hBv := semTyAt_valid hRB; have hCv := semTyAt_valid hRC
  have hCA := perValid_arrow hCv hAv; have hCB := perValid_arrow hCv hBv
  have hGlue : PushoutRel S RA RB RC
      ((f.dsubst (DSub.comp θ DSub.shift)).tsubst (tsubTail τ1))
      ((g.dsubst (DSub.comp θ DSub.shift)).tsubst (tsubTail τ1)) DSub.id
      (.glueP ((f.dsubst (DSub.comp θ DSub.shift)).tsubst (tsubTail τ1))
              ((g.dsubst (DSub.comp θ DSub.shift)).tsubst (tsubTail τ1)) (τ1 0) (θ 0))
      (.glueP ((f.dsubst (DSub.comp θ DSub.shift)).tsubst (tsubTail τ2))
              ((g.dsubst (DSub.comp θ DSub.shift)).tsubst (tsubTail τ2)) (τ2 0) (θ 0)) :=
    glueP_ok hAv hBv hCv (θ 0)
      (by rw [Tm.dsubst_id]; exact hCA.refl_left hf12)
      (by rw [Tm.dsubst_id]; exact hCA.sym hf12)
      (by rw [Tm.dsubst_id]; exact hCB.refl_left hg12)
      (by rw [Tm.dsubst_id]; exact hCB.sym hg12)
      hc0
  obtain ⟨Rm, hRm⟩ := hM' hΦ0 (ctxRel_snoc_ext hΓ0 hRP hGlue)
  rw [ty_tsubst_cons, ty_tsubst_cons] at hRm
  have hCons1 : tsubCons (τ1 0) (tsubTail τ1) = τ1 := by funext x; refine Fin.cases rfl (fun _ => rfl) x
  have hCons2 : tsubCons (τ2 0) (tsubTail τ2) = τ2 := by funext x; refine Fin.cases rfl (fun _ => rfl) x
  refine ⟨Rm, ?_⟩
  rw [← hCons1, ← hCons2, ty_eval_gluePSub, ty_eval_gluePSub]
  exact hRm

private theorem tyEqOk_appVarSub {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A C : Ty d n} {f : Tm d n} {T1 T2 : Ty d (n + 1)}
    (hA : TyOk S Φ Γ A) (hC : TyOk S Φ Γ C)
    (hf : TermOk S Φ Γ f (.pi C A.tshift))
    (hT : TyEqOk S Φ (.snoc Γ A) T1 T2) :
    TyEqOk S Φ (.snoc Γ C) (T1.tsubst (TSub.appVarSub f)) (T2.tsubst (TSub.appVarSub f)) := by
  obtain ⟨lA, hA'⟩ := hA; obtain ⟨lC, hC'⟩ := hC; obtain ⟨lT, hT'⟩ := hT
  refine ⟨lT, fun {k ρ σ1 σ2} hΦ hΓ => ?_⟩
  obtain ⟨RA, hRA⟩ := hA' hΦ hΓ.1
  obtain ⟨RC, hRC⟩ := hC' hΦ hΓ.1
  obtain ⟨lC0, RC0, hRC0, hc0⟩ := hΓ.2
  have hEqC : RC0 = RC := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC0 lC) hRC0)
    (semTyAt_mono (Nat.le_max_right lC0 lC) hRC)
  subst RC0
  have hApp : RA.rel DSub.id
      (.app ((f.dsubst ρ).tsubst (tsubTail σ1)) (σ1 0))
      (.app ((f.dsubst ρ).tsubst (tsubTail σ2)) (σ2 0)) := by
    have h0 := arrow_eval_p hΦ hΓ.1 (semTyAt_mono (Nat.le_max_right lA lC) hRC)
      (semTyAt_mono (Nat.le_max_left lA lC) hRA) hf DSub.id (by rwa [DSub.id_comp])
    rwa [DSub.id_comp, Tm.dsubst_id, Tm.dsubst_id] at h0
  obtain ⟨RT, hRT⟩ := hT' hΦ (ctxRel_snoc_ext hΓ.1 hRA hApp)
  have hCons1 : tsubCons (σ1 0) (tsubTail σ1) = σ1 := by funext x; refine Fin.cases rfl (fun _ => rfl) x
  have hCons2 : tsubCons (σ2 0) (tsubTail σ2) = σ2 := by funext x; refine Fin.cases rfl (fun _ => rfl) x
  refine ⟨RT, ?_⟩
  rw [← hCons1, ← hCons2, ty_eval_appVarSub, ty_eval_appVarSub]
  exact hRT

private theorem tmEqOk_appVarSub {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A C : Ty d n} {f : Tm d n} {t1 t2 : Tm d (n + 1)} {T : Ty d (n + 1)}
    (hA : TyOk S Φ Γ A) (hC : TyOk S Φ Γ C)
    (hf : TermOk S Φ Γ f (.pi C A.tshift))
    (ht : TmEqOk S Φ (.snoc Γ A) t1 t2 T) :
    TmEqOk S Φ (.snoc Γ C) (t1.tsubst (TSub.appVarSub f)) (t2.tsubst (TSub.appVarSub f))
      (T.tsubst (TSub.appVarSub f)) := by
  obtain ⟨lA, hA'⟩ := hA; obtain ⟨lC, hC'⟩ := hC
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨RA, hRA⟩ := hA' hΦ hΓ.1
  obtain ⟨RC, hRC⟩ := hC' hΦ hΓ.1
  obtain ⟨lC0, RC0, hRC0, hc0⟩ := hΓ.2
  have hEqC : RC0 = RC := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC0 lC) hRC0)
    (semTyAt_mono (Nat.le_max_right lC0 lC) hRC)
  subst RC0
  have hApp : RA.rel DSub.id
      (.app ((f.dsubst ρ).tsubst (tsubTail σ1)) (σ1 0))
      (.app ((f.dsubst ρ).tsubst (tsubTail σ2)) (σ2 0)) := by
    have h0 := arrow_eval_p hΦ hΓ.1 (semTyAt_mono (Nat.le_max_right lA lC) hRC)
      (semTyAt_mono (Nat.le_max_left lA lC) hRA) hf DSub.id (by rwa [DSub.id_comp])
    rwa [DSub.id_comp, Tm.dsubst_id, Tm.dsubst_id] at h0
  have hCons1 : tsubCons (σ1 0) (tsubTail σ1) = σ1 := by funext x; refine Fin.cases rfl (fun _ => rfl) x
  have hCons2 : tsubCons (σ2 0) (tsubTail σ2) = σ2 := by funext x; refine Fin.cases rfl (fun _ => rfl) x
  rw [← hCons1, ← hCons2, ty_eval_appVarSub, ty_eval_appVarSub] at hR
  have h0 := ht hΦ (ctxRel_snoc_ext hΓ.1 hRA hApp) hR
  rw [← hCons1, ← hCons2, tm_eval_appVarSub, tm_eval_appVarSub,
    ← tm_tsubst_cons, ← tm_tsubst_cons]
  exact h0

private theorem tmEqOk_pushoutRec_boundary_right {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B C : Ty d n} {f g : Tm d n} {M1 M2 : Ty d (n + 1)}
    {fl1 fl2 fr1 fr2 : Tm d (n + 1)} {fg1 fg2 : Tm (d + 1) (n + 1)}
    (hA : TyOk S Φ Γ A) (hB : TyOk S Φ Γ B) (hC : TyOk S Φ Γ C)
    (hf : TermOk S Φ Γ f (.pi C A.tshift)) (hg : TermOk S Φ Γ g (.pi C B.tshift))
    (hM : TyEqOk S Φ (.snoc Γ (.pushout A B C f g)) M1 M2)
    (hfl : TmEqOk S Φ (.snoc Γ A) fl1 fl2 (M1.tsubst TSub.inlPSub))
    (hfr : TmEqOk S Φ (.snoc Γ B) fr1 fr2 (M1.tsubst TSub.inrPSub))
    (hfg : TmEqOk S Φ.dshift (.snoc Γ.dshift C.dshift) fg1 fg2 (M1.dshift.tsubst (TSub.gluePSub f g)))
    (hfg0 : TmEqOk S Φ (.snoc Γ C) (fg1.dsubst1 .zero) (fl1.tsubst (TSub.appVarSub f))
      ((M1.tsubst TSub.inlPSub).tsubst (TSub.appVarSub f)))
    (hfg1 : TmEqOk S Φ (.snoc Γ C) (fg1.dsubst1 .one) (fr1.tsubst (TSub.appVarSub g))
      ((M1.tsubst TSub.inrPSub).tsubst (TSub.appVarSub g))) :
    TmEqOk S Φ (.snoc Γ C) (fg2.dsubst1 .zero) (fl2.tsubst (TSub.appVarSub f))
      ((M2.tsubst TSub.inlPSub).tsubst (TSub.appVarSub f)) ∧
    TmEqOk S Φ (.snoc Γ C) (fg2.dsubst1 .one) (fr2.tsubst (TSub.appVarSub g))
      ((M2.tsubst TSub.inrPSub).tsubst (TSub.appVarSub g)) := by
  have hMl := tyEqOk_inlPSub hA hB hC hf hg hM
  have hMr := tyEqOk_inrPSub hA hB hC hf hg hM
  have hMlf := tyEqOk_appVarSub hA hC hf hMl
  have hMrg := tyEqOk_appVarSub hB hC hg hMr
  obtain ⟨lP, hP⟩ := tyEqOk_pushout hA hB hC hf hg
  obtain ⟨lM1, hM1⟩ := tyEqOk_refl_left hM
  have hfg0_12 : TmEqOk S Φ (.snoc Γ C) (fg1.dsubst1 .zero) (fg2.dsubst1 .zero)
      ((M1.tsubst TSub.inlPSub).tsubst (TSub.appVarSub f)) := by
    intro k ρ σ1 σ2 hΦ hΓ l R hR
    have hΦ' : FaceSat (dsubExt ρ .zero) Φ.dshift := by
      rw [faceSat_dshift_iff, dsubExt_comp_shift]; exact hΦ
    have hΓ' : CtxRel S (.snoc Γ.dshift C.dshift) (dsubExt ρ .zero) σ1 σ2 := by
      refine ⟨by rw [ctxRel_dshift_iff, dsubExt_comp_shift]; exact hΓ.1, ?_⟩
      obtain ⟨l0, R0, hR0, hc0⟩ := hΓ.2
      exact ⟨l0, R0, by simpa only [Ty.dshift, Ty.dsubst_comp, dsubExt_comp_shift] using hR0, hc0⟩
    have hCons1 : tsubCons (σ1 0) (tsubTail σ1) = σ1 := by funext x; refine Fin.cases rfl (fun _ => rfl) x
    have hCons2 : tsubCons (σ2 0) (tsubTail σ2) = σ2 := by funext x; refine Fin.cases rfl (fun _ => rfl) x
    obtain ⟨RP, hRP⟩ := hP hΦ hΓ.1
    obtain ⟨RA, RB, RC, hRA, hRB, hRC, hf12, hg12, rfl⟩ := semTyAt_pushout_inj hRP
    obtain ⟨lC0, RC0, hRC0, hc0⟩ := hΓ.2
    have hEqC : RC0 = RC := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC0 lP) hRC0)
      (semTyAt_mono (Nat.le_max_right lC0 lP) hRC)
    subst RC0
    have hAv := semTyAt_valid hRA; have hBv := semTyAt_valid hRB; have hCv := semTyAt_valid hRC
    have hApp12 : RA.rel DSub.id (.app ((f.dsubst ρ).tsubst (tsubTail σ1)) (σ1 0))
        (.app ((f.dsubst ρ).tsubst (tsubTail σ2)) (σ2 0)) := by
      have h0 := hf12 DSub.id (σ1 0) (σ2 0) (by rwa [DSub.id_comp])
      rwa [DSub.id_comp, Tm.dsubst_id, Tm.dsubst_id] at h0
    have hApp1 := hAv.refl_left hApp12
    have hApp2 := hAv.refl_right hApp12
    have hG1 : PushoutRel S RA RB RC ((f.dsubst ρ).tsubst (tsubTail σ1)) ((g.dsubst ρ).tsubst (tsubTail σ1)) DSub.id
        (.glueP ((f.dsubst ρ).tsubst (tsubTail σ1)) ((g.dsubst ρ).tsubst (tsubTail σ1)) (σ1 0) .zero)
        (.inlP (.app ((f.dsubst ρ).tsubst (tsubTail σ1)) (σ1 0))) := glueP_zero_eq hAv hApp1
    have hG2 : PushoutRel S RA RB RC ((f.dsubst ρ).tsubst (tsubTail σ2)) ((g.dsubst ρ).tsubst (tsubTail σ2)) DSub.id
        (.glueP ((f.dsubst ρ).tsubst (tsubTail σ2)) ((g.dsubst ρ).tsubst (tsubTail σ2)) (σ2 0) .zero)
        (.inlP (.app ((f.dsubst ρ).tsubst (tsubTail σ2)) (σ2 0))) := glueP_zero_eq hAv hApp2
    obtain ⟨R1, hR1⟩ := hM1 hΦ (ctxRel_snoc_ext (ctxRel_refl_left hΓ.1) (semTyAt_refl_left hRP) hG1)
    rw [ty_tsubst_cons, ty_tsubst_cons] at hR1
    have hRP2 : SemTyAt S lP
        (((Ty.pushout A B C f g).dsubst ρ).tsubst (tsubTail σ2))
        (((Ty.pushout A B C f g).dsubst ρ).tsubst (tsubTail σ2))
        (PushoutPer S RA RB RC ((f.dsubst ρ).tsubst (tsubTail σ2)) ((g.dsubst ρ).tsubst (tsubTail σ2))) := by
      have h0 := semTyAt_refl_right hRP
      have hEqP := pushoutPer_eq hAv hBv hCv hf12 hg12
      rwa [hEqP] at h0
    obtain ⟨R2, hR2⟩ := hM1 hΦ (ctxRel_snoc_ext (ctxRel_refl_right hΓ.1) hRP2 hG2)
    rw [ty_tsubst_cons, ty_tsubst_cons] at hR2
    have hRinl : SemTyAt S l
        (((M1.dsubst ρ).tsubst (TSub.lift (tsubTail σ1))).tsubst1 (.inlP (.app ((f.dsubst ρ).tsubst (tsubTail σ1)) (σ1 0))))
        (((M1.dsubst ρ).tsubst (TSub.lift (tsubTail σ2))).tsubst1 (.inlP (.app ((f.dsubst ρ).tsubst (tsubTail σ2)) (σ2 0)))) R := by
      rw [← hCons1, ← hCons2, ty_eval_appVarSub, ty_eval_appVarSub, ty_eval_inlPSub, ty_eval_inlPSub] at hR
      exact hR
    have hEq1 : R1 = R := semTyAt_unique_mid (semTyAt_mono (Nat.le_max_left lM1 l) hR1)
      (semTyAt_mono (Nat.le_max_right lM1 l) hRinl)
    subst R1
    have hEq2 : R2 = R := semTyAt_unique_mid (semTyAt_mono (Nat.le_max_left lM1 l) hR2)
      (semTyAt_mono (Nat.le_max_right lM1 l) (semTyAt_sym hRinl))
    subst R2
    have hRm : SemTyAt S (max lM1 l)
        (((M1.dshift.tsubst (TSub.gluePSub f g)).dsubst (dsubExt ρ .zero)).tsubst σ1)
        (((M1.dshift.tsubst (TSub.gluePSub f g)).dsubst (dsubExt ρ .zero)).tsubst σ2) R := by
      rw [← hCons1, ← hCons2, ty_eval_gluePSub, ty_eval_gluePSub, dsubExt_comp_shift, dsubExt_zero]
      exact semTyAt_trans (semTyAt_mono (Nat.le_max_left lM1 l) hR1)
        (semTyAt_trans (semTyAt_mono (Nat.le_max_right lM1 l) hRinl)
          (semTyAt_mono (Nat.le_max_left lM1 l) (semTyAt_sym hR2)))
    have h0 := hfg hΦ' hΓ' hRm
    have hSub : ∀ (fg : Tm (d + 1) (n + 1)) (σ : TSub k 0 (n + 1)),
        (fg.dsubst (dsubExt ρ .zero)).tsubst σ = ((fg.dsubst1 .zero).dsubst ρ).tsubst σ := fun fg σ => by
      rw [Tm.dsubst1, Tm.dsubst_comp, dsub_comp_single, Dim.subst_zero]
    rwa [hSub fg1 σ1, hSub fg2 σ2] at h0
  have hfg1_12 : TmEqOk S Φ (.snoc Γ C) (fg1.dsubst1 .one) (fg2.dsubst1 .one)
      ((M1.tsubst TSub.inrPSub).tsubst (TSub.appVarSub g)) := by
    intro k ρ σ1 σ2 hΦ hΓ l R hR
    have hΦ' : FaceSat (dsubExt ρ .one) Φ.dshift := by
      rw [faceSat_dshift_iff, dsubExt_comp_shift]; exact hΦ
    have hΓ' : CtxRel S (.snoc Γ.dshift C.dshift) (dsubExt ρ .one) σ1 σ2 := by
      refine ⟨by rw [ctxRel_dshift_iff, dsubExt_comp_shift]; exact hΓ.1, ?_⟩
      obtain ⟨l0, R0, hR0, hc0⟩ := hΓ.2
      exact ⟨l0, R0, by simpa only [Ty.dshift, Ty.dsubst_comp, dsubExt_comp_shift] using hR0, hc0⟩
    have hCons1 : tsubCons (σ1 0) (tsubTail σ1) = σ1 := by funext x; refine Fin.cases rfl (fun _ => rfl) x
    have hCons2 : tsubCons (σ2 0) (tsubTail σ2) = σ2 := by funext x; refine Fin.cases rfl (fun _ => rfl) x
    obtain ⟨RP, hRP⟩ := hP hΦ hΓ.1
    obtain ⟨RA, RB, RC, hRA, hRB, hRC, hf12, hg12, rfl⟩ := semTyAt_pushout_inj hRP
    obtain ⟨lC0, RC0, hRC0, hc0⟩ := hΓ.2
    have hEqC : RC0 = RC := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC0 lP) hRC0)
      (semTyAt_mono (Nat.le_max_right lC0 lP) hRC)
    subst RC0
    have hAv := semTyAt_valid hRA; have hBv := semTyAt_valid hRB; have hCv := semTyAt_valid hRC
    have hApp12 : RB.rel DSub.id (.app ((g.dsubst ρ).tsubst (tsubTail σ1)) (σ1 0))
        (.app ((g.dsubst ρ).tsubst (tsubTail σ2)) (σ2 0)) := by
      have h0 := hg12 DSub.id (σ1 0) (σ2 0) (by rwa [DSub.id_comp])
      rwa [DSub.id_comp, Tm.dsubst_id, Tm.dsubst_id] at h0
    have hApp1 := hBv.refl_left hApp12
    have hApp2 := hBv.refl_right hApp12
    have hG1 : PushoutRel S RA RB RC ((f.dsubst ρ).tsubst (tsubTail σ1)) ((g.dsubst ρ).tsubst (tsubTail σ1)) DSub.id
        (.glueP ((f.dsubst ρ).tsubst (tsubTail σ1)) ((g.dsubst ρ).tsubst (tsubTail σ1)) (σ1 0) .one)
        (.inrP (.app ((g.dsubst ρ).tsubst (tsubTail σ1)) (σ1 0))) := glueP_one_eq hBv hApp1
    have hG2 : PushoutRel S RA RB RC ((f.dsubst ρ).tsubst (tsubTail σ2)) ((g.dsubst ρ).tsubst (tsubTail σ2)) DSub.id
        (.glueP ((f.dsubst ρ).tsubst (tsubTail σ2)) ((g.dsubst ρ).tsubst (tsubTail σ2)) (σ2 0) .one)
        (.inrP (.app ((g.dsubst ρ).tsubst (tsubTail σ2)) (σ2 0))) := glueP_one_eq hBv hApp2
    obtain ⟨R1, hR1⟩ := hM1 hΦ (ctxRel_snoc_ext (ctxRel_refl_left hΓ.1) (semTyAt_refl_left hRP) hG1)
    rw [ty_tsubst_cons, ty_tsubst_cons] at hR1
    have hRP2 : SemTyAt S lP
        (((Ty.pushout A B C f g).dsubst ρ).tsubst (tsubTail σ2))
        (((Ty.pushout A B C f g).dsubst ρ).tsubst (tsubTail σ2))
        (PushoutPer S RA RB RC ((f.dsubst ρ).tsubst (tsubTail σ2)) ((g.dsubst ρ).tsubst (tsubTail σ2))) := by
      have h0 := semTyAt_refl_right hRP
      have hEqP := pushoutPer_eq hAv hBv hCv hf12 hg12
      rwa [hEqP] at h0
    obtain ⟨R2, hR2⟩ := hM1 hΦ (ctxRel_snoc_ext (ctxRel_refl_right hΓ.1) hRP2 hG2)
    rw [ty_tsubst_cons, ty_tsubst_cons] at hR2
    have hRinr : SemTyAt S l
        (((M1.dsubst ρ).tsubst (TSub.lift (tsubTail σ1))).tsubst1 (.inrP (.app ((g.dsubst ρ).tsubst (tsubTail σ1)) (σ1 0))))
        (((M1.dsubst ρ).tsubst (TSub.lift (tsubTail σ2))).tsubst1 (.inrP (.app ((g.dsubst ρ).tsubst (tsubTail σ2)) (σ2 0)))) R := by
      rw [← hCons1, ← hCons2, ty_eval_appVarSub, ty_eval_appVarSub, ty_eval_inrPSub, ty_eval_inrPSub] at hR
      exact hR
    have hEq1 : R1 = R := semTyAt_unique_mid (semTyAt_mono (Nat.le_max_left lM1 l) hR1)
      (semTyAt_mono (Nat.le_max_right lM1 l) hRinr)
    subst R1
    have hEq2 : R2 = R := semTyAt_unique_mid (semTyAt_mono (Nat.le_max_left lM1 l) hR2)
      (semTyAt_mono (Nat.le_max_right lM1 l) (semTyAt_sym hRinr))
    subst R2
    have hRm : SemTyAt S (max lM1 l)
        (((M1.dshift.tsubst (TSub.gluePSub f g)).dsubst (dsubExt ρ .one)).tsubst σ1)
        (((M1.dshift.tsubst (TSub.gluePSub f g)).dsubst (dsubExt ρ .one)).tsubst σ2) R := by
      rw [← hCons1, ← hCons2, ty_eval_gluePSub, ty_eval_gluePSub, dsubExt_comp_shift, dsubExt_zero]
      exact semTyAt_trans (semTyAt_mono (Nat.le_max_left lM1 l) hR1)
        (semTyAt_trans (semTyAt_mono (Nat.le_max_right lM1 l) hRinr)
          (semTyAt_mono (Nat.le_max_left lM1 l) (semTyAt_sym hR2)))
    have h0 := hfg hΦ' hΓ' hRm
    have hSub : ∀ (fg : Tm (d + 1) (n + 1)) (σ : TSub k 0 (n + 1)),
        (fg.dsubst (dsubExt ρ .one)).tsubst σ = ((fg.dsubst1 .one).dsubst ρ).tsubst σ := fun fg σ => by
      rw [Tm.dsubst1, Tm.dsubst_comp, dsub_comp_single, Dim.subst_one]
    rwa [hSub fg1 σ1, hSub fg2 σ2] at h0
  exact ⟨tmEqOk_conv (tmEqOk_trans (tmEqOk_sym hfg0_12) (tmEqOk_trans hfg0 (tmEqOk_appVarSub hA hC hf hfl))) hMlf,
         tmEqOk_conv (tmEqOk_trans (tmEqOk_sym hfg1_12) (tmEqOk_trans hfg1 (tmEqOk_appVarSub hB hC hg hfr))) hMrg⟩

/-! ## 3. `pushoutRec` `fhcom` Head-Expansion Helper -/

private theorem pushoutRec_fhcom_step_left {S : Sig} {k l : Nat}
    {A0 B0 C0 : Ty k 0} {f0 g0 : Tm k 0} {M : Ty k 1} {fl fr : Tm k 1} {fg : Tm (k + 1) 1}
    {r r' : Dim k} {φ : Cof k} {t : Tm (k + 1) 0} {a rhs : Tm k 0}
    {RM_line : CubPer (k + 1)}
    (hM_line : SemTyAt S l (M.dshift.tsubst1 (fhcomFill (.pushout A0 B0 C0 f0 g0) r φ t a))
      (M.dshift.tsubst1 (fhcomFill (.pushout A0 B0 C0 f0 g0) r φ t a)) RM_line)
    (hRed : RM_line.rel (DSub.single r') (pushoutRecFhcomReduct A0 B0 C0 f0 g0 M fl fr fg r r' φ t a) rhs)
    (hCap : RM_line.rel (DSub.single r) (.pushoutRec M fl fr fg a) (.pushoutRec M fl fr fg a))
    (hTube : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ →
      RM_line.rel (DSub.lift τ)
        ((Tm.pushoutRec M.dshift fl.dshift fr.dshift (fg.dsubst DSub.wk1) t).dsubst (DSub.lift τ))
        ((Tm.pushoutRec M.dshift fl.dshift fr.dshift (fg.dsubst DSub.wk1) t).dsubst (DSub.lift τ)))
    (hCompat : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ →
      RM_line.rel (DSub.comp τ (DSub.single r))
        (((Tm.pushoutRec M.dshift fl.dshift fr.dshift (fg.dsubst DSub.wk1) t).dsubst1 r).dsubst τ)
        ((Tm.pushoutRec M fl fr fg a).dsubst τ)) :
    RM_line.rel (DSub.single r') (.pushoutRec M fl fr fg (.fhcom (.pushout A0 B0 C0 f0 g0) r r' φ t a)) rhs := by
  have hRv := semTyAt_valid hM_line
  refine hRv.coh_exp_left hRed fun {m} τ => ?_
  by_cases hrrτ : r.subst τ = r'.subst τ
  · refine ⟨(Tm.pushoutRec M fl fr fg a).dsubst τ,
      steps_pushoutRec (Steps.single (.fhcom_pushout_refl _ _ _ _ _ _ _ _ _ _ hrrτ)), ?_⟩
    have hSub : DSub.comp τ (DSub.single r') = DSub.comp τ (DSub.single r) :=
      (dsub_comp_single_eq_p τ hrrτ).symm
    have hCapτ : RM_line.rel (DSub.comp τ (DSub.single r'))
        ((Tm.pushoutRec M fl fr fg a).dsubst τ) ((Tm.pushoutRec M fl fr fg a).dsubst τ) := by
      rw [hSub]; exact hRv.res τ hCap
    have hComRefl := com_refl_eq hRv
      (A := (M.dshift.tsubst1 (fhcomFill (.pushout A0 B0 C0 f0 g0) r φ t a)).dsubst (DSub.lift τ))
      (φ := φ.dsubst τ)
      (t := (Tm.pushoutRec M.dshift fl.dshift fr.dshift (fg.dsubst DSub.wk1) t).dsubst (DSub.lift τ))
      (ψ := DSub.comp τ (DSub.single r')) hrrτ hCapτ
    simpa only [pushoutRecFhcomReduct_dsubst, pushoutRecFhcomReduct, Tm.dsubst, Ty.dsubst,
      Ty.tsubst1_dsubst, Ty.dshift_dsubst, fhcomFill_dsubst, Tm.dshift_dsubst,
      dsub_lift_lift_wk1] using hRv.sym hComRefl
  · by_cases hφτ : CofSat τ φ
    · have hTubeEq :
          ((Tm.pushoutRec M.dshift fl.dshift fr.dshift (fg.dsubst DSub.wk1) t).dsubst (DSub.lift τ)).dsubst1 (r'.subst τ) =
          .pushoutRec (M.dsubst τ) (fl.dsubst τ) (fr.dsubst τ) (fg.dsubst (DSub.lift τ))
            ((t.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ)) := by
        have hSub1 : DSub.comp (DSub.single (r'.subst τ)) (DSub.comp (DSub.lift τ) DSub.shift) = τ := by
          rw [DSub.shift_lift, DSub.comp_assoc, DSub.single_shift, DSub.id_comp]
        have hSub2 : DSub.comp (DSub.lift (DSub.single (r'.subst τ))) (DSub.comp (DSub.lift (DSub.lift τ)) DSub.wk1) = DSub.lift τ := by
          rw [dsub_lift_lift_wk1_eq_p, DSub.lift_comp, DSub.comp_assoc, DSub.single_shift, DSub.id_comp]
        simp only [Tm.dsubst1, Tm.dsubst, Ty.dshift, Tm.dshift, Ty.dsubst_comp, Tm.dsubst_comp,
          hSub1, hSub2]
      refine ⟨((Tm.pushoutRec M.dshift fl.dshift fr.dshift (fg.dsubst DSub.wk1) t).dsubst (DSub.lift τ)).dsubst1 (r'.subst τ), ?_, ?_⟩
      · rw [hTubeEq]
        exact steps_pushoutRec (Steps.single (.fhcom_pushout_face _ _ _ _ _ _ _ _ _ _ hrrτ ((cofEvalId_dsubst_iff τ φ).mpr hφτ)))
      · have hTubeR' : RM_line.rel (DSub.comp τ (DSub.single r'))
            (((Tm.pushoutRec M.dshift fl.dshift fr.dshift (fg.dsubst DSub.wk1) t).dsubst (DSub.lift τ)).dsubst1 (r'.subst τ))
            (((Tm.pushoutRec M.dshift fl.dshift fr.dshift (fg.dsubst DSub.wk1) t).dsubst (DSub.lift τ)).dsubst1 (r'.subst τ)) := by
          have h0 := hRv.res (DSub.single (r'.subst τ)) (hTube τ hφτ)
          simpa only [Tm.dsubst1, dsub_single_comp_lift] using h0
        have hComFace := com_face_eq hRv
          (A := (M.dshift.tsubst1 (fhcomFill (.pushout A0 B0 C0 f0 g0) r φ t a)).dsubst (DSub.lift τ))
          (r := r.subst τ) (r' := r'.subst τ) (φ := φ.dsubst τ)
          (t := (Tm.pushoutRec M.dshift fl.dshift fr.dshift (fg.dsubst DSub.wk1) t).dsubst (DSub.lift τ))
          (b := (Tm.pushoutRec M fl fr fg a).dsubst τ)
          (ψ := DSub.comp τ (DSub.single r'))
          ((cofSat_dsubst DSub.id τ φ).mpr (by rwa [DSub.id_comp]))
          hTubeR'
          (fun {p} ρ hrrρ => by
            have hsatρ := cofSat_mono ρ τ φ hφτ
            have h0 := hCompat (DSub.comp ρ τ) hsatρ
            have hSub : DSub.comp ρ (DSub.comp τ (DSub.single r')) =
                DSub.comp (DSub.comp ρ τ) (DSub.single r) := by
              rw [DSub.comp_assoc]
              exact (dsub_comp_single_eq_p (DSub.comp ρ τ) (by simpa only [Dim.subst_comp] using hrrρ)).symm
            have hR : (((Tm.pushoutRec M.dshift fl.dshift fr.dshift (fg.dsubst DSub.wk1) t).dsubst (DSub.lift τ)).dsubst1 (r'.subst τ)).dsubst ρ =
                (((Tm.pushoutRec M.dshift fl.dshift fr.dshift (fg.dsubst DSub.wk1) t).dsubst1 r).dsubst (DSub.comp ρ τ)) := by
              rw [Tm.dsubst1_dsubst, ← hrrρ, Tm.dsubst_comp, DSub.lift_comp, Dim.subst_comp, ← Tm.dsubst1_dsubst]
            rw [hSub, Tm.dsubst_comp, hR]
            exact hRv.sym h0)
        simpa only [pushoutRecFhcomReduct_dsubst, pushoutRecFhcomReduct, Tm.dsubst, Ty.dsubst,
          Ty.tsubst1_dsubst, Ty.dshift_dsubst, fhcomFill_dsubst, Tm.dshift_dsubst,
          dsub_lift_lift_wk1] using hRv.sym hComFace
    · refine ⟨(pushoutRecFhcomReduct A0 B0 C0 f0 g0 M fl fr fg r r' φ t a).dsubst τ, ?_,
        hRv.res τ (hRv.refl_left hRed)⟩
      rw [pushoutRecFhcomReduct_dsubst]
      exact Steps.single (.pushoutRec_fhcom _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrrτ ((cofEvalId_dsubst_false_iff τ φ).mpr hφτ))

/-! ## 4. Main `PushoutRel` Induction Theorem (`pushoutRec_ind_ok`) -/

private theorem arrow_shift_right {S : Sig} {dP k m : Nat} {RC RA : CubPer dP}
    {ψ : DSub k dP} {f1 f2 : Tm k 0} {f0 : Tm dP 0}
    (hAv : PerValid S RA) (hCv : PerValid S RC)
    (hf12 : (ArrowPer (RC.res ψ) (RA.res ψ)).rel DSub.id f1 f2)
    (hf10 : (ArrowPer RC RA).rel ψ f1 (f0.dsubst ψ))
    (τ : DSub m k) {a1 a2 : Tm m 0} (ha : RC.rel (DSub.comp τ ψ) a1 a2) :
    RA.rel (DSub.comp τ ψ) (.app (f2.dsubst τ) a1) (.app ((f0.dsubst ψ).dsubst τ) a2) := by
  have h1 : RA.rel (DSub.comp τ ψ) (.app (f1.dsubst τ) a1) (.app (f2.dsubst τ) a1) := by
    simpa only [CubPer.res_rel, DSub.comp_id] using
      hf12 τ a1 a1 (by simpa only [CubPer.res_rel, DSub.comp_id] using hCv.refl_left ha)
  exact hAv.trans (hAv.sym h1) (hf10 τ a1 a2 ha)

private theorem arrow_res_eval {dP d n k p m : Nat} {RC RA : CubPer dP}
    {ψ : DSub k dP} {ρ : DSub k d} {σ : TSub k 0 n} {f : Tm d n} {f0 : Tm dP 0}
    (τ : DSub p k)
    (hf : (ArrowPer RC RA).rel ψ ((f.dsubst ρ).tsubst σ) (f0.dsubst ψ))
    (q : DSub m p) {a1 a2 : Tm m 0} (ha : RC.rel (DSub.comp q (DSub.comp τ ψ)) a1 a2) :
    RA.rel (DSub.comp q (DSub.comp τ ψ))
      (.app (((f.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ)).dsubst q) a1)
      (.app ((f0.dsubst (DSub.comp τ ψ)).dsubst q) a2) := by
  simpa only [Tm.tsubst_dsubst_comm, Tm.dsubst_comp, tsub_dsubst_comp_p, DSub.comp_assoc] using
    hf (DSub.comp q τ) a1 a2 (by simpa only [DSub.comp_assoc] using ha)

set_option maxHeartbeats 1600000 in
private theorem pushoutRec_ind_ok {S : Sig} {dP lA lB lC m : Nat}
    {RA RB RC : CubPer dP} {f0 g0 : Tm dP 0} {ψ : DSub m dP} {u1 u2 : Tm m 0}
    (hAv : PerValid S RA) (hBv : PerValid S RB) (hCv : PerValid S RC)
    (hu : PushoutRel S RA RB RC f0 g0 ψ u1 u2) :
    ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B C : Ty d n} {f g : Tm d n}
      {M1 M2 : Ty d (n + 1)} {fl1 fl2 fr1 fr2 : Tm d (n + 1)} {fg1 fg2 : Tm (d + 1) (n + 1)},
      TyOk S Φ Γ A → TyOk S Φ Γ B → TyOk S Φ Γ C →
      TermOk S Φ Γ f (.pi C A.tshift) → TermOk S Φ Γ g (.pi C B.tshift) →
      TyEqOk S Φ (.snoc Γ (.pushout A B C f g)) M1 M2 →
      TmEqOk S Φ (.snoc Γ A) fl1 fl2 (M1.tsubst TSub.inlPSub) →
      TmEqOk S Φ (.snoc Γ B) fr1 fr2 (M1.tsubst TSub.inrPSub) →
      TmEqOk S Φ.dshift (.snoc Γ.dshift C.dshift) fg1 fg2 (M1.dshift.tsubst (TSub.gluePSub f g)) →
      TmEqOk S Φ (.snoc Γ C) (fg1.dsubst1 .zero) (fl1.tsubst (TSub.appVarSub f))
        ((M1.tsubst TSub.inlPSub).tsubst (TSub.appVarSub f)) →
      TmEqOk S Φ (.snoc Γ C) (fg1.dsubst1 .one) (fr1.tsubst (TSub.appVarSub g))
        ((M1.tsubst TSub.inrPSub).tsubst (TSub.appVarSub g)) →
      ∀ (ρ : DSub m d) (σ1 σ2 : TSub m 0 n),
        FaceSat ρ Φ → CtxRel S Γ ρ σ1 σ2 →
        SemTyAt S lA ((A.dsubst ρ).tsubst σ1) ((A.dsubst ρ).tsubst σ2) (RA.res ψ) →
        SemTyAt S lB ((B.dsubst ρ).tsubst σ1) ((B.dsubst ρ).tsubst σ2) (RB.res ψ) →
        SemTyAt S lC ((C.dsubst ρ).tsubst σ1) ((C.dsubst ρ).tsubst σ2) (RC.res ψ) →
        (ArrowPer RC RA).rel ψ ((f.dsubst ρ).tsubst σ1) (f0.dsubst ψ) →
        (ArrowPer RC RB).rel ψ ((g.dsubst ρ).tsubst σ1) (g0.dsubst ψ) →
        ∀ {lR : Nat} {R : CubPer m},
          SemTyAt S lR (((M1.dsubst ρ).tsubst (TSub.lift σ1)).tsubst1 u1)
                       (((M2.dsubst ρ).tsubst (TSub.lift σ2)).tsubst1 u2) R →
          R.rel DSub.id
            (.pushoutRec ((M1.dsubst ρ).tsubst (TSub.lift σ1))
              ((fl1.dsubst ρ).tsubst (TSub.lift σ1))
              ((fr1.dsubst ρ).tsubst (TSub.lift σ1))
              ((fg1.dsubst (DSub.lift ρ)).tsubst (TSub.lift (TSub.dshift σ1))) u1)
            (.pushoutRec ((M2.dsubst ρ).tsubst (TSub.lift σ2))
              ((fl2.dsubst ρ).tsubst (TSub.lift σ2))
              ((fr2.dsubst ρ).tsubst (TSub.lift σ2))
              ((fg2.dsubst (DSub.lift ρ)).tsubst (TSub.lift (TSub.dshift σ2))) u2) := by
  intro d n Φ Γ A B C f g M1 M2 fl1 fl2 fr1 fr2 fg1 fg2
    hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1
  refine PushoutRel.ind
    (fun {k} ψ u1 u2 =>
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B C : Ty d n} {f g : Tm d n}
        {M1 M2 : Ty d (n + 1)} {fl1 fl2 fr1 fr2 : Tm d (n + 1)} {fg1 fg2 : Tm (d + 1) (n + 1)},
        TyOk S Φ Γ A → TyOk S Φ Γ B → TyOk S Φ Γ C →
        TermOk S Φ Γ f (.pi C A.tshift) → TermOk S Φ Γ g (.pi C B.tshift) →
        TyEqOk S Φ (.snoc Γ (.pushout A B C f g)) M1 M2 →
        TmEqOk S Φ (.snoc Γ A) fl1 fl2 (M1.tsubst TSub.inlPSub) →
        TmEqOk S Φ (.snoc Γ B) fr1 fr2 (M1.tsubst TSub.inrPSub) →
        TmEqOk S Φ.dshift (.snoc Γ.dshift C.dshift) fg1 fg2 (M1.dshift.tsubst (TSub.gluePSub f g)) →
        TmEqOk S Φ (.snoc Γ C) (fg1.dsubst1 .zero) (fl1.tsubst (TSub.appVarSub f))
          ((M1.tsubst TSub.inlPSub).tsubst (TSub.appVarSub f)) →
        TmEqOk S Φ (.snoc Γ C) (fg1.dsubst1 .one) (fr1.tsubst (TSub.appVarSub g))
          ((M1.tsubst TSub.inrPSub).tsubst (TSub.appVarSub g)) →
        ∀ (ρ : DSub k d) (σ1 σ2 : TSub k 0 n),
          FaceSat ρ Φ → CtxRel S Γ ρ σ1 σ2 →
          SemTyAt S lA ((A.dsubst ρ).tsubst σ1) ((A.dsubst ρ).tsubst σ2) (RA.res ψ) →
          SemTyAt S lB ((B.dsubst ρ).tsubst σ1) ((B.dsubst ρ).tsubst σ2) (RB.res ψ) →
          SemTyAt S lC ((C.dsubst ρ).tsubst σ1) ((C.dsubst ρ).tsubst σ2) (RC.res ψ) →
          (ArrowPer RC RA).rel ψ ((f.dsubst ρ).tsubst σ1) (f0.dsubst ψ) →
          (ArrowPer RC RB).rel ψ ((g.dsubst ρ).tsubst σ1) (g0.dsubst ψ) →
          ∀ {lR : Nat} {R : CubPer k},
            SemTyAt S lR (((M1.dsubst ρ).tsubst (TSub.lift σ1)).tsubst1 u1)
                         (((M2.dsubst ρ).tsubst (TSub.lift σ2)).tsubst1 u2) R →
            R.rel DSub.id
              (.pushoutRec ((M1.dsubst ρ).tsubst (TSub.lift σ1))
                ((fl1.dsubst ρ).tsubst (TSub.lift σ1))
                ((fr1.dsubst ρ).tsubst (TSub.lift σ1))
                ((fg1.dsubst (DSub.lift ρ)).tsubst (TSub.lift (TSub.dshift σ1))) u1)
              (.pushoutRec ((M2.dsubst ρ).tsubst (TSub.lift σ2))
                ((fl2.dsubst ρ).tsubst (TSub.lift σ2))
                ((fr2.dsubst ρ).tsubst (TSub.lift σ2))
                ((fg2.dsubst (DSub.lift ρ)).tsubst (TSub.lift (TSub.dshift σ2))) u2))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hu hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1
  · -- inlP
    intro k ψ a1 a2 ha d n Φ Γ A B C f g M1 M2 fl1 fl2 fr1 fr2 fg1 fg2
      _ _ _ hf hg hM hfl _ _ _ _ ρ σ1 σ2 hΦ hΓ hRA hRB hRC hf10 hg10 lR R hR
    have hf12 : (ArrowPer (RC.res ψ) (RA.res ψ)).rel DSub.id
        ((f.dsubst ρ).tsubst σ1) ((f.dsubst ρ).tsubst σ2) := fun {_} τ _ _ ha =>
      arrow_eval_p hΦ hΓ (semTyAt_mono (Nat.le_max_right lA lC) hRC)
        (semTyAt_mono (Nat.le_max_left lA lC) hRA) hf τ ha
    have hg12 : (ArrowPer (RC.res ψ) (RB.res ψ)).rel DSub.id
        ((g.dsubst ρ).tsubst σ1) ((g.dsubst ρ).tsubst σ2) := fun {_} τ _ _ ha =>
      arrow_eval_p hΦ hΓ (semTyAt_mono (Nat.le_max_right lB lC) hRC)
        (semTyAt_mono (Nat.le_max_left lB lC) hRB) hg τ ha
    have hRP := semTyAt_pushout_at_res hRA hRB hRC hf12 hg12 hf10 hg10
    obtain ⟨lM, hM1⟩ := tyEqOk_refl_left hM
    have hInl : ((PushoutPer S RA RB RC f0 g0).res ψ).rel DSub.id (.inlP a1) (.inlP a2) := by
      rw [CubPer.res_rel, DSub.id_comp]; exact .inlP ha
    obtain ⟨R1, hR1⟩ := hM1 hΦ (ctxRel_snoc_ext hΓ hRP hInl)
    rw [ty_tsubst_cons, ty_tsubst_cons] at hR1
    have hEq : R1 = R := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lM lR) hR1)
      (semTyAt_mono (Nat.le_max_right lM lR) hR)
    subst R1
    have hR1' : SemTyAt S lM
        (((M1.tsubst TSub.inlPSub).dsubst ρ).tsubst (tsubCons a1 σ1))
        (((M1.tsubst TSub.inlPSub).dsubst ρ).tsubst (tsubCons a2 σ2)) R := by
      rw [ty_eval_inlPSub, ty_eval_inlPSub]; exact hR1
    have hΓa := ctxRel_snoc_ext hΓ hRA (by simpa only [CubPer.res_rel, DSub.id_comp] using ha)
    have hfl12 := hfl hΦ hΓa hR1'
    rw [tm_tsubst_cons, tm_tsubst_cons] at hfl12
    refine (semTyAt_valid hR).coh_exp_step_both hfl12 ?_ ?_
    · intro p τ
      simp only [Tm.dsubst, Tm.tsubst1_dsubst]
      exact Steps.single (.pushoutRec_inlP _ _ _ _ _)
    · intro p τ
      simp only [Tm.dsubst, Tm.tsubst1_dsubst]
      exact Steps.single (.pushoutRec_inlP _ _ _ _ _)
  · -- inrP
    intro k ψ b1 b2 hb d n Φ Γ A B C f g M1 M2 fl1 fl2 fr1 fr2 fg1 fg2
      _ _ _ hf hg hM _ hfr _ _ _ ρ σ1 σ2 hΦ hΓ hRA hRB hRC hf10 hg10 lR R hR
    have hf12 : (ArrowPer (RC.res ψ) (RA.res ψ)).rel DSub.id
        ((f.dsubst ρ).tsubst σ1) ((f.dsubst ρ).tsubst σ2) := fun {_} τ _ _ ha =>
      arrow_eval_p hΦ hΓ (semTyAt_mono (Nat.le_max_right lA lC) hRC)
        (semTyAt_mono (Nat.le_max_left lA lC) hRA) hf τ ha
    have hg12 : (ArrowPer (RC.res ψ) (RB.res ψ)).rel DSub.id
        ((g.dsubst ρ).tsubst σ1) ((g.dsubst ρ).tsubst σ2) := fun {_} τ _ _ ha =>
      arrow_eval_p hΦ hΓ (semTyAt_mono (Nat.le_max_right lB lC) hRC)
        (semTyAt_mono (Nat.le_max_left lB lC) hRB) hg τ ha
    have hRP := semTyAt_pushout_at_res hRA hRB hRC hf12 hg12 hf10 hg10
    obtain ⟨lM, hM1⟩ := tyEqOk_refl_left hM
    have hInr : ((PushoutPer S RA RB RC f0 g0).res ψ).rel DSub.id (.inrP b1) (.inrP b2) := by
      rw [CubPer.res_rel, DSub.id_comp]; exact .inrP hb
    obtain ⟨R1, hR1⟩ := hM1 hΦ (ctxRel_snoc_ext hΓ hRP hInr)
    rw [ty_tsubst_cons, ty_tsubst_cons] at hR1
    have hEq : R1 = R := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lM lR) hR1)
      (semTyAt_mono (Nat.le_max_right lM lR) hR)
    subst R1
    have hR1' : SemTyAt S lM
        (((M1.tsubst TSub.inrPSub).dsubst ρ).tsubst (tsubCons b1 σ1))
        (((M1.tsubst TSub.inrPSub).dsubst ρ).tsubst (tsubCons b2 σ2)) R := by
      rw [ty_eval_inrPSub, ty_eval_inrPSub]; exact hR1
    have hΓb := ctxRel_snoc_ext hΓ hRB (by simpa only [CubPer.res_rel, DSub.id_comp] using hb)
    have hfr12 := hfr hΦ hΓb hR1'
    rw [tm_tsubst_cons, tm_tsubst_cons] at hfr12
    refine (semTyAt_valid hR).coh_exp_step_both hfr12 ?_ ?_
    · intro p τ
      simp only [Tm.dsubst, Tm.tsubst1_dsubst]
      exact Steps.single (.pushoutRec_inrP _ _ _ _ _)
    · intro p τ
      simp only [Tm.dsubst, Tm.tsubst1_dsubst]
      exact Steps.single (.pushoutRec_inrP _ _ _ _ _)
  · -- glueP
    intro k ψ f1 f2 g1 g2 c1 c2 i hf1 hf2 hg1 hg2 hc d n Φ Γ A B C f g M1 M2 fl1 fl2 fr1 fr2 fg1 fg2
      hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1 ρ σ1 σ2 hΦ hΓ hRA hRB hRC hf10 hg10 lR R hR
    have hRv := semTyAt_valid hR
    obtain ⟨hfg0_2, hfg1_2⟩ := tmEqOk_pushoutRec_boundary_right hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1
    have hf12 : (ArrowPer (RC.res ψ) (RA.res ψ)).rel DSub.id
        ((f.dsubst ρ).tsubst σ1) ((f.dsubst ρ).tsubst σ2) := fun {_} τ _ _ ha =>
      arrow_eval_p hΦ hΓ (semTyAt_mono (Nat.le_max_right lA lC) hRC)
        (semTyAt_mono (Nat.le_max_left lA lC) hRA) hf τ ha
    have hg12 : (ArrowPer (RC.res ψ) (RB.res ψ)).rel DSub.id
        ((g.dsubst ρ).tsubst σ1) ((g.dsubst ρ).tsubst σ2) := fun {_} τ _ _ ha =>
      arrow_eval_p hΦ hΓ (semTyAt_mono (Nat.le_max_right lB lC) hRC)
        (semTyAt_mono (Nat.le_max_left lB lC) hRB) hg τ ha
    have hf20 : (ArrowPer RC RA).rel ψ ((f.dsubst ρ).tsubst σ2) (f0.dsubst ψ) :=
      fun {_} q _ _ ha => arrow_shift_right hAv hCv hf12 hf10 q ha
    have hg20 : (ArrowPer RC RB).rel ψ ((g.dsubst ρ).tsubst σ2) (g0.dsubst ψ) :=
      fun {_} q _ _ ha => arrow_shift_right hBv hCv hg12 hg10 q ha
    have hRP := semTyAt_pushout_at_res hRA hRB hRC hf12 hg12 hf10 hg10
    have hΦm : FaceSat (dsubExt ρ (.var i)) Φ.dshift := by
      rw [faceSat_dshift_iff, dsubExt_comp_shift]; exact hΦ
    have hΓm : CtxRel S (.snoc Γ.dshift C.dshift) (dsubExt ρ (.var i)) (tsubCons c1 σ1) (tsubCons c2 σ2) :=
      ctxRel_snoc_ext (by rw [ctxRel_dshift_iff, dsubExt_comp_shift]; exact hΓ)
        (by simpa only [Ty.dshift, Ty.dsubst_comp, dsubExt_comp_shift] using hRC)
        (by simpa only [CubPer.res_rel, DSub.id_comp] using hc)
    obtain ⟨lM1, hM1⟩ := tyEqOk_refl_left hM
    obtain ⟨lM2, hM2⟩ := tyEqOk_refl_right hM
    have hGlue_f1 : ((PushoutPer S RA RB RC f0 g0).res ψ).rel DSub.id
        (.glueP f1 g1 c1 (.var i)) (.glueP ((f.dsubst ρ).tsubst σ1) ((g.dsubst ρ).tsubst σ1) c1 (.var i)) := by
      rw [CubPer.res_rel, DSub.id_comp]
      exact .glueP i hf1 hf10 hg1 hg10 (hCv.refl_left hc)
    have hGlue_f : ((PushoutPer S RA RB RC f0 g0).res ψ).rel DSub.id
        (.glueP ((f.dsubst ρ).tsubst σ1) ((g.dsubst ρ).tsubst σ1) c1 (.var i))
        (.glueP ((f.dsubst ρ).tsubst σ2) ((g.dsubst ρ).tsubst σ2) c2 (.var i)) := by
      rw [CubPer.res_rel, DSub.id_comp]
      exact .glueP i hf10 hf20 hg10 hg20 hc
    obtain ⟨R1a, hR1a⟩ := hM1 hΦ (ctxRel_snoc_ext (ctxRel_refl_left hΓ) (semTyAt_refl_left hRP) hGlue_f1)
    rw [ty_tsubst_cons, ty_tsubst_cons] at hR1a
    have hEq1a : R1a = R := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lM1 lR) hR1a)
      (semTyAt_mono (Nat.le_max_right lM1 lR) hR)
    subst R1a
    obtain ⟨R1, hR1⟩ := hM1 hΦ (ctxRel_snoc_ext hΓ hRP hGlue_f)
    rw [ty_tsubst_cons, ty_tsubst_cons] at hR1
    have hEq1 : R1 = R := semTyAt_unique_left hR1 (semTyAt_refl_right hR1a)
    subst R1
    have hRm : SemTyAt S lM1
        (((M1.dshift.tsubst (TSub.gluePSub f g)).dsubst (dsubExt ρ (.var i))).tsubst (tsubCons c1 σ1))
        (((M1.dshift.tsubst (TSub.gluePSub f g)).dsubst (dsubExt ρ (.var i))).tsubst (tsubCons c2 σ2)) R := by
      rw [ty_eval_gluePSub, ty_eval_gluePSub, dsubExt_comp_shift, dsubExt_zero]
      exact hR1
    have hfg12 := hfg hΦm hΓm hRm
    rw [tm_eval_fg_dsubst1_tsubst1, tm_eval_fg_dsubst1_tsubst1] at hfg12
    refine hRv.coh_exp hfg12 fun {p} τ => ?_
    have hΦτ := faceSat_mono τ hΦ
    have hΓτ := ctxRel_res τ hΓ
    have hRAτ : SemTyAt S lA ((A.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1))
        ((A.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2)) (RA.res (DSub.comp τ ψ)) := by
      simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst τ hRA
    have hRBτ : SemTyAt S lB ((B.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1))
        ((B.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2)) (RB.res (DSub.comp τ ψ)) := by
      simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst τ hRB
    have hRCτ : SemTyAt S lC ((C.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1))
        ((C.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2)) (RC.res (DSub.comp τ ψ)) := by
      simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst τ hRC
    have hRPτ : SemTyAt S (max lA (max lB lC))
        (((Ty.pushout A B C f g).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1))
        (((Ty.pushout A B C f g).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2))
        ((PushoutPer S RA RB RC f0 g0).res (DSub.comp τ ψ)) := by
      simpa only [Ty.dsubst, Ty.tsubst, Ty.tsubst_dsubst_comm, Tm.tsubst_dsubst_comm,
        Ty.dsubst_comp, Tm.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst τ hRP
    have hRτ : SemTyAt S lR
        (((M1.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ1))).tsubst1
          (.glueP (f1.dsubst τ) (g1.dsubst τ) (c1.dsubst τ) (τ i)))
        (((M2.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ2))).tsubst1
          (.glueP (f2.dsubst τ) (g2.dsubst τ) (c2.dsubst τ) (τ i)))
        (R.res τ) := by
      have h0 := semTyAt_dsubst τ hR
      rw [Ty.tsubst1_dsubst, Ty.tsubst1_dsubst] at h0
      simpa only [Tm.dsubst, Dim.subst, Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift] using h0
    cases hτi : τ i with
    | var j =>
      have hStep1 : Steps S
          ((Tm.pushoutRec ((M1.dsubst ρ).tsubst (TSub.lift σ1)) ((fl1.dsubst ρ).tsubst (TSub.lift σ1))
            ((fr1.dsubst ρ).tsubst (TSub.lift σ1))
            ((fg1.dsubst (DSub.lift ρ)).tsubst (TSub.lift (TSub.dshift σ1)))
            (.glueP f1 g1 c1 (.var i))).dsubst τ)
          (((((fg1.dsubst (DSub.lift ρ)).tsubst (TSub.lift (TSub.dshift σ1))).dsubst1 (.var i)).tsubst1 c1).dsubst τ) := by
        simp only [Tm.dsubst, Dim.subst, hτi, Tm.tsubst1_dsubst, Tm.dsubst1_dsubst]
        exact Steps.single (.pushoutRec_glueP _ _ _ _ _ _ _ j)
      have hStep2 : Steps S
          ((Tm.pushoutRec ((M2.dsubst ρ).tsubst (TSub.lift σ2)) ((fl2.dsubst ρ).tsubst (TSub.lift σ2))
            ((fr2.dsubst ρ).tsubst (TSub.lift σ2))
            ((fg2.dsubst (DSub.lift ρ)).tsubst (TSub.lift (TSub.dshift σ2)))
            (.glueP f2 g2 c2 (.var i))).dsubst τ)
          (((((fg2.dsubst (DSub.lift ρ)).tsubst (TSub.lift (TSub.dshift σ2))).dsubst1 (.var i)).tsubst1 c2).dsubst τ) := by
        simp only [Tm.dsubst, Dim.subst, hτi, Tm.tsubst1_dsubst, Tm.dsubst1_dsubst]
        exact Steps.single (.pushoutRec_glueP _ _ _ _ _ _ _ j)
      exact ⟨_, _, hStep1, hStep2, hRv.res τ (hRv.refl_left hfg12), hRv.res τ (hRv.refl_right hfg12)⟩
    | zero =>
      rw [hτi] at hRτ
      have hApp1_eq : RA.rel (DSub.comp τ ψ)
          (.app (f1.dsubst τ) (c1.dsubst τ))
          (.app ((f.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1)) (c1.dsubst τ)) := by
        have hc1 := hCv.res τ (hCv.refl_left hc)
        have h1 := hf1 τ (c1.dsubst τ) (c1.dsubst τ) hc1
        have h2 := hf10 τ (c1.dsubst τ) (c1.dsubst τ) hc1
        rw [Tm.tsubst_dsubst_comm, Tm.dsubst_comp] at h2
        exact hAv.trans h1 (hAv.sym h2)
      have hApp2_eq : RA.rel (DSub.comp τ ψ)
          (.app (f2.dsubst τ) (c2.dsubst τ))
          (.app ((f.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2)) (c2.dsubst τ)) := by
        have hc2 := hCv.res τ (hCv.refl_right hc)
        have h1 := hf2 τ (c2.dsubst τ) (c2.dsubst τ) hc2
        have h2 := hf20 τ (c2.dsubst τ) (c2.dsubst τ) hc2
        rw [Tm.tsubst_dsubst_comm, Tm.dsubst_comp] at h2
        exact hAv.trans h1 (hAv.sym h2)
      have hG0_1 : ((PushoutPer S RA RB RC f0 g0).res (DSub.comp τ ψ)).rel DSub.id
          (.glueP (f1.dsubst τ) (g1.dsubst τ) (c1.dsubst τ) .zero)
          (.inlP (.app (f1.dsubst τ) (c1.dsubst τ))) := by
        rw [CubPer.res_rel, DSub.id_comp]; exact glueP_zero_eq hAv (hAv.refl_left hApp1_eq)
      have hG0_1' : ((PushoutPer S RA RB RC f0 g0).res (DSub.comp τ ψ)).rel DSub.id
          (.inlP (.app (f1.dsubst τ) (c1.dsubst τ)))
          (.inlP (.app ((f.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1)) (c1.dsubst τ))) := by
        rw [CubPer.res_rel, DSub.id_comp]; exact .inlP hApp1_eq
      have hG0_2 : ((PushoutPer S RA RB RC f0 g0).res (DSub.comp τ ψ)).rel DSub.id
          (.glueP (f2.dsubst τ) (g2.dsubst τ) (c2.dsubst τ) .zero)
          (.inlP (.app (f2.dsubst τ) (c2.dsubst τ))) := by
        rw [CubPer.res_rel, DSub.id_comp]; exact glueP_zero_eq hAv (hAv.refl_left hApp2_eq)
      have hG0_2' : ((PushoutPer S RA RB RC f0 g0).res (DSub.comp τ ψ)).rel DSub.id
          (.inlP (.app (f2.dsubst τ) (c2.dsubst τ)))
          (.inlP (.app ((f.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2)) (c2.dsubst τ))) := by
        rw [CubPer.res_rel, DSub.id_comp]; exact .inlP hApp2_eq
      obtain ⟨Rn1, hRn1⟩ := hM1 hΦτ (ctxRel_snoc_ext (ctxRel_refl_left hΓτ) (semTyAt_refl_left hRPτ) hG0_1)
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRn1
      have hEqN1 : Rn1 = R.res τ := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lM1 lR) hRn1)
        (semTyAt_mono (Nat.le_max_right lM1 lR) (semTyAt_refl_left hRτ))
      subst hEqN1
      obtain ⟨Rn1', hRn1'⟩ := hM1 hΦτ (ctxRel_snoc_ext (ctxRel_refl_left hΓτ) (semTyAt_refl_left hRPτ) hG0_1')
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRn1'
      have hEqN1' : Rn1' = R.res τ := semTyAt_unique_left hRn1' (semTyAt_refl_right hRn1)
      subst hEqN1'
      obtain ⟨Rn2, hRn2⟩ := hM2 hΦτ (ctxRel_snoc_ext (ctxRel_refl_right hΓτ) (semTyAt_refl_right hRPτ) hG0_2)
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRn2
      have hEqN2 : Rn2 = R.res τ := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lM2 lR) hRn2)
        (semTyAt_mono (Nat.le_max_right lM2 lR) (semTyAt_refl_right hRτ))
      subst hEqN2
      obtain ⟨Rn2', hRn2'⟩ := hM2 hΦτ (ctxRel_snoc_ext (ctxRel_refl_right hΓτ) (semTyAt_refl_right hRPτ) hG0_2')
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRn2'
      have hEqN2' : Rn2' = R.res τ := semTyAt_unique_left hRn2' (semTyAt_refl_right hRn2)
      subst hEqN2'
      have hLeft : R.rel τ
          ((((fl1.dsubst ρ).tsubst (TSub.lift σ1)).dsubst τ).tsubst1 (.app (f1.dsubst τ) (c1.dsubst τ)))
          (((((fg1.dsubst (DSub.lift ρ)).tsubst (TSub.lift (TSub.dshift σ1))).dsubst1 (.var i)).tsubst1 c1).dsubst τ) := by
        have hfl_cong : R.rel τ
            ((((fl1.dsubst ρ).tsubst (TSub.lift σ1)).dsubst τ).tsubst1 (.app (f1.dsubst τ) (c1.dsubst τ)))
            ((((fl1.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ1))).tsubst1
              (.app ((f.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1)) (c1.dsubst τ)))) := by
          have hΓa1 := ctxRel_snoc_ext (ctxRel_refl_left hΓτ) (semTyAt_refl_left hRAτ)
            (by simpa only [CubPer.res_rel, DSub.id_comp] using hApp1_eq)
          have hTy1 : SemTyAt S lM1
              (((M1.tsubst TSub.inlPSub).dsubst (DSub.comp τ ρ)).tsubst
                (tsubCons (.app (f1.dsubst τ) (c1.dsubst τ)) (TSub.dsubst τ σ1)))
              (((M1.tsubst TSub.inlPSub).dsubst (DSub.comp τ ρ)).tsubst
                (tsubCons (.app ((f.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1)) (c1.dsubst τ)) (TSub.dsubst τ σ1)))
              (R.res τ) := by
            rw [ty_eval_inlPSub, ty_eval_inlPSub]; exact hRn1'
          have h0 := (tmEqOk_refl_left hfl) hΦτ hΓa1 hTy1
          rw [tm_tsubst_cons, tm_tsubst_cons, CubPer.res_rel_id] at h0
          simpa only [Tm.tsubst_dsubst_comm, Tm.dsubst_comp, TSub.dsubst_lift] using h0
        have hfg0_eq : R.rel τ
            ((((fg1.dsubst (DSub.lift ρ)).tsubst (TSub.lift (TSub.dshift σ1))).dsubst1 (.var i)).tsubst1 c1 |>.dsubst τ)
            (((fl1.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ1))).tsubst1
              (.app ((f.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1)) (c1.dsubst τ))) := by
          have hΓc1 := ctxRel_snoc_ext (ctxRel_refl_left hΓτ) (semTyAt_refl_left hRCτ)
            (by simpa only [CubPer.res_rel, DSub.id_comp] using hCv.res τ (hCv.refl_left hc))
          have hTy1 : SemTyAt S lM1
              ((((M1.tsubst TSub.inlPSub).tsubst (TSub.appVarSub f)).dsubst (DSub.comp τ ρ)).tsubst
                (tsubCons (c1.dsubst τ) (TSub.dsubst τ σ1)))
              ((((M1.tsubst TSub.inlPSub).tsubst (TSub.appVarSub f)).dsubst (DSub.comp τ ρ)).tsubst
                (tsubCons (c1.dsubst τ) (TSub.dsubst τ σ1)))
              (R.res τ) := by
            rw [ty_eval_appVarSub, ty_eval_inlPSub]; exact semTyAt_refl_right hRn1'
          have h0 := hfg0 hΦτ hΓc1 hTy1
          rw [tm_eval_fg_dsubst1_const, tm_eval_appVarSub, Dim.subst_zero, CubPer.res_rel_id] at h0
          have hL0 : (((fg1.dsubst (DSub.lift (DSub.comp τ ρ))).tsubst
              (TSub.lift (TSub.dshift (TSub.dsubst τ σ1)))).dsubst1 .zero).tsubst1 (c1.dsubst τ) =
              ((((fg1.dsubst (DSub.lift ρ)).tsubst (TSub.lift (TSub.dshift σ1))).dsubst1 (.var i)).tsubst1 c1).dsubst τ := by
            rw [Tm.tsubst1_dsubst, Tm.dsubst1_dsubst, Tm.tsubst_dsubst_comm, Tm.dsubst_comp,
              DSub.lift_comp, tsub_dsubst_lift_dshift_lift_p, Dim.subst_var, hτi]
          rwa [hL0] at h0
        exact hRv.trans hfl_cong (hRv.sym hfg0_eq)
      have hRight : R.rel τ
          ((((fl2.dsubst ρ).tsubst (TSub.lift σ2)).dsubst τ).tsubst1 (.app (f2.dsubst τ) (c2.dsubst τ)))
          (((((fg2.dsubst (DSub.lift ρ)).tsubst (TSub.lift (TSub.dshift σ2))).dsubst1 (.var i)).tsubst1 c2).dsubst τ) := by
        have hfl_cong : R.rel τ
            ((((fl2.dsubst ρ).tsubst (TSub.lift σ2)).dsubst τ).tsubst1 (.app (f2.dsubst τ) (c2.dsubst τ)))
            ((((fl2.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ2))).tsubst1
              (.app ((f.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2)) (c2.dsubst τ)))) := by
          have hΓa2 := ctxRel_snoc_ext (ctxRel_refl_right hΓτ) (semTyAt_refl_right hRAτ)
            (by simpa only [CubPer.res_rel, DSub.id_comp] using hApp2_eq)
          have hTy2 : SemTyAt S lM2
              (((M2.tsubst TSub.inlPSub).dsubst (DSub.comp τ ρ)).tsubst
                (tsubCons (.app (f2.dsubst τ) (c2.dsubst τ)) (TSub.dsubst τ σ2)))
              (((M2.tsubst TSub.inlPSub).dsubst (DSub.comp τ ρ)).tsubst
                (tsubCons (.app ((f.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2)) (c2.dsubst τ)) (TSub.dsubst τ σ2)))
              (R.res τ) := by
            rw [ty_eval_inlPSub, ty_eval_inlPSub]; exact hRn2'
          have h0 := tmEqOk_conv (tmEqOk_refl_right hfl) (tyEqOk_inlPSub hA hB hC hf hg hM) hΦτ hΓa2 hTy2
          rw [tm_tsubst_cons, tm_tsubst_cons, CubPer.res_rel_id] at h0
          simpa only [Tm.tsubst_dsubst_comm, Tm.dsubst_comp, TSub.dsubst_lift] using h0
        have hfg0_eq : R.rel τ
            ((((fg2.dsubst (DSub.lift ρ)).tsubst (TSub.lift (TSub.dshift σ2))).dsubst1 (.var i)).tsubst1 c2 |>.dsubst τ)
            (((fl2.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ2))).tsubst1
              (.app ((f.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2)) (c2.dsubst τ))) := by
          have hΓc2 := ctxRel_snoc_ext (ctxRel_refl_right hΓτ) (semTyAt_refl_right hRCτ)
            (by simpa only [CubPer.res_rel, DSub.id_comp] using hCv.res τ (hCv.refl_right hc))
          have hTy2 : SemTyAt S lM2
              ((((M2.tsubst TSub.inlPSub).tsubst (TSub.appVarSub f)).dsubst (DSub.comp τ ρ)).tsubst
                (tsubCons (c2.dsubst τ) (TSub.dsubst τ σ2)))
              ((((M2.tsubst TSub.inlPSub).tsubst (TSub.appVarSub f)).dsubst (DSub.comp τ ρ)).tsubst
                (tsubCons (c2.dsubst τ) (TSub.dsubst τ σ2)))
              (R.res τ) := by
            rw [ty_eval_appVarSub, ty_eval_inlPSub]; exact semTyAt_refl_right hRn2'
          have h0 := hfg0_2 hΦτ hΓc2 hTy2
          rw [tm_eval_fg_dsubst1_const, tm_eval_appVarSub, Dim.subst_zero, CubPer.res_rel_id] at h0
          have hL0 : (((fg2.dsubst (DSub.lift (DSub.comp τ ρ))).tsubst
              (TSub.lift (TSub.dshift (TSub.dsubst τ σ2)))).dsubst1 .zero).tsubst1 (c2.dsubst τ) =
              ((((fg2.dsubst (DSub.lift ρ)).tsubst (TSub.lift (TSub.dshift σ2))).dsubst1 (.var i)).tsubst1 c2).dsubst τ := by
            rw [Tm.tsubst1_dsubst, Tm.dsubst1_dsubst, Tm.tsubst_dsubst_comm, Tm.dsubst_comp,
              DSub.lift_comp, tsub_dsubst_lift_dshift_lift_p, Dim.subst_var, hτi]
          rwa [hL0] at h0
        exact hRv.trans hfl_cong (hRv.sym hfg0_eq)
      refine ⟨_, _, ?_, ?_, hLeft, hRight⟩
      · simp only [Tm.dsubst, Dim.subst, hτi]
        exact (steps_pushoutRec (Steps.single (.glueP_zero _ _ _))).trans (Steps.single (.pushoutRec_inlP _ _ _ _ _))
      · simp only [Tm.dsubst, Dim.subst, hτi]
        exact (steps_pushoutRec (Steps.single (.glueP_zero _ _ _))).trans (Steps.single (.pushoutRec_inlP _ _ _ _ _))
    | one =>
      rw [hτi] at hRτ
      have hApp1_eq : RB.rel (DSub.comp τ ψ)
          (.app (g1.dsubst τ) (c1.dsubst τ))
          (.app ((g.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1)) (c1.dsubst τ)) := by
        have hc1 := hCv.res τ (hCv.refl_left hc)
        have h1 := hg1 τ (c1.dsubst τ) (c1.dsubst τ) hc1
        have h2 := hg10 τ (c1.dsubst τ) (c1.dsubst τ) hc1
        rw [Tm.tsubst_dsubst_comm, Tm.dsubst_comp] at h2
        exact hBv.trans h1 (hBv.sym h2)
      have hApp2_eq : RB.rel (DSub.comp τ ψ)
          (.app (g2.dsubst τ) (c2.dsubst τ))
          (.app ((g.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2)) (c2.dsubst τ)) := by
        have hc2 := hCv.res τ (hCv.refl_right hc)
        have h1 := hg2 τ (c2.dsubst τ) (c2.dsubst τ) hc2
        have h2 := hg20 τ (c2.dsubst τ) (c2.dsubst τ) hc2
        rw [Tm.tsubst_dsubst_comm, Tm.dsubst_comp] at h2
        exact hBv.trans h1 (hBv.sym h2)
      have hG1_1 : ((PushoutPer S RA RB RC f0 g0).res (DSub.comp τ ψ)).rel DSub.id
          (.glueP (f1.dsubst τ) (g1.dsubst τ) (c1.dsubst τ) .one)
          (.inrP (.app (g1.dsubst τ) (c1.dsubst τ))) := by
        rw [CubPer.res_rel, DSub.id_comp]; exact glueP_one_eq hBv (hBv.refl_left hApp1_eq)
      have hG1_1' : ((PushoutPer S RA RB RC f0 g0).res (DSub.comp τ ψ)).rel DSub.id
          (.inrP (.app (g1.dsubst τ) (c1.dsubst τ)))
          (.inrP (.app ((g.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1)) (c1.dsubst τ))) := by
        rw [CubPer.res_rel, DSub.id_comp]; exact .inrP hApp1_eq
      have hG1_2 : ((PushoutPer S RA RB RC f0 g0).res (DSub.comp τ ψ)).rel DSub.id
          (.glueP (f2.dsubst τ) (g2.dsubst τ) (c2.dsubst τ) .one)
          (.inrP (.app (g2.dsubst τ) (c2.dsubst τ))) := by
        rw [CubPer.res_rel, DSub.id_comp]; exact glueP_one_eq hBv (hBv.refl_left hApp2_eq)
      have hG1_2' : ((PushoutPer S RA RB RC f0 g0).res (DSub.comp τ ψ)).rel DSub.id
          (.inrP (.app (g2.dsubst τ) (c2.dsubst τ)))
          (.inrP (.app ((g.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2)) (c2.dsubst τ))) := by
        rw [CubPer.res_rel, DSub.id_comp]; exact .inrP hApp2_eq
      obtain ⟨Rs1, hRs1⟩ := hM1 hΦτ (ctxRel_snoc_ext (ctxRel_refl_left hΓτ) (semTyAt_refl_left hRPτ) hG1_1)
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRs1
      have hEqS1 : Rs1 = R.res τ := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lM1 lR) hRs1)
        (semTyAt_mono (Nat.le_max_right lM1 lR) (semTyAt_refl_left hRτ))
      subst hEqS1
      obtain ⟨Rs1', hRs1'⟩ := hM1 hΦτ (ctxRel_snoc_ext (ctxRel_refl_left hΓτ) (semTyAt_refl_left hRPτ) hG1_1')
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRs1'
      have hEqS1' : Rs1' = R.res τ := semTyAt_unique_left hRs1' (semTyAt_refl_right hRs1)
      subst hEqS1'
      obtain ⟨Rs2, hRs2⟩ := hM2 hΦτ (ctxRel_snoc_ext (ctxRel_refl_right hΓτ) (semTyAt_refl_right hRPτ) hG1_2)
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRs2
      have hEqS2 : Rs2 = R.res τ := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lM2 lR) hRs2)
        (semTyAt_mono (Nat.le_max_right lM2 lR) (semTyAt_refl_right hRτ))
      subst hEqS2
      obtain ⟨Rs2', hRs2'⟩ := hM2 hΦτ (ctxRel_snoc_ext (ctxRel_refl_right hΓτ) (semTyAt_refl_right hRPτ) hG1_2')
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRs2'
      have hEqS2' : Rs2' = R.res τ := semTyAt_unique_left hRs2' (semTyAt_refl_right hRs2)
      subst hEqS2'
      have hLeft : R.rel τ
          ((((fr1.dsubst ρ).tsubst (TSub.lift σ1)).dsubst τ).tsubst1 (.app (g1.dsubst τ) (c1.dsubst τ)))
          (((((fg1.dsubst (DSub.lift ρ)).tsubst (TSub.lift (TSub.dshift σ1))).dsubst1 (.var i)).tsubst1 c1).dsubst τ) := by
        have hfr_cong : R.rel τ
            ((((fr1.dsubst ρ).tsubst (TSub.lift σ1)).dsubst τ).tsubst1 (.app (g1.dsubst τ) (c1.dsubst τ)))
            ((((fr1.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ1))).tsubst1
              (.app ((g.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1)) (c1.dsubst τ)))) := by
          have hΓb1 := ctxRel_snoc_ext (ctxRel_refl_left hΓτ) (semTyAt_refl_left hRBτ)
            (by simpa only [CubPer.res_rel, DSub.id_comp] using hApp1_eq)
          have hTy1 : SemTyAt S lM1
              (((M1.tsubst TSub.inrPSub).dsubst (DSub.comp τ ρ)).tsubst
                (tsubCons (.app (g1.dsubst τ) (c1.dsubst τ)) (TSub.dsubst τ σ1)))
              (((M1.tsubst TSub.inrPSub).dsubst (DSub.comp τ ρ)).tsubst
                (tsubCons (.app ((g.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1)) (c1.dsubst τ)) (TSub.dsubst τ σ1)))
              (R.res τ) := by
            rw [ty_eval_inrPSub, ty_eval_inrPSub]; exact hRs1'
          have h0 := (tmEqOk_refl_left hfr) hΦτ hΓb1 hTy1
          rw [tm_tsubst_cons, tm_tsubst_cons, CubPer.res_rel_id] at h0
          simpa only [Tm.tsubst_dsubst_comm, Tm.dsubst_comp, TSub.dsubst_lift] using h0
        have hfg1_eq : R.rel τ
            ((((fg1.dsubst (DSub.lift ρ)).tsubst (TSub.lift (TSub.dshift σ1))).dsubst1 (.var i)).tsubst1 c1 |>.dsubst τ)
            (((fr1.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ1))).tsubst1
              (.app ((g.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1)) (c1.dsubst τ))) := by
          have hΓc1 := ctxRel_snoc_ext (ctxRel_refl_left hΓτ) (semTyAt_refl_left hRCτ)
            (by simpa only [CubPer.res_rel, DSub.id_comp] using hCv.res τ (hCv.refl_left hc))
          have hTy1 : SemTyAt S lM1
              ((((M1.tsubst TSub.inrPSub).tsubst (TSub.appVarSub g)).dsubst (DSub.comp τ ρ)).tsubst
                (tsubCons (c1.dsubst τ) (TSub.dsubst τ σ1)))
              ((((M1.tsubst TSub.inrPSub).tsubst (TSub.appVarSub g)).dsubst (DSub.comp τ ρ)).tsubst
                (tsubCons (c1.dsubst τ) (TSub.dsubst τ σ1)))
              (R.res τ) := by
            rw [ty_eval_appVarSub, ty_eval_inrPSub]; exact semTyAt_refl_right hRs1'
          have h0 := hfg1 hΦτ hΓc1 hTy1
          rw [tm_eval_fg_dsubst1_const, tm_eval_appVarSub, Dim.subst_one, CubPer.res_rel_id] at h0
          have hL0 : (((fg1.dsubst (DSub.lift (DSub.comp τ ρ))).tsubst
              (TSub.lift (TSub.dshift (TSub.dsubst τ σ1)))).dsubst1 .one).tsubst1 (c1.dsubst τ) =
              ((((fg1.dsubst (DSub.lift ρ)).tsubst (TSub.lift (TSub.dshift σ1))).dsubst1 (.var i)).tsubst1 c1).dsubst τ := by
            rw [Tm.tsubst1_dsubst, Tm.dsubst1_dsubst, Tm.tsubst_dsubst_comm, Tm.dsubst_comp,
              DSub.lift_comp, tsub_dsubst_lift_dshift_lift_p, Dim.subst_var, hτi]
          rwa [hL0] at h0
        exact hRv.trans hfr_cong (hRv.sym hfg1_eq)
      have hRight : R.rel τ
          ((((fr2.dsubst ρ).tsubst (TSub.lift σ2)).dsubst τ).tsubst1 (.app (g2.dsubst τ) (c2.dsubst τ)))
          (((((fg2.dsubst (DSub.lift ρ)).tsubst (TSub.lift (TSub.dshift σ2))).dsubst1 (.var i)).tsubst1 c2).dsubst τ) := by
        have hfr_cong : R.rel τ
            ((((fr2.dsubst ρ).tsubst (TSub.lift σ2)).dsubst τ).tsubst1 (.app (g2.dsubst τ) (c2.dsubst τ)))
            ((((fr2.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ2))).tsubst1
              (.app ((g.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2)) (c2.dsubst τ)))) := by
          have hΓb2 := ctxRel_snoc_ext (ctxRel_refl_right hΓτ) (semTyAt_refl_right hRBτ)
            (by simpa only [CubPer.res_rel, DSub.id_comp] using hApp2_eq)
          have hTy2 : SemTyAt S lM2
              (((M2.tsubst TSub.inrPSub).dsubst (DSub.comp τ ρ)).tsubst
                (tsubCons (.app (g2.dsubst τ) (c2.dsubst τ)) (TSub.dsubst τ σ2)))
              (((M2.tsubst TSub.inrPSub).dsubst (DSub.comp τ ρ)).tsubst
                (tsubCons (.app ((g.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2)) (c2.dsubst τ)) (TSub.dsubst τ σ2)))
              (R.res τ) := by
            rw [ty_eval_inrPSub, ty_eval_inrPSub]; exact hRs2'
          have h0 := tmEqOk_conv (tmEqOk_refl_right hfr) (tyEqOk_inrPSub hA hB hC hf hg hM) hΦτ hΓb2 hTy2
          rw [tm_tsubst_cons, tm_tsubst_cons, CubPer.res_rel_id] at h0
          simpa only [Tm.tsubst_dsubst_comm, Tm.dsubst_comp, TSub.dsubst_lift] using h0
        have hfg1_eq : R.rel τ
            ((((fg2.dsubst (DSub.lift ρ)).tsubst (TSub.lift (TSub.dshift σ2))).dsubst1 (.var i)).tsubst1 c2 |>.dsubst τ)
            (((fr2.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ2))).tsubst1
              (.app ((g.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2)) (c2.dsubst τ))) := by
          have hΓc2 := ctxRel_snoc_ext (ctxRel_refl_right hΓτ) (semTyAt_refl_right hRCτ)
            (by simpa only [CubPer.res_rel, DSub.id_comp] using hCv.res τ (hCv.refl_right hc))
          have hTy2 : SemTyAt S lM2
              ((((M2.tsubst TSub.inrPSub).tsubst (TSub.appVarSub g)).dsubst (DSub.comp τ ρ)).tsubst
                (tsubCons (c2.dsubst τ) (TSub.dsubst τ σ2)))
              ((((M2.tsubst TSub.inrPSub).tsubst (TSub.appVarSub g)).dsubst (DSub.comp τ ρ)).tsubst
                (tsubCons (c2.dsubst τ) (TSub.dsubst τ σ2)))
              (R.res τ) := by
            rw [ty_eval_appVarSub, ty_eval_inrPSub]; exact semTyAt_refl_right hRs2'
          have h0 := hfg1_2 hΦτ hΓc2 hTy2
          rw [tm_eval_fg_dsubst1_const, tm_eval_appVarSub, Dim.subst_one, CubPer.res_rel_id] at h0
          have hL0 : (((fg2.dsubst (DSub.lift (DSub.comp τ ρ))).tsubst
              (TSub.lift (TSub.dshift (TSub.dsubst τ σ2)))).dsubst1 .one).tsubst1 (c2.dsubst τ) =
              ((((fg2.dsubst (DSub.lift ρ)).tsubst (TSub.lift (TSub.dshift σ2))).dsubst1 (.var i)).tsubst1 c2).dsubst τ := by
            rw [Tm.tsubst1_dsubst, Tm.dsubst1_dsubst, Tm.tsubst_dsubst_comm, Tm.dsubst_comp,
              DSub.lift_comp, tsub_dsubst_lift_dshift_lift_p, Dim.subst_var, hτi]
          rwa [hL0] at h0
        exact hRv.trans hfr_cong (hRv.sym hfg1_eq)
      refine ⟨_, _, ?_, ?_, hLeft, hRight⟩
      · simp only [Tm.dsubst, Dim.subst, hτi]
        exact (steps_pushoutRec (Steps.single (.glueP_one _ _ _))).trans (Steps.single (.pushoutRec_inrP _ _ _ _ _))
      · simp only [Tm.dsubst, Dim.subst, hτi]
        exact (steps_pushoutRec (Steps.single (.glueP_one _ _ _))).trans (Steps.single (.pushoutRec_inrP _ _ _ _ _))
  · -- fhcom
    intro k ψ A1 A2 B1 B2 C1 C2 f1 f2 g1 g2 r r' φ1 φ2 t1 t2 a1 a2 _ _ hφ ht ha iha hbd1 hbd2
      d n Φ Γ A B C f g M1 M2 fl1 fl2 fr1 fr2 fg1 fg2
      hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1 ρ σ1 σ2 hΦ hΓ hRA hRB hRC hf10 hg10 lR R hR
    obtain ⟨hfg0_2, hfg1_2⟩ := tmEqOk_pushoutRec_boundary_right hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1
    have hMl := tyEqOk_inlPSub hA hB hC hf hg hM
    have hMr := tyEqOk_inrPSub hA hB hC hf hg hM
    have hMg := tyEqOk_gluePSub hA hB hC hf hg hM
    have hf12 : (ArrowPer (RC.res ψ) (RA.res ψ)).rel DSub.id
        ((f.dsubst ρ).tsubst σ1) ((f.dsubst ρ).tsubst σ2) := fun {_} τ _ _ ha =>
      arrow_eval_p hΦ hΓ (semTyAt_mono (Nat.le_max_right lA lC) hRC)
        (semTyAt_mono (Nat.le_max_left lA lC) hRA) hf τ ha
    have hg12 : (ArrowPer (RC.res ψ) (RB.res ψ)).rel DSub.id
        ((g.dsubst ρ).tsubst σ1) ((g.dsubst ρ).tsubst σ2) := fun {_} τ _ _ ha =>
      arrow_eval_p hΦ hΓ (semTyAt_mono (Nat.le_max_right lB lC) hRC)
        (semTyAt_mono (Nat.le_max_left lB lC) hRB) hg τ ha
    have hf20 : (ArrowPer RC RA).rel ψ ((f.dsubst ρ).tsubst σ2) (f0.dsubst ψ) :=
      fun {_} q _ _ ha => arrow_shift_right hAv hCv hf12 hf10 q ha
    have hg20 : (ArrowPer RC RB).rel ψ ((g.dsubst ρ).tsubst σ2) (g0.dsubst ψ) :=
      fun {_} q _ _ ha => arrow_shift_right hBv hCv hg12 hg10 q ha
    have hRP := semTyAt_pushout_at_res hRA hRB hRC hf12 hg12 hf10 hg10
    let M1' : Ty k 1 := (M1.dsubst ρ).tsubst (TSub.lift σ1)
    let M2' : Ty k 1 := (M2.dsubst ρ).tsubst (TSub.lift σ2)
    let fl1' : Tm k 1 := (fl1.dsubst ρ).tsubst (TSub.lift σ1)
    let fl2' : Tm k 1 := (fl2.dsubst ρ).tsubst (TSub.lift σ2)
    let fr1' : Tm k 1 := (fr1.dsubst ρ).tsubst (TSub.lift σ1)
    let fr2' : Tm k 1 := (fr2.dsubst ρ).tsubst (TSub.lift σ2)
    let fg1' : Tm (k + 1) 1 := (fg1.dsubst (DSub.lift ρ)).tsubst (TSub.lift (TSub.dshift σ1))
    let fg2' : Tm (k + 1) 1 := (fg2.dsubst (DSub.lift ρ)).tsubst (TSub.lift (TSub.dshift σ2))
    let fill1 : Tm (k + 1) 0 := fhcomFill (.pushout A1 B1 C1 f1 g1) r φ1 t1 a1
    let fill2 : Tm (k + 1) 0 := fhcomFill (.pushout A2 B2 C2 f2 g2) r φ2 t2 a2
    have hFill : PushoutRel S RA RB RC f0 g0 (DSub.comp DSub.shift ψ) fill1 fill2 :=
      fhcomFill_pushout_ok hAv hBv hCv hφ (fun τ s hτ => (ht τ s hτ).1) ha (fun τ hτ => (hbd1 τ hτ).1)
    have hRPsh : SemTyAt S (max lA (max lB lC))
        (((Ty.pushout A B C f g).dsubst (DSub.comp DSub.shift ρ)).tsubst (TSub.dsubst DSub.shift σ1))
        (((Ty.pushout A B C f g).dsubst (DSub.comp DSub.shift ρ)).tsubst (TSub.dsubst DSub.shift σ2))
        ((PushoutPer S RA RB RC f0 g0).res (DSub.comp DSub.shift ψ)) := by
      simpa only [Ty.dsubst, Ty.tsubst, Ty.tsubst_dsubst_comm, Tm.tsubst_dsubst_comm,
        Ty.dsubst_comp, Tm.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst DSub.shift hRP
    obtain ⟨lM, hM'⟩ := hM
    obtain ⟨lM1, hM1⟩ := tyEqOk_refl_left ⟨lM, hM'⟩
    obtain ⟨lM2, hM2⟩ := tyEqOk_refl_right ⟨lM, hM'⟩
    have hΦsh := faceSat_mono DSub.shift hΦ
    have hΓsh := ctxRel_res DSub.shift hΓ
    have hFill_per : ((PushoutPer S RA RB RC f0 g0).res (DSub.comp DSub.shift ψ)).rel DSub.id fill1 fill2 := by
      rw [CubPer.res_rel, DSub.id_comp]; exact hFill
    obtain ⟨RM_line, hM_line⟩ := hM' hΦsh (ctxRel_snoc_ext hΓsh hRPsh hFill_per)
    have hLineEq : ∀ (M : Ty d (n + 1)) (σ : TSub k 0 n) (u : Tm (k + 1) 0),
        (M.dsubst (DSub.comp DSub.shift ρ)).tsubst (tsubCons u (TSub.dsubst DSub.shift σ)) =
        ((M.dsubst ρ).tsubst (TSub.lift σ)).dshift.tsubst1 u := fun M σ u => by
      rw [ty_tsubst_cons, Ty.dshift, Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift]
    rw [hLineEq M1 σ1 fill1, hLineEq M2 σ2 fill2] at hM_line
    have hRMv := semTyAt_valid hM_line
    have hRM_r' : RM_line.res (DSub.single r') = R := by
      have h0 := semTyAt_dsubst (DSub.single r') hM_line
      simp only [Ty.tsubst1_dsubst, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id] at h0
      rw [← Tm.dsubst1, ← Tm.dsubst1, fhcomFill_pushout_dsubst1, fhcomFill_pushout_dsubst1] at h0
      exact semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lM lR) h0)
        (semTyAt_mono (Nat.le_max_right lM lR) hR)
    have hTube12 : ∀ {p : Nat} (τ : DSub p k), CofSat τ φ1 →
        RM_line.rel (DSub.lift τ)
          ((Tm.pushoutRec M1'.dshift fl1'.dshift fr1'.dshift (fg1'.dsubst DSub.wk1) t1).dsubst (DSub.lift τ))
          ((Tm.pushoutRec M2'.dshift fl2'.dshift fr2'.dshift (fg2'.dsubst DSub.wk1) t2).dsubst (DSub.lift τ)) := by
      intro p τ hτ
      have hθ_raw := ht (DSub.comp DSub.shift τ) (.var 0) (cofSat_mono DSub.shift τ φ1 hτ)
      have hLineτ : SemTyAt S lM
          ((M1'.dshift.dsubst (DSub.lift τ)).tsubst1 (fill1.dsubst (DSub.lift τ)))
          ((M2'.dshift.dsubst (DSub.lift τ)).tsubst1 (fill2.dsubst (DSub.lift τ)))
          (RM_line.res (DSub.lift τ)) := by
        simpa only [Ty.tsubst1_dsubst] using semTyAt_dsubst (DSub.lift τ) hM_line
      have hFill1_t1 : PushoutRel S RA RB RC f0 g0 (DSub.comp (DSub.lift τ) (DSub.comp DSub.shift ψ))
          (fill1.dsubst (DSub.lift τ)) (t1.dsubst (DSub.lift τ)) :=
        fhcomFill_pushout_face hAv hBv hCv τ hτ
          (fun σ s => by
            have h0 := (ht (DSub.comp σ τ) s (cofSat_mono σ τ φ1 hτ)).1
            rw [← DSub.comp_assoc] at h0; exact h0.refl_left)
          (fun σ => by
            have h0 := (hbd1 (DSub.comp σ τ) (cofSat_mono σ τ φ1 hτ)).1
            rw [← DSub.comp_assoc] at h0; exact h0)
      have hFill2_t2 : PushoutRel S RA RB RC f0 g0 (DSub.comp (DSub.lift τ) (DSub.comp DSub.shift ψ))
          (fill2.dsubst (DSub.lift τ)) (t2.dsubst (DSub.lift τ)) :=
        fhcomFill_pushout_face hAv hBv hCv τ ((hφ τ).mp hτ)
          (fun σ s => by
            have h0 := (ht (DSub.comp σ τ) s (cofSat_mono σ τ φ1 hτ)).1
            rw [← DSub.comp_assoc] at h0; exact h0.refl_right)
          (fun σ => by
            have h0 := (hbd2 (DSub.comp σ τ) (cofSat_mono σ τ φ1 hτ)).1
            rw [← DSub.comp_assoc] at h0; exact h0)
      have hΦt := faceSat_mono (DSub.comp DSub.shift τ) hΦ
      have hΓt := ctxRel_res (DSub.comp DSub.shift τ) hΓ
      have hRAt : SemTyAt S lA ((A.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst (TSub.dsubst (DSub.comp DSub.shift τ) σ1))
          ((A.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst (TSub.dsubst (DSub.comp DSub.shift τ) σ2))
          (RA.res (DSub.comp (DSub.comp DSub.shift τ) ψ)) := by
        simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.comp DSub.shift τ) hRA
      have hRBt : SemTyAt S lB ((B.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst (TSub.dsubst (DSub.comp DSub.shift τ) σ1))
          ((B.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst (TSub.dsubst (DSub.comp DSub.shift τ) σ2))
          (RB.res (DSub.comp (DSub.comp DSub.shift τ) ψ)) := by
        simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.comp DSub.shift τ) hRB
      have hRCt : SemTyAt S lC ((C.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst (TSub.dsubst (DSub.comp DSub.shift τ) σ1))
          ((C.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst (TSub.dsubst (DSub.comp DSub.shift τ) σ2))
          (RC.res (DSub.comp (DSub.comp DSub.shift τ) ψ)) := by
        simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.comp DSub.shift τ) hRC
      have hRPt : SemTyAt S (max lA (max lB lC))
          (((Ty.pushout A B C f g).dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst (TSub.dsubst (DSub.comp DSub.shift τ) σ1))
          (((Ty.pushout A B C f g).dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst (TSub.dsubst (DSub.comp DSub.shift τ) σ2))
          ((PushoutPer S RA RB RC f0 g0).res (DSub.comp (DSub.comp DSub.shift τ) ψ)) := by
        simpa only [Ty.dsubst, Ty.tsubst, Ty.tsubst_dsubst_comm, Tm.tsubst_dsubst_comm,
          Ty.dsubst_comp, Tm.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.comp DSub.shift τ) hRP
      have hSubPsi : DSub.comp (DSub.lift τ) (DSub.comp DSub.shift ψ) =
          DSub.comp (DSub.comp DSub.shift τ) ψ := by
        rw [DSub.comp_assoc, DSub.shift_lift]
      rw [hSubPsi] at hFill1_t1 hFill2_t2
      have hM_eq : ∀ (M : Ty d (n + 1)) (σ : TSub k 0 n),
          ((M.dsubst ρ).tsubst (TSub.lift σ)).dshift.dsubst (DSub.lift τ) =
          (M.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst
            (TSub.lift (TSub.dsubst (DSub.comp DSub.shift τ) σ)) := fun M σ => by
        rw [Ty.dshift, Ty.tsubst_dsubst_comm, Ty.tsubst_dsubst_comm, Ty.dsubst_comp, Ty.dsubst_comp,
          tsub_dsubst_comp_p, DSub.shift_lift, TSub.dsubst_lift]
      rw [hM_eq M1 σ1, hM_eq M2 σ2] at hLineτ
      obtain ⟨Rt1, hRt1⟩ := hM1 hΦt (ctxRel_snoc_ext (ctxRel_refl_left hΓt) (semTyAt_refl_left hRPt)
        (by rw [CubPer.res_rel, DSub.id_comp]; exact hFill1_t1))
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRt1
      have hEq1 : Rt1 = RM_line.res (DSub.lift τ) :=
        semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lM1 lM) hRt1)
          (semTyAt_mono (Nat.le_max_right lM1 lM) hLineτ)
      subst hEq1
      obtain ⟨Rt2, hRt2⟩ := hM2 hΦt (ctxRel_snoc_ext (ctxRel_refl_right hΓt) (semTyAt_refl_right hRPt)
        (by rw [CubPer.res_rel, DSub.id_comp]; exact hFill2_t2))
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRt2
      have hEq2 : Rt2 = RM_line.res (DSub.lift τ) :=
        semTyAt_unique_mid (semTyAt_mono (Nat.le_max_left lM2 lM) (semTyAt_sym hRt2))
          (semTyAt_mono (Nat.le_max_right lM2 lM) (semTyAt_sym hLineτ))
      subst hEq2
      let lmM := max lM (max lM1 lM2)
      have hT12Ty : SemTyAt S lmM
          (((M1.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst
            (TSub.lift (TSub.dsubst (DSub.comp DSub.shift τ) σ1))).tsubst1 (t1.dsubst (DSub.lift τ)))
          (((M2.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst
            (TSub.lift (TSub.dsubst (DSub.comp DSub.shift τ) σ2))).tsubst1 (t2.dsubst (DSub.lift τ)))
          (RM_line.res (DSub.lift τ)) :=
        semTyAt_trans (semTyAt_mono (Nat.le_trans (Nat.le_max_left lM1 lM2) (Nat.le_max_right lM _)) (semTyAt_sym hRt1))
          (semTyAt_trans (semTyAt_mono (Nat.le_max_left lM _) hLineτ)
            (semTyAt_mono (Nat.le_trans (Nat.le_max_right lM1 lM2) (Nat.le_max_right lM _)) hRt2))
      have hf10t : (ArrowPer RC RA).rel (DSub.comp (DSub.comp DSub.shift τ) ψ)
          ((f.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst (TSub.dsubst (DSub.comp DSub.shift τ) σ1))
          (f0.dsubst (DSub.comp (DSub.comp DSub.shift τ) ψ)) :=
        fun {_} q _ _ ha => arrow_res_eval (DSub.comp DSub.shift τ) hf10 q ha
      have hg10t : (ArrowPer RC RB).rel (DSub.comp (DSub.comp DSub.shift τ) ψ)
          ((g.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst (TSub.dsubst (DSub.comp DSub.shift τ) σ1))
          (g0.dsubst (DSub.comp (DSub.comp DSub.shift τ) ψ)) :=
        fun {_} q _ _ ha => arrow_res_eval (DSub.comp DSub.shift τ) hg10 q ha
      have hCall := hθ_raw.2 hA hB hC hf hg ⟨lM, hM'⟩ hfl hfr hfg hfg0 hfg1
        (DSub.comp (DSub.comp DSub.shift τ) ρ)
        (TSub.dsubst (DSub.comp DSub.shift τ) σ1) (TSub.dsubst (DSub.comp DSub.shift τ) σ2)
        hΦt hΓt hRAt hRBt hRCt hf10t hg10t (by simpa only [dsubExt_shift_var0_p] using hT12Ty)
      rw [CubPer.res_rel_id] at hCall
      simpa only [dsubExt_shift_var0_p, M1', M2', fl1', fl2', fr1', fr2', fg1', fg2',
        pushoutRec_dshift_dsubst_lift] using hCall
    have hCap12 : RM_line.rel (DSub.single r) (.pushoutRec M1' fl1' fr1' fg1' a1) (.pushoutRec M2' fl2' fr2' fg2' a2) := by
      have hLine_r : SemTyAt S lM (M1'.tsubst1 (fill1.dsubst1 r)) (M2'.tsubst1 (fill2.dsubst1 r))
          (RM_line.res (DSub.single r)) := by
        simpa only [Ty.tsubst1_dsubst, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id] using
          semTyAt_dsubst (DSub.single r) hM_line
      obtain ⟨Ra1, hRa1⟩ := hM1 hΦ (ctxRel_snoc_ext (ctxRel_refl_left hΓ) (semTyAt_refl_left hRP)
        (by rw [CubPer.res_rel, DSub.id_comp]; exact fhcomFill_pushout_at_r (A := A1) (B := B1) (C := C1)
              (f0 := f1) (g0 := g1) (r := r) (φ := φ1) (t := t1) hAv hBv hCv ha.refl_left))
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRa1
      have hEq1 : Ra1 = RM_line.res (DSub.single r) :=
        semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lM1 lM) hRa1)
          (semTyAt_mono (Nat.le_max_right lM1 lM) hLine_r)
      subst hEq1
      obtain ⟨Ra2, hRa2⟩ := hM2 hΦ (ctxRel_snoc_ext (ctxRel_refl_right hΓ) (semTyAt_refl_right hRP)
        (by rw [CubPer.res_rel, DSub.id_comp]; exact fhcomFill_pushout_at_r (A := A2) (B := B2) (C := C2)
              (f0 := f2) (g0 := g2) (r := r) (φ := φ2) (t := t2) hAv hBv hCv ha.refl_right))
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRa2
      have hEq2 : Ra2 = RM_line.res (DSub.single r) :=
        semTyAt_unique_mid (semTyAt_mono (Nat.le_max_left lM2 lM) (semTyAt_sym hRa2))
          (semTyAt_mono (Nat.le_max_right lM2 lM) (semTyAt_sym hLine_r))
      subst hEq2
      let lmM := max lM (max lM1 lM2)
      have hMa : SemTyAt S lmM (M1'.tsubst1 a1) (M2'.tsubst1 a2) (RM_line.res (DSub.single r)) :=
        semTyAt_trans (semTyAt_mono (Nat.le_trans (Nat.le_max_left lM1 lM2) (Nat.le_max_right lM _)) (semTyAt_sym hRa1))
          (semTyAt_trans (semTyAt_mono (Nat.le_max_left lM _) hLine_r)
            (semTyAt_mono (Nat.le_trans (Nat.le_max_right lM1 lM2) (Nat.le_max_right lM _)) hRa2))
      have hCall := iha hA hB hC hf hg ⟨lM, hM'⟩ hfl hfr hfg hfg0 hfg1 ρ σ1 σ2 hΦ hΓ hRA hRB hRC hf10 hg10 hMa
      simpa only [CubPer.res_rel_id] using hCall
    have hCompat1 : ∀ {p : Nat} (τ : DSub p k), CofSat τ φ1 →
        RM_line.rel (DSub.comp τ (DSub.single r))
          (((Tm.pushoutRec M1'.dshift fl1'.dshift fr1'.dshift (fg1'.dsubst DSub.wk1) t1).dsubst1 r).dsubst τ)
          ((Tm.pushoutRec M1' fl1' fr1' fg1' a1).dsubst τ) := by
      intro p τ hτ
      have hLine_rτ : SemTyAt S lM
          ((M1'.dsubst τ).tsubst1 ((fill1.dsubst1 r).dsubst τ))
          ((M1'.dsubst τ).tsubst1 ((fill1.dsubst1 r).dsubst τ))
          (RM_line.res (DSub.comp τ (DSub.single r))) := by
        have h0 := semTyAt_dsubst (DSub.comp τ (DSub.single r)) (semTyAt_refl_left hM_line)
        simpa only [Ty.tsubst1_dsubst, Ty.dshift, Ty.dsubst_comp, ← DSub.comp_assoc,
          DSub.single_shift, DSub.comp_id, Tm.dsubst1, Tm.dsubst_comp] using h0
      have hM1_eq : M1'.dsubst τ = (M1.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ1)) := by
        simp only [M1', Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift]
      rw [hM1_eq] at hLine_rτ
      have hΦτ := faceSat_mono τ hΦ
      have hΓ1τ := ctxRel_refl_left (ctxRel_res τ hΓ)
      have hRA1τ : SemTyAt S lA ((A.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1))
          ((A.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1)) (RA.res (DSub.comp τ ψ)) := by
        simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst τ (semTyAt_refl_left hRA)
      have hRB1τ : SemTyAt S lB ((B.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1))
          ((B.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1)) (RB.res (DSub.comp τ ψ)) := by
        simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst τ (semTyAt_refl_left hRB)
      have hRC1τ : SemTyAt S lC ((C.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1))
          ((C.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1)) (RC.res (DSub.comp τ ψ)) := by
        simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst τ (semTyAt_refl_left hRC)
      have hRP1τ : SemTyAt S (max lA (max lB lC))
          (((Ty.pushout A B C f g).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1))
          (((Ty.pushout A B C f g).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1))
          ((PushoutPer S RA RB RC f0 g0).res (DSub.comp τ ψ)) := by
        simpa only [Ty.dsubst, Ty.tsubst, Ty.tsubst_dsubst_comm, Tm.tsubst_dsubst_comm,
          Ty.dsubst_comp, Tm.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst τ (semTyAt_refl_left hRP)
      obtain ⟨Ra1, hRa1⟩ := hM1 hΦτ (ctxRel_snoc_ext hΓ1τ hRP1τ
        (by rw [CubPer.res_rel, DSub.id_comp]; exact (fhcomFill_pushout_at_r (A := A1) (B := B1) (C := C1)
              (f0 := f1) (g0 := g1) (r := r) (φ := φ1) (t := t1) hAv hBv hCv ha.refl_left).res hAv hBv hCv τ))
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRa1
      have hEq1 : Ra1 = RM_line.res (DSub.comp τ (DSub.single r)) :=
        semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lM1 lM) hRa1)
          (semTyAt_mono (Nat.le_max_right lM1 lM) hLine_rτ)
      subst hEq1
      obtain ⟨Rta1, hRta1⟩ := hM1 hΦτ (ctxRel_snoc_ext hΓ1τ hRP1τ
        (by rw [CubPer.res_rel, DSub.id_comp]; exact (hbd1 τ hτ).1))
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRta1
      have hEq2 : Rta1 = RM_line.res (DSub.comp τ (DSub.single r)) :=
        semTyAt_unique_right hRta1 (semTyAt_refl_right hRa1)
      subst hEq2
      have hf10τ : (ArrowPer RC RA).rel (DSub.comp τ ψ)
          ((f.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1)) (f0.dsubst (DSub.comp τ ψ)) :=
        fun {_} q _ _ ha => arrow_res_eval τ hf10 q ha
      have hg10τ : (ArrowPer RC RB).rel (DSub.comp τ ψ)
          ((g.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1)) (g0.dsubst (DSub.comp τ ψ)) :=
        fun {_} q _ _ ha => arrow_res_eval τ hg10 q ha
      have hCall := (hbd1 τ hτ).2 hA hB hC hf hg (tyEqOk_refl_left ⟨lM, hM'⟩)
        (tmEqOk_refl_left hfl) (tmEqOk_refl_left hfr) (tmEqOk_refl_left hfg) hfg0 hfg1
        (DSub.comp τ ρ) (TSub.dsubst τ σ1) (TSub.dsubst τ σ1) hΦτ hΓ1τ hRA1τ hRB1τ hRC1τ hf10τ hg10τ hRta1
      rw [CubPer.res_rel_id] at hCall
      simpa only [pushoutRec_dshift_dsubst1, M1', fl1', fr1', fg1', pushoutRec_dsubst_eval] using hCall
    have hCompat2 : ∀ {p : Nat} (τ : DSub p k), CofSat τ φ2 →
        RM_line.rel (DSub.comp τ (DSub.single r))
          (((Tm.pushoutRec M2'.dshift fl2'.dshift fr2'.dshift (fg2'.dsubst DSub.wk1) t2).dsubst1 r).dsubst τ)
          ((Tm.pushoutRec M2' fl2' fr2' fg2' a2).dsubst τ) := by
      intro p τ hτ2
      have hτ := (hφ τ).mpr hτ2
      have hLine_rτ : SemTyAt S lM
          ((M2'.dsubst τ).tsubst1 ((fill2.dsubst1 r).dsubst τ))
          ((M2'.dsubst τ).tsubst1 ((fill2.dsubst1 r).dsubst τ))
          (RM_line.res (DSub.comp τ (DSub.single r))) := by
        have h0 := semTyAt_dsubst (DSub.comp τ (DSub.single r)) (semTyAt_refl_right hM_line)
        simpa only [Ty.tsubst1_dsubst, Ty.dshift, Ty.dsubst_comp, ← DSub.comp_assoc,
          DSub.single_shift, DSub.comp_id, Tm.dsubst1, Tm.dsubst_comp] using h0
      have hM2_eq : M2'.dsubst τ = (M2.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ2)) := by
        simp only [M2', Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift]
      rw [hM2_eq] at hLine_rτ
      have hΦτ := faceSat_mono τ hΦ
      have hΓ2τ := ctxRel_refl_right (ctxRel_res τ hΓ)
      have hRA2τ : SemTyAt S lA ((A.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2))
          ((A.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2)) (RA.res (DSub.comp τ ψ)) := by
        simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst τ (semTyAt_refl_right hRA)
      have hRB2τ : SemTyAt S lB ((B.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2))
          ((B.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2)) (RB.res (DSub.comp τ ψ)) := by
        simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst τ (semTyAt_refl_right hRB)
      have hRC2τ : SemTyAt S lC ((C.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2))
          ((C.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2)) (RC.res (DSub.comp τ ψ)) := by
        simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst τ (semTyAt_refl_right hRC)
      have hRP2τ : SemTyAt S (max lA (max lB lC))
          (((Ty.pushout A B C f g).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2))
          (((Ty.pushout A B C f g).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2))
          ((PushoutPer S RA RB RC f0 g0).res (DSub.comp τ ψ)) := by
        simpa only [Ty.dsubst, Ty.tsubst, Ty.tsubst_dsubst_comm, Tm.tsubst_dsubst_comm,
          Ty.dsubst_comp, Tm.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst τ (semTyAt_refl_right hRP)
      obtain ⟨Ra2, hRa2⟩ := hM2 hΦτ (ctxRel_snoc_ext hΓ2τ hRP2τ
        (by rw [CubPer.res_rel, DSub.id_comp]; exact (fhcomFill_pushout_at_r (A := A2) (B := B2) (C := C2)
              (f0 := f2) (g0 := g2) (r := r) (φ := φ2) (t := t2) hAv hBv hCv ha.refl_right).res hAv hBv hCv τ))
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRa2
      have hEq1 : Ra2 = RM_line.res (DSub.comp τ (DSub.single r)) :=
        semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lM2 lM) hRa2)
          (semTyAt_mono (Nat.le_max_right lM2 lM) hLine_rτ)
      subst hEq1
      obtain ⟨Rta2, hRta2⟩ := hM2 hΦτ (ctxRel_snoc_ext hΓ2τ hRP2τ
        (by rw [CubPer.res_rel, DSub.id_comp]; exact (hbd2 τ hτ).1))
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRta2
      have hEq2 : Rta2 = RM_line.res (DSub.comp τ (DSub.single r)) :=
        semTyAt_unique_right hRta2 (semTyAt_refl_right hRa2)
      subst hEq2
      have hf20τ : (ArrowPer RC RA).rel (DSub.comp τ ψ)
          ((f.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2)) (f0.dsubst (DSub.comp τ ψ)) :=
        fun {_} q _ _ ha => arrow_res_eval τ hf20 q ha
      have hg20τ : (ArrowPer RC RB).rel (DSub.comp τ ψ)
          ((g.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2)) (g0.dsubst (DSub.comp τ ψ)) :=
        fun {_} q _ _ ha => arrow_res_eval τ hg20 q ha
      have hCall := (hbd2 τ hτ).2 hA hB hC hf hg (tyEqOk_refl_right ⟨lM, hM'⟩)
        (tmEqOk_conv (tmEqOk_refl_right hfl) hMl)
        (tmEqOk_conv (tmEqOk_refl_right hfr) hMr)
        (tmEqOk_conv (tmEqOk_refl_right hfg) hMg)
        hfg0_2 hfg1_2
        (DSub.comp τ ρ) (TSub.dsubst τ σ2) (TSub.dsubst τ σ2) hΦτ hΓ2τ hRA2τ hRB2τ hRC2τ hf20τ hg20τ hRta2
      rw [CubPer.res_rel_id] at hCall
      simpa only [pushoutRec_dshift_dsubst1, M2', fl2', fr2', fg2', pushoutRec_dsubst_eval] using hCall
    have hRed12 : RM_line.rel (DSub.single r')
        (pushoutRecFhcomReduct A1 B1 C1 f1 g1 M1' fl1' fr1' fg1' r r' φ1 t1 a1)
        (pushoutRecFhcomReduct A2 B2 C2 f2 g2 M2' fl2' fr2' fg2' r r' φ2 t2 a2) :=
      KanTy.com hM_line (semTyAt_kanTy lM hM_line) r r' φ1 φ2 _ _ _ _ hφ hTube12 hCap12 hCompat1
    have hLeft := pushoutRec_fhcom_step_left (semTyAt_refl_left hM_line) hRed12
      (hRMv.refl_left hCap12) (fun τ hτ => hRMv.refl_left (hTube12 τ hτ)) hCompat1
    have hRight := pushoutRec_fhcom_step_left (semTyAt_refl_right hM_line) (hRMv.refl_right hRed12)
      (hRMv.refl_right hCap12) (fun τ hτ => hRMv.refl_right (hTube12 τ ((hφ τ).mpr hτ))) hCompat2
    have hFin := hRMv.trans hLeft (hRMv.sym hRight)
    rw [← CubPer.res_rel_id, hRM_r'] at hFin
    exact hFin
  · -- coh_exp
    intro k ψ v1 v2 v1' v2' hv' ih' hexp
      d n Φ Γ A B C f g M1 M2 fl1 fl2 fr1 fr2 fg1 fg2
      hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1 ρ σ1 σ2 hΦ hΓ hRA hRB hRC hf10 hg10 lR R hR
    have hRv := semTyAt_valid hR
    obtain ⟨hfg0_2, hfg1_2⟩ := tmEqOk_pushoutRec_boundary_right hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1
    have hMl := tyEqOk_inlPSub hA hB hC hf hg hM
    have hMr := tyEqOk_inrPSub hA hB hC hf hg hM
    have hMg := tyEqOk_gluePSub hA hB hC hf hg hM
    have hf12 : (ArrowPer (RC.res ψ) (RA.res ψ)).rel DSub.id
        ((f.dsubst ρ).tsubst σ1) ((f.dsubst ρ).tsubst σ2) := fun {_} τ _ _ ha =>
      arrow_eval_p hΦ hΓ (semTyAt_mono (Nat.le_max_right lA lC) hRC)
        (semTyAt_mono (Nat.le_max_left lA lC) hRA) hf τ ha
    have hg12 : (ArrowPer (RC.res ψ) (RB.res ψ)).rel DSub.id
        ((g.dsubst ρ).tsubst σ1) ((g.dsubst ρ).tsubst σ2) := fun {_} τ _ _ ha =>
      arrow_eval_p hΦ hΓ (semTyAt_mono (Nat.le_max_right lB lC) hRC)
        (semTyAt_mono (Nat.le_max_left lB lC) hRB) hg τ ha
    have hf20 : (ArrowPer RC RA).rel ψ ((f.dsubst ρ).tsubst σ2) (f0.dsubst ψ) :=
      fun {_} q _ _ ha => arrow_shift_right hAv hCv hf12 hf10 q ha
    have hg20 : (ArrowPer RC RB).rel ψ ((g.dsubst ρ).tsubst σ2) (g0.dsubst ψ) :=
      fun {_} q _ _ ha => arrow_shift_right hBv hCv hg12 hg10 q ha
    have hRP := semTyAt_pushout_at_res hRA hRB hRC hf12 hg12 hf10 hg10
    obtain ⟨lM, hM'⟩ := hM
    obtain ⟨lM1, hM1⟩ := tyEqOk_refl_left ⟨lM, hM'⟩
    obtain ⟨lM2, hM2⟩ := tyEqOk_refl_right ⟨lM, hM'⟩
    have hv1_eq : ((PushoutPer S RA RB RC f0 g0).res ψ).rel DSub.id v1 v1' := by
      rw [CubPer.res_rel, DSub.id_comp]
      refine PushoutRel.coh_exp hv'.refl_left fun τ => ?_
      obtain ⟨w1, _, hs1τ, _, hw1τ, _, _, _⟩ := hexp τ
      exact .mk hs1τ .refl hw1τ (hv'.res hAv hBv hCv τ).refl_left
    have hv2_eq : ((PushoutPer S RA RB RC f0 g0).res ψ).rel DSub.id v2 v2' := by
      rw [CubPer.res_rel, DSub.id_comp]
      refine PushoutRel.coh_exp hv'.refl_right fun τ => ?_
      obtain ⟨_, w2, _, hs2τ, _, _, hw2τ, _⟩ := hexp τ
      exact .mk hs2τ .refl hw2τ (hv'.res hAv hBv hCv τ).refl_right
    obtain ⟨Rv1, hRv1⟩ := hM1 hΦ (ctxRel_snoc_ext (ctxRel_refl_left hΓ) (semTyAt_refl_left hRP) hv1_eq)
    rw [ty_tsubst_cons, ty_tsubst_cons] at hRv1
    have hEq1 : Rv1 = R := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lM1 lR) hRv1)
      (semTyAt_mono (Nat.le_max_right lM1 lR) hR)
    subst Rv1
    obtain ⟨Rv2, hRv2⟩ := hM2 hΦ (ctxRel_snoc_ext (ctxRel_refl_right hΓ) (semTyAt_refl_right hRP) hv2_eq)
    rw [ty_tsubst_cons, ty_tsubst_cons] at hRv2
    have hEq2 : Rv2 = R := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lM2 lR) hRv2)
      (semTyAt_mono (Nat.le_max_right lM2 lR) (semTyAt_refl_right hR))
    subst Rv2
    let lmR := max lR (max lM1 lM2)
    have hR' : SemTyAt S lmR
        (((M1.dsubst ρ).tsubst (TSub.lift σ1)).tsubst1 v1')
        (((M2.dsubst ρ).tsubst (TSub.lift σ2)).tsubst1 v2') R :=
      semTyAt_trans (semTyAt_mono (Nat.le_trans (Nat.le_max_left lM1 lM2) (Nat.le_max_right lR _)) (semTyAt_sym hRv1))
        (semTyAt_trans (semTyAt_mono (Nat.le_max_left lR _) hR)
          (semTyAt_mono (Nat.le_trans (Nat.le_max_right lM1 lM2) (Nat.le_max_right lR _)) hRv2))
    have hTarget := ih' hA hB hC hf hg ⟨lM, hM'⟩ hfl hfr hfg hfg0 hfg1 ρ σ1 σ2 hΦ hΓ hRA hRB hRC hf10 hg10 hR'
    refine hRv.coh_exp hTarget fun {p} τ => ?_
    obtain ⟨w1, w2, hs1, hs2, hw1, ihw1, hw2, ihw2⟩ := hexp τ
    have hΦτ := faceSat_mono τ hΦ
    have hΓτ := ctxRel_res τ hΓ
    have hRAτ : SemTyAt S lA ((A.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1))
        ((A.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2)) (RA.res (DSub.comp τ ψ)) := by
      simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst τ hRA
    have hRBτ : SemTyAt S lB ((B.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1))
        ((B.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2)) (RB.res (DSub.comp τ ψ)) := by
      simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst τ hRB
    have hRCτ : SemTyAt S lC ((C.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1))
        ((C.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2)) (RC.res (DSub.comp τ ψ)) := by
      simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst τ hRC
    have hRPτ : SemTyAt S (max lA (max lB lC))
        (((Ty.pushout A B C f g).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1))
        (((Ty.pushout A B C f g).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2))
        ((PushoutPer S RA RB RC f0 g0).res (DSub.comp τ ψ)) := by
      simpa only [Ty.dsubst, Ty.tsubst, Ty.tsubst_dsubst_comm, Tm.tsubst_dsubst_comm,
        Ty.dsubst_comp, Tm.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst τ hRP
    have hR1τ : SemTyAt S lmR
        (((M1.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ1))).tsubst1 (v1'.dsubst τ))
        (((M1.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ1))).tsubst1 (v1'.dsubst τ))
        (R.res τ) := by
      have h0 := semTyAt_dsubst τ (semTyAt_refl_left hR')
      rw [Ty.tsubst1_dsubst] at h0
      simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift] using h0
    obtain ⟨Rw1, hRw1⟩ := hM1 hΦτ (ctxRel_snoc_ext (ctxRel_refl_left hΓτ) (semTyAt_refl_left hRPτ)
      (by rw [CubPer.res_rel, DSub.id_comp]; exact hw1))
    rw [ty_tsubst_cons, ty_tsubst_cons] at hRw1
    have hEqw1 : Rw1 = R.res τ :=
      semTyAt_unique_right (semTyAt_mono (Nat.le_max_left lM1 lmR) hRw1)
        (semTyAt_mono (Nat.le_max_right lM1 lmR) hR1τ)
    subst hEqw1
    have hf10τ : (ArrowPer RC RA).rel (DSub.comp τ ψ)
        ((f.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1)) (f0.dsubst (DSub.comp τ ψ)) :=
      fun {_} q _ _ ha => arrow_res_eval τ hf10 q ha
    have hg10τ : (ArrowPer RC RB).rel (DSub.comp τ ψ)
        ((g.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1)) (g0.dsubst (DSub.comp τ ψ)) :=
      fun {_} q _ _ ha => arrow_res_eval τ hg10 q ha
    have hL := ihw1 hA hB hC hf hg (tyEqOk_refl_left ⟨lM, hM'⟩)
      (tmEqOk_refl_left hfl) (tmEqOk_refl_left hfr) (tmEqOk_refl_left hfg) hfg0 hfg1
      (DSub.comp τ ρ) (TSub.dsubst τ σ1) (TSub.dsubst τ σ1) hΦτ (ctxRel_refl_left hΓτ)
      (semTyAt_refl_left hRAτ) (semTyAt_refl_left hRBτ) (semTyAt_refl_left hRCτ) hf10τ hg10τ hRw1
    have hR2τ : SemTyAt S lmR
        (((M2.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ2))).tsubst1 (v2'.dsubst τ))
        (((M2.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ2))).tsubst1 (v2'.dsubst τ))
        (R.res τ) := by
      have h0 := semTyAt_dsubst τ (semTyAt_refl_right hR')
      rw [Ty.tsubst1_dsubst] at h0
      simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift] using h0
    obtain ⟨Rw2, hRw2⟩ := hM2 hΦτ (ctxRel_snoc_ext (ctxRel_refl_right hΓτ) (semTyAt_refl_right hRPτ)
      (by rw [CubPer.res_rel, DSub.id_comp]; exact hw2))
    rw [ty_tsubst_cons, ty_tsubst_cons] at hRw2
    have hEqw2 : Rw2 = R.res τ :=
      semTyAt_unique_right (semTyAt_mono (Nat.le_max_left lM2 lmR) hRw2)
        (semTyAt_mono (Nat.le_max_right lM2 lmR) hR2τ)
    subst hEqw2
    have hf20τ : (ArrowPer RC RA).rel (DSub.comp τ ψ)
        ((f.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2)) (f0.dsubst (DSub.comp τ ψ)) :=
      fun {_} q _ _ ha => arrow_res_eval τ hf20 q ha
    have hg20τ : (ArrowPer RC RB).rel (DSub.comp τ ψ)
        ((g.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2)) (g0.dsubst (DSub.comp τ ψ)) :=
      fun {_} q _ _ ha => arrow_res_eval τ hg20 q ha
    have hRhs := ihw2 hA hB hC hf hg (tyEqOk_refl_right ⟨lM, hM'⟩)
      (tmEqOk_conv (tmEqOk_refl_right hfl) hMl)
      (tmEqOk_conv (tmEqOk_refl_right hfr) hMr)
      (tmEqOk_conv (tmEqOk_refl_right hfg) hMg)
      hfg0_2 hfg1_2
      (DSub.comp τ ρ) (TSub.dsubst τ σ2) (TSub.dsubst τ σ2) hΦτ (ctxRel_refl_right hΓτ)
      (semTyAt_refl_right hRAτ) (semTyAt_refl_right hRBτ) (semTyAt_refl_right hRCτ) hf20τ hg20τ hRw2
    rw [CubPer.res_rel_id] at hL hRhs
    refine ⟨_, _, steps_pushoutRec hs1, steps_pushoutRec hs2, ?_, ?_⟩
    · simpa only [pushoutRec_dsubst_eval, DSub.comp_id, Ty.tsubst_dsubst_comm, Ty.dsubst_comp,
        TSub.dsubst_lift, Tm.tsubst_dsubst_comm, Tm.dsubst_comp, tsub_dsubst_lift_dshift_p,
        DSub.lift_comp] using hL
    · simpa only [pushoutRec_dsubst_eval, DSub.comp_id, Ty.tsubst_dsubst_comm, Ty.dsubst_comp,
        TSub.dsubst_lift, Tm.tsubst_dsubst_comm, Tm.dsubst_comp, tsub_dsubst_lift_dshift_p,
        DSub.lift_comp] using hRhs
  · -- sym
    intro k ψ v1 v2 _ ih d n Φ Γ A B C f g M1 M2 fl1 fl2 fr1 fr2 fg1 fg2
      hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1 ρ σ1 σ2 hΦ hΓ hRA hRB hRC hf10 hg10 lR R hR
    obtain ⟨hfg0_2, hfg1_2⟩ := tmEqOk_pushoutRec_boundary_right hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1
    have hMl := tyEqOk_inlPSub hA hB hC hf hg hM
    have hMr := tyEqOk_inrPSub hA hB hC hf hg hM
    have hMg := tyEqOk_gluePSub hA hB hC hf hg hM
    have hf12 : (ArrowPer (RC.res ψ) (RA.res ψ)).rel DSub.id
        ((f.dsubst ρ).tsubst σ1) ((f.dsubst ρ).tsubst σ2) := fun {_} τ _ _ ha =>
      arrow_eval_p hΦ hΓ (semTyAt_mono (Nat.le_max_right lA lC) hRC)
        (semTyAt_mono (Nat.le_max_left lA lC) hRA) hf τ ha
    have hg12 : (ArrowPer (RC.res ψ) (RB.res ψ)).rel DSub.id
        ((g.dsubst ρ).tsubst σ1) ((g.dsubst ρ).tsubst σ2) := fun {_} τ _ _ ha =>
      arrow_eval_p hΦ hΓ (semTyAt_mono (Nat.le_max_right lB lC) hRC)
        (semTyAt_mono (Nat.le_max_left lB lC) hRB) hg τ ha
    have hf20 : (ArrowPer RC RA).rel ψ ((f.dsubst ρ).tsubst σ2) (f0.dsubst ψ) :=
      fun {_} q _ _ ha => arrow_shift_right hAv hCv hf12 hf10 q ha
    have hg20 : (ArrowPer RC RB).rel ψ ((g.dsubst ρ).tsubst σ2) (g0.dsubst ψ) :=
      fun {_} q _ _ ha => arrow_shift_right hBv hCv hg12 hg10 q ha
    exact (semTyAt_valid hR).sym (ih hA hB hC hf hg (tyEqOk_sym hM)
      (tmEqOk_conv (tmEqOk_sym hfl) hMl)
      (tmEqOk_conv (tmEqOk_sym hfr) hMr)
      (tmEqOk_conv (tmEqOk_sym hfg) hMg)
      hfg0_2 hfg1_2 ρ σ2 σ1 hΦ (ctxRel_sym hΓ) (semTyAt_sym hRA) (semTyAt_sym hRB) (semTyAt_sym hRC)
      hf20 hg20 (semTyAt_sym hR))
  · -- trans
    intro k ψ v1 v2 v3 hv12 _ ih12 ih23 d n Φ Γ A B C f g M1 M2 fl1 fl2 fr1 fr2 fg1 fg2
      hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1 ρ σ1 σ2 hΦ hΓ hRA hRB hRC hf10 hg10 lR R hR
    have hf12 : (ArrowPer (RC.res ψ) (RA.res ψ)).rel DSub.id
        ((f.dsubst ρ).tsubst σ1) ((f.dsubst ρ).tsubst σ2) := fun {_} τ _ _ ha =>
      arrow_eval_p hΦ hΓ (semTyAt_mono (Nat.le_max_right lA lC) hRC)
        (semTyAt_mono (Nat.le_max_left lA lC) hRA) hf τ ha
    have hg12 : (ArrowPer (RC.res ψ) (RB.res ψ)).rel DSub.id
        ((g.dsubst ρ).tsubst σ1) ((g.dsubst ρ).tsubst σ2) := fun {_} τ _ _ ha =>
      arrow_eval_p hΦ hΓ (semTyAt_mono (Nat.le_max_right lB lC) hRC)
        (semTyAt_mono (Nat.le_max_left lB lC) hRB) hg τ ha
    have hRP := semTyAt_pushout_at_res hRA hRB hRC hf12 hg12 hf10 hg10
    obtain ⟨lM1, hM1⟩ := tyEqOk_refl_left hM
    obtain ⟨Rmid, hRmid⟩ := hM1 hΦ (ctxRel_snoc_ext (ctxRel_refl_left hΓ) (semTyAt_refl_left hRP)
      (by rw [CubPer.res_rel, DSub.id_comp]; exact hv12))
    rw [ty_tsubst_cons, ty_tsubst_cons] at hRmid
    have hEq : Rmid = R := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lM1 lR) hRmid)
      (semTyAt_mono (Nat.le_max_right lM1 lR) hR)
    subst Rmid
    have hR23 : SemTyAt S (max lM1 lR)
        (((M1.dsubst ρ).tsubst (TSub.lift σ1)).tsubst1 v2)
        (((M2.dsubst ρ).tsubst (TSub.lift σ2)).tsubst1 v3) R :=
      semTyAt_trans (semTyAt_mono (Nat.le_max_left lM1 lR) (semTyAt_sym hRmid))
        (semTyAt_mono (Nat.le_max_right lM1 lR) hR)
    have h1 := ih12 hA hB hC hf hg (tyEqOk_refl_left hM) (tmEqOk_refl_left hfl) (tmEqOk_refl_left hfr)
      (tmEqOk_refl_left hfg) hfg0 hfg1 ρ σ1 σ1 hΦ (ctxRel_refl_left hΓ)
      (semTyAt_refl_left hRA) (semTyAt_refl_left hRB) (semTyAt_refl_left hRC) hf10 hg10 hRmid
    have h2 := ih23 hA hB hC hf hg hM hfl hfr hfg hfg0 hfg1 ρ σ1 σ2 hΦ hΓ hRA hRB hRC hf10 hg10 hR23
    exact (semTyAt_valid hR).trans h1 h2

/-! ## 5. Congruence & Computation Rules for `pushoutRec` -/

theorem tmEqOk_pushoutRec_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B C : Ty d n} {f g : Tm d n} {M1 M2 : Ty d (n + 1)}
    {fl1 fl2 fr1 fr2 : Tm d (n + 1)} {fg1 fg2 : Tm (d + 1) (n + 1)} {x1 x2 : Tm d n}
    (hA : TyOk S Φ Γ A) (hB : TyOk S Φ Γ B) (hC : TyOk S Φ Γ C)
    (hf : TermOk S Φ Γ f (.pi C A.tshift)) (hg : TermOk S Φ Γ g (.pi C B.tshift))
    (hM : TyEqOk S Φ (.snoc Γ (.pushout A B C f g)) M1 M2)
    (hfl : TmEqOk S Φ (.snoc Γ A) fl1 fl2 (M1.tsubst TSub.inlPSub))
    (hfr : TmEqOk S Φ (.snoc Γ B) fr1 fr2 (M1.tsubst TSub.inrPSub))
    (hfg : TmEqOk S Φ.dshift (.snoc Γ.dshift C.dshift) fg1 fg2 (M1.dshift.tsubst (TSub.gluePSub f g)))
    (hfg0 : TmEqOk S Φ (.snoc Γ C) (fg1.dsubst1 .zero) (fl1.tsubst (TSub.appVarSub f))
      ((M1.tsubst TSub.inlPSub).tsubst (TSub.appVarSub f)))
    (hfg1 : TmEqOk S Φ (.snoc Γ C) (fg1.dsubst1 .one) (fr1.tsubst (TSub.appVarSub g))
      ((M1.tsubst TSub.inrPSub).tsubst (TSub.appVarSub g)))
    (hx : TmEqOk S Φ Γ x1 x2 (.pushout A B C f g)) :
    TmEqOk S Φ Γ (.pushoutRec M1 fl1 fr1 fg1 x1) (.pushoutRec M2 fl2 fr2 fg2 x2) (M1.tsubst1 x1) := by
  obtain ⟨lP, hP⟩ := tyEqOk_pushout hA hB hC hf hg
  obtain ⟨lM, hM'⟩ := hM
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨RP, hRP⟩ := hP hΦ hΓ
  obtain ⟨RA, RB, RC, hRA, hRB, hRC, hf12, hg12, rfl⟩ := semTyAt_pushout_inj hRP
  have hx' : PushoutRel S RA RB RC ((f.dsubst ρ).tsubst σ1) ((g.dsubst ρ).tsubst σ1) DSub.id
      ((x1.dsubst ρ).tsubst σ1) ((x2.dsubst ρ).tsubst σ2) := hx hΦ hΓ hRP
  obtain ⟨RM, hRM⟩ := hM' hΦ (ctxRel_snoc_ext hΓ hRP hx')
  rw [ty_tsubst_cons, ty_tsubst_cons] at hRM
  rw [ty_eval_tsubst1, ty_eval_tsubst1] at hR
  have hEq : RM = R := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lM l) hRM)
    (semTyAt_mono (Nat.le_max_right lM l) hR)
  subst RM
  have hAv := semTyAt_valid hRA; have hBv := semTyAt_valid hRB; have hCv := semTyAt_valid hRC
  exact pushoutRec_ind_ok hAv hBv hCv hx' hA hB hC hf hg ⟨lM, hM'⟩ hfl hfr hfg hfg0 hfg1
    ρ σ1 σ2 hΦ hΓ (by rwa [CubPer.res_id]) (by rwa [CubPer.res_id]) (by rwa [CubPer.res_id])
    (by rw [Tm.dsubst_id]; exact (perValid_arrow hCv hAv).refl_left hf12)
    (by rw [Tm.dsubst_id]; exact (perValid_arrow hCv hBv).refl_left hg12) hRM

theorem tmEqOk_pushoutRec_inlP {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {M : Ty d (n + 1)} {fl fr : Tm d (n + 1)} {fg : Tm (d + 1) (n + 1)} {a : Tm d n}
    (hA : TyOk S Φ Γ A)
    (hfl : TermOk S Φ (.snoc Γ A) fl (M.tsubst TSub.inlPSub))
    (ha : TermOk S Φ Γ a A) :
    TmEqOk S Φ Γ (.pushoutRec M fl fr fg (.inlP a)) (fl.tsubst1 a) (M.tsubst1 (.inlP a)) := by
  obtain ⟨lA, hA'⟩ := hA
  intro k ρ σ1 σ2 hΦ hΓ lR R hR
  obtain ⟨RA, hRA⟩ := hA' hΦ hΓ
  have ha12 := ha hΦ hΓ hRA
  have hR' : SemTyAt S lR
      (((M.tsubst TSub.inlPSub).dsubst ρ).tsubst (tsubCons ((a.dsubst ρ).tsubst σ1) σ1))
      (((M.tsubst TSub.inlPSub).dsubst ρ).tsubst (tsubCons ((a.dsubst ρ).tsubst σ2) σ2)) R := by
    rw [ty_eval_inlPSub, ty_eval_inlPSub]
    simpa only [ty_eval_tsubst1, Tm.dsubst, Tm.tsubst] using hR
  have hfl12 := hfl hΦ (ctxRel_snoc_ext hΓ hRA ha12) hR'
  rw [tm_tsubst_cons, tm_tsubst_cons, ← tm_eval_tsubst1, ← tm_eval_tsubst1] at hfl12
  refine (semTyAt_valid hR).coh_exp_step_left hfl12 fun τ => ?_
  rw [tm_eval_tsubst1]
  simp only [Tm.dsubst, Tm.tsubst, Tm.tsubst1_dsubst]
  exact Steps.single (.pushoutRec_inlP _ _ _ _ _)

theorem tmEqOk_pushoutRec_inrP {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {B : Ty d n} {M : Ty d (n + 1)} {fl fr : Tm d (n + 1)} {fg : Tm (d + 1) (n + 1)} {b : Tm d n}
    (hB : TyOk S Φ Γ B)
    (hfr : TermOk S Φ (.snoc Γ B) fr (M.tsubst TSub.inrPSub))
    (hb : TermOk S Φ Γ b B) :
    TmEqOk S Φ Γ (.pushoutRec M fl fr fg (.inrP b)) (fr.tsubst1 b) (M.tsubst1 (.inrP b)) := by
  obtain ⟨lB, hB'⟩ := hB
  intro k ρ σ1 σ2 hΦ hΓ lR R hR
  obtain ⟨RB, hRB⟩ := hB' hΦ hΓ
  have hb12 := hb hΦ hΓ hRB
  have hR' : SemTyAt S lR
      (((M.tsubst TSub.inrPSub).dsubst ρ).tsubst (tsubCons ((b.dsubst ρ).tsubst σ1) σ1))
      (((M.tsubst TSub.inrPSub).dsubst ρ).tsubst (tsubCons ((b.dsubst ρ).tsubst σ2) σ2)) R := by
    rw [ty_eval_inrPSub, ty_eval_inrPSub]
    simpa only [ty_eval_tsubst1, Tm.dsubst, Tm.tsubst] using hR
  have hfr12 := hfr hΦ (ctxRel_snoc_ext hΓ hRB hb12) hR'
  rw [tm_tsubst_cons, tm_tsubst_cons, ← tm_eval_tsubst1, ← tm_eval_tsubst1] at hfr12
  refine (semTyAt_valid hR).coh_exp_step_left hfr12 fun τ => ?_
  rw [tm_eval_tsubst1]
  simp only [Tm.dsubst, Tm.tsubst, Tm.tsubst1_dsubst]
  exact Steps.single (.pushoutRec_inrP _ _ _ _ _)

set_option maxHeartbeats 800000 in
theorem tmEqOk_pushoutRec_glueP {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B C : Ty d n} {f g : Tm d n} {M : Ty d (n + 1)}
    {fl fr : Tm d (n + 1)} {fg : Tm (d + 1) (n + 1)} {c : Tm d n} (r : Dim d)
    (hA : TyOk S Φ Γ A) (hB : TyOk S Φ Γ B) (hC : TyOk S Φ Γ C)
    (hf : TermOk S Φ Γ f (.pi C A.tshift)) (hg : TermOk S Φ Γ g (.pi C B.tshift))
    (hM : TyOk S Φ (.snoc Γ (.pushout A B C f g)) M)
    (hfg : TermOk S Φ.dshift (.snoc Γ.dshift C.dshift) fg (M.dshift.tsubst (TSub.gluePSub f g)))
    (hfg0 : TmEqOk S Φ (.snoc Γ C) (fg.dsubst1 .zero) (fl.tsubst (TSub.appVarSub f))
      ((M.tsubst TSub.inlPSub).tsubst (TSub.appVarSub f)))
    (hfg1 : TmEqOk S Φ (.snoc Γ C) (fg.dsubst1 .one) (fr.tsubst (TSub.appVarSub g))
      ((M.tsubst TSub.inrPSub).tsubst (TSub.appVarSub g)))
    (hc : TermOk S Φ Γ c C) :
    TmEqOk S Φ Γ (.pushoutRec M fl fr fg (.glueP f g c r)) ((fg.dsubst1 r).tsubst1 c)
      (M.tsubst1 (.glueP f g c r)) := by
  obtain ⟨lP, hP⟩ := tyEqOk_pushout hA hB hC hf hg
  obtain ⟨lM, hM'⟩ := hM
  intro k ρ σ1 σ2 hΦ hΓ lR R hR
  have hRv := semTyAt_valid hR
  obtain ⟨RP, hRP⟩ := hP hΦ hΓ
  obtain ⟨RA, RB, RC, hRA, hRB, hRC, hf12, hg12, rfl⟩ := semTyAt_pushout_inj hRP
  have hAv := semTyAt_valid hRA; have hBv := semTyAt_valid hRB; have hCv := semTyAt_valid hRC
  have hCA := perValid_arrow hCv hAv; have hCB := perValid_arrow hCv hBv
  have hc12 := hc hΦ hΓ hRC
  have hΦm : FaceSat (dsubExt ρ (r.subst ρ)) Φ.dshift := by
    rw [faceSat_dshift_iff, dsubExt_comp_shift]; exact hΦ
  have hΓm : CtxRel S (.snoc Γ.dshift C.dshift) (dsubExt ρ (r.subst ρ))
      (tsubCons ((c.dsubst ρ).tsubst σ1) σ1) (tsubCons ((c.dsubst ρ).tsubst σ2) σ2) :=
    ctxRel_snoc_ext (by rw [ctxRel_dshift_iff, dsubExt_comp_shift]; exact hΓ)
      (by simpa only [Ty.dshift, Ty.dsubst_comp, dsubExt_comp_shift] using hRC) hc12
  have hRm : SemTyAt S lR
      (((M.dshift.tsubst (TSub.gluePSub f g)).dsubst (dsubExt ρ (r.subst ρ))).tsubst
        (tsubCons ((c.dsubst ρ).tsubst σ1) σ1))
      (((M.dshift.tsubst (TSub.gluePSub f g)).dsubst (dsubExt ρ (r.subst ρ))).tsubst
        (tsubCons ((c.dsubst ρ).tsubst σ2) σ2)) R := by
    rw [ty_eval_gluePSub, ty_eval_gluePSub, dsubExt_comp_shift, dsubExt_zero]
    simpa only [ty_eval_tsubst1, Tm.dsubst, Tm.tsubst] using hR
  have hfgr := hfg hΦm hΓm hRm
  have hSubFG : ∀ (σ : TSub k 0 n),
      (fg.dsubst (dsubExt ρ (r.subst ρ))).tsubst (tsubCons ((c.dsubst ρ).tsubst σ) σ) =
      (((fg.dsubst1 r).tsubst1 c).dsubst ρ).tsubst σ := fun σ => by
    rw [tm_eval_tsubst1, tm_tsubst_cons, Tm.dsubst1, Tm.dsubst_comp, dsub_comp_single]
  rw [hSubFG σ1, hSubFG σ2] at hfgr
  refine hRv.coh_exp_left hfgr fun {p} τ => ?_
  have hΦτ := faceSat_mono τ hΦ
  have hΓτ := ctxRel_res τ hΓ
  have hRCτ : SemTyAt S lP ((C.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1))
      ((C.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2)) (RC.res τ) := by
    simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] using semTyAt_dsubst τ hRC
  have hRPτ : SemTyAt S lP
      (((Ty.pushout A B C f g).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1))
      (((Ty.pushout A B C f g).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2))
      ((PushoutPer S RA RB RC ((f.dsubst ρ).tsubst σ1) ((g.dsubst ρ).tsubst σ1)).res τ) := by
    simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] using semTyAt_dsubst τ hRP
  have hRτ : SemTyAt S lR
      (((M.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ1))).tsubst1
        (.glueP (((f.dsubst ρ).tsubst σ1).dsubst τ) (((g.dsubst ρ).tsubst σ1).dsubst τ)
                (((c.dsubst ρ).tsubst σ1).dsubst τ) ((r.subst ρ).subst τ)))
      (((M.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ2))).tsubst1
        (.glueP (((f.dsubst ρ).tsubst σ2).dsubst τ) (((g.dsubst ρ).tsubst σ2).dsubst τ)
                (((c.dsubst ρ).tsubst σ2).dsubst τ) ((r.subst ρ).subst τ)))
      (R.res τ) := by
    have h0 := semTyAt_dsubst τ hR
    rw [ty_eval_tsubst1, ty_eval_tsubst1, Ty.tsubst1_dsubst, Ty.tsubst1_dsubst] at h0
    simpa only [Tm.dsubst, Tm.tsubst, Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift] using h0
  cases hrt : (r.subst ρ).subst τ with
  | var j =>
    refine ⟨((((fg.dsubst (DSub.lift ρ)).tsubst (TSub.lift (TSub.dshift σ1))).dsubst (DSub.lift τ)).dsubst1 (.var j)).tsubst1
      (((c.dsubst ρ).tsubst σ1).dsubst τ), ?_, ?_⟩
    · simp only [Tm.dsubst, Tm.tsubst, hrt]
      exact Steps.single (.pushoutRec_glueP _ _ _ _ _ _ _ j)
    · have hM_eq : ((((fg.dsubst (DSub.lift ρ)).tsubst (TSub.lift (TSub.dshift σ1))).dsubst (DSub.lift τ)).dsubst1 (.var j)).tsubst1
          (((c.dsubst ρ).tsubst σ1).dsubst τ) =
          ((((fg.dsubst1 r).tsubst1 c).dsubst ρ).tsubst σ1).dsubst τ := by
        rw [← hSubFG σ1, tm_eval_fg_dsubst1_tsubst1, Tm.tsubst1_dsubst, Tm.dsubst1_dsubst, hrt]
      rw [hM_eq]
      exact hRv.res τ (hRv.refl_left hfgr)
  | zero =>
    rw [hrt] at hRτ
    have hApp1 : RA.rel τ
        (.app (((f.dsubst ρ).tsubst σ1).dsubst τ) (((c.dsubst ρ).tsubst σ1).dsubst τ))
        (.app (((f.dsubst ρ).tsubst σ1).dsubst τ) (((c.dsubst ρ).tsubst σ1).dsubst τ)) := by
      have h0 := (hCA.refl_left hf12) τ (((c.dsubst ρ).tsubst σ1).dsubst τ) (((c.dsubst ρ).tsubst σ1).dsubst τ)
        (by rw [DSub.comp_id]; exact hCv.res τ (hCv.refl_left hc12))
      rwa [DSub.comp_id] at h0
    have hG0 : ((PushoutPer S RA RB RC ((f.dsubst ρ).tsubst σ1) ((g.dsubst ρ).tsubst σ1)).res τ).rel DSub.id
        (.glueP (((f.dsubst ρ).tsubst σ1).dsubst τ) (((g.dsubst ρ).tsubst σ1).dsubst τ)
                (((c.dsubst ρ).tsubst σ1).dsubst τ) .zero)
        (.inlP (.app (((f.dsubst ρ).tsubst σ1).dsubst τ) (((c.dsubst ρ).tsubst σ1).dsubst τ))) := by
      rw [CubPer.res_rel, DSub.id_comp]; exact glueP_zero_eq hAv hApp1
    obtain ⟨Rn, hRn⟩ := hM' hΦτ (ctxRel_snoc_ext (ctxRel_refl_left hΓτ) (semTyAt_refl_left hRPτ) hG0)
    rw [ty_tsubst_cons, ty_tsubst_cons] at hRn
    have hEq : Rn = R.res τ := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lM lR) hRn)
      (semTyAt_mono (Nat.le_max_right lM lR) (semTyAt_refl_left hRτ))
    subst hEq
    have hN : R.rel τ
        ((((fl.dsubst ρ).tsubst (TSub.lift σ1)).dsubst τ).tsubst1
          (.app (((f.dsubst ρ).tsubst σ1).dsubst τ) (((c.dsubst ρ).tsubst σ1).dsubst τ)))
        (((((fg.dsubst1 r).tsubst1 c).dsubst ρ).tsubst σ1).dsubst τ) := by
      have hΓc := ctxRel_snoc_ext (ctxRel_refl_left hΓτ) (semTyAt_refl_left hRCτ)
        (by simpa only [CubPer.res_rel, DSub.id_comp, DSub.comp_id] using hCv.res τ (hCv.refl_left hc12))
      have hTy : SemTyAt S lM
          ((((M.tsubst TSub.inlPSub).tsubst (TSub.appVarSub f)).dsubst (DSub.comp τ ρ)).tsubst
            (tsubCons (((c.dsubst ρ).tsubst σ1).dsubst τ) (TSub.dsubst τ σ1)))
          ((((M.tsubst TSub.inlPSub).tsubst (TSub.appVarSub f)).dsubst (DSub.comp τ ρ)).tsubst
            (tsubCons (((c.dsubst ρ).tsubst σ1).dsubst τ) (TSub.dsubst τ σ1)))
          (R.res τ) := by
        rw [ty_eval_appVarSub, ty_eval_inlPSub]
        simpa only [Tm.tsubst_dsubst_comm, Tm.dsubst_comp] using semTyAt_refl_right hRn
      have h0 := hfg0 hΦτ hΓc hTy
      rw [tm_eval_fg_dsubst1_const, tm_eval_appVarSub, Dim.subst_zero, CubPer.res_rel_id] at h0
      have hL0 : (((fg.dsubst (DSub.lift (DSub.comp τ ρ))).tsubst
          (TSub.lift (TSub.dshift (TSub.dsubst τ σ1)))).dsubst1 .zero).tsubst1 (((c.dsubst ρ).tsubst σ1).dsubst τ) =
          ((((fg.dsubst1 r).tsubst1 c).dsubst ρ).tsubst σ1).dsubst τ := by
        rw [← hSubFG σ1, tm_eval_fg_dsubst1_tsubst1, Tm.tsubst1_dsubst, Tm.dsubst1_dsubst, hrt]
        simp only [Tm.tsubst_dsubst_comm, Tm.dsubst_comp, DSub.lift_comp, TSub.dsubst_lift,
          tsub_dsubst_lift_dshift_p]
      have hR0 : ((fl.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ1))).tsubst1
            (.app ((f.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1)) (((c.dsubst ρ).tsubst σ1).dsubst τ)) =
          (((fl.dsubst ρ).tsubst (TSub.lift σ1)).dsubst τ).tsubst1
            (.app (((f.dsubst ρ).tsubst σ1).dsubst τ) (((c.dsubst ρ).tsubst σ1).dsubst τ)) := by
        simp only [Tm.tsubst_dsubst_comm, Tm.dsubst_comp, TSub.dsubst_lift]
      rw [hL0, hR0] at h0
      exact hRv.sym h0
    refine ⟨_, ?_, hN⟩
    simp only [Tm.dsubst, Tm.tsubst, hrt]
    exact (steps_pushoutRec (Steps.single (.glueP_zero _ _ _))).trans (Steps.single (.pushoutRec_inlP _ _ _ _ _))
  | one =>
    rw [hrt] at hRτ
    have hApp1 : RB.rel τ
        (.app (((g.dsubst ρ).tsubst σ1).dsubst τ) (((c.dsubst ρ).tsubst σ1).dsubst τ))
        (.app (((g.dsubst ρ).tsubst σ1).dsubst τ) (((c.dsubst ρ).tsubst σ1).dsubst τ)) := by
      have h0 := (hCB.refl_left hg12) τ (((c.dsubst ρ).tsubst σ1).dsubst τ) (((c.dsubst ρ).tsubst σ1).dsubst τ)
        (by rw [DSub.comp_id]; exact hCv.res τ (hCv.refl_left hc12))
      rwa [DSub.comp_id] at h0
    have hG1 : ((PushoutPer S RA RB RC ((f.dsubst ρ).tsubst σ1) ((g.dsubst ρ).tsubst σ1)).res τ).rel DSub.id
        (.glueP (((f.dsubst ρ).tsubst σ1).dsubst τ) (((g.dsubst ρ).tsubst σ1).dsubst τ)
                (((c.dsubst ρ).tsubst σ1).dsubst τ) .one)
        (.inrP (.app (((g.dsubst ρ).tsubst σ1).dsubst τ) (((c.dsubst ρ).tsubst σ1).dsubst τ))) := by
      rw [CubPer.res_rel, DSub.id_comp]; exact glueP_one_eq hBv hApp1
    obtain ⟨Rs, hRs⟩ := hM' hΦτ (ctxRel_snoc_ext (ctxRel_refl_left hΓτ) (semTyAt_refl_left hRPτ) hG1)
    rw [ty_tsubst_cons, ty_tsubst_cons] at hRs
    have hEq : Rs = R.res τ := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lM lR) hRs)
      (semTyAt_mono (Nat.le_max_right lM lR) (semTyAt_refl_left hRτ))
    subst hEq
    have hS : R.rel τ
        ((((fr.dsubst ρ).tsubst (TSub.lift σ1)).dsubst τ).tsubst1
          (.app (((g.dsubst ρ).tsubst σ1).dsubst τ) (((c.dsubst ρ).tsubst σ1).dsubst τ)))
        (((((fg.dsubst1 r).tsubst1 c).dsubst ρ).tsubst σ1).dsubst τ) := by
      have hΓc := ctxRel_snoc_ext (ctxRel_refl_left hΓτ) (semTyAt_refl_left hRCτ)
        (by simpa only [CubPer.res_rel, DSub.id_comp, DSub.comp_id] using hCv.res τ (hCv.refl_left hc12))
      have hTy : SemTyAt S lM
          ((((M.tsubst TSub.inrPSub).tsubst (TSub.appVarSub g)).dsubst (DSub.comp τ ρ)).tsubst
            (tsubCons (((c.dsubst ρ).tsubst σ1).dsubst τ) (TSub.dsubst τ σ1)))
          ((((M.tsubst TSub.inrPSub).tsubst (TSub.appVarSub g)).dsubst (DSub.comp τ ρ)).tsubst
            (tsubCons (((c.dsubst ρ).tsubst σ1).dsubst τ) (TSub.dsubst τ σ1)))
          (R.res τ) := by
        rw [ty_eval_appVarSub, ty_eval_inrPSub]
        simpa only [Tm.tsubst_dsubst_comm, Tm.dsubst_comp] using semTyAt_refl_right hRs
      have h0 := hfg1 hΦτ hΓc hTy
      rw [tm_eval_fg_dsubst1_const, tm_eval_appVarSub, Dim.subst_one, CubPer.res_rel_id] at h0
      have hL0 : (((fg.dsubst (DSub.lift (DSub.comp τ ρ))).tsubst
          (TSub.lift (TSub.dshift (TSub.dsubst τ σ1)))).dsubst1 .one).tsubst1 (((c.dsubst ρ).tsubst σ1).dsubst τ) =
          ((((fg.dsubst1 r).tsubst1 c).dsubst ρ).tsubst σ1).dsubst τ := by
        rw [← hSubFG σ1, tm_eval_fg_dsubst1_tsubst1, Tm.tsubst1_dsubst, Tm.dsubst1_dsubst, hrt]
        simp only [Tm.tsubst_dsubst_comm, Tm.dsubst_comp, DSub.lift_comp, TSub.dsubst_lift,
          tsub_dsubst_lift_dshift_p]
      have hR0 : ((fr.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ1))).tsubst1
            (.app ((g.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1)) (((c.dsubst ρ).tsubst σ1).dsubst τ)) =
          (((fr.dsubst ρ).tsubst (TSub.lift σ1)).dsubst τ).tsubst1
            (.app (((g.dsubst ρ).tsubst σ1).dsubst τ) (((c.dsubst ρ).tsubst σ1).dsubst τ)) := by
        simp only [Tm.tsubst_dsubst_comm, Tm.dsubst_comp, TSub.dsubst_lift]
      rw [hL0, hR0] at h0
      exact hRv.sym h0
    refine ⟨_, ?_, hS⟩
    simp only [Tm.dsubst, Tm.tsubst, hrt]
    exact (steps_pushoutRec (Steps.single (.glueP_one _ _ _))).trans (Steps.single (.pushoutRec_inrP _ _ _ _ _))

set_option maxHeartbeats 1200000 in
theorem tmEqOk_pushoutRec_fhcom {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B C : Ty d n} {f g : Tm d n} {M : Ty d (n + 1)}
    {fl fr : Tm d (n + 1)} {fg : Tm (d + 1) (n + 1)}
    {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {a : Tm d n}
    (hA : TyOk S Φ Γ A) (hB : TyOk S Φ Γ B) (hC : TyOk S Φ Γ C)
    (hf : TermOk S Φ Γ f (.pi C A.tshift)) (hg : TermOk S Φ Γ g (.pi C B.tshift))
    (hM : TyOk S Φ (.snoc Γ (.pushout A B C f g)) M)
    (hfl : TermOk S Φ (.snoc Γ A) fl (M.tsubst TSub.inlPSub))
    (hfr : TermOk S Φ (.snoc Γ B) fr (M.tsubst TSub.inrPSub))
    (hfg : TermOk S Φ.dshift (.snoc Γ.dshift C.dshift) fg (M.dshift.tsubst (TSub.gluePSub f g)))
    (hfg0 : TmEqOk S Φ (.snoc Γ C) (fg.dsubst1 .zero) (fl.tsubst (TSub.appVarSub f))
      ((M.tsubst TSub.inlPSub).tsubst (TSub.appVarSub f)))
    (hfg1 : TmEqOk S Φ (.snoc Γ C) (fg.dsubst1 .one) (fr.tsubst (TSub.appVarSub g))
      ((M.tsubst TSub.inrPSub).tsubst (TSub.appVarSub g)))
    (ht : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift t (.pushout A.dshift B.dshift C.dshift f.dshift g.dshift))
    (ha : TermOk S Φ Γ a (.pushout A B C f g))
    (hbd : TmEqOk S (φ :: Φ) Γ (t.dsubst1 r) a (.pushout A B C f g)) :
    TmEqOk S Φ Γ (.pushoutRec M fl fr fg (.fhcom (.pushout A B C f g) r r' φ t a))
      (pushoutRecFhcomReduct A B C f g M fl fr fg r r' φ t a)
      (M.tsubst1 (.fhcom (.pushout A B C f g) r r' φ t a)) := by
  obtain ⟨lP, hP⟩ := tyEqOk_pushout hA hB hC hf hg
  obtain ⟨lM, hM'⟩ := hM
  intro k ρ σ1 σ2 hΦ hΓ lR R hR
  obtain ⟨RP, hRP⟩ := hP hΦ hΓ
  obtain ⟨RA, RB, RC, hRA, hRB, hRC, hf12, hg12, rfl⟩ := semTyAt_pushout_inj hRP
  have hAv := semTyAt_valid hRA; have hBv := semTyAt_valid hRB; have hCv := semTyAt_valid hRC
  let A1' : Ty k 0 := (A.dsubst ρ).tsubst σ1; let A2' : Ty k 0 := (A.dsubst ρ).tsubst σ2
  let B1' : Ty k 0 := (B.dsubst ρ).tsubst σ1; let B2' : Ty k 0 := (B.dsubst ρ).tsubst σ2
  let C1' : Ty k 0 := (C.dsubst ρ).tsubst σ1; let C2' : Ty k 0 := (C.dsubst ρ).tsubst σ2
  let f1' : Tm k 0 := (f.dsubst ρ).tsubst σ1; let f2' : Tm k 0 := (f.dsubst ρ).tsubst σ2
  let g1' : Tm k 0 := (g.dsubst ρ).tsubst σ1; let g2' : Tm k 0 := (g.dsubst ρ).tsubst σ2
  have hf11 : (ArrowPer RC RA).rel DSub.id f1' f1' := (perValid_arrow hCv hAv).refl_left hf12
  have hg11 : (ArrowPer RC RB).rel DSub.id g1' g1' := (perValid_arrow hCv hBv).refl_left hg12
  let M1' : Ty k 1 := (M.dsubst ρ).tsubst (TSub.lift σ1)
  let M2' : Ty k 1 := (M.dsubst ρ).tsubst (TSub.lift σ2)
  let fl1' : Tm k 1 := (fl.dsubst ρ).tsubst (TSub.lift σ1)
  let fl2' : Tm k 1 := (fl.dsubst ρ).tsubst (TSub.lift σ2)
  let fr1' : Tm k 1 := (fr.dsubst ρ).tsubst (TSub.lift σ1)
  let fr2' : Tm k 1 := (fr.dsubst ρ).tsubst (TSub.lift σ2)
  let fg1' : Tm (k + 1) 1 := (fg.dsubst (DSub.lift ρ)).tsubst (TSub.lift (TSub.dshift σ1))
  let fg2' : Tm (k + 1) 1 := (fg.dsubst (DSub.lift ρ)).tsubst (TSub.lift (TSub.dshift σ2))
  let t1 : Tm (k + 1) 0 := (t.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1)
  let t2 : Tm (k + 1) 0 := (t.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)
  let a1 : Tm k 0 := (a.dsubst ρ).tsubst σ1
  let a2 : Tm k 0 := (a.dsubst ρ).tsubst σ2
  let rk : Dim k := r.subst ρ
  let rk' : Dim k := r'.subst ρ
  let φk : Cof k := φ.dsubst ρ
  have ha12 : PushoutRel S RA RB RC f1' g1' DSub.id a1 a2 := ha hΦ hΓ hRP
  have ht12 : ∀ {p : Nat} (τ : DSub p k) (s : Dim p), CofSat τ φk →
      PushoutRel S RA RB RC f1' g1' (DSub.comp τ DSub.id) (t1.dsubst (dsubExt τ s)) (t2.dsubst (dsubExt τ s)) := by
    intro p τ s hτ
    have hΦ' : FaceSat (dsubExt (DSub.comp τ ρ) s) (φ.dshift :: Φ.dshift) := by
      refine faceSat_cons ?_ fun ψ hψ => ?_
      · rw [Cof.dshift, cofSat_dsubst, dsubExt_comp_shift]; rwa [cofSat_dsubst] at hτ
      · obtain ⟨χ, hχ, rfl⟩ := List.mem_map.mp hψ
        rw [Cof.dshift, cofSat_dsubst, dsubExt_comp_shift]
        exact faceSat_mono τ hΦ χ hχ
    have hΓ' : CtxRel S Γ.dshift (dsubExt (DSub.comp τ ρ) s) (TSub.dsubst τ σ1) (TSub.dsubst τ σ2) := by
      rw [ctxRel_dshift_iff, dsubExt_comp_shift]; exact ctxRel_res τ hΓ
    have hPτ : SemTyAt S lP
        (((Ty.pushout A.dshift B.dshift C.dshift f.dshift g.dshift).dsubst (dsubExt (DSub.comp τ ρ) s)).tsubst (TSub.dsubst τ σ1))
        (((Ty.pushout A.dshift B.dshift C.dshift f.dshift g.dshift).dsubst (dsubExt (DSub.comp τ ρ) s)).tsubst (TSub.dsubst τ σ2))
        ((PushoutPer S RA RB RC f1' g1').res τ) := by
      have h0 := semTyAt_dsubst τ hRP
      simp only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] at h0
      simpa only [Ty.dsubst, Ty.tsubst, Ty.dshift, Tm.dshift, Ty.dsubst_comp, Tm.dsubst_comp,
        dsubExt_comp_shift] using h0
    have h0 := ht hΦ' hΓ' hPτ
    have hE : ∀ (σ : TSub k 0 n),
        (t.dsubst (dsubExt (DSub.comp τ ρ) s)).tsubst (TSub.dsubst τ σ) =
        ((t.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ)).dsubst (dsubExt τ s) := fun σ => by
      rw [Tm.tsubst_dsubst_comm, Tm.dsubst_comp, dsubExt_comp_lift]
      congr 1; funext x
      simp only [TSub.dsubst, TSub.dshift, Tm.dsubst_comp, dsub_dsubExt_comp_shift]
    rw [hE σ1, hE σ2, CubPer.res_rel, DSub.id_comp] at h0
    rwa [DSub.comp_id]
  have hbd1 : ∀ {p : Nat} (τ : DSub p k), CofSat τ φk →
      PushoutRel S RA RB RC f1' g1' (DSub.comp τ DSub.id) ((t1.dsubst1 rk).dsubst τ) (a1.dsubst τ) := by
    intro p τ hτ
    have hΦτ : FaceSat (DSub.comp τ ρ) (φ :: Φ) :=
      faceSat_cons (by rwa [cofSat_dsubst] at hτ) (faceSat_mono τ hΦ)
    have hPτ : SemTyAt S lP
        (((Ty.pushout A B C f g).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1))
        (((Ty.pushout A B C f g).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1))
        ((PushoutPer S RA RB RC f1' g1').res τ) := by
      simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] using semTyAt_dsubst τ (semTyAt_refl_left hRP)
    have h0 := hbd hΦτ (ctxRel_refl_left (ctxRel_res τ hΓ)) hPτ
    have hL : ((t.dsubst1 r).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1) =
        (t1.dsubst1 rk).dsubst τ := by
      rw [tm_eval_dsubst1, Tm.dsubst1_dsubst, Tm.tsubst_dsubst_comm, Tm.dsubst_comp,
        DSub.lift_comp, tsub_dsubst_lift_dshift_p, ← Dim.subst_comp]
    have hR0 : (a.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1) = a1.dsubst τ := by
      rw [Tm.tsubst_dsubst_comm, Tm.dsubst_comp]
    rw [hL, hR0, CubPer.res_rel, DSub.id_comp] at h0
    rwa [DSub.comp_id]
  let fill1 : Tm (k + 1) 0 := fhcomFill (.pushout A1' B1' C1' f1' g1') rk φk t1 a1
  let fill2 : Tm (k + 1) 0 := fhcomFill (.pushout A2' B2' C2' f2' g2') rk φk t2 a2
  have hFill : PushoutRel S RA RB RC f1' g1' (DSub.comp DSub.shift DSub.id) fill1 fill2 :=
    fhcomFill_pushout_ok hAv hBv hCv (fun _ => Iff.rfl) ht12 ha12 hbd1
  have hΦsh := faceSat_mono DSub.shift hΦ
  have hΓsh := ctxRel_res DSub.shift hΓ
  have hRPsh : SemTyAt S lP
      (((Ty.pushout A B C f g).dsubst (DSub.comp DSub.shift ρ)).tsubst (TSub.dsubst DSub.shift σ1))
      (((Ty.pushout A B C f g).dsubst (DSub.comp DSub.shift ρ)).tsubst (TSub.dsubst DSub.shift σ2))
      ((PushoutPer S RA RB RC f1' g1').res DSub.shift) := by
    simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] using semTyAt_dsubst DSub.shift hRP
  obtain ⟨RM_line, hM_line⟩ := hM' hΦsh (ctxRel_snoc_ext hΓsh hRPsh
    (by rw [CubPer.res_rel, DSub.id_comp]; rwa [DSub.comp_id] at hFill))
  have hLineEq : ∀ (σ : TSub k 0 n) (u : Tm (k + 1) 0),
      (M.dsubst (DSub.comp DSub.shift ρ)).tsubst (tsubCons u (TSub.dsubst DSub.shift σ)) =
      ((M.dsubst ρ).tsubst (TSub.lift σ)).dshift.tsubst1 u := fun σ u => by
    rw [ty_tsubst_cons, Ty.dshift, Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift]
  rw [hLineEq σ1 fill1, hLineEq σ2 fill2] at hM_line
  have hRMv := semTyAt_valid hM_line
  have hRM_r' : RM_line.res (DSub.single rk') = R := by
    have h0 := semTyAt_dsubst (DSub.single rk') hM_line
    simp only [Ty.tsubst1_dsubst, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id] at h0
    rw [← Tm.dsubst1, ← Tm.dsubst1, fhcomFill_pushout_dsubst1, fhcomFill_pushout_dsubst1] at h0
    rw [ty_eval_tsubst1, ty_eval_tsubst1] at hR
    exact semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lM lR) h0)
      (semTyAt_mono (Nat.le_max_right lM lR) hR)
  have hTube12 : ∀ {p : Nat} (τ : DSub p k), CofSat τ φk →
      RM_line.rel (DSub.lift τ)
        ((Tm.pushoutRec M1'.dshift fl1'.dshift fr1'.dshift (fg1'.dsubst DSub.wk1) t1).dsubst (DSub.lift τ))
        ((Tm.pushoutRec M2'.dshift fl2'.dshift fr2'.dshift (fg2'.dsubst DSub.wk1) t2).dsubst (DSub.lift τ)) := by
    intro p τ hτ
    have hθ : PushoutRel S RA RB RC f1' g1' (DSub.comp (DSub.comp DSub.shift τ) DSub.id)
        (t1.dsubst (DSub.lift τ)) (t2.dsubst (DSub.lift τ)) := by
      rw [← dsubExt_shift_var0_p τ]
      exact ht12 (DSub.comp DSub.shift τ) (.var 0) (cofSat_mono DSub.shift τ φk hτ)
    have hLineτ : SemTyAt S lM
        ((M1'.dshift.dsubst (DSub.lift τ)).tsubst1 (fill1.dsubst (DSub.lift τ)))
        ((M2'.dshift.dsubst (DSub.lift τ)).tsubst1 (fill2.dsubst (DSub.lift τ)))
        (RM_line.res (DSub.lift τ)) := by
      simpa only [Ty.tsubst1_dsubst] using semTyAt_dsubst (DSub.lift τ) hM_line
    have hFill1_t1 : PushoutRel S RA RB RC f1' g1' (DSub.comp (DSub.lift τ) (DSub.comp DSub.shift DSub.id))
        (fill1.dsubst (DSub.lift τ)) (t1.dsubst (DSub.lift τ)) :=
      fhcomFill_pushout_face hAv hBv hCv τ hτ
        (fun σ s => by
          have h0 := ht12 (DSub.comp σ τ) s (cofSat_mono σ τ φk hτ)
          rw [← DSub.comp_assoc] at h0; exact h0.refl_left)
        (fun σ => by
          have h0 := hbd1 (DSub.comp σ τ) (cofSat_mono σ τ φk hτ)
          rw [← DSub.comp_assoc] at h0; exact h0)
    have hbd2 : ∀ {q : Nat} (σ : DSub q k), CofSat σ φk →
        PushoutRel S RA RB RC f1' g1' (DSub.comp σ DSub.id) ((t2.dsubst1 rk).dsubst σ) (a2.dsubst σ) := fun σ hσ => by
      have ht_r : PushoutRel S RA RB RC f1' g1' (DSub.comp σ DSub.id) ((t1.dsubst1 rk).dsubst σ) ((t2.dsubst1 rk).dsubst σ) := by
        have h0 := ht12 σ (rk.subst σ) hσ
        simpa only [Tm.dsubst1_dsubst, Tm.dsubst1, Tm.dsubst_comp, dsubExt, dsub_single_comp_lift] using h0
      exact ht_r.sym.trans ((hbd1 σ hσ).trans (ha12.res hAv hBv hCv σ))
    have hFill2_t2 : PushoutRel S RA RB RC f1' g1' (DSub.comp (DSub.lift τ) (DSub.comp DSub.shift DSub.id))
        (fill2.dsubst (DSub.lift τ)) (t2.dsubst (DSub.lift τ)) :=
      fhcomFill_pushout_face hAv hBv hCv τ hτ
        (fun σ s => by
          have h0 := ht12 (DSub.comp σ τ) s (cofSat_mono σ τ φk hτ)
          rw [← DSub.comp_assoc] at h0; exact h0.refl_right)
        (fun σ => by
          have h0 := hbd2 (DSub.comp σ τ) (cofSat_mono σ τ φk hτ)
          rw [← DSub.comp_assoc] at h0; exact h0)
    have hSubId : DSub.comp (DSub.lift τ) (DSub.comp DSub.shift DSub.id) =
        DSub.comp (DSub.comp DSub.shift τ) DSub.id := by
      rw [DSub.comp_assoc, DSub.shift_lift]
    rw [hSubId] at hFill1_t1 hFill2_t2
    have hΦt := faceSat_mono (DSub.comp DSub.shift τ) hΦ
    have hΓt := ctxRel_res (DSub.comp DSub.shift τ) hΓ
    have hRAt : SemTyAt S lP ((A.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst (TSub.dsubst (DSub.comp DSub.shift τ) σ1))
        ((A.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst (TSub.dsubst (DSub.comp DSub.shift τ) σ2))
        (RA.res (DSub.comp (DSub.comp DSub.shift τ) DSub.id)) := by
      simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, DSub.comp_id] using semTyAt_dsubst (DSub.comp DSub.shift τ) hRA
    have hRBt : SemTyAt S lP ((B.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst (TSub.dsubst (DSub.comp DSub.shift τ) σ1))
        ((B.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst (TSub.dsubst (DSub.comp DSub.shift τ) σ2))
        (RB.res (DSub.comp (DSub.comp DSub.shift τ) DSub.id)) := by
      simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, DSub.comp_id] using semTyAt_dsubst (DSub.comp DSub.shift τ) hRB
    have hRCt : SemTyAt S lP ((C.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst (TSub.dsubst (DSub.comp DSub.shift τ) σ1))
        ((C.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst (TSub.dsubst (DSub.comp DSub.shift τ) σ2))
        (RC.res (DSub.comp (DSub.comp DSub.shift τ) DSub.id)) := by
      simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, DSub.comp_id] using semTyAt_dsubst (DSub.comp DSub.shift τ) hRC
    have hRPt : SemTyAt S lP
        (((Ty.pushout A B C f g).dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst (TSub.dsubst (DSub.comp DSub.shift τ) σ1))
        (((Ty.pushout A B C f g).dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst (TSub.dsubst (DSub.comp DSub.shift τ) σ2))
        ((PushoutPer S RA RB RC f1' g1').res (DSub.comp (DSub.comp DSub.shift τ) DSub.id)) := by
      simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, DSub.comp_id] using semTyAt_dsubst (DSub.comp DSub.shift τ) hRP
    have hM_eq : ∀ (σ : TSub k 0 n),
        ((M.dsubst ρ).tsubst (TSub.lift σ)).dshift.dsubst (DSub.lift τ) =
        (M.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst
          (TSub.lift (TSub.dsubst (DSub.comp DSub.shift τ) σ)) := fun σ => by
      rw [Ty.dshift, Ty.tsubst_dsubst_comm, Ty.tsubst_dsubst_comm, Ty.dsubst_comp, Ty.dsubst_comp,
        tsub_dsubst_comp_p, DSub.shift_lift, TSub.dsubst_lift]
    rw [hM_eq σ1, hM_eq σ2] at hLineτ
    obtain ⟨Rt1, hRt1⟩ := hM' hΦt (ctxRel_snoc_ext (ctxRel_refl_left hΓt) (semTyAt_refl_left hRPt)
      (by rw [CubPer.res_rel, DSub.id_comp]; exact hFill1_t1))
    rw [ty_tsubst_cons, ty_tsubst_cons] at hRt1
    have hEq1 : Rt1 = RM_line.res (DSub.lift τ) := semTyAt_unique_left hRt1 hLineτ
    subst hEq1
    obtain ⟨Rt2, hRt2⟩ := hM' hΦt (ctxRel_snoc_ext (ctxRel_refl_right hΓt) (semTyAt_refl_right hRPt)
      (by rw [CubPer.res_rel, DSub.id_comp]; exact hFill2_t2))
    rw [ty_tsubst_cons, ty_tsubst_cons] at hRt2
    have hEq2 : Rt2 = RM_line.res (DSub.lift τ) := semTyAt_unique_mid (semTyAt_sym hRt2) (semTyAt_sym hLineτ)
    subst hEq2
    have hT12Ty : SemTyAt S lM
        (((M.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst
          (TSub.lift (TSub.dsubst (DSub.comp DSub.shift τ) σ1))).tsubst1 (t1.dsubst (DSub.lift τ)))
        (((M.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst
          (TSub.lift (TSub.dsubst (DSub.comp DSub.shift τ) σ2))).tsubst1 (t2.dsubst (DSub.lift τ)))
        (RM_line.res (DSub.lift τ)) :=
      semTyAt_trans (semTyAt_sym hRt1) (semTyAt_trans hLineτ hRt2)
    have hf10t : (ArrowPer RC RA).rel (DSub.comp (DSub.comp DSub.shift τ) DSub.id)
        ((f.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst (TSub.dsubst (DSub.comp DSub.shift τ) σ1))
        (f1'.dsubst (DSub.comp (DSub.comp DSub.shift τ) DSub.id)) := by
      intro _ q a1 a2 ha
      simpa only [Tm.tsubst_dsubst_comm, Tm.dsubst_comp, tsub_dsubst_comp_p, DSub.comp_assoc,
        DSub.comp_id, f1'] using
        hf11 (DSub.comp q (DSub.comp DSub.shift τ)) a1 a2 (by simpa only [DSub.comp_id] using ha)
    have hg10t : (ArrowPer RC RB).rel (DSub.comp (DSub.comp DSub.shift τ) DSub.id)
        ((g.dsubst (DSub.comp (DSub.comp DSub.shift τ) ρ)).tsubst (TSub.dsubst (DSub.comp DSub.shift τ) σ1))
        (g1'.dsubst (DSub.comp (DSub.comp DSub.shift τ) DSub.id)) := by
      intro _ q a1 a2 ha
      simpa only [Tm.tsubst_dsubst_comm, Tm.dsubst_comp, tsub_dsubst_comp_p, DSub.comp_assoc,
        DSub.comp_id, g1'] using
        hg11 (DSub.comp q (DSub.comp DSub.shift τ)) a1 a2 (by simpa only [DSub.comp_id] using ha)
    have hCall := pushoutRec_ind_ok hAv hBv hCv hθ hA hB hC hf hg ⟨lM, hM'⟩ hfl hfr hfg hfg0 hfg1
      (DSub.comp (DSub.comp DSub.shift τ) ρ)
      (TSub.dsubst (DSub.comp DSub.shift τ) σ1)
      (TSub.dsubst (DSub.comp DSub.shift τ) σ2)
      hΦt hΓt hRAt hRBt hRCt hf10t hg10t hT12Ty
    rw [CubPer.res_rel_id] at hCall
    simpa only [M1', M2', fl1', fl2', fr1', fr2', fg1', fg2', pushoutRec_dshift_dsubst_lift] using hCall
  have hCap12 : RM_line.rel (DSub.single rk) (.pushoutRec M1' fl1' fr1' fg1' a1) (.pushoutRec M2' fl2' fr2' fg2' a2) := by
    have hLine_r : SemTyAt S lM (M1'.tsubst1 (fill1.dsubst1 rk)) (M2'.tsubst1 (fill2.dsubst1 rk))
        (RM_line.res (DSub.single rk)) := by
      simpa only [Ty.tsubst1_dsubst, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id] using
        semTyAt_dsubst (DSub.single rk) hM_line
    obtain ⟨Ra1, hRa1⟩ := hM' hΦ (ctxRel_snoc_ext (ctxRel_refl_left hΓ) (semTyAt_refl_left hRP)
      (fhcomFill_pushout_at_r hAv hBv hCv ha12.refl_left))
    rw [ty_tsubst_cons, ty_tsubst_cons] at hRa1
    have hEq1 : Ra1 = RM_line.res (DSub.single rk) := semTyAt_unique_left hRa1 hLine_r
    subst hEq1
    obtain ⟨Ra2, hRa2⟩ := hM' hΦ (ctxRel_snoc_ext (ctxRel_refl_right hΓ) (semTyAt_refl_right hRP)
      (fhcomFill_pushout_at_r hAv hBv hCv ha12.refl_right))
    rw [ty_tsubst_cons, ty_tsubst_cons] at hRa2
    have hEq2 : Ra2 = RM_line.res (DSub.single rk) := semTyAt_unique_mid (semTyAt_sym hRa2) (semTyAt_sym hLine_r)
    subst hEq2
    have hMa : SemTyAt S lM (M1'.tsubst1 a1) (M2'.tsubst1 a2) (RM_line.res (DSub.single rk)) :=
      semTyAt_trans (semTyAt_sym hRa1) (semTyAt_trans hLine_r hRa2)
    have hCall := pushoutRec_ind_ok hAv hBv hCv ha12 hA hB hC hf hg ⟨lM, hM'⟩ hfl hfr hfg hfg0 hfg1
      ρ σ1 σ2 hΦ hΓ (by rwa [CubPer.res_id]) (by rwa [CubPer.res_id]) (by rwa [CubPer.res_id])
      (by intro _ q a1 a2 ha; rw [Tm.dsubst_id]; exact hf11 q a1 a2 ha)
      (by intro _ q a1 a2 ha; rw [Tm.dsubst_id]; exact hg11 q a1 a2 ha) hMa
    simpa only [CubPer.res_rel_id] using hCall
  have hCompat1 : ∀ {p : Nat} (τ : DSub p k), CofSat τ φk →
      RM_line.rel (DSub.comp τ (DSub.single rk))
        (((Tm.pushoutRec M1'.dshift fl1'.dshift fr1'.dshift (fg1'.dsubst DSub.wk1) t1).dsubst1 rk).dsubst τ)
        ((Tm.pushoutRec M1' fl1' fr1' fg1' a1).dsubst τ) := by
    intro p τ hτ
    have hLine_rτ : SemTyAt S lM
        ((M1'.dsubst τ).tsubst1 ((fill1.dsubst1 rk).dsubst τ))
        ((M1'.dsubst τ).tsubst1 ((fill1.dsubst1 rk).dsubst τ))
        (RM_line.res (DSub.comp τ (DSub.single rk))) := by
      have h0 := semTyAt_dsubst (DSub.comp τ (DSub.single rk)) (semTyAt_refl_left hM_line)
      simpa only [Ty.tsubst1_dsubst, Ty.dshift, Ty.dsubst_comp, ← DSub.comp_assoc,
        DSub.single_shift, DSub.comp_id, Tm.dsubst1, Tm.dsubst_comp] using h0
    have hM1_eq : M1'.dsubst τ = (M.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ1)) := by
      simp only [M1', Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift]
    rw [hM1_eq] at hLine_rτ
    have hΦτ := faceSat_mono τ hΦ
    have hΓ1τ := ctxRel_refl_left (ctxRel_res τ hΓ)
    have hRA1τ : SemTyAt S lP ((A.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1))
        ((A.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1)) (RA.res (DSub.comp τ DSub.id)) := by
      simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, DSub.comp_id] using semTyAt_dsubst τ (semTyAt_refl_left hRA)
    have hRB1τ : SemTyAt S lP ((B.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1))
        ((B.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1)) (RB.res (DSub.comp τ DSub.id)) := by
      simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, DSub.comp_id] using semTyAt_dsubst τ (semTyAt_refl_left hRB)
    have hRC1τ : SemTyAt S lP ((C.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1))
        ((C.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1)) (RC.res (DSub.comp τ DSub.id)) := by
      simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, DSub.comp_id] using semTyAt_dsubst τ (semTyAt_refl_left hRC)
    have hRP1τ : SemTyAt S lP
        (((Ty.pushout A B C f g).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1))
        (((Ty.pushout A B C f g).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1))
        ((PushoutPer S RA RB RC f1' g1').res (DSub.comp τ DSub.id)) := by
      simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, DSub.comp_id] using semTyAt_dsubst τ (semTyAt_refl_left hRP)
    obtain ⟨Ra1, hRa1⟩ := hM' hΦτ (ctxRel_snoc_ext hΓ1τ hRP1τ
      (by rw [CubPer.res_rel, DSub.id_comp]; exact (fhcomFill_pushout_at_r (A := A1') (B := B1') (C := C1')
            (f0 := f1') (g0 := g1') (r := rk) (φ := φk) (t := t1) hAv hBv hCv ha12.refl_left).res hAv hBv hCv τ))
    rw [ty_tsubst_cons, ty_tsubst_cons] at hRa1
    have hEq1 : Ra1 = RM_line.res (DSub.comp τ (DSub.single rk)) := semTyAt_unique_left hRa1 hLine_rτ
    subst hEq1
    obtain ⟨Rta1, hRta1⟩ := hM' hΦτ (ctxRel_snoc_ext hΓ1τ hRP1τ
      (by rw [CubPer.res_rel, DSub.id_comp]; exact hbd1 τ hτ))
    rw [ty_tsubst_cons, ty_tsubst_cons] at hRta1
    have hEq2 : Rta1 = RM_line.res (DSub.comp τ (DSub.single rk)) :=
      semTyAt_unique_right hRta1 (semTyAt_refl_right hRa1)
    subst hEq2
    have hf10τ : (ArrowPer RC RA).rel (DSub.comp τ DSub.id)
        ((f.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1)) (f1'.dsubst (DSub.comp τ DSub.id)) := by
      intro _ q a1 a2 ha
      simpa only [Tm.tsubst_dsubst_comm, Tm.dsubst_comp, tsub_dsubst_comp_p, DSub.comp_assoc,
        DSub.comp_id, f1'] using
        hf11 (DSub.comp q τ) a1 a2 (by simpa only [DSub.comp_id] using ha)
    have hg10τ : (ArrowPer RC RB).rel (DSub.comp τ DSub.id)
        ((g.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1)) (g1'.dsubst (DSub.comp τ DSub.id)) := by
      intro _ q a1 a2 ha
      simpa only [Tm.tsubst_dsubst_comm, Tm.dsubst_comp, tsub_dsubst_comp_p, DSub.comp_assoc,
        DSub.comp_id, g1'] using
        hg11 (DSub.comp q τ) a1 a2 (by simpa only [DSub.comp_id] using ha)
    have hCall := pushoutRec_ind_ok hAv hBv hCv (hbd1 τ hτ) hA hB hC hf hg ⟨lM, hM'⟩ hfl hfr hfg hfg0 hfg1
      (DSub.comp τ ρ) (TSub.dsubst τ σ1) (TSub.dsubst τ σ1) hΦτ hΓ1τ hRA1τ hRB1τ hRC1τ hf10τ hg10τ hRta1
    rw [CubPer.res_rel_id] at hCall
    simpa only [pushoutRec_dshift_dsubst1, M1', fl1', fr1', fg1', pushoutRec_dsubst_eval] using hCall
  have hRed12 : RM_line.rel (DSub.single rk')
      (pushoutRecFhcomReduct A1' B1' C1' f1' g1' M1' fl1' fr1' fg1' rk rk' φk t1 a1)
      (pushoutRecFhcomReduct A2' B2' C2' f2' g2' M2' fl2' fr2' fg2' rk rk' φk t2 a2) :=
    KanTy.com hM_line (semTyAt_kanTy lM hM_line) rk rk' φk φk _ _ _ _ (fun _ => Iff.rfl) hTube12 hCap12 hCompat1
  have hFhcomStep := pushoutRec_fhcom_step_left (semTyAt_refl_left hM_line) hRed12
    (hRMv.refl_left hCap12) (fun τ hτ => hRMv.refl_left (hTube12 τ hτ)) hCompat1
  rw [← CubPer.res_rel_id, hRM_r'] at hFhcomStep
  simpa only [Tm.dsubst, Tm.tsubst, Ty.dsubst, Ty.tsubst, pushoutRecFhcomReduct_dsubst,
    pushoutRecFhcomReduct_tsubst, A1', A2', B1', B2', C1', C2', f1', f2', g1', g2',
    M1', M2', fl1', fl2', fr1', fr2', fg1', fg2', t1, t2, a1, a2, rk, rk', φk] using hFhcomStep

end Feijoa.Model
