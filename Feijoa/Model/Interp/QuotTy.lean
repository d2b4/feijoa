/-
Feijoa.Model.Interp.QuotTy
===========================
Semantic well-formedness and application unpackers for Set Quotient
(`Quot A R`, Fragment `F6a`) eliminator premise types (`quotInSub`, `quotEqTy`,
`quotSetTy`).
-/

import Feijoa.Model.Interp.Quot

namespace Feijoa.Model

open Feijoa.Syntax
open Feijoa.Rules

/-! ## 1. Substitution & Context Helpers -/

theorem tsub_dsubst_comp_q {p m k q n : Nat} (τ : DSub p m) (ρ : DSub m k) (σ : TSub k q n) :
    TSub.dsubst τ (TSub.dsubst ρ σ) = TSub.dsubst (DSub.comp τ ρ) σ := by
  funext x; exact Tm.dsubst_comp τ ρ (σ x)

theorem dsub_comp_single_eq_q {m k : Nat} (τ : DSub m k) {r r' : Dim k}
    (h : r.subst τ = r'.subst τ) :
    DSub.comp τ (DSub.single r) = DSub.comp τ (DSub.single r') := by
  funext x; refine Fin.cases ?_ (fun j => rfl) x
  simpa only [DSub.comp, DSub.single, Fin.cases_zero] using h

theorem dsubExt_shift_var0_q {m k : Nat} (τ : DSub m k) :
    dsubExt (DSub.comp DSub.shift τ) (.var 0) = DSub.lift τ := by
  funext x; refine Fin.cases rfl (fun j => ?_) x
  simp only [dsubExt, DSub.lift, DSub.comp, Fin.cases_succ, Dim.subst_comp,
    DSub.comp_assoc, DSub.single_shift, DSub.id_comp]

theorem tm_tren_succ_tsubst_single_q {k : Nat} (t x : Tm k 0) :
    (t.tren TRen.shift).tsubst (TSub.single x) = t := by
  rw [Tm.tsubst_tren]
  have h : (fun i : Fin 0 => TSub.single x (TRen.shift i)) = TSub.id := funext fun i => Fin.elim0 i
  rw [h, Tm.tsubst_id]

theorem tsub_dsubst_single_q {m k n : Nat} (θ : DSub m k) (t : Tm k n) :
    TSub.dsubst θ (TSub.single t) = TSub.single (t.dsubst θ) := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem ty_tshift_tsubst1_closed_q {k : Nat} (A : Ty k 0) (x : Tm k 0) :
    A.tshift.tsubst (TSub.single x) = A := by
  rw [Ty.tshift, Ty.tsubst_tren]
  have h : (fun i : Fin 0 => TSub.single x (TRen.shift i)) = TSub.id := funext fun i => Fin.elim0 i
  rw [h, Ty.tsubst_id]

theorem tyEqOk_tshift_q {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {B T1 T2 : Ty d n} (hT : TyEqOk S Φ Γ T1 T2) :
    TyEqOk S Φ (.snoc Γ B) T1.tshift T2.tshift := by
  obtain ⟨l, hT⟩ := hT
  refine ⟨l, fun hΦ hΓ => ?_⟩
  obtain ⟨R, hR⟩ := hT hΦ hΓ.1
  refine ⟨R, ?_⟩
  simp only [Ty.tshift, Ty.dsubst_tren_comm, Ty.tsubst_tren]
  exact hR

abbrev RelPerValid (S : Sig) {d : Nat} (RA : CubPer d) (RR : RelPer d) : Prop :=
  ∀ {m : Nat} {ψ : DSub m d} {a0 a1 : Tm m 0},
    RA.rel ψ a0 a0 → RA.rel ψ a1 a1 → PerValid S (RR.at ψ a0 a1)

theorem relPerValid_res {S : Sig} {d k : Nat} {RA : CubPer d} {RR : RelPer d}
    (σ : DSub k d) (hRv : RelPerValid S RA RR) :
    RelPerValid S (RA.res σ) (RR.res σ) :=
  fun {_} ψ {a0 a1} ha0 ha1 => by
    have hEq : (RR.res σ).at ψ a0 a1 = RR.at (DSub.comp ψ σ) a0 a1 := by
      ext m τ t1 t2; simp only [RelPer.at, RelPer.res, DSub.comp_assoc]
    rw [hEq]
    exact hRv (by rwa [CubPer.res_rel] at ha0) (by rwa [CubPer.res_rel] at ha1)

private theorem tm_closed_tsubst_gen {k m n : Nat} (t : Tm k 0) (σ : TSub k n m) (ρ : TRen m 0) :
    (t.tren ρ).tsubst σ = t.tren TRen.closed := by
  rw [Tm.tsubst_tren, ← Tm.tsubst_id (t := t.tren TRen.closed), Tm.tsubst_tren]
  congr 1; funext x; exact Fin.elim0 x

private theorem tm_tren_closed_zero {k : Nat} (t : Tm k 0) :
    t.tren (TRen.closed (n := 0)) = t := by
  rw [show (TRen.closed (n := 0)) = TRen.id from funext fun x => Fin.elim0 x, Tm.tren_id]

private theorem tm_tren_closed_comp {k m n : Nat} (t : Tm k 0) (ρ : TRen n m) :
    (t.tren TRen.closed).tren ρ = t.tren TRen.closed := by
  rw [Tm.tren_comp]; congr 1; funext x; exact Fin.elim0 x

theorem quot_sem_of_tyOk {S : Sig} {d n k : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {R : Ty d (n + 2)} {ρ : DSub k d} {σ1 σ2 : TSub k 0 n}
    (hA : TyOk S Φ Γ A) (hR : TyOk S Φ (.snoc (.snoc Γ A) A.tshift) R)
    (hΦ : FaceSat ρ Φ) (hΓ : CtxRel S Γ ρ σ1 σ2) :
    ∃ (lQ : Nat) (RA : CubPer k) (RR : RelPer k),
      SemTyAt S lQ ((A.dsubst ρ).tsubst σ1) ((A.dsubst ρ).tsubst σ2) RA ∧
      (∀ {m : Nat} (ψ : DSub m k) {a01 a02 a11 a12 : Tm m 0},
        RA.rel ψ a01 a02 → RA.rel ψ a11 a12 →
        SemTyAt S lQ
          ((((R.dsubst ρ).tsubst (TSub.lift2 σ1)).dsubst ψ).tsubst2 a01 a11)
          ((((R.dsubst ρ).tsubst (TSub.lift2 σ2)).dsubst ψ).tsubst2 a02 a12)
          (RR.at ψ a01 a11)) ∧
      SemTyAt S lQ (((Ty.quot A R).dsubst ρ).tsubst σ1) (((Ty.quot A R).dsubst ρ).tsubst σ2)
        (QuotPer S RA RR) := by
  obtain ⟨lQ, hQ⟩ := tyEqOk_quot hA hR
  obtain ⟨RQ, hRQ⟩ := hQ hΦ hΓ
  obtain ⟨RA, RR, hRA, hRR, rfl⟩ := semTyAt_quot_inj hRQ
  exact ⟨lQ, RA, RR, hRA, hRR, hRQ⟩

private theorem tsub_comp_shift {k n : Nat} (σ : TSub k 0 (n + 1)) :
    (fun x => σ (TRen.shift x)) = tsubTail σ := rfl

private theorem tsub_comp_shift2 {k n : Nat} (σ : TSub k 0 (n + 2)) :
    (fun x => σ (TRen.shift2 x)) = tsubTail (tsubTail σ) := rfl

private theorem tsub_comp_shift3 {k n : Nat} (σ : TSub k 0 (n + 3)) :
    (fun x => σ (TRen.shift3 x)) = tsubTail (tsubTail (tsubTail σ)) := rfl

private theorem fin1_eq {n : Nat} : (1 : Fin (n + 2)) = (0 : Fin (n + 1)).succ :=
  Fin.ext (by show 1 % (n + 2) = 1; exact Nat.mod_eq_of_lt (by omega))
private theorem fin2_eq {n : Nat} : (2 : Fin (n + 3)) = (0 : Fin (n + 1)).succ.succ :=
  Fin.ext (by show 2 % (n + 3) = 2; exact Nat.mod_eq_of_lt (by omega))
private theorem fin3_eq {n : Nat} : (3 : Fin (n + 4)) = (0 : Fin (n + 1)).succ.succ.succ :=
  Fin.ext (by show 3 % (n + 4) = 3; exact Nat.mod_eq_of_lt (by omega))
private theorem fin4_eq {n : Nat} : (4 : Fin (n + 5)) = (0 : Fin (n + 1)).succ.succ.succ.succ :=
  Fin.ext (by show 4 % (n + 5) = 4; exact Nat.mod_eq_of_lt (by omega))
private theorem fin5_eq {n : Nat} : (5 : Fin (n + 6)) = (0 : Fin (n + 1)).succ.succ.succ.succ.succ :=
  Fin.ext (by show 5 % (n + 6) = 5; exact Nat.mod_eq_of_lt (by omega))
private theorem fin6_eq {n : Nat} : (6 : Fin (n + 7)) = (0 : Fin (n + 1)).succ.succ.succ.succ.succ.succ :=
  Fin.ext (by show 6 % (n + 7) = 6; exact Nat.mod_eq_of_lt (by omega))
private theorem fin7_eq {n : Nat} : (7 : Fin (n + 8)) = (0 : Fin (n + 1)).succ.succ.succ.succ.succ.succ.succ :=
  Fin.ext (by show 7 % (n + 8) = 7; exact Nat.mod_eq_of_lt (by omega))

private theorem tsub_fin3_2 {k n : Nat} (σ : TSub k 0 (n + 3)) :
    σ (2 : Fin (n + 3)) = tsubTail (tsubTail σ) 0 := by rw [fin2_eq]; rfl

private theorem tsub_fin3_1 {k n : Nat} (σ : TSub k 0 (n + 3)) :
    σ (1 : Fin (n + 3)) = tsubTail σ 0 := by rw [fin1_eq]; rfl

/-! ## 2. `quotInSub` Evaluation & Type Equality -/

theorem ty_eval_quotInSub {k d n : Nat} (C : Ty d (n + 1)) (ρ : DSub k d)
    (a : Tm k 0) (σ : TSub k 0 n) :
    ((C.tsubst TSub.quotInSub).dsubst ρ).tsubst (tsubCons a σ) =
    ((C.dsubst ρ).tsubst (TSub.lift σ)).tsubst1 (.quotIn a) := by
  rw [Ty.tsubst_dsubst_comm, Ty.tsubst_comp, Ty.tsubst1, Ty.tsubst_comp]
  congr 1; funext x
  refine Fin.cases ?_ (fun j => ?_) x
  · simp only [TSub.comp, TSub.dsubst, TSub.quotInSub, TSub.single, TSub.lift, tsubCons,
      Fin.cases_zero, Tm.dsubst, Tm.tsubst]
  · simp only [TSub.comp, TSub.dsubst, TSub.quotInSub, TSub.single, TSub.lift, tsubCons,
      Fin.cases_succ, Tm.dsubst, Tm.tsubst, Tm.tsubst_tren]
    have hId : (fun x : Fin 0 => Fin.cases (.quotIn a) Tm.var (TRen.shift x)) = TSub.id :=
      funext fun x => Fin.elim0 x
    rw [hId, Tm.tsubst_id]

theorem tyEqOk_quotInSub {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {R : Ty d (n + 2)} {C1 C2 : Ty d (n + 1)}
    (hA : TyOk S Φ Γ A) (hR : TyOk S Φ (.snoc (.snoc Γ A) A.tshift) R)
    (hC : TyEqOk S Φ (.snoc Γ (.quot A R)) C1 C2) :
    TyEqOk S Φ (.snoc Γ A) (C1.tsubst TSub.quotInSub) (C2.tsubst TSub.quotInSub) := by
  obtain ⟨lC, hC'⟩ := hC
  refine ⟨lC, fun {q θ τ1 τ2} hΦq hΓq => ?_⟩
  obtain ⟨lQ, RA, RR, hRA, _, hQ⟩ := quot_sem_of_tyOk hA hR hΦq hΓq.1
  obtain ⟨lA0, RA0, hRA0, ha0⟩ := hΓq.2
  have hEqRA : RA0 = RA := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lA0 lQ) hRA0)
    (semTyAt_mono (Nat.le_max_right lA0 lQ) hRA)
  subst RA0
  have hIn : (QuotPer S RA RR).rel DSub.id (.quotIn (τ1 0)) (.quotIn (τ2 0)) := .quotIn ha0
  obtain ⟨Rm, hRm⟩ := hC' hΦq (ctxRel_snoc_ext hΓq.1 hQ hIn)
  rw [ty_tsubst_cons, ty_tsubst_cons] at hRm
  refine ⟨Rm, ?_⟩
  have hCons1 : tsubCons (τ1 0) (tsubTail τ1) = τ1 := by funext x; refine Fin.cases rfl (fun _ => rfl) x
  have hCons2 : tsubCons (τ2 0) (tsubTail τ2) = τ2 := by funext x; refine Fin.cases rfl (fun _ => rfl) x
  rw [← hCons1, ← hCons2, ty_eval_quotInSub, ty_eval_quotInSub]
  exact hRm

/-! ## 3. `quotEqTy` Type Equality -/

theorem ty_eval_quotEqSub {k d n : Nat} (C : Ty d (n + 1)) (θ : DSub k (d + 1))
    (σ : TSub k 0 (n + 3)) :
    ((C.dshift.tsubst TSub.quotEqSub).dsubst θ).tsubst σ =
    ((C.dsubst (DSub.comp θ DSub.shift)).tsubst
      (TSub.lift (tsubTail (tsubTail (tsubTail σ))))).tsubst1
      (.quotEq (σ 2) (σ 1) (σ 0) (θ 0)) := by
  rw [Ty.tsubst_dsubst_comm, Ty.dshift, Ty.dsubst_comp, Ty.tsubst_comp, Ty.tsubst1, Ty.tsubst_comp]
  congr 1; funext x
  refine Fin.cases ?_ (fun j => ?_) x
  · simp only [TSub.comp, TSub.dsubst, TSub.quotEqSub, TSub.single, TSub.lift,
      Fin.cases_zero, Tm.dsubst, Tm.tsubst, Dim.subst]
  · simp only [TSub.comp, TSub.dsubst, TSub.quotEqSub, TSub.single, TSub.lift,
      Fin.cases_succ, Tm.dsubst, Tm.tsubst, Tm.tsubst_tren, tsubTail]
    have hId : (fun x : Fin 0 => Fin.cases (.quotEq (σ 2) (σ 1) (σ 0) (θ 0)) Tm.var (TRen.shift x)) = TSub.id :=
      funext fun x => Fin.elim0 x
    rw [hId, Tm.tsubst_id]

theorem ty_eval_quotEqSub_dsubst1 {k d n : Nat} (C : Ty d (n + 1)) (c : Dim d)
    (ρ : DSub k d) (σ : TSub k 0 (n + 3)) :
    (((C.dshift.tsubst TSub.quotEqSub).dsubst1 c).dsubst ρ).tsubst σ =
    ((C.dsubst ρ).tsubst (TSub.lift (tsubTail (tsubTail (tsubTail σ))))).tsubst1
      (.quotEq (σ 2) (σ 1) (σ 0) (c.subst ρ)) := by
  rw [Ty.dsubst1, Ty.dsubst_comp, dsub_comp_single, ty_eval_quotEqSub,
    dsubExt_comp_shift, dsubExt_zero]

theorem tyEqOk_quotEqTy {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {R : Ty d (n + 2)} {C1 C2 : Ty d (n + 1)} {f1 f2 : Tm d (n + 1)}
    (hA : TyOk S Φ Γ A) (hR : TyOk S Φ (.snoc (.snoc Γ A) A.tshift) R)
    (hC : TyEqOk S Φ (.snoc Γ (.quot A R)) C1 C2)
    (hf : TmEqOk S Φ (.snoc Γ A) f1 f2 (C1.tsubst TSub.quotInSub)) :
    TyEqOk S Φ Γ (quotEqTy A R C1 f1) (quotEqTy A R C2 f2) := by
  have hC1 := tyEqOk_refl_left hC
  let Γ1 : Ctx d (n + 1) := .snoc Γ A
  let Γ2 : Ctx d (n + 2) := .snoc Γ1 A.tshift
  let Γ3 : Ctx d (n + 3) := .snoc Γ2 R
  have hLine : TyEqOk S Φ.dshift Γ3.dshift
      (C1.dshift.tsubst TSub.quotEqSub) (C2.dshift.tsubst TSub.quotEqSub) := by
    obtain ⟨lC, hC'⟩ := hC
    refine ⟨lC, fun {k θ τ1 τ2} hΦk hΓ3k => ?_⟩
    have hΦ0 : FaceSat (DSub.comp θ DSub.shift) Φ := fun ψ hψ => by
      have := hΦk ψ.dshift (List.mem_map.mpr ⟨ψ, hψ, rfl⟩)
      rwa [Cof.dshift, cofSat_dsubst] at this
    have hΓ2k := hΓ3k.1
    have hΓ1k := hΓ2k.1
    have hΓ0 : CtxRel S Γ (DSub.comp θ DSub.shift)
        (tsubTail (tsubTail (tsubTail τ1))) (tsubTail (tsubTail (tsubTail τ2))) :=
      ctxRel_dshift_iff.mp hΓ1k.1
    obtain ⟨lQ, RA, RR, hRA, hRR, hQ⟩ := quot_sem_of_tyOk hA hR hΦ0 hΓ0
    have hAv := semTyAt_valid hRA
    have hRv : RelPerValid S RA RR := fun {_ _ _ _} ha0 ha1 =>
      semTyAt_valid (hRR _ ha0 ha1)
    obtain ⟨la0, Ra0, hRa0, ha0⟩ := hΓ1k.2
    have hRa0' : SemTyAt S la0
        ((A.dsubst (DSub.comp θ DSub.shift)).tsubst (tsubTail (tsubTail (tsubTail τ1))))
        ((A.dsubst (DSub.comp θ DSub.shift)).tsubst (tsubTail (tsubTail (tsubTail τ2)))) Ra0 := by
      simpa only [Ty.dshift, Ty.dsubst_comp] using hRa0
    have hEqa0 : Ra0 = RA := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left la0 lQ) hRa0')
      (semTyAt_mono (Nat.le_max_right la0 lQ) hRA)
    subst Ra0
    obtain ⟨la1, Ra1, hRa1, ha1⟩ := hΓ2k.2
    have hRa1' : SemTyAt S la1
        ((A.dsubst (DSub.comp θ DSub.shift)).tsubst (tsubTail (tsubTail (tsubTail τ1))))
        ((A.dsubst (DSub.comp θ DSub.shift)).tsubst (tsubTail (tsubTail (tsubTail τ2)))) Ra1 := by
      simpa only [Ty.dshift, Ty.tshift, Ty.dsubst_comp, Ty.dsubst_tren_comm, Ty.tsubst_tren, tsub_comp_shift] using hRa1
    have hEqa1 : Ra1 = RA := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left la1 lQ) hRa1')
      (semTyAt_mono (Nat.le_max_right la1 lQ) hRA)
    subst Ra1
    obtain ⟨lrel, Rrel, hRrel, hrel⟩ := hΓ3k.2
    have hRrel' : SemTyAt S lrel
        ((((R.dsubst (DSub.comp θ DSub.shift)).tsubst
            (TSub.lift2 (tsubTail (tsubTail (tsubTail τ1))))).dsubst DSub.id).tsubst2
            (tsubTail (tsubTail τ1) 0) (tsubTail τ1 0))
        ((((R.dsubst (DSub.comp θ DSub.shift)).tsubst
            (TSub.lift2 (tsubTail (tsubTail (tsubTail τ2))))).dsubst DSub.id).tsubst2
            (tsubTail (tsubTail τ2) 0) (tsubTail τ2 0)) Rrel := by
      have hCons : ∀ (τ : TSub k 0 (n + 3)),
          tsubTail τ = tsubCons (tsubTail τ 0) (tsubCons (tsubTail (tsubTail τ) 0) (tsubTail (tsubTail (tsubTail τ)))) :=
        fun τ => by funext x; refine Fin.cases rfl (fun y => Fin.cases rfl (fun _ => rfl) y) x
      rw [Ty.dsubst_id, Ty.dsubst_id, ← ty_tsubst_cons2, ← ty_tsubst_cons2, ← hCons τ1, ← hCons τ2]
      simpa only [Ty.dshift, Ty.dsubst_comp] using hRrel
    have hEqRel : Rrel = RR.at DSub.id (tsubTail (tsubTail τ1) 0) (tsubTail τ1 0) :=
      semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lrel lQ) hRrel')
        (semTyAt_mono (Nat.le_max_right lrel lQ) (hRR DSub.id ha0 ha1))
    subst hEqRel
    have hEq : QuotRel S RA RR DSub.id (.quotEq (τ1 2) (τ1 1) (τ1 0) (θ 0))
        (.quotEq (τ2 2) (τ2 1) (τ2 0) (θ 0)) := by
      rw [tsub_fin3_2 τ1, tsub_fin3_2 τ2, tsub_fin3_1 τ1, tsub_fin3_1 τ2]
      exact quotEq_ok hAv hRv (θ 0) ha0 ha1 (by simpa only [RelPer.at, DSub.comp_id, Tm.dsubst_id] using hrel)
    obtain ⟨RC, hRC⟩ := hC' hΦ0 (ctxRel_snoc_ext hΓ0 hQ hEq)
    rw [ty_tsubst_cons, ty_tsubst_cons] at hRC
    refine ⟨RC, ?_⟩
    rw [ty_eval_quotEqSub, ty_eval_quotEqSub]
    exact hRC
  have hEnd0 : TmEqOk S Φ Γ3 (f1.tren TRen.quotEqL) (f2.tren TRen.quotEqL)
      ((C1.dshift.tsubst TSub.quotEqSub).dsubst1 .zero) := by
    obtain ⟨lC1, hC1'⟩ := hC1
    intro k ρ σ1 σ2 hΦ hΓ3 l RC hRC
    have hΓ2 := hΓ3.1
    have hΓ1 := hΓ2.1
    have hΓ0 := hΓ1.1
    obtain ⟨lQ, RA, RR, hRA, hRR, hQ⟩ := quot_sem_of_tyOk hA hR hΦ hΓ0
    have hAv := semTyAt_valid hRA
    have hRv : RelPerValid S RA RR := fun {_ _ _ _} ha0 ha1 => semTyAt_valid (hRR _ ha0 ha1)
    obtain ⟨la0, Ra0, hRa0, ha0⟩ := hΓ1.2
    have hEqa0 : Ra0 = RA := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left la0 lQ) hRa0)
      (semTyAt_mono (Nat.le_max_right la0 lQ) hRA)
    subst Ra0
    obtain ⟨la1, Ra1, hRa1, ha1⟩ := hΓ2.2
    have hRa1' : SemTyAt S la1 ((A.dsubst ρ).tsubst (tsubTail (tsubTail (tsubTail σ1))))
        ((A.dsubst ρ).tsubst (tsubTail (tsubTail (tsubTail σ2)))) Ra1 := by
      simpa only [Ty.tshift, Ty.dsubst_tren_comm, Ty.tsubst_tren, tsub_comp_shift] using hRa1
    have hEqa1 : Ra1 = RA := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left la1 lQ) hRa1')
      (semTyAt_mono (Nat.le_max_right la1 lQ) hRA)
    subst Ra1
    obtain ⟨lrel, Rrel, hRrel, hrel⟩ := hΓ3.2
    have hRrel' : SemTyAt S lrel
        ((((R.dsubst ρ).tsubst (TSub.lift2 (tsubTail (tsubTail (tsubTail σ1))))).dsubst DSub.id).tsubst2
            (tsubTail (tsubTail σ1) 0) (tsubTail σ1 0))
        ((((R.dsubst ρ).tsubst (TSub.lift2 (tsubTail (tsubTail (tsubTail σ2))))).dsubst DSub.id).tsubst2
            (tsubTail (tsubTail σ2) 0) (tsubTail σ2 0)) Rrel := by
      have hCons : ∀ (σ : TSub k 0 (n + 3)),
          tsubTail σ = tsubCons (tsubTail σ 0) (tsubCons (tsubTail (tsubTail σ) 0) (tsubTail (tsubTail (tsubTail σ)))) :=
        fun σ => by funext x; refine Fin.cases rfl (fun y => Fin.cases rfl (fun _ => rfl) y) x
      rw [Ty.dsubst_id, Ty.dsubst_id, ← ty_tsubst_cons2, ← ty_tsubst_cons2, ← hCons σ1, ← hCons σ2]
      exact hRrel
    have hEqRel : Rrel = RR.at DSub.id (tsubTail (tsubTail σ1) 0) (tsubTail σ1 0) :=
      semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lrel lQ) hRrel')
        (semTyAt_mono (Nat.le_max_right lrel lQ) (hRR DSub.id ha0 ha1))
    subst hEqRel
    rw [ty_eval_quotEqSub_dsubst1, ty_eval_quotEqSub_dsubst1, Dim.subst_zero] at hRC
    have hZero : QuotRel S RA RR DSub.id (.quotEq (σ1 2) (σ1 1) (σ1 0) .zero) (.quotIn (σ1 2)) := by
      rw [tsub_fin3_2 σ1, tsub_fin3_1 σ1]
      exact quotEq_zero_eq hAv hRv (hAv.refl_left ha0)
    obtain ⟨R0, hR0⟩ := hC1' hΦ (ctxRel_snoc_ext (ctxRel_refl_left hΓ0) (semTyAt_refl_left hQ) hZero)
    rw [ty_tsubst_cons, ty_tsubst_cons] at hR0
    have hEqR0 : R0 = RC := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC1 l) hR0)
      (semTyAt_mono (Nat.le_max_right lC1 l) hRC)
    subst R0
    have hIn : QuotRel S RA RR DSub.id (.quotIn (tsubTail (tsubTail σ1) 0)) (.quotIn (tsubTail (tsubTail σ2) 0)) :=
      .quotIn ha0
    obtain ⟨R1, hR1⟩ := hC1' hΦ (ctxRel_snoc_ext hΓ0 hQ hIn)
    rw [ty_tsubst_cons, ty_tsubst_cons] at hR1
    have hEqR1 : R1 = RC := by
      rw [tsub_fin3_2 σ1] at hR0
      exact semTyAt_unique_left hR1 (semTyAt_refl_right hR0)
    subst R1
    have hRf : SemTyAt S lC1
        (((C1.tsubst TSub.quotInSub).dsubst ρ).tsubst (tsubCons (tsubTail (tsubTail σ1) 0) (tsubTail (tsubTail (tsubTail σ1)))))
        (((C1.tsubst TSub.quotInSub).dsubst ρ).tsubst (tsubCons (tsubTail (tsubTail σ2) 0) (tsubTail (tsubTail (tsubTail σ2)))))
        RC := by
      rw [ty_eval_quotInSub, ty_eval_quotInSub]; exact hR1
    have hf12 := hf hΦ (ctxRel_snoc_ext hΓ0 hRA ha0) hRf
    have hEqF : ∀ (f : Tm d (n + 1)) (σ : TSub k 0 (n + 3)),
        ((f.tren TRen.quotEqL).dsubst ρ).tsubst σ =
        (f.dsubst ρ).tsubst (tsubCons (tsubTail (tsubTail σ) 0) (tsubTail (tsubTail (tsubTail σ)))) := fun f σ => by
      rw [Tm.dsubst_tren_comm, Tm.tsubst_tren]
      congr 1; funext x
      refine Fin.cases ?_ (fun j => rfl) x
      exact tsub_fin3_2 σ
    rwa [hEqF f1 σ1, hEqF f2 σ2]
  have hEnd1 : TmEqOk S Φ Γ3 (f1.tren TRen.quotEqR) (f2.tren TRen.quotEqR)
      ((C1.dshift.tsubst TSub.quotEqSub).dsubst1 .one) := by
    obtain ⟨lC1, hC1'⟩ := hC1
    intro k ρ σ1 σ2 hΦ hΓ3 l RC hRC
    have hΓ2 := hΓ3.1
    have hΓ1 := hΓ2.1
    have hΓ0 := hΓ1.1
    obtain ⟨lQ, RA, RR, hRA, hRR, hQ⟩ := quot_sem_of_tyOk hA hR hΦ hΓ0
    have hAv := semTyAt_valid hRA
    have hRv : RelPerValid S RA RR := fun {_ _ _ _} ha0 ha1 => semTyAt_valid (hRR _ ha0 ha1)
    obtain ⟨la0, Ra0, hRa0, ha0⟩ := hΓ1.2
    have hEqa0 : Ra0 = RA := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left la0 lQ) hRa0)
      (semTyAt_mono (Nat.le_max_right la0 lQ) hRA)
    subst Ra0
    obtain ⟨la1, Ra1, hRa1, ha1⟩ := hΓ2.2
    have hRa1' : SemTyAt S la1 ((A.dsubst ρ).tsubst (tsubTail (tsubTail (tsubTail σ1))))
        ((A.dsubst ρ).tsubst (tsubTail (tsubTail (tsubTail σ2)))) Ra1 := by
      simpa only [Ty.tshift, Ty.dsubst_tren_comm, Ty.tsubst_tren, tsub_comp_shift] using hRa1
    have hEqa1 : Ra1 = RA := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left la1 lQ) hRa1')
      (semTyAt_mono (Nat.le_max_right la1 lQ) hRA)
    subst Ra1
    obtain ⟨lrel, Rrel, hRrel, hrel⟩ := hΓ3.2
    have hRrel' : SemTyAt S lrel
        ((((R.dsubst ρ).tsubst (TSub.lift2 (tsubTail (tsubTail (tsubTail σ1))))).dsubst DSub.id).tsubst2
            (tsubTail (tsubTail σ1) 0) (tsubTail σ1 0))
        ((((R.dsubst ρ).tsubst (TSub.lift2 (tsubTail (tsubTail (tsubTail σ2))))).dsubst DSub.id).tsubst2
            (tsubTail (tsubTail σ2) 0) (tsubTail σ2 0)) Rrel := by
      have hCons : ∀ (σ : TSub k 0 (n + 3)),
          tsubTail σ = tsubCons (tsubTail σ 0) (tsubCons (tsubTail (tsubTail σ) 0) (tsubTail (tsubTail (tsubTail σ)))) :=
        fun σ => by funext x; refine Fin.cases rfl (fun y => Fin.cases rfl (fun _ => rfl) y) x
      rw [Ty.dsubst_id, Ty.dsubst_id, ← ty_tsubst_cons2, ← ty_tsubst_cons2, ← hCons σ1, ← hCons σ2]
      exact hRrel
    have hEqRel : Rrel = RR.at DSub.id (tsubTail (tsubTail σ1) 0) (tsubTail σ1 0) :=
      semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lrel lQ) hRrel')
        (semTyAt_mono (Nat.le_max_right lrel lQ) (hRR DSub.id ha0 ha1))
    subst hEqRel
    rw [ty_eval_quotEqSub_dsubst1, ty_eval_quotEqSub_dsubst1, Dim.subst_one] at hRC
    have hOne : QuotRel S RA RR DSub.id (.quotEq (σ1 2) (σ1 1) (σ1 0) .one) (.quotIn (σ1 1)) := by
      rw [tsub_fin3_2 σ1, tsub_fin3_1 σ1]
      exact quotEq_one_eq hAv hRv (hAv.refl_left ha1)
    obtain ⟨R0, hR0⟩ := hC1' hΦ (ctxRel_snoc_ext (ctxRel_refl_left hΓ0) (semTyAt_refl_left hQ) hOne)
    rw [ty_tsubst_cons, ty_tsubst_cons] at hR0
    have hEqR0 : R0 = RC := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC1 l) hR0)
      (semTyAt_mono (Nat.le_max_right lC1 l) hRC)
    subst R0
    have hIn : QuotRel S RA RR DSub.id (.quotIn (tsubTail σ1 0)) (.quotIn (tsubTail σ2 0)) :=
      .quotIn ha1
    obtain ⟨R1, hR1⟩ := hC1' hΦ (ctxRel_snoc_ext hΓ0 hQ hIn)
    rw [ty_tsubst_cons, ty_tsubst_cons] at hR1
    have hEqR1 : R1 = RC := by
      rw [tsub_fin3_1 σ1] at hR0
      exact semTyAt_unique_left hR1 (semTyAt_refl_right hR0)
    subst R1
    have hRf : SemTyAt S lC1
        (((C1.tsubst TSub.quotInSub).dsubst ρ).tsubst (tsubCons (tsubTail σ1 0) (tsubTail (tsubTail (tsubTail σ1)))))
        (((C1.tsubst TSub.quotInSub).dsubst ρ).tsubst (tsubCons (tsubTail σ2 0) (tsubTail (tsubTail (tsubTail σ2)))))
        RC := by
      rw [ty_eval_quotInSub, ty_eval_quotInSub]; exact hR1
    have hf12 := hf hΦ (ctxRel_snoc_ext hΓ0 hRA ha1) hRf
    have hEqF : ∀ (f : Tm d (n + 1)) (σ : TSub k 0 (n + 3)),
        ((f.tren TRen.quotEqR).dsubst ρ).tsubst σ =
        (f.dsubst ρ).tsubst (tsubCons (tsubTail σ 0) (tsubTail (tsubTail (tsubTail σ)))) := fun f σ => by
      rw [Tm.dsubst_tren_comm, Tm.tsubst_tren]
      congr 1; funext x
      refine Fin.cases ?_ (fun j => rfl) x
      exact tsub_fin3_1 σ
    rwa [hEqF f1 σ1, hEqF f2 σ2]
  exact tyEqOk_pi hA (tyEqOk_pi (tyEqOk_tshift_q hA) (tyEqOk_pi hR (tyEqOk_pathP hLine hEnd0 hEnd1)))

/-! ## 4. `quotSetTy` Type Equality -/

private theorem ty_eval_quotSetP {k d n : Nat} (C : Ty d (n + 1)) (θ : DSub k (d + 1))
    (σ : TSub k 0 (n + 6)) :
    ((C.dshift.tsubst TSub.quotSetP).dsubst θ).tsubst σ =
    ((C.dsubst (DSub.comp θ DSub.shift)).tsubst
      (TSub.lift (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail σ)))))))).tsubst1
      (.papp (σ 3) (θ 0)) := by
  rw [Ty.tsubst_dsubst_comm, Ty.dshift, Ty.dsubst_comp, Ty.tsubst_comp, Ty.tsubst1, Ty.tsubst_comp]
  congr 1; funext x
  refine Fin.cases ?_ (fun j => ?_) x
  · simp only [TSub.comp, TSub.dsubst, TSub.quotSetP, TSub.single, TSub.lift,
      Fin.cases_zero, Tm.dsubst, Tm.tsubst, Dim.subst]
  · simp only [TSub.comp, TSub.dsubst, TSub.quotSetP, TSub.single, TSub.lift,
      Fin.cases_succ, Tm.dsubst, Tm.tsubst, Tm.tsubst_tren, tsubTail]
    have hId : (fun x : Fin 0 => Fin.cases (.papp (σ 3) (θ 0)) Tm.var (TRen.shift x)) = TSub.id :=
      funext fun x => Fin.elim0 x
    rw [hId, Tm.tsubst_id]

private theorem ty_eval_quotSetQ {k d n : Nat} (C : Ty d (n + 1)) (θ : DSub k (d + 1))
    (σ : TSub k 0 (n + 7)) :
    ((C.dshift.tsubst TSub.quotSetQ).dsubst θ).tsubst σ =
    ((C.dsubst (DSub.comp θ DSub.shift)).tsubst
      (TSub.lift (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail σ))))))))).tsubst1
      (.papp (σ 3) (θ 0)) := by
  rw [Ty.tsubst_dsubst_comm, Ty.dshift, Ty.dsubst_comp, Ty.tsubst_comp, Ty.tsubst1, Ty.tsubst_comp]
  congr 1; funext x
  refine Fin.cases ?_ (fun j => ?_) x
  · simp only [TSub.comp, TSub.dsubst, TSub.quotSetQ, TSub.single, TSub.lift,
      Fin.cases_zero, Tm.dsubst, Tm.tsubst, Dim.subst]
  · simp only [TSub.comp, TSub.dsubst, TSub.quotSetQ, TSub.single, TSub.lift,
      Fin.cases_succ, Tm.dsubst, Tm.tsubst, Tm.tsubst_tren, tsubTail]
    have hId : (fun x : Fin 0 => Fin.cases (.papp (σ 3) (θ 0)) Tm.var (TRen.shift x)) = TSub.id :=
      funext fun x => Fin.elim0 x
    rw [hId, Tm.tsubst_id]

private theorem ty_eval_quotTruncSub {k d n : Nat} (C : Ty d (n + 1)) (θ : DSub k (d + 2))
    (σ : TSub k 0 (n + 8)) :
    ((C.dshift.dshift.tsubst TSub.quotTruncSub).dsubst θ).tsubst σ =
    ((C.dsubst (DSub.comp (DSub.comp θ DSub.shift) DSub.shift)).tsubst
      (TSub.lift (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail σ)))))))))).tsubst1
      (.quotTrunc (σ 7) (σ 6) (σ 5) (σ 4) (θ 1) (θ 0)) := by
  rw [Ty.tsubst_dsubst_comm, Ty.dshift, Ty.dshift, Ty.dsubst_comp, Ty.dsubst_comp,
    Ty.tsubst_comp, Ty.tsubst1, Ty.tsubst_comp]
  congr 1; funext x
  refine Fin.cases ?_ (fun j => ?_) x
  · simp only [TSub.comp, TSub.dsubst, TSub.quotTruncSub, TSub.single, TSub.lift,
      Fin.cases_zero, Tm.dsubst, Tm.tsubst, Dim.subst]
  · simp only [TSub.comp, TSub.dsubst, TSub.quotTruncSub, TSub.single, TSub.lift,
      Fin.cases_succ, Tm.dsubst, Tm.tsubst, Tm.tsubst_tren, tsubTail]
    have hId : (fun x : Fin 0 => Fin.cases (.quotTrunc (σ 7) (σ 6) (σ 5) (σ 4) (θ 1) (θ 0)) Tm.var (TRen.shift x)) = TSub.id :=
      funext fun x => Fin.elim0 x
    rw [hId, Tm.tsubst_id]

private theorem ty_eval_quotSetP_dsubst1 {k d n : Nat} (C : Ty d (n + 1)) (c : Dim d)
    (ρ : DSub k d) (σ : TSub k 0 (n + 6)) :
    (((C.dshift.tsubst TSub.quotSetP).dsubst1 c).dsubst ρ).tsubst σ =
    ((C.dsubst ρ).tsubst (TSub.lift (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail σ)))))))).tsubst1
      (.papp (σ 3) (c.subst ρ)) := by
  rw [Ty.dsubst1, Ty.dsubst_comp, dsub_comp_single, ty_eval_quotSetP,
    dsubExt_comp_shift, dsubExt_zero]

private theorem ty_eval_quotSetQ_dsubst1 {k d n : Nat} (C : Ty d (n + 1)) (c : Dim d)
    (ρ : DSub k d) (σ : TSub k 0 (n + 7)) :
    (((C.dshift.tsubst TSub.quotSetQ).dsubst1 c).dsubst ρ).tsubst σ =
    ((C.dsubst ρ).tsubst (TSub.lift (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail σ))))))))).tsubst1
      (.papp (σ 3) (c.subst ρ)) := by
  rw [Ty.dsubst1, Ty.dsubst_comp, dsub_comp_single, ty_eval_quotSetQ,
    dsubExt_comp_shift, dsubExt_zero]

private theorem ty_eval_quotTruncSub_dsubst1 {k d n : Nat} (C : Ty d (n + 1)) (c : Dim (d + 1))
    (θ : DSub k (d + 1)) (σ : TSub k 0 (n + 8)) :
    (((C.dshift.dshift.tsubst TSub.quotTruncSub).dsubst1 c).dsubst θ).tsubst σ =
    ((C.dsubst (DSub.comp θ DSub.shift)).tsubst
      (TSub.lift (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail σ)))))))))).tsubst1
      (.quotTrunc (σ 7) (σ 6) (σ 5) (σ 4) (θ 0) (c.subst θ)) := by
  rw [Ty.dsubst1, Ty.dsubst_comp, dsub_comp_single, ty_eval_quotTruncSub,
    dsubExt_comp_shift, dsubExt_zero]
  have h1 : dsubExt θ (c.subst θ) (1 : Fin (d + 2)) = θ 0 := by
    rw [fin1_eq]
    simp only [dsubExt, DSub.comp, DSub.lift, Fin.cases_succ, Dim.subst_comp,
      DSub.single_shift, Dim.subst_id]
  rw [h1]

/-- Helper to extract the base `(x, y, p, q)` semantic witnesses from `CtxRel` on `Γ4` (`x, y, p, q`). -/
private theorem quotSet_unpack_xy {S : Sig} {d n k : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {R : Ty d (n + 2)} {ρ : DSub k d} {σ1 σ2 : TSub k 0 (n + 2)}
    (hA : TyOk S Φ Γ A) (hR : TyOk S Φ (.snoc (.snoc Γ A) A.tshift) R)
    (hΦ : FaceSat ρ Φ)
    (hΓ2 : CtxRel S (.snoc (.snoc Γ (.quot A R)) (Ty.quot A R).tshift) ρ σ1 σ2) :
    ∃ (lQ : Nat) (RA : CubPer k) (RR : RelPer k),
      SemTyAt S lQ ((A.dsubst ρ).tsubst (tsubTail (tsubTail σ1))) ((A.dsubst ρ).tsubst (tsubTail (tsubTail σ2))) RA ∧
      (∀ {m : Nat} (ψ : DSub m k) {a01 a02 a11 a12 : Tm m 0},
        RA.rel ψ a01 a02 → RA.rel ψ a11 a12 →
        SemTyAt S lQ
          ((((R.dsubst ρ).tsubst (TSub.lift2 (tsubTail (tsubTail σ1)))).dsubst ψ).tsubst2 a01 a11)
          ((((R.dsubst ρ).tsubst (TSub.lift2 (tsubTail (tsubTail σ2)))).dsubst ψ).tsubst2 a02 a12)
          (RR.at ψ a01 a11)) ∧
      SemTyAt S lQ
        (((Ty.quot A R).dsubst ρ).tsubst (tsubTail (tsubTail σ1)))
        (((Ty.quot A R).dsubst ρ).tsubst (tsubTail (tsubTail σ2)))
        (QuotPer S RA RR) ∧
      QuotRel S RA RR DSub.id (tsubTail σ1 0) (tsubTail σ2 0) ∧
      QuotRel S RA RR DSub.id (σ1 0) (σ2 0) := by
  obtain ⟨lQ, RA, RR, hRA, hRR, hQ⟩ := quot_sem_of_tyOk hA hR hΦ hΓ2.1.1
  obtain ⟨lx, Rx, hRx, hx⟩ := hΓ2.1.2
  have hEqx : Rx = QuotPer S RA RR := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lx lQ) hRx)
    (semTyAt_mono (Nat.le_max_right lx lQ) hQ)
  subst hEqx
  obtain ⟨ly, Ry, hRy, hy⟩ := hΓ2.2
  have hRy' : SemTyAt S ly
      (((Ty.quot A R).dsubst ρ).tsubst (tsubTail (tsubTail σ1)))
      (((Ty.quot A R).dsubst ρ).tsubst (tsubTail (tsubTail σ2))) Ry := by
    simpa only [Ty.tshift, Ty.dsubst_tren_comm, Ty.tsubst_tren, tsub_comp_shift] using hRy
  have hEqy : Ry = QuotPer S RA RR := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left ly lQ) hRy')
    (semTyAt_mono (Nat.le_max_right ly lQ) hQ)
  subst hEqy
  exact ⟨lQ, RA, RR, hRA, hRR, hQ, hx, hy⟩

private theorem quotSet_unpack_pq {S : Sig} {d n k : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {R : Ty d (n + 2)} {ρ : DSub k d} {σ1 σ2 : TSub k 0 (n + 4)}
    (hA : TyOk S Φ Γ A) (hR : TyOk S Φ (.snoc (.snoc Γ A) A.tshift) R)
    (hΦ : FaceSat ρ Φ)
    (hΓ4 : CtxRel S
      (.snoc (.snoc (.snoc (.snoc Γ (.quot A R)) (Ty.quot A R).tshift)
        (.pathP ((Ty.quot A R).dshift.tren TRen.shift2) (.var 1) (.var 0)))
        (.pathP ((Ty.quot A R).dshift.tren TRen.shift3) (.var 2) (.var 1))) ρ σ1 σ2) :
    ∃ (lQ : Nat) (RA : CubPer k) (RR : RelPer k),
      SemTyAt S lQ ((A.dsubst ρ).tsubst (tsubTail (tsubTail (tsubTail (tsubTail σ1)))))
        ((A.dsubst ρ).tsubst (tsubTail (tsubTail (tsubTail (tsubTail σ2))))) RA ∧
      (∀ {m : Nat} (ψ : DSub m k) {a01 a02 a11 a12 : Tm m 0},
        RA.rel ψ a01 a02 → RA.rel ψ a11 a12 →
        SemTyAt S lQ
          ((((R.dsubst ρ).tsubst (TSub.lift2 (tsubTail (tsubTail (tsubTail (tsubTail σ1)))))).dsubst ψ).tsubst2 a01 a11)
          ((((R.dsubst ρ).tsubst (TSub.lift2 (tsubTail (tsubTail (tsubTail (tsubTail σ2)))))).dsubst ψ).tsubst2 a02 a12)
          (RR.at ψ a01 a11)) ∧
      SemTyAt S lQ
        (((Ty.quot A R).dsubst ρ).tsubst (tsubTail (tsubTail (tsubTail (tsubTail σ1)))))
        (((Ty.quot A R).dsubst ρ).tsubst (tsubTail (tsubTail (tsubTail (tsubTail σ2)))))
        (QuotPer S RA RR) ∧
      QuotRel S RA RR DSub.id (tsubTail (tsubTail (tsubTail σ1)) 0) (tsubTail (tsubTail (tsubTail σ2)) 0) ∧
      QuotRel S RA RR DSub.id (tsubTail (tsubTail σ1) 0) (tsubTail (tsubTail σ2) 0) ∧
      (PathPPer (QuotPer S RA RR).dshift (tsubTail (tsubTail (tsubTail σ1)) 0) (tsubTail (tsubTail σ1) 0)).rel
        DSub.id (tsubTail σ1 0) (tsubTail σ2 0) ∧
      (PathPPer (QuotPer S RA RR).dshift (tsubTail (tsubTail (tsubTail σ1)) 0) (tsubTail (tsubTail σ1) 0)).rel
        DSub.id (σ1 0) (σ2 0) := by
  obtain ⟨lQ, RA, RR, hRA, hRR, hQ, hx, hy⟩ := quotSet_unpack_xy hA hR hΦ hΓ4.1.1
  have hQsh : SemTyAt S lQ
      ((((Ty.quot A R).dshift.tren TRen.shift2).dsubst (DSub.lift ρ)).tsubst (TSub.dshift (tsubTail (tsubTail σ1))))
      ((((Ty.quot A R).dshift.tren TRen.shift2).dsubst (DSub.lift ρ)).tsubst (TSub.dshift (tsubTail (tsubTail σ2))))
      (QuotPer S RA RR).dshift := by
    have h0 := semTyAt_dsubst DSub.shift hQ
    have hEq : ∀ (σ : TSub k 0 (n + 2)),
        (((Ty.quot A R).dshift.tren TRen.shift2).dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ) =
        (((Ty.quot A R).dsubst ρ).tsubst (tsubTail (tsubTail σ))).dsubst DSub.shift := fun σ => by
      rw [Ty.dsubst_tren_comm, Ty.dshift, Ty.dsubst_comp, DSub.shift_lift, Ty.tsubst_tren,
        Ty.tsubst_dsubst_comm, Ty.dsubst_comp]
      rfl
    rw [hEq, hEq]; exact h0
  obtain ⟨lp, Rp, hRp, hp⟩ := hΓ4.1.2
  have hRp' : SemTyAt S lp
      (.pathP ((((Ty.quot A R).dshift.tren TRen.shift2).dsubst (DSub.lift ρ)).tsubst (TSub.dshift (tsubTail (tsubTail σ1))))
        (tsubTail (tsubTail (tsubTail σ1)) 0) (tsubTail (tsubTail σ1) 0))
      (.pathP ((((Ty.quot A R).dshift.tren TRen.shift2).dsubst (DSub.lift ρ)).tsubst (TSub.dshift (tsubTail (tsubTail σ2))))
        (tsubTail (tsubTail (tsubTail σ2)) 0) (tsubTail (tsubTail σ2) 0)) Rp := by
    have h1 : ∀ (σ : TSub k 0 (n + 2)), σ (1 : Fin (n + 2)) = tsubTail σ 0 := fun σ => by
      rw [fin1_eq]; rfl
    simpa only [Ty.dsubst, Ty.tsubst, Tm.dsubst, Tm.tsubst, h1] using hRp
  have hPathP := semTyAt_pathP hQsh (by simpa only [CubPer.dshift, CubPer.res_rel, DSub.single_shift, QuotPer] using hx)
    (by simpa only [CubPer.dshift, CubPer.res_rel, DSub.single_shift, QuotPer] using hy)
  have hEqp : Rp = PathPPer (QuotPer S RA RR).dshift (tsubTail (tsubTail (tsubTail σ1)) 0) (tsubTail (tsubTail σ1) 0) :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lp lQ) hRp')
      (semTyAt_mono (Nat.le_max_right lp lQ) hPathP)
  subst hEqp
  obtain ⟨lq, Rq, hRq, hq⟩ := hΓ4.2
  have hQsh3 : SemTyAt S lQ
      ((((Ty.quot A R).dshift.tren TRen.shift3).dsubst (DSub.lift ρ)).tsubst (TSub.dshift (tsubTail σ1)))
      ((((Ty.quot A R).dshift.tren TRen.shift3).dsubst (DSub.lift ρ)).tsubst (TSub.dshift (tsubTail σ2)))
      (QuotPer S RA RR).dshift := by
    have h0 := semTyAt_dsubst DSub.shift hQ
    have hEq : ∀ (σ : TSub k 0 (n + 3)),
        (((Ty.quot A R).dshift.tren TRen.shift3).dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ) =
        (((Ty.quot A R).dsubst ρ).tsubst (tsubTail (tsubTail (tsubTail σ)))).dsubst DSub.shift := fun σ => by
      rw [Ty.dsubst_tren_comm, Ty.dshift, Ty.dsubst_comp, DSub.shift_lift, Ty.tsubst_tren,
        Ty.tsubst_dsubst_comm, Ty.dsubst_comp]
      rfl
    rw [hEq, hEq]; exact h0
  have hRq' : SemTyAt S lq
      (.pathP ((((Ty.quot A R).dshift.tren TRen.shift3).dsubst (DSub.lift ρ)).tsubst (TSub.dshift (tsubTail σ1)))
        (tsubTail (tsubTail (tsubTail σ1)) 0) (tsubTail (tsubTail σ1) 0))
      (.pathP ((((Ty.quot A R).dshift.tren TRen.shift3).dsubst (DSub.lift ρ)).tsubst (TSub.dshift (tsubTail σ2)))
        (tsubTail (tsubTail (tsubTail σ2)) 0) (tsubTail (tsubTail σ2) 0)) Rq := by
    simpa only [Ty.dsubst, Ty.tsubst, Tm.dsubst, Tm.tsubst, tsub_fin3_2, tsub_fin3_1] using hRq
  have hPathQ := semTyAt_pathP hQsh3 (by simpa only [CubPer.dshift, CubPer.res_rel, DSub.single_shift, QuotPer] using hx)
    (by simpa only [CubPer.dshift, CubPer.res_rel, DSub.single_shift, QuotPer] using hy)
  have hEqq : Rq = PathPPer (QuotPer S RA RR).dshift (tsubTail (tsubTail (tsubTail σ1)) 0) (tsubTail (tsubTail σ1) 0) :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lq lQ) hRq')
      (semTyAt_mono (Nat.le_max_right lq lQ) hPathQ)
  subst hEqq
  exact ⟨lQ, RA, RR, hRA, hRR, hQ, hx, hy, hp, hq⟩

set_option maxHeartbeats 1200000 in
theorem tyEqOk_quotSetTy {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {R : Ty d (n + 2)} {C1 C2 : Ty d (n + 1)}
    (hA : TyOk S Φ Γ A) (hR : TyOk S Φ (.snoc (.snoc Γ A) A.tshift) R)
    (hC : TyEqOk S Φ (.snoc Γ (.quot A R)) C1 C2) :
    TyEqOk S Φ Γ (quotSetTy A R C1) (quotSetTy A R C2) := by
  have hQ : TyOk S Φ Γ (.quot A R) := tyEqOk_quot hA hR
  have hC1 := tyEqOk_refl_left hC
  let Q : Ty d n := .quot A R
  let Γ1 : Ctx d (n + 1) := .snoc Γ Q
  let Γ2 : Ctx d (n + 2) := .snoc Γ1 Q.tshift
  let Γ3 : Ctx d (n + 3) := .snoc Γ2 (.pathP (Q.dshift.tren TRen.shift2) (.var 1) (.var 0))
  let Γ4 : Ctx d (n + 4) := .snoc Γ3 (.pathP (Q.dshift.tren TRen.shift3) (.var 2) (.var 1))
  let Γ5 : Ctx d (n + 5) := .snoc Γ4 (C1.tren TRen.quotSetX)
  let Γ6 : Ctx d (n + 6) := .snoc Γ5 (C1.tren TRen.quotSetY)
  let Γ7 : Ctx d (n + 7) := .snoc Γ6 (.pathP (C1.dshift.tsubst TSub.quotSetP) (.var 1) (.var 0))
  let Γ8 : Ctx d (n + 8) := .snoc Γ7 (.pathP (C1.dshift.tsubst TSub.quotSetQ) (.var 2) (.var 1))
  -- 1. P-path domain in Γ2
  have hDomP : TyOk S Φ Γ2 (.pathP (Q.dshift.tren TRen.shift2) (.var 1) (.var 0)) := by
    refine tyEqOk_pathP ?_ ?_ ?_
    · obtain ⟨lQ, hQ'⟩ := hQ
      refine ⟨lQ, fun {k θ τ1 τ2} hΦk hΓ2k => ?_⟩
      have hΦ0 : FaceSat (DSub.comp θ DSub.shift) Φ := fun ψ hψ => by
        have := hΦk ψ.dshift (List.mem_map.mpr ⟨ψ, hψ, rfl⟩)
        rwa [Cof.dshift, cofSat_dsubst] at this
      have hΓ0 := ctxRel_dshift_iff.mp hΓ2k.1.1
      obtain ⟨RQ, hRQ⟩ := hQ' hΦ0 hΓ0
      refine ⟨RQ, ?_⟩
      simpa only [Ty.dsubst_tren_comm, Ty.dshift, Ty.dsubst_comp, Ty.tsubst_tren, tsub_comp_shift2] using hRQ
    · intro k ρ σ1 σ2 hΦ hΓ2 l RT hRT
      obtain ⟨lx, Rx, hRx, hx⟩ := hΓ2.1.2
      have hRT' : SemTyAt S l
          ((Q.dsubst ρ).tsubst (tsubTail (tsubTail σ1)))
          ((Q.dsubst ρ).tsubst (tsubTail (tsubTail σ2))) RT := by
        simpa only [Ty.dsubst1, Ty.dsubst_comp, Ty.dsubst_tren_comm, Ty.dshift,
          DSub.single_shift, Ty.dsubst_id, Ty.tsubst_tren, tsub_comp_shift2] using hRT
      have hEq : Rx = RT := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lx l) hRx)
        (semTyAt_mono (Nat.le_max_right lx l) hRT')
      subst hEq
      have h1 : ∀ (σ : TSub k 0 (n + 2)), σ (1 : Fin (n + 2)) = tsubTail σ 0 := fun σ => by
        rw [fin1_eq]; rfl
      simpa only [Tm.dsubst, Tm.tsubst, h1] using hx
    · intro k ρ σ1 σ2 hΦ hΓ2 l RT hRT
      obtain ⟨ly, Ry, hRy, hy⟩ := hΓ2.2
      have hRy' : SemTyAt S ly
          ((Q.dsubst ρ).tsubst (tsubTail (tsubTail σ1)))
          ((Q.dsubst ρ).tsubst (tsubTail (tsubTail σ2))) Ry := by
        simpa only [Ty.tshift, Ty.dsubst_tren_comm, Ty.tsubst_tren, tsub_comp_shift] using hRy
      have hRT' : SemTyAt S l
          ((Q.dsubst ρ).tsubst (tsubTail (tsubTail σ1)))
          ((Q.dsubst ρ).tsubst (tsubTail (tsubTail σ2))) RT := by
        simpa only [Ty.dsubst1, Ty.dsubst_comp, Ty.dsubst_tren_comm, Ty.dshift,
          DSub.single_shift, Ty.dsubst_id, Ty.tsubst_tren, tsub_comp_shift2] using hRT
      have hEq : Ry = RT := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left ly l) hRy')
        (semTyAt_mono (Nat.le_max_right ly l) hRT')
      subst hEq
      exact hy
  -- 2. Q-path domain in Γ3
  have hDomQ : TyOk S Φ Γ3 (.pathP (Q.dshift.tren TRen.shift3) (.var 2) (.var 1)) := by
    refine tyEqOk_pathP ?_ ?_ ?_
    · obtain ⟨lQ, hQ'⟩ := hQ
      refine ⟨lQ, fun {k θ τ1 τ2} hΦk hΓ3k => ?_⟩
      have hΦ0 : FaceSat (DSub.comp θ DSub.shift) Φ := fun ψ hψ => by
        have := hΦk ψ.dshift (List.mem_map.mpr ⟨ψ, hψ, rfl⟩)
        rwa [Cof.dshift, cofSat_dsubst] at this
      have hΓ0 := ctxRel_dshift_iff.mp hΓ3k.1.1.1
      obtain ⟨RQ, hRQ⟩ := hQ' hΦ0 hΓ0
      refine ⟨RQ, ?_⟩
      simpa only [Ty.dsubst_tren_comm, Ty.dshift, Ty.dsubst_comp, Ty.tsubst_tren, tsub_comp_shift3] using hRQ
    · intro k ρ σ1 σ2 hΦ hΓ3 l RT hRT
      obtain ⟨lx, Rx, hRx, hx⟩ := hΓ3.1.1.2
      have hRT' : SemTyAt S l
          ((Q.dsubst ρ).tsubst (tsubTail (tsubTail (tsubTail σ1))))
          ((Q.dsubst ρ).tsubst (tsubTail (tsubTail (tsubTail σ2)))) RT := by
        simpa only [Ty.dsubst1, Ty.dsubst_comp, Ty.dsubst_tren_comm, Ty.dshift,
          DSub.single_shift, Ty.dsubst_id, Ty.tsubst_tren, tsub_comp_shift3] using hRT
      have hEq : Rx = RT := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lx l) hRx)
        (semTyAt_mono (Nat.le_max_right lx l) hRT')
      subst hEq
      simpa only [Tm.dsubst, Tm.tsubst, tsub_fin3_2] using hx
    · intro k ρ σ1 σ2 hΦ hΓ3 l RT hRT
      obtain ⟨ly, Ry, hRy, hy⟩ := hΓ3.1.2
      have hRy' : SemTyAt S ly
          ((Q.dsubst ρ).tsubst (tsubTail (tsubTail (tsubTail σ1))))
          ((Q.dsubst ρ).tsubst (tsubTail (tsubTail (tsubTail σ2)))) Ry := by
        simpa only [Ty.tshift, Ty.dsubst_tren_comm, Ty.tsubst_tren, tsub_comp_shift] using hRy
      have hRT' : SemTyAt S l
          ((Q.dsubst ρ).tsubst (tsubTail (tsubTail (tsubTail σ1))))
          ((Q.dsubst ρ).tsubst (tsubTail (tsubTail (tsubTail σ2)))) RT := by
        simpa only [Ty.dsubst1, Ty.dsubst_comp, Ty.dsubst_tren_comm, Ty.dshift,
          DSub.single_shift, Ty.dsubst_id, Ty.tsubst_tren, tsub_comp_shift3] using hRT
      have hEq : Ry = RT := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left ly l) hRy')
        (semTyAt_mono (Nat.le_max_right ly l) hRT')
      subst hEq
      simpa only [Tm.dsubst, Tm.tsubst, tsub_fin3_1] using hy
  -- 3. C[x] in Γ4 and C[y] in Γ5
  have hDomU : TyEqOk S Φ Γ4 (C1.tren TRen.quotSetX) (C2.tren TRen.quotSetX) := by
    obtain ⟨lC, hC'⟩ := hC
    refine ⟨lC, fun {k ρ σ1 σ2} hΦ hΓ4 => ?_⟩
    obtain ⟨_, _, _, _, _, hQ0, hx, _, _, _⟩ := quotSet_unpack_pq hA hR hΦ hΓ4
    obtain ⟨RC, hRC⟩ := hC' hΦ (ctxRel_snoc_ext hΓ4.1.1.1.1 hQ0 hx)
    refine ⟨RC, ?_⟩
    have hEq : ∀ (C : Ty d (n + 1)) (σ : TSub k 0 (n + 4)),
        ((C.tren TRen.quotSetX).dsubst ρ).tsubst σ =
        (C.dsubst ρ).tsubst (tsubCons (tsubTail (tsubTail (tsubTail σ)) 0)
          (tsubTail (tsubTail (tsubTail (tsubTail σ))))) := fun C σ => by
      rw [Ty.dsubst_tren_comm, Ty.tsubst_tren]
      congr 1; funext x
      refine Fin.cases ?_ (fun _ => rfl) x
      rw [TRen.quotSetX, Fin.cases_zero, fin3_eq]; rfl
    rwa [hEq C1 σ1, hEq C2 σ2]
  have hDomV : TyEqOk S Φ Γ5 (C1.tren TRen.quotSetY) (C2.tren TRen.quotSetY) := by
    obtain ⟨lC, hC'⟩ := hC
    refine ⟨lC, fun {k ρ σ1 σ2} hΦ hΓ5 => ?_⟩
    obtain ⟨_, _, _, _, _, hQ0, _, hy, _, _⟩ := quotSet_unpack_pq hA hR hΦ hΓ5.1
    obtain ⟨RC, hRC⟩ := hC' hΦ (ctxRel_snoc_ext hΓ5.1.1.1.1.1 hQ0 hy)
    refine ⟨RC, ?_⟩
    have hEq : ∀ (C : Ty d (n + 1)) (σ : TSub k 0 (n + 5)),
        ((C.tren TRen.quotSetY).dsubst ρ).tsubst σ =
        (C.dsubst ρ).tsubst (tsubCons (tsubTail (tsubTail (tsubTail σ)) 0)
          (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail σ)))))) := fun C σ => by
      rw [Ty.dsubst_tren_comm, Ty.tsubst_tren]
      congr 1; funext x
      refine Fin.cases ?_ (fun _ => rfl) x
      rw [TRen.quotSetY, Fin.cases_zero, fin3_eq]; rfl
    rwa [hEq C1 σ1, hEq C2 σ2]
  -- 4. hp : PathP (j. C[p @ j]) u v in Γ6
  have hDomHp : TyEqOk S Φ Γ6
      (.pathP (C1.dshift.tsubst TSub.quotSetP) (.var 1) (.var 0))
      (.pathP (C2.dshift.tsubst TSub.quotSetP) (.var 1) (.var 0)) := by
    refine tyEqOk_pathP ?_ ?_ ?_
    · obtain ⟨lC, hC'⟩ := hC
      refine ⟨lC, fun {k θ τ1 τ2} hΦk hΓ6k => ?_⟩
      have hΦ0 : FaceSat (DSub.comp θ DSub.shift) Φ := fun ψ hψ => by
        have := hΦk ψ.dshift (List.mem_map.mpr ⟨ψ, hψ, rfl⟩)
        rwa [Cof.dshift, cofSat_dsubst] at this
      have hΓ4k : CtxRel S Γ4 (DSub.comp θ DSub.shift) (tsubTail (tsubTail τ1)) (tsubTail (tsubTail τ2)) :=
        ctxRel_dshift_iff.mp hΓ6k.1.1
      obtain ⟨_, RA, RR, _, _, hQ0, _, _, hp, _⟩ := quotSet_unpack_pq hA hR hΦ0 hΓ4k
      have hpθ : QuotRel S RA RR DSub.id (.papp (τ1 3) (θ 0)) (.papp (τ2 3) (θ 0)) := by
        have h0 := hp.1 DSub.id (θ 0)
        rw [CubPer.dshift, CubPer.res_rel, dsubExt_comp_shift, DSub.id_comp, Tm.dsubst_id, Tm.dsubst_id] at h0
        have h3 : ∀ (τ : TSub k 0 (n + 6)), τ (3 : Fin (n + 6)) = tsubTail (tsubTail (tsubTail τ)) 0 := fun τ => by
          rw [fin3_eq]; rfl
        rw [h3 τ1, h3 τ2]; exact h0
      obtain ⟨RC, hRC⟩ := hC' hΦ0 (ctxRel_snoc_ext hΓ4k.1.1.1.1 hQ0 hpθ)
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRC
      refine ⟨RC, ?_⟩
      rw [ty_eval_quotSetP, ty_eval_quotSetP]; exact hRC
    · obtain ⟨lC1, hC1'⟩ := hC1
      intro k ρ σ1 σ2 hΦ hΓ6 l RC hRC
      obtain ⟨lQ, RA, RR, _, _, hQ0, _, _, hp, _⟩ := quotSet_unpack_pq hA hR hΦ hΓ6.1.1
      rw [ty_eval_quotSetP_dsubst1, ty_eval_quotSetP_dsubst1, Dim.subst_zero] at hRC
      have h3 : ∀ (σ : TSub k 0 (n + 6)), σ (3 : Fin (n + 6)) = tsubTail (tsubTail (tsubTail σ)) 0 := fun σ => by
        rw [fin3_eq]; rfl
      have hZero : QuotRel S RA RR DSub.id (.papp (σ1 3) .zero) (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail σ1)))) 0) := by
        rw [h3 σ1]
        have h0 := papp_zero_eq hp
        rwa [CubPer.dshift, CubPer.res_rel, DSub.single_shift] at h0
      obtain ⟨R0, hR0⟩ := hC1' hΦ (ctxRel_snoc_ext (ctxRel_refl_left hΓ6.1.1.1.1.1.1) (semTyAt_refl_left hQ0) hZero)
      rw [ty_tsubst_cons, ty_tsubst_cons] at hR0
      have hEqR0 : R0 = RC := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC1 l) hR0)
        (semTyAt_mono (Nat.le_max_right lC1 l) hRC)
      subst R0
      obtain ⟨lu, Ru, hRu, hu⟩ := hΓ6.1.2
      have hRu' : SemTyAt S lu
          ((C1.dsubst ρ).tsubst (tsubCons (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail σ1)))) 0)
            (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail σ1))))))))
          ((C1.dsubst ρ).tsubst (tsubCons (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail σ2)))) 0)
            (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail σ2)))))))) Ru := by
        have hEq : ∀ (σ : TSub k 0 (n + 4)),
            ((C1.tren TRen.quotSetX).dsubst ρ).tsubst σ =
            (C1.dsubst ρ).tsubst (tsubCons (tsubTail (tsubTail (tsubTail σ)) 0)
              (tsubTail (tsubTail (tsubTail (tsubTail σ))))) := fun σ => by
          rw [Ty.dsubst_tren_comm, Ty.tsubst_tren]; congr 1; funext x
          refine Fin.cases ?_ (fun _ => rfl) x
          rw [TRen.quotSetX, Fin.cases_zero, fin3_eq]; rfl
        rwa [hEq (tsubTail (tsubTail σ1)), hEq (tsubTail (tsubTail σ2))] at hRu
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRu'
      have hEqRu : Ru = RC := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lu lC1) hRu')
        (semTyAt_mono (Nat.le_max_right lu lC1) (semTyAt_refl_right hR0))
      subst hEqRu
      have h1 : ∀ (σ : TSub k 0 (n + 6)), σ (1 : Fin (n + 6)) = tsubTail σ 0 := fun σ => by
        rw [fin1_eq]; rfl
      simpa only [Tm.dsubst, Tm.tsubst, h1] using hu
    · obtain ⟨lC1, hC1'⟩ := hC1
      intro k ρ σ1 σ2 hΦ hΓ6 l RC hRC
      obtain ⟨lQ, RA, RR, _, _, hQ0, _, _, hp, _⟩ := quotSet_unpack_pq hA hR hΦ hΓ6.1.1
      rw [ty_eval_quotSetP_dsubst1, ty_eval_quotSetP_dsubst1, Dim.subst_one] at hRC
      have h3 : ∀ (σ : TSub k 0 (n + 6)), σ (3 : Fin (n + 6)) = tsubTail (tsubTail (tsubTail σ)) 0 := fun σ => by
        rw [fin3_eq]; rfl
      have hOne : QuotRel S RA RR DSub.id (.papp (σ1 3) .one) (tsubTail (tsubTail (tsubTail (tsubTail σ1))) 0) := by
        rw [h3 σ1]
        have h0 := papp_one_eq hp
        rwa [CubPer.dshift, CubPer.res_rel, DSub.single_shift] at h0
      obtain ⟨R0, hR0⟩ := hC1' hΦ (ctxRel_snoc_ext (ctxRel_refl_left hΓ6.1.1.1.1.1.1) (semTyAt_refl_left hQ0) hOne)
      rw [ty_tsubst_cons, ty_tsubst_cons] at hR0
      have hEqR0 : R0 = RC := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC1 l) hR0)
        (semTyAt_mono (Nat.le_max_right lC1 l) hRC)
      subst R0
      obtain ⟨lv, Rv, hRv, hv⟩ := hΓ6.2
      have hRv' : SemTyAt S lv
          ((C1.dsubst ρ).tsubst (tsubCons (tsubTail (tsubTail (tsubTail (tsubTail σ1))) 0)
            (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail σ1))))))))
          ((C1.dsubst ρ).tsubst (tsubCons (tsubTail (tsubTail (tsubTail (tsubTail σ2))) 0)
            (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail σ2)))))))) Rv := by
        have hEq : ∀ (σ : TSub k 0 (n + 6)),
            ((C1.tren TRen.quotSetY).dsubst ρ).tsubst (tsubTail σ) =
            (C1.dsubst ρ).tsubst (tsubCons (tsubTail (tsubTail (tsubTail (tsubTail σ))) 0)
              (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail σ))))))) := fun σ => by
          rw [Ty.dsubst_tren_comm, Ty.tsubst_tren]; congr 1; funext x
          refine Fin.cases ?_ (fun _ => rfl) x
          rw [TRen.quotSetY, Fin.cases_zero, fin3_eq]; rfl
        rwa [hEq σ1, hEq σ2] at hRv
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRv'
      have hEqRv : Rv = RC := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lv lC1) hRv')
        (semTyAt_mono (Nat.le_max_right lv lC1) (semTyAt_refl_right hR0))
      subst hEqRv
      exact hv
  -- 5. hq : PathP (j. C[q @ j]) u v in Γ7
  have hDomHq : TyEqOk S Φ Γ7
      (.pathP (C1.dshift.tsubst TSub.quotSetQ) (.var 2) (.var 1))
      (.pathP (C2.dshift.tsubst TSub.quotSetQ) (.var 2) (.var 1)) := by
    refine tyEqOk_pathP ?_ ?_ ?_
    · obtain ⟨lC, hC'⟩ := hC
      refine ⟨lC, fun {k θ τ1 τ2} hΦk hΓ7k => ?_⟩
      have hΦ0 : FaceSat (DSub.comp θ DSub.shift) Φ := fun ψ hψ => by
        have := hΦk ψ.dshift (List.mem_map.mpr ⟨ψ, hψ, rfl⟩)
        rwa [Cof.dshift, cofSat_dsubst] at this
      have hΓ4k : CtxRel S Γ4 (DSub.comp θ DSub.shift)
          (tsubTail (tsubTail (tsubTail τ1))) (tsubTail (tsubTail (tsubTail τ2))) :=
        ctxRel_dshift_iff.mp hΓ7k.1.1.1
      obtain ⟨_, RA, RR, _, _, hQ0, _, _, _, hq⟩ := quotSet_unpack_pq hA hR hΦ0 hΓ4k
      have hqθ : QuotRel S RA RR DSub.id (.papp (τ1 3) (θ 0)) (.papp (τ2 3) (θ 0)) := by
        have h0 := hq.1 DSub.id (θ 0)
        rw [CubPer.dshift, CubPer.res_rel, dsubExt_comp_shift, DSub.id_comp, Tm.dsubst_id, Tm.dsubst_id] at h0
        have h3 : ∀ (τ : TSub k 0 (n + 7)), τ (3 : Fin (n + 7)) = tsubTail (tsubTail (tsubTail τ)) 0 := fun τ => by
          rw [fin3_eq]; rfl
        rw [h3 τ1, h3 τ2]; exact h0
      obtain ⟨RC, hRC⟩ := hC' hΦ0 (ctxRel_snoc_ext hΓ4k.1.1.1.1 hQ0 hqθ)
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRC
      refine ⟨RC, ?_⟩
      rw [ty_eval_quotSetQ, ty_eval_quotSetQ]; exact hRC
    · obtain ⟨lC1, hC1'⟩ := hC1
      intro k ρ σ1 σ2 hΦ hΓ7 l RC hRC
      obtain ⟨lQ, RA, RR, _, _, hQ0, _, _, _, hq⟩ := quotSet_unpack_pq hA hR hΦ hΓ7.1.1.1
      rw [ty_eval_quotSetQ_dsubst1, ty_eval_quotSetQ_dsubst1, Dim.subst_zero] at hRC
      have h3 : ∀ (σ : TSub k 0 (n + 7)), σ (3 : Fin (n + 7)) = tsubTail (tsubTail (tsubTail σ)) 0 := fun σ => by
        rw [fin3_eq]; rfl
      have hZero : QuotRel S RA RR DSub.id (.papp (σ1 3) .zero)
          (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail σ1))))) 0) := by
        rw [h3 σ1]
        have h0 := papp_zero_eq hq
        rwa [CubPer.dshift, CubPer.res_rel, DSub.single_shift] at h0
      obtain ⟨R0, hR0⟩ := hC1' hΦ (ctxRel_snoc_ext (ctxRel_refl_left hΓ7.1.1.1.1.1.1.1) (semTyAt_refl_left hQ0) hZero)
      rw [ty_tsubst_cons, ty_tsubst_cons] at hR0
      have hEqR0 : R0 = RC := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC1 l) hR0)
        (semTyAt_mono (Nat.le_max_right lC1 l) hRC)
      subst R0
      obtain ⟨lu, Ru, hRu, hu⟩ := hΓ7.1.1.2
      have hRu' : SemTyAt S lu
          ((C1.dsubst ρ).tsubst (tsubCons (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail σ1))))) 0)
            (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail σ1)))))))))
          ((C1.dsubst ρ).tsubst (tsubCons (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail σ2))))) 0)
            (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail σ2))))))))) Ru := by
        have hEq : ∀ (σ : TSub k 0 (n + 7)),
            ((C1.tren TRen.quotSetX).dsubst ρ).tsubst (tsubTail (tsubTail (tsubTail σ))) =
            (C1.dsubst ρ).tsubst (tsubCons (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail σ))))) 0)
              (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail σ)))))))) := fun σ => by
          rw [Ty.dsubst_tren_comm, Ty.tsubst_tren]; congr 1; funext x
          refine Fin.cases ?_ (fun _ => rfl) x
          rw [TRen.quotSetX, Fin.cases_zero, fin3_eq]; rfl
        rwa [hEq σ1, hEq σ2] at hRu
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRu'
      have hEqRu : Ru = RC := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lu lC1) hRu')
        (semTyAt_mono (Nat.le_max_right lu lC1) (semTyAt_refl_right hR0))
      subst hEqRu
      have h2 : ∀ (σ : TSub k 0 (n + 7)), σ (2 : Fin (n + 7)) = tsubTail (tsubTail σ) 0 := fun σ => by
        rw [fin2_eq]; rfl
      simpa only [Tm.dsubst, Tm.tsubst, h2] using hu
    · obtain ⟨lC1, hC1'⟩ := hC1
      intro k ρ σ1 σ2 hΦ hΓ7 l RC hRC
      obtain ⟨lQ, RA, RR, _, _, hQ0, _, _, _, hq⟩ := quotSet_unpack_pq hA hR hΦ hΓ7.1.1.1
      rw [ty_eval_quotSetQ_dsubst1, ty_eval_quotSetQ_dsubst1, Dim.subst_one] at hRC
      have h3 : ∀ (σ : TSub k 0 (n + 7)), σ (3 : Fin (n + 7)) = tsubTail (tsubTail (tsubTail σ)) 0 := fun σ => by
        rw [fin3_eq]; rfl
      have hOne : QuotRel S RA RR DSub.id (.papp (σ1 3) .one)
          (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail σ1)))) 0) := by
        rw [h3 σ1]
        have h0 := papp_one_eq hq
        rwa [CubPer.dshift, CubPer.res_rel, DSub.single_shift] at h0
      obtain ⟨R0, hR0⟩ := hC1' hΦ (ctxRel_snoc_ext (ctxRel_refl_left hΓ7.1.1.1.1.1.1.1) (semTyAt_refl_left hQ0) hOne)
      rw [ty_tsubst_cons, ty_tsubst_cons] at hR0
      have hEqR0 : R0 = RC := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC1 l) hR0)
        (semTyAt_mono (Nat.le_max_right lC1 l) hRC)
      subst R0
      obtain ⟨lv, Rv, hRv, hv⟩ := hΓ7.1.2
      have hRv' : SemTyAt S lv
          ((C1.dsubst ρ).tsubst (tsubCons (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail σ1)))) 0)
            (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail σ1)))))))))
          ((C1.dsubst ρ).tsubst (tsubCons (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail σ2)))) 0)
            (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail σ2))))))))) Rv := by
        have hEq : ∀ (σ : TSub k 0 (n + 7)),
            ((C1.tren TRen.quotSetY).dsubst ρ).tsubst (tsubTail (tsubTail σ)) =
            (C1.dsubst ρ).tsubst (tsubCons (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail σ)))) 0)
              (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail σ)))))))) := fun σ => by
          rw [Ty.dsubst_tren_comm, Ty.tsubst_tren]; congr 1; funext x
          refine Fin.cases ?_ (fun _ => rfl) x
          rw [TRen.quotSetY, Fin.cases_zero, fin3_eq]; rfl
        rwa [hEq σ1, hEq σ2] at hRv
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRv'
      have hEqRv : Rv = RC := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lv lC1) hRv')
        (semTyAt_mono (Nat.le_max_right lv lC1) (semTyAt_refl_right hR0))
      subst hEqRv
      have h1 : ∀ (σ : TSub k 0 (n + 7)), σ (1 : Fin (n + 7)) = tsubTail σ 0 := fun σ => by
        rw [fin1_eq]; rfl
      simpa only [Tm.dsubst, Tm.tsubst, h1] using hv
  -- 6. Outer PathP body in Γ8
  have hBody : TyEqOk S Φ Γ8
      (.pathP (.pathP (C1.dshift.dshift.tsubst TSub.quotTruncSub) (.var 3) (.var 2)) (.var 1) (.var 0))
      (.pathP (.pathP (C2.dshift.dshift.tsubst TSub.quotTruncSub) (.var 3) (.var 2)) (.var 1) (.var 0)) := by
    refine tyEqOk_pathP ?_ ?_ ?_
    · -- Outer line: PathP (j. C[quotTrunc x y p q i j]) u v in Φ.dshift, Γ8.dshift
      refine tyEqOk_pathP ?_ ?_ ?_
      · -- Inner line: C[quotTrunc x y p q i j] in Φ.dshift.dshift, Γ8.dshift.dshift
        obtain ⟨lC, hC'⟩ := hC
        refine ⟨lC, fun {k θ τ1 τ2} hΦk hΓ8k => ?_⟩
        have hΦ1 : FaceSat (DSub.comp θ DSub.shift) Φ.dshift := fun ψ hψ => by
          have := hΦk ψ.dshift (List.mem_map.mpr ⟨ψ, hψ, rfl⟩)
          rwa [Cof.dshift, cofSat_dsubst] at this
        have hΦ0 : FaceSat (DSub.comp (DSub.comp θ DSub.shift) DSub.shift) Φ := fun ψ hψ => by
          have := hΦ1 ψ.dshift (List.mem_map.mpr ⟨ψ, hψ, rfl⟩)
          rwa [Cof.dshift, cofSat_dsubst] at this
        have hΓ8' : CtxRel S Γ8 (DSub.comp (DSub.comp θ DSub.shift) DSub.shift) τ1 τ2 :=
          ctxRel_dshift_iff.mp (ctxRel_dshift_iff.mp hΓ8k)
        have hΓ4' := hΓ8'.1.1.1.1
        obtain ⟨_, RA, RR, hRA, hRR, hQ0, hx, hy, hp, hq⟩ := quotSet_unpack_pq hA hR hΦ0 hΓ4'
        have hAv := semTyAt_valid hRA
        have hRv : RelPerValid S RA RR := fun {_ _ _ _} ha0 ha1 => semTyAt_valid (hRR _ ha0 ha1)
        have h7 : ∀ (τ : TSub k 0 (n + 8)), τ (7 : Fin (n + 8)) = tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail τ)))))) 0 := fun τ => by rw [fin7_eq]; rfl
        have h6 : ∀ (τ : TSub k 0 (n + 8)), τ (6 : Fin (n + 8)) = tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail τ))))) 0 := fun τ => by rw [fin6_eq]; rfl
        have h5 : ∀ (τ : TSub k 0 (n + 8)), τ (5 : Fin (n + 8)) = tsubTail (tsubTail (tsubTail (tsubTail (tsubTail τ)))) 0 := fun τ => by rw [fin5_eq]; rfl
        have h4 : ∀ (τ : TSub k 0 (n + 8)), τ (4 : Fin (n + 8)) = tsubTail (tsubTail (tsubTail (tsubTail τ))) 0 := fun τ => by rw [fin4_eq]; rfl
        have hTrunc : QuotRel S RA RR DSub.id
            (.quotTrunc (τ1 7) (τ1 6) (τ1 5) (τ1 4) (θ 1) (θ 0))
            (.quotTrunc (τ2 7) (τ2 6) (τ2 5) (τ2 4) (θ 1) (θ 0)) := by
          rw [h7 τ1, h7 τ2, h6 τ1, h6 τ2, h5 τ1, h5 τ2, h4 τ1, h4 τ2]
          exact quotTrunc_ok hAv hRv (θ 1) (θ 0) hx hy
            (fun τ' s => by have h0 := hp.1 τ' s; rwa [CubPer.dshift, CubPer.res_rel, dsubExt_comp_shift, DSub.comp_id] at h0)
            (fun τ' => by have h0 := (papp_zero_eq hp).res hAv hRv τ'; simpa only [CubPer.dshift, CubPer.res_rel, DSub.single_shift, Tm.dsubst, Dim.subst_zero] using h0)
            (fun τ' => by have h0 := (papp_one_eq hp).res hAv hRv τ'; simpa only [CubPer.dshift, CubPer.res_rel, DSub.single_shift, Tm.dsubst, Dim.subst_one] using h0)
            (fun τ' => by have h0 := (papp_zero_eq ((perValid_pathP ((perValid_quot hAv hRv).res_valid DSub.shift)).refl_right hp)).res hAv hRv τ'; simpa only [CubPer.dshift, CubPer.res_rel, DSub.single_shift, Tm.dsubst, Dim.subst_zero] using h0.trans (hx.res hAv hRv τ'))
            (fun τ' => by have h0 := (papp_one_eq ((perValid_pathP ((perValid_quot hAv hRv).res_valid DSub.shift)).refl_right hp)).res hAv hRv τ'; simpa only [CubPer.dshift, CubPer.res_rel, DSub.single_shift, Tm.dsubst, Dim.subst_one] using h0.trans (hy.res hAv hRv τ'))
            (fun τ' s => by have h0 := hq.1 τ' s; rwa [CubPer.dshift, CubPer.res_rel, dsubExt_comp_shift, DSub.comp_id] at h0)
            (fun τ' => by have h0 := (papp_zero_eq hq).res hAv hRv τ'; simpa only [CubPer.dshift, CubPer.res_rel, DSub.single_shift, Tm.dsubst, Dim.subst_zero] using h0)
            (fun τ' => by have h0 := (papp_one_eq hq).res hAv hRv τ'; simpa only [CubPer.dshift, CubPer.res_rel, DSub.single_shift, Tm.dsubst, Dim.subst_one] using h0)
            (fun τ' => by have h0 := (papp_zero_eq ((perValid_pathP ((perValid_quot hAv hRv).res_valid DSub.shift)).refl_right hq)).res hAv hRv τ'; simpa only [CubPer.dshift, CubPer.res_rel, DSub.single_shift, Tm.dsubst, Dim.subst_zero] using h0.trans (hx.res hAv hRv τ'))
            (fun τ' => by have h0 := (papp_one_eq ((perValid_pathP ((perValid_quot hAv hRv).res_valid DSub.shift)).refl_right hq)).res hAv hRv τ'; simpa only [CubPer.dshift, CubPer.res_rel, DSub.single_shift, Tm.dsubst, Dim.subst_one] using h0.trans (hy.res hAv hRv τ'))
        obtain ⟨RC, hRC⟩ := hC' hΦ0 (ctxRel_snoc_ext hΓ4'.1.1.1.1 hQ0 hTrunc)
        rw [ty_tsubst_cons, ty_tsubst_cons] at hRC
        refine ⟨RC, ?_⟩
        rw [ty_eval_quotTruncSub, ty_eval_quotTruncSub]; exact hRC
      · -- Inner end 0: .var 3 = u
        obtain ⟨lC1, hC1'⟩ := hC1
        intro k θ τ1 τ2 hΦk hΓ8k l RC hRC
        have hΦ0 : FaceSat (DSub.comp θ DSub.shift) Φ := fun ψ hψ => by
          have := hΦk ψ.dshift (List.mem_map.mpr ⟨ψ, hψ, rfl⟩)
          rwa [Cof.dshift, cofSat_dsubst] at this
        have hΓ8' : CtxRel S Γ8 (DSub.comp θ DSub.shift) τ1 τ2 := ctxRel_dshift_iff.mp hΓ8k
        obtain ⟨_, RA, RR, hRA, hRR, hQ0, hx, _, hp, hq⟩ := quotSet_unpack_pq hA hR hΦ0 hΓ8'.1.1.1.1
        have hAv := semTyAt_valid hRA
        have hRv : RelPerValid S RA RR := fun {_ _ _ _} ha0 ha1 => semTyAt_valid (hRR _ ha0 ha1)
        rw [ty_eval_quotTruncSub_dsubst1, ty_eval_quotTruncSub_dsubst1, Dim.subst_zero] at hRC
        have h7 : ∀ (τ : TSub k 0 (n + 8)), τ (7 : Fin (n + 8)) = tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail τ)))))) 0 := fun τ => by rw [fin7_eq]; rfl
        have h6 : ∀ (τ : TSub k 0 (n + 8)), τ (6 : Fin (n + 8)) = tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail τ))))) 0 := fun τ => by rw [fin6_eq]; rfl
        have h5 : ∀ (τ : TSub k 0 (n + 8)), τ (5 : Fin (n + 8)) = tsubTail (tsubTail (tsubTail (tsubTail (tsubTail τ)))) 0 := fun τ => by rw [fin5_eq]; rfl
        have h4 : ∀ (τ : TSub k 0 (n + 8)), τ (4 : Fin (n + 8)) = tsubTail (tsubTail (tsubTail (tsubTail τ))) 0 := fun τ => by rw [fin4_eq]; rfl
        have hS0 : QuotRel S RA RR DSub.id (.quotTrunc (τ1 7) (τ1 6) (τ1 5) (τ1 4) (θ 0) .zero) (τ1 7) := by
          rw [h7 τ1, h6 τ1, h5 τ1, h4 τ1]
          exact quotTrunc_s0_eq hAv hRv (θ 0) hx.refl_left
            (fun τ' => by have h0 := (papp_zero_eq hp).res hAv hRv τ'; simpa only [CubPer.dshift, CubPer.res_rel, DSub.single_shift, Tm.dsubst, Dim.subst_zero] using h0)
            (fun τ' => by have h0 := (papp_zero_eq hq).res hAv hRv τ'; simpa only [CubPer.dshift, CubPer.res_rel, DSub.single_shift, Tm.dsubst, Dim.subst_zero] using h0)
        obtain ⟨R0, hR0⟩ := hC1' hΦ0 (ctxRel_snoc_ext (ctxRel_refl_left hΓ8'.1.1.1.1.1.1.1.1) (semTyAt_refl_left hQ0) hS0)
        rw [ty_tsubst_cons, ty_tsubst_cons] at hR0
        have hEqR0 : R0 = RC := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC1 l) hR0)
          (semTyAt_mono (Nat.le_max_right lC1 l) hRC)
        subst R0
        obtain ⟨lu, Ru, hRu, hu⟩ := hΓ8'.1.1.1.2
        have hRu' : SemTyAt S lu
            ((C1.dsubst (DSub.comp θ DSub.shift)).tsubst (tsubCons (τ1 7)
              (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail τ1))))))))))
            ((C1.dsubst (DSub.comp θ DSub.shift)).tsubst (tsubCons (τ2 7)
              (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail τ2)))))))))) Ru := by
          have hEq : ∀ (τ : TSub k 0 (n + 8)),
              ((C1.tren TRen.quotSetX).dsubst (DSub.comp θ DSub.shift)).tsubst (tsubTail (tsubTail (tsubTail (tsubTail τ)))) =
              (C1.dsubst (DSub.comp θ DSub.shift)).tsubst (tsubCons (τ 7)
                (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail τ))))))))) := fun τ => by
            rw [Ty.dsubst_tren_comm, Ty.tsubst_tren]; congr 1; funext x
            refine Fin.cases ?_ (fun _ => rfl) x
            rw [TRen.quotSetX, Fin.cases_zero, fin3_eq, h7 τ]; rfl
          rwa [hEq τ1, hEq τ2] at hRu
        rw [ty_tsubst_cons, ty_tsubst_cons] at hRu'
        have hEqRu : Ru = RC := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lu lC1) hRu')
          (semTyAt_mono (Nat.le_max_right lu lC1) (semTyAt_refl_right hR0))
        subst hEqRu
        have h3 : ∀ (τ : TSub k 0 (n + 8)), τ (3 : Fin (n + 8)) = tsubTail (tsubTail (tsubTail τ)) 0 := fun τ => by
          rw [fin3_eq]; rfl
        simpa only [Tm.dsubst, Tm.tsubst, h3] using hu
      · -- Inner end 1: .var 2 = v
        obtain ⟨lC1, hC1'⟩ := hC1
        intro k θ τ1 τ2 hΦk hΓ8k l RC hRC
        have hΦ0 : FaceSat (DSub.comp θ DSub.shift) Φ := fun ψ hψ => by
          have := hΦk ψ.dshift (List.mem_map.mpr ⟨ψ, hψ, rfl⟩)
          rwa [Cof.dshift, cofSat_dsubst] at this
        have hΓ8' : CtxRel S Γ8 (DSub.comp θ DSub.shift) τ1 τ2 := ctxRel_dshift_iff.mp hΓ8k
        obtain ⟨_, RA, RR, hRA, hRR, hQ0, _, hy, hp, hq⟩ := quotSet_unpack_pq hA hR hΦ0 hΓ8'.1.1.1.1
        have hAv := semTyAt_valid hRA
        have hRv : RelPerValid S RA RR := fun {_ _ _ _} ha0 ha1 => semTyAt_valid (hRR _ ha0 ha1)
        rw [ty_eval_quotTruncSub_dsubst1, ty_eval_quotTruncSub_dsubst1, Dim.subst_one] at hRC
        have h7 : ∀ (τ : TSub k 0 (n + 8)), τ (7 : Fin (n + 8)) = tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail τ)))))) 0 := fun τ => by rw [fin7_eq]; rfl
        have h6 : ∀ (τ : TSub k 0 (n + 8)), τ (6 : Fin (n + 8)) = tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail τ))))) 0 := fun τ => by rw [fin6_eq]; rfl
        have h5 : ∀ (τ : TSub k 0 (n + 8)), τ (5 : Fin (n + 8)) = tsubTail (tsubTail (tsubTail (tsubTail (tsubTail τ)))) 0 := fun τ => by rw [fin5_eq]; rfl
        have h4 : ∀ (τ : TSub k 0 (n + 8)), τ (4 : Fin (n + 8)) = tsubTail (tsubTail (tsubTail (tsubTail τ))) 0 := fun τ => by rw [fin4_eq]; rfl
        have hS1 : QuotRel S RA RR DSub.id (.quotTrunc (τ1 7) (τ1 6) (τ1 5) (τ1 4) (θ 0) .one) (τ1 6) := by
          rw [h7 τ1, h6 τ1, h5 τ1, h4 τ1]
          exact quotTrunc_s1_eq hAv hRv (θ 0) hy.refl_left
            (fun τ' => by have h0 := (papp_one_eq hp).res hAv hRv τ'; simpa only [CubPer.dshift, CubPer.res_rel, DSub.single_shift, Tm.dsubst, Dim.subst_one] using h0)
            (fun τ' => by have h0 := (papp_one_eq hq).res hAv hRv τ'; simpa only [CubPer.dshift, CubPer.res_rel, DSub.single_shift, Tm.dsubst, Dim.subst_one] using h0)
        obtain ⟨R0, hR0⟩ := hC1' hΦ0 (ctxRel_snoc_ext (ctxRel_refl_left hΓ8'.1.1.1.1.1.1.1.1) (semTyAt_refl_left hQ0) hS1)
        rw [ty_tsubst_cons, ty_tsubst_cons] at hR0
        have hEqR0 : R0 = RC := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC1 l) hR0)
          (semTyAt_mono (Nat.le_max_right lC1 l) hRC)
        subst R0
        obtain ⟨lv, Rv, hRv, hv⟩ := hΓ8'.1.1.2
        have hRv' : SemTyAt S lv
            ((C1.dsubst (DSub.comp θ DSub.shift)).tsubst (tsubCons (τ1 6)
              (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail τ1))))))))))
            ((C1.dsubst (DSub.comp θ DSub.shift)).tsubst (tsubCons (τ2 6)
              (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail τ2)))))))))) Rv := by
          have hEq : ∀ (τ : TSub k 0 (n + 8)),
              ((C1.tren TRen.quotSetY).dsubst (DSub.comp θ DSub.shift)).tsubst (tsubTail (tsubTail (tsubTail τ))) =
              (C1.dsubst (DSub.comp θ DSub.shift)).tsubst (tsubCons (τ 6)
                (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail τ))))))))) := fun τ => by
            rw [Ty.dsubst_tren_comm, Ty.tsubst_tren]; congr 1; funext x
            refine Fin.cases ?_ (fun _ => rfl) x
            rw [TRen.quotSetY, Fin.cases_zero, fin3_eq, h6 τ]; rfl
          rwa [hEq τ1, hEq τ2] at hRv
        rw [ty_tsubst_cons, ty_tsubst_cons] at hRv'
        have hEqRv : Rv = RC := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lv lC1) hRv')
          (semTyAt_mono (Nat.le_max_right lv lC1) (semTyAt_refl_right hR0))
        subst hEqRv
        have h2 : ∀ (τ : TSub k 0 (n + 8)), τ (2 : Fin (n + 8)) = tsubTail (tsubTail τ) 0 := fun τ => by
          rw [fin2_eq]; rfl
        simpa only [Tm.dsubst, Tm.tsubst, h2] using hv
    · -- Outer end 0: .var 1 = hp
      obtain ⟨lC1, hC1'⟩ := hC1
      intro k ρ σ1 σ2 hΦ hΓ8 l RP hRP
      obtain ⟨_, RA, RR, hRA, hRR, hQ0, _, _, hp, _⟩ := quotSet_unpack_pq hA hR hΦ hΓ8.1.1.1.1
      have hAv := semTyAt_valid hRA
      have hRv : RelPerValid S RA RR := fun {_ _ _ _} ha0 ha1 => semTyAt_valid (hRR _ ha0 ha1)
      obtain ⟨lhp, Rhp, hRhp, hhp⟩ := hΓ8.1.2
      -- Both hRP and hRhp are PathP types with the same endpoints u, v and equivalent lines
      obtain ⟨RL_rp, hRL_rp, _, _, rfl⟩ := semTyAt_pathP_inj (by
        simpa only [Ty.dsubst1, Ty.dsubst, Ty.tsubst, Tm.dsubst, Tm.tsubst] using hRP)
      obtain ⟨RL_hp, hRL_hp, _, _, rfl⟩ := semTyAt_pathP_inj (by
        simpa only [Ty.dsubst, Ty.tsubst, Tm.dsubst, Tm.tsubst] using hRhp)
      have hEqLine : RL_hp = RL_rp := by
        have hΦsh := faceSat_mono DSub.shift hΦ
        have hQsh := semTyAt_dsubst DSub.shift (semTyAt_refl_left hQ0)
        simp only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] at hQsh
        have hp_sh : QuotRel S (RA.res DSub.shift) (RR.res DSub.shift) DSub.id
            (.papp (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail σ1)))) 0).dshift (.var 0))
            (.papp (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail σ1)))) 0).dshift (.var 0)) := by
          have h0 := hp.1 DSub.shift (.var 0)
          rw [CubPer.dshift, CubPer.res_rel, dsubExt_comp_shift, DSub.comp_id] at h0
          change (QuotPer S (RA.res DSub.shift) (RR.res DSub.shift)).rel DSub.id _ _
          rw [← quotPer_res, CubPer.res_rel, DSub.id_comp]
          exact h0.refl_left
        have hR0 : QuotRel S (RA.res DSub.shift) (RR.res DSub.shift) DSub.id
            (.quotTrunc (σ1 7).dshift (σ1 6).dshift (σ1 5).dshift (σ1 4).dshift .zero (.var 0))
            (.papp (σ1 5).dshift (.var 0)) := by
          have h5 : σ1 (5 : Fin (n + 8)) = tsubTail (tsubTail (tsubTail (tsubTail (tsubTail σ1)))) 0 := by rw [fin5_eq]; rfl
          rw [h5]
          exact quotTrunc_r0_eq (hAv.res_valid DSub.shift) (relPerValid_res DSub.shift hRv) hp_sh
        obtain ⟨Rm, hRm⟩ := hC1' hΦsh (ctxRel_snoc_ext (ctxRel_refl_left (ctxRel_res DSub.shift hΓ8.1.1.1.1.1.1.1.1))
          (by simpa only [quotPer_res] using hQsh) (by simpa only [quotPer_res, QuotPer] using hR0))
        rw [ty_tsubst_cons, ty_tsubst_cons] at hRm
        have hEqA : ((((C1.dshift.dshift.tsubst TSub.quotTruncSub).dsubst (DSub.lift (DSub.single .zero))).dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1)) =
            ((C1.dsubst (DSub.comp DSub.shift ρ)).tsubst (TSub.lift (TSub.dsubst DSub.shift (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail σ1))))))))))).tsubst1
              (.quotTrunc (σ1 7).dshift (σ1 6).dshift (σ1 5).dshift (σ1 4).dshift .zero (.var 0)) := by
          rw [Ty.dsubst_comp, ty_eval_quotTruncSub]
          have hSh : DSub.comp (DSub.comp (DSub.comp (DSub.lift ρ) (DSub.lift (DSub.single .zero))) DSub.shift) DSub.shift = DSub.comp DSub.shift ρ := by
            funext x; simp only [DSub.comp, DSub.lift, DSub.single, DSub.shift, Fin.cases_succ, Dim.subst_var]
          have h1 : DSub.comp (DSub.lift ρ) (DSub.lift (DSub.single .zero)) (1 : Fin (d + 2)) = .zero := rfl
          have h0' : DSub.comp (DSub.lift ρ) (DSub.lift (DSub.single .zero)) (0 : Fin (d + 2)) = .var 0 := rfl
          rw [hSh, h1, h0']
          congr 1
        have hEqB : (((C1.dshift.tsubst TSub.quotSetP).dsubst (DSub.lift ρ)).tsubst (TSub.dshift (tsubTail (tsubTail σ1)))) =
            ((C1.dsubst (DSub.comp DSub.shift ρ)).tsubst (TSub.lift (TSub.dsubst DSub.shift (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail σ1))))))))))).tsubst1
              (.papp (σ1 5).dshift (.var 0)) := by
          rw [ty_eval_quotSetP, DSub.shift_lift]
          have h0' : DSub.lift ρ (0 : Fin (d + 1)) = .var 0 := rfl
          have h3' : TSub.dshift (tsubTail (tsubTail σ1)) (3 : Fin (n + 6)) = (σ1 5).dshift := by
            simp only [TSub.dshift, fin3_eq, fin5_eq]; rfl
          rw [h0', h3']; rfl
        rw [hEqA] at hRL_rp
        rw [hEqB] at hRL_hp
        have hE1 : Rm = RL_rp := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC1 l) hRm)
          (semTyAt_mono (Nat.le_max_right lC1 l) hRL_rp)
        have hE2 : Rm = RL_hp := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC1 lhp) (semTyAt_refl_right hRm))
          (semTyAt_mono (Nat.le_max_right lC1 lhp) hRL_hp)
        exact hE2.symm.trans hE1
      subst hEqLine
      have hU : σ1 (3 : Fin (n + 8)) = tsubTail (tsubTail σ1) (1 : Fin (n + 6)) := by
        rw [fin3_eq, fin1_eq]; rfl
      have hV : σ1 (2 : Fin (n + 8)) = tsubTail (tsubTail σ1) (0 : Fin (n + 6)) := by
        rw [fin2_eq]; rfl
      have h1 : ∀ (σ : TSub k 0 (n + 8)), σ (1 : Fin (n + 8)) = tsubTail σ 0 := fun σ => by
        rw [fin1_eq]; rfl
      simpa only [Tm.dsubst, Tm.tsubst, hU, hV, h1] using hhp
    · -- Outer end 1: .var 0 = hq
      obtain ⟨lC1, hC1'⟩ := hC1
      intro k ρ σ1 σ2 hΦ hΓ8 l RP hRP
      obtain ⟨_, RA, RR, hRA, hRR, hQ0, _, _, _, hq⟩ := quotSet_unpack_pq hA hR hΦ hΓ8.1.1.1.1
      have hAv := semTyAt_valid hRA
      have hRv : RelPerValid S RA RR := fun {_ _ _ _} ha0 ha1 => semTyAt_valid (hRR _ ha0 ha1)
      obtain ⟨lhq, Rhq, hRhq, hhq⟩ := hΓ8.2
      obtain ⟨RL_rp, hRL_rp, _, _, rfl⟩ := semTyAt_pathP_inj (by
        simpa only [Ty.dsubst1, Ty.dsubst, Ty.tsubst, Tm.dsubst, Tm.tsubst] using hRP)
      obtain ⟨RL_hq, hRL_hq, _, _, rfl⟩ := semTyAt_pathP_inj (by
        simpa only [Ty.dsubst, Ty.tsubst, Tm.dsubst, Tm.tsubst] using hRhq)
      have hEqLine : RL_hq = RL_rp := by
        have hΦsh := faceSat_mono DSub.shift hΦ
        have hQsh := semTyAt_dsubst DSub.shift (semTyAt_refl_left hQ0)
        simp only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] at hQsh
        have hq_sh : QuotRel S (RA.res DSub.shift) (RR.res DSub.shift) DSub.id
            (.papp (tsubTail (tsubTail (tsubTail (tsubTail σ1))) 0).dshift (.var 0))
            (.papp (tsubTail (tsubTail (tsubTail (tsubTail σ1))) 0).dshift (.var 0)) := by
          have h0 := hq.1 DSub.shift (.var 0)
          rw [CubPer.dshift, CubPer.res_rel, dsubExt_comp_shift, DSub.comp_id] at h0
          change (QuotPer S (RA.res DSub.shift) (RR.res DSub.shift)).rel DSub.id _ _
          rw [← quotPer_res, CubPer.res_rel, DSub.id_comp]
          exact h0.refl_left
        have hR1 : QuotRel S (RA.res DSub.shift) (RR.res DSub.shift) DSub.id
            (.quotTrunc (σ1 7).dshift (σ1 6).dshift (σ1 5).dshift (σ1 4).dshift .one (.var 0))
            (.papp (σ1 4).dshift (.var 0)) := by
          have h4 : σ1 (4 : Fin (n + 8)) = tsubTail (tsubTail (tsubTail (tsubTail σ1))) 0 := by rw [fin4_eq]; rfl
          rw [h4]
          exact quotTrunc_r1_eq (hAv.res_valid DSub.shift) (relPerValid_res DSub.shift hRv) hq_sh
        obtain ⟨Rm, hRm⟩ := hC1' hΦsh (ctxRel_snoc_ext (ctxRel_refl_left (ctxRel_res DSub.shift hΓ8.1.1.1.1.1.1.1.1))
          (by simpa only [quotPer_res] using hQsh) (by simpa only [quotPer_res, QuotPer] using hR1))
        rw [ty_tsubst_cons, ty_tsubst_cons] at hRm
        have hEqA : ((((C1.dshift.dshift.tsubst TSub.quotTruncSub).dsubst (DSub.lift (DSub.single .one))).dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1)) =
            ((C1.dsubst (DSub.comp DSub.shift ρ)).tsubst (TSub.lift (TSub.dsubst DSub.shift (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail σ1))))))))))).tsubst1
              (.quotTrunc (σ1 7).dshift (σ1 6).dshift (σ1 5).dshift (σ1 4).dshift .one (.var 0)) := by
          rw [Ty.dsubst_comp, ty_eval_quotTruncSub]
          have hSh : DSub.comp (DSub.comp (DSub.comp (DSub.lift ρ) (DSub.lift (DSub.single .one))) DSub.shift) DSub.shift = DSub.comp DSub.shift ρ := by
            funext x; simp only [DSub.comp, DSub.lift, DSub.single, DSub.shift, Fin.cases_succ, Dim.subst_var]
          have h1 : DSub.comp (DSub.lift ρ) (DSub.lift (DSub.single .one)) (1 : Fin (d + 2)) = .one := rfl
          have h0' : DSub.comp (DSub.lift ρ) (DSub.lift (DSub.single .one)) (0 : Fin (d + 2)) = .var 0 := rfl
          rw [hSh, h1, h0']
          congr 1
        have hEqB : (((C1.dshift.tsubst TSub.quotSetQ).dsubst (DSub.lift ρ)).tsubst (TSub.dshift (tsubTail σ1))) =
            ((C1.dsubst (DSub.comp DSub.shift ρ)).tsubst (TSub.lift (TSub.dsubst DSub.shift (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail (tsubTail σ1))))))))))).tsubst1
              (.papp (σ1 4).dshift (.var 0)) := by
          rw [ty_eval_quotSetQ, DSub.shift_lift]
          have h0' : DSub.lift ρ (0 : Fin (d + 1)) = .var 0 := rfl
          have h3' : TSub.dshift (tsubTail σ1) (3 : Fin (n + 7)) = (σ1 4).dshift := by
            simp only [TSub.dshift, fin3_eq, fin4_eq]; rfl
          rw [h0', h3']; rfl
        rw [hEqA] at hRL_rp
        rw [hEqB] at hRL_hq
        have hE1 : Rm = RL_rp := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC1 l) hRm)
          (semTyAt_mono (Nat.le_max_right lC1 l) hRL_rp)
        have hE2 : Rm = RL_hq := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left lC1 lhq) (semTyAt_refl_right hRm))
          (semTyAt_mono (Nat.le_max_right lC1 lhq) hRL_hq)
        exact hE2.symm.trans hE1
      subst hEqLine
      have hU : σ1 (3 : Fin (n + 8)) = tsubTail σ1 (2 : Fin (n + 7)) := by
        rw [fin3_eq, fin2_eq]; rfl
      have hV : σ1 (2 : Fin (n + 8)) = tsubTail σ1 (1 : Fin (n + 7)) := by
        rw [fin2_eq, fin1_eq]; rfl
      simpa only [Tm.dsubst, Tm.tsubst, hU, hV] using hhq
  exact tyEqOk_pi hQ (tyEqOk_pi (tyEqOk_tshift_q hQ) (tyEqOk_pi hDomP (tyEqOk_pi hDomQ
    (tyEqOk_pi hDomU (tyEqOk_pi hDomV (tyEqOk_pi hDomHp (tyEqOk_pi hDomHq hBody)))))))

/-! ## 5. Semantic Unpackers (`quotEqTy_apply`, `quotSetTy_apply`) -/

/-- Unpack a semantic proof `eq1 ~ eq2` of `quotEqTy A1' R1' C1' f1'` at `a0, a1, rel`. -/
theorem quotEqTy_apply {S : Sig} {k leq lA lR lL : Nat}
    {A1' A2' : Ty k 0} {R1' R2' : Ty k 2} {C1' C2' : Ty k 1} {f1' f2' : Tm k 1}
    {TR' : Ty k 0} {TL' : Ty (k + 1) 0}
    {Req RA Rrel : CubPer k} {R_line : CubPer (k + 1)}
    {eq1 eq2 a01 a02 a11 a12 rel1 rel2 : Tm k 0}
    (hReq : SemTyAt S leq (quotEqTy A1' R1' C1' f1') (quotEqTy A2' R2' C2' f2') Req)
    (heq : Req.rel DSub.id eq1 eq2)
    (hRA : SemTyAt S lA A1' A2' RA)
    (ha0 : RA.rel DSub.id a01 a02)
    (ha1 : RA.rel DSub.id a11 a12)
    (hRrel : SemTyAt S lR (R1'.tsubst2 a01 a11) TR' Rrel)
    (hrel : Rrel.rel DSub.id rel1 rel2)
    (hRL : SemTyAt S lL (C1'.dshift.tsubst1 (.quotEq a01.dshift a11.dshift rel1.dshift (.var 0))) TL' R_line) :
    (PathPPer R_line (f1'.tsubst1 a01) (f1'.tsubst1 a11)).rel DSub.id
      (.app (.app (.app eq1 a01) a11) rel1)
      (.app (.app (.app eq2 a02) a12) rel2) := by
  -- Step 1: a0
  obtain ⟨RT1, RB1, hT1, hB1, rfl⟩ := semTyAt_pi_inj hReq
  have hEqT1 : RT1 = RA := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left leq lA) hT1)
    (semTyAt_mono (Nat.le_max_right leq lA) hRA)
  subst RT1
  have h1 := app_ok heq ha0
  have hR1 := hB1 DSub.id ha0
  simp only [Ty.dsubst_id, Ty.tsubst1, Ty.tsubst, ty_tshift_tsubst1_closed_q] at hR1
  -- Step 2: a1
  obtain ⟨RT2, RB2, hT2, hB2, hEq2⟩ := semTyAt_pi_inj hR1
  rw [hEq2] at h1
  have hEqT2 : RT2 = RA := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left leq lA) hT2)
    (semTyAt_mono (Nat.le_max_right leq lA) hRA)
  subst RT2
  have h2 := app_ok h1 ha1
  have hR2 := hB2 DSub.id ha1
  simp only [Ty.dsubst_id, Ty.tsubst1, Ty.tsubst, Ty.tsubst_comp] at hR2
  -- Step 3: rel
  obtain ⟨RT3, RB3, hT3, hB3, hEq3⟩ := semTyAt_pi_inj hR2
  rw [hEq3] at h2
  have hRel_eq : R1'.tsubst (TSub.comp (TSub.single a11) (TSub.lift (TSub.single a01))) = R1'.tsubst2 a01 a11 := by
    rw [Ty.tsubst2]; congr 1; funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => Fin.elim0 k) j) i
    · simp only [TSub.comp, TSub.lift, TSub.single, TSub.pair2, Fin.cases_zero, Tm.tsubst]
    · simp only [TSub.comp, TSub.lift, TSub.single, TSub.pair2, Fin.cases_succ, Fin.cases_zero,
        tm_tren_succ_tsubst_single_q]
  rw [hRel_eq] at hT3
  have hEqT3 : RT3 = Rrel := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left leq lR) hT3)
    (semTyAt_mono (Nat.le_max_right leq lR) hRrel)
  subst RT3
  have h3 := app_ok h2 hrel
  have hR3 := hB3 DSub.id hrel
  simp only [Ty.dsubst_id, Ty.tsubst1, Ty.tsubst, Ty.tsubst_comp] at hR3
  -- Step 4: unpack PathPPer
  obtain ⟨RL', hL', _, _, hEq4⟩ := semTyAt_pathP_inj hR3
  rw [hEq4] at h3
  have hLine_eq :
      C1'.dshift.tsubst
        (TSub.comp (TSub.dshift (TSub.single rel1))
          (TSub.comp (TSub.dshift (TSub.lift (TSub.single a11)))
            (TSub.comp (TSub.dshift (TSub.lift (TSub.lift (TSub.single a01)))) TSub.quotEqSub))) =
      C1'.dshift.tsubst1 (.quotEq a01.dshift a11.dshift rel1.dshift (.var 0)) := by
    rw [Ty.tsubst1]; congr 1; funext i; refine Fin.cases ?_ (fun j => Fin.elim0 j) i
    have h2' : (2 : Fin 3) = (0 : Fin 1).succ.succ := rfl
    have h1' : (1 : Fin 3) = (0 : Fin 2).succ := rfl
    simp only [TSub.comp, TSub.quotEqSub, TSub.dshift, TSub.dsubst_lift, tsub_dsubst_single_q,
      h2', h1', Fin.cases_zero, Fin.cases_succ, Tm.tsubst, Tm.tren, TRen.shift, TSub.lift, TSub.single,
      Tm.dshift, Tm.tren_comp, tm_closed_tsubst_gen, tm_tren_closed_zero]
  rw [hLine_eq] at hL'
  have hEqL : RL' = R_line := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left leq lL) hL')
    (semTyAt_mono (Nat.le_max_right leq lL) hRL)
  subst RL'
  have hEnd0 : ((((f1'.tren TRen.quotEqL).tsubst (TSub.lift (TSub.lift (TSub.single a01)))).tsubst
      (TSub.lift (TSub.single a11))).tsubst (TSub.single rel1)) = f1'.tsubst1 a01 := by
    rw [Tm.tsubst_comp, Tm.tsubst_comp, Tm.tsubst_tren, Tm.tsubst1]
    congr 1; funext i; refine Fin.cases ?_ (fun j => Fin.elim0 j) i
    have h2' : (2 : Fin 3) = (0 : Fin 1).succ.succ := rfl
    simp only [TRen.quotEqL, TSub.comp, TSub.lift, TSub.single, h2', Fin.cases_zero, Fin.cases_succ,
      TRen.shift, Tm.tren_comp, tm_closed_tsubst_gen, tm_tren_closed_zero]
  have hEnd1 : ((((f1'.tren TRen.quotEqR).tsubst (TSub.lift (TSub.lift (TSub.single a01)))).tsubst
      (TSub.lift (TSub.single a11))).tsubst (TSub.single rel1)) = f1'.tsubst1 a11 := by
    rw [Tm.tsubst_comp, Tm.tsubst_comp, Tm.tsubst_tren, Tm.tsubst1]
    congr 1; funext i; refine Fin.cases ?_ (fun j => Fin.elim0 j) i
    have h1' : (1 : Fin 3) = (0 : Fin 2).succ := rfl
    simp only [TRen.quotEqR, TSub.comp, TSub.lift, TSub.single, h1', Fin.cases_zero, Fin.cases_succ,
      Tm.tsubst, Tm.tren, TRen.shift, tm_closed_tsubst_gen, tm_tren_closed_zero]
  simpa only [hEnd0, hEnd1] using h3

set_option maxHeartbeats 1200000 in
/-- Unpack a semantic proof `tr1 ~ tr2` of `quotSetTy A1' R1' C1'` at `x, y, p, q, u, v, hp, hq`. -/
theorem quotSetTy_apply {S : Sig} {k ltr lQ lCx lCy lLp lLq lSq : Nat}
    {A1' A2' : Ty k 0} {R1' R2' : Ty k 2} {C1' C2' : Ty k 1}
    {Tx Ty' : Ty k 0} {TLp' TLq' : Ty (k + 1) 0} {TSq' : Ty (k + 2) 0}
    {Rtr RQ RCx RCy : CubPer k} {RLp RLq : CubPer (k + 1)} {R_sq : CubPer (k + 2)}
    {tr1 tr2 x1 x2 y1 y2 p1 p2 q1 q2 u1 u2 v1 v2 hp1 hp2 hq1 hq2 : Tm k 0}
    (hRtr : SemTyAt S ltr (quotSetTy A1' R1' C1') (quotSetTy A2' R2' C2') Rtr)
    (htr : Rtr.rel DSub.id tr1 tr2)
    (hRQ : SemTyAt S lQ (.quot A1' R1') (.quot A2' R2') RQ)
    (hx : RQ.rel DSub.id x1 x2)
    (hy : RQ.rel DSub.id y1 y2)
    (hp : (PathPPer RQ.dshift x1 y1).rel DSub.id p1 p2)
    (hq : (PathPPer RQ.dshift x1 y1).rel DSub.id q1 q2)
    (hRCx : SemTyAt S lCx (C1'.tsubst1 x1) Tx RCx)
    (hRCy : SemTyAt S lCy (C1'.tsubst1 y1) Ty' RCy)
    (hu : RCx.rel DSub.id u1 u2)
    (hv : RCy.rel DSub.id v1 v2)
    (hRLp : SemTyAt S lLp (C1'.dshift.tsubst1 (.papp p1.dshift (.var 0))) TLp' RLp)
    (hRLq : SemTyAt S lLq (C1'.dshift.tsubst1 (.papp q1.dshift (.var 0))) TLq' RLq)
    (hhp : (PathPPer RLp u1 v1).rel DSub.id hp1 hp2)
    (hhq : (PathPPer RLq u1 v1).rel DSub.id hq1 hq2)
    (hRSq : SemTyAt S lSq
      (C1'.dshift.dshift.tsubst1 (.quotTrunc x1.dshift.dshift y1.dshift.dshift p1.dshift.dshift q1.dshift.dshift (.var 1) (.var 0)))
      TSq' R_sq) :
    (PathPPer (PathPPer R_sq u1.dshift v1.dshift) hp1 hq1).rel DSub.id
      (.app (.app (.app (.app (.app (.app (.app (.app tr1 x1) y1) p1) q1) u1) v1) hp1) hq1)
      (.app (.app (.app (.app (.app (.app (.app (.app tr2 x2) y2) p2) q2) u2) v2) hp2) hq2) := by
  have hId0Ty : ∀ {m : Nat} (σ : TSub m 0 0) (T : Ty m 0), T.tsubst σ = T := fun σ T => by
    rw [show σ = TSub.id from funext fun x => Fin.elim0 x, Ty.tsubst_id]
  -- Step 1: x
  obtain ⟨RT1, RB1, hT1, hB1, rfl⟩ := semTyAt_pi_inj hRtr
  have hEqT1 : RT1 = RQ := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left ltr lQ) hT1)
    (semTyAt_mono (Nat.le_max_right ltr lQ) hRQ)
  subst RT1
  have h1 := app_ok htr hx
  have hR1 := hB1 DSub.id hx
  simp only [Ty.dsubst_id, Ty.tsubst1, Ty.tsubst, ty_tshift_tsubst1_closed_q] at hR1
  -- Step 2: y
  obtain ⟨RT2, RB2, hT2, hB2, hEq2⟩ := semTyAt_pi_inj hR1
  rw [hEq2] at h1
  have hEqT2 : RT2 = RQ := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left ltr lQ) hT2)
    (semTyAt_mono (Nat.le_max_right ltr lQ) hRQ)
  subst RT2
  have h2 := app_ok h1 hy
  have hR2 := hB2 DSub.id hy
  simp only [Ty.dsubst_id, Ty.tsubst1, Ty.tsubst, Ty.tsubst_comp] at hR2
  -- Step 3: p
  obtain ⟨RT3, RB3, hT3, hB3, hEq3⟩ := semTyAt_pi_inj hR2
  rw [hEq3] at h2
  have hP_dom : SemTyAt S lQ
      (.pathP ((((Ty.quot A1' R1').dshift.tren TRen.shift2).tsubst
        (TSub.dshift (TSub.lift (TSub.single x1)))).tsubst (TSub.dshift (TSub.single y1)))
        (((Tm.var 1).tsubst (TSub.lift (TSub.single x1))).tsubst (TSub.single y1))
        (((Tm.var 0).tsubst (TSub.lift (TSub.single x1))).tsubst (TSub.single y1)))
      (.pathP ((((Ty.quot A2' R2').dshift.tren TRen.shift2).tsubst
        (TSub.dshift (TSub.lift (TSub.single x2)))).tsubst (TSub.dshift (TSub.single y2)))
        (((Tm.var 1).tsubst (TSub.lift (TSub.single x2))).tsubst (TSub.single y2))
        (((Tm.var 0).tsubst (TSub.lift (TSub.single x2))).tsubst (TSub.single y2)))
      (PathPPer RQ.dshift x1 y1) := by
    have hL : ∀ (Q : Ty k 0) (x y : Tm k 0),
        (((Q.dshift.tren TRen.shift2).tsubst (TSub.dshift (TSub.lift (TSub.single x)))).tsubst (TSub.dshift (TSub.single y))) = Q.dshift :=
      fun Q x y => by rw [Ty.tsubst_comp, Ty.tsubst_tren]; exact hId0Ty _ _
    have hE1 : ∀ (x y : Tm k 0), (((Tm.var 1 : Tm k 2).tsubst (TSub.lift (TSub.single x))).tsubst (TSub.single y)) = x := fun x y => by
      have h1' : (1 : Fin 2) = (0 : Fin 1).succ := rfl
      simp only [h1', Tm.tsubst, TSub.lift, TSub.single, Fin.cases_zero, Fin.cases_succ,
        tm_closed_tsubst_gen, tm_tren_closed_zero]
    have hE0 : ∀ (x y : Tm k 0), (((Tm.var 0 : Tm k 2).tsubst (TSub.lift (TSub.single x))).tsubst (TSub.single y)) = y := fun _ _ => rfl
    rw [hL, hL, hE1, hE1, hE0, hE0]
    exact semTyAt_pathP (semTyAt_dsubst DSub.shift hRQ)
      (by simpa only [CubPer.dshift, CubPer.res_rel, DSub.single_shift] using hx)
      (by simpa only [CubPer.dshift, CubPer.res_rel, DSub.single_shift] using hy)
  have hEqT3 : RT3 = PathPPer RQ.dshift x1 y1 := semTyAt_unique_left
    (semTyAt_mono (Nat.le_max_left ltr lQ) (by simpa only [Ty.tsubst_comp] using hT3))
    (semTyAt_mono (Nat.le_max_right ltr lQ) (by simpa only [Ty.tsubst_comp] using hP_dom))
  subst RT3
  have h3 := app_ok h2 hp
  have hR3 := hB3 DSub.id hp
  simp only [Ty.dsubst_id, Ty.tsubst1, Ty.tsubst, Ty.tsubst_comp] at hR3
  -- Step 4: q
  obtain ⟨RT4, RB4, hT4, hB4, hEq4⟩ := semTyAt_pi_inj hR3
  rw [hEq4] at h3
  have hQ_dom : SemTyAt S lQ
      (.pathP ((((Ty.quot A1' R1').dshift.tren TRen.shift3).tsubst
        (TSub.comp (TSub.dshift (TSub.single p1))
          (TSub.comp (TSub.dshift (TSub.lift (TSub.single y1)))
            (TSub.dshift (TSub.lift (TSub.lift (TSub.single x1))))))))
        ((((Tm.var 2 : Tm k 3).tsubst (TSub.lift (TSub.lift (TSub.single x1)))).tsubst
          (TSub.lift (TSub.single y1))).tsubst (TSub.single p1))
        ((((Tm.var 1 : Tm k 3).tsubst (TSub.lift (TSub.lift (TSub.single x1)))).tsubst
          (TSub.lift (TSub.single y1))).tsubst (TSub.single p1)))
      (.pathP ((((Ty.quot A2' R2').dshift.tren TRen.shift3).tsubst
        (TSub.comp (TSub.dshift (TSub.single p2))
          (TSub.comp (TSub.dshift (TSub.lift (TSub.single y2)))
            (TSub.dshift (TSub.lift (TSub.lift (TSub.single x2))))))))
        ((((Tm.var 2 : Tm k 3).tsubst (TSub.lift (TSub.lift (TSub.single x2)))).tsubst
          (TSub.lift (TSub.single y2))).tsubst (TSub.single p2))
        ((((Tm.var 1 : Tm k 3).tsubst (TSub.lift (TSub.lift (TSub.single x2)))).tsubst
          (TSub.lift (TSub.single y2))).tsubst (TSub.single p2)))
      (PathPPer RQ.dshift x1 y1) := by
    have hL : ∀ (Q : Ty k 0) (σ : TSub (k + 1) 0 3), (Q.dshift.tren TRen.shift3).tsubst σ = Q.dshift :=
      fun Q σ => by rw [Ty.tsubst_tren]; exact hId0Ty _ _
    have hE2 : ∀ (x y p : Tm k 0), ((((Tm.var 2 : Tm k 3).tsubst (TSub.lift (TSub.lift (TSub.single x)))).tsubst
        (TSub.lift (TSub.single y))).tsubst (TSub.single p)) = x := fun x y p => by
      have h2' : (2 : Fin 3) = (0 : Fin 1).succ.succ := rfl
      simp only [h2', Tm.tsubst, TRen.shift, TSub.lift, TSub.single, Fin.cases_zero, Fin.cases_succ,
        Tm.tren_comp, tm_closed_tsubst_gen, tm_tren_closed_zero]
    have hE1 : ∀ (x y p : Tm k 0), ((((Tm.var 1 : Tm k 3).tsubst (TSub.lift (TSub.lift (TSub.single x)))).tsubst
        (TSub.lift (TSub.single y))).tsubst (TSub.single p)) = y := fun x y p => by
      have h1' : (1 : Fin 3) = (0 : Fin 2).succ := rfl
      simp only [h1', Tm.tsubst, Tm.tren, TRen.shift, TSub.lift, TSub.single, Fin.cases_zero, Fin.cases_succ,
        tm_closed_tsubst_gen, tm_tren_closed_zero]
    rw [hL, hL, hE2, hE2, hE1, hE1]
    exact semTyAt_pathP (semTyAt_dsubst DSub.shift hRQ)
      (by simpa only [CubPer.dshift, CubPer.res_rel, DSub.single_shift] using hx)
      (by simpa only [CubPer.dshift, CubPer.res_rel, DSub.single_shift] using hy)
  have hEqT4 : RT4 = PathPPer RQ.dshift x1 y1 := semTyAt_unique_left
    (semTyAt_mono (Nat.le_max_left ltr lQ) hT4)
    (semTyAt_mono (Nat.le_max_right ltr lQ) (by simpa only [Ty.tsubst_comp] using hQ_dom))
  subst RT4
  have h4 := app_ok h3 hq
  have hR4 := hB4 DSub.id hq
  simp only [Ty.dsubst_id, Ty.tsubst1, Ty.tsubst, Ty.tsubst_comp] at hR4
  -- Step 5: u
  obtain ⟨RT5, RB5, hT5, hB5, hEq5⟩ := semTyAt_pi_inj hR4
  rw [hEq5] at h4
  have hCx_eq : (C1'.tren TRen.quotSetX).tsubst
      (TSub.comp (TSub.single q1) (TSub.comp (TSub.lift (TSub.single p1))
        (TSub.comp (TSub.lift (TSub.lift (TSub.single y1)))
          (TSub.lift (TSub.lift (TSub.lift (TSub.single x1))))))) = C1'.tsubst1 x1 := by
    rw [Ty.tsubst_tren, Ty.tsubst1]; congr 1; funext i; refine Fin.cases ?_ (fun j => Fin.elim0 j) i
    have h3' : (3 : Fin 4) = (0 : Fin 1).succ.succ.succ := rfl
    simp only [TRen.quotSetX, TSub.comp, TSub.lift, TSub.single, h3', Fin.cases_zero, Fin.cases_succ,
      TRen.shift, Tm.tren_comp, tm_closed_tsubst_gen, tm_tren_closed_zero]
  rw [hCx_eq] at hT5
  have hEqT5 : RT5 = RCx := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left ltr lCx) hT5)
    (semTyAt_mono (Nat.le_max_right ltr lCx) hRCx)
  subst RT5
  have h5 := app_ok h4 hu
  have hR5 := hB5 DSub.id hu
  simp only [Ty.dsubst_id, Ty.tsubst1, Ty.tsubst, Ty.tsubst_comp] at hR5
  -- Step 6: v
  obtain ⟨RT6, RB6, hT6, hB6, hEq6⟩ := semTyAt_pi_inj hR5
  rw [hEq6] at h5
  have hCy_eq : (C1'.tren TRen.quotSetY).tsubst
      (TSub.comp (TSub.single u1) (TSub.comp (TSub.lift (TSub.single q1))
        (TSub.comp (TSub.lift (TSub.lift (TSub.single p1)))
          (TSub.comp (TSub.lift (TSub.lift (TSub.lift (TSub.single y1))))
            (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.single x1))))))))) = C1'.tsubst1 y1 := by
    rw [Ty.tsubst_tren, Ty.tsubst1]; congr 1; funext i; refine Fin.cases ?_ (fun j => Fin.elim0 j) i
    have h3' : (3 : Fin 5) = (0 : Fin 2).succ.succ.succ := rfl
    simp only [TRen.quotSetY, TSub.comp, TSub.lift, TSub.single, h3', Fin.cases_zero, Fin.cases_succ,
      Tm.tsubst, Tm.tren, TRen.shift, Tm.tren_comp, tm_closed_tsubst_gen, tm_tren_closed_zero]
  rw [hCy_eq] at hT6
  have hEqT6 : RT6 = RCy := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left ltr lCy) hT6)
    (semTyAt_mono (Nat.le_max_right ltr lCy) hRCy)
  subst RT6
  have h6 := app_ok h5 hv
  have hR6 := hB6 DSub.id hv
  simp only [Ty.dsubst_id, Ty.tsubst1, Ty.tsubst, Ty.tsubst_comp] at hR6
  -- Step 7: hp
  obtain ⟨RT7, RB7, hT7, hB7, hEq7⟩ := semTyAt_pi_inj hR6
  rw [hEq7] at h6
  obtain ⟨RLp', hLp', _, _, rfl⟩ := semTyAt_pathP_inj hT7
  have hLp_eq : C1'.dshift.tsubst
      (TSub.comp (TSub.dshift (TSub.single v1))
        (TSub.comp (TSub.dshift (TSub.lift (TSub.single u1)))
          (TSub.comp (TSub.dshift (TSub.lift (TSub.lift (TSub.single q1))))
            (TSub.comp (TSub.dshift (TSub.lift (TSub.lift (TSub.lift (TSub.single p1)))))
              (TSub.comp (TSub.dshift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.single y1))))))
                (TSub.comp (TSub.dshift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.single x1)))))))
                  TSub.quotSetP)))))) =
      C1'.dshift.tsubst1 (.papp p1.dshift (.var 0)) := by
    rw [Ty.tsubst1]; congr 1; funext i; refine Fin.cases ?_ (fun j => Fin.elim0 j) i
    have h3' : (3 : Fin 6) = (0 : Fin 3).succ.succ.succ := rfl
    simp only [TSub.comp, TSub.quotSetP, TSub.dshift, TSub.dsubst_lift, tsub_dsubst_single_q,
      h3', Fin.cases_zero, Fin.cases_succ, Tm.tsubst, Tm.tren, TRen.shift, TSub.lift, TSub.single, Tm.dshift,
      Tm.tren_comp, tm_closed_tsubst_gen, tm_tren_closed_zero]
  rw [hLp_eq] at hLp'
  have hEqLp : RLp' = RLp := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left ltr lLp) hLp')
    (semTyAt_mono (Nat.le_max_right ltr lLp) hRLp)
  subst RLp'
  have hEndU6 : ((((((Tm.var 1 : Tm k 6).tsubst (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.single x1))))))).tsubst
      (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.single y1)))))).tsubst
      (TSub.lift (TSub.lift (TSub.lift (TSub.single p1))))).tsubst
      (TSub.lift (TSub.lift (TSub.single q1)))).tsubst (TSub.lift (TSub.single u1))).tsubst (TSub.single v1) = u1 := by
    have h1' : (1 : Fin 6) = (0 : Fin 5).succ := rfl
    simp only [h1', Tm.tsubst, Tm.tren, TRen.shift, TSub.lift, TSub.single, Fin.cases_zero, Fin.cases_succ,
      tm_closed_tsubst_gen, tm_tren_closed_zero]
  have hEndV6 : ((((((Tm.var 0 : Tm k 6).tsubst (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.single x1))))))).tsubst
      (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.single y1)))))).tsubst
      (TSub.lift (TSub.lift (TSub.lift (TSub.single p1))))).tsubst
      (TSub.lift (TSub.lift (TSub.single q1)))).tsubst (TSub.lift (TSub.single u1))).tsubst (TSub.single v1) = v1 := rfl
  rw [hEndU6, hEndV6] at h6 hB7
  have h7 := app_ok h6 hhp
  have hR7 := hB7 DSub.id hhp
  simp only [Ty.dsubst_id, Ty.tsubst1, Ty.tsubst, Ty.tsubst_comp] at hR7
  -- Step 8: hq
  obtain ⟨RT8, RB8, hT8, hB8, hEq8⟩ := semTyAt_pi_inj hR7
  rw [hEq8] at h7
  obtain ⟨RLq', hLq', _, _, rfl⟩ := semTyAt_pathP_inj hT8
  have hLq_eq : C1'.dshift.tsubst
      (TSub.comp (TSub.dshift (TSub.single hp1))
        (TSub.comp (TSub.dshift (TSub.lift (TSub.single v1)))
          (TSub.comp (TSub.dshift (TSub.lift (TSub.lift (TSub.single u1))))
            (TSub.comp (TSub.dshift (TSub.lift (TSub.lift (TSub.lift (TSub.single q1)))))
              (TSub.comp (TSub.dshift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.single p1))))))
                (TSub.comp (TSub.dshift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.single y1)))))))
                  (TSub.comp (TSub.dshift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.single x1))))))))
                    TSub.quotSetQ))))))) =
      C1'.dshift.tsubst1 (.papp q1.dshift (.var 0)) := by
    rw [Ty.tsubst1]; congr 1; funext i; refine Fin.cases ?_ (fun j => Fin.elim0 j) i
    have h3' : (3 : Fin 7) = (0 : Fin 4).succ.succ.succ := rfl
    simp only [TSub.comp, TSub.quotSetQ, TSub.dshift, TSub.dsubst_lift, tsub_dsubst_single_q,
      h3', Fin.cases_zero, Fin.cases_succ, Tm.tsubst, Tm.tren, TRen.shift, TSub.lift, TSub.single, Tm.dshift,
      Tm.tren_comp, tm_closed_tsubst_gen, tm_tren_closed_zero]
  rw [hLq_eq] at hLq'
  have hEqLq : RLq' = RLq := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left ltr lLq) hLq')
    (semTyAt_mono (Nat.le_max_right ltr lLq) hRLq)
  subst RLq'
  have hEndU7 : (((((((Tm.var 2 : Tm k 7).tsubst (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.single x1)))))))).tsubst
      (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.single y1))))))).tsubst
      (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.single p1)))))).tsubst
      (TSub.lift (TSub.lift (TSub.lift (TSub.single q1))))).tsubst (TSub.lift (TSub.lift (TSub.single u1)))).tsubst (TSub.lift (TSub.single v1))).tsubst (TSub.single hp1) = u1 := by
    have h2' : (2 : Fin 7) = (0 : Fin 5).succ.succ := rfl
    simp only [h2', Tm.tsubst, Tm.tren, TRen.shift, TSub.lift, TSub.single, Fin.cases_zero, Fin.cases_succ,
      Tm.tren_comp, tm_closed_tsubst_gen, tm_tren_closed_zero]
  have hEndV7 : (((((((Tm.var 1 : Tm k 7).tsubst (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.single x1)))))))).tsubst
      (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.single y1))))))).tsubst
      (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.single p1)))))).tsubst
      (TSub.lift (TSub.lift (TSub.lift (TSub.single q1))))).tsubst (TSub.lift (TSub.lift (TSub.single u1)))).tsubst (TSub.lift (TSub.single v1))).tsubst (TSub.single hp1) = v1 := by
    have h1' : (1 : Fin 7) = (0 : Fin 6).succ := rfl
    simp only [h1', Tm.tsubst, Tm.tren, TRen.shift, TSub.lift, TSub.single, Fin.cases_zero, Fin.cases_succ,
      tm_closed_tsubst_gen, tm_tren_closed_zero]
  rw [hEndU7, hEndV7] at h7 hB8
  have h8 := app_ok h7 hhq
  have hR8 := hB8 DSub.id hhq
  simp only [Ty.dsubst_id, Ty.tsubst1, Ty.tsubst, Ty.tsubst_comp] at hR8
  -- Step 9: unpack nested PathPPer
  obtain ⟨ROut, hOut, _, _, hEqOut⟩ := semTyAt_pathP_inj hR8
  rw [hEqOut] at h8
  obtain ⟨RSq', hSq', _, _, rfl⟩ := semTyAt_pathP_inj hOut
  have hSq_eq : C1'.dshift.dshift.tsubst
      (TSub.comp (TSub.dshift (TSub.dshift (TSub.single hq1)))
        (TSub.comp (TSub.dshift (TSub.dshift (TSub.lift (TSub.single hp1))))
          (TSub.comp (TSub.dshift (TSub.dshift (TSub.lift (TSub.lift (TSub.single v1)))))
            (TSub.comp (TSub.dshift (TSub.dshift (TSub.lift (TSub.lift (TSub.lift (TSub.single u1))))))
              (TSub.comp (TSub.dshift (TSub.dshift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.single q1)))))))
                (TSub.comp (TSub.dshift (TSub.dshift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.single p1))))))))
                  (TSub.comp (TSub.dshift (TSub.dshift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.single y1)))))))))
                    (TSub.comp (TSub.dshift (TSub.dshift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.single x1))))))))))
                      TSub.quotTruncSub)))))))) =
      C1'.dshift.dshift.tsubst1 (.quotTrunc x1.dshift.dshift y1.dshift.dshift p1.dshift.dshift q1.dshift.dshift (.var 1) (.var 0)) := by
    rw [Ty.tsubst1]; congr 1; funext i; refine Fin.cases ?_ (fun j => Fin.elim0 j) i
    have h7' : (7 : Fin 8) = (0 : Fin 1).succ.succ.succ.succ.succ.succ.succ := rfl
    have h6' : (6 : Fin 8) = (0 : Fin 2).succ.succ.succ.succ.succ.succ := rfl
    have h5' : (5 : Fin 8) = (0 : Fin 3).succ.succ.succ.succ.succ := rfl
    have h4' : (4 : Fin 8) = (0 : Fin 4).succ.succ.succ.succ := rfl
    simp only [TSub.comp, TSub.quotTruncSub, TSub.dshift, TSub.dsubst_lift, tsub_dsubst_single_q,
      h7', h6', h5', h4', Fin.cases_zero, Fin.cases_succ, Tm.tsubst, Tm.tren, TRen.shift, TSub.lift, TSub.single, Tm.dshift,
      Tm.tren_comp, tm_closed_tsubst_gen, tm_tren_closed_zero]
  rw [hSq_eq] at hSq'
  have hEqSq : RSq' = R_sq := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left ltr lSq) hSq')
    (semTyAt_mono (Nat.le_max_right ltr lSq) hRSq)
  subst RSq'
  have hEndU8 : ((((((((Tm.var 3 : Tm (k + 1) 8).tsubst (TSub.dshift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.single x1)))))))))).tsubst
      (TSub.dshift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.single y1))))))))).tsubst
      (TSub.dshift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.single p1)))))))).tsubst
      (TSub.dshift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.single q1))))))).tsubst
      (TSub.dshift (TSub.lift (TSub.lift (TSub.lift (TSub.single u1)))))).tsubst
      (TSub.dshift (TSub.lift (TSub.lift (TSub.single v1))))).tsubst
      (TSub.dshift (TSub.lift (TSub.single hp1)))).tsubst (TSub.dshift (TSub.single hq1)) = u1.dshift := by
    have h3' : (3 : Fin 8) = (0 : Fin 5).succ.succ.succ := rfl
    simp only [h3', TSub.dshift, TSub.dsubst_lift, tsub_dsubst_single_q, Tm.tsubst, Tm.tren, TRen.shift, TSub.lift,
      TSub.single, Fin.cases_zero, Fin.cases_succ, Tm.dshift,
      Tm.tren_comp, tm_closed_tsubst_gen, tm_tren_closed_zero]
  have hEndV8 : ((((((((Tm.var 2 : Tm (k + 1) 8).tsubst (TSub.dshift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.single x1)))))))))).tsubst
      (TSub.dshift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.single y1))))))))).tsubst
      (TSub.dshift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.single p1)))))))).tsubst
      (TSub.dshift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.single q1))))))).tsubst
      (TSub.dshift (TSub.lift (TSub.lift (TSub.lift (TSub.single u1)))))).tsubst
      (TSub.dshift (TSub.lift (TSub.lift (TSub.single v1))))).tsubst
      (TSub.dshift (TSub.lift (TSub.single hp1)))).tsubst (TSub.dshift (TSub.single hq1)) = v1.dshift := by
    have h2' : (2 : Fin 8) = (0 : Fin 6).succ.succ := rfl
    simp only [h2', TSub.dshift, TSub.dsubst_lift, tsub_dsubst_single_q, Tm.tsubst, Tm.tren, TRen.shift, TSub.lift,
      TSub.single, Fin.cases_zero, Fin.cases_succ, Tm.dshift,
      Tm.tren_comp, tm_closed_tsubst_gen, tm_tren_closed_zero]
  have hEndHp8 : ((((((((Tm.var 1 : Tm k 8).tsubst (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.single x1))))))))).tsubst
      (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.single y1)))))))).tsubst
      (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.single p1))))))).tsubst
      (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.single q1)))))).tsubst
      (TSub.lift (TSub.lift (TSub.lift (TSub.single u1))))).tsubst
      (TSub.lift (TSub.lift (TSub.single v1)))).tsubst
      (TSub.lift (TSub.single hp1))).tsubst (TSub.single hq1) = hp1 := by
    have h1' : (1 : Fin 8) = (0 : Fin 7).succ := rfl
    simp only [h1', Tm.tsubst, Tm.tren, TRen.shift, TSub.lift, TSub.single, Fin.cases_zero, Fin.cases_succ,
      tm_closed_tsubst_gen, tm_tren_closed_zero]
  have hEndHq8 : ((((((((Tm.var 0 : Tm k 8).tsubst (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.single x1))))))))).tsubst
      (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.single y1)))))))).tsubst
      (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.single p1))))))).tsubst
      (TSub.lift (TSub.lift (TSub.lift (TSub.lift (TSub.single q1)))))).tsubst
      (TSub.lift (TSub.lift (TSub.lift (TSub.single u1))))).tsubst
      (TSub.lift (TSub.lift (TSub.single v1)))).tsubst
      (TSub.lift (TSub.single hp1))).tsubst (TSub.single hq1) = hq1 := rfl
  simpa only [hEndU8, hEndV8, hEndHp8, hEndHq8] using h8

end Feijoa.Model
