import Feijoa.Extract.Residualize.PartOfCallSound
import Feijoa.Extract.Residualize.Lower
import Feijoa.Extract.Residualize.FinSound
import Feijoa.Model.Soundness

namespace Feijoa.Extract

open Feijoa.Syntax
open Feijoa.Rules

/-- `Sig.hasAxiom` finds every axiom. -/
theorem assumptionFree_of_hasAxiom {S : Sig} (h : S.hasAxiom = false) : AssumptionFree S := by
  intro c d hl hk
  have hmem : d ∈ S.decls := by
    obtain ⟨hlt, heq⟩ := Array.getElem?_eq_some_iff.mp hl
    exact heq ▸ Array.getElem_mem hlt
  have := List.any_eq_false.mp h d (Array.mem_toList_iff.mpr hmem)
  simp [hk] at this

/-! ## 7. Soundness Proof (`lowerTmWith_sound`, `lowerTm_sound`) -/

theorem tm_dshift_tsubst_dshift {d m n : Nat} (γ : TSub d m n) (t : Tm d n) :
    t.dshift.tsubst (TSub.dshift γ) = (t.tsubst γ).dshift := by
  rw [Tm.dshift, Tm.dshift, Tm.tsubst_dsubst_comm]; rfl

theorem ty_dshift_tsubst_dshift {d m n : Nat} (γ : TSub d m n) (A : Ty d n) :
    A.dshift.tsubst (TSub.dshift γ) = (A.tsubst γ).dshift := by
  rw [Ty.dshift, Ty.dshift, Ty.tsubst_dsubst_comm]; rfl

theorem subValid_natStep {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {C : Ty d (n + 1)} (hΓ : CtxWf S Φ Γ) (hC : TyWf S Φ (.snoc Γ .nat) C) :
    SubValid S Φ (.snoc (.snoc Γ .nat) C) (.snoc Γ .nat) TSub.natStep := by
  intro x
  have hCtx : CtxWf S Φ (.snoc (.snoc Γ .nat) C) := .snoc (.snoc hΓ (.nat hΓ)) hC
  refine Fin.cases ?_ (fun j => ?_) x
  · change HasType S Φ (.snoc (.snoc Γ .nat) C) (.succ (.var 1)) .nat
    have hv : HasType S Φ (.snoc (.snoc Γ .nat) C) (.var 1) .nat := .var hCtx 1
    exact .succ hv
  · change HasType S Φ (.snoc (.snoc Γ .nat) C) (.var j.succ.succ)
      ((Γ.lookup j).tshift.tsubst TSub.natStep)
    have hEq : (Γ.lookup j).tshift.tsubst TSub.natStep = (Γ.lookup j).tshift.tshift := by
      rw [Ty.tshift, Ty.tsubst_tren]
      have hcomp : (fun (k : Fin n) => TSub.natStep (d := d) (TRen.shift k)) =
          TSub.ofRen (d := d) (TRen.comp TRen.shift TRen.shift) := by
        funext k; rfl
      rw [hcomp, Ty.tsubst_ofRen, ← Ty.tren_comp]
    rw [hEq]
    exact .var hCtx j.succ.succ

theorem subValid_inlSub {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B : Ty d n} (hA : TyWf S Φ Γ A) (hB : TyWf S Φ Γ B) :
    SubValid S Φ (.snoc Γ A) (.snoc Γ (.sum A B)) TSub.inlSub := by
  intro x
  have hCtx : CtxWf S Φ (.snoc Γ A) := .snoc hA.ctxWf hA
  refine Fin.cases ?_ (fun j => ?_) x
  · change HasType S Φ (.snoc Γ A) (.inl (.var 0)) ((Ty.sum A B).tshift.tsubst TSub.inlSub)
    have hEq : (Ty.sum A B).tshift.tsubst TSub.inlSub = .sum A.tshift B.tshift := by
      simp only [Ty.tshift, Ty.tsubst_tren]
      have hcomp : (fun (k : Fin n) => TSub.inlSub (d := d) (TRen.shift k)) =
          TSub.ofRen (d := d) TRen.shift := by
        funext k; rfl
      rw [hcomp, Ty.tsubst_ofRen]; rfl
    rw [hEq]
    exact .inl (TyWf.tshift hA.ctxWf hA hA) (TyWf.tshift hA.ctxWf hA hB) (.var hCtx 0)
  · change HasType S Φ (.snoc Γ A) (.var j.succ) ((Γ.lookup j).tshift.tsubst TSub.inlSub)
    have hEq : (Γ.lookup j).tshift.tsubst TSub.inlSub = (Γ.lookup j).tshift := by
      rw [Ty.tshift, Ty.tsubst_tren]
      have hcomp : (fun (k : Fin n) => TSub.inlSub (d := d) (TRen.shift k)) =
          TSub.ofRen (d := d) TRen.shift := by
        funext k; rfl
      rw [hcomp, Ty.tsubst_ofRen]
    rw [hEq]
    exact .var hCtx j.succ

theorem subValid_inrSub {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B : Ty d n} (hA : TyWf S Φ Γ A) (hB : TyWf S Φ Γ B) :
    SubValid S Φ (.snoc Γ B) (.snoc Γ (.sum A B)) TSub.inrSub := by
  intro x
  have hCtx : CtxWf S Φ (.snoc Γ B) := .snoc hB.ctxWf hB
  refine Fin.cases ?_ (fun j => ?_) x
  · change HasType S Φ (.snoc Γ B) (.inr (.var 0)) ((Ty.sum A B).tshift.tsubst TSub.inrSub)
    have hEq : (Ty.sum A B).tshift.tsubst TSub.inrSub = .sum A.tshift B.tshift := by
      simp only [Ty.tshift, Ty.tsubst_tren]
      have hcomp : (fun (k : Fin n) => TSub.inrSub (d := d) (TRen.shift k)) =
          TSub.ofRen (d := d) TRen.shift := by
        funext k; rfl
      rw [hcomp, Ty.tsubst_ofRen]; rfl
    rw [hEq]
    exact .inr (TyWf.tshift hB.ctxWf hB hA) (TyWf.tshift hB.ctxWf hB hB) (.var hCtx 0)
  · change HasType S Φ (.snoc Γ B) (.var j.succ) ((Γ.lookup j).tshift.tsubst TSub.inrSub)
    have hEq : (Γ.lookup j).tshift.tsubst TSub.inrSub = (Γ.lookup j).tshift := by
      rw [Ty.tshift, Ty.tsubst_tren]
      have hcomp : (fun (k : Fin n) => TSub.inrSub (d := d) (TRen.shift k)) =
          TSub.ofRen (d := d) TRen.shift := by
        funext k; rfl
      rw [hcomp, Ty.tsubst_ofRen]
    rw [hEq]
    exact .var hCtx j.succ

theorem subValid_listStep {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {C : Ty d (n + 1)} (hA : TyWf S Φ Γ A) (hC : TyWf S Φ (.snoc Γ (.list A)) C) :
    SubValid S Φ (.snoc (.snoc (.snoc Γ A) (.list A.tshift)) (C.tren TRen.listMotive))
      (.snoc Γ (.list A)) TSub.listStep := by
  intro x
  have hΓ := hA.ctxWf
  have hAs : TyWf S Φ (.snoc Γ A) A.tshift := hA.tshift hΓ hA
  have hΓ2 : CtxWf S Φ (.snoc (.snoc Γ A) (.list A.tshift)) := .snoc (.snoc hΓ hA) (.list hAs)
  have hCm : TyWf S Φ (.snoc (.snoc Γ A) (.list A.tshift)) (C.tren TRen.listMotive) :=
    hC.tren hΓ2 (RenValid.listMotive Γ A)
  have hCtx : CtxWf S Φ (.snoc (.snoc (.snoc Γ A) (.list A.tshift)) (C.tren TRen.listMotive)) :=
    .snoc hΓ2 hCm
  refine Fin.cases ?_ (fun j => ?_) x
  · change HasType S Φ _ (.cons (.var 2) (.var 1)) ((Ty.list A).tshift.tsubst TSub.listStep)
    have hEq : (Ty.list A).tshift.tsubst TSub.listStep = .list A.tshift.tshift.tshift := by
      simp only [Ty.tshift, Ty.tsubst_tren]
      have hcomp : (fun (k : Fin n) => TSub.listStep (d := d) (TRen.shift k)) =
          TSub.ofRen (d := d) (TRen.comp TRen.shift (TRen.comp TRen.shift TRen.shift)) := by
        funext k; rfl
      rw [hcomp, Ty.tsubst_ofRen, ← Ty.tren_comp, ← Ty.tren_comp]; rfl
    rw [hEq]
    have hv2 : HasType S Φ _ (.var 2) A.tshift.tshift.tshift := .var hCtx 2
    have hv1 : HasType S Φ _ (.var 1) (.list A.tshift.tshift.tshift) := .var hCtx 1
    exact .cons hv2 hv1
  · change HasType S Φ _ (.var j.succ.succ.succ) ((Γ.lookup j).tshift.tsubst TSub.listStep)
    have hEq : (Γ.lookup j).tshift.tsubst TSub.listStep = (Γ.lookup j).tshift.tshift.tshift := by
      rw [Ty.tshift, Ty.tsubst_tren]
      have hcomp : (fun (k : Fin n) => TSub.listStep (d := d) (TRen.shift k)) =
          TSub.ofRen (d := d) (TRen.comp TRen.shift (TRen.comp TRen.shift TRen.shift)) := by
        funext k; rfl
      rw [hcomp, Ty.tsubst_ofRen, ← Ty.tren_comp, ← Ty.tren_comp]
    rw [hEq]
    exact .var hCtx j.succ.succ.succ

theorem liftBool_com_branch_hasType {S : Sig} (hSig : SigWf S)
    {n : Nat} {Γ : Ctx 0 n} {C : Ty 1 (n + 1)} {scr p1 p2 : Tm 1 n}
    {r r' : Dim 0} {φ : Cof 0} {t1 : Tm 1 n} {b1 : Tm 0 n} {T_true : Ty 0 n}
    {scr0 : Tm 0 n} {C0 : Ty 1 n}
    (ht : HasType S [] Γ (.com (.el (.papp (.boolRec C scr p1 p2) (.var 0))) r r' φ t1 b1) T_true)
    (href : isRefutable0 φ = true)
    (hscr : tryUnshiftTm0 scr = some scr0)
    (hC0 : tryUnshiftTyVar0 C = some C0) :
    HasType S [] Γ scr0 .bool ∧
    HasType S [] Γ (.com (.el (.papp p1 (.var 0))) r r' φ t1 b1)
      ((Ty.el (.papp p1 (.var 0))).dsubst1 r') ∧
    HasType S [] Γ (.com (.el (.papp p2 (.var 0))) r r' φ t1 b1)
      ((Ty.el (.papp p2 (.var 0))).dsubst1 r') ∧
    TyEq S [] Γ ((Ty.el (.papp p1 (.var 0))).dsubst1 r') T_true ∧
    TyEq S [] Γ ((Ty.el (.papp p2 (.var 0))).dsubst1 r')
      ((Ty.el (.papp p1 (.var 0))).dsubst1 r') := by
  let A : Ty 1 n := .el (.papp (.boolRec C scr p1 p2) (.var 0))
  let A1 : Ty 1 n := .el (.papp p1 (.var 0))
  let A2 : Ty 1 n := .el (.papp p2 (.var 0))
  obtain ⟨hAwf, ht1, hb1, _, hTyEq⟩ := ht.inv_com hSig
  obtain ⟨l, hpapp⟩ := hAwf.inv_el
  obtain ⟨Ap, a0, a1, hbr, hApEq⟩ := hpapp.inv_papp hSig
  obtain ⟨_, hscrD, hp1, hp2, hCEq⟩ := hbr.inv_boolRec hSig
  have hscrEq : scr0.dshift = scr := tryUnshiftTm0_sound hscr
  have hC0Eq : C0.tshift = C := tryUnshiftTyVar0_sound hC0
  have htsub_tshift : ∀ (u : Tm 1 n), C.tsubst1 u = C0 := by
    intro u
    rw [← hC0Eq, Ty.tsubst1, Ty.tshift, Ty.tsubst_tren]
    have hcomp : (fun k => TSub.single u (TRen.shift k)) = TSub.id := by funext k; rfl
    rw [hcomp, Ty.tsubst_id]
  rw [htsub_tshift scr] at hCEq
  rw [htsub_tshift .true] at hp1
  rw [htsub_tshift .false] at hp2
  have hp1' : HasType S [] Γ.dshift p1 (.pathP Ap a0 a1) := .conv hp1 hCEq
  have hp2' : HasType S [] Γ.dshift p2 (.pathP Ap a0 a1) := .conv hp2 hCEq
  have hA1 : TyWf S [] Γ.dshift A1 := TyWf.el (.conv (.papp hp1' (.var 0)) hApEq)
  have hA2 : TyWf S [] Γ.dshift A2 := TyWf.el (.conv (.papp hp2' (.var 0)) hApEq)
  have hscr0 : HasType S [] Γ scr0 .bool := by
    have h0 := hscrD.dsubst (DSub.single (.zero (d := 0)))
    rw [← hscrEq] at h0
    simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id,
      Tm.dshift, Tm.dsubst_comp, Tm.dsubst_id, Ty.dsubst] at h0
    exact h0
  have hEndEq : ∀ (q : Dim 0) (p : Tm 1 n),
      HasType S [] Γ.dshift p (.pathP Ap a0 a1) →
      TyEq S [] Γ (A.dsubst1 q) ((Ty.el (.papp p (.var 0))).dsubst1 q) := by
    intro q p hp
    have hApAt : (Ap.dsubst (DSub.lift (DSub.single q))).dsubst1 q = (Ap.dsubst1 (.var 0)).dsubst1 q := by
      simp only [Ty.dsubst1, Ty.dsubst_comp]
      congr 1; funext j
      refine Fin.cases rfl (fun k => ?_) j
      have hk : k = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ k.isLt))
      subst hk
      cases q with
      | zero => rfl
      | one => rfl
      | var i => exact Fin.elim0 i
    have hApEqQ : TyEq S [] Γ ((Ap.dsubst (DSub.lift (DSub.single q))).dsubst1 q) (.u l) := by
      have h0 := hApEq.dsubst (DSub.single q)
      simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id, Ty.dsubst] at h0
      rw [hApAt]; exact h0
    have hbrQ : HasType S [] Γ ((Tm.boolRec C scr p1 p2).dsubst1 q)
        (.pathP (Ap.dsubst (DSub.lift (DSub.single q))) (a0.dsubst1 q) (a1.dsubst1 q)) := by
      have h0 := hbr.dsubst (DSub.single q)
      simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id, Ty.dsubst] at h0
      exact h0
    have hpQ : HasType S [] Γ (p.dsubst1 q)
        (.pathP (Ap.dsubst (DSub.lift (DSub.single q))) (a0.dsubst1 q) (a1.dsubst1 q)) := by
      have h0 := hp.dsubst (DSub.single q)
      simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id, Ty.dsubst] at h0
      exact h0
    cases q with
    | zero =>
        have e1 := (TmEq.papp_zero hbrQ).conv hApEqQ
        have e2 := (TmEq.papp_zero hpQ).conv hApEqQ
        exact TyEq.el_cong (e1.trans e2.sym)
    | one =>
        have e1 := (TmEq.papp_one hbrQ).conv hApEqQ
        have e2 := (TmEq.papp_one hpQ).conv hApEqQ
        exact TyEq.el_cong (e1.trans e2.sym)
    | var i => exact Fin.elim0 i
  have hbot : CofEntails (d := 0) [φ] .cbot := isRefutable0_sound href
  have hbotD : CofEntails (d := 1) [φ.dshift] .cbot := hbot.dshift
  have hEqr1 := hEndEq r p1 hp1'
  have hEqr2 := hEndEq r p2 hp2'
  have hEqr'1 := hEndEq r' p1 hp1'
  have hEqr'2 := hEndEq r' p2 hp2'
  have ht1_1 : HasType S [φ.dshift] Γ.dshift t1 A1 :=
    .conv ht1 (.absurd hbotD (hAwf.faceCons _) (hA1.faceCons _))
  have hb1_1 : HasType S [] Γ b1 (A1.dsubst1 r) := .conv hb1 hEqr1
  have hcap_1 : TmEq S [φ] Γ (t1.dsubst1 r) b1 (A1.dsubst1 r) :=
    .absurd hbot (ht1_1.dsubst1_face r) (hb1_1.faceCons _)
  have ht1_2 : HasType S [φ.dshift] Γ.dshift t1 A2 :=
    .conv ht1 (.absurd hbotD (hAwf.faceCons _) (hA2.faceCons _))
  have hb1_2 : HasType S [] Γ b1 (A2.dsubst1 r) := .conv hb1 hEqr2
  have hcap_2 : TmEq S [φ] Γ (t1.dsubst1 r) b1 (A2.dsubst1 r) :=
    .absurd hbot (ht1_2.dsubst1_face r) (hb1_2.faceCons _)
  exact ⟨hscr0, .com hA1 ht1_1 hb1_1 hcap_1, .com hA2 ht1_2 hb1_2 hcap_2,
    hEqr'1.sym.trans hTyEq, hEqr'2.sym.trans hEqr'1⟩

/-- The parts of a case split, with a closed term put for each variable of the context. -/
theorem sumRec_tsubst {S : Sig} {n : Nat} {Γ : Ctx 0 n} {A B : Ty 0 n} {C C' : Ty 0 (n + 1)}
    {u v : Tm 0 (n + 1)} {scr : Tm 0 n} (hA : TyWf S [] Γ A) (hB : TyWf S [] Γ B)
    (hCC' : TyEq S [] (.snoc Γ (.sum A B)) C C')
    (hu : HasType S [] (.snoc Γ A) u (C.tsubst TSub.inlSub)) (hv : HasType S [] (.snoc Γ B) v (C.tsubst TSub.inrSub))
    (hScr : HasType S [] Γ scr (.sum A B)) {γ : TSub 0 0 n} (hγ : SubValid S [] .nil Γ γ) (hSig : SigWf S) :
    TyWf S [] .nil (A.tsubst γ) ∧ TyWf S [] .nil (B.tsubst γ) ∧
      TyWf S [] (.snoc .nil (.sum (A.tsubst γ) (B.tsubst γ))) (C.tsubst (TSub.lift γ)) ∧
      TyEq S [] (.snoc .nil (.sum (A.tsubst γ) (B.tsubst γ))) (C.tsubst (TSub.lift γ)) (C'.tsubst (TSub.lift γ)) ∧
      HasType S [] (.snoc .nil (A.tsubst γ)) (u.tsubst (TSub.lift γ))
        ((C.tsubst (TSub.lift γ)).tsubst TSub.inlSub) ∧
      HasType S [] (.snoc .nil (B.tsubst γ)) (v.tsubst (TSub.lift γ))
        ((C.tsubst (TSub.lift γ)).tsubst TSub.inrSub) ∧
      HasType S [] .nil (scr.tsubst γ) (.sum (A.tsubst γ) (B.tsubst γ)) := by
  have hA' : TyWf S [] .nil (A.tsubst γ) := hA.tsubst .nil hγ
  have hB' : TyWf S [] .nil (B.tsubst γ) := hB.tsubst .nil hγ
  have hCC'γ : TyEq S [] (.snoc .nil (.sum (A.tsubst γ) (B.tsubst γ))) (C.tsubst (TSub.lift γ)) (C'.tsubst (TSub.lift γ)) :=
    hCC'.tsubst (.snoc .nil (.sum hA' hB')) (hγ.lift .nil (.sum A B) (.sum hA' hB'))
  refine ⟨hA', hB', (hCC'γ.tyWfs hSig).1, hCC'γ, ?_, ?_, hScr.tsubst .nil hγ⟩
  · have h0 := hu.tsubst (.snoc .nil hA') (hγ.lift .nil A hA')
    have hInl : (C.tsubst TSub.inlSub).tsubst (TSub.lift γ) = (C.tsubst (TSub.lift γ)).tsubst TSub.inlSub := by
      simp only [Ty.tsubst_comp]; congr 1; funext x
      refine Fin.cases rfl (fun j => ?_) x
      simp only [TSub.comp, TSub.inlSub, TSub.lift, Fin.cases_succ, Tm.tsubst, Tm.tsubst_tren]
      exact (Tm.tsubst_ofRen TRen.shift (γ j)).symm
    rw [hInl] at h0; exact h0
  · have h0 := hv.tsubst (.snoc .nil hB') (hγ.lift .nil B hB')
    have hInr : (C.tsubst TSub.inrSub).tsubst (TSub.lift γ) = (C.tsubst (TSub.lift γ)).tsubst TSub.inrSub := by
      simp only [Ty.tsubst_comp]; congr 1; funext x
      refine Fin.cases rfl (fun j => ?_) x
      simp only [TSub.comp, TSub.inrSub, TSub.lift, Fin.cases_succ, Tm.tsubst, Tm.tsubst_tren]
      exact (Tm.tsubst_ofRen TRen.shift (γ j)).symm
    rw [hInr] at h0; exact h0

/-- A case split on `inl a` has the value that its branch has at `a`. -/
theorem extRelSh_sumRec_inl {S : Sig} (hSig : SigWf S) {n : Nat} {Γ : Ctx 0 n} {A B : Ty 0 n} {C C' : Ty 0 (n + 1)}
    {u v : Tm 0 (n + 1)} {scr : Tm 0 n} (hA : TyWf S [] Γ A) (hB : TyWf S [] Γ B)
    (hCC' : TyEq S [] (.snoc Γ (.sum A B)) C C')
    (hu : HasType S [] (.snoc Γ A) u (C.tsubst TSub.inlSub)) (hv : HasType S [] (.snoc Γ B) v (C.tsubst TSub.inrSub))
    (hScr : HasType S [] Γ scr (.sum A B)) {γ : TSub 0 0 n} (hγ : SubValid S [] .nil Γ γ) {a : Tm 0 0}
    (heq : TmEq S [] .nil (scr.tsubst γ) (.inl a) (.sum (A.tsubst γ) (B.tsubst γ)))
    {s : EShape} {e : Option IRTy} {w : OptDenote e}
    (h : ExtRelSh S ((C'.tsubst TSub.inlSub).tsubst (TSub.cons a γ)) (u.tsubst (TSub.cons a γ)) s e w) :
    ExtRelSh S ((C'.tsubst1 scr).tsubst γ) ((Tm.sumRec C u v scr).tsubst γ) s e w := by
  obtain ⟨hA', hB', hCγ, hCC'γ, hu', hv', hScr'⟩ := sumRec_tsubst hA hB hCC' hu hv hScr hγ hSig
  have hC'γ := (hCC'γ.tyWfs hSig).2
  have ha : HasType S [] .nil a (A.tsubst γ) := by
    obtain ⟨_, _, _, _, ha, hEq⟩ := (heq.hasTypes hSig).2.inv_inl hSig
    exact .conv ha (hEq.sum_inj hSig).1
  have hEq : TmEq S [] .nil (.sumRec (C.tsubst (TSub.lift γ)) (u.tsubst (TSub.lift γ)) (v.tsubst (TSub.lift γ))
      (scr.tsubst γ)) ((u.tsubst (TSub.lift γ)).tsubst1 a) ((C'.tsubst (TSub.lift γ)).tsubst1 (scr.tsubst γ)) :=
    ((TmEq.sumRec_cong hA' hB' (.refl hCγ) (.refl hu') (.refl hv') heq).trans
      ((TmEq.sumRec_inl hA' hB' hCγ hu' hv' ha).conv (TyEq.tsubst1_cong .nil hCγ hScr' heq).sym)).conv
      (hCC'γ.tsubst1 .nil hScr')
  rw [tm_tsubst_cons, ty_tsubst_inlSub_cons] at h
  rw [ty_tsubst_tsubst1, Tm.tsubst]
  exact ExtRelSh.expand hSig (hEq.hasTypes hSig).1 hEq
    (ExtRelSh.conv (TyEq.tsubst1_cong .nil hC'γ hScr' heq).sym h)

/-- A case split on `inr a` has the value that its branch has at `a`. -/
theorem extRelSh_sumRec_inr {S : Sig} (hSig : SigWf S) {n : Nat} {Γ : Ctx 0 n} {A B : Ty 0 n} {C C' : Ty 0 (n + 1)}
    {u v : Tm 0 (n + 1)} {scr : Tm 0 n} (hA : TyWf S [] Γ A) (hB : TyWf S [] Γ B)
    (hCC' : TyEq S [] (.snoc Γ (.sum A B)) C C')
    (hu : HasType S [] (.snoc Γ A) u (C.tsubst TSub.inlSub)) (hv : HasType S [] (.snoc Γ B) v (C.tsubst TSub.inrSub))
    (hScr : HasType S [] Γ scr (.sum A B)) {γ : TSub 0 0 n} (hγ : SubValid S [] .nil Γ γ) {a : Tm 0 0}
    (heq : TmEq S [] .nil (scr.tsubst γ) (.inr a) (.sum (A.tsubst γ) (B.tsubst γ)))
    {s : EShape} {e : Option IRTy} {w : OptDenote e}
    (h : ExtRelSh S ((C'.tsubst TSub.inrSub).tsubst (TSub.cons a γ)) (v.tsubst (TSub.cons a γ)) s e w) :
    ExtRelSh S ((C'.tsubst1 scr).tsubst γ) ((Tm.sumRec C u v scr).tsubst γ) s e w := by
  obtain ⟨hA', hB', hCγ, hCC'γ, hu', hv', hScr'⟩ := sumRec_tsubst hA hB hCC' hu hv hScr hγ hSig
  have hC'γ := (hCC'γ.tyWfs hSig).2
  have ha : HasType S [] .nil a (B.tsubst γ) := by
    obtain ⟨_, _, _, _, ha, hEq⟩ := (heq.hasTypes hSig).2.inv_inr hSig
    exact .conv ha (hEq.sum_inj hSig).2
  have hEq : TmEq S [] .nil (.sumRec (C.tsubst (TSub.lift γ)) (u.tsubst (TSub.lift γ)) (v.tsubst (TSub.lift γ))
      (scr.tsubst γ)) ((v.tsubst (TSub.lift γ)).tsubst1 a) ((C'.tsubst (TSub.lift γ)).tsubst1 (scr.tsubst γ)) :=
    ((TmEq.sumRec_cong hA' hB' (.refl hCγ) (.refl hu') (.refl hv') heq).trans
      ((TmEq.sumRec_inr hA' hB' hCγ hu' hv' ha).conv (TyEq.tsubst1_cong .nil hCγ hScr' heq).sym)).conv
      (hCC'γ.tsubst1 .nil hScr')
  rw [tm_tsubst_cons, ty_tsubst_inrSub_cons] at h
  rw [ty_tsubst_tsubst1, Tm.tsubst]
  exact ExtRelSh.expand hSig (hEq.hasTypes hSig).1 hEq
    (ExtRelSh.conv (TyEq.tsubst1_cong .nil hC'γ hScr' heq).sym h)

set_option maxHeartbeats 400000 in
/-- One step of the lowering is sound. -/
theorem lowerTmWith_sound {S : Sig} (hSig : SigWf S)
    (liftBool fin : Bool) (hAxF : fin = true → S.hasAxiom = false) (normFuel : Nat)
    {lowerNext : Trail → {n : Nat} → {Γ : Ctx 0 n} → {irΓ : List IRTy} →
      ECtx n Γ irΓ → Tm 0 n → Option (Expected n) → Except ExtractErr (LowerRes n irΓ)}
    (ihNext : ∀ {ch : Trail} {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy}
      {ec : ECtx n Γ irΓ} {t : Tm 0 n} {T_true : Ty 0 n} {exp : Option (Expected n)}
      {res : LowerRes n irΓ},
      HasType S [] Γ t T_true → ExpectedOk S Γ T_true exp →
      lowerNext ch ec t exp = .ok res → LowerSound S ec t T_true exp res)
    {tr : Trail} {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy}
    (ec : ECtx n Γ irΓ) {t : Tm 0 n} {T_true : Ty 0 n} (exp : Option (Expected n))
    {res : LowerRes n irΓ} (ht : HasType S [] Γ t T_true) (hExp : ExpectedOk S Γ T_true exp)
    (h : lowerTmWith liftBool fin normFuel lowerNext S tr ec t exp = .ok res) :
    LowerSound S ec t T_true exp res := by
  let ihSub : ∀ {tr : Trail} {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy}
      (ec : ECtx n Γ irΓ) (t : Tm 0 n) {T_true : Ty 0 n} (exp : Option (Expected n))
      {res : LowerRes n irΓ},
      HasType S [] Γ t T_true → ExpectedOk S Γ T_true exp →
      lowerNext tr ec t exp = .ok res → LowerSound S ec t T_true exp res :=
    fun {_ _ _ _} _ _ {_} _ {_} ht' hExp' h' => ihNext ht' hExp' h'
  -- Step 1: peel off what is done with the expected type.
  suffices hBody : ∀ {T_b : Ty 0 n} (exp_b : Option (Ty 0 n)) {res : LowerRes n irΓ},
      HasType S [] Γ t T_b →
      (∀ E, exp_b = some E → T_b = E) →
      lowerTmWith.lowerBody liftBool fin normFuel lowerNext S tr ec t exp_b = .ok res →
      LowerSound S ec t T_b (exp_b.map .of) res by
    unfold lowerTmWith at h
    cases exp with
    | none => exact hBody none ht (fun _ h0 => nomatch h0) h
    | some E =>
        obtain ⟨E, sE⟩ := E
        dsimp only at h
        obtain ⟨hTE, hShE⟩ := hExp _ rfl; subst T_true
        split at h
        · next hEr =>
            cases h
            refine ⟨by simp only [hEr, EShape.toIR], .refl (ht.tyWf hSig), ⟨rfl, rfl⟩, ?_⟩
            intro γ ρ hρ
            dsimp only
            rw [hEr]
            exact ht.tsubst .nil hρ.subValid
        split at h
        · next hU =>
            cases h
            exact ⟨(EShape.isUnit_toIR hU).symm, .refl (ht.tyWf hSig), ⟨rfl, rfl⟩, fun γ ρ hρ =>
              (extRelSh_unit_iff hSig hU (hShE (ht.tyWf hSig) γ hρ.subValid) _ _ _).mpr ⟨rfl, ht.tsubst .nil hρ.subValid⟩⟩
        · cases hNormE : extNormTy fin normFuel S Γ E with
          | none => rw [hNormE] at h; cases h
          | some E' =>
              rw [hNormE] at h; dsimp only at h
              obtain ⟨hEE', _⟩ := extNormTy_sound hSig hNormE (ht.tyWf hSig)
              have htE' : HasType S [] Γ t E' := .conv ht hEE'
              split at h
              · next hZ =>
                  -- There is no closed element, so nothing is claimed.
                  simp only [Bool.and_eq_true] at hZ
                  have hEmpty := isFinZero_sound hSig hZ.2 (htE'.tyWf hSig)
                  have hNo : ∀ {γ ρ}, SubExtRel S ec γ ρ → False := fun hρ =>
                    Feijoa.Model.consistency (assumptionFree_of_hasAxiom (hAxF hZ.1)) hSig _
                      ((HasType.conv htE' hEmpty).tsubst .nil hρ.subValid)
                  have hRaw : LowerRaw S ec t E' { ty := E', sh := .fin, irTy := some .nat, expr := .kept (.nLit 0) } :=
                    ⟨rfl, .refl (htE'.tyWf hSig), fun _ γ hγ => trivial, fun γ ρ hρ => (hNo hρ).elim⟩
                  obtain ⟨hIr, hRTy, hRExp, hRRel⟩ := LowerRes.retype_sound hSig hRaw hEE'.sym hShE h
                  exact ⟨hIr, hRTy.trans hEE'.sym, hRExp, hRRel⟩
              split at h
              · cases h
              · cases h
              · obtain ⟨res', hres', hRe⟩ := except_ok_bind h
                have hS := hBody (some E') htE' (fun _ h0 => by cases h0; rfl) hres'
                have hRaw : LowerRaw S ec t E' res' := hS.raw_map hSig
                obtain ⟨hIr, hRTy, hRExp, hRRel⟩ := LowerRes.retype_sound hSig hRaw hEE'.sym hShE hRe
                exact ⟨hIr, hRTy.trans hEE'.sym, hRExp, hRRel⟩
  clear h res
  intro T_b exp_b res ht_b hExpOnly hB
  -- When the extractor goes on with a term that `t` equals, the induction hypothesis is enough.
  have hVia : ∀ {tr : Trail} {t t' : Tm 0 n}, TmEq S [] Γ t t' T_b → lowerNext tr ec t' (exp_b.map .of) = .ok res →
      LowerSound S ec t T_b (exp_b.map .of) res := fun heq h =>
    lowerSound_of_tmEq hSig heq (ihNext (heq.hasTypes hSig).2 (.map hSig hExpOnly) h)
  match t with
  | .var x =>
      simp only [lowerTmWith.lowerBody, Ctx.lookupFast_eq] at hB
      have hInv := ht_b.inv_var hSig
      cases hL : ec.lookup x with
      | erased hEr =>
          rw [hL] at hB
          refine finishLower_sound hSig exp_b hExpOnly ⟨hEr.symm, hInv, shapeOf_self hSig, ?_⟩ hB
          intro γ ρ hρ
          have hLk := hρ.lookup_sound ec x
          rw [hL] at hLk
          exact extRelSh_erased hEr hLk
      | kept T hEr m =>
          rw [hL] at hB
          refine finishLower_sound hSig exp_b hExpOnly ⟨hEr.symm, hInv, shapeOf_self hSig, ?_⟩ hB
          intro γ ρ hρ
          have hLk := hρ.lookup_sound ec x
          rw [hL] at hLk
          exact hLk
  | .const c ls =>
      simp only [lowerTmWith.lowerBody, Ty.closedShiftFast_eq] at hB
      cases hc : S.lookup c with
      | none => rw [hc] at hB; cases hB
      | some decl =>
          cases decl with
          | mk A kind u =>
              cases kind with
              | axiomDecl => rw [hc] at hB; cases hB
              | opaqueDecl _ => rw [hc] at hB; cases hB
              | defDecl body =>
                  rw [hc] at hB
                  dsimp only at hB
                  obtain ⟨decl', hc', hlen, hTyEq⟩ := ht_b.inv_const hSig
                  rw [hc] at hc'; injection hc' with hd; subst hd
                  dsimp only at hlen hTyEq
                  simp only [hlen, ↓reduceIte] at hB
                  cases hNormA : extNormTy fin normFuel S .nil (A.lsubst ls) with
                  | none => rw [hNormA] at hB; cases hB
                  | some A' =>
                      rw [hNormA] at hB; dsimp only at hB
                      have hBodyTy : HasType S [] .nil (body.lsubst ls) (A.lsubst ls) :=
                        (sigWf_lookup_def hSig hc).2.2.lsubst ls
                      obtain ⟨hAA', _⟩ := extNormTy_sound hSig hNormA (hBodyTy.tyWf hSig)
                      have hBodyTy' : HasType S [] .nil (body.lsubst ls) A' := .conv hBodyTy hAA'
                      have hTyEq' : TyEq S [] Γ (A'.closedShift (d := 0) (n := n)) T_b :=
                        (tyEq_closedShift ht_b.ctxWf hAA'.sym).trans hTyEq
                      cases hA : eraseTermTy exp_b.isSome fin A' with
                      | error err => rw [hA] at hB; cases hB
                      | ok eA =>
                          cases eA with
                          | none =>
                              rw [hA] at hB
                              have hErShift : eraseTyOpt (A'.closedShift (d := 0) (n := n)) = none := by
                                rw [eraseTyOpt_closedShift]; exact (eraseTermTy_ok_eq hA).symm
                              refine finishLower_sound hSig exp_b hExpOnly
                                ⟨hErShift.symm, hTyEq', shapeOf_self hSig, ?_⟩ hB
                              intro γ ρ hρ
                              have hConstA' : HasType S [] Γ (.const c ls) (A'.closedShift (d := 0) (n := n)) :=
                                .conv (.const ht_b.ctxWf hc hlen) (tyEq_closedShift ht_b.ctxWf hAA')
                              exact extRelSh_erased hErShift (hConstA'.tsubst .nil hρ.subValid)
                          | some T =>
                              rw [hA] at hB
                              dsimp only at hB
                              split at hB
                              · cases hB
                              obtain ⟨rBody, hrBody, hFin⟩ := except_ok_bind hB
                              replace hrBody := mapError_ok hrBody
                              obtain ⟨hBodyIr, _, hBodyTyEq, hBodyRel⟩ :=
                                ihNext hBodyTy' (.of hSig) hrBody
                              have hBodyEqA : rBody.ty = A' := hBodyTyEq.1
                              have hIrShift : rBody.irTy = eraseTyOpt (A'.closedShift (d := 0) (n := n)) := by
                                rw [eraseTyOpt_closedShift, hBodyIr, hBodyTyEq.2]; rfl
                              refine finishLower_sound hSig exp_b hExpOnly
                                ⟨hIrShift, hTyEq', shapeOf_self hSig, ?_⟩ hFin
                              intro γ ρ hρ
                              have hATsub : (A'.closedShift (d := 0) (n := n)).tsubst γ = A' := by
                                unfold Ty.closedShift
                                rw [Ty.tsubst_tren]
                                have hd : DSub.closed (d := 0) = DSub.id := funext (fun i => Fin.elim0 i)
                                have hcomp : (fun x => γ (TRen.closed (n := n) x)) = TSub.id :=
                                  funext (fun i => Fin.elim0 i)
                                rw [hd, Ty.dsubst_id, hcomp, Ty.tsubst_id]
                              rw [Tm.tsubst, hATsub, eraseShape_closedShift, OptIRExpr.eval_weakenClosed]
                              have hbr := hBodyRel TSub.id () trivial
                              rw [hBodyEqA, hBodyTyEq.2, Ty.tsubst_id, Tm.tsubst_id] at hbr
                              have hcTy : HasType S [] .nil (.const c ls) A' := by
                                have h0 : HasType S [] .nil (.const c ls) (A.lsubst ls).closedShift :=
                                  HasType.const (S := S) (d := 0) (n := 0) (Φ := []) .nil hc hlen
                                rw [ty_closedShift_zero] at h0
                                exact .conv h0 hAA'
                              have hdelta : TmEq S [] .nil (.const c ls) (body.lsubst ls) A' := by
                                have h0 : TmEq S [] .nil (.const c ls) (body.lsubst ls).closedShift (A.lsubst ls).closedShift :=
                                  TmEq.const_delta (S := S) (d := 0) (n := 0) (Φ := []) .nil hc hlen
                                rw [tm_closedShift_zero, ty_closedShift_zero] at h0
                                exact TmEq.conv h0 hAA'
                              exact ExtRelSh.expand hSig hcTy hdelta hbr
  | .emptyRec C e =>
      simp only [lowerTmWith.lowerBody, Ty.tsubst1Fast_eq] at hB
      obtain ⟨hCwf, heTy, hTyEq⟩ := ht_b.inv_emptyRec hSig
      cases hNormD : extNormTy fin normFuel S Γ (C.tsubst1 e) with
      | none => rw [hNormD] at hB; cases hB
      | some D =>
          rw [hNormD] at hB; dsimp only at hB
          obtain ⟨hDeq, _⟩ := extNormTy_sound hSig hNormD (hTyEq.tyWfs hSig).1
          have hTyEq' := hDeq.sym.trans hTyEq
          obtain ⟨eD, hED, h1⟩ := except_ok_bind hB
          have hEDeq := eraseCoreTy_ok_eq hED
          cases eD with
          | none =>
              refine finishLower_sound hSig exp_b hExpOnly ⟨hEDeq, hTyEq', shapeOf_self hSig, ?_⟩ h1
              intro γ ρ hρ
              exact extRelSh_erased hEDeq.symm ((HasType.conv ht_b hTyEq'.sym).tsubst .nil hρ.subValid)
          | some T =>
              dsimp only at h1
              split at h1
              · cases h1
              · next hAx =>
                  refine finishLower_sound hSig exp_b hExpOnly ⟨hEDeq, hTyEq', shapeOf_self hSig, ?_⟩ h1
                  intro γ ρ hρ
                  exact absurd (heTy.tsubst .nil hρ.subValid)
                    (Feijoa.Model.consistency (assumptionFree_of_hasAxiom (by simpa using hAx)) hSig _)
  | .tt =>
      simp only [lowerTmWith.lowerBody] at hB
      refine finishLower_sound hSig exp_b hExpOnly
        ⟨rfl, (hasType_inv_ground ht_b).1 rfl, shapeOf_self hSig, ?_⟩ hB
      intro γ ρ _
      exact ⟨.tt .nil, .refl (.unit .nil), .refl (.tt .nil)⟩
  | .true =>
      simp only [lowerTmWith.lowerBody] at hB
      refine finishLower_sound hSig exp_b hExpOnly
        ⟨rfl, (hasType_inv_ground ht_b).2.1 rfl, shapeOf_self hSig, ?_⟩ hB
      intro γ ρ _
      exact ⟨.true .nil, .refl (.bool .nil), .refl (.true .nil)⟩
  | .false =>
      simp only [lowerTmWith.lowerBody] at hB
      refine finishLower_sound hSig exp_b hExpOnly
        ⟨rfl, (hasType_inv_ground ht_b).2.2.1 rfl, shapeOf_self hSig, ?_⟩ hB
      intro γ ρ _
      exact ⟨.false .nil, .refl (.bool .nil), .refl (.false .nil)⟩
  | .zero =>
      simp only [lowerTmWith.lowerBody] at hB
      refine finishLower_sound hSig exp_b hExpOnly
        ⟨rfl, (hasType_inv_ground ht_b).2.2.2 rfl, shapeOf_self hSig, ?_⟩ hB
      intro γ ρ _
      exact ⟨.zero .nil, .refl (.nat .nil), .refl (.zero .nil)⟩
  | .natLit k =>
      simp only [lowerTmWith.lowerBody] at hB
      refine finishLower_sound hSig exp_b hExpOnly
        ⟨rfl, ht_b.inv_natLit hSig, shapeOf_self hSig, ?_⟩ hB
      intro γ ρ _
      exact ⟨.natLit k .nil, .refl (.nat .nil), natLit_tmEq_reifyNat k⟩
  | .succ u =>
      simp only [lowerTmWith.lowerBody] at hB
      obtain ⟨rU, hrU, h1⟩ := except_ok_bind hB
      obtain ⟨irU, hirU, hFin⟩ := except_ok_bind h1
      obtain ⟨hu, hTyEq⟩ := ht_b.inv_succ hSig
      have hSU := ihSub ec u (some (.of .nat)) hu (.of hSig) hrU
      refine finishLower_sound hSig exp_b hExpOnly ⟨rfl, hTyEq, shapeOf_self hSig, ?_⟩ hFin
      intro γ ρ hρ
      have hRelU := lowerRes_ir_extRelSh hSU hirU hρ
      rw [hSU.sh_some] at hRelU
      exact ⟨.succ hRelU.1, .refl (.nat .nil), .succ_cong hRelU.2.2⟩
  | .boolRec C scr u0 u1 =>
      simp only [lowerTmWith.lowerBody, Ty.tsubst1Fast_eq] at hB
      obtain ⟨hCwf, hScrTy, h0Ty, h1Ty, hTyEq⟩ := ht_b.inv_boolRec hSig
      cases hNormC : extNormTy fin normFuel S (.snoc Γ .bool) C with
      | none => rw [hNormC] at hB; cases hB
      | some C' =>
          rw [hNormC] at hB; dsimp only at hB
          obtain ⟨hCC', hC'wf⟩ := extNormTy_sound hSig hNormC hCwf
          have h0Ty' : HasType S [] Γ u0 (C'.tsubst1 .true) :=
            .conv h0Ty (hCC'.tsubst1 ht_b.ctxWf (.true ht_b.ctxWf))
          have h1Ty' : HasType S [] Γ u1 (C'.tsubst1 .false) :=
            .conv h1Ty (hCC'.tsubst1 ht_b.ctxWf (.false ht_b.ctxWf))
          have hTyEq' : TyEq S [] Γ (C'.tsubst1 scr) T_b :=
            (hCC'.sym.tsubst1 ht_b.ctxWf hScrTy).trans hTyEq
          obtain ⟨eC, hEC, h1⟩ := except_ok_bind hB
          have hECeq := eraseTermTy_ok_eq hEC
          cases eC with
          | none =>
              have hEr : eraseTyOpt C' = none := hECeq.symm
              refine finishLower_sound hSig exp_b hExpOnly
                ⟨hEr.symm, hTyEq', shapeOf_subst hSig _ _, ?_⟩ h1
              intro γ ρ hρ
              have hTerm' : HasType S [] Γ (.boolRec C scr u0 u1) (C'.tsubst1 scr) :=
                .conv (.boolRec hCwf hScrTy h0Ty h1Ty) (hCC'.tsubst1 ht_b.ctxWf hScrTy)
              exact extRelSh_erased hEr (hTerm'.tsubst .nil hρ.subValid)
          | some T =>
              obtain ⟨rScr, hrScr, h2⟩ := except_ok_bind h1
              obtain ⟨irScr, hirScr, h3⟩ := except_ok_bind h2
              obtain ⟨r0, hr0, h4⟩ := except_ok_bind h3
              obtain ⟨ir0, hir0, h5⟩ := except_ok_bind h4
              obtain ⟨r1, hr1, h6⟩ := except_ok_bind h5
              obtain ⟨ir1, hir1, hFin⟩ := except_ok_bind h6
              have hSScr := ihSub ec scr (some (.of .bool)) hScrTy
                (.of hSig) hrScr
              have hS0 := ihSub ec u0 (some ⟨C'.tsubst1 .true, eraseShape C'⟩) h0Ty'
                (.subst hSig _ _) hr0
              have hS1 := ihSub ec u1 (some ⟨C'.tsubst1 .false, eraseShape C'⟩) h1Ty'
                (.subst hSig _ _) hr1
              refine finishLower_sound hSig exp_b hExpOnly
                ⟨hECeq, hTyEq', shapeOf_subst hSig _ _, ?_⟩ hFin
              intro γ ρ hρ
              have hSub := hρ.subValid
              have hCγ : TyWf S [] (.snoc .nil .bool) (C.tsubst (TSub.lift γ)) :=
                hCwf.tsubst (.snoc .nil (.bool .nil)) (hSub.lift .nil .bool (.bool .nil))
              have hC'γ : TyWf S [] (.snoc .nil .bool) (C'.tsubst (TSub.lift γ)) :=
                hC'wf.tsubst (.snoc .nil (.bool .nil)) (hSub.lift .nil .bool (.bool .nil))
              have hCC'γ : TyEq S [] (.snoc .nil .bool) (C.tsubst (TSub.lift γ)) (C'.tsubst (TSub.lift γ)) :=
                hCC'.tsubst (.snoc .nil (.bool .nil)) (hSub.lift .nil .bool (.bool .nil))
              have hScr' := hScrTy.tsubst .nil hSub
              have h0' := h0Ty.tsubst .nil hSub
              have h1' := h1Ty.tsubst .nil hSub
              rw [ty_tsubst_tsubst1] at h0' h1'
              have hRelScr := lowerRes_ir_extRelSh hSScr hirScr hρ
              rw [hSScr.sh_some] at hRelScr
              have hRel0 := lowerRes_ir_extRelSh hS0 hir0 hρ
              rw [hS0.sh_some] at hRel0
              have hRel1 := lowerRes_ir_extRelSh hS1 hir1 hρ
              rw [hS1.sh_some] at hRel1
              rw [ty_tsubst_tsubst1] at hRel0 hRel1 ⊢
              have hTerm : HasType S [] .nil
                  (.boolRec (C.tsubst (TSub.lift γ)) (scr.tsubst γ) (u0.tsubst γ) (u1.tsubst γ))
                  ((C'.tsubst (TSub.lift γ)).tsubst1 (scr.tsubst γ)) :=
                .conv (.boolRec hCγ hScr' h0' h1') (hCC'γ.tsubst1 .nil hScr')
              simp only [OptIRExpr.eval, IRExpr.eval, Tm.tsubst]
              cases hb : irScr.eval ρ with
              | true =>
                  rw [hb] at hRelScr
                  simp only [↓reduceIte]
                  have hCeq := (TyEq.tsubst1_cong .nil hCγ hScr' hRelScr.2.2).sym
                  have hC'eq := (TyEq.tsubst1_cong .nil hC'γ hScr' hRelScr.2.2).sym
                  have hteq : TmEq S [] .nil
                      (.boolRec (C.tsubst (TSub.lift γ)) (scr.tsubst γ) (u0.tsubst γ) (u1.tsubst γ))
                      (u0.tsubst γ) ((C'.tsubst (TSub.lift γ)).tsubst1 (scr.tsubst γ)) :=
                    ((TmEq.boolRec_cong (.refl hCγ) hRelScr.2.2 (.refl h0') (.refl h1')).trans
                      ((TmEq.boolRec_true hCγ h0' h1').conv hCeq)).conv (hCC'γ.tsubst1 .nil hScr')
                  exact ExtRelSh.expand hSig hTerm hteq (ExtRelSh.conv hC'eq hRel0)
              | false =>
                  rw [hb] at hRelScr
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  have hCeq := (TyEq.tsubst1_cong .nil hCγ hScr' hRelScr.2.2).sym
                  have hC'eq := (TyEq.tsubst1_cong .nil hC'γ hScr' hRelScr.2.2).sym
                  have hteq : TmEq S [] .nil
                      (.boolRec (C.tsubst (TSub.lift γ)) (scr.tsubst γ) (u0.tsubst γ) (u1.tsubst γ))
                      (u1.tsubst γ) ((C'.tsubst (TSub.lift γ)).tsubst1 (scr.tsubst γ)) :=
                    ((TmEq.boolRec_cong (.refl hCγ) hRelScr.2.2 (.refl h0') (.refl h1')).trans
                      ((TmEq.boolRec_false hCγ h0' h1').conv hCeq)).conv (hCC'γ.tsubst1 .nil hScr')
                  exact ExtRelSh.expand hSig hTerm hteq (ExtRelSh.conv hC'eq hRel1)
  | .natRec C z s scr =>
      simp only [lowerTmWith.lowerBody, Ty.tsubstFast_eq, FastTSub.toTSub] at hB
      obtain ⟨hCwf, hZTy, hSTy, hScrTy, hTyEq⟩ := ht_b.inv_natRec hSig
      cases hNormC : extNormTy fin normFuel S (.snoc Γ .nat) C with
      | none => rw [hNormC] at hB; cases hB
      | some C' =>
          rw [hNormC] at hB; dsimp only at hB
          obtain ⟨hCC', hC'wf⟩ := extNormTy_sound hSig hNormC hCwf
          have hZTy' : HasType S [] Γ z (C'.tsubst1 .zero) :=
            .conv hZTy (hCC'.tsubst1 ht_b.ctxWf (.zero ht_b.ctxWf))
          have hSTy' : HasType S [] (.snoc (.snoc Γ .nat) C') s (C'.tsubst TSub.natStep) :=
            .conv (hSTy.ctxConv1 hC'wf hCC'.sym)
              (hCC'.tsubst (.snoc (.snoc ht_b.ctxWf (.nat ht_b.ctxWf)) hC'wf)
                (subValid_natStep ht_b.ctxWf hC'wf))
          have hTyEq' : TyEq S [] Γ (C'.tsubst1 scr) T_b :=
            (hCC'.sym.tsubst1 ht_b.ctxWf hScrTy).trans hTyEq
          split at hB
          · cases hB
          · next hC =>
              have hECeq := eraseTermTy_ok_eq hC
              have hEr : eraseTyOpt C' = none := hECeq.symm
              refine finishLower_sound hSig exp_b hExpOnly
                ⟨hEr.symm, hTyEq', shapeOf_subst hSig _ _, ?_⟩ hB
              intro γ ρ hρ
              have hTerm' : HasType S [] Γ (.natRec C z s scr) (C'.tsubst1 scr) :=
                .conv (.natRec hCwf hZTy hSTy hScrTy) (hCC'.tsubst1 ht_b.ctxWf hScrTy)
              exact extRelSh_erased hEr (hTerm'.tsubst .nil hρ.subValid)
          · next T hC =>
              have hECeq := eraseTermTy_ok_eq hC
              obtain ⟨rScr, hrScr, h1⟩ := except_ok_bind hB
              obtain ⟨irScr, hirScr, h2⟩ := except_ok_bind h1
              obtain ⟨rZ, hrZ, h3⟩ := except_ok_bind h2
              obtain ⟨irZ, hirZ, h4⟩ := except_ok_bind h3
              obtain ⟨rS, hrS, h5⟩ := except_ok_bind h4
              obtain ⟨irS, hirS, hFin⟩ := except_ok_bind h5
              let ec1 : ECtx (n + 1) (.snoc Γ .nat) (.nat :: irΓ) := .keep rfl ec
              let ec2 : ECtx (n + 2) (.snoc (.snoc Γ .nat) C') (T :: .nat :: irΓ) :=
                .keep hECeq.symm ec1
              have hSScr := ihSub ec scr (some (.of .nat)) hScrTy
                (.of hSig) hrScr
              have hSZ := ihSub ec z (some ⟨C'.tsubst1 .zero, eraseShape C'⟩) hZTy'
                (.subst hSig _ _) hrZ
              have hSS := ihSub ec2 s (some ⟨C'.tsubst TSub.natStep, eraseShape C'⟩) hSTy'
                (.subst hSig _ _) hrS
              refine finishLower_sound hSig exp_b hExpOnly
                ⟨hECeq, hTyEq', shapeOf_subst hSig _ _, ?_⟩ hFin
              intro γ ρ hρ
              have hSub := hρ.subValid
              let Cγ : Ty 0 1 := C.tsubst (TSub.lift γ)
              let C'γ : Ty 0 1 := C'.tsubst (TSub.lift γ)
              let z' : Tm 0 0 := z.tsubst γ
              let s' : Tm 0 2 := s.tsubst (TSub.lift2 γ)
              have hCγ : TyWf S [] (.snoc .nil .nat) Cγ :=
                hCwf.tsubst (.snoc .nil (.nat .nil)) (hSub.lift .nil .nat (.nat .nil))
              have hC'γ : TyWf S [] (.snoc .nil .nat) C'γ :=
                hC'wf.tsubst (.snoc .nil (.nat .nil)) (hSub.lift .nil .nat (.nat .nil))
              have hCC'γ : TyEq S [] (.snoc .nil .nat) Cγ C'γ :=
                hCC'.tsubst (.snoc .nil (.nat .nil)) (hSub.lift .nil .nat (.nat .nil))
              have hz' : HasType S [] .nil z' (Cγ.tsubst1 .zero) := by
                have h0 := hZTy.tsubst .nil hSub
                rw [ty_tsubst_tsubst1] at h0; exact h0
              have hs' : HasType S [] (.snoc (.snoc .nil .nat) Cγ) s' (Cγ.tsubst TSub.natStep) := by
                have hSub1 := hSub.lift .nil .nat (.nat .nil)
                have hSub2 := hSub1.lift (.snoc .nil (.nat .nil)) C hCγ
                have h0 := hSTy.tsubst (.snoc (.snoc .nil (.nat .nil)) hCγ) hSub2
                have hNatStep : (C.tsubst TSub.natStep).tsubst (TSub.lift (TSub.lift γ)) = Cγ.tsubst TSub.natStep := by
                  simp only [Cγ, Ty.tsubst_comp]
                  congr 1; funext x
                  refine Fin.cases rfl (fun j => ?_) x
                  simp only [TSub.comp, TSub.natStep, TSub.lift, Fin.cases_succ,
                    Tm.tsubst, Tm.tsubst_tren, Tm.tren_comp]
                  exact (Tm.tsubst_ofRen (TRen.shift ∘ TRen.shift) (γ j)).symm
                rw [hNatStep] at h0; exact h0
              have hRelZ : ExtRelSh S (C'γ.tsubst1 .zero) z' (eraseShape C') (some T) (irZ.eval ρ) := by
                have h0 := lowerRes_ir_extRelSh hSZ hirZ hρ
                rw [hSZ.sh_some, ty_tsubst_tsubst1] at h0; exact h0
              have hRelScr := lowerRes_ir_extRelSh hSScr hirScr hρ
              rw [hSScr.sh_some] at hRelScr
              simp only [OptIRExpr.eval, IRExpr.eval, Tm.tsubst, ty_tsubst_tsubst1]
              have hInd : ∀ (k : Nat) (w : Tm 0 0),
                  HasType S [] .nil w .nat → TmEq S [] .nil w (reifyNat k) .nat →
                  ExtRelSh S (C'γ.tsubst1 w) (.natRec Cγ z' s' w) (eraseShape C') (some T)
                    (natFoldHost (irZ.eval ρ) (fun k' ih => irS.eval (ih, k', ρ)) k) := by
                intro k
                induction k with
                | zero =>
                    intro w hw hweq
                    have hCeq := (TyEq.tsubst1_cong .nil hCγ hw hweq).sym
                    have hC'eq := (TyEq.tsubst1_cong .nil hC'γ hw hweq).sym
                    have hRecTy : HasType S [] .nil (.natRec Cγ z' s' w) (C'γ.tsubst1 w) :=
                      .conv (.natRec hCγ hz' hs' hw) (hCC'γ.tsubst1 .nil hw)
                    have hRecEq : TmEq S [] .nil (.natRec Cγ z' s' w) z' (C'γ.tsubst1 w) :=
                      ((TmEq.natRec_cong hCγ (.refl hCγ) (.refl hz') (.refl hs') hweq).trans
                        ((TmEq.natRec_zero hCγ hz' hs').conv hCeq)).conv (hCC'γ.tsubst1 .nil hw)
                    exact ExtRelSh.expand hSig hRecTy hRecEq (ExtRelSh.conv hC'eq hRelZ)
                | succ k ihk =>
                    intro w hw hweq
                    let u : Tm 0 0 := reifyNat k
                    have hu : HasType S [] .nil u .nat := reifyNat_hasType k
                    have hRelU : ExtRelSh S .nat u .nat (some .nat) k :=
                      ⟨hu, .refl (.nat .nil), .refl hu⟩
                    have hIH := ihk u hu (.refl hu)
                    let ihVal := natFoldHost (irZ.eval ρ) (fun k' ih => irS.eval (ih, k', ρ)) k
                    let ihTm := Tm.natRec Cγ z' s' u
                    let γ1 : TSub 0 0 (n + 1) := TSub.cons u γ
                    let γ2 : TSub 0 0 (n + 2) := TSub.cons ihTm γ1
                    have hSub1 : SubExtRel S ec1 γ1 (k, ρ) := by
                      refine ⟨?_, ?_⟩
                      · simp only [γ1, TSub.cons, Fin.cases_zero, Ty.tsubst, eraseShape]
                        exact hRelU
                      · rw [tsub_cons_tail]; exact hρ
                    have hSub2 : SubExtRel S ec2 γ2 (ihVal, k, ρ) := by
                      refine ⟨?_, ?_⟩
                      · simp only [γ2, TSub.cons, Fin.cases_zero]
                        rw [tsub_cons_tail, ty_tsubst_cons]
                        exact hIH
                      · rw [tsub_cons_tail]; exact hSub1
                    have hStepRel := lowerRes_ir_extRelSh hSS hirS hSub2
                    rw [hSS.sh_some, tm_tsubst_cons2, ty_tsubst_natStep_cons2] at hStepRel
                    rw [natFoldHost_succ]
                    have hCeq := (TyEq.tsubst1_cong .nil hCγ hw hweq).sym
                    have hC'eq := (TyEq.tsubst1_cong .nil hC'γ hw hweq).sym
                    have hRecTy : HasType S [] .nil (.natRec Cγ z' s' w) (C'γ.tsubst1 w) :=
                      .conv (.natRec hCγ hz' hs' hw) (hCC'γ.tsubst1 .nil hw)
                    have hRecEq : TmEq S [] .nil (.natRec Cγ z' s' w) (s'.tsubst2 u ihTm) (C'γ.tsubst1 w) :=
                      ((TmEq.natRec_cong hCγ (.refl hCγ) (.refl hz') (.refl hs') hweq).trans
                        ((TmEq.natRec_succ hCγ hz' hs' hu).conv hCeq)).conv (hCC'γ.tsubst1 .nil hw)
                    exact ExtRelSh.expand hSig hRecTy hRecEq (ExtRelSh.conv hC'eq hStepRel)
              exact hInd (irScr.eval ρ) (scr.tsubst γ) hRelScr.1 hRelScr.2.2
  | .inl u =>
      cases exp_b with
      | none => simp [lowerTmWith.lowerBody] at hB
      | some E =>
          have hTE := hExpOnly E rfl; subst T_b
          cases E with
          | sum A B =>
              simp only [lowerTmWith.lowerBody] at hB
              obtain ⟨eA, hEA, h1⟩ := except_ok_bind hB
              obtain ⟨eB, hEB, h2⟩ := except_ok_bind h1
              have hEAeq := eraseCoreTy_ok_eq hEA
              have hEBeq := eraseCoreTy_ok_eq hEB
              obtain ⟨A', B', _, _, hu', hSumEq⟩ := ht_b.inv_inl hSig
              obtain ⟨hA'A, _⟩ := hSumEq.sum_inj hSig
              have huA : HasType S [] Γ u A := .conv hu' hA'A
              cases eA with
              | none =>
                  injection h2 with hr; subst hr
                  refine ⟨by simp only [eraseShape, EShape.toIR]; rw [show (eraseShape A).toIR = none from hEAeq.symm, show (eraseShape B).toIR = eB from hEBeq.symm]; rfl,
                    .refl (ht_b.tyWf hSig), ⟨rfl, rfl⟩, ?_⟩
                  intro γ ρ hρ
                  have hInlTy := ht_b.tsubst .nil hρ.subValid
                  refine ⟨hInlTy, A.tsubst γ, B.tsubst γ, .refl (hInlTy.tyWf hSig),
                    u.tsubst γ, .refl hInlTy, ?_⟩
                  rw [show (eraseShape A).toIR = none from hEAeq.symm]
                  exact ⟨rfl, huA.tsubst .nil hρ.subValid⟩
              | some tA =>
                  obtain ⟨rU, hrU, h3⟩ := except_ok_bind h2
                  obtain ⟨irU, hirU, h4⟩ := except_ok_bind h3
                  injection h4 with hr; subst hr
                  have hSU := ihSub ec u (some (.of A)) huA
                    (.of hSig) hrU
                  refine ⟨by simp only [eraseShape, EShape.toIR]; rw [show (eraseShape A).toIR = some tA from hEAeq.symm, show (eraseShape B).toIR = eB from hEBeq.symm]; rfl,
                    .refl (ht_b.tyWf hSig), ⟨rfl, rfl⟩, ?_⟩
                  intro γ ρ hρ
                  have hInlTy := ht_b.tsubst .nil hρ.subValid
                  have hRelU := lowerRes_ir_extRelSh hSU hirU hρ
                  rw [hSU.sh_some] at hRelU
                  refine ⟨hInlTy, A.tsubst γ, B.tsubst γ, .refl (hInlTy.tyWf hSig),
                    u.tsubst γ, .refl hInlTy, ?_⟩
                  rw [show (eraseShape A).toIR = some tA from hEAeq.symm]
                  exact ⟨rfl, hRelU⟩
          | leaf _ | unOp _ _ | binder _ _ _ | pathP _ _ _ | glue _ _ _ _ | id _ _ _ | quot _ _ | pushout _ _ _ _ _ =>
              simp [lowerTmWith.lowerBody, finIndex?] at hB
          | el c =>
              simp only [lowerTmWith.lowerBody] at hB
              split at hB
              · cases hB
              next L i hL =>
              split at hB
              · cases hB
              next j hj =>
              obtain ⟨hShF, hjTy, hAwf, hFAB⟩ := finTy_pred hSig (ht_b.tyWf hSig) hL hj
              obtain ⟨A', B', _, _, hu', hSumEq⟩ := ht_b.inv_inl hSig
              have huA : HasType S [] Γ u (finTy L j) := .conv hu' ((hSumEq.trans hFAB).sum_inj hSig).1
              obtain ⟨rU, hrU, h1⟩ := except_ok_bind hB
              obtain ⟨irU, hirU, h2⟩ := except_ok_bind h1
              cases h2
              have hSU := ihSub ec u (some ⟨finTy L j, .fin⟩) huA (.of hSig) hrU
              refine ⟨rfl, .refl (ht_b.tyWf hSig), ⟨rfl, hShF.symm⟩, fun γ ρ hρ => ?_⟩
              have hRelU := lowerRes_ir_extRelSh hSU hirU hρ
              rw [hSU.sh_some] at hRelU
              exact fin_inl hSig (hFAB.tsubst .nil hρ.subValid) hRelU
  | .inr v =>
      cases exp_b with
      | none => simp [lowerTmWith.lowerBody] at hB
      | some E =>
          have hTE := hExpOnly E rfl; subst T_b
          cases E with
          | sum A B =>
              simp only [lowerTmWith.lowerBody] at hB
              obtain ⟨eA, hEA, h1⟩ := except_ok_bind hB
              obtain ⟨eB, hEB, h2⟩ := except_ok_bind h1
              have hEAeq := eraseCoreTy_ok_eq hEA
              have hEBeq := eraseCoreTy_ok_eq hEB
              obtain ⟨A', B', _, _, hv', hSumEq⟩ := ht_b.inv_inr hSig
              obtain ⟨_, hB'B⟩ := hSumEq.sum_inj hSig
              have hvB : HasType S [] Γ v B := .conv hv' hB'B
              cases eB with
              | none =>
                  injection h2 with hr; subst hr
                  refine ⟨by simp only [eraseShape, EShape.toIR]; rw [show (eraseShape A).toIR = eA from hEAeq.symm, show (eraseShape B).toIR = none from hEBeq.symm]; rfl,
                    .refl (ht_b.tyWf hSig), ⟨rfl, rfl⟩, ?_⟩
                  intro γ ρ hρ
                  have hInrTy := ht_b.tsubst .nil hρ.subValid
                  refine ⟨hInrTy, A.tsubst γ, B.tsubst γ, .refl (hInrTy.tyWf hSig),
                    v.tsubst γ, .refl hInrTy, ?_⟩
                  rw [show (eraseShape B).toIR = none from hEBeq.symm]
                  exact ⟨rfl, hvB.tsubst .nil hρ.subValid⟩
              | some tB =>
                  obtain ⟨rV, hrV, h3⟩ := except_ok_bind h2
                  obtain ⟨irV, hirV, h4⟩ := except_ok_bind h3
                  injection h4 with hr; subst hr
                  have hSV := ihSub ec v (some (.of B)) hvB
                    (.of hSig) hrV
                  refine ⟨by simp only [eraseShape, EShape.toIR]; rw [show (eraseShape A).toIR = eA from hEAeq.symm, show (eraseShape B).toIR = some tB from hEBeq.symm]; rfl,
                    .refl (ht_b.tyWf hSig), ⟨rfl, rfl⟩, ?_⟩
                  intro γ ρ hρ
                  have hInrTy := ht_b.tsubst .nil hρ.subValid
                  have hRelV := lowerRes_ir_extRelSh hSV hirV hρ
                  rw [hSV.sh_some] at hRelV
                  refine ⟨hInrTy, A.tsubst γ, B.tsubst γ, .refl (hInrTy.tyWf hSig),
                    v.tsubst γ, .refl hInrTy, ?_⟩
                  rw [show (eraseShape B).toIR = some tB from hEBeq.symm]
                  exact ⟨rfl, hRelV⟩
          | leaf _ | unOp _ _ | binder _ _ _ | pathP _ _ _ | glue _ _ _ _ | id _ _ _ | quot _ _ | pushout _ _ _ _ _ =>
              simp [lowerTmWith.lowerBody, finIndex?] at hB
          | el c =>
              simp only [lowerTmWith.lowerBody] at hB
              split at hB
              · cases hB
              next L i hL =>
              split at hB
              · cases hB
              next j hj =>
              obtain ⟨hShF, hjTy, hAwf, hFAB⟩ := finTy_pred hSig (ht_b.tyWf hSig) hL hj
              obtain ⟨A', B', _, _, hv', hSumEq⟩ := ht_b.inv_inr hSig
              have hvU : HasType S [] Γ v .unit := .conv hv' ((hSumEq.trans hFAB).sum_inj hSig).2
              obtain ⟨rJ, hrJ, h1⟩ := except_ok_bind hB
              obtain ⟨irJ, hirJ, h2⟩ := except_ok_bind h1
              cases h2
              have hSJ := ihSub ec j (some (.of .nat)) hjTy (.of hSig) hrJ
              refine ⟨rfl, .refl (ht_b.tyWf hSig), ⟨rfl, hShF.symm⟩, fun γ ρ hρ => ?_⟩
              have hRelJ := lowerRes_ir_extRelSh hSJ hirJ hρ
              rw [hSJ.sh_some] at hRelJ
              exact fin_inr hSig (hFAB.tsubst .nil hρ.subValid)
                (finTy_finCl hSig (hAwf.tsubst .nil hρ.subValid) hRelJ) (hvU.tsubst .nil hρ.subValid)
  | .sumRec C u v scr =>
      simp only [lowerTmWith.lowerBody, Ty.tsubstFast_eq, FastTSub.toTSub] at hB
      obtain ⟨A0, B0, hA0wf, hB0wf, hCwf, huTy, hvTy, hScrTy, hTyEq⟩ := ht_b.inv_sumRec hSig
      cases hNormD : extNormTy fin normFuel S Γ (C.tsubst1 scr) with
      | none => rw [hNormD] at hB; cases hB
      | some D =>
          rw [hNormD] at hB; dsimp only at hB
          obtain ⟨hDeq, _⟩ := extNormTy_sound hSig hNormD (hTyEq.tyWfs hSig).1
          obtain ⟨eD, hED, h1⟩ := except_ok_bind hB
          have hEDeq := eraseTermTy_ok_eq hED
          cases eD with
          | none =>
              refine finishLower_sound hSig exp_b hExpOnly
                ⟨hEDeq, hDeq.sym.trans hTyEq, shapeOf_self hSig, ?_⟩ h1
              intro γ ρ hρ
              have hTerm' : HasType S [] Γ (.sumRec C u v scr) D :=
                .conv (.sumRec hA0wf hB0wf hCwf huTy hvTy hScrTy) hDeq
              exact extRelSh_erased hEDeq.symm (hTerm'.tsubst .nil hρ.subValid)
          | some _ =>
              obtain ⟨rScr, hrScr, h2⟩ := except_ok_bind h1
              have hSScr := ihSub ec scr none hScrTy .none hrScr
              cases hRty : rScr.ty with
              | leaf _ | unOp _ _ | binder _ _ _ | pathP _ _ _ | glue _ _ _ _ | id _ _ _ | quot _ _ | pushout _ _ _ _ _ =>
                  rw [hRty] at h2; cases h2
              | el c =>
                  rw [hRty] at h2; dsimp only at h2
                  have hFEq : TyEq S [] Γ (.el c) (.sum A0 B0) := by
                    rw [← hRty]; exact hSScr.2.1
                  have hFwf := (hFEq.tyWfs hSig).1
                  split at h2
                  · cases h2
                  next L i hL =>
                  split at h2
                  · next j C' hj hNormC =>
                      obtain ⟨hShF, hjTy, hAwf, hFAB⟩ := finTy_pred hSig hFwf hL hj
                      have hBwf : TyWf S [] Γ .unit := .unit ht_b.ctxWf
                      have hE : ∀ t : Tm 0 0, ¬ HasType S [] .nil t .empty :=
                        Feijoa.Model.consistency (assumptionFree_of_hasAxiom (hAxF rfl)) hSig
                      have hSumEq := hFAB.sym.trans hFEq
                      obtain ⟨hAA0, hBB0⟩ := hSumEq.sum_inj hSig
                      have hCwf_F : TyWf S [] (.snoc Γ (.el c)) C := hCwf.ctxConv1 hFwf hFEq
                      have hScrF : HasType S [] Γ scr (.el c) := .conv hScrTy hFEq.sym
                      have hScrS := HasType.conv hScrF hFAB
                      obtain ⟨hCC'_F, hC'wf⟩ := extNormTy_sound hSig hNormC hCwf_F
                      have hCC'_AB := hCC'_F.ctxConv1 (.sum hAwf hBwf) hFAB.sym
                      have hTyEq' : TyEq S [] Γ (C'.tsubst1 scr) T_b :=
                        (hCC'_F.sym.tsubst1 ht_b.ctxWf hScrF).trans hTyEq
                      obtain ⟨eC, hEC, h2⟩ := except_ok_bind h2
                      have hECeq := eraseCoreTy_ok_eq hEC
                      rcases eC with _ | T
                      · cases h2
                      have huA := huTy.ctxConv1 hAwf hAA0
                      have hvB := hvTy.ctxConv1 hBwf hBB0
                      have huA' := HasType.conv huA
                        (hCC'_AB.tsubst (.snoc hAwf.ctxWf hAwf) (subValid_inlSub hAwf hBwf))
                      have hvB' := HasType.conv hvB
                        (hCC'_AB.tsubst (.snoc hBwf.ctxWf hBwf) (subValid_inrSub hAwf hBwf))
                      dsimp only at h2
                      obtain ⟨irScr, hirScr, h2⟩ := except_ok_bind h2
                      obtain ⟨rJ, hrJ, h2⟩ := except_ok_bind h2
                      obtain ⟨irJ, hirJ, h2⟩ := except_ok_bind h2
                      obtain ⟨rU, hrU, h2⟩ := except_ok_bind h2
                      obtain ⟨irU, hirU, h2⟩ := except_ok_bind h2
                      obtain ⟨rV, hrV, h2⟩ := except_ok_bind h2
                      obtain ⟨irV, hirV, hFin⟩ := except_ok_bind h2
                      have hSJ := ihSub ec j (some (.of .nat)) hjTy (.of hSig) hrJ
                      have hSU := ihSub _ u (some ⟨C'.tsubst TSub.inlSub, eraseShape C'⟩) huA' (.subst hSig _ _) hrU
                      have hSV := ihSub _ v (some ⟨C'.tsubst TSub.inrSub, eraseShape C'⟩) hvB' (.subst hSig _ _) hrV
                      refine finishLower_sound hSig exp_b hExpOnly ⟨hECeq, hTyEq', shapeOf_subst hSig _ _, ?_⟩ hFin
                      intro γ ρ hρ
                      have hSub := hρ.subValid
                      have hRelJ := lowerRes_ir_extRelSh hSJ hirJ hρ
                      rw [hSJ.sh_some] at hRelJ
                      have hRelF := ExtRelSh.conv (hFEq.sym.tsubst .nil hSub) (lowerRes_ir_extRelSh hSScr hirScr hρ)
                      rw [hSScr.sh_none hRty nofun, hShF] at hRelF
                      have hFJ := finTy_finCl hSig (hAwf.tsubst .nil hSub) hRelJ
                      simp only [OptIRExpr.eval, eval_finCase]
                      rcases fin_cases hSig hE (hFAB.tsubst .nil hSub) hFJ hRelF with ⟨hlt, a, heq, ha⟩ | ⟨hv, heq⟩
                      · rw [ite_eq_left hlt]
                        have hR := lowerRes_ir_extRelSh hSU hirU (γ := TSub.cons a γ) (ρ := (irScr.eval ρ, ρ)) ⟨ha, hρ⟩
                        rw [hSU.sh_some] at hR
                        exact extRelSh_sumRec_inl hSig hAwf hBwf hCC'_AB huA hvB hScrS hSub heq hR
                      · rw [ite_eq_right (by rw [hv]; exact Nat.lt_irrefl _)]
                        have hR := lowerRes_ir_extRelSh hSV hirV (γ := TSub.cons .tt γ) (ρ := ((), ρ))
                          ⟨⟨.tt .nil, .refl (.unit .nil), .refl (.tt .nil)⟩, hρ⟩
                        rw [hSV.sh_some] at hR
                        exact extRelSh_sumRec_inr hSig hAwf hBwf hCC'_AB huA hvB hScrS hSub heq hR
                  · cases h2
                  · cases h2
              | sum A B =>
                  rw [hRty] at h2
                  have hSumEq : TyEq S [] Γ (.sum A B) (.sum A0 B0) := by
                    rw [← hRty]; exact hSScr.2.1
                  obtain ⟨hAA0, hBB0⟩ := hSumEq.sum_inj hSig
                  have hAwf : TyWf S [] Γ A := (hAA0.tyWfs hSig).1
                  have hBwf : TyWf S [] Γ B := (hBB0.tyWfs hSig).1
                  have hCwf_S : TyWf S [] (.snoc Γ (.sum A B)) C := hCwf.ctxConv1 (.sum hAwf hBwf) hSumEq
                  have hScrS : HasType S [] Γ scr (.sum A B) := .conv hScrTy hSumEq.sym
                  dsimp only at h2
                  rcases hNormC : extNormTy fin normFuel S (.snoc Γ (.sum A B)) C with _ | C'
                  · rw [hNormC] at h2; cases h2
                  rw [hNormC] at h2; dsimp only at h2
                  obtain ⟨hCC'_AB, hC'wf⟩ := extNormTy_sound hSig hNormC hCwf_S
                  have hTyEq' : TyEq S [] Γ (C'.tsubst1 scr) T_b :=
                    (hCC'_AB.sym.tsubst1 ht_b.ctxWf hScrS).trans hTyEq
                  obtain ⟨eC, hEC, h2⟩ := except_ok_bind h2
                  have hECeq := eraseCoreTy_ok_eq hEC
                  rcases eC with _ | T
                  · cases h2
                  have huA : HasType S [] (.snoc Γ A) u (C.tsubst TSub.inlSub) :=
                    huTy.ctxConv1 hAwf hAA0
                  have hvB : HasType S [] (.snoc Γ B) v (C.tsubst TSub.inrSub) :=
                    hvTy.ctxConv1 hBwf hBB0
                  have huA' : HasType S [] (.snoc Γ A) u (C'.tsubst TSub.inlSub) :=
                    .conv huA (hCC'_AB.tsubst (.snoc hAwf.ctxWf hAwf) (subValid_inlSub hAwf hBwf))
                  have hvB' : HasType S [] (.snoc Γ B) v (C'.tsubst TSub.inrSub) :=
                    .conv hvB (hCC'_AB.tsubst (.snoc hBwf.ctxWf hBwf) (subValid_inrSub hAwf hBwf))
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
                      refine finishLower_sound hSig exp_b hExpOnly
                        ⟨hECeq, hTyEq', shapeOf_subst hSig _ _, ?_⟩ hFin
                      intro γ ρ hρ
                      have hSub := hρ.subValid
                      have hRelScr0 := lowerRes_ir_extRelSh hSScr hirScr hρ
                      rw [hSScr.sh_none hRty nofun] at hRelScr0
                      have hRelScr := ExtRelSh.conv (hSumEq.sym.tsubst .nil hSub) hRelScr0
                      simp only [OptIRExpr.eval, IRExpr.eval]
                      cases hVal : irScr.eval ρ with
                      | inl w =>
                          rw [hVal] at hRelScr
                          obtain ⟨a, heq, ha⟩ := ExtRelSh.elim_sum hSig hRelScr
                          cases eA with
                          | some T' =>
                              simp only [lowerSumBranch, Option.getD_some] at hirU w ⊢
                              obtain ⟨rU, hrU, hEx⟩ := except_ok_bind hirU
                              have hSU := ihSub (.keep hEAeq.symm ec) u
                                (some ⟨C'.tsubst TSub.inlSub, eraseShape C'⟩) huA' (.subst hSig _ _) hrU
                              rw [show (eraseShape A).toIR = some T' from hEAeq.symm] at ha
                              have hR := lowerRes_ir_extRelSh hSU hEx (γ := TSub.cons a γ) (ρ := (w, ρ)) ⟨ha.2, hρ⟩
                              rw [hSU.sh_some] at hR
                              exact extRelSh_sumRec_inl hSig hAwf hBwf hCC'_AB huA hvB hScrS hSub heq hR
                          | none =>
                              simp only [lowerSumBranch, Option.getD_none] at hirU w ⊢
                              obtain ⟨rU, hrU, h5⟩ := except_ok_bind hirU
                              obtain ⟨ir0, hEx, h6⟩ := except_ok_bind h5
                              injection h6 with hUeq; subst hUeq
                              have hSU := ihSub (.drop hEAeq.symm ec) u
                                (some ⟨C'.tsubst TSub.inlSub, eraseShape C'⟩) huA' (.subst hSig _ _) hrU
                              rw [show (eraseShape A).toIR = none from hEAeq.symm] at ha
                              have hR := lowerRes_ir_extRelSh hSU hEx (γ := TSub.cons a γ) (ρ := ρ) ⟨ha.2, hρ⟩
                              rw [hSU.sh_some] at hR
                              rw [IRExpr.eval_weaken1]
                              exact extRelSh_sumRec_inl hSig hAwf hBwf hCC'_AB huA hvB hScrS hSub heq hR
                      | inr w =>
                          rw [hVal] at hRelScr
                          obtain ⟨a, heq, ha⟩ := ExtRelSh.elim_sum hSig hRelScr
                          cases eB with
                          | some T' =>
                              simp only [lowerSumBranch, Option.getD_some] at hirV w ⊢
                              obtain ⟨rV, hrV, hEx⟩ := except_ok_bind hirV
                              have hSV := ihSub (.keep hEBeq.symm ec) v
                                (some ⟨C'.tsubst TSub.inrSub, eraseShape C'⟩) hvB' (.subst hSig _ _) hrV
                              rw [show (eraseShape B).toIR = some T' from hEBeq.symm] at ha
                              have hR := lowerRes_ir_extRelSh hSV hEx (γ := TSub.cons a γ) (ρ := (w, ρ)) ⟨ha.2, hρ⟩
                              rw [hSV.sh_some] at hR
                              exact extRelSh_sumRec_inr hSig hAwf hBwf hCC'_AB huA hvB hScrS hSub heq hR
                          | none =>
                              simp only [lowerSumBranch, Option.getD_none] at hirV w ⊢
                              obtain ⟨rV, hrV, h5⟩ := except_ok_bind hirV
                              obtain ⟨ir0, hEx, h6⟩ := except_ok_bind h5
                              injection h6 with hVeq; subst hVeq
                              have hSV := ihSub (.drop hEBeq.symm ec) v
                                (some ⟨C'.tsubst TSub.inrSub, eraseShape C'⟩) hvB' (.subst hSig _ _) hrV
                              rw [show (eraseShape B).toIR = none from hEBeq.symm] at ha
                              have hR := lowerRes_ir_extRelSh hSV hEx (γ := TSub.cons a γ) (ρ := ρ) ⟨ha.2, hρ⟩
                              rw [hSV.sh_some] at hR
                              rw [IRExpr.eval_weaken1]
                              exact extRelSh_sumRec_inr hSig hAwf hBwf hCC'_AB huA hvB hScrS hSub heq hR
  | .lam A body =>
      simp only [lowerTmWith.lowerBody] at hB
      obtain ⟨B0, hAwf, hBodyTy0, hPiEq⟩ := ht_b.inv_lam hSig
      have hDom : TyEq S [] Γ A (lamDomain exp_b A) := by
        unfold lamDomain
        split
        · next A1 B1 =>
            have hTE := hExpOnly _ rfl; subst T_b
            exact (hPiEq.pi_inj hSig).1
        · exact .refl hAwf
      cases hNormA : extNormTy fin normFuel S Γ (lamDomain exp_b A) with
      | none => rw [hNormA] at hB; cases hB
      | some A' =>
          rw [hNormA] at hB; dsimp only at hB
          obtain ⟨hAA1, hA'wf⟩ := extNormTy_sound hSig hNormA (hDom.tyWfs hSig).2
          have hAA' := hDom.trans hAA1
          have hBodyTyA' : HasType S [] (.snoc Γ A') body B0 := hBodyTy0.ctxConv1 hA'wf hAA'.sym
          have hPiEq' : TyEq S [] Γ (.pi A' B0) T_b :=
            (TyEq.pi hA'wf hAA'.sym (.refl (hBodyTyA'.tyWf hSig))).trans hPiEq
          split at hB
          · cases hB
          split at hB
          · cases hB
          · next tA hA =>
              have hEAeq := eraseCoreTy_ok_eq hA
              cases exp_b with
              | some E =>
                  have hTE := hExpOnly E rfl; subst T_b
                  cases E with
                  | binder bk A0 B0' =>
                    cases bk with
                    | sigma => cases hB
                    | pi =>
                      obtain ⟨hA'A0, hB0B0'⟩ := hPiEq'.pi_inj hSig
                      have hBodyB' : HasType S [] (.snoc Γ A') body B0' := .conv hBodyTyA' hB0B0'
                      have hBodyB'_A : HasType S [] (.snoc Γ A) body B0' := hBodyB'.ctxConv1 hAwf hAA'
                      obtain ⟨rB, hrB, hFin⟩ := except_ok_bind hB
                      have hSB := ihSub (.keep hEAeq.symm ec) body (some (.of B0'))
                        hBodyB' (.of hSig) hrB
                      have hRBty : rB.ty = B0' := hSB.ty_some
                      have hRBsh : rB.sh = eraseShape B0' := hSB.sh_some
                      cases rB with
                      | mk rty rsh rir rex =>
                          simp only at hRBty hRBsh; subst hRBty hRBsh
                          cases rex with
                          | erased =>
                              have hErB : eraseTyOpt rty = none := hSB.1.symm
                              have hPiSh : eraseShape (.pi A' rty) = .erased := eraseShape_pi_n hErB
                              refine finishLower_sound hSig (some (.pi A0 rty)) hExpOnly ?_ hFin
                              refine ⟨by simp [hPiSh, EShape.toIR],
                                .pi hA'wf hA'A0 (.refl (hBodyB'.tyWf hSig)), shapeOf_self hSig, ?_⟩
                              intro γ ρ hρ
                              rw [hPiSh]
                              have hLamTy : HasType S [] Γ (.lam A body) (.pi A' rty) :=
                                .conv (.lam hAwf hBodyB'_A) (.pi hAwf hAA' (.refl (hBodyB'_A.tyWf hSig)))
                              exact hLamTy.tsubst .nil hρ.subValid
                          | kept eB =>
                              rename_i tB
                              have hErB : eraseTyOpt rty = some tB := hSB.1.symm
                              have hPiSh : eraseShape (.pi A' rty) = .piKeep (eraseShape A') (eraseShape rty) :=
                                eraseShape_pi_ss hEAeq.symm hErB
                              change finishLower fin normFuel S Γ (some (.pi A0 rty)) ⟨.pi A' rty, _, some (.arr tA tB), .kept (.lam eB)⟩ = .ok res at hFin
                              refine finishLower_sound hSig (some (.pi A0 rty)) hExpOnly ?_ hFin
                              refine ⟨by simp only [hPiSh, EShape.toIR]; rw [show (eraseShape A').toIR = some tA from hEAeq.symm, show (eraseShape rty).toIR = some tB from hErB],
                                .pi hA'wf hA'A0 (.refl (hBodyB'.tyWf hSig)), shapeOf_self hSig, ?_⟩
                              intro γ ρ hρ
                              have hLamTy0 : HasType S [] Γ (.lam A body) (.pi A' rty) :=
                                .conv (.lam hAwf hBodyB'_A) (.pi hAwf hAA' (.refl (hBodyB'_A.tyWf hSig)))
                              have hLamTy := hLamTy0.tsubst .nil hρ.subValid
                              rw [hPiSh]
                              refine ⟨hLamTy, A'.tsubst γ, rty.tsubst (TSub.lift γ),
                                .refl (hLamTy.tyWf hSig), fun u x hux => ?_⟩
                              have hSubA : SubExtRel S (.keep hEAeq.symm ec) (TSub.cons u γ) (x, ρ) := by
                                refine ⟨?_, ?_⟩
                                · simp only [TSub.cons, Fin.cases_zero, tsub_cons_tail]; exact hux
                                · rw [tsub_cons_tail]; exact hρ
                              have hBRel := hSB.2.2.2 (TSub.cons u γ) (x, ρ) hSubA
                              rw [ty_tsubst_cons, tm_tsubst_cons] at hBRel
                              have hAppTy : HasType S [] .nil (.app ((Tm.lam A body).tsubst γ) u)
                                  ((rty.tsubst (TSub.lift γ)).tsubst1 u) := .app hLamTy hux.hasType
                              have hAγ := hAwf.tsubst .nil hρ.subValid
                              have hBodyγ := hBodyB'_A.tsubst (.snoc .nil hAγ) (hρ.subValid.lift .nil A hAγ)
                              have huA := HasType.conv hux.hasType (hAA'.sym.tsubst .nil hρ.subValid)
                              have hBeta := TmEq.pi_beta hAγ hBodyγ huA
                              exact ExtRelSh.expand hSig hAppTy hBeta hBRel
                  | leaf _ | unOp _ _ | sum _ _ | pathP _ _ _ | el _ | glue _ _ _ _ | id _ _ _ | quot _ _ | pushout _ _ _ _ _ => cases hB
              | none =>
                  obtain ⟨rB0, hrB0, h0⟩ := except_ok_bind hB
                  obtain ⟨rB, hrB, h1⟩ := except_ok_bind h0
                  have hSB := LowerRes.settle_sound hSig (ihSub (.keep hEAeq.symm ec) body none hBodyTyA'
                    .none hrB0).raw_none hrB
                  have hTyB := hSB.ty_some
                  have hShB := hSB.sh_some
                  rw [← hTyB] at hShB
                  cases rB with
                  | mk rty rsh rir rex =>
                      obtain rfl : rsh = eraseShape rty := hShB
                      cases rex with
                      | erased =>
                          injection h1 with hr; subst hr
                          have hErB : eraseTyOpt rty = none := hSB.1.symm
                          have hPiSh : eraseShape (.pi A' rty) = .erased := eraseShape_pi_n hErB
                          have hBodyR : HasType S [] (.snoc Γ A') body rty := .conv hBodyTyA' hSB.2.1.sym
                          have hBodyR_A : HasType S [] (.snoc Γ A) body rty := hBodyR.ctxConv1 hAwf hAA'
                          refine ⟨by simp [hPiSh, EShape.toIR],
                            (TyEq.pi hA'wf (.refl hA'wf) hSB.2.1).trans hPiEq', .own hSig, ?_⟩
                          intro γ ρ hρ
                          rw [hPiSh]
                          have hLamTy : HasType S [] Γ (.lam A body) (.pi A' rty) :=
                            .conv (.lam hAwf hBodyR_A) (.pi hAwf hAA' (.refl (hBodyR_A.tyWf hSig)))
                          exact hLamTy.tsubst .nil hρ.subValid
                      | kept eB =>
                          rename_i tB
                          injection h1 with hr; subst hr
                          have hErB : eraseTyOpt rty = some tB := hSB.1.symm
                          have hPiSh : eraseShape (.pi A' rty) = .piKeep (eraseShape A') (eraseShape rty) :=
                            eraseShape_pi_ss hEAeq.symm hErB
                          have hBodyR : HasType S [] (.snoc Γ A') body rty := .conv hBodyTyA' hSB.2.1.sym
                          have hBodyR_A : HasType S [] (.snoc Γ A) body rty := hBodyR.ctxConv1 hAwf hAA'
                          refine ⟨by simp only [hPiSh, EShape.toIR]; rw [show (eraseShape A').toIR = some tA from hEAeq.symm, show (eraseShape rty).toIR = some tB from hErB],
                            (TyEq.pi hA'wf (.refl hA'wf) hSB.2.1).trans hPiEq', .own hSig, ?_⟩
                          intro γ ρ hρ
                          have hLamTy0 : HasType S [] Γ (.lam A body) (.pi A' rty) :=
                            .conv (.lam hAwf hBodyR_A) (.pi hAwf hAA' (.refl (hBodyR_A.tyWf hSig)))
                          have hLamTy := hLamTy0.tsubst .nil hρ.subValid
                          rw [hPiSh]
                          refine ⟨hLamTy, A'.tsubst γ, rty.tsubst (TSub.lift γ),
                            .refl (hLamTy.tyWf hSig), fun u x hux => ?_⟩
                          have hSubA : SubExtRel S (.keep hEAeq.symm ec) (TSub.cons u γ) (x, ρ) := by
                            refine ⟨?_, ?_⟩
                            · simp only [TSub.cons, Fin.cases_zero, tsub_cons_tail]; exact hux
                            · rw [tsub_cons_tail]; exact hρ
                          have hBRel := hSB.2.2.2 (TSub.cons u γ) (x, ρ) hSubA
                          rw [ty_tsubst_cons, tm_tsubst_cons] at hBRel
                          have hAppTy : HasType S [] .nil (.app ((Tm.lam A body).tsubst γ) u)
                              ((rty.tsubst (TSub.lift γ)).tsubst1 u) := .app hLamTy hux.hasType
                          have hAγ := hAwf.tsubst .nil hρ.subValid
                          have hBodyγ := hBodyR_A.tsubst (.snoc .nil hAγ) (hρ.subValid.lift .nil A hAγ)
                          have huA := HasType.conv hux.hasType (hAA'.sym.tsubst .nil hρ.subValid)
                          have hBeta := TmEq.pi_beta hAγ hBodyγ huA
                          exact ExtRelSh.expand hSig hAppTy hBeta hBRel
          · next hA =>
              have hEAeq := eraseCoreTy_ok_eq hA
              cases exp_b with
              | some E =>
                  have hTE := hExpOnly E rfl; subst T_b
                  cases E with
                  | binder bk A0 B0' =>
                    cases bk with
                    | sigma => cases hB
                    | pi =>
                      obtain ⟨hA'A0, hB0B0'⟩ := hPiEq'.pi_inj hSig
                      have hBodyB' : HasType S [] (.snoc Γ A') body B0' := .conv hBodyTyA' hB0B0'
                      have hBodyB'_A : HasType S [] (.snoc Γ A) body B0' := hBodyB'.ctxConv1 hAwf hAA'
                      obtain ⟨rB, hrB, hFin⟩ := except_ok_bind hB
                      have hSB := ihSub (.drop hEAeq.symm ec) body (some (.of B0'))
                        hBodyB' (.of hSig) hrB
                      have hRBty : rB.ty = B0' := hSB.ty_some
                      have hRBsh : rB.sh = eraseShape B0' := hSB.sh_some
                      have hErB : eraseTyOpt B0' = rB.irTy := by rw [hSB.1, hRBsh]; rfl
                      have hLamSound : LowerRaw S ec (.lam A body) (.pi A0 B0')
                          { ty := .pi A' B0', irTy := rB.irTy, expr := rB.expr } := by
                        cases rB with
                        | mk rty rsh rir rex =>
                            simp only at hRBty hRBsh hErB ⊢
                            subst hRBty hRBsh
                            cases rex with
                            | erased =>
                                have hPiSh : eraseShape (.pi A' rty) = .erased := eraseShape_pi_n hErB
                                refine ⟨by simp [hPiSh, EShape.toIR],
                                  .pi hA'wf hA'A0 (.refl (hBodyB'.tyWf hSig)), shapeOf_self hSig, ?_⟩
                                intro γ ρ hρ
                                rw [hPiSh]
                                have hLamTy : HasType S [] Γ (.lam A body) (.pi A' rty) :=
                                  .conv (.lam hAwf hBodyB'_A) (.pi hAwf hAA' (.refl (hBodyB'_A.tyWf hSig)))
                                exact hLamTy.tsubst .nil hρ.subValid
                            | kept eB =>
                                rename_i tB
                                have hPiSh : eraseShape (.pi A' rty) = .piDrop (eraseShape rty) :=
                                  eraseShape_pi_ns hEAeq.symm hErB
                                refine ⟨by simp [eraseTyOpt, hPiSh, EShape.toIR, ← hErB],
                                  .pi hA'wf hA'A0 (.refl (hBodyB'.tyWf hSig)), shapeOf_self hSig, ?_⟩
                                intro γ ρ hρ
                                have hLamTy0 : HasType S [] Γ (.lam A body) (.pi A' rty) :=
                                  .conv (.lam hAwf hBodyB'_A) (.pi hAwf hAA' (.refl (hBodyB'_A.tyWf hSig)))
                                have hLamTy := hLamTy0.tsubst .nil hρ.subValid
                                rw [hPiSh]
                                refine ⟨hLamTy, A'.tsubst γ, rty.tsubst (TSub.lift γ),
                                  .refl (hLamTy.tyWf hSig), fun u hu => ?_⟩
                                have hSubA : SubExtRel S (.drop hEAeq.symm ec) (TSub.cons u γ) ρ := by
                                  refine ⟨?_, ?_⟩
                                  · simp only [TSub.cons, Fin.cases_zero, tsub_cons_tail]; exact hu
                                  · rw [tsub_cons_tail]; exact hρ
                                have hBRel := hSB.2.2.2 (TSub.cons u γ) ρ hSubA
                                rw [ty_tsubst_cons, tm_tsubst_cons] at hBRel
                                have hAppTy : HasType S [] .nil (.app ((Tm.lam A body).tsubst γ) u)
                                    ((rty.tsubst (TSub.lift γ)).tsubst1 u) := .app hLamTy hu
                                have hAγ := hAwf.tsubst .nil hρ.subValid
                                have hBodyγ := hBodyB'_A.tsubst (.snoc .nil hAγ) (hρ.subValid.lift .nil A hAγ)
                                have huA := HasType.conv hu (hAA'.sym.tsubst .nil hρ.subValid)
                                have hBeta := TmEq.pi_beta hAγ hBodyγ huA
                                exact ExtRelSh.expand hSig hAppTy hBeta hBRel
                      exact finishLower_sound hSig (some (.pi A0 B0')) hExpOnly hLamSound hFin
                  | leaf _ | unOp _ _ | sum _ _ | pathP _ _ _ | el _ | glue _ _ _ _ | id _ _ _ | quot _ _ | pushout _ _ _ _ _ => cases hB
              | none =>
                  obtain ⟨rB0, hrB0, h0⟩ := except_ok_bind hB
                  obtain ⟨rB, hrB, h1⟩ := except_ok_bind h0
                  injection h1 with hr; subst hr
                  have hSB := LowerRes.settle_sound hSig (ihSub (.drop hEAeq.symm ec) body none hBodyTyA'
                    .none hrB0).raw_none hrB
                  have hTyB := hSB.ty_some
                  have hShB := hSB.sh_some
                  rw [← hTyB] at hShB
                  have hErB : eraseTyOpt rB.ty = rB.irTy := by rw [hSB.1, hShB]; rfl
                  have hBodyR : HasType S [] (.snoc Γ A') body rB.ty := .conv hBodyTyA' hSB.2.1.sym
                  have hBodyR_A : HasType S [] (.snoc Γ A) body rB.ty := hBodyR.ctxConv1 hAwf hAA'
                  cases rB with
                  | mk rty rsh rir rex =>
                      obtain rfl : rsh = eraseShape rty := hShB
                      simp only at hErB hBodyR hBodyR_A ⊢
                      cases rex with
                      | erased =>
                          have hPiSh : eraseShape (.pi A' rty) = .erased := eraseShape_pi_n hErB
                          refine ⟨by simp [hPiSh, EShape.toIR],
                            (TyEq.pi hA'wf (.refl hA'wf) hSB.2.1).trans hPiEq', .own hSig, ?_⟩
                          intro γ ρ hρ
                          rw [hPiSh]
                          have hLamTy : HasType S [] Γ (.lam A body) (.pi A' rty) :=
                            .conv (.lam hAwf hBodyR_A) (.pi hAwf hAA' (.refl (hBodyR_A.tyWf hSig)))
                          exact hLamTy.tsubst .nil hρ.subValid
                      | kept eB =>
                          rename_i tB
                          have hPiSh : eraseShape (.pi A' rty) = .piDrop (eraseShape rty) :=
                            eraseShape_pi_ns hEAeq.symm hErB
                          refine ⟨by simp [eraseTyOpt, hPiSh, EShape.toIR, ← hErB],
                            (TyEq.pi hA'wf (.refl hA'wf) hSB.2.1).trans hPiEq', .own hSig, ?_⟩
                          intro γ ρ hρ
                          have hLamTy0 : HasType S [] Γ (.lam A body) (.pi A' rty) :=
                            .conv (.lam hAwf hBodyR_A) (.pi hAwf hAA' (.refl (hBodyR_A.tyWf hSig)))
                          have hLamTy := hLamTy0.tsubst .nil hρ.subValid
                          rw [hPiSh]
                          refine ⟨hLamTy, A'.tsubst γ, rty.tsubst (TSub.lift γ),
                            .refl (hLamTy.tyWf hSig), fun u hu => ?_⟩
                          have hSubA : SubExtRel S (.drop hEAeq.symm ec) (TSub.cons u γ) ρ := by
                            refine ⟨?_, ?_⟩
                            · simp only [TSub.cons, Fin.cases_zero, tsub_cons_tail]; exact hu
                            · rw [tsub_cons_tail]; exact hρ
                          have hBRel := hSB.2.2.2 (TSub.cons u γ) ρ hSubA
                          rw [ty_tsubst_cons, tm_tsubst_cons] at hBRel
                          have hAppTy : HasType S [] .nil (.app ((Tm.lam A body).tsubst γ) u)
                              ((rty.tsubst (TSub.lift γ)).tsubst1 u) := .app hLamTy hu
                          have hAγ := hAwf.tsubst .nil hρ.subValid
                          have hBodyγ := hBodyR_A.tsubst (.snoc .nil hAγ) (hρ.subValid.lift .nil A hAγ)
                          have huA := HasType.conv hu (hAA'.sym.tsubst .nil hρ.subValid)
                          have hBeta := TmEq.pi_beta hAγ hBodyγ huA
                          exact ExtRelSh.expand hSig hAppTy hBeta hBRel
  | .app f u =>
      simp only [lowerTmWith.lowerBody, Ty.tsubst1Fast_eq, Tm.tsubst1Fast_eq] at hB
      obtain ⟨A0, B0, hfTy, huTy, hTyEq⟩ := ht_b.inv_app hSig
      have hEval : ∀ {inFn : Bool} {err : ExtractErr},
          evaluateFn fin normFuel lowerNext S tr ec f u exp_b inFn err = .ok res →
          LowerSound S ec (.app f u) T_b (exp_b.map .of) res := by
        intro inFn err hG
        unfold evaluateFn at hG
        simp only [Tm.tsubst1Fast_eq] at hG
        split at hG
        · split at hG
          · cases hG
          · rename_i f' hwh
            split at hG
            · cases hG
            · split at hG
              · split at hG
                · cases hG
                · have hEq := tmEq_app_fun hSig ht_b (f' := f') fun hf => (extWhnfTm_sound hSig hf hwh).1
                  split at hG
                  · obtain ⟨_, hG⟩ := ExtractErr.retry_ok hG
                    exact hVia (hEq.trans (tmEq_app_lam hSig (hEq.hasTypes hSig).2)) hG
                  · obtain ⟨_, hG⟩ := ExtractErr.retry_ok hG
                    exact hVia hEq hG
              · obtain ⟨_, hG⟩ := ExtractErr.retry_ok hG
                exact hVia (tmEq_app_fun hSig ht_b fun hf =>
                  tmEq_withSpineTy hSig hf (extWhnfTm_sound hSig hf hwh).1) hG
        · cases hG
      have hAppGeneral :
          lowerApp fin normFuel lowerNext S tr ec f u exp_b = .ok res → LowerSound S ec (.app f u) T_b (exp_b.map .of) res := by
        intro hG
        unfold lowerApp at hG
        dsimp only at hG
        split at hG
        · exact hEval hG
        · rename_i rF hResF
          have hrF : lowerNext tr ec f none = .ok rF := by
            split at hResF
            · cases hResF
            · exact hResF
          have hSF := ihSub ec f none hfTy .none hrF
          split at hG
          · rename_i A B hRty
            simp only [Ty.tsubst1Fast_eq] at hG
            have hPiEq : TyEq S [] Γ (.pi A B) (.pi A0 B0) := by have h0 := hSF.2.1; rw [hRty] at h0; exact h0
            obtain ⟨hAA0, hBB0⟩ := hPiEq.pi_inj hSig
            have huA : HasType S [] Γ u A := .conv huTy hAA0.sym
            have hBsubEq : TyEq S [] Γ (B.tsubst1 u) T_b :=
              (hBB0.tsubst1 ht_b.ctxWf huA).trans hTyEq
            split at hG
            · exact hEval hG
            · exact hEval hG
            · have hRawF := hSF.raw_none
              have hShF : ShapeOf S Γ (.pi A B) rF.sh := by
                have h0 := hRawF.2.2.1; rw [hRty] at h0; exact h0 (hPiEq.tyWfs hSig).1
              have hfAB : HasType S [] Γ f (.pi A B) := .conv hfTy hPiEq.sym
              have hRelF : ∀ γ ρ, SubExtRel S ec γ ρ →
                  ExtRelSh S ((Ty.pi A B).tsubst γ) (f.tsubst γ) rF.sh rF.irTy (rF.expr.eval ρ) := by
                have h0 := hRawF.2.2.2; rw [hRty] at h0; exact h0
              have hIrF := hRawF.1
              split at hG
              · refine finishLower_sound hSig exp_b hExpOnly ⟨rfl, hBsubEq, fun _ => ShapeOf.erased, ?_⟩ hG
                intro γ ρ hρ
                exact (HasType.app hfAB huA).tsubst .nil hρ.subValid
              · rename_i s2 hShEq
                rw [hShEq] at hShF
                split at hG
                · exact hEval hG
                · rename_i hRes
                  cases hG
                  refine finishLower_sound hSig exp_b hExpOnly (res := ⟨B.tsubst1 u, s2, rF.irTy, rF.expr⟩)
                    ⟨hIrF.trans (by rw [hShEq]; rfl), hBsubEq, fun _ => hShF.app hSig (.inl rfl) huA, ?_⟩ hRes
                  intro γ ρ hρ
                  have h0 := hRelF γ ρ hρ
                  rw [hShEq] at h0
                  rw [ty_tsubst_tsubst1]
                  exact ExtRelSh.app_piDrop hSig h0 (huA.tsubst .nil hρ.subValid)
              · rename_i s1 s2 hShEq
                rw [hShEq] at hShF
                split at hG
                · rename_i T1 T2 hT1 hT2
                  obtain ⟨rU, hrU, hG⟩ := except_ok_bind hG
                  have hSU := ihSub ec u (some ⟨A, s1⟩) huA (fun _ h => by cases h; exact ⟨rfl, fun _ => hShF.dom hSig⟩) hrU
                  split at hG
                  · exact hEval hG
                  · rename_i hRes
                    cases hG
                    obtain ⟨irF, hirF, h5⟩ := except_ok_bind hRes
                    obtain ⟨irU, hirU, hFin⟩ := except_ok_bind h5
                    refine finishLower_sound hSig exp_b hExpOnly
                      ⟨hT2.symm, hBsubEq, fun _ => hShF.app hSig (.inr ⟨_, rfl⟩) huA, ?_⟩ hFin
                    intro γ ρ hρ
                    have hRelF0 := lowerRes_ir_extRelSh hSF hirF hρ
                    rw [hShEq] at hRelF0
                    have hRelF := ExtRelSh.conv (hPiEq.sym.tsubst .nil hρ.subValid) hRelF0
                    have hRelU := lowerRes_ir_extRelSh hSU hirU hρ
                    rw [hSU.sh_some] at hRelU
                    rw [ty_tsubst_tsubst1]
                    exact ExtRelSh.elim_piKeep hSig hRelF (u.tsubst γ) (irU.eval ρ) hRelU
                · exact hEval hG
              · exact hEval hG
          · exact hEval hG
      cases f with
      | lam A body =>
          dsimp only at hB
          obtain ⟨B1, hAwf, hBodyTy, hPiEq⟩ := hfTy.inv_lam hSig
          obtain ⟨hAA0, hB1B0⟩ := hPiEq.pi_inj hSig
          cases hNormA : extNormTy fin normFuel S Γ A with
          | none => rw [hNormA] at hB; cases hB
          | some A' =>
              rw [hNormA] at hB; dsimp only at hB
              obtain ⟨hAA', hA'wf⟩ := extNormTy_sound hSig hNormA hAwf
              split at hB
              · next tA hA =>
                  have hEAeq := eraseTermTy_ok_eq hA
                  have h2 := hB
                  have huA' : HasType S [] Γ u A' := .conv huTy (hAA0.sym.trans hAA')
                  let ecA : ECtx (n + 1) (.snoc Γ A') (tA :: irΓ) := .keep hEAeq.symm ec
                  have hBodyA' : HasType S [] (.snoc Γ A') body B1 := hBodyTy.ctxConv1 hA'wf hAA'.sym
                  generalize hrB : lowerNext tr ecA body none = rB at h2
                  cases rB with
                  | error err =>
                      dsimp only at h2
                      split at h2
                      · obtain ⟨_, h2⟩ := ExtractErr.retry_ok h2
                        exact hVia (tmEq_app_lam hSig ht_b) h2
                      · cases h2
                  | ok rB =>
                      have hSB := ihSub ecA body none hBodyA' .none hrB
                      cases rB with
                      | mk rBty rBsh rBir rBex =>
                          have hBsubEq : TyEq S [] Γ (rBty.tsubst1 u) T_b :=
                            ((hSB.2.1.trans (hB1B0.ctxConv1 hA'wf hAA'.sym)).tsubst1 ht_b.ctxWf huA').trans hTyEq
                          have hShB : ShapeOf S Γ (rBty.tsubst1 u) rBsh :=
                            (hSB.raw_none.2.2.1 (hSB.2.1.tyWfs hSig).1).single huA'
                          cases rBex with
                          | erased =>
                              obtain ⟨rU, hrU, h1⟩ := except_ok_bind h2
                              obtain ⟨irU, hirU, h2⟩ := except_ok_bind h1
                              have hSU := ihSub ec u (some (.of A')) huA' (.of hSig) hrU
                              refine finishLower_sound hSig exp_b hExpOnly ⟨hSB.1, hBsubEq, fun _ => hShB, ?_⟩ h2
                              intro γ ρ hρ
                              have hRelU := lowerRes_ir_extRelSh hSU hirU hρ
                              rw [hSU.sh_some] at hRelU
                              have hSubA : SubExtRel S ecA (TSub.cons (u.tsubst γ) γ) (irU.eval ρ, ρ) := by
                                refine ⟨?_, ?_⟩
                                · simp only [TSub.cons, Fin.cases_zero, tsub_cons_tail]; exact hRelU
                                · rw [tsub_cons_tail]; exact hρ
                              exact (hSB.2.2.2 _ _ hSubA).left_out
                                ((HasType.conv ht_b hBsubEq.sym).tsubst .nil hρ.subValid)
                          | kept eB =>
                              rename_i tB
                              obtain ⟨rU, hrU, h1⟩ := except_ok_bind h2
                              obtain ⟨irU, hirU, h2⟩ := except_ok_bind h1
                              have hSU := ihSub ec u (some (.of A')) huA' (.of hSig) hrU
                              refine finishLower_sound hSig exp_b hExpOnly
                                ⟨hSB.1, hBsubEq, fun _ => hShB, ?_⟩ h2
                              intro γ ρ hρ
                              have hRelU := lowerRes_ir_extRelSh hSU hirU hρ
                              rw [hSU.sh_some] at hRelU
                              have hSubA : SubExtRel S ecA (TSub.cons (u.tsubst γ) γ) (irU.eval ρ, ρ) := by
                                refine ⟨?_, ?_⟩
                                · simp only [TSub.cons, Fin.cases_zero, tsub_cons_tail]; exact hRelU
                                · rw [tsub_cons_tail]; exact hρ
                              have hRelB := hSB.2.2.2 (TSub.cons (u.tsubst γ) γ) (irU.eval ρ, ρ) hSubA
                              rw [ty_tsubst_cons, tm_tsubst_cons] at hRelB
                              have hOrigTy : HasType S [] .nil ((Tm.app (.lam A body) u).tsubst γ)
                                  ((rBty.tsubst1 u).tsubst γ) :=
                                (HasType.conv ht_b hBsubEq.sym).tsubst .nil hρ.subValid
                              rw [ty_tsubst_tsubst1] at hOrigTy ⊢
                              exact ExtRelSh.expand hSig hOrigTy (tmEq_app_lam hSig hOrigTy) hRelB
              · exact hVia (tmEq_app_lam hSig ht_b) hB
      | _ => exact hAppGeneral hB
  | .pair u v =>
      cases exp_b with
      | none => simp [lowerTmWith.lowerBody] at hB
      | some E =>
          have hTE := hExpOnly E rfl; subst T_b
          cases E with
          | binder bk A B =>
            cases bk with
            | pi => simp [lowerTmWith.lowerBody] at hB
            | sigma =>
              simp only [lowerTmWith.lowerBody, Ty.tsubst1Fast_eq] at hB
              obtain ⟨eA, hEA, h1⟩ := except_ok_bind hB
              obtain ⟨eB, hEB, h2⟩ := except_ok_bind h1
              have hEAeq := eraseCoreTy_ok_eq hEA
              have hEBeq := eraseCoreTy_ok_eq hEB
              obtain ⟨A0, B0, hA0, hB0, hu0, hv0, hSigEq⟩ := ht_b.inv_pair hSig
              obtain ⟨hA0A, hB0B⟩ := hSigEq.sigma_inj hSig
              have huA : HasType S [] Γ u A := .conv hu0 hA0A
              have hvB : HasType S [] Γ v (B.tsubst1 u) :=
                .conv hv0 (hB0B.tsubst1 ht_b.ctxWf hu0)
              cases eA with
              | none =>
                  cases eB with
                  | none =>
                      injection h2 with hr; subst hr
                      have hSigSh : eraseShape (.sigma A B) = .erased :=
                        eraseShape_sigma_nn hEAeq.symm hEBeq.symm
                      refine ⟨by simp [hSigSh, EShape.toIR],
                        .refl (ht_b.tyWf hSig), ⟨rfl, rfl⟩, ?_⟩
                      intro γ ρ hρ; rw [hSigSh]; exact ht_b.tsubst .nil hρ.subValid
                  | some tB =>
                      obtain ⟨rV, hrV, h3⟩ := except_ok_bind h2
                      obtain ⟨irV, hirV, h4⟩ := except_ok_bind h3
                      injection h4 with hr; subst hr
                      have hSV := ihSub ec v (some ⟨B.tsubst1 u, eraseShape B⟩) hvB
                        (.subst hSig _ _) hrV
                      have hSigSh : eraseShape (.sigma A B) = .sigR (eraseShape B) :=
                        eraseShape_sigma_ns hEAeq.symm hEBeq.symm
                      refine ⟨by simp only [hSigSh, EShape.toIR]; exact hEBeq,
                        .refl (ht_b.tyWf hSig), ⟨rfl, rfl⟩, ?_⟩
                      intro γ ρ hρ
                      have hPairTy := ht_b.tsubst .nil hρ.subValid
                      have hRelV := lowerRes_ir_extRelSh hSV hirV hρ
                      rw [hSV.sh_some, ty_tsubst_tsubst1] at hRelV
                      rw [hSigSh]
                      refine ⟨hPairTy, A.tsubst γ, B.tsubst (TSub.lift γ), .refl (hPairTy.tyWf hSig), ?_⟩
                      have hAwf : TyWf S [] .nil (A.tsubst γ) := (tyWf_inv_sigma (hPairTy.tyWf hSig)).1
                      have hBwf : TyWf S [] (.snoc .nil (A.tsubst γ)) (B.tsubst (TSub.lift γ)) :=
                        (tyWf_inv_sigma (hPairTy.tyWf hSig)).2
                      have huγ := huA.tsubst .nil hρ.subValid
                      have hvγ := hvB.tsubst .nil hρ.subValid
                      rw [ty_tsubst_tsubst1] at hvγ
                      have hfstEq := TmEq.sigma_fst_beta hAwf hBwf huγ hvγ
                      have hTyConv := (TyEq.tsubst1_cong .nil hBwf (.fst hPairTy) hfstEq).sym
                      have hsndBeta := (TmEq.sigma_snd_beta hAwf hBwf huγ hvγ).conv hTyConv
                      have hRelV' := ExtRelSh.conv hTyConv hRelV
                      exact ExtRelSh.expand hSig (.snd hPairTy) hsndBeta hRelV'
              | some tA =>
                  cases eB with
                  | none =>
                      obtain ⟨rU, hrU, h3⟩ := except_ok_bind h2
                      obtain ⟨irU, hirU, h4⟩ := except_ok_bind h3
                      injection h4 with hr; subst hr
                      have hSU := ihSub ec u (some (.of A)) huA
                        (.of hSig) hrU
                      have hSigSh : eraseShape (.sigma A B) = .sigL (eraseShape A) :=
                        eraseShape_sigma_sn hEAeq.symm hEBeq.symm
                      refine ⟨by simp only [hSigSh, EShape.toIR]; exact hEAeq,
                        .refl (ht_b.tyWf hSig), ⟨rfl, rfl⟩, ?_⟩
                      intro γ ρ hρ
                      have hPairTy := ht_b.tsubst .nil hρ.subValid
                      have hRelU := lowerRes_ir_extRelSh hSU hirU hρ
                      rw [hSU.sh_some] at hRelU
                      rw [hSigSh]
                      refine ⟨hPairTy, A.tsubst γ, B.tsubst (TSub.lift γ), .refl (hPairTy.tyWf hSig), ?_⟩
                      have hAwf : TyWf S [] .nil (A.tsubst γ) := (tyWf_inv_sigma (hPairTy.tyWf hSig)).1
                      have hBwf : TyWf S [] (.snoc .nil (A.tsubst γ)) (B.tsubst (TSub.lift γ)) :=
                        (tyWf_inv_sigma (hPairTy.tyWf hSig)).2
                      have huγ := huA.tsubst .nil hρ.subValid
                      have hvγ := hvB.tsubst .nil hρ.subValid
                      rw [ty_tsubst_tsubst1] at hvγ
                      have hfstBeta := TmEq.sigma_fst_beta hAwf hBwf huγ hvγ
                      exact ExtRelSh.expand hSig (.fst hPairTy) hfstBeta hRelU
                  | some tB =>
                      obtain ⟨rU, hrU, h3⟩ := except_ok_bind h2
                      obtain ⟨irU, hirU, h4⟩ := except_ok_bind h3
                      obtain ⟨rV, hrV, h5⟩ := except_ok_bind h4
                      obtain ⟨irV, hirV, h6⟩ := except_ok_bind h5
                      injection h6 with hr; subst hr
                      have hSU := ihSub ec u (some (.of A)) huA
                        (.of hSig) hrU
                      have hSV := ihSub ec v (some ⟨B.tsubst1 u, eraseShape B⟩) hvB
                        (.subst hSig _ _) hrV
                      have hSigSh : eraseShape (.sigma A B) = .sigB (eraseShape A) (eraseShape B) :=
                        eraseShape_sigma_ss hEAeq.symm hEBeq.symm
                      refine ⟨by simp only [hSigSh, EShape.toIR]; rw [show (eraseShape A).toIR = some tA from hEAeq.symm, show (eraseShape B).toIR = some tB from hEBeq.symm],
                        .refl (ht_b.tyWf hSig), ⟨rfl, rfl⟩, ?_⟩
                      intro γ ρ hρ
                      have hPairTy := ht_b.tsubst .nil hρ.subValid
                      have hRelU := lowerRes_ir_extRelSh hSU hirU hρ
                      rw [hSU.sh_some] at hRelU
                      have hRelV := lowerRes_ir_extRelSh hSV hirV hρ
                      rw [hSV.sh_some, ty_tsubst_tsubst1] at hRelV
                      rw [hSigSh]
                      exact ⟨hPairTy, A.tsubst γ, B.tsubst (TSub.lift γ), .refl (hPairTy.tyWf hSig),
                        u.tsubst γ, v.tsubst γ, .refl hPairTy, hRelU, hRelV⟩
          | leaf _ | unOp _ _ | sum _ _ | pathP _ _ _ | el _ | glue _ _ _ _ | id _ _ _ | quot _ _ | pushout _ _ _ _ _ =>
              simp [lowerTmWith.lowerBody] at hB
  | .fst p =>
      simp only [lowerTmWith.lowerBody] at hB
      obtain ⟨A0, B0, hpTy, hTyEq⟩ := ht_b.inv_fst hSig
      cases hwh : extWhnfTm normFuel S Γ p with
      | none => rw [hwh] at hB; cases hB
      | some p' =>
          rw [hwh] at hB
          have hpEq : ∀ {A}, HasType S [] Γ p A → TmEq S [] Γ p p' A := fun hp =>
            (extWhnfTm_sound hSig hp hwh).1
          have hFstGeneral :
              (match lowerNext tr ec p none with
               | .ok rP =>
                   match rP.ty with
                   | .sigma A B => do
                       let eA ← eraseCoreTy fin A
                       let eB ← eraseCoreTy fin B
                       match eA, eB with
                       | none, _ => finishLower fin normFuel S Γ exp_b { ty := A, irTy := none, expr := .erased }
                       | some tA, none => do
                           let irP ← expectIR tA rP
                           finishLower fin normFuel S Γ exp_b { ty := A, irTy := some tA, expr := .kept irP }
                       | some tA, some tB => do
                           let irP ← expectIR (.pair tA tB) rP
                           finishLower fin normFuel S Γ exp_b { ty := A, irTy := some tA, expr := .kept (.fst irP) }
                   | _ => .error .expectedSigma
               | .error err =>
                   if err.isLive && p' ≠ p then err.retry tr fun tr => lowerNext tr ec (.fst p') (exp_b.map .of)
                   else .error err) = .ok res →
              LowerSound S ec (.fst p) T_b (exp_b.map .of) res := by
            intro hG
            cases hrP : lowerNext tr ec p none with
            | error err =>
                rw [hrP] at hG
                dsimp only at hG
                split at hG
                · obtain ⟨_, hG⟩ := ExtractErr.retry_ok hG
                  exact hVia (tmEq_fst hSig ht_b hpEq) hG
                · cases hG
            | ok rP =>
                rw [hrP] at hG; dsimp only at hG
                have hSP := ihSub ec p none hpTy .none hrP
                cases hRty : rP.ty with
                | leaf _ | unOp _ _ | sum _ _ | pathP _ _ _ | el _ | glue _ _ _ _ | id _ _ _ | quot _ _ | pushout _ _ _ _ _ =>
                    rw [hRty] at hG; cases hG
                | binder bk A B =>
                  cases bk with
                  | pi => rw [hRty] at hG; cases hG
                  | sigma =>
                    rw [hRty] at hG
                    have hSigEq : TyEq S [] Γ (.sigma A B) (.sigma A0 B0) := by have h0 := hSP.2.1; rw [hRty] at h0; exact h0
                    obtain ⟨hAA0, _⟩ := hSigEq.sigma_inj hSig
                    have hAT : TyEq S [] Γ A T_b := hAA0.trans hTyEq
                    obtain ⟨eA, hEA, h2⟩ := except_ok_bind hG
                    obtain ⟨eB, hEB, h3⟩ := except_ok_bind h2
                    have hEAeq := eraseCoreTy_ok_eq hEA
                    have hEBeq := eraseCoreTy_ok_eq hEB
                    cases eA with
                    | none =>
                        refine finishLower_sound hSig exp_b hExpOnly ⟨hEAeq, hAT, shapeOf_self hSig, ?_⟩ h3
                        intro γ ρ hρ
                        have hpAB : HasType S [] Γ p (.sigma A B) := .conv hpTy hSigEq.sym
                        exact extRelSh_erased hEAeq.symm ((HasType.fst hpAB).tsubst .nil hρ.subValid)
                    | some tA =>
                        cases eB with
                        | none =>
                            obtain ⟨irP, hirP, hFin⟩ := except_ok_bind h3
                            refine finishLower_sound hSig exp_b hExpOnly ⟨hEAeq, hAT, shapeOf_self hSig, ?_⟩ hFin
                            intro γ ρ hρ
                            have hRelP0 := lowerRes_ir_extRelSh hSP hirP hρ
                            rw [hSP.sh_none hRty nofun, eraseShape_sigma_sn hEAeq.symm hEBeq.symm] at hRelP0
                            have hRelP := ExtRelSh.conv (hSigEq.sym.tsubst .nil hρ.subValid) hRelP0
                            exact ExtRelSh.elim_sigL hSig hRelP
                        | some tB =>
                            obtain ⟨irP, hirP, hFin⟩ := except_ok_bind h3
                            refine finishLower_sound hSig exp_b hExpOnly ⟨hEAeq, hAT, shapeOf_self hSig, ?_⟩ hFin
                            intro γ ρ hρ
                            have hRelP0 := lowerRes_ir_extRelSh hSP hirP hρ
                            rw [hSP.sh_none hRty nofun, eraseShape_sigma_ss hEAeq.symm hEBeq.symm] at hRelP0
                            have hRelP := ExtRelSh.conv (hSigEq.sym.tsubst .nil hρ.subValid) hRelP0
                            have hPγ := hRelP.hasType
                            obtain ⟨t1, t2, heq, h1r, h2r⟩ := ExtRelSh.elim_sigB hSig hRelP
                            have hAwf := (tyWf_inv_sigma (hPγ.tyWf hSig)).1
                            have hBwf := (tyWf_inv_sigma (hPγ.tyWf hSig)).2
                            have hFstEq : TmEq S [] .nil (.fst (p.tsubst γ)) t1 (A.tsubst γ) :=
                              (TmEq.fst_cong heq).trans (TmEq.sigma_fst_beta hAwf hBwf h1r.hasType h2r.hasType)
                            exact ExtRelSh.expand hSig (.fst hPγ) hFstEq h1r
          cases p' with
          | binOp op a b =>
              cases op with
              | pair =>
                  have hPart : ∀ {tr : Trail}, lowerNext tr ec (partAt fin normFuel S Γ (callTy fin normFuel S Γ (.fst p)) a exp_b) (exp_b.map .of) = .ok res →
                      LowerSound S ec (.fst p) T_b (exp_b.map .of) res := fun {_} hG => by
                    have h1 := tmEq_fst hSig ht_b hpEq
                    have h2 := h1.trans (tmEq_fst_pair hSig (h1.hasTypes hSig).2)
                    exact hVia (h2.trans (tmEq_partAt hSig exp_b (h2.hasTypes hSig).2
                      fun C hC => callTy_sound hSig _ ht_b hC)) hG
                  dsimp only at hB
                  split at hB
                  · exact hPart hB
                  · next t hs =>
                      split at hB
                      · next r hr => exact hVia (partOfCall_fst hSig ht_b hs) (hr.trans hB)
                      · split at hB
                        · cases hB
                        · obtain ⟨_, hB⟩ := ExtractErr.retry_ok hB; exact hPart hB
                  · cases hrP : lowerNext tr ec p none with
                    | ok rP => exact hFstGeneral (by rw [hrP] at hB ⊢; exact hB)
                    | error _ => rw [hrP] at hB; obtain ⟨_, hB⟩ := ExtractErr.retry_ok hB; exact hPart hB
              | _ => exact hFstGeneral hB
          | _ => exact hFstGeneral hB
  | .snd p =>
      simp only [lowerTmWith.lowerBody, Ty.tsubst1Fast_eq] at hB
      obtain ⟨A0, B0, hpTy, hTyEq⟩ := ht_b.inv_snd hSig
      cases hwh : extWhnfTm normFuel S Γ p with
      | none => rw [hwh] at hB; cases hB
      | some p' =>
          rw [hwh] at hB
          have hpEq : ∀ {A}, HasType S [] Γ p A → TmEq S [] Γ p p' A := fun hp =>
            (extWhnfTm_sound hSig hp hwh).1
          have hSndGeneral :
              (match lowerNext tr ec p none with
               | .ok rP =>
                   match rP.ty with
                   | .sigma A B => do
                       let eA ← eraseCoreTy fin A
                       let eB ← eraseCoreTy fin B
                       match eA, eB with
                       | _, none => finishLower fin normFuel S Γ exp_b { ty := B.tsubst1 (.fst p), sh := eraseShape B, irTy := none, expr := .erased }
                       | none, some tB => do
                           let irP ← expectIR tB rP
                           finishLower fin normFuel S Γ exp_b { ty := B.tsubst1 (.fst p), sh := eraseShape B, irTy := some tB, expr := .kept irP }
                       | some tA, some tB => do
                           let irP ← expectIR (.pair tA tB) rP
                           finishLower fin normFuel S Γ exp_b { ty := B.tsubst1 (.fst p), sh := eraseShape B, irTy := some tB, expr := .kept (.snd irP) }
                   | _ => .error .expectedSigma
               | .error err =>
                   if err.isLive && p' ≠ p then err.retry tr fun tr => lowerNext tr ec (.snd p') (exp_b.map .of)
                   else .error err) = .ok res →
              LowerSound S ec (.snd p) T_b (exp_b.map .of) res := by
            intro hG
            cases hrP : lowerNext tr ec p none with
            | error err =>
                rw [hrP] at hG
                dsimp only at hG
                split at hG
                · obtain ⟨_, hG⟩ := ExtractErr.retry_ok hG
                  exact hVia (tmEq_snd hSig ht_b hpEq) hG
                · cases hG
            | ok rP =>
                rw [hrP] at hG; dsimp only at hG
                have hSP := ihSub ec p none hpTy .none hrP
                cases hRty : rP.ty with
                | leaf _ | unOp _ _ | sum _ _ | pathP _ _ _ | el _ | glue _ _ _ _ | id _ _ _ | quot _ _ | pushout _ _ _ _ _ =>
                    rw [hRty] at hG; cases hG
                | binder bk A B =>
                  cases bk with
                  | pi => rw [hRty] at hG; cases hG
                  | sigma =>
                    rw [hRty] at hG
                    have hSigEq : TyEq S [] Γ (.sigma A B) (.sigma A0 B0) := by have h0 := hSP.2.1; rw [hRty] at h0; exact h0
                    obtain ⟨_, hBB0⟩ := hSigEq.sigma_inj hSig
                    have hpAB : HasType S [] Γ p (.sigma A B) := .conv hpTy hSigEq.sym
                    have hBT : TyEq S [] Γ (B.tsubst1 (.fst p)) T_b :=
                      (hBB0.tsubst1 ht_b.ctxWf (.fst hpAB)).trans hTyEq
                    obtain ⟨eA, hEA, h2⟩ := except_ok_bind hG
                    obtain ⟨eB, hEB, h3⟩ := except_ok_bind h2
                    have hEAeq := eraseCoreTy_ok_eq hEA
                    have hEBeq := eraseCoreTy_ok_eq hEB
                    cases eB with
                    | none =>
                        have hEr : eraseTyOpt B = none := hEBeq.symm
                        refine finishLower_sound hSig exp_b hExpOnly
                          ⟨hEr.symm, hBT, shapeOf_subst hSig _ _, ?_⟩ h3
                        intro γ ρ hρ
                        exact extRelSh_erased hEr ((HasType.snd hpAB).tsubst .nil hρ.subValid)
                    | some tB =>
                        cases eA with
                        | none =>
                            obtain ⟨irP, hirP, hFin⟩ := except_ok_bind h3
                            refine finishLower_sound hSig exp_b hExpOnly
                              ⟨hEBeq, hBT, shapeOf_subst hSig _ _, ?_⟩ hFin
                            intro γ ρ hρ
                            have hRelP0 := lowerRes_ir_extRelSh hSP hirP hρ
                            rw [hSP.sh_none hRty nofun, eraseShape_sigma_ns hEAeq.symm hEBeq.symm] at hRelP0
                            have hRelP := ExtRelSh.conv (hSigEq.sym.tsubst .nil hρ.subValid) hRelP0
                            rw [ty_tsubst_tsubst1]
                            exact ExtRelSh.elim_sigR hSig hRelP
                        | some tA =>
                            obtain ⟨irP, hirP, hFin⟩ := except_ok_bind h3
                            refine finishLower_sound hSig exp_b hExpOnly
                              ⟨hEBeq, hBT, shapeOf_subst hSig _ _, ?_⟩ hFin
                            intro γ ρ hρ
                            have hRelP0 := lowerRes_ir_extRelSh hSP hirP hρ
                            rw [hSP.sh_none hRty nofun, eraseShape_sigma_ss hEAeq.symm hEBeq.symm] at hRelP0
                            have hRelP := ExtRelSh.conv (hSigEq.sym.tsubst .nil hρ.subValid) hRelP0
                            have hPγ := hRelP.hasType
                            obtain ⟨t1, t2, heq, h1r, h2r⟩ := ExtRelSh.elim_sigB hSig hRelP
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
                            have hSndEq : TmEq S [] .nil (.snd (p.tsubst γ)) t2
                                ((B.tsubst (TSub.lift γ)).tsubst1 (.fst (p.tsubst γ))) :=
                              (TmEq.snd_cong heq).trans
                                (((TmEq.sigma_snd_beta hAwf hBwf h1r.hasType h2r.hasType).conv hTyConv1).conv hTyConv2)
                            have h2r' := ExtRelSh.conv (hTyConv1.trans hTyConv2) h2r
                            rw [ty_tsubst_tsubst1]
                            exact ExtRelSh.expand hSig (.snd hPγ) hSndEq h2r'
          cases p' with
          | binOp op a b =>
              cases op with
              | pair =>
                  have hPart : ∀ {tr : Trail}, lowerNext tr ec (partAt fin normFuel S Γ (sndTy fin normFuel S Γ p) b exp_b) (exp_b.map .of) = .ok res →
                      LowerSound S ec (.snd p) T_b (exp_b.map .of) res := fun {_} hG => by
                    have h1 := tmEq_snd hSig ht_b hpEq
                    have h2 := h1.trans (tmEq_snd_pair hSig (h1.hasTypes hSig).2)
                    exact hVia (h2.trans (tmEq_partAt hSig exp_b (h2.hasTypes hSig).2
                      fun C hC => sndTy_eq hSig ht_b hC)) hG
                  dsimp only at hB
                  split at hB
                  · exact hPart hB
                  · next t hs =>
                      split at hB
                      · next r hr => exact hVia (partOfCall_snd hSig ht_b hs) (hr.trans hB)
                      · split at hB
                        · cases hB
                        · obtain ⟨_, hB⟩ := ExtractErr.retry_ok hB; exact hPart hB
                  · cases hrP : lowerNext tr ec p none with
                    | ok rP => exact hSndGeneral (by rw [hrP] at hB ⊢; exact hB)
                    | error _ => rw [hrP] at hB; obtain ⟨_, hB⟩ := ExtractErr.retry_ok hB; exact hPart hB
              | _ => exact hSndGeneral hB
          | _ => exact hSndGeneral hB
  | .plam _ => simp [lowerTmWith.lowerBody] at hB
  | .papp p r =>
      simp only [lowerTmWith.lowerBody, Tm.dsubst1Fast_eq] at hB
      have hPappWhnf :
          (match extWhnfTm normFuel S Γ p with
           | none => Except.error (ExtractErr.fuelExhausted tr.chain)
           | some (.plam body) => lowerNext tr ec (body.dsubst1 r) (exp_b.map .of)
           | some _ => Except.error (ExtractErr.liveCubicalOp tr.chain)) = .ok res →
          LowerSound S ec (.papp p r) T_b (exp_b.map .of) res := by
        intro hW
        cases hwh : extWhnfTm normFuel S Γ p with
        | none => rw [hwh] at hW; cases hW
        | some p' =>
            rw [hwh] at hW
            cases p' with
            | plam body =>
                have h1 := tmEq_papp hSig ht_b fun hp => (extWhnfTm_sound hSig hp hwh).1
                exact hVia (h1.trans (tmEq_papp_plam hSig (h1.hasTypes hSig).2)) hW
            | _ => cases hW
      cases p with
      | plam body =>
          exact hVia (tmEq_papp_plam hSig ht_b) hB
      | _ => exact hPappWhnf hB
  | .abort => simp [lowerTmWith.lowerBody] at hB
  | .split φ t1 ψ u1 =>
      simp only [lowerTmWith.lowerBody] at hB
      cases hφ : extCofEval0 φ with
      | true =>
          rw [hφ] at hB; simp only [↓reduceIte] at hB
          exact hVia (tmEq_split_l hSig (extCofEval0_sound hφ) ht_b) hB
      | false =>
          rw [hφ] at hB; simp only [Bool.false_eq_true, ↓reduceIte] at hB
          cases hψ : extCofEval0 ψ with
          | true =>
              rw [hψ] at hB; simp only [↓reduceIte] at hB
              exact hVia (tmEq_split_r hSig (extCofEval0_sound hψ) ht_b) hB
          | false => rw [hψ] at hB; simp at hB
  | .com A r r' φ t1 b1 =>
      simp only [lowerTmWith.lowerBody, Tm.dsubst1Fast_eq, Ty.dsubst1Fast_eq] at hB
      by_cases hrr' : r = r'
      · subst hrr'
        simp only [↓reduceIte] at hB
        exact hVia (tmEq_com_refl hSig ht_b) hB
      · simp only [hrr', ↓reduceIte] at hB
        cases hφ : extCofEval0 φ with
        | true =>
            rw [hφ] at hB; simp only [↓reduceIte] at hB
            exact hVia (tmEq_com_face hSig (extCofEval0_sound hφ) ht_b) hB
        | false =>
            rw [hφ] at hB; simp only [Bool.false_eq_true, ↓reduceIte] at hB
            cases hNormA : extNormTy fin normFuel S Γ.dshiftFast A with
            | none => rw [hNormA] at hB; cases hB
            | some A' =>
                rw [hNormA] at hB; dsimp only at hB
                rw [Ctx.dshiftFast_eq] at hNormA
                have hLine : TmEq S [] Γ (.com A r r' φ t1 b1) (.com A' r r' φ t1 b1) T_b :=
                  tmEq_com_line hSig (fun hA => (extNormTy_sound hSig hNormA hA).1) ht_b
                have htA' : HasType S [] Γ (.com A' r r' φ t1 b1) T_b := (hLine.hasTypes hSig).2
                cases hguard : (isRefutable0 φ && isFixedLine A' && sameFin 0 A') with
                | true =>
                    rw [hguard] at hB; simp only [↓reduceIte] at hB
                    simp only [Bool.and_eq_true] at hguard
                    obtain ⟨⟨href, _⟩, hf⟩ := hguard
                    obtain ⟨hA'wf, ht1, hb1, _, hTyEq⟩ := htA'.inv_com hSig
                    obtain ⟨rB, hrB, hFin⟩ := except_ok_bind hB
                    have hSB := ihSub ec b1 (some (.of (A'.dsubst1 r))) hb1
                      (.of hSig) hrB
                    have hRBty : rB.ty = A'.dsubst1 r := hSB.ty_some
                    have hIrEq : rB.irTy = eraseTyOpt (A'.dsubst1 r') := by
                      rw [hSB.1, hSB.sh_some, Ty.dsubst1, Ty.dsubst1, eraseTyOpt_dsubst, eraseShape_dsubst]; rfl
                    have hComSound : LowerRaw S ec (.com A r r' φ t1 b1) T_b
                        { ty := A'.dsubst1 r', irTy := rB.irTy, expr := rB.expr } := by
                      refine lowerRaw_of_tmEq hSig hLine ⟨hIrEq, hTyEq, shapeOf_self hSig, ?_⟩
                      intro γ ρ hρ
                      have hRelB := hSB.2.2.2 γ ρ hρ
                      rw [hRBty, hSB.sh_some, ty_tsubst_dsubst1, Ty.dsubst1, eraseShape_dsubst] at hRelB
                      rw [ty_tsubst_dsubst1, Tm.tsubst, Ty.dsubst1, eraseShape_dsubst]
                      have hAγ : TyWf S [] .nil (A'.tsubst (TSub.dshift γ)) :=
                        hA'wf.tsubst .nil hρ.subValid.dshift
                      have htγ : HasType S [φ.dshift] .nil (t1.tsubst (TSub.dshift γ)) (A'.tsubst (TSub.dshift γ)) :=
                        ht1.tsubst .nil (hρ.subValid.dshift.faceCons φ.dshift)
                      exact com_refutable_extRelSh hSig (lineShape_closed hf γ) (r' := r') href hAγ htγ hRelB
                    exact finishLower_sound hSig exp_b hExpOnly hComSound hFin
                | false =>
                    rw [hguard] at hB; simp only [Bool.false_eq_true, ↓reduceIte] at hB
                    cases A' with
                    | glue α T e B =>
                        exact hVia (hLine.trans (tmEq_com_glue hSig htA')) hB
                    | binder bk A1 B1 =>
                        cases bk with
                        | pi =>
                            exact hVia (hLine.trans (tmEq_com_pi hSig htA')) hB
                        | sigma =>
                            exact hVia (hLine.trans (tmEq_com_sigma hSig htA')) hB
                    | leaf lk =>
                        cases lk with
                        | u l =>
                            exact hVia (hLine.trans (tmEq_com_u hSig htA')) hB
                        | _ => cases hB
                    | el a =>
                        cases a with
                        | dim1 dop p d0 =>
                          cases dop with
                          | papp =>
                            cases p with
                            | boolRec C scr p1 p2 =>
                                cases d0 with
                                | var i =>
                                    have hi : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
                                    subst hi
                                    change (if (liftBool && isRefutable0 φ) = true then _ else _) = _ at hB
                                    cases hLift : (liftBool && isRefutable0 φ) with
                                    | false => rw [hLift] at hB; simp at hB
                                    | true =>
                                        rw [hLift] at hB; simp only [↓reduceIte] at hB
                                        simp only [Bool.and_eq_true] at hLift
                                        obtain ⟨_, href⟩ := hLift
                                        refine lowerSound_of_tmEq hSig hLine ?_
                                        cases hscr : tryUnshiftTm0 scr with
                                        | none => rw [hscr] at hB; cases hB
                                        | some scr0 =>
                                            cases hC0 : tryUnshiftTyVar0 C with
                                            | none => rw [hscr, hC0] at hB; cases hB
                                            | some C0 =>
                                                rw [hscr, hC0] at hB
                                                obtain ⟨rScr, hrScr, h1⟩ := except_ok_bind hB
                                                obtain ⟨irScr, hirScr, h2⟩ := except_ok_bind h1
                                                obtain ⟨r0, hr0, h3⟩ := except_ok_bind h2
                                                obtain ⟨r1, hr1, h4⟩ := except_ok_bind h3
                                                obtain ⟨hscr0, hCom1, hCom2, hA1T, hA2A1⟩ :=
                                                  liftBool_com_branch_hasType hSig htA' href hscr hC0
                                                have hSScr := ihSub ec scr0 (some (.of .bool)) hscr0
                                                  (.of hSig) hrScr
                                                have hCom1T : HasType S [] Γ (.com (.el (.papp p1 (.var 0))) r r' φ t1 b1) T_b :=
                                                  .conv hCom1 hA1T
                                                have hS0 := ihSub ec (.com (.el (.papp p1 (.var 0))) r r' φ t1 b1)
                                                  (exp_b.map .of) hCom1T (.map hSig hExpOnly) hr0
                                                have hCom2R0 : HasType S [] Γ (.com (.el (.papp p2 (.var 0))) r r' φ t1 b1) r0.ty :=
                                                  .conv hCom2 ((hA2A1.trans hA1T).trans hS0.2.1.sym)
                                                have hS1 := ihSub ec (.com (.el (.papp p2 (.var 0))) r r' φ t1 b1)
                                                  (some ⟨r0.ty, r0.sh⟩) hCom2R0
                                                  (fun _ h => by cases h; exact ⟨rfl, (hS0.raw_map hSig).2.2.1⟩) hr1
                                                have hscrEq : scr0.dshift = scr := tryUnshiftTm0_sound hscr
                                                cases r0 with
                                                | mk r0ty r0sh r0ir r0ex =>
                                                    have hShR0 := (hS0.raw_map hSig).2.2.1
                                                    cases r0ex with
                                                    | erased =>
                                                        refine finishLower_sound hSig exp_b hExpOnly
                                                          ⟨hS0.1, hS0.2.1, hShR0, ?_⟩ h4
                                                        intro γ ρ hρ
                                                        exact (hS0.2.2.2 _ _ hρ).left_out
                                                          ((HasType.conv htA' hS0.2.1.sym).tsubst .nil hρ.subValid)
                                                    | kept ir0 =>
                                                          rename_i T
                                                          obtain ⟨ir1, hir1, hFin⟩ := except_ok_bind h4
                                                          refine finishLower_sound hSig exp_b hExpOnly
                                                            (res := ⟨r0ty, r0sh, some T, .kept (.ite irScr ir0 ir1)⟩)
                                                            ⟨hS0.1, hS0.2.1, hShR0, ?_⟩ hFin
                                                          intro γ ρ hρ
                                                          have hRelScr := lowerRes_ir_extRelSh hSScr hirScr hρ
                                                          rw [hSScr.sh_some] at hRelScr
                                                          have hRel0 := hS0.2.2.2 γ ρ hρ
                                                          have hRel1 := lowerRes_ir_extRelSh hS1 hir1 hρ
                                                          rw [hS1.sh_some] at hRel1
                                                          have hComTy : HasType S [] .nil
                                                              ((Tm.com (.el (.papp (.boolRec C scr p1 p2) (.var 0))) r r' φ t1 b1).tsubst γ)
                                                              (r0ty.tsubst γ) :=
                                                            (HasType.conv htA' hS0.2.1.sym).tsubst .nil hρ.subValid
                                                          have hScrSub : scr.tsubst (TSub.dshift γ) = (scr0.tsubst γ).dshift := by
                                                            rw [← hscrEq, tm_dshift_tsubst_dshift]
                                                          simp only [OptIRExpr.eval, IRExpr.eval]
                                                          cases hb : irScr.eval ρ with
                                                          | true =>
                                                              rw [hb] at hRelScr
                                                              simp only [↓reduceIte]
                                                              have hTmEq : TmEq S [] .nil
                                                                  ((Tm.com (.el (.papp (.boolRec C scr p1 p2) (.var 0))) r r' φ t1 b1).tsubst γ)
                                                                  ((Tm.com (.el (.papp p1 (.var 0))) r r' φ t1 b1).tsubst γ) (r0ty.tsubst γ) := by
                                                                simp only [Tm.tsubst, Ty.tsubst, hScrSub] at hComTy ⊢
                                                                exact com_el_papp_boolRec_branch hSig hComTy true hRelScr.2.2
                                                              exact ExtRelSh.expand hSig hComTy hTmEq hRel0
                                                          | false =>
                                                              rw [hb] at hRelScr
                                                              simp only [Bool.false_eq_true, ↓reduceIte]
                                                              have hTmEq : TmEq S [] .nil
                                                                  ((Tm.com (.el (.papp (.boolRec C scr p1 p2) (.var 0))) r r' φ t1 b1).tsubst γ)
                                                                  ((Tm.com (.el (.papp p2 (.var 0))) r r' φ t1 b1).tsubst γ) (r0ty.tsubst γ) := by
                                                                simp only [Tm.tsubst, Ty.tsubst, hScrSub] at hComTy ⊢
                                                                exact com_el_papp_boolRec_branch hSig hComTy false hRelScr.2.2
                                                              exact ExtRelSh.expand hSig hComTy hTmEq hRel1
                                | zero | one => cases hB
                            | _ => cases hB
                        | _ => cases hB
                    | _ => cases hB
  | .fhcom A r r' φ t1 b1 =>
      simp only [lowerTmWith.lowerBody, Tm.dsubst1Fast_eq] at hB
      obtain ⟨hd, hAwf, ht1, hb1, hcap, hTyEq⟩ := ht_b.inv_fhcom hSig
      by_cases hrr' : r = r'
      · subst hrr'
        simp only [↓reduceIte] at hB
        exact hVia (tmEq_fhcom_refl hSig ht_b) hB
      · simp only [hrr', ↓reduceIte] at hB
        cases hφ : extCofEval0 φ with
        | true =>
            rw [hφ] at hB; simp only [↓reduceIte] at hB
            exact hVia (tmEq_fhcom_face hSig (extCofEval0_sound hφ) ht_b) hB
        | false =>
            rw [hφ] at hB; simp only [Bool.false_eq_true, ↓reduceIte] at hB
            cases hguard : (isRefutable0 φ && isShaped A && sameFin 0 A.dshiftFast) with
            | true =>
                rw [hguard] at hB; simp only [↓reduceIte] at hB
                simp only [Bool.and_eq_true] at hguard
                obtain ⟨⟨href, _⟩, hf⟩ := hguard
                rw [Ty.dshiftFast_eq] at hf
                obtain ⟨rB, hrB, hFin⟩ := except_ok_bind hB
                have hSB := ihSub ec b1 (some (.of A)) hb1 (.of hSig) hrB
                have hRBty : rB.ty = A := hSB.ty_some
                have hFhSound : LowerRaw S ec (.fhcom A r r' φ t1 b1) T_b rB := by
                  refine ⟨hSB.1, by rw [hRBty]; exact hTyEq, by rw [hRBty, hSB.sh_some]; exact shapeOf_self hSig, ?_⟩
                  intro γ ρ hρ
                  have hRelB := hSB.2.2.2 γ ρ hρ
                  rw [hRBty, hSB.sh_some] at hRelB ⊢
                  have hdγ : (A.tsubst γ).hasFhcom = true := by
                    cases A with
                    | leaf lk => cases lk <;> simp [Ty.hasFhcom, Ty.tsubst] at hd ⊢
                    | unOp op _ => cases op <;> simp [Ty.hasFhcom, Ty.tsubst] at hd ⊢
                    | binder bk _ _ => cases bk <;> simp [Ty.hasFhcom] at hd ⊢
                    | _ => simp [Ty.hasFhcom, Ty.tsubst] at hd ⊢
                  have hAγ : TyWf S [] .nil (A.tsubst γ) := hAwf.tsubst .nil hρ.subValid
                  have htγ : HasType S [φ.dshift] .nil (t1.tsubst (TSub.dshift γ)) (A.tsubst γ).dshift := by
                    have h0 := ht1.tsubst .nil (hρ.subValid.dshift.faceCons φ.dshift)
                    have hAd : A.dshift.tsubst (TSub.dshift γ) = (A.tsubst γ).dshift := by
                      rw [Ty.dshift, Ty.dshift, Ty.tsubst_dsubst_comm]; rfl
                    rw [hAd] at h0; exact h0
                  have hL := lineShape_closed hf γ
                  rw [ty_dshift_tsubst_dshift, Ty.dshift, eraseShape_dsubst] at hL
                  exact fhcom_refutable_extRelSh hSig hdγ hL (r := r) (r' := r') href hAγ htγ hRelB
                exact finishLower_sound hSig exp_b hExpOnly hFhSound hFin
            | false => rw [hguard] at hB; simp at hB
  | .ann u A =>
      simp only [lowerTmWith.lowerBody] at hB
      obtain ⟨hAwf, huA, hTyEq⟩ := ht_b.inv_ann hSig
      cases hNormA : extNormTy fin normFuel S Γ A with
      | none => rw [hNormA] at hB; cases hB
      | some A' =>
          rw [hNormA] at hB; dsimp only at hB
          obtain ⟨hAA', _⟩ := extNormTy_sound hSig hNormA hAwf
          have huA' : HasType S [] Γ u A' := .conv huA hAA'
          obtain ⟨_, _, hB⟩ := except_ok_bind hB
          obtain ⟨rU, hrU, hFin⟩ := except_ok_bind hB
          have hSU := ihSub ec u (some (.of A')) huA' (.of hSig) hrU
          have hAnnSound : LowerRaw S ec (.ann u A) T_b rU := by
            refine ⟨hSU.1, (hSU.2.1.trans hAA'.sym).trans hTyEq, by rw [hSU.sh_some, hSU.ty_some]; exact shapeOf_self hSig, ?_⟩
            intro γ ρ hρ
            have hRelU := hSU.2.2.2 γ ρ hρ
            have hAToRU : TyEq S [] Γ A rU.ty := hAA'.trans hSU.2.1.sym
            have hAnnTy : HasType S [] .nil ((Tm.ann u A).tsubst γ) (rU.ty.tsubst γ) :=
              (HasType.conv (.ann hAwf huA) hAToRU).tsubst .nil hρ.subValid
            have hBeta : TmEq S [] .nil ((Tm.ann u A).tsubst γ) (u.tsubst γ) (rU.ty.tsubst γ) :=
              ((TmEq.ann_beta hAwf huA).conv hAToRU).tsubst .nil hρ.subValid
            exact ExtRelSh.expand hSig hAnnTy hBeta hRelU
          exact finishLower_sound hSig exp_b hExpOnly hAnnSound hFin
  | .glueTm φ T e B u a =>
      simp only [lowerTmWith.lowerBody] at hB
      cases hφ : extCofEval0 φ with
      | true =>
          rw [hφ] at hB; simp only [↓reduceIte] at hB
          exact hVia (tmEq_glueTm_face hSig (extCofEval0_sound hφ) ht_b) hB
      | false => rw [hφ] at hB; simp at hB
  | .unglue φ e B g =>
      simp only [lowerTmWith.lowerBody] at hB
      cases hφ : extCofEval0 φ with
      | true =>
          rw [hφ] at hB; simp only [↓reduceIte] at hB
          exact hVia (tmEq_unglue_face hSig (extCofEval0_sound hφ) ht_b) hB
      | false =>
          rw [hφ] at hB; simp only [Bool.false_eq_true, ↓reduceIte] at hB
          cases hwh : extWhnfTm normFuel S Γ g with
          | none => rw [hwh] at hB; cases hB
          | some g' =>
              rw [hwh] at hB
              cases g' with
              | glueTm φ' T' e' B' u' a' =>
                  cases hs : extSameGlue normFuel S Γ φ e B φ' e' B' with
                  | none => simp [hs] at hB
                  | some ok =>
                      cases ok with
                      | false => simp [hs] at hB
                      | true =>
                          simp only [hs] at hB
                          have h1 := tmEq_unglue hSig ht_b fun hg => (extWhnfTm_sound hSig hg hwh).1
                          exact hVia (h1.trans (extSameGlue_beta hSig hs (h1.hasTypes hSig).2)) hB
              | _ => cases hB
  | .nil =>
      cases exp_b with
      | none => simp [lowerTmWith.lowerBody] at hB
      | some E =>
          have hTE := hExpOnly E rfl; subst T_b
          cases E with
          | unOp op A =>
            cases op with
            | trunc => simp [lowerTmWith.lowerBody] at hB
            | list =>
              simp only [lowerTmWith.lowerBody] at hB
              obtain ⟨eA, hEA, h1⟩ := except_ok_bind hB
              have hEAeq := eraseCoreTy_ok_eq hEA
              injection h1 with hr; subst hr
              refine ⟨by simp only [eraseShape, EShape.toIR]; rw [show (eraseShape A).toIR = eA from hEAeq.symm],
                .refl (ht_b.tyWf hSig), ⟨rfl, rfl⟩, ?_⟩
              intro γ ρ hρ
              have hNilTy := ht_b.tsubst .nil hρ.subValid
              exact ⟨hNilTy, A.tsubst γ, .refl (hNilTy.tyWf hSig), .refl hNilTy⟩
          | leaf _ | sum _ _ | binder _ _ _ | pathP _ _ _ | el _ | glue _ _ _ _ | id _ _ _ | quot _ _ | pushout _ _ _ _ _ =>
              simp [lowerTmWith.lowerBody] at hB
  | .cons hd tl =>
      cases exp_b with
      | some E =>
          have hTE := hExpOnly E rfl; subst T_b
          cases E with
          | unOp op A =>
            cases op with
            | trunc => simp [lowerTmWith.lowerBody] at hB
            | list =>
              simp only [lowerTmWith.lowerBody] at hB
              obtain ⟨eA, hEA, h1⟩ := except_ok_bind hB
              have hEAeq := eraseCoreTy_ok_eq hEA
              obtain ⟨A', _, hh', ht', hListEq⟩ := ht_b.inv_cons hSig
              have hhA : HasType S [] Γ hd A := .conv hh' hListEq.list_inj
              have htA : HasType S [] Γ tl (.list A) := .conv ht' hListEq
              cases eA with
              | none =>
                  obtain ⟨rT, hrT, h2⟩ := except_ok_bind h1
                  obtain ⟨irT, hirT, h3⟩ := except_ok_bind h2
                  injection h3 with hr; subst hr
                  have hST := ihSub ec tl (some (.of (.list A))) htA (.of hSig) hrT
                  refine ⟨by simp only [eraseShape, EShape.toIR]; rw [show (eraseShape A).toIR = none from hEAeq.symm]; rfl,
                    .refl (ht_b.tyWf hSig), ⟨rfl, rfl⟩, ?_⟩
                  intro γ ρ hρ
                  have hConsTy := ht_b.tsubst .nil hρ.subValid
                  have hRelT := lowerRes_ir_extRelSh hST hirT hρ
                  rw [hST.sh_some] at hRelT
                  refine ⟨hConsTy, A.tsubst γ, .refl (hConsTy.tyWf hSig),
                    hd.tsubst γ, tl.tsubst γ, .refl hConsTy, ?_, ExtRelSh.elim_list hRelT⟩
                  rw [show (eraseShape A).toIR = none from hEAeq.symm]
                  exact ⟨rfl, hhA.tsubst .nil hρ.subValid⟩
              | some tA =>
                  obtain ⟨rH, hrH, h2⟩ := except_ok_bind h1
                  obtain ⟨irH, hirH, h3⟩ := except_ok_bind h2
                  obtain ⟨rT, hrT, h4⟩ := except_ok_bind h3
                  obtain ⟨irT, hirT, h5⟩ := except_ok_bind h4
                  injection h5 with hr; subst hr
                  have hSH := ihSub ec hd (some (.of A)) hhA (.of hSig) hrH
                  have hST := ihSub ec tl (some (.of (.list A))) htA (.of hSig) hrT
                  refine ⟨by simp only [eraseShape, EShape.toIR]; rw [show (eraseShape A).toIR = some tA from hEAeq.symm]; rfl,
                    .refl (ht_b.tyWf hSig), ⟨rfl, rfl⟩, ?_⟩
                  intro γ ρ hρ
                  have hConsTy := ht_b.tsubst .nil hρ.subValid
                  have hRelH := lowerRes_ir_extRelSh hSH hirH hρ
                  rw [hSH.sh_some] at hRelH
                  have hRelT := lowerRes_ir_extRelSh hST hirT hρ
                  rw [hST.sh_some] at hRelT
                  refine ⟨hConsTy, A.tsubst γ, .refl (hConsTy.tyWf hSig),
                    hd.tsubst γ, tl.tsubst γ, .refl hConsTy, ?_, ExtRelSh.elim_list hRelT⟩
                  rw [show (eraseShape A).toIR = some tA from hEAeq.symm]
                  exact ⟨rfl, hRelH⟩
          | leaf _ | sum _ _ | binder _ _ _ | pathP _ _ _ | el _ | glue _ _ _ _ | id _ _ _ | quot _ _ | pushout _ _ _ _ _ =>
              simp [lowerTmWith.lowerBody] at hB
      | none =>
          simp only [lowerTmWith.lowerBody] at hB
          obtain ⟨A0, _, hh0, ht0, hListEq0⟩ := ht_b.inv_cons hSig
          cases hrH : lowerNext tr ec hd none with
          | ok rH =>
              rw [hrH] at hB; dsimp only at hB
              have hSH := ihSub ec hd none hh0 .none hrH
              let A := rH.ty
              have hAA0 : TyEq S [] Γ A A0 := hSH.2.1
              have hhA : HasType S [] Γ hd A := .conv hh0 hAA0.sym
              have htA : HasType S [] Γ tl (.list A) := .conv ht0 (.list hAA0.sym)
              have hTyOut : TyEq S [] Γ (.list A) T_b := (TyEq.list hAA0).trans hListEq0
              obtain ⟨eA, hEA, h1⟩ := except_ok_bind hB
              have hEAeq := eraseCoreTy_ok_eq hEA
              cases eA with
              | none =>
                  obtain ⟨rT, hrT, h2⟩ := except_ok_bind h1
                  obtain ⟨irT, hirT, h3⟩ := except_ok_bind h2
                  injection h3 with hr; subst hr
                  have hST := ihSub ec tl (some (.of (.list A))) htA (.of hSig) hrT
                  refine ⟨by simp only [eraseShape, EShape.toIR]; rw [show (eraseShape A).toIR = none from hEAeq.symm]; rfl,
                    hTyOut, .own hSig, ?_⟩
                  intro γ ρ hρ
                  have hConsTy : HasType S [] .nil ((Tm.cons hd tl).tsubst γ) (.list (A.tsubst γ)) :=
                    (HasType.cons hhA htA).tsubst .nil hρ.subValid
                  have hRelT := lowerRes_ir_extRelSh hST hirT hρ
                  rw [hST.sh_some] at hRelT
                  refine ⟨hConsTy, A.tsubst γ, .refl (hConsTy.tyWf hSig),
                    hd.tsubst γ, tl.tsubst γ, .refl hConsTy, ?_, ExtRelSh.elim_list hRelT⟩
                  rw [show (eraseShape A).toIR = none from hEAeq.symm]
                  exact ⟨rfl, hhA.tsubst .nil hρ.subValid⟩
              | some tA =>
                  obtain ⟨rH', hrH', h1⟩ := except_ok_bind h1
                  obtain ⟨irH, hirH, h2⟩ := except_ok_bind h1
                  have hSH' := LowerRes.settle_sound hSig hSH.raw_none hrH'
                  obtain ⟨rT, hrT, h3⟩ := except_ok_bind h2
                  obtain ⟨irT, hirT, h4⟩ := except_ok_bind h3
                  injection h4 with hr; subst hr
                  have hST := ihSub ec tl (some (.of (.list A))) htA (.of hSig) hrT
                  refine ⟨by simp only [eraseShape, EShape.toIR]; rw [show (eraseShape A).toIR = some tA from hEAeq.symm]; rfl,
                    hTyOut, .own hSig, ?_⟩
                  intro γ ρ hρ
                  have hConsTy : HasType S [] .nil ((Tm.cons hd tl).tsubst γ) (.list (A.tsubst γ)) :=
                    (HasType.cons hhA htA).tsubst .nil hρ.subValid
                  have hRelH0 := lowerRes_ir_extRelSh hSH' hirH hρ
                  rw [hSH'.sh_some] at hRelH0
                  have hRelH := ExtRelSh.conv (hAA0.sym.tsubst .nil hρ.subValid) hRelH0
                  have hRelT := lowerRes_ir_extRelSh hST hirT hρ
                  rw [hST.sh_some] at hRelT
                  refine ⟨hConsTy, A.tsubst γ, .refl (hConsTy.tyWf hSig),
                    hd.tsubst γ, tl.tsubst γ, .refl hConsTy, ?_, ExtRelSh.elim_list hRelT⟩
                  rw [show (eraseShape A).toIR = some tA from hEAeq.symm]
                  exact ⟨rfl, hRelH⟩
          | error err =>
              rw [hrH] at hB
              dsimp only at hB
              split at hB
              · obtain ⟨_, hB⟩ := ExtractErr.retry_ok hB
                obtain ⟨rT, hrT, h1⟩ := except_ok_bind hB
                have hST := ihSub ec tl none ht0 .none hrT
                cases hRty : rT.ty with
                | leaf _ | sum _ _ | binder _ _ _ | pathP _ _ _ | el _ | glue _ _ _ _ | id _ _ _ | quot _ _ | pushout _ _ _ _ _ =>
                    rw [hRty] at h1; cases h1
                | unOp op A =>
                  cases op with
                  | trunc => rw [hRty] at h1; cases h1
                  | list =>
                    rw [hRty] at h1
                    have hListEq : TyEq S [] Γ (.list A) (.list A0) := by have h0 := hST.2.1; rw [hRty] at h0; exact h0
                    have hAA0 : TyEq S [] Γ A A0 := hListEq.list_inj
                    have hhA : HasType S [] Γ hd A := .conv hh0 hAA0.sym
                    have htA : HasType S [] Γ tl (.list A) := .conv ht0 hListEq.sym
                    have hTyOut : TyEq S [] Γ (.list A) T_b := hListEq.trans hListEq0
                    obtain ⟨eA, hEA, h2⟩ := except_ok_bind h1
                    have hEAeq := eraseCoreTy_ok_eq hEA
                    cases eA with
                    | none =>
                        obtain ⟨irT, hirT, h3⟩ := except_ok_bind h2
                        injection h3 with hr; subst hr
                        refine ⟨by simp only [eraseShape, EShape.toIR]; rw [show (eraseShape A).toIR = none from hEAeq.symm]; rfl,
                          hTyOut, .own hSig, ?_⟩
                        intro γ ρ hρ
                        have hConsTy : HasType S [] .nil ((Tm.cons hd tl).tsubst γ) (.list (A.tsubst γ)) :=
                          (HasType.cons hhA htA).tsubst .nil hρ.subValid
                        have hRelT0 := lowerRes_ir_extRelSh hST hirT hρ
                        rw [hST.sh_none hRty nofun] at hRelT0
                        have hRelT := ExtRelSh.conv (hListEq.sym.tsubst .nil hρ.subValid) hRelT0
                        refine ⟨hConsTy, A.tsubst γ, .refl (hConsTy.tyWf hSig),
                          hd.tsubst γ, tl.tsubst γ, .refl hConsTy, ?_, ExtRelSh.elim_list hRelT⟩
                        rw [show (eraseShape A).toIR = none from hEAeq.symm]
                        exact ⟨rfl, hhA.tsubst .nil hρ.subValid⟩
                    | some tA =>
                        obtain ⟨rH, hrH', h3⟩ := except_ok_bind h2
                        obtain ⟨irH, hirH, h4⟩ := except_ok_bind h3
                        obtain ⟨irT, hirT, h5⟩ := except_ok_bind h4
                        injection h5 with hr; subst hr
                        have hSH := ihSub ec hd (some (.of A)) hhA (.of hSig) hrH'
                        refine ⟨by simp only [eraseShape, EShape.toIR]; rw [show (eraseShape A).toIR = some tA from hEAeq.symm]; rfl,
                          hTyOut, .own hSig, ?_⟩
                        intro γ ρ hρ
                        have hConsTy : HasType S [] .nil ((Tm.cons hd tl).tsubst γ) (.list (A.tsubst γ)) :=
                          (HasType.cons hhA htA).tsubst .nil hρ.subValid
                        have hRelH := lowerRes_ir_extRelSh hSH hirH hρ
                        rw [hSH.sh_some] at hRelH
                        have hRelT0 := lowerRes_ir_extRelSh hST hirT hρ
                        rw [hST.sh_none hRty nofun] at hRelT0
                        have hRelT := ExtRelSh.conv (hListEq.sym.tsubst .nil hρ.subValid) hRelT0
                        refine ⟨hConsTy, A.tsubst γ, .refl (hConsTy.tyWf hSig),
                          hd.tsubst γ, tl.tsubst γ, .refl hConsTy, ?_, ExtRelSh.elim_list hRelT⟩
                        rw [show (eraseShape A).toIR = some tA from hEAeq.symm]
                        exact ⟨rfl, hRelH⟩
              · cases hB
  | .listRec C z c scr =>
      simp only [lowerTmWith.lowerBody, Ty.tsubstFast_eq, FastTSub.toTSub] at hB
      obtain ⟨A0, hA0wf, hCwf, hZTy, hCTy, hScrTy, hTyEq⟩ := ht_b.inv_listRec hSig
      cases hNormD : extNormTy fin normFuel S Γ (C.tsubst1 scr) with
      | none => rw [hNormD] at hB; cases hB
      | some D =>
          rw [hNormD] at hB; dsimp only at hB
          obtain ⟨hDeq, _⟩ := extNormTy_sound hSig hNormD (hTyEq.tyWfs hSig).1
          obtain ⟨eD, hED, h1⟩ := except_ok_bind hB
          have hEDeq := eraseTermTy_ok_eq hED
          cases eD with
          | none =>
              refine finishLower_sound hSig exp_b hExpOnly
                ⟨hEDeq, hDeq.sym.trans hTyEq, shapeOf_self hSig, ?_⟩ h1
              intro γ ρ hρ
              have hTerm' : HasType S [] Γ (.listRec C z c scr) D :=
                .conv (.listRec hA0wf hCwf hZTy hCTy hScrTy) hDeq
              exact extRelSh_erased hEDeq.symm (hTerm'.tsubst .nil hρ.subValid)
          | some _ =>
              obtain ⟨rScr, hrScr, h2⟩ := except_ok_bind h1
              have hSScr := ihSub ec scr none hScrTy .none hrScr
              cases hRty : rScr.ty with
              | leaf _ | sum _ _ | binder _ _ _ | pathP _ _ _ | el _ | glue _ _ _ _ | id _ _ _ | quot _ _ | pushout _ _ _ _ _ =>
                  rw [hRty] at h2; cases h2
              | unOp op A =>
                cases op with
                | trunc => rw [hRty] at h2; cases h2
                | list =>
                  rw [hRty] at h2
                  have hListEq : TyEq S [] Γ (.list A) (.list A0) := by have h0 := hSScr.2.1; rw [hRty] at h0; exact h0
                  have hAA0 : TyEq S [] Γ A A0 := hListEq.list_inj
                  have hAwf : TyWf S [] Γ A := (hAA0.tyWfs hSig).1
                  have hCwf_A : TyWf S [] (.snoc Γ (.list A)) C := hCwf.ctxConv1 (.list hAwf) hListEq
                  have hScrS : HasType S [] Γ scr (.list A) := .conv hScrTy hListEq.sym
                  dsimp only at h2
                  rcases hNormC : extNormTy fin normFuel S (.snoc Γ (.list A)) C with _ | C'
                  · rw [hNormC] at h2; cases h2
                  rw [hNormC] at h2; dsimp only at h2
                  obtain ⟨hCC'_A, hC'wf_A⟩ := extNormTy_sound hSig hNormC hCwf_A
                  have hTyEq' : TyEq S [] Γ (C'.tsubst1 scr) T_b :=
                    (hCC'_A.sym.tsubst1 ht_b.ctxWf hScrS).trans hTyEq
                  split at h2
                  · cases h2
                  · cases h2
                  rename_i T hC
                  have hECeq := eraseCoreTy_ok_eq hC
                  have hZTy' : HasType S [] Γ z (C'.tsubst1 .nil) :=
                    .conv hZTy (hCC'_A.tsubst1 hAwf.ctxWf (.nil hAwf))
                  have hAs : TyWf S [] (.snoc Γ A) A.tshift := hAwf.tshift hAwf.ctxWf hAwf
                  have hΓ2 : CtxWf S [] (.snoc (.snoc Γ A) (.list A.tshift)) :=
                    .snoc (.snoc hAwf.ctxWf hAwf) (.list hAs)
                  have hCm : TyWf S [] (.snoc (.snoc Γ A) (.list A.tshift)) (C.tren TRen.listMotive) :=
                    hCwf_A.tren hΓ2 (RenValid.listMotive Γ A)
                  have hC'm : TyWf S [] (.snoc (.snoc Γ A) (.list A.tshift)) (C'.tren TRen.listMotive) :=
                    hC'wf_A.tren hΓ2 (RenValid.listMotive Γ A)
                  have hCtxEq2 : CtxEq S [] (.snoc (.snoc Γ A) (.list A.tshift))
                      (.snoc (.snoc Γ A0) (.list A0.tshift)) :=
                    .snoc (.snoc (.refl hAwf.ctxWf) hAA0) (.list (hAA0.tshift hAwf.ctxWf hAwf))
                  have hCTy_A : HasType S []
                      (.snoc (.snoc (.snoc Γ A) (.list A.tshift)) (C.tren TRen.listMotive))
                      c (C.tsubst TSub.listStep) :=
                    hCTy.ctxConv (.snoc hΓ2 hCm) (.snoc hCtxEq2 (.refl hCm))
                  have hCTy_A' : HasType S []
                      (.snoc (.snoc (.snoc Γ A) (.list A.tshift)) (C'.tren TRen.listMotive))
                      c (C'.tsubst TSub.listStep) :=
                    .conv (hCTy_A.ctxConv1 hC'm (hCC'_A.sym.tren hΓ2 (RenValid.listMotive Γ A)))
                      (hCC'_A.tsubst (.snoc hΓ2 hC'm) (subValid_listStep hAwf hC'wf_A))
                  split at h2
                  · cases h2
                  · next eA hA =>
                      have hEAeq := eraseCoreTy_ok_eq hA
                      obtain ⟨irScr, hirScr, h2⟩ := except_ok_bind h2
                      obtain ⟨rZ, hrZ, h3⟩ := except_ok_bind h2
                      obtain ⟨irZ, hirZ, h4⟩ := except_ok_bind h3
                      obtain ⟨irC, hirC, hFin⟩ := except_ok_bind h4
                      have hSZ := ihSub ec z (some ⟨C'.tsubst1 .nil, eraseShape C'⟩) hZTy'
                        (.subst hSig _ _) hrZ
                      refine finishLower_sound hSig exp_b hExpOnly
                        ⟨hECeq, hTyEq', shapeOf_subst hSig _ _, ?_⟩ hFin
                      intro γ ρ hρ
                      have hSub := hρ.subValid
                      let Cγ : Ty 0 1 := C.tsubst (TSub.lift γ)
                      let C'γ : Ty 0 1 := C'.tsubst (TSub.lift γ)
                      let z' : Tm 0 0 := z.tsubst γ
                      let c' : Tm 0 3 := c.tsubst (TSub.lift3 γ)
                      have hA' : TyWf S [] .nil (A.tsubst γ) := hAwf.tsubst .nil hSub
                      have hCγ : TyWf S [] (.snoc .nil (.list (A.tsubst γ))) Cγ :=
                        hCwf_A.tsubst (.snoc .nil (.list hA')) (hSub.lift .nil (.list A) (.list hA'))
                      have hC'γ : TyWf S [] (.snoc .nil (.list (A.tsubst γ))) C'γ :=
                        hC'wf_A.tsubst (.snoc .nil (.list hA')) (hSub.lift .nil (.list A) (.list hA'))
                      have hCC'γ : TyEq S [] (.snoc .nil (.list (A.tsubst γ))) Cγ C'γ :=
                        hCC'_A.tsubst (.snoc .nil (.list hA')) (hSub.lift .nil (.list A) (.list hA'))
                      have hz' : HasType S [] .nil z' (Cγ.tsubst1 .nil) := by
                        have h0 := hZTy.tsubst .nil hSub
                        rw [ty_tsubst_tsubst1] at h0; exact h0
                      have hc' : HasType S []
                          (.snoc (.snoc (.snoc .nil (A.tsubst γ)) (.list (A.tsubst γ).tshift)) (Cγ.tren TRen.listMotive))
                          c' (Cγ.tsubst TSub.listStep) := by
                        have hAs' := hA'.tshift .nil hA'
                        have hΔ2 : CtxWf S [] (.snoc (.snoc .nil (A.tsubst γ)) (.list (A.tsubst γ).tshift)) :=
                          .snoc (.snoc .nil hA') (.list hAs')
                        have hCm' : TyWf S [] (.snoc (.snoc .nil (A.tsubst γ)) (.list (A.tsubst γ).tshift))
                            (Cγ.tren TRen.listMotive) :=
                          hCγ.tren hΔ2 (RenValid.listMotive .nil (A.tsubst γ))
                        have hSub1 := hSub.lift .nil A hA'
                        have hSub2 : SubValid S [] (.snoc (.snoc .nil (A.tsubst γ)) (.list (A.tsubst γ).tshift))
                            (.snoc (.snoc Γ A) (.list A.tshift)) (TSub.lift2 γ) := by
                          have h := hSub1.lift (.snoc .nil hA') (.list A.tshift) (by
                            simpa only [Ty.tsubst, Ty.tshift_tsubst] using TyWf.list hAs')
                          simpa only [Ty.tsubst, Ty.tshift_tsubst, TSub.lift2] using h
                        have hSub3 : SubValid S []
                            (.snoc (.snoc (.snoc .nil (A.tsubst γ)) (.list (A.tsubst γ).tshift)) (Cγ.tren TRen.listMotive))
                            (.snoc (.snoc (.snoc Γ A) (.list A.tshift)) (C.tren TRen.listMotive))
                            (TSub.lift3 γ) := by
                          have hCmSub : (C.tren TRen.listMotive).tsubst (TSub.lift2 γ) = Cγ.tren TRen.listMotive := by
                            simp only [Cγ, Ty.tsubst_tren, Ty.tren_tsubst, TSub.lift2_comp_listMotive]
                          have h := hSub2.lift hΔ2 (C.tren TRen.listMotive) (by rw [hCmSub]; exact hCm')
                          simpa only [hCmSub, TSub.lift3] using h
                        have h0 := hCTy_A.tsubst (.snoc hΔ2 hCm') hSub3
                        have hListStep : (C.tsubst TSub.listStep).tsubst (TSub.lift3 γ) = Cγ.tsubst TSub.listStep := by
                          simp only [Cγ, Ty.tsubst_comp]; congr 1; funext x
                          refine Fin.cases rfl (fun j => ?_) x
                          simp only [TSub.comp, TSub.listStep, TSub.lift3, TSub.lift2, TSub.lift,
                            Fin.cases_succ, Tm.tsubst, Tm.tsubst_tren, Tm.tren_comp]
                          exact (Tm.tsubst_ofRen (TRen.shift ∘ TRen.shift ∘ TRen.shift) (γ j)).symm
                        rw [hListStep] at h0; exact h0
                      have hRelZ : ExtRelSh S (C'γ.tsubst1 .nil) z' (eraseShape C') (some T) (irZ.eval ρ) := by
                        have h0 := lowerRes_ir_extRelSh hSZ hirZ hρ
                        rw [hSZ.sh_some, ty_tsubst_tsubst1] at h0; exact h0
                      have hRelScr0 := lowerRes_ir_extRelSh hSScr hirScr hρ
                      rw [hSScr.sh_none hRty nofun] at hRelScr0
                      have hRelScr := ExtRelSh.conv (hListEq.sym.tsubst .nil hSub) hRelScr0
                      simp only [OptIRExpr.eval, IRExpr.eval, Tm.tsubst, ty_tsubst_tsubst1]
                      have hInd : ∀ (ys : List (eA.getD .unit).denote) (w : Tm 0 0),
                          HasType S [] .nil w (.list (A.tsubst γ)) →
                          ExtRelList S (A.tsubst γ) (fun h x =>
                            match (eraseShape A).toIR with
                            | none => eA.getD .unit = .unit ∧ HasType S [] .nil h (A.tsubst γ)
                            | some T' => ∃ heq : T' = eA.getD .unit,
                                ExtRelSh S (A.tsubst γ) h (eraseShape A) (some T') (heq ▸ x)) w ys →
                          ExtRelSh S (C'γ.tsubst1 w) (.listRec Cγ z' c' w) (eraseShape C') (some T)
                            (listFoldHost (irZ.eval ρ) (fun h t ih => irC.eval (ih, t, h, ρ)) ys) := by
                        intro ys
                        induction ys with
                        | nil =>
                            intro w hw hweq
                            have hCeq := (TyEq.tsubst1_cong .nil hCγ hw hweq).sym
                            have hC'eq := (TyEq.tsubst1_cong .nil hC'γ hw hweq).sym
                            have hRecTy : HasType S [] .nil (.listRec Cγ z' c' w) (C'γ.tsubst1 w) :=
                              .conv (.listRec hA' hCγ hz' hc' hw) (hCC'γ.tsubst1 .nil hw)
                            have hRecEq : TmEq S [] .nil (.listRec Cγ z' c' w) z' (C'γ.tsubst1 w) :=
                              ((TmEq.listRec_cong hA' hCγ (.refl hCγ) (.refl hz') (.refl hc') hweq).trans
                                ((TmEq.listRec_nil hA' hCγ hz' hc').conv hCeq)).conv (hCC'γ.tsubst1 .nil hw)
                            exact ExtRelSh.expand hSig hRecTy hRecEq (ExtRelSh.conv hC'eq hRelZ)
                        | cons y yr ihy =>
                            intro w hw ⟨hdTm, tlTm, hweq, hhdRel, htlRel⟩
                            have hConsTy := (hweq.hasTypes hSig).2
                            obtain ⟨_, _, hhd0, htl0, hLEq⟩ := hConsTy.inv_cons hSig
                            have hhdTy : HasType S [] .nil hdTm (A.tsubst γ) := .conv hhd0 hLEq.list_inj
                            have htlTy : HasType S [] .nil tlTm (.list (A.tsubst γ)) := .conv htl0 hLEq
                            have hIH := ihy tlTm htlTy htlRel
                            let ihVal := listFoldHost (irZ.eval ρ) (fun h t ih => irC.eval (ih, t, h, ρ)) yr
                            let ihTm := Tm.listRec Cγ z' c' tlTm
                            let γ1 : TSub 0 0 (n + 1) := TSub.cons hdTm γ
                            let γ2 : TSub 0 0 (n + 2) := TSub.cons tlTm γ1
                            let γ3 : TSub 0 0 (n + 3) := TSub.cons ihTm γ2
                            have hTlExt : ExtRelSh S (.list (A.tsubst γ)) tlTm (.list (eraseShape A))
                                (some (.list (eA.getD .unit))) yr :=
                              ⟨htlTy, A.tsubst γ, .refl (.list hA'), htlRel⟩
                            have hCeq := (TyEq.tsubst1_cong .nil hCγ hw hweq).sym
                            have hC'eq := (TyEq.tsubst1_cong .nil hC'γ hw hweq).sym
                            have hRecTy : HasType S [] .nil (.listRec Cγ z' c' w) (C'γ.tsubst1 w) :=
                              .conv (.listRec hA' hCγ hz' hc' hw) (hCC'γ.tsubst1 .nil hw)
                            have hRecEq : TmEq S [] .nil (.listRec Cγ z' c' w) (c'.tsubst3 hdTm tlTm ihTm)
                                (C'γ.tsubst1 w) :=
                              ((TmEq.listRec_cong hA' hCγ (.refl hCγ) (.refl hz') (.refl hc') hweq).trans
                                ((TmEq.listRec_cons hA' hCγ hz' hc' hhdTy htlTy).conv hCeq)).conv
                                (hCC'γ.tsubst1 .nil hw)
                            rw [listFoldHost_cons]
                            cases eA with
                            | some tA' =>
                                simp only [lowerListBranch, Option.getD_some] at hirC y yr ihy ihVal ⊢
                                obtain ⟨rC, hrC, hExC⟩ := except_ok_bind hirC
                                have hLA : eraseTyOpt (.list A.tshift) = some (.list tA') := by
                                  simp only [eraseTyOpt, eraseShape, EShape.toIR, eraseShape_tshift]
                                  rw [show (eraseShape A).toIR = some tA' from hEAeq.symm]; rfl
                                have hCmIr : eraseTyOpt (C'.tren TRen.listMotive) = some T := by
                                  rw [eraseTyOpt_tren]; exact hECeq.symm
                                let ec1 := ECtx.keep hEAeq.symm ec
                                let ec2 := ECtx.keep hLA ec1
                                let ec3 := ECtx.keep hCmIr ec2
                                have hSC := ihSub ec3 c (some ⟨C'.tsubst TSub.listStep, eraseShape C'⟩) hCTy_A'
                                  (.subst hSig _ _) hrC
                                rw [show (eraseShape A).toIR = some tA' from hEAeq.symm] at hhdRel
                                obtain ⟨_, hhdExt⟩ := hhdRel
                                have hSub1 : SubExtRel S ec1 γ1 (y, ρ) := by
                                  refine ⟨?_, ?_⟩
                                  · simp only [γ1, TSub.cons, Fin.cases_zero, tsub_cons_tail]; exact hhdExt
                                  · rw [tsub_cons_tail]; exact hρ
                                have hSub2 : SubExtRel S ec2 γ2 (yr, y, ρ) := by
                                  refine ⟨?_, ?_⟩
                                  · simp only [γ2, TSub.cons, Fin.cases_zero, tsub_cons_tail,
                                      Ty.tsubst, ty_tshift_tsubst_tail, eraseShape, eraseShape_tshift]
                                    exact hTlExt
                                  · rw [tsub_cons_tail]; exact hSub1
                                have hSub3 : SubExtRel S ec3 γ3 (ihVal, yr, y, ρ) := by
                                  refine ⟨?_, ?_⟩
                                  · simp only [γ3, γ2, γ1, TSub.cons, Fin.cases_zero, tsub_cons_tail,
                                      ty_tren_listMotive_cons2, eraseShape_tren]
                                    exact hIH
                                  · rw [tsub_cons_tail]; exact hSub2
                                have hStepRel := lowerRes_ir_extRelSh hSC hExC hSub3
                                rw [hSC.sh_some, tm_tsubst_cons3, ty_tsubst_listStep_cons3] at hStepRel
                                exact ExtRelSh.expand hSig hRecTy hRecEq (ExtRelSh.conv hC'eq hStepRel)
                            | none =>
                                simp only [lowerListBranch, Option.getD_none] at hirC y yr ihy ihVal ⊢
                                obtain ⟨rC, hrC, h5⟩ := except_ok_bind hirC
                                obtain ⟨irC0, hExC, h6⟩ := except_ok_bind h5
                                injection h6 with hCeqIr; subst hCeqIr
                                have hLA : eraseTyOpt (.list A.tshift) = some (.list .unit) := by
                                  simp only [eraseTyOpt, eraseShape, EShape.toIR, eraseShape_tshift]
                                  rw [show (eraseShape A).toIR = none from hEAeq.symm]; rfl
                                have hCmIr : eraseTyOpt (C'.tren TRen.listMotive) = some T := by
                                  rw [eraseTyOpt_tren]; exact hECeq.symm
                                let ec1 := ECtx.drop hEAeq.symm ec
                                let ec2 := ECtx.keep hLA ec1
                                let ec3 := ECtx.keep hCmIr ec2
                                have hSC := ihSub ec3 c (some ⟨C'.tsubst TSub.listStep, eraseShape C'⟩) hCTy_A'
                                  (.subst hSig _ _) hrC
                                have hSub1 : SubExtRel S ec1 γ1 ρ := by
                                  refine ⟨?_, ?_⟩
                                  · simp only [γ1, TSub.cons, Fin.cases_zero, tsub_cons_tail]; exact hhdTy
                                  · rw [tsub_cons_tail]; exact hρ
                                have hSub2 : SubExtRel S ec2 γ2 (yr, ρ) := by
                                  refine ⟨?_, ?_⟩
                                  · simp only [γ2, TSub.cons, Fin.cases_zero, tsub_cons_tail,
                                      Ty.tsubst, ty_tshift_tsubst_tail, eraseShape, eraseShape_tshift]
                                    exact hTlExt
                                  · rw [tsub_cons_tail]; exact hSub1
                                have hSub3 : SubExtRel S ec3 γ3 (ihVal, yr, ρ) := by
                                  refine ⟨?_, ?_⟩
                                  · simp only [γ3, γ2, γ1, TSub.cons, Fin.cases_zero, tsub_cons_tail,
                                      ty_tren_listMotive_cons2, eraseShape_tren]
                                    exact hIH
                                  · rw [tsub_cons_tail]; exact hSub2
                                have hStepRel := lowerRes_ir_extRelSh hSC hExC hSub3
                                rw [hSC.sh_some, tm_tsubst_cons3, ty_tsubst_listStep_cons3] at hStepRel
                                have hRenEval : (irC0.rename (IRRen.lift (IRRen.lift (fun m => .there m)))).eval
                                    (ihVal, yr, y, ρ) = irC0.eval (ihVal, yr, ρ) := by
                                  refine irC0.eval_rename _ (fun {B} m => ?_)
                                  cases m with
                                  | here => rfl
                                  | there m =>
                                      cases m with
                                      | here => rfl
                                      | there m => rfl
                                change ExtRelSh S (C'γ.tsubst1 w) (.listRec Cγ z' c' w) (eraseShape C') (some T)
                                  ((irC0.rename (IRRen.lift (IRRen.lift (fun m => .there m)))).eval (ihVal, yr, y, ρ))
                                rw [hRenEval]
                                exact ExtRelSh.expand hSig hRecTy hRecEq (ExtRelSh.conv hC'eq hStepRel)
                      exact hInd (irScr.eval ρ) (scr.tsubst γ) hRelScr.hasType (ExtRelSh.elim_list hRelScr)
  | .s1Rec C b l x =>
      simp only [lowerTmWith.lowerBody] at hB
      cases hwh : extWhnfTm normFuel S Γ (.s1Rec C b l x) with
      | none => rw [hwh] at hB; cases hB
      | some t' =>
          rw [hwh] at hB
          by_cases heq : t' = .s1Rec C b l x
          · simp [heq] at hB
          · simp only [heq, ↓reduceIte] at hB
            exact hVia (extWhnfTm_sound hSig ht_b hwh).1 hB
  | .truncRec C f sq x =>
      simp only [lowerTmWith.lowerBody] at hB
      cases hwh : extWhnfTm normFuel S Γ (.truncRec C f sq x) with
      | none => rw [hwh] at hB; cases hB
      | some t' =>
          rw [hwh] at hB
          by_cases heq : t' = .truncRec C f sq x
          · simp [heq] at hB
          · simp only [heq, ↓reduceIte] at hB
            exact hVia (extWhnfTm_sound hSig ht_b hwh).1 hB
  | .idRec A a0 C dTerm e =>
      simp only [lowerTmWith.lowerBody] at hB
      cases hwh : extWhnfTm normFuel S Γ (.idRec A a0 C dTerm e) with
      | none => rw [hwh] at hB; cases hB
      | some t' =>
          rw [hwh] at hB
          by_cases heq : t' = .idRec A a0 C dTerm e
          · simp [heq] at hB
          · simp only [heq, ↓reduceIte] at hB
            exact hVia (extWhnfTm_sound hSig ht_b hwh).1 hB
  | .quotRec C f eq tr x =>
      simp only [lowerTmWith.lowerBody] at hB
      cases hwh : extWhnfTm normFuel S Γ (.quotRec C f eq tr x) with
      | none => rw [hwh] at hB; cases hB
      | some t' =>
          rw [hwh] at hB
          by_cases heq : t' = .quotRec C f eq tr x
          · simp [heq] at hB
          · simp only [heq, ↓reduceIte] at hB
            exact hVia (extWhnfTm_sound hSig ht_b hwh).1 hB
  | .pushoutRec M fl fr fg x =>
      simp only [lowerTmWith.lowerBody] at hB
      cases hwh : extWhnfTm normFuel S Γ (.pushoutRec M fl fr fg x) with
      | none => rw [hwh] at hB; cases hB
      | some t' =>
          rw [hwh] at hB
          by_cases heq : t' = .pushoutRec M fl fr fg x
          · simp [heq] at hB
          · simp only [heq, ↓reduceIte] at hB
            exact hVia (extWhnfTm_sound hSig ht_b hwh).1 hB
  | .coeHit A r r' b =>
      simp only [lowerTmWith.lowerBody] at hB
      cases hwh : extWhnfTm normFuel S Γ (.coeHit A r r' b) with
      | none => rw [hwh] at hB; cases hB
      | some t' =>
          rw [hwh] at hB
          by_cases heq : t' = .coeHit A r r' b
          · simp [heq] at hB
          · simp only [heq, ↓reduceIte] at hB
            exact hVia (extWhnfTm_sound hSig ht_b hwh).1 hB
  | .cEmpty _ | .cUnit _ | .cBool _ | .cNat _ | .cU _ _
  | .cSum _ _ | .cPi _ _ | .cSigma _ _ | .cPathP _ _ _ | .cGlue _ _ _ _
  | .lift _ | .cList _ | .base | .loop _ | .cS1 _
  | .inTrunc _ | .squash _ _ _ | .cTrunc _
  | .idIn _ _ | .cId _ _ _
  | .quotIn _ | .quotEq _ _ _ _ | .quotTrunc _ _ _ _ _ _ | .cQuot _ _
  | .inlP _ | .inrP _ | .glueP _ _ _ _ | .cPushout _ _ _ _ _ =>
      simp [lowerTmWith.lowerBody] at hB

theorem lowerTm_sound {S : Sig} (hSig : SigWf S) (liftBool fin : Bool)
    (hAx : fin = true → S.hasAxiom = false) :
    ∀ (fuel : Nat) {tr : Trail} {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy}
      {ec : ECtx n Γ irΓ} {t : Tm 0 n} {T_true : Ty 0 n} {exp : Option (Expected n)}
      {res : LowerRes n irΓ},
      HasType S [] Γ t T_true → ExpectedOk S Γ T_true exp →
      lowerTm liftBool fin fuel S tr ec t exp = .ok res →
      LowerSound S ec t T_true exp res
  | 0, _, _, _, _, _, _, _, _, _, _, _, h => by cases h
  | fuel + 1, _, _, _, _, ec, _, _, exp, _, ht, hExp, h => by
      unfold lowerTm at h
      split at h
      · cases h
      · exact lowerTmWith_sound hSig liftBool fin hAx (fuel + 1)
          (fun ht' hExp' h' => lowerTm_sound hSig liftBool fin hAx fuel ht' hExp' h') ec exp ht hExp (mapError_ok h)


end Feijoa.Extract
