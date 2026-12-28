import Feijoa.Extract.Residualize.Lower

namespace Feijoa.Extract

open Feijoa.Syntax
open Feijoa.Rules

/-! ## 7. Soundness Proof (`lowerTmWith_sound`, `lowerTm_sound`) -/

theorem tm_dshift_tsubst_dshift {d m n : Nat} (γ : TSub d m n) (t : Tm d n) :
    t.dshift.tsubst (TSub.dshift γ) = (t.tsubst γ).dshift := by
  rw [Tm.dshift, Tm.dshift, Tm.tsubst_dsubst_comm]; rfl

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

set_option maxHeartbeats 400000 in
/-- One step of the lowering is sound. The extractor lowers `t'`, which is the term `t` with some tubes
    dropped (`TmFills`), and the conclusion is about `t` itself. -/
theorem lowerTmWith_sound {S : Sig} (hSig : SigWf S)
    (liftBool : Bool) (normFuel : Nat)
    {lowerNext : List DeclId → {n : Nat} → {Γ : Ctx 0 n} → {irΓ : List IRTy} →
      ECtx n Γ irΓ → Tm 0 n → Option (Ty 0 n) → Except ExtractErr (LowerRes n irΓ)}
    (ihNext : ∀ {ch : List DeclId} {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy}
      {ec : ECtx n Γ irΓ} {t t' : Tm 0 n} {T_true : Ty 0 n} {exp : Option (Ty 0 n)}
      {res : LowerRes n irΓ},
      TmFills False t t' → HasType S [] Γ t T_true → (∀ E, exp = some E → T_true = E) →
      lowerNext ch ec t' exp = .ok res → LowerSound S ec t T_true exp res)
    {chain : List DeclId} {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy}
    (ec : ECtx n Γ irΓ) {t t' : Tm 0 n} {T_true : Ty 0 n} (exp : Option (Ty 0 n))
    {res : LowerRes n irΓ} (hf : TmFills False t t')
    (ht : HasType S [] Γ t T_true) (hExp : ∀ E, exp = some E → T_true = E)
    (h : lowerTmWith liftBool normFuel lowerNext S chain ec t' exp = .ok res) :
    LowerSound S ec t T_true exp res := by
  let ihSub : ∀ {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy}
      (ec : ECtx n Γ irΓ) (t : Tm 0 n) {t' : Tm 0 n} {T_true : Ty 0 n} (exp : Option (Ty 0 n))
      {res : LowerRes n irΓ},
      HasType S [] Γ t T_true → (∀ E, exp = some E → T_true = E) →
      lowerNext chain ec t' exp = .ok res → (hf : TmFills False t t' := by assumption) →
      LowerSound S ec t T_true exp res :=
    fun {_ _ _} _ _ {_ _} _ {_} ht' hExp' h' hf' => ihNext hf' ht' hExp' h'
  -- Step 1: peel the top-level expected-type normalization + erasure short-circuit.
  suffices hBody : ∀ {T_b : Ty 0 n} (exp_b : Option (Ty 0 n)),
      HasType S [] Γ t T_b →
      (∀ E, exp_b = some E → T_b = E ∧ E.isF2Skeleton = true) →
      lowerTmWith.lowerBody liftBool normFuel lowerNext S chain ec t' exp_b = .ok res →
      LowerSound S ec t T_b exp_b res by
    unfold lowerTmWith at h
    cases exp with
    | none => exact hBody none ht (fun _ h0 => nomatch h0) h
    | some E =>
        dsimp only at h
        have hTE := hExp E rfl; subst T_true
        cases hNormE : extNormTy normFuel S E with
        | none => rw [hNormE] at h; cases h
        | some E' =>
            rw [hNormE] at h; dsimp only at h
            obtain ⟨hEE', _⟩ := extNormTy_sound hSig (.refl _) hNormE (ht.tyWf hSig)
            have htE' : HasType S [] Γ t E' := .conv ht hEE'
            cases hErE : eraseCoreTy E' with
            | error err => rw [hErE] at h; cases h
            | ok eE =>
                cases eE with
                | none =>
                    rw [hErE] at h; injection h with hr; subst hr
                    refine ⟨eraseCoreTy_ok_eq hErE, hEE'.sym, ?_, ?_⟩
                    · intro E0 hEq hf2
                      injection hEq with hEq; subst hEq
                      have hid := extNormTy_id_of_f2 normFuel S hf2
                      rw [hid] at hNormE; injection hNormE with he; exact he.symm
                    · intro γ ρ hρ
                      exact extRelSh_erased (eraseCoreTy_ok_eq hErE).symm (htE'.tsubst .nil hρ.subValid)
                | some _ =>
                    rw [hErE] at h
                    have hf2E' := eraseCoreTy_ok_f2 hErE
                    obtain ⟨hIr, hRTy, hRExp, hRRel⟩ :=
                      hBody (some E') htE' (fun _ h0 => by cases h0; exact ⟨rfl, hf2E'⟩) h
                    refine ⟨hIr, hRTy.trans hEE'.sym, ?_, hRRel⟩
                    intro E0 hEq hf2
                    injection hEq with hEq; subst hEq
                    have hid := extNormTy_id_of_f2 normFuel S hf2
                    rw [hid] at hNormE; injection hNormE with he; subst he
                    exact hRExp E rfl hf2
  intro T_b exp_b ht_b hExp_b hB
  have hExpOnly : ∀ E, exp_b = some E → T_b = E := fun E h0 => (hExp_b E h0).1
  match t' with
  | .var x =>
      cases hf
      simp only [lowerTmWith.lowerBody, Ctx.lookupFast_eq] at hB
      have hInv := ht_b.inv_var hSig
      cases hL : ec.lookup x with
      | erased hEr =>
          rw [hL] at hB
          refine finishLower_sound hSig exp_b hExpOnly ⟨hEr.symm, hInv, (fun _ h _ => nomatch h), ?_⟩ hB
          intro γ ρ hρ
          have hLk := hρ.lookup_sound ec x
          rw [hL] at hLk
          exact extRelSh_erased hEr hLk
      | kept T hEr m =>
          rw [hL] at hB
          refine finishLower_sound hSig exp_b hExpOnly ⟨hEr.symm, hInv, (fun _ h _ => nomatch h), ?_⟩ hB
          intro γ ρ hρ
          have hLk := hρ.lookup_sound ec x
          rw [hL] at hLk
          exact hLk
  | .const c ls =>
      cases hf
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
                  cases hNormA : extNormTy normFuel S (A.lsubst ls) with
                  | none => rw [hNormA] at hB; cases hB
                  | some A' =>
                      rw [hNormA] at hB; dsimp only at hB
                      have hBodyTy : HasType S [] .nil (body.lsubst ls) (A.lsubst ls) :=
                        (sigWf_lookup_def hSig hc).2.2.lsubst ls
                      obtain ⟨hAA', _⟩ := extNormTy_sound hSig (.refl _) hNormA (hBodyTy.tyWf hSig)
                      have hBodyTy' : HasType S [] .nil (body.lsubst ls) A' := .conv hBodyTy hAA'
                      have hTyEq' : TyEq S [] Γ (A'.closedShift (d := 0) (n := n)) T_b :=
                        (tyEq_closedShift ht_b.ctxWf hAA'.sym).trans hTyEq
                      cases hA : eraseCoreTy A' with
                      | error err => rw [hA] at hB; cases hB
                      | ok eA =>
                          cases eA with
                          | none =>
                              rw [hA] at hB
                              have hErShift : eraseTyOpt (A'.closedShift (d := 0) (n := n)) = none := by
                                rw [eraseTyOpt_closedShift]; exact (eraseCoreTy_ok_eq hA).symm
                              refine finishLower_sound hSig exp_b hExpOnly
                                ⟨hErShift.symm, hTyEq', (fun _ h _ => nomatch h), ?_⟩ hB
                              intro γ ρ hρ
                              have hConstA' : HasType S [] Γ (.const c ls) (A'.closedShift (d := 0) (n := n)) :=
                                .conv (.const ht_b.ctxWf hc hlen) (tyEq_closedShift ht_b.ctxWf hAA')
                              exact extRelSh_erased hErShift (hConstA'.tsubst .nil hρ.subValid)
                          | some T =>
                              rw [hA] at hB
                              obtain ⟨rBody, hrBody, hFin⟩ := except_ok_bind hB
                              obtain ⟨hBodyIr, _, hBodyTyEq, hBodyRel⟩ :=
                                ihNext (.refl _) hBodyTy' (fun _ h => by cases h; rfl) hrBody
                              have hBodyEqA : rBody.ty = A' := hBodyTyEq A' rfl (eraseCoreTy_ok_f2 hA)
                              have hIrShift : rBody.irTy = eraseTyOpt (A'.closedShift (d := 0) (n := n)) := by
                                rw [eraseTyOpt_closedShift, ← hBodyEqA]; exact hBodyIr
                              refine finishLower_sound hSig exp_b hExpOnly
                                ⟨hIrShift, hTyEq', (fun _ h _ => nomatch h), ?_⟩ hFin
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
                              rw [hBodyEqA, Ty.tsubst_id, Tm.tsubst_id] at hbr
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
                              exact ExtRelSh.expand hSig hcTy (.single (.const_def hc hlen)) hdelta hbr
  | .emptyRec _ _ => simp [lowerTmWith.lowerBody] at hB
  | .tt =>
      cases hf
      simp only [lowerTmWith.lowerBody] at hB
      refine finishLower_sound hSig exp_b hExpOnly
        ⟨rfl, (hasType_inv_ground ht_b).1 rfl, (fun _ h _ => nomatch h), ?_⟩ hB
      intro γ ρ _
      exact ⟨.tt .nil, .refl (.unit .nil), .refl, .refl (.tt .nil)⟩
  | .true =>
      cases hf
      simp only [lowerTmWith.lowerBody] at hB
      refine finishLower_sound hSig exp_b hExpOnly
        ⟨rfl, (hasType_inv_ground ht_b).2.1 rfl, (fun _ h _ => nomatch h), ?_⟩ hB
      intro γ ρ _
      exact ⟨.true .nil, .refl (.bool .nil), .refl, .refl (.true .nil)⟩
  | .false =>
      cases hf
      simp only [lowerTmWith.lowerBody] at hB
      refine finishLower_sound hSig exp_b hExpOnly
        ⟨rfl, (hasType_inv_ground ht_b).2.2.1 rfl, (fun _ h _ => nomatch h), ?_⟩ hB
      intro γ ρ _
      exact ⟨.false .nil, .refl (.bool .nil), .refl, .refl (.false .nil)⟩
  | .zero =>
      cases hf
      simp only [lowerTmWith.lowerBody] at hB
      refine finishLower_sound hSig exp_b hExpOnly
        ⟨rfl, (hasType_inv_ground ht_b).2.2.2 rfl, (fun _ h _ => nomatch h), ?_⟩ hB
      intro γ ρ _
      exact ⟨.zero .nil, .refl (.nat .nil), .zero .refl, .refl (.zero .nil)⟩
  | .natLit k =>
      cases hf
      simp only [lowerTmWith.lowerBody] at hB
      refine finishLower_sound hSig exp_b hExpOnly
        ⟨rfl, ht_b.inv_natLit hSig, (fun _ h _ => nomatch h), ?_⟩ hB
      intro γ ρ _
      exact ⟨.natLit k .nil, .refl (.nat .nil), BigEval.natLit k, natLit_tmEq_reifyNat k⟩
  | .succ up =>
      cases hf with
      | @unOp _ _ _ _ u _ hfu =>
      simp only [lowerTmWith.lowerBody] at hB
      obtain ⟨rU, hrU, h1⟩ := except_ok_bind hB
      obtain ⟨irU, hirU, hFin⟩ := except_ok_bind h1
      obtain ⟨hu, hTyEq⟩ := ht_b.inv_succ hSig
      have hSU := ihSub ec u (some .nat) hu (fun _ h => by cases h; rfl) hrU
      refine finishLower_sound hSig exp_b hExpOnly ⟨rfl, hTyEq, (fun _ h _ => nomatch h), ?_⟩ hFin
      intro γ ρ hρ
      have hRelU := lowerRes_ir_extRelSh hSU hirU hρ
      rw [hSU.2.2.1 .nat rfl rfl] at hRelU
      exact ⟨.succ hRelU.1, .refl (.nat .nil), .succ .refl hRelU.2.2.1, .succ_cong hRelU.2.2.2⟩
  | .boolRec Cp scrp u0p u1p =>
      cases hf with
      | @boolRec _ _ _ C _ scr _ u0 _ u1 _ hfC hfscr hfu0 hfu1 =>
      simp only [lowerTmWith.lowerBody, Ty.tsubst1Fast_eq] at hB
      obtain ⟨hCwf, hScrTy, h0Ty, h1Ty, hTyEq⟩ := ht_b.inv_boolRec hSig
      cases hNormC : extNormTy normFuel S Cp with
      | none => rw [hNormC] at hB; cases hB
      | some C' =>
          rw [hNormC] at hB; dsimp only at hB
          obtain ⟨hCC', hC'wf⟩ := extNormTy_sound hSig hfC hNormC hCwf
          have h0Ty' : HasType S [] Γ u0 (C'.tsubst1 .true) :=
            .conv h0Ty (hCC'.tsubst1 ht_b.ctxWf (.true ht_b.ctxWf))
          have h1Ty' : HasType S [] Γ u1 (C'.tsubst1 .false) :=
            .conv h1Ty (hCC'.tsubst1 ht_b.ctxWf (.false ht_b.ctxWf))
          have hTyEq' : TyEq S [] Γ (C'.tsubst1 scr) T_b :=
            (hCC'.sym.tsubst1 ht_b.ctxWf hScrTy).trans hTyEq
          obtain ⟨eC, hEC, h1⟩ := except_ok_bind hB
          have hECeq := eraseCoreTy_ok_eq hEC
          have hC'f2 := eraseCoreTy_ok_f2 hEC
          cases eC with
          | none =>
              have hEr : eraseTyOpt (C'.tsubst1 scr) = none := by rw [eraseTyOpt_tsubst1]; exact hECeq.symm
              refine finishLower_sound hSig exp_b hExpOnly (.retype1 hSig hC'wf hScrTy hfscr
                ⟨hEr.symm, hTyEq', (fun _ h _ => nomatch h), ?_⟩) h1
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
              have hSScr := ihSub ec scr (some .bool) hScrTy
                (fun _ h => by cases h; rfl) hrScr
              have hS0 := ihSub ec u0 (some (C'.tsubst1 .true)) h0Ty'
                (fun _ h => by cases h; rfl) hr0
              have hS1 := ihSub ec u1 (some (C'.tsubst1 .false)) h1Ty'
                (fun _ h => by cases h; rfl) hr1
              refine finishLower_sound hSig exp_b hExpOnly (.retype1 hSig hC'wf hScrTy hfscr
                ⟨by rw [eraseTyOpt_tsubst1]; exact hECeq, hTyEq', (fun _ h _ => nomatch h), ?_⟩) hFin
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
              rw [hSScr.2.2.1 .bool rfl rfl] at hRelScr
              have hRel0 := lowerRes_ir_extRelSh hS0 hir0 hρ
              rw [hS0.2.2.1 (C'.tsubst1 .true) rfl (by rw [isF2Skeleton_tsubst]; exact hC'f2),
                eraseShape_tsubst1] at hRel0
              have hRel1 := lowerRes_ir_extRelSh hS1 hir1 hρ
              rw [hS1.2.2.1 (C'.tsubst1 .false) rfl (by rw [isF2Skeleton_tsubst]; exact hC'f2),
                eraseShape_tsubst1] at hRel1
              rw [ty_tsubst_tsubst1] at hRel0 hRel1 ⊢
              rw [eraseShape_tsubst1]
              have hTerm : HasType S [] .nil
                  (.boolRec (C.tsubst (TSub.lift γ)) (scr.tsubst γ) (u0.tsubst γ) (u1.tsubst γ))
                  ((C'.tsubst (TSub.lift γ)).tsubst1 (scr.tsubst γ)) :=
                .conv (.boolRec hCγ hScr' h0' h1') (hCC'γ.tsubst1 .nil hScr')
              simp only [OptIRExpr.eval, IRExpr.eval, Tm.tsubst]
              cases hb : irScr.eval ρ with
              | true =>
                  rw [hb] at hRelScr
                  simp only [↓reduceIte]
                  have hCeq := (TyEq.tsubst1_cong .nil hCγ hScr' hRelScr.2.2.2).sym
                  have hC'eq := (TyEq.tsubst1_cong .nil hC'γ hScr' hRelScr.2.2.2).sym
                  have hst : CSteps S
                      (.boolRec (C.tsubst (TSub.lift γ)) (scr.tsubst γ) (u0.tsubst γ) (u1.tsubst γ))
                      (u0.tsubst γ) :=
                    (CSteps.boolRec hRelScr.2.2.1).trans (.single .boolRec_true)
                  have hteq : TmEq S [] .nil
                      (.boolRec (C.tsubst (TSub.lift γ)) (scr.tsubst γ) (u0.tsubst γ) (u1.tsubst γ))
                      (u0.tsubst γ) ((C'.tsubst (TSub.lift γ)).tsubst1 (scr.tsubst γ)) :=
                    ((TmEq.boolRec_cong (.refl hCγ) hRelScr.2.2.2 (.refl h0') (.refl h1')).trans
                      ((TmEq.boolRec_true hCγ h0' h1').conv hCeq)).conv (hCC'γ.tsubst1 .nil hScr')
                  exact ExtRelSh.expand hSig hTerm hst hteq (ExtRelSh.conv hC'eq hRel0)
              | false =>
                  rw [hb] at hRelScr
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  have hCeq := (TyEq.tsubst1_cong .nil hCγ hScr' hRelScr.2.2.2).sym
                  have hC'eq := (TyEq.tsubst1_cong .nil hC'γ hScr' hRelScr.2.2.2).sym
                  have hst : CSteps S
                      (.boolRec (C.tsubst (TSub.lift γ)) (scr.tsubst γ) (u0.tsubst γ) (u1.tsubst γ))
                      (u1.tsubst γ) :=
                    (CSteps.boolRec hRelScr.2.2.1).trans (.single .boolRec_false)
                  have hteq : TmEq S [] .nil
                      (.boolRec (C.tsubst (TSub.lift γ)) (scr.tsubst γ) (u0.tsubst γ) (u1.tsubst γ))
                      (u1.tsubst γ) ((C'.tsubst (TSub.lift γ)).tsubst1 (scr.tsubst γ)) :=
                    ((TmEq.boolRec_cong (.refl hCγ) hRelScr.2.2.2 (.refl h0') (.refl h1')).trans
                      ((TmEq.boolRec_false hCγ h0' h1').conv hCeq)).conv (hCC'γ.tsubst1 .nil hScr')
                  exact ExtRelSh.expand hSig hTerm hst hteq (ExtRelSh.conv hC'eq hRel1)
  | .natRec Cp zp sp scrp =>
      cases hf with
      | @natRec _ _ _ C _ z _ s _ scr _ hfC hfz hfs hfscr =>
      simp only [lowerTmWith.lowerBody, Ty.tsubstFast_eq, FastTSub.toTSub] at hB
      obtain ⟨hCwf, hZTy, hSTy, hScrTy, hTyEq⟩ := ht_b.inv_natRec hSig
      cases hNormC : extNormTy normFuel S Cp with
      | none => rw [hNormC] at hB; cases hB
      | some C' =>
          rw [hNormC] at hB; dsimp only at hB
          obtain ⟨hCC', hC'wf⟩ := extNormTy_sound hSig hfC hNormC hCwf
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
              have hECeq := eraseCoreTy_ok_eq hC
              have hEr : eraseTyOpt (C'.tsubst1 scr) = none := by rw [eraseTyOpt_tsubst1]; exact hECeq.symm
              refine finishLower_sound hSig exp_b hExpOnly (.retype1 hSig hC'wf hScrTy hfscr
                ⟨hEr.symm, hTyEq', (fun _ h _ => nomatch h), ?_⟩) hB
              intro γ ρ hρ
              have hTerm' : HasType S [] Γ (.natRec C z s scr) (C'.tsubst1 scr) :=
                .conv (.natRec hCwf hZTy hSTy hScrTy) (hCC'.tsubst1 ht_b.ctxWf hScrTy)
              exact extRelSh_erased hEr (hTerm'.tsubst .nil hρ.subValid)
          · next T hC =>
              have hECeq := eraseCoreTy_ok_eq hC
              have hC'f2 := eraseCoreTy_ok_f2 hC
              obtain ⟨rScr, hrScr, h1⟩ := except_ok_bind hB
              obtain ⟨irScr, hirScr, h2⟩ := except_ok_bind h1
              obtain ⟨rZ, hrZ, h3⟩ := except_ok_bind h2
              obtain ⟨irZ, hirZ, h4⟩ := except_ok_bind h3
              obtain ⟨rS, hrS, h5⟩ := except_ok_bind h4
              obtain ⟨irS, hirS, hFin⟩ := except_ok_bind h5
              let ec1 : ECtx (n + 1) (.snoc Γ .nat) (.nat :: irΓ) := .keep rfl ec
              let ec2 : ECtx (n + 2) (.snoc (.snoc Γ .nat) C') (T :: .nat :: irΓ) :=
                .keep hECeq.symm ec1
              have hSScr := ihSub ec scr (some .nat) hScrTy
                (fun _ h => by cases h; rfl) hrScr
              have hSZ := ihSub ec z (some (C'.tsubst1 .zero)) hZTy'
                (fun _ h => by cases h; rfl) hrZ
              have hSS := ihSub ec2 s (some (C'.tsubst TSub.natStep)) hSTy'
                (fun _ h => by cases h; rfl) hrS
              refine finishLower_sound hSig exp_b hExpOnly (.retype1 hSig hC'wf hScrTy hfscr
                ⟨by rw [eraseTyOpt_tsubst1]; exact hECeq, hTyEq', (fun _ h _ => nomatch h), ?_⟩) hFin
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
                rw [hSZ.2.2.1 (C'.tsubst1 .zero) rfl (by rw [isF2Skeleton_tsubst]; exact hC'f2),
                  eraseShape_tsubst1, ty_tsubst_tsubst1] at h0; exact h0
              have hRelScr := lowerRes_ir_extRelSh hSScr hirScr hρ
              rw [hSScr.2.2.1 .nat rfl rfl] at hRelScr
              simp only [OptIRExpr.eval, IRExpr.eval, Tm.tsubst, ty_tsubst_tsubst1, eraseShape_tsubst1]
              have hInd : ∀ (k : Nat) (w : Tm 0 0),
                  HasType S [] .nil w .nat → BigEval S .nat w (reifyNat k) →
                  ExtRelSh S (C'γ.tsubst1 w) (.natRec Cγ z' s' w) (eraseShape C') (some T)
                    (natFoldHost (irZ.eval ρ) (fun k' ih => irS.eval (ih, k', ρ)) k) := by
                intro k
                induction k with
                | zero =>
                    intro w hw hbw
                    cases hbw with
                    | zero hst =>
                        have hweq := (hst.preserves hSig hw).1
                        have hCeq := (TyEq.tsubst1_cong .nil hCγ hw hweq).sym
                        have hC'eq := (TyEq.tsubst1_cong .nil hC'γ hw hweq).sym
                        have hRecTy : HasType S [] .nil (.natRec Cγ z' s' w) (C'γ.tsubst1 w) :=
                          .conv (.natRec hCγ hz' hs' hw) (hCC'γ.tsubst1 .nil hw)
                        have hRecSt : CSteps S (.natRec Cγ z' s' w) z' :=
                          (CSteps.natRec hst).trans (.single .natRec_zero)
                        have hRecEq : TmEq S [] .nil (.natRec Cγ z' s' w) z' (C'γ.tsubst1 w) :=
                          ((TmEq.natRec_cong hCγ (.refl hCγ) (.refl hz') (.refl hs') hweq).trans
                            ((TmEq.natRec_zero hCγ hz' hs').conv hCeq)).conv (hCC'γ.tsubst1 .nil hw)
                        exact ExtRelSh.expand hSig hRecTy hRecSt hRecEq (ExtRelSh.conv hC'eq hRelZ)
                | succ k ihk =>
                    intro w hw hbw
                    cases hbw with
                    | @succ _ u _ hst hbu =>
                        obtain ⟨hweq, htsucc⟩ := hst.preserves hSig hw
                        obtain ⟨hu, _⟩ := htsucc.inv_succ hSig
                        have hueq := hbu.tmEq_nat hSig hu
                        have hRelU : ExtRelSh S .nat u .nat (some .nat) k :=
                          ⟨hu, .refl (.nat .nil), hbu, hueq⟩
                        have hIH := ihk u hu hbu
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
                        rw [hSS.2.2.1 (C'.tsubst TSub.natStep) rfl (by rw [isF2Skeleton_tsubst]; exact hC'f2),
                          eraseShape_tsubst, tm_tsubst_cons2, ty_tsubst_natStep_cons2] at hStepRel
                        rw [natFoldHost_succ]
                        have hCeq := (TyEq.tsubst1_cong .nil hCγ hw hweq).sym
                        have hC'eq := (TyEq.tsubst1_cong .nil hC'γ hw hweq).sym
                        have hRecTy : HasType S [] .nil (.natRec Cγ z' s' w) (C'γ.tsubst1 w) :=
                          .conv (.natRec hCγ hz' hs' hw) (hCC'γ.tsubst1 .nil hw)
                        have hRecSt : CSteps S (.natRec Cγ z' s' w) (s'.tsubst2 u ihTm) :=
                          (CSteps.natRec hst).trans (.single .natRec_succ)
                        have hRecEq : TmEq S [] .nil (.natRec Cγ z' s' w) (s'.tsubst2 u ihTm) (C'γ.tsubst1 w) :=
                          ((TmEq.natRec_cong hCγ (.refl hCγ) (.refl hz') (.refl hs') hweq).trans
                            ((TmEq.natRec_succ hCγ hz' hs' hu).conv hCeq)).conv (hCC'γ.tsubst1 .nil hw)
                        exact ExtRelSh.expand hSig hRecTy hRecSt hRecEq (ExtRelSh.conv hC'eq hStepRel)
              exact hInd (irScr.eval ρ) (scr.tsubst γ) hRelScr.1 hRelScr.2.2.1
  | .inl up =>
      cases hf with
      | @unOp _ _ _ _ u _ hfu =>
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
                  refine ⟨by simp only [eraseTyOpt, eraseShape, EShape.toIR]; rw [show (eraseShape A).toIR = none from hEAeq.symm, show (eraseShape B).toIR = eB from hEBeq.symm]; rfl,
                    .refl (ht_b.tyWf hSig), fun _ h _ => by cases h; rfl, ?_⟩
                  intro γ ρ hρ
                  have hInlTy := ht_b.tsubst .nil hρ.subValid
                  refine ⟨hInlTy, A.tsubst γ, B.tsubst γ, .refl (hInlTy.tyWf hSig),
                    u.tsubst γ, .refl, .refl hInlTy, ?_⟩
                  rw [show (eraseShape A).toIR = none from hEAeq.symm]
                  exact ⟨rfl, huA.tsubst .nil hρ.subValid⟩
              | some tA =>
                  obtain ⟨rU, hrU, h3⟩ := except_ok_bind h2
                  obtain ⟨irU, hirU, h4⟩ := except_ok_bind h3
                  injection h4 with hr; subst hr
                  have hSU := ihSub ec u (some A) huA
                    (fun _ h => by cases h; rfl) hrU
                  refine ⟨by simp only [eraseTyOpt, eraseShape, EShape.toIR]; rw [show (eraseShape A).toIR = some tA from hEAeq.symm, show (eraseShape B).toIR = eB from hEBeq.symm]; rfl,
                    .refl (ht_b.tyWf hSig), fun _ h _ => by cases h; rfl, ?_⟩
                  intro γ ρ hρ
                  have hInlTy := ht_b.tsubst .nil hρ.subValid
                  have hRelU := lowerRes_ir_extRelSh hSU hirU hρ
                  rw [hSU.2.2.1 A rfl (eraseCoreTy_ok_f2 hEA)] at hRelU
                  refine ⟨hInlTy, A.tsubst γ, B.tsubst γ, .refl (hInlTy.tyWf hSig),
                    u.tsubst γ, .refl, .refl hInlTy, ?_⟩
                  rw [show (eraseShape A).toIR = some tA from hEAeq.symm]
                  exact ⟨rfl, hRelU⟩
          | leaf _ | unOp _ _ | binder _ _ _ | pathP _ _ _ | el _ | glue _ _ _ _ | id _ _ _ | quot _ _ | pushout _ _ _ _ _ =>
              simp [lowerTmWith.lowerBody] at hB
  | .inr vp =>
      cases hf with
      | @unOp _ _ _ _ v _ hfv =>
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
                  refine ⟨by simp only [eraseTyOpt, eraseShape, EShape.toIR]; rw [show (eraseShape A).toIR = eA from hEAeq.symm, show (eraseShape B).toIR = none from hEBeq.symm]; rfl,
                    .refl (ht_b.tyWf hSig), fun _ h _ => by cases h; rfl, ?_⟩
                  intro γ ρ hρ
                  have hInrTy := ht_b.tsubst .nil hρ.subValid
                  refine ⟨hInrTy, A.tsubst γ, B.tsubst γ, .refl (hInrTy.tyWf hSig),
                    v.tsubst γ, .refl, .refl hInrTy, ?_⟩
                  rw [show (eraseShape B).toIR = none from hEBeq.symm]
                  exact ⟨rfl, hvB.tsubst .nil hρ.subValid⟩
              | some tB =>
                  obtain ⟨rV, hrV, h3⟩ := except_ok_bind h2
                  obtain ⟨irV, hirV, h4⟩ := except_ok_bind h3
                  injection h4 with hr; subst hr
                  have hSV := ihSub ec v (some B) hvB
                    (fun _ h => by cases h; rfl) hrV
                  refine ⟨by simp only [eraseTyOpt, eraseShape, EShape.toIR]; rw [show (eraseShape A).toIR = eA from hEAeq.symm, show (eraseShape B).toIR = some tB from hEBeq.symm]; rfl,
                    .refl (ht_b.tyWf hSig), fun _ h _ => by cases h; rfl, ?_⟩
                  intro γ ρ hρ
                  have hInrTy := ht_b.tsubst .nil hρ.subValid
                  have hRelV := lowerRes_ir_extRelSh hSV hirV hρ
                  rw [hSV.2.2.1 B rfl (eraseCoreTy_ok_f2 hEB)] at hRelV
                  refine ⟨hInrTy, A.tsubst γ, B.tsubst γ, .refl (hInrTy.tyWf hSig),
                    v.tsubst γ, .refl, .refl hInrTy, ?_⟩
                  rw [show (eraseShape B).toIR = some tB from hEBeq.symm]
                  exact ⟨rfl, hRelV⟩
          | leaf _ | unOp _ _ | binder _ _ _ | pathP _ _ _ | el _ | glue _ _ _ _ | id _ _ _ | quot _ _ | pushout _ _ _ _ _ =>
              simp [lowerTmWith.lowerBody] at hB
  | .sumRec Cp up vp scrp =>
      cases hf with
      | @sumRec _ _ _ C _ u _ v _ scr _ hfC hfu hfv hfscr =>
      simp only [lowerTmWith.lowerBody, Ty.tsubstFast_eq, FastTSub.toTSub] at hB
      obtain ⟨A0, B0, hA0wf, hB0wf, hCwf, huTy, hvTy, hScrTy, hTyEq⟩ := ht_b.inv_sumRec hSig
      cases hNormC : extNormTy normFuel S Cp with
      | none => rw [hNormC] at hB; cases hB
      | some C' =>
          rw [hNormC] at hB; dsimp only at hB
          obtain ⟨hCC', hC'wf⟩ := extNormTy_sound hSig hfC hNormC hCwf
          have hTyEq' : TyEq S [] Γ (C'.tsubst1 scr) T_b :=
            (hCC'.sym.tsubst1 ht_b.ctxWf hScrTy).trans hTyEq
          obtain ⟨eC, hEC, h1⟩ := except_ok_bind hB
          have hECeq := eraseCoreTy_ok_eq hEC
          have hC'f2 := eraseCoreTy_ok_f2 hEC
          cases eC with
          | none =>
              have hEr : eraseTyOpt (C'.tsubst1 scr) = none := by rw [eraseTyOpt_tsubst1]; exact hECeq.symm
              refine finishLower_sound hSig exp_b hExpOnly (.retype1 hSig hC'wf hScrTy hfscr
                ⟨hEr.symm, hTyEq', (fun _ h _ => nomatch h), ?_⟩) h1
              intro γ ρ hρ
              have hTerm' : HasType S [] Γ (.sumRec C u v scr) (C'.tsubst1 scr) :=
                .conv (.sumRec hA0wf hB0wf hCwf huTy hvTy hScrTy) (hCC'.tsubst1 ht_b.ctxWf hScrTy)
              exact extRelSh_erased hEr (hTerm'.tsubst .nil hρ.subValid)
          | some T =>
              obtain ⟨rScr, hrScr, h2⟩ := except_ok_bind h1
              have hSScr := ihSub ec scr none hScrTy (fun _ h => nomatch h) hrScr
              cases hRty : rScr.ty with
              | leaf _ | unOp _ _ | binder _ _ _ | pathP _ _ _ | el _ | glue _ _ _ _ | id _ _ _ | quot _ _ | pushout _ _ _ _ _ =>
                  rw [hRty] at h2; cases h2
              | sum A B =>
                  rw [hRty] at h2
                  have hSumEq : TyEq S [] Γ (.sum A B) (.sum A0 B0) := by
                    rw [← hRty]; exact hSScr.2.1
                  obtain ⟨hAA0, hBB0⟩ := hSumEq.sum_inj hSig
                  have hAwf : TyWf S [] Γ A := (hAA0.tyWfs hSig).1
                  have hBwf : TyWf S [] Γ B := (hBB0.tyWfs hSig).1
                  have hCC'_AB : TyEq S [] (.snoc Γ (.sum A B)) C C' :=
                    hCC'.ctxConv1 (.sum hAwf hBwf) hSumEq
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
                      refine finishLower_sound hSig exp_b hExpOnly (.retype1 hSig hC'wf hScrTy hfscr
                        ⟨by rw [eraseTyOpt_tsubst1]; exact hECeq, hTyEq', (fun _ h _ => nomatch h), ?_⟩) hFin
                      intro γ ρ hρ
                      have hSub := hρ.subValid
                      let Cγ : Ty 0 1 := C.tsubst (TSub.lift γ)
                      let C'γ : Ty 0 1 := C'.tsubst (TSub.lift γ)
                      let u' : Tm 0 1 := u.tsubst (TSub.lift γ)
                      let v' : Tm 0 1 := v.tsubst (TSub.lift γ)
                      have hA' : TyWf S [] .nil (A.tsubst γ) := hAwf.tsubst .nil hSub
                      have hB'wf : TyWf S [] .nil (B.tsubst γ) := hBwf.tsubst .nil hSub
                      have hA0' : TyWf S [] .nil (A0.tsubst γ) := hA0wf.tsubst .nil hSub
                      have hB0' : TyWf S [] .nil (B0.tsubst γ) := hB0wf.tsubst .nil hSub
                      have hCγ0 : TyWf S [] (.snoc .nil (.sum (A0.tsubst γ) (B0.tsubst γ))) Cγ :=
                        hCwf.tsubst (.snoc .nil (.sum hA0' hB0')) (hSub.lift .nil (.sum A0 B0) (.sum hA0' hB0'))
                      have hCγ : TyWf S [] (.snoc .nil (.sum (A.tsubst γ) (B.tsubst γ))) Cγ :=
                        hCγ0.ctxConv1 (.sum hA' hB'wf) (hSumEq.tsubst .nil hSub)
                      have hCC'γ : TyEq S [] (.snoc .nil (.sum (A.tsubst γ) (B.tsubst γ))) Cγ C'γ :=
                        hCC'_AB.tsubst (.snoc .nil (.sum hA' hB'wf)) (hSub.lift .nil (.sum A B) (.sum hA' hB'wf))
                      have hC'γ : TyWf S [] (.snoc .nil (.sum (A.tsubst γ) (B.tsubst γ))) C'γ :=
                        (hCC'γ.tyWfs hSig).2
                      have hu' : HasType S [] (.snoc .nil (A.tsubst γ)) u' (Cγ.tsubst TSub.inlSub) := by
                        have h0 := huA.tsubst (.snoc .nil hA') (hSub.lift .nil A hA')
                        have hInl : (C.tsubst TSub.inlSub).tsubst (TSub.lift γ) = Cγ.tsubst TSub.inlSub := by
                          simp only [Cγ, Ty.tsubst_comp]; congr 1; funext x
                          refine Fin.cases rfl (fun j => ?_) x
                          simp only [TSub.comp, TSub.inlSub, TSub.lift, Fin.cases_succ, Tm.tsubst, Tm.tsubst_tren]
                          exact (Tm.tsubst_ofRen TRen.shift (γ j)).symm
                        rw [hInl] at h0; exact h0
                      have hv' : HasType S [] (.snoc .nil (B.tsubst γ)) v' (Cγ.tsubst TSub.inrSub) := by
                        have h0 := hvB.tsubst (.snoc .nil hB'wf) (hSub.lift .nil B hB'wf)
                        have hInr : (C.tsubst TSub.inrSub).tsubst (TSub.lift γ) = Cγ.tsubst TSub.inrSub := by
                          simp only [Cγ, Ty.tsubst_comp]; congr 1; funext x
                          refine Fin.cases rfl (fun j => ?_) x
                          simp only [TSub.comp, TSub.inrSub, TSub.lift, Fin.cases_succ, Tm.tsubst, Tm.tsubst_tren]
                          exact (Tm.tsubst_ofRen TRen.shift (γ j)).symm
                        rw [hInr] at h0; exact h0
                      have hRelScr0 := lowerRes_ir_extRelSh hSScr hirScr hρ
                      rw [hRty] at hRelScr0
                      have hRelScr := ExtRelSh.conv (hSumEq.sym.tsubst .nil hSub) hRelScr0
                      have hScrT := hRelScr.hasType
                      have hRecTy : HasType S [] .nil (.sumRec Cγ u' v' (scr.tsubst γ))
                          (C'γ.tsubst1 (scr.tsubst γ)) :=
                        .conv (.sumRec hA' hB'wf hCγ hu' hv' hScrT) (hCC'γ.tsubst1 .nil hScrT)
                      simp only [OptIRExpr.eval, IRExpr.eval, Tm.tsubst, ty_tsubst_tsubst1, eraseShape_tsubst1]
                      cases hVal : irScr.eval ρ with
                      | inl aVal =>
                          rw [hVal] at hRelScr
                          obtain ⟨aTm, hstA, heqA, haRel⟩ := ExtRelSh.elim_sum hSig hRelScr
                          have hCeq := (TyEq.tsubst1_cong .nil hCγ hScrT heqA).sym
                          have hC'eq := (TyEq.tsubst1_cong .nil hC'γ hScrT heqA).sym
                          have hRecSt : CSteps S (.sumRec Cγ u' v' (scr.tsubst γ)) (u'.tsubst1 aTm) :=
                            (CSteps.sumRec hstA).trans (.single .sumRec_inl)
                          have hRecEq : ∀ haTy : HasType S [] .nil aTm (A.tsubst γ),
                              TmEq S [] .nil (.sumRec Cγ u' v' (scr.tsubst γ)) (u'.tsubst1 aTm)
                                (C'γ.tsubst1 (scr.tsubst γ)) := fun haTy =>
                            ((TmEq.sumRec_cong hA' hB'wf (.refl hCγ) (.refl hu') (.refl hv') heqA).trans
                              ((TmEq.sumRec_inl hA' hB'wf hCγ hu' hv' haTy).conv hCeq)).conv
                              (hCC'γ.tsubst1 .nil hScrT)
                          cases eA with
                          | some tA' =>
                              simp only [lowerSumBranch, Option.getD_some] at hirU aVal ⊢
                              obtain ⟨rU, hrU, hExU⟩ := except_ok_bind hirU
                              have hSU := ihSub (.keep hEAeq.symm ec) u
                                (some (C'.tsubst TSub.inlSub)) huA' (fun _ h => by cases h; rfl) hrU
                              rw [show (eraseShape A).toIR = some tA' from hEAeq.symm] at haRel
                              obtain ⟨_, haExt⟩ := haRel
                              have hSubA : SubExtRel S (.keep hEAeq.symm ec) (TSub.cons aTm γ) (aVal, ρ) := by
                                refine ⟨?_, ?_⟩
                                · simp only [TSub.cons, Fin.cases_zero, tsub_cons_tail]; exact haExt
                                · rw [tsub_cons_tail]; exact hρ
                              have hURel := lowerRes_ir_extRelSh hSU hExU hSubA
                              rw [hSU.2.2.1 (C'.tsubst TSub.inlSub) rfl (by rw [isF2Skeleton_tsubst]; exact hC'f2),
                                eraseShape_tsubst, tm_tsubst_cons, ty_tsubst_inlSub_cons] at hURel
                              exact ExtRelSh.expand hSig hRecTy hRecSt (hRecEq haExt.hasType)
                                (ExtRelSh.conv hC'eq hURel)
                          | none =>
                              simp only [lowerSumBranch, Option.getD_none] at hirU aVal ⊢
                              obtain ⟨rU, hrU, h5⟩ := except_ok_bind hirU
                              obtain ⟨irU0, hExU, h6⟩ := except_ok_bind h5
                              injection h6 with hUeq; subst hUeq
                              have hSU := ihSub (.drop hEAeq.symm ec) u
                                (some (C'.tsubst TSub.inlSub)) huA' (fun _ h => by cases h; rfl) hrU
                              rw [show (eraseShape A).toIR = none from hEAeq.symm] at haRel
                              obtain ⟨_, haTy⟩ := haRel
                              have hSubA : SubExtRel S (.drop hEAeq.symm ec) (TSub.cons aTm γ) ρ := by
                                refine ⟨?_, ?_⟩
                                · simp only [TSub.cons, Fin.cases_zero, tsub_cons_tail]; exact haTy
                                · rw [tsub_cons_tail]; exact hρ
                              have hURel := lowerRes_ir_extRelSh hSU hExU hSubA
                              rw [hSU.2.2.1 (C'.tsubst TSub.inlSub) rfl (by rw [isF2Skeleton_tsubst]; exact hC'f2),
                                eraseShape_tsubst, tm_tsubst_cons, ty_tsubst_inlSub_cons] at hURel
                              rw [IRExpr.eval_weaken1]
                              exact ExtRelSh.expand hSig hRecTy hRecSt (hRecEq haTy)
                                (ExtRelSh.conv hC'eq hURel)
                      | inr bVal =>
                          rw [hVal] at hRelScr
                          obtain ⟨bTm, hstB, heqB, hbRel⟩ := ExtRelSh.elim_sum hSig hRelScr
                          have hCeq := (TyEq.tsubst1_cong .nil hCγ hScrT heqB).sym
                          have hC'eq := (TyEq.tsubst1_cong .nil hC'γ hScrT heqB).sym
                          have hRecSt : CSteps S (.sumRec Cγ u' v' (scr.tsubst γ)) (v'.tsubst1 bTm) :=
                            (CSteps.sumRec hstB).trans (.single .sumRec_inr)
                          have hRecEq : ∀ hbTy : HasType S [] .nil bTm (B.tsubst γ),
                              TmEq S [] .nil (.sumRec Cγ u' v' (scr.tsubst γ)) (v'.tsubst1 bTm)
                                (C'γ.tsubst1 (scr.tsubst γ)) := fun hbTy =>
                            ((TmEq.sumRec_cong hA' hB'wf (.refl hCγ) (.refl hu') (.refl hv') heqB).trans
                              ((TmEq.sumRec_inr hA' hB'wf hCγ hu' hv' hbTy).conv hCeq)).conv
                              (hCC'γ.tsubst1 .nil hScrT)
                          cases eB with
                          | some tB' =>
                              simp only [lowerSumBranch, Option.getD_some] at hirV bVal ⊢
                              obtain ⟨rV, hrV, hExV⟩ := except_ok_bind hirV
                              have hSV := ihSub (.keep hEBeq.symm ec) v
                                (some (C'.tsubst TSub.inrSub)) hvB' (fun _ h => by cases h; rfl) hrV
                              rw [show (eraseShape B).toIR = some tB' from hEBeq.symm] at hbRel
                              obtain ⟨_, hbExt⟩ := hbRel
                              have hSubB : SubExtRel S (.keep hEBeq.symm ec) (TSub.cons bTm γ) (bVal, ρ) := by
                                refine ⟨?_, ?_⟩
                                · simp only [TSub.cons, Fin.cases_zero, tsub_cons_tail]; exact hbExt
                                · rw [tsub_cons_tail]; exact hρ
                              have hVRel := lowerRes_ir_extRelSh hSV hExV hSubB
                              rw [hSV.2.2.1 (C'.tsubst TSub.inrSub) rfl (by rw [isF2Skeleton_tsubst]; exact hC'f2),
                                eraseShape_tsubst, tm_tsubst_cons, ty_tsubst_inrSub_cons] at hVRel
                              exact ExtRelSh.expand hSig hRecTy hRecSt (hRecEq hbExt.hasType)
                                (ExtRelSh.conv hC'eq hVRel)
                          | none =>
                              simp only [lowerSumBranch, Option.getD_none] at hirV bVal ⊢
                              obtain ⟨rV, hrV, h5⟩ := except_ok_bind hirV
                              obtain ⟨irV0, hExV, h6⟩ := except_ok_bind h5
                              injection h6 with hVeq; subst hVeq
                              have hSV := ihSub (.drop hEBeq.symm ec) v
                                (some (C'.tsubst TSub.inrSub)) hvB' (fun _ h => by cases h; rfl) hrV
                              rw [show (eraseShape B).toIR = none from hEBeq.symm] at hbRel
                              obtain ⟨_, hbTy⟩ := hbRel
                              have hSubB : SubExtRel S (.drop hEBeq.symm ec) (TSub.cons bTm γ) ρ := by
                                refine ⟨?_, ?_⟩
                                · simp only [TSub.cons, Fin.cases_zero, tsub_cons_tail]; exact hbTy
                                · rw [tsub_cons_tail]; exact hρ
                              have hVRel := lowerRes_ir_extRelSh hSV hExV hSubB
                              rw [hSV.2.2.1 (C'.tsubst TSub.inrSub) rfl (by rw [isF2Skeleton_tsubst]; exact hC'f2),
                                eraseShape_tsubst, tm_tsubst_cons, ty_tsubst_inrSub_cons] at hVRel
                              rw [IRExpr.eval_weaken1]
                              exact ExtRelSh.expand hSig hRecTy hRecSt (hRecEq hbTy)
                                (ExtRelSh.conv hC'eq hVRel)
  | .lam Ap bodyp =>
      cases hf with
      | @lam _ _ _ A _ body _ hfA hfbody =>
      simp only [lowerTmWith.lowerBody] at hB
      obtain ⟨B0, hAwf, hBodyTy0, hPiEq⟩ := ht_b.inv_lam hSig
      cases hNormA : extNormTy normFuel S Ap with
      | none => rw [hNormA] at hB; cases hB
      | some A' =>
          rw [hNormA] at hB; dsimp only at hB
          obtain ⟨hAA', hA'wf⟩ := extNormTy_sound hSig hfA hNormA hAwf
          have hBodyTyA' : HasType S [] (.snoc Γ A') body B0 := hBodyTy0.ctxConv1 hA'wf hAA'.sym
          have hPiEq' : TyEq S [] Γ (.pi A' B0) T_b :=
            (TyEq.pi hA'wf hAA'.sym (.refl (hBodyTyA'.tyWf hSig))).trans hPiEq
          split at hB
          · cases hB
          · next tA hA =>
              have hEAeq := eraseCoreTy_ok_eq hA
              cases exp_b with
              | some E =>
                  obtain ⟨hTE, hf2E⟩ := hExp_b E rfl; subst T_b
                  cases E with
                  | binder bk A0 B0' =>
                    cases bk with
                    | sigma => cases hB
                    | pi =>
                      simp only [Ty.isF2Skeleton, Bool.and_eq_true] at hf2E
                      obtain ⟨hA'A0, hB0B0'⟩ := hPiEq'.pi_inj hSig
                      have hBodyB' : HasType S [] (.snoc Γ A') body B0' := .conv hBodyTyA' hB0B0'
                      have hBodyB'_A : HasType S [] (.snoc Γ A) body B0' := hBodyB'.ctxConv1 hAwf hAA'
                      obtain ⟨rB, hrB, hFin⟩ := except_ok_bind hB
                      have hSB := ihSub (.keep hEAeq.symm ec) body (some B0')
                        hBodyB' (fun _ h => by cases h; rfl) hrB
                      have hRBty : rB.ty = B0' := hSB.2.2.1 B0' rfl hf2E.2
                      cases rB with
                      | mk rty rir rex =>
                          simp only at hRBty; subst hRBty
                          cases rex with
                          | erased =>
                              have hErB : eraseTyOpt rty = none := hSB.1.symm
                              have hPiSh : eraseShape (.pi A' rty) = .erased := eraseShape_pi_n hErB
                              refine finishLower_sound hSig (some (.pi A0 rty)) hExpOnly ?_ hFin
                              refine ⟨by simp [eraseTyOpt, hPiSh, EShape.toIR],
                                .pi hA'wf hA'A0 (.refl (hBodyB'.tyWf hSig)), (fun _ h _ => nomatch h), ?_⟩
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
                              change finishLower (some (.pi A0 rty)) ⟨.pi A' rty, some (.arr tA tB), .kept (.lam eB)⟩ = .ok res at hFin
                              refine finishLower_sound hSig (some (.pi A0 rty)) hExpOnly ?_ hFin
                              refine ⟨by simp only [eraseTyOpt, hPiSh, EShape.toIR]; rw [show (eraseShape A').toIR = some tA from hEAeq.symm, show (eraseShape rty).toIR = some tB from hErB],
                                .pi hA'wf hA'A0 (.refl (hBodyB'.tyWf hSig)), (fun _ h _ => nomatch h), ?_⟩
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
                              exact ExtRelSh.expand hSig hAppTy (.single .pi_beta) hBeta hBRel
                  | leaf _ | unOp _ _ | sum _ _ | pathP _ _ _ | el _ | glue _ _ _ _ | id _ _ _ | quot _ _ | pushout _ _ _ _ _ => cases hB
              | none =>
                  obtain ⟨rB, hrB, h1⟩ := except_ok_bind hB
                  have hSB := ihSub (.keep hEAeq.symm ec) body none hBodyTyA'
                    (fun _ h => nomatch h) hrB
                  cases rB with
                  | mk rty rir rex =>
                      cases rex with
                      | erased =>
                          injection h1 with hr; subst hr
                          have hErB : eraseTyOpt rty = none := hSB.1.symm
                          have hPiSh : eraseShape (.pi A' rty) = .erased := eraseShape_pi_n hErB
                          have hBodyR : HasType S [] (.snoc Γ A') body rty := .conv hBodyTyA' hSB.2.1.sym
                          have hBodyR_A : HasType S [] (.snoc Γ A) body rty := hBodyR.ctxConv1 hAwf hAA'
                          refine ⟨by simp [eraseTyOpt, hPiSh, EShape.toIR],
                            (TyEq.pi hA'wf (.refl hA'wf) hSB.2.1).trans hPiEq', (fun _ h _ => nomatch h), ?_⟩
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
                          refine ⟨by simp only [eraseTyOpt, hPiSh, EShape.toIR]; rw [show (eraseShape A').toIR = some tA from hEAeq.symm, show (eraseShape rty).toIR = some tB from hErB],
                            (TyEq.pi hA'wf (.refl hA'wf) hSB.2.1).trans hPiEq', (fun _ h _ => nomatch h), ?_⟩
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
                          exact ExtRelSh.expand hSig hAppTy (.single .pi_beta) hBeta hBRel
          · next hA =>
              have hEAeq := eraseCoreTy_ok_eq hA
              cases exp_b with
              | some E =>
                  obtain ⟨hTE, hf2E⟩ := hExp_b E rfl; subst T_b
                  cases E with
                  | binder bk A0 B0' =>
                    cases bk with
                    | sigma => cases hB
                    | pi =>
                      simp only [Ty.isF2Skeleton, Bool.and_eq_true] at hf2E
                      obtain ⟨hA'A0, hB0B0'⟩ := hPiEq'.pi_inj hSig
                      have hBodyB' : HasType S [] (.snoc Γ A') body B0' := .conv hBodyTyA' hB0B0'
                      have hBodyB'_A : HasType S [] (.snoc Γ A) body B0' := hBodyB'.ctxConv1 hAwf hAA'
                      obtain ⟨rB, hrB, hFin⟩ := except_ok_bind hB
                      have hSB := ihSub (.drop hEAeq.symm ec) body (some B0')
                        hBodyB' (fun _ h => by cases h; rfl) hrB
                      have hRBty : rB.ty = B0' := hSB.2.2.1 B0' rfl hf2E.2
                      have hErB : eraseTyOpt B0' = rB.irTy := by rw [← hRBty]; exact hSB.1.symm
                      have hLamSound : LowerSound S ec (.lam A body) (.pi A0 B0') none
                          ⟨.pi A' B0', rB.irTy, rB.expr⟩ := by
                        cases rB with
                        | mk rty rir rex =>
                            simp only at hRBty hErB ⊢
                            subst hRBty
                            cases rex with
                            | erased =>
                                have hPiSh : eraseShape (.pi A' rty) = .erased := eraseShape_pi_n hErB
                                refine ⟨by simp [eraseTyOpt, hPiSh, EShape.toIR],
                                  .pi hA'wf hA'A0 (.refl (hBodyB'.tyWf hSig)), (fun _ h _ => nomatch h), ?_⟩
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
                                  .pi hA'wf hA'A0 (.refl (hBodyB'.tyWf hSig)), (fun _ h _ => nomatch h), ?_⟩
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
                                exact ExtRelSh.expand hSig hAppTy (.single .pi_beta) hBeta hBRel
                      exact finishLower_sound hSig (some (.pi A0 B0')) hExpOnly hLamSound hFin
                  | leaf _ | unOp _ _ | sum _ _ | pathP _ _ _ | el _ | glue _ _ _ _ | id _ _ _ | quot _ _ | pushout _ _ _ _ _ => cases hB
              | none =>
                  obtain ⟨rB, hrB, h1⟩ := except_ok_bind hB
                  injection h1 with hr; subst hr
                  have hSB := ihSub (.drop hEAeq.symm ec) body none hBodyTyA'
                    (fun _ h => nomatch h) hrB
                  have hErB : eraseTyOpt rB.ty = rB.irTy := hSB.1.symm
                  have hBodyR : HasType S [] (.snoc Γ A') body rB.ty := .conv hBodyTyA' hSB.2.1.sym
                  have hBodyR_A : HasType S [] (.snoc Γ A) body rB.ty := hBodyR.ctxConv1 hAwf hAA'
                  cases rB with
                  | mk rty rir rex =>
                      simp only at hErB hBodyR hBodyR_A ⊢
                      cases rex with
                      | erased =>
                          have hPiSh : eraseShape (.pi A' rty) = .erased := eraseShape_pi_n hErB
                          refine ⟨by simp [eraseTyOpt, hPiSh, EShape.toIR],
                            (TyEq.pi hA'wf (.refl hA'wf) hSB.2.1).trans hPiEq', (fun _ h _ => nomatch h), ?_⟩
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
                            (TyEq.pi hA'wf (.refl hA'wf) hSB.2.1).trans hPiEq', (fun _ h _ => nomatch h), ?_⟩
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
                          exact ExtRelSh.expand hSig hAppTy (.single .pi_beta) hBeta hBRel
  | .app fp up =>
      cases hf with
      | @binOp _ _ _ _ f _ u _ hff hfu =>
      simp only [lowerTmWith.lowerBody, Ty.tsubst1Fast_eq, Tm.tsubst1Fast_eq] at hB
      obtain ⟨A0, B0, hfTy, huTy, hTyEq⟩ := ht_b.inv_app hSig
      have hAppGeneral :
          (let appDirect : Except ExtractErr (LowerRes n irΓ) :=
            match lowerNext chain ec fp none with
            | .ok rF =>
                match rF.ty with
                | .pi A B => do
                    let eA ← eraseCoreTy A
                    let eB ← eraseCoreTy B
                    match eB with
                    | none => finishLower exp_b { ty := B.tsubst1 up, irTy := none, expr := .erased }
                    | some tB =>
                        match eA with
                        | none => do
                            let irF ← expectIR tB rF
                            finishLower exp_b { ty := B.tsubst1 up, irTy := some tB, expr := .kept irF }
                        | some tA => do
                            let irF ← expectIR (.arr tA tB) rF
                            let rU ← lowerNext chain ec up (some A)
                            let irU ← expectIR tA rU
                            finishLower exp_b
                              { ty := B.tsubst1 up, irTy := some tB, expr := .kept (.app irF irU) }
                | _ => .error .expectedPi
            | .error err => .error err
           match appDirect with
           | .ok res => Except.ok res
           | .error (.liveCubicalOp _) | .error .cannotInfer | .error .irTypeMismatch | .error .expectedPi =>
               match extWhnfTm normFuel S fp with
               | none => Except.error (ExtractErr.fuelExhausted chain)
               | some f' =>
                   if f' = fp then appDirect
                   else lowerNext chain ec (.app f' up) exp_b
           | .error err => Except.error err) = .ok res →
          LowerSound S ec (.app f u) T_b exp_b res := by
        intro hG
        have hDirectSound : ∀ {res' : LowerRes n irΓ},
            (match lowerNext chain ec fp none with
             | .ok rF =>
                 match rF.ty with
                 | .pi A B => do
                     let eA ← eraseCoreTy A
                     let eB ← eraseCoreTy B
                     match eB with
                     | none => finishLower exp_b { ty := B.tsubst1 up, irTy := none, expr := .erased }
                     | some tB =>
                         match eA with
                         | none => do
                             let irF ← expectIR tB rF
                             finishLower exp_b { ty := B.tsubst1 up, irTy := some tB, expr := .kept irF }
                         | some tA => do
                             let irF ← expectIR (.arr tA tB) rF
                             let rU ← lowerNext chain ec up (some A)
                             let irU ← expectIR tA rU
                             finishLower exp_b
                               { ty := B.tsubst1 up, irTy := some tB, expr := .kept (.app irF irU) }
                 | _ => .error .expectedPi
             | .error err => .error err) = .ok res' →
            LowerSound S ec (.app f u) T_b exp_b res' := by
          intro res' hD
          cases hrF : lowerNext chain ec fp none with
          | error err => rw [hrF] at hD; cases hD
          | ok rF =>
              rw [hrF] at hD; dsimp only at hD
              have hSF := ihSub ec f none hfTy (fun _ h => nomatch h) hrF
              cases hRty : rF.ty with
              | leaf _ | unOp _ _ | sum _ _ | pathP _ _ _ | el _ | glue _ _ _ _ | id _ _ _ | quot _ _ | pushout _ _ _ _ _ =>
                  rw [hRty] at hD; cases hD
              | binder bk A B =>
                cases bk with
                | sigma => rw [hRty] at hD; cases hD
                | pi =>
                  rw [hRty] at hD
                  have hPiEq : TyEq S [] Γ (.pi A B) (.pi A0 B0) := by have h0 := hSF.2.1; rw [hRty] at h0; exact h0
                  obtain ⟨hAA0, hBB0⟩ := hPiEq.pi_inj hSig
                  have huA : HasType S [] Γ u A := .conv huTy hAA0.sym
                  have hBsubEq : TyEq S [] Γ (B.tsubst1 u) T_b :=
                    (hBB0.tsubst1 ht_b.ctxWf huA).trans hTyEq
                  obtain ⟨eA, hEA, h2⟩ := except_ok_bind hD
                  obtain ⟨eB, hEB, h3⟩ := except_ok_bind h2
                  have hEAeq := eraseCoreTy_ok_eq hEA
                  have hEBeq := eraseCoreTy_ok_eq hEB
                  cases eB with
                  | none =>
                      have hEr : eraseTyOpt (B.tsubst1 u) = none := by rw [eraseTyOpt_tsubst1]; exact hEBeq.symm
                      refine finishLower_sound hSig exp_b hExpOnly (.retype1 hSig (tyWf_inv_pi ((HasType.conv hfTy hPiEq.sym).tyWf hSig)).2 huA hfu
                        ⟨hEr.symm, hBsubEq, (fun _ h _ => nomatch h), ?_⟩) h3
                      intro γ ρ hρ
                      have hfAB : HasType S [] Γ f (.pi A B) := .conv hfTy hPiEq.sym
                      exact extRelSh_erased hEr ((HasType.app hfAB huA).tsubst .nil hρ.subValid)
                  | some tB =>
                      cases eA with
                      | none =>
                          obtain ⟨irF, hirF, hFin⟩ := except_ok_bind h3
                          refine finishLower_sound hSig exp_b hExpOnly (.retype1 hSig (tyWf_inv_pi ((HasType.conv hfTy hPiEq.sym).tyWf hSig)).2 huA hfu
                            ⟨by rw [eraseTyOpt_tsubst1]; exact hEBeq, hBsubEq, (fun _ h _ => nomatch h), ?_⟩) hFin
                          intro γ ρ hρ
                          have hRelF0 := lowerRes_ir_extRelSh hSF hirF hρ
                          rw [hRty, eraseShape_pi_ns hEAeq.symm hEBeq.symm] at hRelF0
                          have hRelF := ExtRelSh.conv (hPiEq.sym.tsubst .nil hρ.subValid) hRelF0
                          have hfAll := ExtRelSh.elim_piDrop hSig hRelF
                          rw [ty_tsubst_tsubst1, eraseShape_tsubst1]
                          exact hfAll (u.tsubst γ) (huA.tsubst .nil hρ.subValid)
                      | some tA =>
                          obtain ⟨irF, hirF, h4⟩ := except_ok_bind h3
                          obtain ⟨rU, hrU, h5⟩ := except_ok_bind h4
                          obtain ⟨irU, hirU, hFin⟩ := except_ok_bind h5
                          have hSU := ihSub ec u (some A) huA
                            (fun _ h => by cases h; rfl) hrU
                          refine finishLower_sound hSig exp_b hExpOnly (.retype1 hSig (tyWf_inv_pi ((HasType.conv hfTy hPiEq.sym).tyWf hSig)).2 huA hfu
                            ⟨by rw [eraseTyOpt_tsubst1]; exact hEBeq, hBsubEq, (fun _ h _ => nomatch h), ?_⟩) hFin
                          intro γ ρ hρ
                          have hRelF0 := lowerRes_ir_extRelSh hSF hirF hρ
                          rw [hRty, eraseShape_pi_ss hEAeq.symm hEBeq.symm] at hRelF0
                          have hRelF := ExtRelSh.conv (hPiEq.sym.tsubst .nil hρ.subValid) hRelF0
                          have hRelU := lowerRes_ir_extRelSh hSU hirU hρ
                          rw [hSU.2.2.1 A rfl (eraseCoreTy_ok_f2 hEA)] at hRelU
                          have hfAll := ExtRelSh.elim_piKeep hSig hRelF
                          rw [ty_tsubst_tsubst1, eraseShape_tsubst1]
                          exact hfAll (u.tsubst γ) (irU.eval ρ) hRelU
        dsimp only at hG
        generalize hDir : (match lowerNext chain ec fp none with
          | .ok rF =>
              match rF.ty with
              | .pi A B => do
                  let eA ← eraseCoreTy A
                  let eB ← eraseCoreTy B
                  match eB with
                  | none => finishLower exp_b { ty := B.tsubst1 up, irTy := none, expr := .erased }
                  | some tB =>
                      match eA with
                      | none => do
                          let irF ← expectIR tB rF
                          finishLower exp_b { ty := B.tsubst1 up, irTy := some tB, expr := .kept irF }
                      | some tA => do
                          let irF ← expectIR (.arr tA tB) rF
                          let rU ← lowerNext chain ec up (some A)
                          let irU ← expectIR tA rU
                          finishLower exp_b
                            { ty := B.tsubst1 up, irTy := some tB, expr := .kept (.app irF irU) }
              | _ => .error .expectedPi
          | .error err => .error err) = dirRes at hG
        cases dirRes with
        | ok res' =>
            cases hG
            exact hDirectSound hDir
        | error err =>
            cases err with
            | liveCubicalOp _ | cannotInfer | irTypeMismatch | expectedPi =>
                cases hwh : extWhnfTm normFuel S fp with
                | none => rw [hwh] at hG; cases hG
                | some f' =>
                    rw [hwh] at hG
                    by_cases hsame : f' = fp
                    · simp [hsame] at hG
                    · simp only [hsame, ↓reduceIte] at hG
                      obtain ⟨f1, hredF, hff'⟩ := extWhnfTm_red normFuel S hff hwh
                      have hred : TmRed S (.app f u) (.app f1 u) := .app_step hredF
                      exact lowerSound_of_tmRed hSig ht_b hred
                        (ihNext (.binOp hff' hfu) (hred.sound hSig ht_b).2 hExpOnly hG)
            | unknownEntry _ | dependsOnAxiom _ _ | dependsOnOpaque _ _ | unsupportedEmptyType
            | erasedExportType | nonDataExportType | fuelExhausted _
            | expectedSigma | expectedSum | expectedList => cases hG
      cases fp with
      | lam Ap bodyp =>
          cases hff with
          | @lam _ _ _ A _ body _ hfA hfbody =>
          dsimp only at hB
          obtain ⟨B1, hAwf, hBodyTy, hPiEq⟩ := hfTy.inv_lam hSig
          obtain ⟨hAA0, hB1B0⟩ := hPiEq.pi_inj hSig
          cases hNormA : extNormTy normFuel S Ap with
          | none => rw [hNormA] at hB; cases hB
          | some A' =>
              rw [hNormA] at hB; dsimp only at hB
              obtain ⟨hAA', hA'wf⟩ := extNormTy_sound hSig hfA hNormA hAwf
              split at hB
              · next tA hA =>
                  have hEAeq := eraseCoreTy_ok_eq hA
                  obtain ⟨rU, hrU, h1⟩ := except_ok_bind hB
                  obtain ⟨irU, hirU, h2⟩ := except_ok_bind h1
                  have huA' : HasType S [] Γ u A' := .conv huTy (hAA0.sym.trans hAA')
                  have hSU := ihSub ec u (some A') huA' (fun _ h => by cases h; rfl) hrU
                  have hRUty : rU.ty = A' := hSU.2.2.1 A' rfl (eraseCoreTy_ok_f2 hA)
                  let ecA : ECtx (n + 1) (.snoc Γ A') (tA :: irΓ) := .keep hEAeq.symm ec
                  have hBodyA' : HasType S [] (.snoc Γ A') body B1 := hBodyTy.ctxConv1 hA'wf hAA'.sym
                  cases hrB : lowerNext chain ecA bodyp none with
                  | error err =>
                      rw [hrB] at h2
                      cases err with
                      | cannotInfer | liveCubicalOp _ =>
                          exact lowerSound_of_tmRed hSig ht_b .pi_beta
                            (ihNext (hfbody.tsubst1 hfu) (TmRed.pi_beta.sound hSig ht_b).2 hExpOnly h2)
                      | unknownEntry _ | dependsOnAxiom _ _ | dependsOnOpaque _ _ | unsupportedEmptyType
                      | erasedExportType | nonDataExportType | fuelExhausted _
                      | expectedPi | expectedSigma | expectedSum | expectedList | irTypeMismatch => cases h2
                  | ok rB =>
                      rw [hrB] at h2
                      have hSB := ihSub ecA body none hBodyA' (fun _ h => nomatch h) hrB
                      cases rB with
                      | mk rBty rBir rBex =>
                          have hBsubEq : TyEq S [] Γ (rBty.tsubst1 u) T_b :=
                            ((hSB.2.1.trans (hB1B0.ctxConv1 hA'wf hAA'.sym)).tsubst1 ht_b.ctxWf huA').trans hTyEq
                          cases rBex with
                          | erased =>
                              have hEr : eraseTyOpt (rBty.tsubst1 u) = none := by
                                rw [eraseTyOpt_tsubst1]; exact hSB.1.symm
                              refine finishLower_sound hSig exp_b hExpOnly (.retype1 hSig (hSB.2.1.tyWfs hSig).1 huA' hfu
                                ⟨hEr.symm, hBsubEq, (fun _ h _ => nomatch h), ?_⟩) h2
                              intro γ ρ hρ
                              exact extRelSh_erased hEr
                                ((HasType.conv ht_b hBsubEq.sym).tsubst .nil hρ.subValid)
                          | kept eB =>
                              rename_i tB
                              refine finishLower_sound hSig exp_b hExpOnly (.retype1 hSig (hSB.2.1.tyWfs hSig).1 huA' hfu
                                ⟨by rw [eraseTyOpt_tsubst1]; exact hSB.1, hBsubEq, (fun _ h _ => nomatch h), ?_⟩) h2
                              intro γ ρ hρ
                              have hRelU := lowerRes_ir_extRelSh hSU hirU hρ
                              rw [hRUty] at hRelU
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
                              rw [eraseShape_tsubst1]
                              have hStep : CStep S ((Tm.app (.lam A body) u).tsubst γ)
                                  ((body.tsubst (TSub.lift γ)).tsubst1 (u.tsubst γ)) := .pi_beta
                              obtain ⟨hTmEq, _⟩ := hStep.preserves hSig hOrigTy
                              exact ExtRelSh.expand hSig hOrigTy (.single hStep) hTmEq hRelB
              · exact lowerSound_of_tmRed hSig ht_b .pi_beta
                  (ihNext (hfbody.tsubst1 hfu) (TmRed.pi_beta.sound hSig ht_b).2 hExpOnly hB)
      | _ => exact hAppGeneral hB
  | .pair up vp =>
      cases hf with
      | @binOp _ _ _ _ u _ v _ hfu hfv =>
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
              have hAf2 := eraseCoreTy_ok_f2 hEA
              have hBf2 := eraseCoreTy_ok_f2 hEB
              obtain ⟨A0, B0, hA0, hB0, hu0, hv0, hSigEq⟩ := ht_b.inv_pair hSig
              obtain ⟨hA0A, hB0B⟩ := hSigEq.sigma_inj hSig
              have huA : HasType S [] Γ u A := .conv hu0 hA0A
              have hvB : HasType S [] Γ v (B.tsubst1 u) :=
                .conv hv0 (hB0B.tsubst1 ht_b.ctxWf hu0)
              -- The extractor asks for `v` at the type `B up`, which has the dropped tubes of `up`.
              have hBu : TyEq S [] Γ (B.tsubst1 u) (B.tsubst1 up) :=
                .tsubst1_cong ht_b.ctxWf (tyWf_inv_sigma (ht_b.tyWf hSig)).2 huA (huA.fills_closed hSig hfu)
              cases eA with
              | none =>
                  cases eB with
                  | none =>
                      injection h2 with hr; subst hr
                      have hSigSh : eraseShape (.sigma A B) = .erased :=
                        eraseShape_sigma_nn hEAeq.symm hEBeq.symm
                      refine ⟨by simp [eraseTyOpt, hSigSh, EShape.toIR],
                        .refl (ht_b.tyWf hSig), fun _ h _ => by cases h; rfl, ?_⟩
                      intro γ ρ hρ; rw [hSigSh]; exact ht_b.tsubst .nil hρ.subValid
                  | some tB =>
                      obtain ⟨rV, hrV, h3⟩ := except_ok_bind h2
                      obtain ⟨irV, hirV, h4⟩ := except_ok_bind h3
                      injection h4 with hr; subst hr
                      have hSV := ihSub ec v (some (B.tsubst1 up)) (.conv hvB hBu)
                        (fun _ h => by cases h; rfl) hrV
                      have hSigSh : eraseShape (.sigma A B) = .sigR (eraseShape B) :=
                        eraseShape_sigma_ns hEAeq.symm hEBeq.symm
                      refine ⟨by simp only [eraseTyOpt, hSigSh, EShape.toIR]; exact hEBeq,
                        .refl (ht_b.tyWf hSig), fun _ h _ => by cases h; rfl, ?_⟩
                      intro γ ρ hρ
                      have hPairTy := ht_b.tsubst .nil hρ.subValid
                      have hRelV := ExtRelSh.conv (hBu.sym.tsubst .nil hρ.subValid) (lowerRes_ir_extRelSh hSV hirV hρ)
                      rw [hSV.2.2.1 (B.tsubst1 up) rfl (by rw [isF2Skeleton_tsubst]; exact hBf2),
                        eraseShape_tsubst1, ty_tsubst_tsubst1] at hRelV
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
                      exact ExtRelSh.expand hSig (.snd hPairTy) (.single .sigma_snd) hsndBeta hRelV'
              | some tA =>
                  cases eB with
                  | none =>
                      obtain ⟨rU, hrU, h3⟩ := except_ok_bind h2
                      obtain ⟨irU, hirU, h4⟩ := except_ok_bind h3
                      injection h4 with hr; subst hr
                      have hSU := ihSub ec u (some A) huA
                        (fun _ h => by cases h; rfl) hrU
                      have hSigSh : eraseShape (.sigma A B) = .sigL (eraseShape A) :=
                        eraseShape_sigma_sn hEAeq.symm hEBeq.symm
                      refine ⟨by simp only [eraseTyOpt, hSigSh, EShape.toIR]; exact hEAeq,
                        .refl (ht_b.tyWf hSig), fun _ h _ => by cases h; rfl, ?_⟩
                      intro γ ρ hρ
                      have hPairTy := ht_b.tsubst .nil hρ.subValid
                      have hRelU := lowerRes_ir_extRelSh hSU hirU hρ
                      rw [hSU.2.2.1 A rfl hAf2] at hRelU
                      rw [hSigSh]
                      refine ⟨hPairTy, A.tsubst γ, B.tsubst (TSub.lift γ), .refl (hPairTy.tyWf hSig), ?_⟩
                      have hAwf : TyWf S [] .nil (A.tsubst γ) := (tyWf_inv_sigma (hPairTy.tyWf hSig)).1
                      have hBwf : TyWf S [] (.snoc .nil (A.tsubst γ)) (B.tsubst (TSub.lift γ)) :=
                        (tyWf_inv_sigma (hPairTy.tyWf hSig)).2
                      have huγ := huA.tsubst .nil hρ.subValid
                      have hvγ := hvB.tsubst .nil hρ.subValid
                      rw [ty_tsubst_tsubst1] at hvγ
                      have hfstBeta := TmEq.sigma_fst_beta hAwf hBwf huγ hvγ
                      exact ExtRelSh.expand hSig (.fst hPairTy) (.single .sigma_fst) hfstBeta hRelU
                  | some tB =>
                      obtain ⟨rU, hrU, h3⟩ := except_ok_bind h2
                      obtain ⟨irU, hirU, h4⟩ := except_ok_bind h3
                      obtain ⟨rV, hrV, h5⟩ := except_ok_bind h4
                      obtain ⟨irV, hirV, h6⟩ := except_ok_bind h5
                      injection h6 with hr; subst hr
                      have hSU := ihSub ec u (some A) huA
                        (fun _ h => by cases h; rfl) hrU
                      have hSV := ihSub ec v (some (B.tsubst1 up)) (.conv hvB hBu)
                        (fun _ h => by cases h; rfl) hrV
                      have hSigSh : eraseShape (.sigma A B) = .sigB (eraseShape A) (eraseShape B) :=
                        eraseShape_sigma_ss hEAeq.symm hEBeq.symm
                      refine ⟨by simp only [eraseTyOpt, hSigSh, EShape.toIR]; rw [show (eraseShape A).toIR = some tA from hEAeq.symm, show (eraseShape B).toIR = some tB from hEBeq.symm],
                        .refl (ht_b.tyWf hSig), fun _ h _ => by cases h; rfl, ?_⟩
                      intro γ ρ hρ
                      have hPairTy := ht_b.tsubst .nil hρ.subValid
                      have hRelU := lowerRes_ir_extRelSh hSU hirU hρ
                      rw [hSU.2.2.1 A rfl hAf2] at hRelU
                      have hRelV := ExtRelSh.conv (hBu.sym.tsubst .nil hρ.subValid) (lowerRes_ir_extRelSh hSV hirV hρ)
                      rw [hSV.2.2.1 (B.tsubst1 up) rfl (by rw [isF2Skeleton_tsubst]; exact hBf2),
                        eraseShape_tsubst1, ty_tsubst_tsubst1] at hRelV
                      rw [hSigSh]
                      exact ⟨hPairTy, A.tsubst γ, B.tsubst (TSub.lift γ), .refl (hPairTy.tyWf hSig),
                        u.tsubst γ, v.tsubst γ, .refl, .refl hPairTy, hRelU, hRelV⟩
          | leaf _ | unOp _ _ | sum _ _ | pathP _ _ _ | el _ | glue _ _ _ _ | id _ _ _ | quot _ _ | pushout _ _ _ _ _ =>
              simp [lowerTmWith.lowerBody] at hB
  | .fst pp =>
      cases hf with
      | @unOp _ _ _ _ p _ hfp =>
      simp only [lowerTmWith.lowerBody] at hB
      obtain ⟨A0, B0, hpTy, hTyEq⟩ := ht_b.inv_fst hSig
      cases hwh : extWhnfTm normFuel S pp with
      | none => rw [hwh] at hB; cases hB
      | some p' =>
          rw [hwh] at hB
          obtain ⟨p1, hredP, hfp'⟩ := extWhnfTm_red normFuel S hfp hwh
          have hFstGeneral :
              (match lowerNext chain ec pp none with
               | .ok rP =>
                   match rP.ty with
                   | .sigma A B => do
                       let eA ← eraseCoreTy A
                       let eB ← eraseCoreTy B
                       match eA, eB with
                       | none, _ => finishLower exp_b { ty := A, irTy := none, expr := .erased }
                       | some tA, none => do
                           let irP ← expectIR tA rP
                           finishLower exp_b { ty := A, irTy := some tA, expr := .kept irP }
                       | some tA, some tB => do
                           let irP ← expectIR (.pair tA tB) rP
                           finishLower exp_b { ty := A, irTy := some tA, expr := .kept (.fst irP) }
                   | _ => .error .expectedSigma
               | .error (.liveCubicalOp _) =>
                   if p' = pp then .error (.liveCubicalOp chain)
                   else lowerNext chain ec (.fst p') exp_b
               | .error err => .error err) = .ok res →
              LowerSound S ec (.fst p) T_b exp_b res := by
            intro hG
            cases hrP : lowerNext chain ec pp none with
            | error err =>
                rw [hrP] at hG
                cases err with
                | liveCubicalOp _ =>
                    by_cases hsame : p' = pp
                    · simp [hsame] at hG
                    · simp only [hsame, ↓reduceIte] at hG
                      have hred : TmRed S (.fst p) (.fst p1) := .fst_step hredP
                      exact lowerSound_of_tmRed hSig ht_b hred
                        (ihNext (.unOp hfp') (hred.sound hSig ht_b).2 hExpOnly hG)
                | unknownEntry _ | dependsOnAxiom _ _ | dependsOnOpaque _ _ | unsupportedEmptyType
                | erasedExportType | nonDataExportType | fuelExhausted _ | cannotInfer
                | expectedPi | expectedSigma | expectedSum | expectedList | irTypeMismatch => cases hG
            | ok rP =>
                rw [hrP] at hG; dsimp only at hG
                have hSP := ihSub ec p none hpTy (fun _ h => nomatch h) hrP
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
                        refine finishLower_sound hSig exp_b hExpOnly ⟨hEAeq, hAT, (fun _ h _ => nomatch h), ?_⟩ h3
                        intro γ ρ hρ
                        have hpAB : HasType S [] Γ p (.sigma A B) := .conv hpTy hSigEq.sym
                        exact extRelSh_erased hEAeq.symm ((HasType.fst hpAB).tsubst .nil hρ.subValid)
                    | some tA =>
                        cases eB with
                        | none =>
                            obtain ⟨irP, hirP, hFin⟩ := except_ok_bind h3
                            refine finishLower_sound hSig exp_b hExpOnly ⟨hEAeq, hAT, (fun _ h _ => nomatch h), ?_⟩ hFin
                            intro γ ρ hρ
                            have hRelP0 := lowerRes_ir_extRelSh hSP hirP hρ
                            rw [hRty, eraseShape_sigma_sn hEAeq.symm hEBeq.symm] at hRelP0
                            have hRelP := ExtRelSh.conv (hSigEq.sym.tsubst .nil hρ.subValid) hRelP0
                            exact ExtRelSh.elim_sigL hSig hRelP
                        | some tB =>
                            obtain ⟨irP, hirP, hFin⟩ := except_ok_bind h3
                            refine finishLower_sound hSig exp_b hExpOnly ⟨hEAeq, hAT, (fun _ h _ => nomatch h), ?_⟩ hFin
                            intro γ ρ hρ
                            have hRelP0 := lowerRes_ir_extRelSh hSP hirP hρ
                            rw [hRty, eraseShape_sigma_ss hEAeq.symm hEBeq.symm] at hRelP0
                            have hRelP := ExtRelSh.conv (hSigEq.sym.tsubst .nil hρ.subValid) hRelP0
                            have hPγ := hRelP.hasType
                            obtain ⟨t1, t2, hst, heq, h1r, h2r⟩ := ExtRelSh.elim_sigB hSig hRelP
                            have hFstSt : CSteps S (.fst (p.tsubst γ)) t1 :=
                              (CSteps.fst hst).trans (.single .sigma_fst)
                            have hAwf := (tyWf_inv_sigma (hPγ.tyWf hSig)).1
                            have hBwf := (tyWf_inv_sigma (hPγ.tyWf hSig)).2
                            have hFstEq : TmEq S [] .nil (.fst (p.tsubst γ)) t1 (A.tsubst γ) :=
                              (TmEq.fst_cong heq).trans (TmEq.sigma_fst_beta hAwf hBwf h1r.hasType h2r.hasType)
                            exact ExtRelSh.expand hSig (.fst hPγ) hFstSt hFstEq h1r
          cases p' with
          | binOp op ap bp =>
              cases op with
              | pair =>
                  cases hfp' with
                  | @binOp _ _ _ _ a _ b _ hfa hfb =>
                  have hred : TmRed S (.fst p) a := (TmRed.fst_step hredP).trans .sigma_fst
                  exact lowerSound_of_tmRed hSig ht_b hred
                    (ihNext hfa (hred.sound hSig ht_b).2 hExpOnly hB)
              | _ => exact hFstGeneral hB
          | _ => exact hFstGeneral hB
  | .snd pp =>
      cases hf with
      | @unOp _ _ _ _ p _ hfp =>
      simp only [lowerTmWith.lowerBody, Ty.tsubst1Fast_eq] at hB
      obtain ⟨A0, B0, hpTy, hTyEq⟩ := ht_b.inv_snd hSig
      cases hwh : extWhnfTm normFuel S pp with
      | none => rw [hwh] at hB; cases hB
      | some p' =>
          rw [hwh] at hB
          obtain ⟨p1, hredP, hfp'⟩ := extWhnfTm_red normFuel S hfp hwh
          have hSndGeneral :
              (match lowerNext chain ec pp none with
               | .ok rP =>
                   match rP.ty with
                   | .sigma A B => do
                       let eA ← eraseCoreTy A
                       let eB ← eraseCoreTy B
                       match eA, eB with
                       | _, none => finishLower exp_b { ty := B.tsubst1 (.fst pp), irTy := none, expr := .erased }
                       | none, some tB => do
                           let irP ← expectIR tB rP
                           finishLower exp_b { ty := B.tsubst1 (.fst pp), irTy := some tB, expr := .kept irP }
                       | some tA, some tB => do
                           let irP ← expectIR (.pair tA tB) rP
                           finishLower exp_b { ty := B.tsubst1 (.fst pp), irTy := some tB, expr := .kept (.snd irP) }
                   | _ => .error .expectedSigma
               | .error (.liveCubicalOp _) =>
                   if p' = pp then .error (.liveCubicalOp chain)
                   else lowerNext chain ec (.snd p') exp_b
               | .error err => .error err) = .ok res →
              LowerSound S ec (.snd p) T_b exp_b res := by
            intro hG
            cases hrP : lowerNext chain ec pp none with
            | error err =>
                rw [hrP] at hG
                cases err with
                | liveCubicalOp _ =>
                    by_cases hsame : p' = pp
                    · simp [hsame] at hG
                    · simp only [hsame, ↓reduceIte] at hG
                      have hred : TmRed S (.snd p) (.snd p1) := .snd_step hredP
                      exact lowerSound_of_tmRed hSig ht_b hred
                        (ihNext (.unOp hfp') (hred.sound hSig ht_b).2 hExpOnly hG)
                | unknownEntry _ | dependsOnAxiom _ _ | dependsOnOpaque _ _ | unsupportedEmptyType
                | erasedExportType | nonDataExportType | fuelExhausted _ | cannotInfer
                | expectedPi | expectedSigma | expectedSum | expectedList | irTypeMismatch => cases hG
            | ok rP =>
                rw [hrP] at hG; dsimp only at hG
                have hSP := ihSub ec p none hpTy (fun _ h => nomatch h) hrP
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
                        have hEr : eraseTyOpt (B.tsubst1 (.fst p)) = none := by
                          rw [eraseTyOpt_tsubst1]; exact hEBeq.symm
                        refine finishLower_sound hSig exp_b hExpOnly (.retype1 hSig (tyWf_inv_sigma (hpAB.tyWf hSig)).2 (.fst hpAB) (.unOp hfp)
                          ⟨hEr.symm, hBT, (fun _ h _ => nomatch h), ?_⟩) h3
                        intro γ ρ hρ
                        exact extRelSh_erased hEr ((HasType.snd hpAB).tsubst .nil hρ.subValid)
                    | some tB =>
                        cases eA with
                        | none =>
                            obtain ⟨irP, hirP, hFin⟩ := except_ok_bind h3
                            refine finishLower_sound hSig exp_b hExpOnly (.retype1 hSig (tyWf_inv_sigma (hpAB.tyWf hSig)).2 (.fst hpAB) (.unOp hfp)
                              ⟨by rw [eraseTyOpt_tsubst1]; exact hEBeq, hBT, (fun _ h _ => nomatch h), ?_⟩) hFin
                            intro γ ρ hρ
                            have hRelP0 := lowerRes_ir_extRelSh hSP hirP hρ
                            rw [hRty, eraseShape_sigma_ns hEAeq.symm hEBeq.symm] at hRelP0
                            have hRelP := ExtRelSh.conv (hSigEq.sym.tsubst .nil hρ.subValid) hRelP0
                            rw [ty_tsubst_tsubst1, eraseShape_tsubst1]
                            exact ExtRelSh.elim_sigR hSig hRelP
                        | some tA =>
                            obtain ⟨irP, hirP, hFin⟩ := except_ok_bind h3
                            refine finishLower_sound hSig exp_b hExpOnly (.retype1 hSig (tyWf_inv_sigma (hpAB.tyWf hSig)).2 (.fst hpAB) (.unOp hfp)
                              ⟨by rw [eraseTyOpt_tsubst1]; exact hEBeq, hBT, (fun _ h _ => nomatch h), ?_⟩) hFin
                            intro γ ρ hρ
                            have hRelP0 := lowerRes_ir_extRelSh hSP hirP hρ
                            rw [hRty, eraseShape_sigma_ss hEAeq.symm hEBeq.symm] at hRelP0
                            have hRelP := ExtRelSh.conv (hSigEq.sym.tsubst .nil hρ.subValid) hRelP0
                            have hPγ := hRelP.hasType
                            obtain ⟨t1, t2, hst, heq, h1r, h2r⟩ := ExtRelSh.elim_sigB hSig hRelP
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
                            have h2r' := ExtRelSh.conv (hTyConv1.trans hTyConv2) h2r
                            rw [ty_tsubst_tsubst1, eraseShape_tsubst1]
                            exact ExtRelSh.expand hSig (.snd hPγ) hSndSt hSndEq h2r'
          cases p' with
          | binOp op ap bp =>
              cases op with
              | pair =>
                  cases hfp' with
                  | @binOp _ _ _ _ a _ b _ hfa hfb =>
                  have hred : TmRed S (.snd p) b := (TmRed.snd_step hredP).trans .sigma_snd
                  exact lowerSound_of_tmRed hSig ht_b hred
                    (ihNext hfb (hred.sound hSig ht_b).2 hExpOnly hB)
              | _ => exact hSndGeneral hB
          | _ => exact hSndGeneral hB
  | .plam _ => simp [lowerTmWith.lowerBody] at hB
  | .papp pp r =>
      cases hf with
      | @dim1 _ _ _ _ p _ _ hfp =>
      simp only [lowerTmWith.lowerBody, Tm.dsubst1Fast_eq] at hB
      have hPappWhnf :
          (match extWhnfTm normFuel S pp with
           | none => Except.error (ExtractErr.fuelExhausted chain)
           | some (.plam body) => lowerNext chain ec (body.dsubst1 r) exp_b
           | some _ => Except.error (ExtractErr.liveCubicalOp chain)) = .ok res →
          LowerSound S ec (.papp p r) T_b exp_b res := by
        intro hW
        cases hwh : extWhnfTm normFuel S pp with
        | none => rw [hwh] at hW; cases hW
        | some p' =>
            rw [hwh] at hW
            cases p' with
            | plam bodyp =>
                obtain ⟨_, hredP, hfp'⟩ := extWhnfTm_red normFuel S hfp hwh
                cases hfp' with
                | @plam _ _ _ body _ hfbody =>
                have hred : TmRed S (.papp p r) (body.dsubst1 r) :=
                  (TmRed.papp_step hredP).trans .papp_plam
                exact lowerSound_of_tmRed hSig ht_b hred
                  (ihNext (hfbody.dsubst _) (hred.sound hSig ht_b).2 hExpOnly hW)
            | _ => cases hW
      cases pp with
      | plam bodyp =>
          cases hfp with
          | @plam _ _ _ body _ hfbody =>
          exact lowerSound_of_tmRed hSig ht_b .papp_plam
            (ihNext (hfbody.dsubst _) (TmRed.papp_plam.sound hSig ht_b).2 hExpOnly hB)
      | _ => exact hPappWhnf hB
  | .abort => simp [lowerTmWith.lowerBody] at hB
  | .split φ t1p ψ u1p =>
      cases hf with
      | dropped hd => exact hd.elim
      | @split _ _ _ _ _ t1 _ u1 _ hft hfu =>
      simp only [lowerTmWith.lowerBody] at hB
      cases hφ : extCofEval0 φ with
      | true =>
          rw [hφ] at hB; simp only [↓reduceIte] at hB
          have hred : TmRed S (.split φ t1 ψ u1) t1 := .split_l (extCofEval0_eq φ ▸ hφ)
          exact lowerSound_of_tmRed hSig ht_b hred
            (ihNext (hft.of_sat (extCofEval0_eq φ ▸ hφ)) (hred.sound hSig ht_b).2 hExpOnly hB)
      | false =>
          rw [hφ] at hB; simp only [Bool.false_eq_true, ↓reduceIte] at hB
          cases hψ : extCofEval0 ψ with
          | true =>
              rw [hψ] at hB; simp only [↓reduceIte] at hB
              have hred : TmRed S (.split φ t1 ψ u1) u1 := .split_r (extCofEval0_eq ψ ▸ hψ)
              exact lowerSound_of_tmRed hSig ht_b hred
                (ihNext (hfu.of_sat (extCofEval0_eq ψ ▸ hψ)) (hred.sound hSig ht_b).2 hExpOnly hB)
          | false => rw [hψ] at hB; simp at hB
  | .com Ap r r' φ t1p b1p =>
      cases hf with
      | @com _ _ _ A _ _ _ _ t1 _ b1 _ hfA hft hfb =>
      simp only [lowerTmWith.lowerBody, Tm.dsubst1Fast_eq, Ty.dsubst1Fast_eq] at hB
      by_cases hrr' : r = r'
      · subst hrr'
        simp only [↓reduceIte] at hB
        exact lowerSound_of_tmRed hSig ht_b .com_refl
          (ihNext hfb (TmRed.com_refl.sound hSig ht_b).2 hExpOnly hB)
      · simp only [hrr', ↓reduceIte] at hB
        cases hφ : extCofEval0 φ with
        | true =>
            rw [hφ] at hB; simp only [↓reduceIte] at hB
            have hred : TmRed S (.com A r r' φ t1 b1) (t1.dsubst1 r') := .com_face (extCofEval0_eq φ ▸ hφ)
            exact lowerSound_of_tmRed hSig ht_b hred
              (ihNext ((hft.of_sat (extCofEval0_eq φ ▸ hφ)).dsubst _) (hred.sound hSig ht_b).2 hExpOnly hB)
        | false =>
            rw [hφ] at hB; simp only [Bool.false_eq_true, ↓reduceIte] at hB
            cases hNormA : extNormTy normFuel S Ap with
            | none => rw [hNormA] at hB; cases hB
            | some Ap' =>
                rw [hNormA] at hB; dsimp only at hB
                obtain ⟨A', hredA, hfA'⟩ := extNormTy_red normFuel S hfA hNormA
                have hStepA : TmRed S (.com A r r' φ t1 b1) (.com A' r r' φ t1 b1) :=
                  .com_ty_step hredA
                have htA' : HasType S [] Γ (.com A' r r' φ t1 b1) T_b :=
                  (hStepA.sound hSig ht_b).2
                refine lowerSound_of_tmRed hSig ht_b hStepA ?_
                cases hguard : (isRefutable0 φ && Ap'.isF2Skeleton) with
                | true =>
                    rw [hguard] at hB; simp only [↓reduceIte] at hB
                    simp only [Bool.and_eq_true] at hguard
                    obtain ⟨href, hf2p⟩ := hguard
                    have hf2 : A'.isF2Skeleton = true := hfA'.isF2Skeleton_eq.trans hf2p
                    obtain ⟨hA'wf, ht1, hb1, _, hTyEq⟩ := htA'.inv_com hSig
                    have hAAp : TyEq S [] Γ.dshift A' Ap' := hA'wf.fills_closed hSig hfA'
                    have hAt : ∀ q : Dim 0, TyEq S [] Γ (A'.dsubst1 q) (Ap'.dsubst1 q) := hAAp.dsubst1_closed
                    obtain ⟨rB, hrB, hFin⟩ := except_ok_bind hB
                    have hSB := ihSub ec b1 (some (Ap'.dsubst1 r)) (.conv hb1 (hAt r))
                      (fun _ h => by cases h; rfl) hrB
                    have hRBty : rB.ty = Ap'.dsubst1 r :=
                      hSB.2.2.1 (Ap'.dsubst1 r) rfl (by rw [Ty.dsubst1, isF2Skeleton_dsubst]; exact hf2p)
                    have hIrEq : rB.irTy = eraseTyOpt (Ap'.dsubst1 r') := by
                      rw [hSB.1, hRBty, Ty.dsubst1, Ty.dsubst1, eraseTyOpt_dsubst, eraseTyOpt_dsubst]
                    have hComSound : LowerSound S ec (.com A' r r' φ t1 b1) T_b none
                        ⟨Ap'.dsubst1 r', rB.irTy, rB.expr⟩ := by
                      refine ⟨hIrEq, (hAt r').sym.trans hTyEq, (fun _ h _ => nomatch h), ?_⟩
                      intro γ ρ hρ
                      have hRelB := hSB.2.2.2 γ ρ hρ
                      rw [hRBty] at hRelB
                      replace hRelB := ExtRelSh.conv ((hAt r).sym.tsubst .nil hρ.subValid) hRelB
                      refine ExtRelSh.conv ((hAt r').tsubst .nil hρ.subValid) ?_
                      rw [ty_tsubst_dsubst1, Ty.dsubst1, eraseShape_dsubst, ← hfA'.eraseShape_eq] at hRelB
                      rw [ty_tsubst_dsubst1, Tm.tsubst, Ty.dsubst1, eraseShape_dsubst, ← hfA'.eraseShape_eq]
                      have hAγ : TyWf S [] .nil (A'.tsubst (TSub.dshift γ)) :=
                        hA'wf.tsubst .nil hρ.subValid.dshift
                      have htγ : HasType S [φ.dshift] .nil (t1.tsubst (TSub.dshift γ)) (A'.tsubst (TSub.dshift γ)) :=
                        ht1.tsubst .nil (hρ.subValid.dshift.faceCons φ.dshift)
                      have hf2γ : (A'.tsubst (TSub.dshift γ)).isF2Skeleton = true := by
                        rw [isF2Skeleton_tsubst]; exact hf2
                      have hres := com_refutable_extRelSh hSig hf2γ (r' := r') href hAγ htγ
                        (by rw [eraseShape_tsubst]; exact hRelB)
                      rw [eraseShape_tsubst] at hres; exact hres
                    exact finishLower_sound hSig exp_b hExpOnly hComSound hFin
                | false =>
                    rw [hguard] at hB; simp only [Bool.false_eq_true, ↓reduceIte] at hB
                    cases Ap' with
                    | glue α Tp ep Bp =>
                        cases hfA' with | glue hfT hfe hfB =>
                        exact lowerSound_of_tmRed hSig htA' .com_glue
                          (ihNext (.comGlueReduct hfT hfe hfB hft.extLiveTube hfb) (TmRed.com_glue.sound hSig htA').2 hExpOnly hB)
                    | binder bk A1 B1 =>
                        cases bk with
                        | pi =>
                            cases hfA' with | binder hfA1 hfB1 =>
                            exact lowerSound_of_tmRed hSig htA' .com_pi
                              (ihNext (.comPiReduct hfA1 hfB1 hft hfb) (TmRed.com_pi.sound hSig htA').2 hExpOnly hB)
                        | sigma =>
                            cases hfA' with | binder hfA1 hfB1 =>
                            exact lowerSound_of_tmRed hSig htA' .com_sigma
                              (ihNext (.comSigmaReduct hfA1 hfB1 hft hfb) (TmRed.com_sigma.sound hSig htA').2 hExpOnly hB)
                    | leaf lk =>
                        cases lk with
                        | u l =>
                            cases hfA' with | leaf =>
                            exact lowerSound_of_tmRed hSig htA' .com_u
                              (ihNext (.comUReduct hft hfb) (TmRed.com_u.sound hSig htA').2 hExpOnly hB)
                        | _ => cases hB
                    | el a =>
                        cases a with
                        | dim1 dop p d0 =>
                          cases dop with
                          | merid => cases hB
                          | papp =>
                            cases p with
                            | boolRec Cp scrp p1p p2p =>
                                cases d0 with
                                | var i =>
                                    have hi : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
                                    subst hi
                                    cases hfA' with | el hfa =>
                                    cases hfa with | dim1 hfp =>
                                    cases hfp with
                                    | @boolRec _ _ _ C _ scr _ p1 _ p2 _ hfC hfscr hfp1 hfp2 =>
                                    change (if (liftBool && isRefutable0 φ && scrp.whole && Cp.whole) = true then _ else _)
                                      = _ at hB
                                    cases hLift : (liftBool && isRefutable0 φ && scrp.whole && Cp.whole) with
                                    | false => rw [hLift] at hB; simp at hB
                                    | true =>
                                        rw [hLift] at hB; simp only [↓reduceIte] at hB
                                        simp only [Bool.and_eq_true] at hLift
                                        obtain ⟨⟨⟨_, href⟩, hws⟩, hwC⟩ := hLift
                                        obtain rfl := hfscr.eq_of_whole hws
                                        obtain rfl := hfC.eq_of_whole hwC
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
                                                have hSScr := ihSub ec scr0 (some .bool) hscr0
                                                  (fun _ h => by cases h; rfl) hrScr (.refl _)
                                                have hCom1T : HasType S [] Γ (.com (.el (.papp p1 (.var 0))) r r' φ t1 b1) T_b :=
                                                  .conv hCom1 hA1T
                                                have hS0 := ihSub ec (.com (.el (.papp p1 (.var 0))) r r' φ t1 b1)
                                                  exp_b hCom1T hExpOnly hr0 (.com (.el (.dim1 hfp1)) hft hfb)
                                                have hCom2R0 : HasType S [] Γ (.com (.el (.papp p2 (.var 0))) r r' φ t1 b1) r0.ty :=
                                                  .conv hCom2 ((hA2A1.trans hA1T).trans hS0.2.1.sym)
                                                have hS1 := ihSub ec (.com (.el (.papp p2 (.var 0))) r r' φ t1 b1)
                                                  (some r0.ty) hCom2R0 (fun _ h => by cases h; rfl) hr1
                                                  (.com (.el (.dim1 hfp2)) hft hfb)
                                                have hscrEq : scr0.dshift = scr := tryUnshiftTm0_sound hscr
                                                cases r0 with
                                                | mk r0ty r0ir r0ex =>
                                                    cases r0ex with
                                                    | erased =>
                                                        have hEr : eraseTyOpt r0ty = none := hS0.1.symm
                                                        refine finishLower_sound hSig exp_b hExpOnly
                                                          ⟨hEr.symm, hS0.2.1, (fun _ h _ => nomatch h), ?_⟩ h4
                                                        intro γ ρ hρ
                                                        exact extRelSh_erased hEr
                                                          ((HasType.conv htA' hS0.2.1.sym).tsubst .nil hρ.subValid)
                                                    | kept ir0 =>
                                                        rename_i T
                                                        by_cases hShEq : eraseShape r1.ty = eraseShape r0ty
                                                        · simp only [hShEq, ↓reduceIte] at h4
                                                          obtain ⟨ir1, hir1, hFin⟩ := except_ok_bind h4
                                                          refine finishLower_sound hSig exp_b hExpOnly
                                                            (res := ⟨r0ty, some T, .kept (.ite irScr ir0 ir1)⟩)
                                                            ⟨hS0.1, hS0.2.1, (fun _ h _ => nomatch h), ?_⟩ hFin
                                                          intro γ ρ hρ
                                                          have hRelScr := lowerRes_ir_extRelSh hSScr hirScr hρ
                                                          rw [hSScr.2.2.1 .bool rfl rfl] at hRelScr
                                                          have hRel0 := hS0.2.2.2 γ ρ hρ
                                                          have hRel1 := lowerRes_ir_extRelSh hS1 hir1 hρ
                                                          rw [hShEq] at hRel1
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
                                                              have hSt1 : CSteps S
                                                                  ((Tm.com (.el (.papp (.boolRec C scr p1 p2) (.var 0))) r r' φ t1 b1).tsubst γ)
                                                                  ((Tm.com (.el (.papp p1 (.var 0))) r r' φ t1 b1).tsubst γ) := by
                                                                simp only [Tm.tsubst, Ty.tsubst, hScrSub]
                                                                exact (CSteps.com_el_papp_boolRec hRelScr.2.2.1).trans
                                                                  (.single (.red (.com_ty_step (.el_cong (.papp_step .boolRec_true)))))
                                                              obtain ⟨hTmEq, _⟩ := hSt1.preserves hSig hComTy
                                                              exact ExtRelSh.expand hSig hComTy hSt1 hTmEq hRel0
                                                          | false =>
                                                              rw [hb] at hRelScr
                                                              simp only [Bool.false_eq_true, ↓reduceIte]
                                                              have hSt2 : CSteps S
                                                                  ((Tm.com (.el (.papp (.boolRec C scr p1 p2) (.var 0))) r r' φ t1 b1).tsubst γ)
                                                                  ((Tm.com (.el (.papp p2 (.var 0))) r r' φ t1 b1).tsubst γ) := by
                                                                simp only [Tm.tsubst, Ty.tsubst, hScrSub]
                                                                exact (CSteps.com_el_papp_boolRec hRelScr.2.2.1).trans
                                                                  (.single (.red (.com_ty_step (.el_cong (.papp_step .boolRec_false)))))
                                                              obtain ⟨hTmEq, _⟩ := hSt2.preserves hSig hComTy
                                                              exact ExtRelSh.expand hSig hComTy hSt2 hTmEq hRel1
                                                        · simp [hShEq] at h4
                                | zero | one => cases hB
                            | _ => cases hB
                        | _ => cases hB
                    | _ => cases hB
  | .fhcom Ap r r' φ t1p b1p =>
      cases hf with
      | @fhcom _ _ _ A _ _ _ _ t1 _ b1 _ hfA hft hfb =>
      simp only [lowerTmWith.lowerBody, Tm.dsubst1Fast_eq] at hB
      obtain ⟨hd, hAwf, ht1, hb1, hcap, hTyEq⟩ := ht_b.inv_fhcom hSig
      by_cases hrr' : r = r'
      · subst hrr'
        simp only [↓reduceIte] at hB
        have hb1T : HasType S [] Γ b1 T_b := .conv hb1 hTyEq
        obtain ⟨hIr, hRTy, hRExp, hRRel⟩ := ihNext hfb hb1T hExpOnly hB
        refine ⟨hIr, hRTy, hRExp, fun γ ρ hρ => ?_⟩
        have hFhTy : HasType S [] .nil ((Tm.fhcom A r r φ t1 b1).tsubst γ) (res.ty.tsubst γ) :=
          (HasType.conv ht_b hRTy.sym).tsubst .nil hρ.subValid
        have hStep : CStep S ((Tm.fhcom A r r φ t1 b1).tsubst γ) (b1.tsubst γ) := .fhcom_refl
        obtain ⟨hTmEq, _⟩ := hStep.preserves hSig hFhTy
        exact ExtRelSh.expand hSig hFhTy (.single hStep) hTmEq (hRRel γ ρ hρ)
      · simp only [hrr', ↓reduceIte] at hB
        cases hφ : extCofEval0 φ with
        | true =>
            rw [hφ] at hB; simp only [↓reduceIte] at hB
            have hφE := extCofEval0_sound hφ
            have ht1r' : HasType S [] Γ (t1.dsubst1 r') T_b := by
              have h0 := (ht1.dsubst1_face r').faceCut
                (fun c hc => by cases hc with | head => exact hφE | tail _ hm => nomatch hm)
              simp only [Ty.dsubst1, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id] at h0
              exact .conv h0 hTyEq
            obtain ⟨hIr, hRTy, hRExp, hRRel⟩ := ihNext ((hft.of_sat (extCofEval0_eq φ ▸ hφ)).dsubst _) ht1r' hExpOnly hB
            refine ⟨hIr, hRTy, hRExp, fun γ ρ hρ => ?_⟩
            have hRelT := hRRel γ ρ hρ
            rw [tm_tsubst_dsubst1] at hRelT
            have hFhTy : HasType S [] .nil ((Tm.fhcom A r r' φ t1 b1).tsubst γ) (res.ty.tsubst γ) :=
              (HasType.conv ht_b hRTy.sym).tsubst .nil hρ.subValid
            have hStep : CStep S ((Tm.fhcom A r r' φ t1 b1).tsubst γ)
                ((t1.tsubst (TSub.dshift γ)).dsubst1 r') := .fhcom_face hφ
            obtain ⟨hTmEq, _⟩ := hStep.preserves hSig hFhTy
            exact ExtRelSh.expand hSig hFhTy (.single hStep) hTmEq hRelT
        | false =>
            rw [hφ] at hB; simp only [Bool.false_eq_true, ↓reduceIte] at hB
            have hAAp : TyEq S [] Γ A Ap := hAwf.fills_closed hSig hfA
            cases hguard : (isRefutable0 φ && Ap.isF2Skeleton) with
            | true =>
                rw [hguard] at hB; simp only [↓reduceIte] at hB
                simp only [Bool.and_eq_true] at hguard
                obtain ⟨href, hf2p⟩ := hguard
                have hf2 : A.isF2Skeleton = true := hfA.isF2Skeleton_eq.trans hf2p
                obtain ⟨rB, hrB, hFin⟩ := except_ok_bind hB
                have hSB := ihSub ec b1 (some Ap) (.conv hb1 hAAp) (fun _ h => by cases h; rfl) hrB
                have hRBty : rB.ty = Ap := hSB.2.2.1 Ap rfl hf2p
                have hFhSound : LowerSound S ec (.fhcom A r r' φ t1 b1) T_b none rB := by
                  refine ⟨hSB.1, by rw [hRBty]; exact hAAp.sym.trans hTyEq, (fun _ h _ => nomatch h), ?_⟩
                  intro γ ρ hρ
                  have hRelB := hSB.2.2.2 γ ρ hρ
                  rw [hRBty, ← hfA.eraseShape_eq] at hRelB ⊢
                  replace hRelB := ExtRelSh.conv (hAAp.sym.tsubst .nil hρ.subValid) hRelB
                  refine ExtRelSh.conv (hAAp.tsubst .nil hρ.subValid) ?_
                  have hdγ : (A.tsubst γ).hasFhcom = true := by
                    cases A with
                    | leaf lk => cases lk <;> simp [Ty.hasFhcom, Ty.tsubst] at hd ⊢
                    | unOp op _ => cases op <;> simp [Ty.hasFhcom, Ty.tsubst] at hd ⊢
                    | binder bk _ _ => cases bk <;> simp [Ty.hasFhcom] at hd ⊢
                    | _ => simp [Ty.hasFhcom, Ty.tsubst] at hd ⊢
                  have hf2γ : (A.tsubst γ).isF2Skeleton = true := by
                    rw [isF2Skeleton_tsubst]; exact hf2
                  have hAγ : TyWf S [] .nil (A.tsubst γ) := hAwf.tsubst .nil hρ.subValid
                  have htγ : HasType S [φ.dshift] .nil (t1.tsubst (TSub.dshift γ)) (A.tsubst γ).dshift := by
                    have h0 := ht1.tsubst .nil (hρ.subValid.dshift.faceCons φ.dshift)
                    have hAd : A.dshift.tsubst (TSub.dshift γ) = (A.tsubst γ).dshift := by
                      rw [Ty.dshift, Ty.dshift, Ty.tsubst_dsubst_comm]; rfl
                    rw [hAd] at h0; exact h0
                  have hres := fhcom_refutable_extRelSh hSig hdγ hf2γ (r := r) (r' := r') href hAγ htγ
                    (by rw [eraseShape_tsubst]; exact hRelB)
                  rw [eraseShape_tsubst] at hres; exact hres
                exact finishLower_sound hSig exp_b hExpOnly hFhSound hFin
            | false => rw [hguard] at hB; simp at hB
  | .ann up Ap =>
      cases hf with
      | @ann _ _ _ u _ A _ hfu hfA =>
      simp only [lowerTmWith.lowerBody] at hB
      obtain ⟨hAwf, huA, hTyEq⟩ := ht_b.inv_ann hSig
      cases hNormA : extNormTy normFuel S Ap with
      | none => rw [hNormA] at hB; cases hB
      | some A' =>
          rw [hNormA] at hB; dsimp only at hB
          obtain ⟨hAA', _⟩ := extNormTy_sound hSig hfA hNormA hAwf
          have huA' : HasType S [] Γ u A' := .conv huA hAA'
          obtain ⟨rU, hrU, hFin⟩ := except_ok_bind hB
          have hSU := ihSub ec u (some A') huA' (fun _ h => by cases h; rfl) hrU
          have hAnnSound : LowerSound S ec (.ann u A) T_b none rU := by
            refine ⟨hSU.1, (hSU.2.1.trans hAA'.sym).trans hTyEq, (fun _ h _ => nomatch h), ?_⟩
            intro γ ρ hρ
            have hRelU := hSU.2.2.2 γ ρ hρ
            have hAToRU : TyEq S [] Γ A rU.ty := hAA'.trans hSU.2.1.sym
            have hAnnTy : HasType S [] .nil ((Tm.ann u A).tsubst γ) (rU.ty.tsubst γ) :=
              (HasType.conv (.ann hAwf huA) hAToRU).tsubst .nil hρ.subValid
            have hBeta : TmEq S [] .nil ((Tm.ann u A).tsubst γ) (u.tsubst γ) (rU.ty.tsubst γ) :=
              ((TmEq.ann_beta hAwf huA).conv hAToRU).tsubst .nil hρ.subValid
            exact ExtRelSh.expand hSig hAnnTy (.single .ann_beta) hBeta hRelU
          exact finishLower_sound hSig exp_b hExpOnly hAnnSound hFin
  | .glueTm φ Tp ep Bp up ap =>
      cases hf with
      | @glueTm _ _ _ _ T _ B _ e _ u _ a _ hfT hfe hfB hfu hfa =>
      simp only [lowerTmWith.lowerBody] at hB
      cases hφ : extCofEval0 φ with
      | true =>
          rw [hφ] at hB; simp only [↓reduceIte] at hB
          have hred : TmRed S (.glueTm φ T e B u a) u := .glueTm_face (extCofEval0_eq φ ▸ hφ)
          exact lowerSound_of_tmRed hSig ht_b hred
            (ihNext hfu (hred.sound hSig ht_b).2 hExpOnly hB)
      | false => rw [hφ] at hB; simp at hB
  | .unglue φ ep Bp gp =>
      cases hf with
      | @unglue _ _ _ _ B _ e _ g _ hfe hfB hfg =>
      simp only [lowerTmWith.lowerBody] at hB
      cases hφ : extCofEval0 φ with
      | true =>
          rw [hφ] at hB; simp only [↓reduceIte] at hB
          have hred : TmRed S (.unglue φ e B g) (.app (.fst e) g) := .unglue_face (extCofEval0_eq φ ▸ hφ)
          exact lowerSound_of_tmRed hSig ht_b hred
            (ihNext (.binOp (.unOp hfe) hfg) (hred.sound hSig ht_b).2 hExpOnly hB)
      | false =>
          rw [hφ] at hB; simp only [Bool.false_eq_true, ↓reduceIte] at hB
          cases hwh : extWhnfTm normFuel S gp with
          | none => rw [hwh] at hB; cases hB
          | some g' =>
              rw [hwh] at hB
              obtain ⟨_, hredG, hfg'⟩ := extWhnfTm_red normFuel S hfg hwh
              cases g' with
              | glueTm φ' T' e' B' u' a' =>
                  by_cases hmatch : (φ' = φ && e' = ep && B' = Bp && ep.whole && Bp.whole) = true
                  · simp only [hmatch, ↓reduceIte] at hB
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hmatch
                    obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hwe⟩, hwB⟩ := hmatch
                    -- The source has the same `e` and `B` at both places, since neither has a dropped tube.
                    cases hfg' with
                    | @glueTm _ _ _ _ _ _ _ _ _ _ _ _ a _ _ hfe' hfB' _ hfa =>
                    obtain rfl := hfe.eq_of_whole hwe
                    obtain rfl := hfB.eq_of_whole hwB
                    obtain rfl := hfe'.eq_of_whole hwe
                    obtain rfl := hfB'.eq_of_whole hwB
                    have hred := (TmRed.unglue_step (φ := φ') hredG).trans .unglue_beta
                    exact lowerSound_of_tmRed hSig ht_b hred
                      (ihNext hfa (hred.sound hSig ht_b).2 hExpOnly hB)
                  · dsimp only at hB
                    rw [ite_eq_right hmatch] at hB
                    cases hB
              | _ => cases hB
  | .nil =>
      cases hf
      cases exp_b with
      | none => simp [lowerTmWith.lowerBody] at hB
      | some E =>
          have hTE := hExpOnly E rfl; subst T_b
          cases E with
          | unOp op A =>
            cases op with
            | susp | trunc => simp [lowerTmWith.lowerBody] at hB
            | list =>
              simp only [lowerTmWith.lowerBody] at hB
              obtain ⟨eA, hEA, h1⟩ := except_ok_bind hB
              have hEAeq := eraseCoreTy_ok_eq hEA
              injection h1 with hr; subst hr
              refine ⟨by simp only [eraseTyOpt, eraseShape, EShape.toIR]; rw [show (eraseShape A).toIR = eA from hEAeq.symm],
                .refl (ht_b.tyWf hSig), fun _ h _ => by cases h; rfl, ?_⟩
              intro γ ρ hρ
              have hNilTy := ht_b.tsubst .nil hρ.subValid
              exact ⟨hNilTy, A.tsubst γ, .refl (hNilTy.tyWf hSig), .refl, .refl hNilTy⟩
          | leaf _ | sum _ _ | binder _ _ _ | pathP _ _ _ | el _ | glue _ _ _ _ | id _ _ _ | quot _ _ | pushout _ _ _ _ _ =>
              simp [lowerTmWith.lowerBody] at hB
  | .cons hp tp =>
      clear h
      cases hf with
      | @binOp _ _ _ _ h _ t _ hfh hft =>
      cases exp_b with
      | some E =>
          have hTE := hExpOnly E rfl; subst T_b
          cases E with
          | unOp op A =>
            cases op with
            | susp | trunc => simp [lowerTmWith.lowerBody] at hB
            | list =>
              simp only [lowerTmWith.lowerBody] at hB
              obtain ⟨eA, hEA, h1⟩ := except_ok_bind hB
              have hEAeq := eraseCoreTy_ok_eq hEA
              have hAf2 := eraseCoreTy_ok_f2 hEA
              obtain ⟨A', _, hh', ht', hListEq⟩ := ht_b.inv_cons hSig
              have hhA : HasType S [] Γ h A := .conv hh' hListEq.list_inj
              have htA : HasType S [] Γ t (.list A) := .conv ht' hListEq
              cases eA with
              | none =>
                  obtain ⟨rT, hrT, h2⟩ := except_ok_bind h1
                  obtain ⟨irT, hirT, h3⟩ := except_ok_bind h2
                  injection h3 with hr; subst hr
                  have hST := ihSub ec t (some (.list A)) htA (fun _ h => by cases h; rfl) hrT
                  refine ⟨by simp only [eraseTyOpt, eraseShape, EShape.toIR]; rw [show (eraseShape A).toIR = none from hEAeq.symm]; rfl,
                    .refl (ht_b.tyWf hSig), fun _ h _ => by cases h; rfl, ?_⟩
                  intro γ ρ hρ
                  have hConsTy := ht_b.tsubst .nil hρ.subValid
                  have hRelT := lowerRes_ir_extRelSh hST hirT hρ
                  rw [hST.2.2.1 (.list A) rfl (by simp [Ty.isF2Skeleton, hAf2])] at hRelT
                  refine ⟨hConsTy, A.tsubst γ, .refl (hConsTy.tyWf hSig),
                    h.tsubst γ, t.tsubst γ, .refl, .refl hConsTy, ?_, ExtRelSh.elim_list hRelT⟩
                  rw [show (eraseShape A).toIR = none from hEAeq.symm]
                  exact ⟨rfl, hhA.tsubst .nil hρ.subValid⟩
              | some tA =>
                  obtain ⟨rH, hrH, h2⟩ := except_ok_bind h1
                  obtain ⟨irH, hirH, h3⟩ := except_ok_bind h2
                  obtain ⟨rT, hrT, h4⟩ := except_ok_bind h3
                  obtain ⟨irT, hirT, h5⟩ := except_ok_bind h4
                  injection h5 with hr; subst hr
                  have hSH := ihSub ec h (some A) hhA (fun _ h => by cases h; rfl) hrH
                  have hST := ihSub ec t (some (.list A)) htA (fun _ h => by cases h; rfl) hrT
                  refine ⟨by simp only [eraseTyOpt, eraseShape, EShape.toIR]; rw [show (eraseShape A).toIR = some tA from hEAeq.symm]; rfl,
                    .refl (ht_b.tyWf hSig), fun _ h _ => by cases h; rfl, ?_⟩
                  intro γ ρ hρ
                  have hConsTy := ht_b.tsubst .nil hρ.subValid
                  have hRelH := lowerRes_ir_extRelSh hSH hirH hρ
                  rw [hSH.2.2.1 A rfl hAf2] at hRelH
                  have hRelT := lowerRes_ir_extRelSh hST hirT hρ
                  rw [hST.2.2.1 (.list A) rfl (by simp [Ty.isF2Skeleton, hAf2])] at hRelT
                  refine ⟨hConsTy, A.tsubst γ, .refl (hConsTy.tyWf hSig),
                    h.tsubst γ, t.tsubst γ, .refl, .refl hConsTy, ?_, ExtRelSh.elim_list hRelT⟩
                  rw [show (eraseShape A).toIR = some tA from hEAeq.symm]
                  exact ⟨rfl, hRelH⟩
          | leaf _ | sum _ _ | binder _ _ _ | pathP _ _ _ | el _ | glue _ _ _ _ | id _ _ _ | quot _ _ | pushout _ _ _ _ _ =>
              simp [lowerTmWith.lowerBody] at hB
      | none =>
          simp only [lowerTmWith.lowerBody] at hB
          obtain ⟨A0, _, hh0, ht0, hListEq0⟩ := ht_b.inv_cons hSig
          cases hrH : lowerNext chain ec hp none with
          | ok rH =>
              rw [hrH] at hB; dsimp only at hB
              have hSH := ihSub ec h none hh0 (fun _ h => nomatch h) hrH
              let A := rH.ty
              have hAA0 : TyEq S [] Γ A A0 := hSH.2.1
              have hhA : HasType S [] Γ h A := .conv hh0 hAA0.sym
              have htA : HasType S [] Γ t (.list A) := .conv ht0 (.list hAA0.sym)
              have hTyOut : TyEq S [] Γ (.list A) T_b := (TyEq.list hAA0).trans hListEq0
              obtain ⟨eA, hEA, h1⟩ := except_ok_bind hB
              have hEAeq := eraseCoreTy_ok_eq hEA
              have hAf2 := eraseCoreTy_ok_f2 hEA
              cases eA with
              | none =>
                  obtain ⟨rT, hrT, h2⟩ := except_ok_bind h1
                  obtain ⟨irT, hirT, h3⟩ := except_ok_bind h2
                  injection h3 with hr; subst hr
                  have hST := ihSub ec t (some (.list A)) htA (fun _ h => by cases h; rfl) hrT
                  refine ⟨by simp only [eraseTyOpt, eraseShape, EShape.toIR]; rw [show (eraseShape A).toIR = none from hEAeq.symm]; rfl,
                    hTyOut, (fun _ h _ => nomatch h), ?_⟩
                  intro γ ρ hρ
                  have hConsTy : HasType S [] .nil ((Tm.cons h t).tsubst γ) (.list (A.tsubst γ)) :=
                    (HasType.cons hhA htA).tsubst .nil hρ.subValid
                  have hRelT := lowerRes_ir_extRelSh hST hirT hρ
                  rw [hST.2.2.1 (.list A) rfl (by exact hAf2)] at hRelT
                  refine ⟨hConsTy, A.tsubst γ, .refl (hConsTy.tyWf hSig),
                    h.tsubst γ, t.tsubst γ, .refl, .refl hConsTy, ?_, ExtRelSh.elim_list hRelT⟩
                  rw [show (eraseShape A).toIR = none from hEAeq.symm]
                  exact ⟨rfl, hhA.tsubst .nil hρ.subValid⟩
              | some tA =>
                  obtain ⟨irH, hirH, h2⟩ := except_ok_bind h1
                  obtain ⟨rT, hrT, h3⟩ := except_ok_bind h2
                  obtain ⟨irT, hirT, h4⟩ := except_ok_bind h3
                  injection h4 with hr; subst hr
                  have hST := ihSub ec t (some (.list A)) htA (fun _ h => by cases h; rfl) hrT
                  refine ⟨by simp only [eraseTyOpt, eraseShape, EShape.toIR]; rw [show (eraseShape A).toIR = some tA from hEAeq.symm]; rfl,
                    hTyOut, (fun _ h _ => nomatch h), ?_⟩
                  intro γ ρ hρ
                  have hConsTy : HasType S [] .nil ((Tm.cons h t).tsubst γ) (.list (A.tsubst γ)) :=
                    (HasType.cons hhA htA).tsubst .nil hρ.subValid
                  have hRelH0 := lowerRes_ir_extRelSh hSH hirH hρ
                  have hRelH := ExtRelSh.conv (hAA0.sym.tsubst .nil hρ.subValid) hRelH0
                  have hRelT := lowerRes_ir_extRelSh hST hirT hρ
                  rw [hST.2.2.1 (.list A) rfl (by exact hAf2)] at hRelT
                  refine ⟨hConsTy, A.tsubst γ, .refl (hConsTy.tyWf hSig),
                    h.tsubst γ, t.tsubst γ, .refl, .refl hConsTy, ?_, ExtRelSh.elim_list hRelT⟩
                  rw [show (eraseShape A).toIR = some tA from hEAeq.symm]
                  exact ⟨rfl, hRelH⟩
          | error err =>
              rw [hrH] at hB
              cases err with
              | cannotInfer =>
                  obtain ⟨rT, hrT, h1⟩ := except_ok_bind hB
                  have hST := ihSub ec t none ht0 (fun _ h => nomatch h) hrT
                  cases hRty : rT.ty with
                  | leaf _ | sum _ _ | binder _ _ _ | pathP _ _ _ | el _ | glue _ _ _ _ | id _ _ _ | quot _ _ | pushout _ _ _ _ _ =>
                      rw [hRty] at h1; cases h1
                  | unOp op A =>
                    cases op with
                    | susp | trunc => rw [hRty] at h1; cases h1
                    | list =>
                      rw [hRty] at h1
                      have hListEq : TyEq S [] Γ (.list A) (.list A0) := by have h0 := hST.2.1; rw [hRty] at h0; exact h0
                      have hAA0 : TyEq S [] Γ A A0 := hListEq.list_inj
                      have hhA : HasType S [] Γ h A := .conv hh0 hAA0.sym
                      have htA : HasType S [] Γ t (.list A) := .conv ht0 hListEq.sym
                      have hTyOut : TyEq S [] Γ (.list A) T_b := hListEq.trans hListEq0
                      obtain ⟨eA, hEA, h2⟩ := except_ok_bind h1
                      have hEAeq := eraseCoreTy_ok_eq hEA
                      have hAf2 := eraseCoreTy_ok_f2 hEA
                      cases eA with
                      | none =>
                          obtain ⟨irT, hirT, h3⟩ := except_ok_bind h2
                          injection h3 with hr; subst hr
                          refine ⟨by simp only [eraseTyOpt, eraseShape, EShape.toIR]; rw [show (eraseShape A).toIR = none from hEAeq.symm]; rfl,
                            hTyOut, (fun _ h _ => nomatch h), ?_⟩
                          intro γ ρ hρ
                          have hConsTy : HasType S [] .nil ((Tm.cons h t).tsubst γ) (.list (A.tsubst γ)) :=
                            (HasType.cons hhA htA).tsubst .nil hρ.subValid
                          have hRelT0 := lowerRes_ir_extRelSh hST hirT hρ
                          rw [hRty] at hRelT0
                          have hRelT := ExtRelSh.conv (hListEq.sym.tsubst .nil hρ.subValid) hRelT0
                          refine ⟨hConsTy, A.tsubst γ, .refl (hConsTy.tyWf hSig),
                            h.tsubst γ, t.tsubst γ, .refl, .refl hConsTy, ?_, ExtRelSh.elim_list hRelT⟩
                          rw [show (eraseShape A).toIR = none from hEAeq.symm]
                          exact ⟨rfl, hhA.tsubst .nil hρ.subValid⟩
                      | some tA =>
                          obtain ⟨rH, hrH', h3⟩ := except_ok_bind h2
                          obtain ⟨irH, hirH, h4⟩ := except_ok_bind h3
                          obtain ⟨irT, hirT, h5⟩ := except_ok_bind h4
                          injection h5 with hr; subst hr
                          have hSH := ihSub ec h (some A) hhA (fun _ h => by cases h; rfl) hrH'
                          refine ⟨by simp only [eraseTyOpt, eraseShape, EShape.toIR]; rw [show (eraseShape A).toIR = some tA from hEAeq.symm]; rfl,
                            hTyOut, (fun _ h _ => nomatch h), ?_⟩
                          intro γ ρ hρ
                          have hConsTy : HasType S [] .nil ((Tm.cons h t).tsubst γ) (.list (A.tsubst γ)) :=
                            (HasType.cons hhA htA).tsubst .nil hρ.subValid
                          have hRelH := lowerRes_ir_extRelSh hSH hirH hρ
                          rw [hSH.2.2.1 A rfl hAf2] at hRelH
                          have hRelT0 := lowerRes_ir_extRelSh hST hirT hρ
                          rw [hRty] at hRelT0
                          have hRelT := ExtRelSh.conv (hListEq.sym.tsubst .nil hρ.subValid) hRelT0
                          refine ⟨hConsTy, A.tsubst γ, .refl (hConsTy.tyWf hSig),
                            h.tsubst γ, t.tsubst γ, .refl, .refl hConsTy, ?_, ExtRelSh.elim_list hRelT⟩
                          rw [show (eraseShape A).toIR = some tA from hEAeq.symm]
                          exact ⟨rfl, hRelH⟩
              | unknownEntry _ | dependsOnAxiom _ _ | dependsOnOpaque _ _ | liveCubicalOp _
              | unsupportedEmptyType | erasedExportType | nonDataExportType | fuelExhausted _
              | expectedPi | expectedSigma | expectedSum | expectedList | irTypeMismatch =>
                  cases hB
  | .listRec Cp zp cp scrp =>
      cases hf with
      | @listRec _ _ _ C _ z _ c _ scr _ hfC hfz hfc hfscr =>
      simp only [lowerTmWith.lowerBody, Ty.tsubstFast_eq, FastTSub.toTSub] at hB
      obtain ⟨A0, hA0wf, hCwf, hZTy, hCTy, hScrTy, hTyEq⟩ := ht_b.inv_listRec hSig
      cases hNormC : extNormTy normFuel S Cp with
      | none => rw [hNormC] at hB; cases hB
      | some C' =>
          rw [hNormC] at hB; dsimp only at hB
          obtain ⟨hCC', hC'wf⟩ := extNormTy_sound hSig hfC hNormC hCwf
          have hTyEq' : TyEq S [] Γ (C'.tsubst1 scr) T_b :=
            (hCC'.sym.tsubst1 ht_b.ctxWf hScrTy).trans hTyEq
          split at hB
          · cases hB
          · next hC =>
              have hECeq := eraseCoreTy_ok_eq hC
              have hEr : eraseTyOpt (C'.tsubst1 scr) = none := by rw [eraseTyOpt_tsubst1]; exact hECeq.symm
              refine finishLower_sound hSig exp_b hExpOnly (.retype1 hSig hC'wf hScrTy hfscr
                ⟨hEr.symm, hTyEq', (fun _ h _ => nomatch h), ?_⟩) hB
              intro γ ρ hρ
              have hTerm' : HasType S [] Γ (.listRec C z c scr) (C'.tsubst1 scr) :=
                .conv (.listRec hA0wf hCwf hZTy hCTy hScrTy) (hCC'.tsubst1 ht_b.ctxWf hScrTy)
              exact extRelSh_erased hEr (hTerm'.tsubst .nil hρ.subValid)
          · next T hC =>
              have hECeq := eraseCoreTy_ok_eq hC
              have hC'f2 := eraseCoreTy_ok_f2 hC
              obtain ⟨rScr, hrScr, h1⟩ := except_ok_bind hB
              have hSScr := ihSub ec scr none hScrTy (fun _ h => nomatch h) hrScr
              cases hRty : rScr.ty with
              | leaf _ | sum _ _ | binder _ _ _ | pathP _ _ _ | el _ | glue _ _ _ _ | id _ _ _ | quot _ _ | pushout _ _ _ _ _ =>
                  rw [hRty] at h1; cases h1
              | unOp op A =>
                cases op with
                | susp | trunc => rw [hRty] at h1; cases h1
                | list =>
                  rw [hRty] at h1
                  have hListEq : TyEq S [] Γ (.list A) (.list A0) := by have h0 := hSScr.2.1; rw [hRty] at h0; exact h0
                  have hAA0 : TyEq S [] Γ A A0 := hListEq.list_inj
                  have hAwf : TyWf S [] Γ A := (hAA0.tyWfs hSig).1
                  have hCC'_A : TyEq S [] (.snoc Γ (.list A)) C C' :=
                    hCC'.ctxConv1 (.list hAwf) hListEq
                  have hCwf_A : TyWf S [] (.snoc Γ (.list A)) C := (hCC'_A.tyWfs hSig).1
                  have hC'wf_A : TyWf S [] (.snoc Γ (.list A)) C' := (hCC'_A.tyWfs hSig).2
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
                  dsimp only at h1
                  split at h1
                  · cases h1
                  · next eA hA =>
                      have hEAeq := eraseCoreTy_ok_eq hA
                      obtain ⟨irScr, hirScr, h2⟩ := except_ok_bind h1
                      obtain ⟨rZ, hrZ, h3⟩ := except_ok_bind h2
                      obtain ⟨irZ, hirZ, h4⟩ := except_ok_bind h3
                      obtain ⟨irC, hirC, hFin⟩ := except_ok_bind h4
                      have hSZ := ihSub ec z (some (C'.tsubst1 .nil)) hZTy'
                        (fun _ h => by cases h; rfl) hrZ
                      refine finishLower_sound hSig exp_b hExpOnly (.retype1 hSig hC'wf hScrTy hfscr
                        ⟨by rw [eraseTyOpt_tsubst1]; exact hECeq, hTyEq', (fun _ h _ => nomatch h), ?_⟩) hFin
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
                        rw [hSZ.2.2.1 (C'.tsubst1 .nil) rfl (by rw [isF2Skeleton_tsubst]; exact hC'f2),
                          eraseShape_tsubst1, ty_tsubst_tsubst1] at h0; exact h0
                      have hRelScr0 := lowerRes_ir_extRelSh hSScr hirScr hρ
                      rw [hRty] at hRelScr0
                      have hRelScr := ExtRelSh.conv (hListEq.sym.tsubst .nil hSub) hRelScr0
                      simp only [OptIRExpr.eval, IRExpr.eval, Tm.tsubst, ty_tsubst_tsubst1, eraseShape_tsubst1]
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
                            intro w hw ⟨hst, hweq⟩
                            have hCeq := (TyEq.tsubst1_cong .nil hCγ hw hweq).sym
                            have hC'eq := (TyEq.tsubst1_cong .nil hC'γ hw hweq).sym
                            have hRecTy : HasType S [] .nil (.listRec Cγ z' c' w) (C'γ.tsubst1 w) :=
                              .conv (.listRec hA' hCγ hz' hc' hw) (hCC'γ.tsubst1 .nil hw)
                            have hRecSt : CSteps S (.listRec Cγ z' c' w) z' :=
                              (CSteps.listRec hst).trans (.single .listRec_nil)
                            have hRecEq : TmEq S [] .nil (.listRec Cγ z' c' w) z' (C'γ.tsubst1 w) :=
                              ((TmEq.listRec_cong hA' hCγ (.refl hCγ) (.refl hz') (.refl hc') hweq).trans
                                ((TmEq.listRec_nil hA' hCγ hz' hc').conv hCeq)).conv (hCC'γ.tsubst1 .nil hw)
                            exact ExtRelSh.expand hSig hRecTy hRecSt hRecEq (ExtRelSh.conv hC'eq hRelZ)
                        | cons y yr ihy =>
                            intro w hw ⟨hdTm, tlTm, hst, hweq, hhdRel, htlRel⟩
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
                            have hRecSt : CSteps S (.listRec Cγ z' c' w) (c'.tsubst3 hdTm tlTm ihTm) :=
                              (CSteps.listRec hst).trans (.single .listRec_cons)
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
                                have hSC := ihSub ec3 c (some (C'.tsubst TSub.listStep)) hCTy_A'
                                  (fun _ h => by cases h; rfl) hrC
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
                                rw [hSC.2.2.1 (C'.tsubst TSub.listStep) rfl (by rw [isF2Skeleton_tsubst]; exact hC'f2),
                                  eraseShape_tsubst, tm_tsubst_cons3, ty_tsubst_listStep_cons3] at hStepRel
                                exact ExtRelSh.expand hSig hRecTy hRecSt hRecEq (ExtRelSh.conv hC'eq hStepRel)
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
                                have hSC := ihSub ec3 c (some (C'.tsubst TSub.listStep)) hCTy_A'
                                  (fun _ h => by cases h; rfl) hrC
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
                                rw [hSC.2.2.1 (C'.tsubst TSub.listStep) rfl (by rw [isF2Skeleton_tsubst]; exact hC'f2),
                                  eraseShape_tsubst, tm_tsubst_cons3, ty_tsubst_listStep_cons3] at hStepRel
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
                                exact ExtRelSh.expand hSig hRecTy hRecSt hRecEq (ExtRelSh.conv hC'eq hStepRel)
                      exact hInd (irScr.eval ρ) (scr.tsubst γ) hRelScr.hasType (ExtRelSh.elim_list hRelScr)
  | .s1Rec C b l x =>
      simp only [lowerTmWith.lowerBody] at hB
      cases hwh : extWhnfTm normFuel S (.s1Rec C b l x) with
      | none => rw [hwh] at hB; cases hB
      | some t' =>
          rw [hwh] at hB
          by_cases heq : t' = .s1Rec C b l x
          · simp [heq] at hB
          · simp only [heq, ↓reduceIte] at hB
            obtain ⟨_, hred, hf'⟩ := extWhnfTm_red normFuel S hf hwh
            exact lowerSound_of_tmRed hSig ht_b hred
              (ihNext hf' (hred.sound hSig ht_b).2 hExpOnly hB)
  | .suspRec C nTerm sTerm m x =>
      simp only [lowerTmWith.lowerBody] at hB
      cases hwh : extWhnfTm normFuel S (.suspRec C nTerm sTerm m x) with
      | none => rw [hwh] at hB; cases hB
      | some t' =>
          rw [hwh] at hB
          by_cases heq : t' = .suspRec C nTerm sTerm m x
          · simp [heq] at hB
          · simp only [heq, ↓reduceIte] at hB
            obtain ⟨_, hred, hf'⟩ := extWhnfTm_red normFuel S hf hwh
            exact lowerSound_of_tmRed hSig ht_b hred
              (ihNext hf' (hred.sound hSig ht_b).2 hExpOnly hB)
  | .truncRec C f sq x =>
      simp only [lowerTmWith.lowerBody] at hB
      cases hwh : extWhnfTm normFuel S (.truncRec C f sq x) with
      | none => rw [hwh] at hB; cases hB
      | some t' =>
          rw [hwh] at hB
          by_cases heq : t' = .truncRec C f sq x
          · simp [heq] at hB
          · simp only [heq, ↓reduceIte] at hB
            obtain ⟨_, hred, hf'⟩ := extWhnfTm_red normFuel S hf hwh
            exact lowerSound_of_tmRed hSig ht_b hred
              (ihNext hf' (hred.sound hSig ht_b).2 hExpOnly hB)
  | .idRec A a0 C dTerm e =>
      simp only [lowerTmWith.lowerBody] at hB
      cases hwh : extWhnfTm normFuel S (.idRec A a0 C dTerm e) with
      | none => rw [hwh] at hB; cases hB
      | some t' =>
          rw [hwh] at hB
          by_cases heq : t' = .idRec A a0 C dTerm e
          · simp [heq] at hB
          · simp only [heq, ↓reduceIte] at hB
            obtain ⟨_, hred, hf'⟩ := extWhnfTm_red normFuel S hf hwh
            exact lowerSound_of_tmRed hSig ht_b hred
              (ihNext hf' (hred.sound hSig ht_b).2 hExpOnly hB)
  | .quotRec C f eq tr x =>
      simp only [lowerTmWith.lowerBody] at hB
      cases hwh : extWhnfTm normFuel S (.quotRec C f eq tr x) with
      | none => rw [hwh] at hB; cases hB
      | some t' =>
          rw [hwh] at hB
          by_cases heq : t' = .quotRec C f eq tr x
          · simp [heq] at hB
          · simp only [heq, ↓reduceIte] at hB
            obtain ⟨_, hred, hf'⟩ := extWhnfTm_red normFuel S hf hwh
            exact lowerSound_of_tmRed hSig ht_b hred
              (ihNext hf' (hred.sound hSig ht_b).2 hExpOnly hB)
  | .pushoutRec M fl fr fg x =>
      simp only [lowerTmWith.lowerBody] at hB
      cases hwh : extWhnfTm normFuel S (.pushoutRec M fl fr fg x) with
      | none => rw [hwh] at hB; cases hB
      | some t' =>
          rw [hwh] at hB
          by_cases heq : t' = .pushoutRec M fl fr fg x
          · simp [heq] at hB
          · simp only [heq, ↓reduceIte] at hB
            obtain ⟨_, hred, hf'⟩ := extWhnfTm_red normFuel S hf hwh
            exact lowerSound_of_tmRed hSig ht_b hred
              (ihNext hf' (hred.sound hSig ht_b).2 hExpOnly hB)
  | .coeHit A r r' b =>
      simp only [lowerTmWith.lowerBody] at hB
      cases hwh : extWhnfTm normFuel S (.coeHit A r r' b) with
      | none => rw [hwh] at hB; cases hB
      | some t' =>
          rw [hwh] at hB
          by_cases heq : t' = .coeHit A r r' b
          · simp [heq] at hB
          · simp only [heq, ↓reduceIte] at hB
            obtain ⟨_, hred, hf'⟩ := extWhnfTm_red normFuel S hf hwh
            exact lowerSound_of_tmRed hSig ht_b hred
              (ihNext hf' (hred.sound hSig ht_b).2 hExpOnly hB)
  | .cEmpty _ | .cUnit _ | .cBool _ | .cNat _ | .cU _ _
  | .cSum _ _ | .cPi _ _ | .cSigma _ _ | .cPathP _ _ _ | .cGlue _ _ _ _
  | .lift _ | .cList _ | .base | .loop _ | .cS1 _
  | .north | .south | .merid _ _ | .cSusp _
  | .inTrunc _ | .squash _ _ _ | .cTrunc _
  | .idIn _ _ | .cId _ _ _
  | .quotIn _ | .quotEq _ _ _ _ | .quotTrunc _ _ _ _ _ _ | .cQuot _ _
  | .inlP _ | .inrP _ | .glueP _ _ _ _ | .cPushout _ _ _ _ _ =>
      simp [lowerTmWith.lowerBody] at hB

theorem lowerTm_sound {S : Sig} (hSig : SigWf S) (liftBool : Bool) :
    ∀ (fuel : Nat) {chain : List DeclId} {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy}
      {ec : ECtx n Γ irΓ} {t t' : Tm 0 n} {T_true : Ty 0 n} {exp : Option (Ty 0 n)}
      {res : LowerRes n irΓ},
      TmFills False t t' → HasType S [] Γ t T_true → (∀ E, exp = some E → T_true = E) →
      lowerTm liftBool fuel S chain ec t' exp = .ok res →
      LowerSound S ec t T_true exp res
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, h => by cases h
  | fuel + 1, _, _, _, _, ec, _, _, _, exp, _, hf, ht, hExp, h =>
      lowerTmWith_sound hSig liftBool (fuel + 1)
        (fun hf' ht' hExp' h' => lowerTm_sound hSig liftBool fuel hf' ht' hExp' h') ec exp hf ht hExp h


end Feijoa.Extract
