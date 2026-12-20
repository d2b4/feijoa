module

public import Feijoa.Rules.Inversion.CtxCong

@[expose] public section

namespace Feijoa.Rules

open Feijoa.Syntax

/-! ## 4. Typing of Kan Reducts (`fhcomFill`, `*_fhcom`, `comPi`, `comSigma`, `comPathP`) & Full Presupposition -/

theorem dsub_wk1_shift {d : Nat} :
    DSub.comp DSub.wk1 (DSub.shift (d := d)) = DSub.comp DSub.shift DSub.shift := by
  funext i; rfl

theorem faceCtx_wk1_dshift {d : Nat} (Φ : FaceCtx d) :
    Φ.dshift.dsubst DSub.wk1 = Φ.dshift.dshift := by
  rw [faceCtx_dshift_eq, faceCtx_dshift_eq,
    FaceCtx.dsubst_comp, FaceCtx.dsubst_comp, dsub_wk1_shift]

theorem ty_tsubst1_dsubst1 {d n : Nat} (A : Ty (d + 1) (n + 1)) (u : Tm (d + 1) n) (r : Dim d) :
    (A.tsubst1 u).dsubst1 r = (A.dsubst1 r).tsubst1 (u.dsubst1 r) :=
  Ty.tsubst1_dsubst (DSub.single r) A u

theorem ty_tshift_dsubst1 {d n : Nat} (A : Ty (d + 1) n) (r : Dim d) :
    A.tshift.dsubst1 r = (A.dsubst1 r).tshift :=
  Ty.dsubst_tren_comm (DSub.single r) TRen.shift A

theorem ty_replace0_dsubst1 {d n : Nat} (B : Ty (d + 1) (n + 1)) (u : Tm (d + 1) (n + 1)) (r : Dim d) :
    (B.tsubst (TSub.replace0 u)).dsubst1 r = (B.dsubst1 r).tsubst (TSub.replace0 (u.dsubst1 r)) := by
  rw [Ty.dsubst1, Ty.tsubst_dsubst_comm, TSub.replace0_dsubst]

theorem faceCtx_wk1_dshift_cons {d : Nat} (φ : Cof d) (Φ : FaceCtx d) :
    FaceCtx.dsubst DSub.wk1 (φ.dshift :: Φ.dshift) = φ.dshift.dshift :: Φ.dshift.dshift := by
  change (φ.dshift.dsubst DSub.wk1) :: (Φ.dshift.dsubst DSub.wk1) = _
  rw [faceCtx_wk1_dshift]
  congr 1
  simp only [Cof.dshift, Cof.dsubst_comp, dsub_wk1_shift]

theorem ctx_wk1_dshift {d n : Nat} (Γ : Ctx d n) :
    Γ.dshift.dsubst DSub.wk1 = Γ.dshift.dshift := by
  simp only [Ctx.dshift, Ctx.dsubst_comp, dsub_wk1_shift]

theorem ty_wk1_dshift {d n : Nat} (A : Ty d n) :
    A.dshift.dsubst DSub.wk1 = A.dshift.dshift := by
  simp only [Ty.dshift, Ty.dsubst_comp, dsub_wk1_shift]

theorem tm_single_dshift_wk1 {d n : Nat} (t : Tm (d + 1) n) (r : Dim d) :
    (t.dsubst DSub.wk1).dsubst1 r.dshift = (t.dsubst1 r).dshift := by
  simp only [Tm.dsubst1, Tm.dshift, Tm.dsubst_comp, DSub.single_dshift_wk1]

theorem tm_single_var0_wk1 {d n : Nat} (t : Tm (d + 1) n) :
    (t.dsubst DSub.wk1).dsubst1 (.var 0) = t := by
  simp only [Tm.dsubst1, Tm.dsubst_comp, DSub.single_var0_wk1, Tm.dsubst_id]

theorem ty_single_dshift_wk1 {d n : Nat} (A : Ty (d + 1) n) (r : Dim d) :
    (A.dsubst DSub.wk1).dsubst1 r.dshift = (A.dsubst1 r).dshift := by
  simp only [Ty.dsubst1, Ty.dshift, Ty.dsubst_comp, DSub.single_dshift_wk1]

theorem ty_single_var0_wk1 {d n : Nat} (A : Ty (d + 1) n) :
    (A.dsubst DSub.wk1).dsubst1 (.var 0) = A := by
  simp only [Ty.dsubst1, Ty.dsubst_comp, DSub.single_var0_wk1, Ty.dsubst_id]

theorem TyWf.dsubst1_snoc {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {B : Ty (d + 1) (n + 1)} (hB : TyWf S Φ.dshift (.snoc Γ.dshift A) B)
    (r : Dim d) : TyWf S Φ (.snoc Γ (A.dsubst1 r)) (B.dsubst1 r) := by
  have h := hB.dsubst (DSub.single r)
  rw [faceCtx_dsubst1_dshift] at h
  simp only [Ctx.dsubst, Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id] at h
  exact h

theorem comPiReduct_hasType {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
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

theorem comSigmaReduct_hasType {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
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

theorem comPathPReduct_hasType {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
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


theorem CofEq.dshift {d : Nat} {Φ : FaceCtx d} {φ ψ : Cof d}
    (h : CofEq Φ φ ψ) : CofEq Φ.dshift φ.dshift ψ.dshift := by
  rw [faceCtx_dshift_eq]; exact h.dsubst DSub.shift

theorem faceEntails_of_entails {d : Nat} {Φ : FaceCtx d} {φ : Cof d}
    (h : CofEntails Φ φ) : FaceEntails Φ (φ :: Φ) := by
  intro χ hm
  cases hm with
  | head => exact h
  | tail _ h' => exact .hyp h'

theorem faceEntails_cons_of_cofEq {d : Nat} {Φ : FaceCtx d} {φ₁ φ₂ : Cof d}
    (h : CofEq Φ φ₁ φ₂) : FaceEntails (φ₂ :: Φ) (φ₁ :: Φ) := by
  intro χ hm
  cases hm with
  | head => exact h.2
  | tail _ h' => exact .hyp (List.mem_cons_of_mem _ h')

theorem faceEntails_cons2_of_cofEq {d : Nat} {Φ : FaceCtx d} {φ₁ φ₂ ψ₁ ψ₂ : Cof d}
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

theorem cofEntails_or_of_cofEq {d : Nat} {Φ : FaceCtx d} {φ₁ φ₂ ψ₁ ψ₂ : Cof d}
    (hcov : CofEntails Φ (.cor φ₁ ψ₁)) (hφ : CofEq Φ φ₁ φ₂) (hψ : CofEq Φ ψ₁ ψ₂) :
    CofEntails Φ (.cor φ₂ ψ₂) :=
  .or_elim (.or_l hφ.1) (.or_r hψ.1) hcov

theorem TyWf.inv_pi {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {B : Ty d (n + 1)} :
    TyWf S Φ Γ (.pi A B) → TyWf S Φ Γ A ∧ TyWf S Φ (.snoc Γ A) B
  | .pi hA hB => ⟨hA, hB⟩

theorem TyWf.inv_sigma {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {B : Ty d (n + 1)} :
    TyWf S Φ Γ (.sigma A B) → TyWf S Φ Γ A ∧ TyWf S Φ (.snoc Γ A) B
  | .sigma hA hB => ⟨hA, hB⟩

theorem TyWf.inv_sum {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B : Ty d n} :
    TyWf S Φ Γ (.sum A B) → TyWf S Φ Γ A ∧ TyWf S Φ Γ B
  | .sum hA hB => ⟨hA, hB⟩

theorem TyWf.inv_pathP {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {a0 a1 : Tm d n} :
    TyWf S Φ Γ (.pathP A a0 a1) →
      TyWf S Φ.dshift Γ.dshift A ∧ HasType S Φ Γ a0 (A.dsubst1 .zero) ∧ HasType S Φ Γ a1 (A.dsubst1 .one)
  | .pathP hA h0 h1 => ⟨hA, h0, h1⟩

theorem TyWf.inv_el {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {a : Tm d n} :
    TyWf S Φ Γ (.el a) → ∃ l, HasType S Φ Γ a (.u l)
  | .el ha => ⟨_, ha⟩

theorem TyWf.inv_glue {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {φ : Cof d} {T B : Ty d n} {e : Tm d n} :
    TyWf S Φ Γ (.glue φ T e B) →
      TyWf S (φ :: Φ) Γ T ∧ TyWf S Φ Γ B ∧ HasType S (φ :: Φ) Γ e (equivTy T B)
  | .glue hT hB he => ⟨hT, hB, he⟩

theorem TyWf.inv_list {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} :
    TyWf S Φ Γ (.list A) → TyWf S Φ Γ A
  | .list hA => hA

theorem TyWf.inv_susp {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} :
    TyWf S Φ Γ (.susp A) → TyWf S Φ Γ A
  | .susp hA => hA

theorem TyWf.inv_trunc {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} :
    TyWf S Φ Γ (.trunc A) → TyWf S Φ Γ A
  | .trunc hA => hA

theorem TyWf.inv_id {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {a0 a1 : Tm d n} :
    TyWf S Φ Γ (.id A a0 a1) → TyWf S Φ Γ A ∧ HasType S Φ Γ a0 A ∧ HasType S Φ Γ a1 A
  | .id hA h0 h1 => ⟨hA, h0, h1⟩

theorem TyWf.inv_quot {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {R : Ty d (n + 2)} :
    TyWf S Φ Γ (.quot A R) → TyWf S Φ Γ A ∧ TyWf S Φ (.snoc (.snoc Γ A) A.tshift) R
  | .quot hA hR => ⟨hA, hR⟩

theorem TyWf.inv_pushout {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B C : Ty d n} {f g : Tm d n} :
    TyWf S Φ Γ (.pushout A B C f g) →
      TyWf S Φ Γ A ∧ TyWf S Φ Γ B ∧ TyWf S Φ Γ C ∧
      HasType S Φ Γ f (.pi C A.tshift) ∧ HasType S Φ Γ g (.pi C B.tshift)
  | .pushout hA hB hC hf hg => ⟨hA, hB, hC, hf, hg⟩

/-! ### `F3` Helper Typing: `hfiber`, `isContr`, `isEquivTy`, `equivTy`, `idEquiv`, `comGlueReduct`, `comUReduct` -/

private theorem ty_tshift_tren_lift_shift {d n : Nat} (A : Ty d n) :
    A.tshift.tren (TRen.lift TRen.shift) = A.tshift.tshift := by
  rw [Ty.tshift, Ty.tshift, Ty.tren_comp, Ty.tren_comp]; rfl

private theorem tm_tshift_tren_lift_shift {d n : Nat} (t : Tm d n) :
    t.tshift.tren (TRen.lift TRen.shift) = t.tshift.tshift := by
  rw [Tm.tshift, Tm.tshift, Tm.tren_comp, Tm.tren_comp]; rfl

theorem ty_tshift_tsubst1 {d n : Nat} (A : Ty d n) (u : Tm d n) :
    A.tshift.tsubst1 u = A := by
  rw [Ty.tshift, Ty.tsubst1, Ty.tsubst_tren]; exact Ty.tsubst_id A

private theorem tm_tshift_tsubst1 {d n : Nat} (t u : Tm d n) :
    t.tshift.tsubst1 u = t := by
  rw [Tm.tshift, Tm.tsubst1, Tm.tsubst_tren]; exact Tm.tsubst_id t

theorem ty_tshift_lift_tsubst1_var0 {d n : Nat} (B : Ty d (n + 1)) :
    (B.tren (TRen.lift TRen.shift)).tsubst1 (.var 0) = B := by
  rw [Ty.tsubst1, Ty.tsubst_tren]
  have h : (fun x : Fin (n + 1) => TSub.single (d := d) (Tm.var 0) (TRen.lift TRen.shift x)) = TSub.id := by
    funext x; refine Fin.cases rfl (fun _ => rfl) x
  rw [h, Ty.tsubst_id]

theorem ty_dshift_lift_dsubst1_var0 {d n : Nat} (A : Ty (d + 1) n) :
    (A.dsubst (DSub.lift DSub.shift)).dsubst1 (.var 0) = A := by
  rw [Ty.dsubst1, Ty.dsubst_comp]
  have h : DSub.comp (DSub.single (d := d + 1) (.var 0)) (DSub.lift DSub.shift) = DSub.id := by
    funext i; refine Fin.cases rfl (fun _ => rfl) i
  rw [h, Ty.dsubst_id]

theorem ty_tshift_tsubst_single {d n : Nat} (A : Ty d n) (u : Tm d n) :
    A.tshift.tsubst (TSub.single u) = A := ty_tshift_tsubst1 A u

private theorem tm_tshift_tsubst_single {d n : Nat} (t u : Tm d n) :
    t.tshift.tsubst (TSub.single u) = t := tm_tshift_tsubst1 t u

theorem ty_dshift_tshift {d n : Nat} (A : Ty d n) :
    A.dshift.tshift = A.tshift.dshift :=
  (Ty.dsubst_tren_comm DSub.shift TRen.shift A).symm

private theorem tm_dshift_tshift {d n : Nat} (t : Tm d n) :
    t.dshift.tshift = t.tshift.dshift :=
  (Tm.dsubst_tren_comm DSub.shift TRen.shift t).symm

private theorem tsub_dshift_single {d n : Nat} (u : Tm d n) :
    TSub.dshift (TSub.single u) = TSub.single u.dshift := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

private theorem tsub_dshift_lift_single {d n : Nat} (u : Tm d n) :
    TSub.dshift (TSub.lift (TSub.single u)) = TSub.lift (TSub.single u.dshift) := by
  funext x
  refine Fin.cases rfl (fun y => ?_) x
  refine Fin.cases ?_ (fun _ => rfl) y
  exact (tm_dshift_tshift u).symm

theorem hfiber_tyWf {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B : Ty d n} {f b : Tm d n}
    (hA : TyWf S Φ Γ A) (hB : TyWf S Φ Γ B)
    (hf : HasType S Φ Γ f (.pi A B.tshift)) (hb : HasType S Φ Γ b B) :
    TyWf S Φ Γ (hfiber A B f b) := by
  have hΓ := hA.ctxWf
  have hf1 : HasType S Φ (.snoc Γ A) f.tshift (.pi A.tshift (B.tshift.tren (TRen.lift TRen.shift))) :=
    hf.tshift hΓ hA
  have happ : HasType S Φ (.snoc Γ A) (.app f.tshift (.var 0)) B.tshift := by
    have h := HasType.app hf1 (.var (.snoc hΓ hA) 0)
    rw [ty_tshift_tren_lift_shift, ty_tshift_tsubst1] at h
    exact h
  have hBdt : TyWf S Φ.dshift (Ctx.snoc Γ A).dshift B.dshift.tshift := by
    rw [ty_dshift_tshift]; exact (TyWf.tshift hΓ hA hB).dshift
  have hBdt_eq : ∀ r : Dim d, B.dshift.tshift.dsubst1 r = B.tshift := fun r => by
    rw [ty_dshift_tshift, Ty.dsubst1_dshift]
  exact .sigma hA (.pathP hBdt (by rw [hBdt_eq]; exact happ) (by rw [hBdt_eq]; exact hb.tshift hΓ hA))

theorem isContr_tyWf {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}
    (hA : TyWf S Φ Γ A) : TyWf S Φ Γ (isContr A) := by
  have hΓ := hA.ctxWf
  have hΓ1 : CtxWf S Φ (.snoc Γ A) := .snoc hΓ hA
  have hA1 : TyWf S Φ (.snoc Γ A) A.tshift := TyWf.tshift hΓ hA hA
  have hΓ2 : CtxWf S Φ (.snoc (.snoc Γ A) A.tshift) := .snoc hΓ1 hA1
  have hA2 : TyWf S Φ (.snoc (.snoc Γ A) A.tshift) A.tshift.tshift := TyWf.tshift hΓ1 hA1 hA1
  have hAdtt : TyWf S Φ.dshift (Ctx.snoc (.snoc Γ A) A.tshift).dshift A.dshift.tshift.tshift := by
    rw [ty_dshift_tshift, ty_dshift_tshift]; exact hA2.dshift
  have hAdtt_eq : ∀ r : Dim d, A.dshift.tshift.tshift.dsubst1 r = A.tshift.tshift := fun r => by
    rw [ty_dshift_tshift, ty_dshift_tshift, Ty.dsubst1_dshift]
  exact .sigma hA (.pi hA1 (.pathP hAdtt (by rw [hAdtt_eq]; exact .var hΓ2 1) (by rw [hAdtt_eq]; exact .var hΓ2 0)))

theorem isEquivTy_tyWf {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B : Ty d n} {f : Tm d n}
    (hA : TyWf S Φ Γ A) (hB : TyWf S Φ Γ B) (hf : HasType S Φ Γ f (.pi A B.tshift)) :
    TyWf S Φ Γ (isEquivTy A B f) := by
  have hΓ := hA.ctxWf
  have hf1 : HasType S Φ (.snoc Γ B) f.tshift (.pi A.tshift B.tshift.tshift) := by
    have h := hf.tshift hΓ hB
    change HasType S Φ (.snoc Γ B) f.tshift (.pi A.tshift (B.tshift.tren (TRen.lift TRen.shift))) at h
    rw [ty_tshift_tren_lift_shift] at h
    exact h
  exact .pi hB (isContr_tyWf (hfiber_tyWf (TyWf.tshift hΓ hB hA) (TyWf.tshift hΓ hB hB) hf1 (.var (.snoc hΓ hB) 0)))

theorem equivTy_tyWf {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n}
    (hA : TyWf S Φ Γ A) (hB : TyWf S Φ Γ B) : TyWf S Φ Γ (equivTy A B) := by
  have hΓ := hA.ctxWf
  have hFun : TyWf S Φ Γ (.pi A B.tshift) := .pi hA (TyWf.tshift hΓ hA hB)
  have hv : HasType S Φ (.snoc Γ (.pi A B.tshift)) (.var 0) (.pi A.tshift B.tshift.tshift) := by
    have h := HasType.var (.snoc hΓ hFun) 0
    change HasType S Φ _ (.var 0) (.pi A.tshift (B.tshift.tren (TRen.lift TRen.shift))) at h
    rw [ty_tshift_tren_lift_shift] at h
    exact h
  exact .sigma hFun (isEquivTy_tyWf (TyWf.tshift hΓ hFun hA) (TyWf.tshift hΓ hFun hB) hv)

theorem hfiber_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A1 A2 B1 B2 : Ty d n} {f1 f2 b1 b2 : Tm d n}
    (hA1 : TyWf S Φ Γ A1) (hA : TyEq S Φ Γ A1 A2) (hB : TyEq S Φ Γ B1 B2)
    (hf : TmEq S Φ Γ f1 f2 (.pi A1 B1.tshift)) (hb : TmEq S Φ Γ b1 b2 B1) :
    TyEq S Φ Γ (hfiber A1 B1 f1 b1) (hfiber A2 B2 f2 b2) := by
  have hΓ := hA1.ctxWf
  have hf1 := hf.tshift hΓ hA1
  have happ : TmEq S Φ (.snoc Γ A1) (.app f1.tshift (.var 0)) (.app f2.tshift (.var 0)) B1.tshift := by
    have h := TmEq.app_cong hf1 (.refl (.var (.snoc hΓ hA1) 0))
    rw [ty_tshift_tren_lift_shift, ty_tshift_tsubst1] at h
    exact h
  have hBdt : TyEq S Φ.dshift (Ctx.snoc Γ A1).dshift B1.dshift.tshift B2.dshift.tshift := by
    rw [ty_dshift_tshift, ty_dshift_tshift]; exact (hB.tshift hΓ hA1).dshift
  have hBdt_eq : ∀ r : Dim d, B1.dshift.tshift.dsubst1 r = B1.tshift := fun r => by
    rw [ty_dshift_tshift, Ty.dsubst1_dshift]
  exact .sigma hA1 hA (.pathP hBdt (by rw [hBdt_eq]; exact happ) (by rw [hBdt_eq]; exact hb.tshift hΓ hA1))

theorem isContr_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A1 A2 : Ty d n}
    (hA1 : TyWf S Φ Γ A1) (hA : TyEq S Φ Γ A1 A2) :
    TyEq S Φ Γ (isContr A1) (isContr A2) := by
  have hΓ := hA1.ctxWf
  have hΓ1 := CtxWf.snoc hΓ hA1
  have hA1' := TyWf.tshift hΓ hA1 hA1
  have hΓ2 := CtxWf.snoc hΓ1 hA1'
  have hAdtt : TyEq S Φ.dshift (Ctx.snoc (.snoc Γ A1) A1.tshift).dshift A1.dshift.tshift.tshift A2.dshift.tshift.tshift := by
    rw [ty_dshift_tshift, ty_dshift_tshift, ty_dshift_tshift, ty_dshift_tshift]
    exact ((hA.tshift hΓ hA1).tshift hΓ1 hA1').dshift
  have hAdtt_eq : ∀ r : Dim d, A1.dshift.tshift.tshift.dsubst1 r = A1.tshift.tshift := fun r => by
    rw [ty_dshift_tshift, ty_dshift_tshift, Ty.dsubst1_dshift]
  exact .sigma hA1 hA (.pi hA1' (hA.tshift hΓ hA1)
    (.pathP hAdtt (by rw [hAdtt_eq]; exact .refl (.var hΓ2 1)) (by rw [hAdtt_eq]; exact .refl (.var hΓ2 0))))

theorem isEquivTy_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A1 A2 B1 B2 : Ty d n} {f1 f2 : Tm d n}
    (hA1 : TyWf S Φ Γ A1) (hB1 : TyWf S Φ Γ B1)
    (hA : TyEq S Φ Γ A1 A2) (hB : TyEq S Φ Γ B1 B2)
    (hf1 : HasType S Φ Γ f1 (.pi A1 B1.tshift))
    (hf : TmEq S Φ Γ f1 f2 (.pi A1 B1.tshift)) :
    TyEq S Φ Γ (isEquivTy A1 B1 f1) (isEquivTy A2 B2 f2) := by
  have hΓ := hA1.ctxWf
  have hfs1 : HasType S Φ (.snoc Γ B1) f1.tshift (.pi A1.tshift B1.tshift.tshift) := by
    have h := hf1.tshift hΓ hB1
    change HasType S Φ _ _ (.pi A1.tshift (B1.tshift.tren (TRen.lift TRen.shift))) at h
    rw [ty_tshift_tren_lift_shift] at h; exact h
  have hfeq : TmEq S Φ (.snoc Γ B1) f1.tshift f2.tshift (.pi A1.tshift B1.tshift.tshift) := by
    have h := hf.tshift hΓ hB1
    change TmEq S Φ _ _ _ (.pi A1.tshift (B1.tshift.tren (TRen.lift TRen.shift))) at h
    rw [ty_tshift_tren_lift_shift] at h; exact h
  have hfib1 := hfiber_tyWf (TyWf.tshift hΓ hB1 hA1) (TyWf.tshift hΓ hB1 hB1) hfs1 (.var (.snoc hΓ hB1) 0)
  have hfibEq := hfiber_cong (TyWf.tshift hΓ hB1 hA1) (hA.tshift hΓ hB1) (hB.tshift hΓ hB1) hfeq (.refl (.var (.snoc hΓ hB1) 0))
  exact .pi hB1 hB (isContr_cong hfib1 hfibEq)

theorem equivTy_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A1 A2 B1 B2 : Ty d n}
    (hA1 : TyWf S Φ Γ A1) (hB1 : TyWf S Φ Γ B1)
    (hA : TyEq S Φ Γ A1 A2) (hB : TyEq S Φ Γ B1 B2) :
    TyEq S Φ Γ (equivTy A1 B1) (equivTy A2 B2) := by
  have hΓ := hA1.ctxWf
  have hFun : TyWf S Φ Γ (.pi A1 B1.tshift) := .pi hA1 (TyWf.tshift hΓ hA1 hB1)
  have hv : HasType S Φ (.snoc Γ (.pi A1 B1.tshift)) (.var 0) (.pi A1.tshift B1.tshift.tshift) := by
    have h := HasType.var (.snoc hΓ hFun) 0
    change HasType S Φ _ _ (.pi A1.tshift (B1.tshift.tren (TRen.lift TRen.shift))) at h
    rw [ty_tshift_tren_lift_shift] at h; exact h
  exact .sigma hFun (.pi hA1 hA (hB.tshift hΓ hA1))
    (isEquivTy_cong (TyWf.tshift hΓ hFun hA1) (TyWf.tshift hΓ hFun hB1)
      (hA.tshift hΓ hFun) (hB.tshift hΓ hFun) hv (.refl hv))

-- Projection helpers for `equivTy`, `isEquivTy`, `isContr`, `hfiber`
theorem equivTy_snd {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B : Ty d n} {e : Tm d n} (he : HasType S Φ Γ e (equivTy A B)) :
    HasType S Φ Γ (.snd e) (isEquivTy A B (.fst e)) := by
  have h := HasType.snd he
  rw [Ty.tsubst1, isEquivTy_tsubst, ty_tshift_tsubst_single, ty_tshift_tsubst_single] at h
  exact h

theorem isEquivTy_app {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B : Ty d n} {f c b : Tm d n}
    (hc : HasType S Φ Γ c (isEquivTy A B f)) (hb : HasType S Φ Γ b B) :
    HasType S Φ Γ (.app c b) (isContr (hfiber A B f b)) := by
  have h := HasType.app hc hb
  rw [Ty.tsubst1, isContr_tsubst, hfiber_tsubst, ty_tshift_tsubst_single,
    ty_tshift_tsubst_single, tm_tshift_tsubst_single] at h
  exact h

private theorem ty_tshift_lift_tsubst1 {d n : Nat} (A : Ty d n) (u : Tm d n) :
    A.tshift.tshift.tsubst (TSub.lift (TSub.single u)) = A.tshift := by
  rw [Ty.tshift, Ty.tshift, Ty.tren_comp, Ty.tsubst_tren]
  have hsub : (fun x : Fin n => TSub.lift (TSub.single u) (TRen.comp TRen.shift TRen.shift x)) = TSub.ofRen TRen.shift := by
    funext x; rfl
  rw [hsub, Ty.tsubst_ofRen]

theorem hfiber_cod_tsubst1 {d n : Nat} (B : Ty d n) (f b t : Tm d n) :
    (Ty.pathP B.dshift.tshift (.app f.tshift (.var 0)) b.tshift).tsubst1 t =
    .pathP B.dshift (.app f t) b := by
  simp only [Ty.tsubst1, Ty.tsubst, Tm.tsubst, tsub_dshift_single]
  congr 1
  · exact ty_tshift_tsubst1 B.dshift t.dshift
  · congr 1; exact tm_tshift_tsubst1 f t
  · exact tm_tshift_tsubst1 b t

theorem isContr_app_snd {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {c x : Tm d n}
    (hc : HasType S Φ Γ c (isContr A)) (hx : HasType S Φ Γ x A) :
    HasType S Φ Γ (.app (.snd c) x) (.pathP A.dshift (.fst c) x) := by
  have hs := HasType.snd hc
  have h1 : (Ty.pi A.tshift (.pathP A.dshift.tshift.tshift (.var 1) (.var 0))).tsubst1 (.fst c) =
      .pi A (.pathP A.dshift.tshift (Tm.fst c).tshift (.var 0)) := by
    simp only [Ty.tsubst1, Ty.tsubst, Tm.tsubst, tsub_dshift_lift_single]
    congr 1
    · exact ty_tshift_tsubst1 A (.fst c)
    · congr 1
      exact ty_tshift_lift_tsubst1 A.dshift (Tm.fst c).dshift
  rw [h1] at hs
  have ha := HasType.app hs hx
  have h2 : (Ty.pathP A.dshift.tshift (Tm.fst c).tshift (.var 0)).tsubst1 x =
      .pathP A.dshift (.fst c) x := by
    simp only [Ty.tsubst1, Ty.tsubst, Tm.tsubst, tsub_dshift_single]
    congr 1
    · exact ty_tshift_tsubst1 A.dshift x.dshift
    · exact tm_tshift_tsubst1 (.fst c) x
  rw [h2] at ha
  exact ha

theorem hfiber_snd {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B : Ty d n} {f b h : Tm d n}
    (hh : HasType S Φ Γ h (hfiber A B f b)) :
    HasType S Φ Γ (.snd h) (.pathP B.dshift (.app f (.fst h)) b) := by
  have hs := HasType.snd hh
  have h1 : (Ty.pathP B.dshift.tshift (.app f.tshift (.var 0)) b.tshift).tsubst1 (.fst h) =
      .pathP B.dshift (.app f (.fst h)) b := by
    simp only [Ty.tsubst1, Ty.tsubst, Tm.tsubst, tsub_dshift_single]
    congr 1
    · exact ty_tshift_tsubst1 B.dshift (Tm.fst h).dshift
    · congr 1; exact tm_tshift_tsubst1 f (.fst h)
    · exact tm_tshift_tsubst1 b (.fst h)
  rw [h1] at hs
  exact hs

private theorem idEquiv_core {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n}
    (hA : TyWf S Φ Γ A) (hAB : TyEq S Φ Γ A B) :
    HasType S Φ Γ (idEquiv A) (equivTy A A) ∧
    TmEq S Φ Γ (idEquiv A) (idEquiv B) (equivTy A A) ∧
    TmEq S Φ Γ (.fst (idEquiv A)) (.lam A (.var 0)) (.pi A A.tshift) := by
  have hΓ := hA.ctxWf
  let idFn : Tm d n := .lam A (.var 0)
  let idFnB : Tm d n := .lam B (.var 0)
  have hidFn : HasType S Φ Γ idFn (.pi A A.tshift) := .lam hA (.var (.snoc hΓ hA) 0)
  have hidFnEq : TmEq S Φ Γ idFn idFnB (.pi A A.tshift) := .lam_cong hA hAB (.refl (.var (.snoc hΓ hA) 0))
  have hFun : TyWf S Φ Γ (.pi A A.tshift) := .pi hA (TyWf.tshift hΓ hA hA)
  -- Work in Γ1 = Γ, y : A
  have hΓ1 : CtxWf S Φ (.snoc Γ A) := .snoc hΓ hA
  have hA1 : TyWf S Φ (.snoc Γ A) A.tshift := TyWf.tshift hΓ hA hA
  have hAB1 : TyEq S Φ (.snoc Γ A) A.tshift B.tshift := hAB.tshift hΓ hA
  have hy1 : HasType S Φ (.snoc Γ A) (.var 0) A.tshift := .var hΓ1 0
  have hidFn1 : HasType S Φ (.snoc Γ A) idFn.tshift (.pi A.tshift A.tshift.tshift) := by
    have h := hidFn.tshift hΓ hA
    change HasType S Φ _ _ (.pi A.tshift (A.tshift.tren (TRen.lift TRen.shift))) at h
    rw [ty_tshift_tren_lift_shift] at h; exact h
  have hidFnEq1 : TmEq S Φ (.snoc Γ A) idFn.tshift idFnB.tshift (.pi A.tshift A.tshift.tshift) := by
    have h := hidFnEq.tshift hΓ hA
    change TmEq S Φ _ _ _ (.pi A.tshift (A.tshift.tren (TRen.lift TRen.shift))) at h
    rw [ty_tshift_tren_lift_shift] at h; exact h
  let fib : Ty d (n + 1) := hfiber A.tshift A.tshift idFn.tshift (.var 0)
  let fibB : Ty d (n + 1) := hfiber B.tshift B.tshift idFnB.tshift (.var 0)
  have hFib : TyWf S Φ (.snoc Γ A) fib := hfiber_tyWf hA1 hA1 hidFn1 hy1
  have hFibEq : TyEq S Φ (.snoc Γ A) fib fibB := hfiber_cong hA1 hAB1 hAB1 hidFnEq1 (.refl hy1)
  -- Center: (y, <_> y) : fib
  have hCenterPathTy : (Ty.pathP A.tshift.dshift.tshift (.app idFn.tshift.tshift (.var 0)) (.var 1)).tsubst1 (.var 0) =
      .pathP A.tshift.dshift (.app idFn.tshift (.var 0)) (.var 0) := by
    simp only [Ty.tsubst1, Ty.tsubst, Tm.tsubst, tsub_dshift_single]
    congr 1
    · exact ty_tshift_tsubst1 A.tshift.dshift (Tm.var 0).dshift
    · congr 1; exact tm_tshift_tsubst1 idFn.tshift (.var 0)
  have hidBeta1 : TmEq S Φ (.snoc Γ A) (.app idFn.tshift (.var 0)) (.var 0) A.tshift := by
    have h := TmEq.pi_beta hA1 (.var (.snoc hΓ1 hA1) 0) hy1
    change TmEq S Φ _ _ _ (A.tshift.tshift.tsubst1 (.var 0)) at h
    rw [ty_tshift_tsubst1] at h; exact h
  have hCenterPath : HasType S Φ (.snoc Γ A) (.plam (Tm.var 0).dshift)
      ((Ty.pathP A.tshift.dshift.tshift (.app idFn.tshift.tshift (.var 0)) (.var 1)).tsubst1 (.var 0)) := by
    rw [hCenterPathTy]
    exact .plam hA1.dshift hy1.dshift
      (by rw [Tm.dsubst1_dshift, Ty.dsubst1_dshift]; exact hidBeta1.sym)
      (by rw [Tm.dsubst1_dshift, Ty.dsubst1_dshift]; exact .refl hy1)
  have hFibCod : TyWf S Φ (.snoc (.snoc Γ A) A.tshift)
      (.pathP A.tshift.dshift.tshift (.app idFn.tshift.tshift (.var 0)) (.var 1)) := hFib.inv_sigma.2
  have hCenter : HasType S Φ (.snoc Γ A) (.pair (.var 0) (.plam (Tm.var 0).dshift)) fib :=
    .pair hA1 hFibCod hy1 hCenterPath
  -- Work in Γ2 = Γ, y : A, fp : fib
  let Γ2 : Ctx d (n + 2) := .snoc (.snoc Γ A) fib
  have hΓ2 : CtxWf S Φ Γ2 := .snoc hΓ1 hFib
  let A2 : Ty d (n + 2) := A.tshift.tshift
  let B2 : Ty d (n + 2) := B.tshift.tshift
  have hA2 : TyWf S Φ Γ2 A2 := TyWf.tshift hΓ1 hFib hA1
  have hAB2 : TyEq S Φ Γ2 A2 B2 := hAB1.tshift hΓ1 hFib
  have hy2 : HasType S Φ Γ2 (.var 1) A2 := .var hΓ2 1
  have hfp2 : HasType S Φ Γ2 (.var 0) fib.tshift := .var hΓ2 0
  have hfp2' : HasType S Φ Γ2 (.var 0) (hfiber A2 A2 idFn.tshift.tshift (.var 1)) := by
    have heq : fib.tshift = hfiber A2 A2 idFn.tshift.tshift (.var 1) := by
      rw [Ty.tshift, hfiber_tren]; rfl
    rw [heq] at hfp2; exact hfp2
  have hfpFst : HasType S Φ Γ2 (.fst (.var 0)) A2 := .fst hfp2'
  have hfpSnd : HasType S Φ Γ2 (.snd (.var 0))
      (.pathP A2.dshift (.app idFn.tshift.tshift (.fst (.var 0))) (.var 1)) := hfiber_snd hfp2'
  have hfpSnd1 : TmEq S Φ Γ2 (.papp (.snd (.var 0)) .one) (.var 1) A2 := by
    have h := TmEq.papp_one hfpSnd; rw [Ty.dsubst1_dshift] at h; exact h
  have hfpSnd0 : TmEq S Φ Γ2 (.papp (.snd (.var 0)) .zero) (.fst (.var 0)) A2 := by
    have h0 := TmEq.papp_zero hfpSnd; rw [Ty.dsubst1_dshift] at h0
    have hbeta : TmEq S Φ Γ2 (.app idFn.tshift.tshift (.fst (.var 0))) (.fst (.var 0)) A2 := by
      have h := TmEq.pi_beta hA2 (.var (.snoc hΓ2 hA2) 0) hfpFst
      change TmEq S Φ _ _ _ (A2.tshift.tsubst1 _) at h
      rw [ty_tshift_tsubst1] at h; exact h
    exact h0.trans hbeta
  -- Setup `φi`, `tubeX`, `xLine`, `tubeQ`, `qSq`
  let φi : Cof (d + 1) := .cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one)
  let tubeX : Tm (d + 2) (n + 2) :=
    .split (.ceq (.var 1) .zero) (Tm.var 1).dshift.dshift
           (.ceq (.var 1) .one) (.papp (Tm.snd (.var 0)).dshift.dshift (.var 0))
  let xLine : Tm (d + 1) (n + 2) :=
    Tm.hcom A2.dshift .one .zero φi tubeX (Tm.var 1).dshift
  let xLineB : Tm (d + 1) (n + 2) :=
    Tm.hcom B2.dshift .one .zero φi tubeX (Tm.var 1).dshift
  let tubeQ : Tm (d + 3) (n + 2) :=
    .split (.ceq (.var 2) .zero) (Tm.var 1).dshift.dshift.dshift
           (.ceq (.var 2) .one) (.papp (Tm.snd (.var 0)).dshift.dshift.dshift (.var 0))
  let qSq : Tm (d + 2) (n + 2) :=
    Tm.hcom A2.dshift.dshift .one (.var 0) φi.dshift tubeQ (Tm.var 1).dshift.dshift
  let qSqB : Tm (d + 2) (n + 2) :=
    Tm.hcom B2.dshift.dshift .one (.var 0) φi.dshift tubeQ (Tm.var 1).dshift.dshift
  have hpappX : HasType S Φ.dshift.dshift Γ2.dshift.dshift
      (.papp (Tm.snd (.var 0)).dshift.dshift (.var 0)) A2.dshift.dshift := by
    have h := HasType.papp hfpSnd.dshift.dshift (.var 0)
    change HasType S _ _ _ (((A2.dshift.dsubst (DSub.lift DSub.shift)).dsubst (DSub.lift DSub.shift)).dsubst1 (.var 0)) at h
    have hty' : ((A2.dshift.dsubst (DSub.lift DSub.shift)).dsubst (DSub.lift DSub.shift)).dsubst1 (.var 0) = A2.dshift.dshift := by
      simp only [Ty.dsubst1, Ty.dshift, Ty.dsubst_comp]; rfl
    rw [hty'] at h; exact h
  have hbot01 : ∀ {m : Nat} (Ψ : FaceCtx m) (r : Dim m),
      CofEntails (.ceq r .zero :: .ceq r .one :: Ψ) .cbot := fun Ψ r =>
    CofEntails.trans (CofEntails.symm (.head _ _)) (.hyp (.tail _ (.head _)))
  have hTubeX : HasType S (φi.dshift :: Φ.dshift.dshift) Γ2.dshift.dshift
      tubeX A2.dshift.dshift :=
    .split (.head _ _) (hA2.dshift.dshift.faceCons _)
      (hy2.dshift.dshift.faceCons _ |>.faceCons _)
      (hpappX.faceCons _ |>.faceCons _)
      (.absurd (hbot01 _ _) (hy2.dshift.dshift.faceCons _ |>.faceCons _ |>.faceCons _)
        (hpappX.faceCons _ |>.faceCons _ |>.faceCons _))
  have hCapX : TmEq S (φi :: Φ.dshift) Γ2.dshift
      (tubeX.dsubst1 .one) (Tm.var 1).dshift A2.dshift := by
    refine .split (.head _ _) (by have h := hTubeX.dsubst1_face .one; rw [Ty.dsubst1_dshift] at h; exact h)
      (hy2.dshift.faceCons _) ?_ ?_
    · have h1 : TmEq S ((Cof.ceq (.var 0) .zero).dshift :: Φ.dshift.dshift) Γ2.dshift.dshift
          tubeX (Tm.var 1).dshift.dshift A2.dshift.dshift :=
        TmEq.split_l (.head Φ.dshift.dshift (.ceq (.var 1) .zero)) (hA2.dshift.dshift.faceCons _)
          (hy2.dshift.dshift.faceCons _ |>.faceCons _)
          (hpappX.faceCons _ |>.faceCons _)
          (.absurd (hbot01 _ (.var 1)) (hy2.dshift.dshift.faceCons _ |>.faceCons _ |>.faceCons _)
            (hpappX.faceCons _ |>.faceCons _ |>.faceCons _))
      have h1' := h1.dsubst1_face .one
      rw [Ty.dsubst1_dshift, Tm.dsubst1_dshift] at h1'
      exact h1'.faceCut (fun _ hx => by cases hx with | head => exact .head _ _ | tail _ ht => exact .hyp (.tail _ (.tail _ ht)))
    · have h1 : TmEq S ((Cof.ceq (.var 0) .one).dshift :: Φ.dshift.dshift) Γ2.dshift.dshift
          tubeX (.papp (Tm.snd (.var 0)).dshift.dshift (.var 0)) A2.dshift.dshift :=
        TmEq.split_r (.head Φ.dshift.dshift (.ceq (.var 1) .one)) (hA2.dshift.dshift.faceCons _)
          (hy2.dshift.dshift.faceCons _ |>.faceCons _)
          (hpappX.faceCons _ |>.faceCons _)
          (.absurd (hbot01 _ (.var 1)) (hy2.dshift.dshift.faceCons _ |>.faceCons _ |>.faceCons _)
            (hpappX.faceCons _ |>.faceCons _ |>.faceCons _))
      have h1' := h1.dsubst1_face .one
      rw [Ty.dsubst1_dshift] at h1'
      have hp1 : ((Tm.papp (Tm.snd (Tm.var (d := d) (n := n + 2) 0)).dshift.dshift (.var 0)).dsubst1 .one) =
          (Tm.papp (Tm.snd (Tm.var (d := d) (n := n + 2) 0)) .one).dshift := by
        simp only [Tm.dsubst1, Tm.dsubst, Tm.dshift]; rfl
      rw [hp1] at h1'
      exact (h1'.faceCut (fun _ hx => by cases hx with | head => exact .head _ _ | tail _ ht => exact .hyp (.tail _ (.tail _ ht)))).trans
        (hfpSnd1.dshift.faceCons _ |>.faceCons _)
  have hxLine : HasType S Φ.dshift Γ2.dshift xLine A2.dshift := by
    have h := HasType.com (r := .one) (r' := .zero) hA2.dshift.dshift hTubeX
      (by rw [Ty.dsubst1_dshift]; exact hy2.dshift)
      (by rw [Ty.dsubst1_dshift]; exact hCapX)
    rw [Ty.dsubst1_dshift] at h; exact h
  have hxLineEq : TmEq S Φ.dshift Γ2.dshift xLine xLineB A2.dshift := by
    have h := TmEq.com_cong hAB2.dshift.dshift (.refl .one) (.refl .zero) (CofEq.refl _ φi)
      (.refl hTubeX) (by rw [Ty.dsubst1_dshift]; exact .refl hy2.dshift)
      (by rw [Ty.dsubst1_dshift]; exact hCapX)
    rw [Ty.dsubst1_dshift] at h; exact h
  have hTubeQ : HasType S (φi.dshift.dshift :: Φ.dshift.dshift.dshift) Γ2.dshift.dshift.dshift
      tubeQ A2.dshift.dshift.dshift := by
    have h := hTubeX.dsubst DSub.wk1
    have hΦ : FaceCtx.dsubst DSub.wk1 (φi.dshift :: Φ.dshift.dshift) = φi.dshift.dshift :: Φ.dshift.dshift.dshift := by
      change (φi.dshift.dsubst DSub.wk1) :: (FaceCtx.dsubst DSub.wk1 Φ.dshift.dshift) = _
      rw [faceCtx_wk1_dshift]; rfl
    have hΓeq : Γ2.dshift.dshift.dsubst DSub.wk1 = Γ2.dshift.dshift.dshift := by
      simp only [Ctx.dshift, Ctx.dsubst_comp]; congr 1
    have hAeq : A2.dshift.dshift.dsubst DSub.wk1 = A2.dshift.dshift.dshift := by
      simp only [Ty.dshift, Ty.dsubst_comp]; congr 1
    have htEq : tubeX.dsubst DSub.wk1 = tubeQ := by
      simp only [tubeX, tubeQ, Tm.dsubst, Cof.dsubst, Dim.subst, Tm.dshift]; rfl
    rw [hΦ, hΓeq, hAeq, htEq] at h; exact h
  have hCapQ : TmEq S (φi.dshift :: Φ.dshift.dshift) Γ2.dshift.dshift
      (tubeQ.dsubst1 .one) (Tm.var 1).dshift.dshift A2.dshift.dshift := by
    have h := hCapX.dshift
    have htEq : (tubeX.dsubst1 .one).dshift = tubeQ.dsubst1 .one := by
      simp only [tubeX, tubeQ, Tm.dsubst1, Tm.dshift, Tm.dsubst, Cof.dsubst]; rfl
    rw [htEq] at h; exact h
  have hqSq : HasType S Φ.dshift.dshift Γ2.dshift.dshift qSq A2.dshift.dshift := by
    have h := HasType.com (r := .one) (r' := .var 0) hA2.dshift.dshift.dshift hTubeQ
      (by rw [Ty.dsubst1_dshift]; exact hy2.dshift.dshift)
      (by rw [Ty.dsubst1_dshift]; exact hCapQ)
    rw [Ty.dsubst1_dshift] at h; exact h
  have hqSqEq : TmEq S Φ.dshift.dshift Γ2.dshift.dshift qSq qSqB A2.dshift.dshift := by
    have h := TmEq.com_cong hAB2.dshift.dshift.dshift (.refl .one) (.refl (.var 0)) (CofEq.refl _ φi.dshift)
      (.refl hTubeQ) (by rw [Ty.dsubst1_dshift]; exact .refl hy2.dshift.dshift)
      (by rw [Ty.dsubst1_dshift]; exact hCapQ)
    rw [Ty.dsubst1_dshift] at h; exact h
  have hqSq0_eq : qSq.dsubst1 .zero = xLine := by
    change Tm.com (A2.dshift.dshift.dshift.dsubst (DSub.lift (DSub.single .zero)))
      .one .zero (φi.dshift.dsubst1 .zero)
      (tubeQ.dsubst (DSub.lift (DSub.single .zero)))
      ((Tm.var 1).dshift.dshift.dsubst1 .zero) = xLine
    rw [Cof.dsubst1_dshift, Tm.dsubst1_dshift]
    have hA' : A2.dshift.dshift.dshift.dsubst (DSub.lift (DSub.single .zero)) = A2.dshift.dshift := by
      simp only [Ty.dshift, Ty.dsubst_comp]; congr 1
    have ht' : tubeQ.dsubst (DSub.lift (DSub.single .zero)) = tubeX := by
      simp only [tubeQ, tubeX, Tm.dsubst, Cof.dsubst, Dim.subst, Tm.dshift]
      congr 1 <;> (try rfl) <;> (try (congr 1; funext j; refine Fin.cases rfl (fun _ => rfl) j))
    rw [hA', ht']; rfl
  have hqSq1_eq : qSq.dsubst1 .one = Tm.hcom A2.dshift .one .one φi tubeX (Tm.var 1).dshift := by
    change Tm.com (A2.dshift.dshift.dshift.dsubst (DSub.lift (DSub.single .one)))
      .one .one (φi.dshift.dsubst1 .one)
      (tubeQ.dsubst (DSub.lift (DSub.single .one)))
      ((Tm.var 1).dshift.dshift.dsubst1 .one) = _
    rw [Cof.dsubst1_dshift, Tm.dsubst1_dshift]
    have hA' : A2.dshift.dshift.dshift.dsubst (DSub.lift (DSub.single .one)) = A2.dshift.dshift := by
      simp only [Ty.dshift, Ty.dsubst_comp]; congr 1
    have ht' : tubeQ.dsubst (DSub.lift (DSub.single .one)) = tubeX := by
      simp only [tubeQ, tubeX, Tm.dsubst, Cof.dsubst, Dim.subst, Tm.dshift]
      congr 1 <;> (try rfl) <;> (try (congr 1; funext j; refine Fin.cases rfl (fun _ => rfl) j))
    rw [hA', ht']; rfl
  have hqEnd0 : TmEq S Φ.dshift Γ2.dshift (qSq.dsubst1 .zero)
      (.app idFn.tshift.tshift.dshift xLine) (A2.dshift.dshift.dsubst1 .zero) := by
    rw [hqSq0_eq, Ty.dsubst1_dshift]
    have hbeta : TmEq S Φ.dshift Γ2.dshift
        (.app idFn.tshift.tshift.dshift xLine) xLine A2.dshift := by
      have h := TmEq.pi_beta hA2.dshift (.var (.snoc hΓ2.dshift hA2.dshift) 0) hxLine
      change TmEq S _ _ _ _ (A2.dshift.tshift.tsubst1 xLine) at h
      rw [ty_tshift_tsubst1] at h; exact h
    exact hbeta.sym
  have hqEnd1 : TmEq S Φ.dshift Γ2.dshift (qSq.dsubst1 .one)
      (Tm.var 1).dshift (A2.dshift.dshift.dsubst1 .one) := by
    rw [hqSq1_eq, Ty.dsubst1_dshift]
    have h := TmEq.com_refl (.refl .one) hA2.dshift.dshift hTubeX
      (by rw [Ty.dsubst1_dshift]; exact hy2.dshift)
      (by rw [Ty.dsubst1_dshift]; exact hCapX)
    rw [Ty.dsubst1_dshift] at h; exact h
  have hPlamQ : HasType S Φ.dshift Γ2.dshift (.plam qSq)
      (.pathP A2.dshift.dshift (.app idFn.tshift.tshift.dshift xLine) (Tm.var 1).dshift) :=
    .plam hA2.dshift.dshift hqSq hqEnd0 hqEnd1
  have hPlamQEq : TmEq S Φ.dshift Γ2.dshift (.plam qSq) (.plam qSqB)
      (.pathP A2.dshift.dshift (.app idFn.tshift.tshift.dshift xLine) (Tm.var 1).dshift) :=
    .plam_cong hA2.dshift.dshift hqSqEq hqEnd0 hqEnd1
  have hFibDshiftEq : fib.tshift.dshift = hfiber A2.dshift A2.dshift idFn.tshift.tshift.dshift (Tm.var 1).dshift := by
    rw [Ty.tshift, hfiber_tren, Ty.dshift, hfiber_dsubst]; rfl
  have hFibDshiftCod : TyWf S Φ.dshift (.snoc Γ2.dshift A2.dshift)
      (.pathP A2.dshift.dshift.tshift (.app idFn.tshift.tshift.dshift.tshift (.var 0)) (Tm.var 1).dshift.tshift) := by
    have h := (TyWf.tshift hΓ1 hFib hFib).dshift
    rw [hFibDshiftEq] at h; exact h.inv_sigma.2
  have hFibDshiftSub : (Ty.pathP A2.dshift.dshift.tshift (.app idFn.tshift.tshift.dshift.tshift (.var 0)) (Tm.var 1).dshift.tshift).tsubst1 xLine =
      .pathP A2.dshift.dshift (.app idFn.tshift.tshift.dshift xLine) (Tm.var 1).dshift :=
    hfiber_cod_tsubst1 A2.dshift idFn.tshift.tshift.dshift (Tm.var 1).dshift xLine
  have hBodyFib : HasType S Φ.dshift Γ2.dshift (.pair xLine (.plam qSq)) fib.tshift.dshift := by
    rw [hFibDshiftEq]
    exact .pair hA2.dshift hFibDshiftCod hxLine (by rw [hFibDshiftSub]; exact hPlamQ)
  have hBodyFibEq : TmEq S Φ.dshift Γ2.dshift
      (.pair xLine (.plam qSq)) (.pair xLineB (.plam qSqB)) fib.tshift.dshift := by
    rw [hFibDshiftEq]
    exact .pair_cong hA2.dshift hFibDshiftCod hxLineEq (by rw [hFibDshiftSub]; exact hPlamQEq)
  -- Outer `plam` endpoints at `i = 0` and `i = 1`
  have hFaceCut0 : ∀ (ξ : Cof (d + 1)) (r0 : Dim d),
      CofEntails Φ (ξ.dsubst1 r0) → FaceEntails Φ (FaceCtx.dsubst (DSub.single r0) (ξ :: Φ.dshift)) := by
    intro ξ r0 hξ
    have heq : FaceCtx.dsubst (DSub.single r0) (ξ :: Φ.dshift) = (ξ.dsubst1 r0) :: Φ := by
      change (ξ.dsubst1 r0) :: (Φ.dshift.dsubst (DSub.single r0)) = _
      rw [faceCtx_dsubst1_dshift]
    rw [heq]; intro χ hm; cases hm with | head => exact hξ | tail _ h' => exact .hyp h'
  have hxLine0 : TmEq S Φ Γ2 (xLine.dsubst1 .zero) (.var 1) A2 := by
    have hFace : TmEq S (.ceq (.var 0) .zero :: Φ.dshift) Γ2.dshift
        xLine (tubeX.dsubst1 .zero) A2.dshift := by
      have h := TmEq.com_face (r := .one) (r' := .zero) (.or_l (.head Φ.dshift (.ceq (.var 0) .zero)))
        (hA2.dshift.dshift.faceCut (FaceEntails.tail _ _).lift)
        (hTubeX.faceCut (FaceEntails.tail _ _).lift.cons)
        (by rw [Ty.dsubst1_dshift]; exact hy2.dshift.faceCons _)
        (by rw [Ty.dsubst1_dshift]; exact hCapX.faceCut (FaceEntails.tail _ _).cons)
      rw [Ty.dsubst1_dshift] at h; exact h
    have hSpl : TmEq S (.ceq (.var 0) .zero :: Φ.dshift) Γ2.dshift
        (tubeX.dsubst1 .zero) (Tm.var 1).dshift A2.dshift := by
      have h0 : TmEq S ((Cof.ceq (.var 0) .zero).dshift :: Φ.dshift.dshift) Γ2.dshift.dshift
          tubeX (Tm.var 1).dshift.dshift A2.dshift.dshift :=
        TmEq.split_l (.head Φ.dshift.dshift (.ceq (.var 1) .zero)) (hA2.dshift.dshift.faceCons _)
          (hy2.dshift.dshift.faceCons _ |>.faceCons _)
          (hpappX.faceCons _ |>.faceCons _)
          (.absurd (hbot01 _ (.var 1)) (hy2.dshift.dshift.faceCons _ |>.faceCons _ |>.faceCons _)
            (hpappX.faceCons _ |>.faceCons _ |>.faceCons _))
      have h := h0.dsubst1_face .zero
      rw [Ty.dsubst1_dshift, Tm.dsubst1_dshift] at h
      exact h
    have hAll := (hFace.trans hSpl).dsubst (DSub.single .zero)
    have hCut := hAll.faceCut (hFaceCut0 (.ceq (.var 0) .zero) .zero (.refl .zero))
    have hΓs : Γ2.dshift.dsubst (DSub.single .zero) = Γ2 := by
      simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id]
    rw [hΓs] at hCut
    change TmEq S Φ Γ2 (xLine.dsubst1 .zero) ((Tm.var 1).dshift.dsubst1 .zero) (A2.dshift.dsubst1 .zero) at hCut
    rw [Ty.dsubst1_dshift, Tm.dsubst1_dshift] at hCut
    exact hCut
  have hxLine1 : TmEq S Φ Γ2 (xLine.dsubst1 .one) (.fst (.var 0)) A2 := by
    have hFace : TmEq S (.ceq (.var 0) .one :: Φ.dshift) Γ2.dshift
        xLine (tubeX.dsubst1 .zero) A2.dshift := by
      have h := TmEq.com_face (r := .one) (r' := .zero) (.or_r (.head Φ.dshift (.ceq (.var 0) .one)))
        (hA2.dshift.dshift.faceCut (FaceEntails.tail _ _).lift)
        (hTubeX.faceCut (FaceEntails.tail _ _).lift.cons)
        (by rw [Ty.dsubst1_dshift]; exact hy2.dshift.faceCons _)
        (by rw [Ty.dsubst1_dshift]; exact hCapX.faceCut (FaceEntails.tail _ _).cons)
      rw [Ty.dsubst1_dshift] at h; exact h
    have hSpl : TmEq S (.ceq (.var 0) .one :: Φ.dshift) Γ2.dshift
        (tubeX.dsubst1 .zero) (Tm.papp (Tm.snd (.var 0)) .zero).dshift A2.dshift := by
      have h0 : TmEq S ((Cof.ceq (.var 0) .one).dshift :: Φ.dshift.dshift) Γ2.dshift.dshift
          tubeX (.papp (Tm.snd (.var 0)).dshift.dshift (.var 0)) A2.dshift.dshift :=
        TmEq.split_r (.head Φ.dshift.dshift (.ceq (.var 1) .one)) (hA2.dshift.dshift.faceCons _)
          (hy2.dshift.dshift.faceCons _ |>.faceCons _)
          (hpappX.faceCons _ |>.faceCons _)
          (.absurd (hbot01 _ (.var 1)) (hy2.dshift.dshift.faceCons _ |>.faceCons _ |>.faceCons _)
            (hpappX.faceCons _ |>.faceCons _ |>.faceCons _))
      have h := h0.dsubst1_face .zero
      rw [Ty.dsubst1_dshift] at h
      have hp0 : ((Tm.papp (Tm.snd (Tm.var (d := d) (n := n + 2) 0)).dshift.dshift (.var 0)).dsubst1 .zero) =
          (Tm.papp (Tm.snd (Tm.var (d := d) (n := n + 2) 0)) .zero).dshift := by
        simp only [Tm.dsubst1, Tm.dsubst, Tm.dshift]; rfl
      rw [hp0] at h
      exact h
    have hAll := (hFace.trans hSpl).dsubst (DSub.single .one)
    have hCut := hAll.faceCut (hFaceCut0 (.ceq (.var 0) .one) .one (.refl .one))
    have hΓs : Γ2.dshift.dsubst (DSub.single .one) = Γ2 := by
      simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id]
    rw [hΓs] at hCut
    change TmEq S Φ Γ2 (xLine.dsubst1 .one) ((Tm.papp (Tm.snd (.var 0)) .zero).dshift.dsubst1 .one) (A2.dshift.dsubst1 .one) at hCut
    rw [Ty.dsubst1_dshift, Tm.dsubst1_dshift] at hCut
    exact hCut.trans hfpSnd0
  have hpappQ : HasType S Φ.dshift.dshift.dshift Γ2.dshift.dshift.dshift
      (.papp (Tm.snd (.var 0)).dshift.dshift.dshift (.var 0)) A2.dshift.dshift.dshift := by
    have h := hpappX.dsubst DSub.wk1
    have h1 : Γ2.dshift.dshift.dsubst DSub.wk1 = Γ2.dshift.dshift.dshift := by
      simp only [Ctx.dshift, Ctx.dsubst_comp]; congr 1
    have h2 : A2.dshift.dshift.dsubst DSub.wk1 = A2.dshift.dshift.dshift := by
      simp only [Ty.dshift, Ty.dsubst_comp]; congr 1
    have h3 : (Tm.papp (Tm.snd (Tm.var (d := d) (n := n + 2) 0)).dshift.dshift (.var 0)).dsubst DSub.wk1 =
        .papp (Tm.snd (Tm.var (d := d) (n := n + 2) 0)).dshift.dshift.dshift (.var 0) := by
      simp only [Tm.dsubst, Dim.subst, Tm.dshift]; rfl
    have h4 : FaceCtx.dsubst DSub.wk1 Φ.dshift.dshift = Φ.dshift.dshift.dshift :=
      faceCtx_wk1_dshift Φ.dshift
    rw [h1, h2, h3, h4] at h; exact h
  have hqAt0 : TmEq S Φ.dshift Γ2.dshift
      (qSq.dsubst (DSub.lift (DSub.single .zero))) (Tm.var 1).dshift A2.dshift := by
    have hFace : TmEq S (.ceq (.var 1) .zero :: Φ.dshift.dshift) Γ2.dshift.dshift
        qSq (tubeQ.dsubst1 (.var 0)) A2.dshift.dshift := by
      have h := TmEq.com_face (r := .one) (r' := .var 0) (.or_l (.head Φ.dshift.dshift (.ceq (.var 1) .zero)))
        (hA2.dshift.dshift.dshift.faceCut (FaceEntails.tail _ _).lift)
        (hTubeQ.faceCut (FaceEntails.tail _ _).lift.cons)
        (by rw [Ty.dsubst1_dshift]; exact hy2.dshift.dshift.faceCons _)
        (by rw [Ty.dsubst1_dshift]; exact hCapQ.faceCut (FaceEntails.tail _ _).cons)
      rw [Ty.dsubst1_dshift] at h; exact h
    have hSpl : TmEq S (.ceq (.var 1) .zero :: Φ.dshift.dshift) Γ2.dshift.dshift
        (tubeQ.dsubst1 (.var 0)) (Tm.var 1).dshift.dshift A2.dshift.dshift := by
      have h0 : TmEq S ((Cof.ceq (.var 1) .zero).dshift :: Φ.dshift.dshift.dshift) Γ2.dshift.dshift.dshift
          tubeQ (Tm.var 1).dshift.dshift.dshift A2.dshift.dshift.dshift :=
        TmEq.split_l (.head Φ.dshift.dshift.dshift (.ceq (.var 2) .zero)) (hA2.dshift.dshift.dshift.faceCons _)
          (hy2.dshift.dshift.dshift.faceCons _ |>.faceCons _)
          (hpappQ.faceCons _ |>.faceCons _)
          (.absurd (hbot01 _ (.var 2)) (hy2.dshift.dshift.dshift.faceCons _ |>.faceCons _ |>.faceCons _)
            (hpappQ.faceCons _ |>.faceCons _ |>.faceCons _))
      have h := h0.dsubst1_face (.var 0)
      rw [Ty.dsubst1_dshift, Tm.dsubst1_dshift] at h
      exact h
    have hSub := (hFace.trans hSpl).dsubst (DSub.lift (DSub.single .zero))
    have hCut : FaceEntails Φ.dshift (FaceCtx.dsubst (DSub.lift (DSub.single .zero)) (.ceq (.var 1) .zero :: Φ.dshift.dshift)) := by
      have heq : FaceCtx.dsubst (DSub.lift (DSub.single .zero)) (.ceq (.var 1) .zero :: Φ.dshift.dshift) =
          .ceq .zero .zero :: Φ.dshift := by
        change (Cof.dsubst (DSub.lift (DSub.single .zero)) (.ceq (.var 1) .zero)) ::
          (Φ.dshift.dshift.dsubst (DSub.lift (DSub.single .zero))) = _
        congr 1; rw [FaceCtx.dshift_dsubst, faceCtx_dsubst1_dshift]
      rw [heq]; intro χ hm; cases hm with | head => exact .refl .zero | tail _ h' => exact .hyp h'
    have hRes := hSub.faceCut hCut
    have hΓr : Γ2.dshift.dshift.dsubst (DSub.lift (DSub.single .zero)) = Γ2.dshift := by
      simp only [Ctx.dshift, Ctx.dsubst_comp]; congr 1
    have hAr : A2.dshift.dshift.dsubst (DSub.lift (DSub.single .zero)) = A2.dshift := by
      simp only [Ty.dshift, Ty.dsubst_comp]; congr 1
    have hyr : (Tm.var (d := d) (n := n + 2) 1).dshift.dshift.dsubst (DSub.lift (DSub.single .zero)) =
        (Tm.var (d := d) (n := n + 2) 1).dshift := by
      simp only [Tm.dshift, Tm.dsubst_comp]; congr 1
    rw [hΓr, hAr, hyr] at hRes; exact hRes
  have hqAt1 : TmEq S Φ.dshift Γ2.dshift
      (qSq.dsubst (DSub.lift (DSub.single .one))) (.papp (Tm.snd (.var 0)).dshift (.var 0)) A2.dshift := by
    have hFace : TmEq S (.ceq (.var 1) .one :: Φ.dshift.dshift) Γ2.dshift.dshift
        qSq (tubeQ.dsubst1 (.var 0)) A2.dshift.dshift := by
      have h := TmEq.com_face (r := .one) (r' := .var 0) (.or_r (.head Φ.dshift.dshift (.ceq (.var 1) .one)))
        (hA2.dshift.dshift.dshift.faceCut (FaceEntails.tail _ _).lift)
        (hTubeQ.faceCut (FaceEntails.tail _ _).lift.cons)
        (by rw [Ty.dsubst1_dshift]; exact hy2.dshift.dshift.faceCons _)
        (by rw [Ty.dsubst1_dshift]; exact hCapQ.faceCut (FaceEntails.tail _ _).cons)
      rw [Ty.dsubst1_dshift] at h; exact h
    have hSpl : TmEq S (.ceq (.var 1) .one :: Φ.dshift.dshift) Γ2.dshift.dshift
        (tubeQ.dsubst1 (.var 0)) (.papp (Tm.snd (.var 0)).dshift.dshift (.var 0)) A2.dshift.dshift := by
      have h0 : TmEq S ((Cof.ceq (.var 1) .one).dshift :: Φ.dshift.dshift.dshift) Γ2.dshift.dshift.dshift
          tubeQ (.papp (Tm.snd (.var 0)).dshift.dshift.dshift (.var 0)) A2.dshift.dshift.dshift :=
        TmEq.split_r (.head Φ.dshift.dshift.dshift (.ceq (.var 2) .one)) (hA2.dshift.dshift.dshift.faceCons _)
          (hy2.dshift.dshift.dshift.faceCons _ |>.faceCons _)
          (hpappQ.faceCons _ |>.faceCons _)
          (.absurd (hbot01 _ (.var 2)) (hy2.dshift.dshift.dshift.faceCons _ |>.faceCons _ |>.faceCons _)
            (hpappQ.faceCons _ |>.faceCons _ |>.faceCons _))
      have h := h0.dsubst1_face (.var 0)
      rw [Ty.dsubst1_dshift] at h
      have hp : (Tm.papp (Tm.snd (Tm.var (d := d) (n := n + 2) 0)).dshift.dshift.dshift (.var 0)).dsubst1 (.var 0) =
          .papp (Tm.snd (Tm.var (d := d) (n := n + 2) 0)).dshift.dshift (.var 0) := by
        simp only [Tm.dsubst1, Tm.dsubst, Dim.subst, Tm.dshift]; rfl
      rw [hp] at h
      exact h
    have hSub := (hFace.trans hSpl).dsubst (DSub.lift (DSub.single .one))
    have hCut : FaceEntails Φ.dshift (FaceCtx.dsubst (DSub.lift (DSub.single .one)) (.ceq (.var 1) .one :: Φ.dshift.dshift)) := by
      have heq : FaceCtx.dsubst (DSub.lift (DSub.single .one)) (.ceq (.var 1) .one :: Φ.dshift.dshift) =
          .ceq .one .one :: Φ.dshift := by
        change (Cof.dsubst (DSub.lift (DSub.single .one)) (.ceq (.var 1) .one)) ::
          (Φ.dshift.dshift.dsubst (DSub.lift (DSub.single .one))) = _
        congr 1; rw [FaceCtx.dshift_dsubst, faceCtx_dsubst1_dshift]
      rw [heq]; intro χ hm; cases hm with | head => exact .refl .one | tail _ h' => exact .hyp h'
    have hRes := hSub.faceCut hCut
    have hΓr : Γ2.dshift.dshift.dsubst (DSub.lift (DSub.single .one)) = Γ2.dshift := by
      simp only [Ctx.dshift, Ctx.dsubst_comp]; congr 1
    have hAr : A2.dshift.dshift.dsubst (DSub.lift (DSub.single .one)) = A2.dshift := by
      simp only [Ty.dshift, Ty.dsubst_comp]; congr 1
    have hpr : (Tm.papp (Tm.snd (Tm.var (d := d) (n := n + 2) 0)).dshift.dshift (.var 0)).dsubst (DSub.lift (DSub.single .one)) =
        .papp (Tm.snd (Tm.var (d := d) (n := n + 2) 0)).dshift (.var 0) := by
      simp only [Tm.dsubst, Dim.subst, Tm.dshift]; rfl
    rw [hΓr, hAr, hpr] at hRes; exact hRes
  have hBody0 : HasType S Φ Γ2 ((Tm.pair xLine (.plam qSq)).dsubst1 .zero) fib.tshift := by
    have h := hBodyFib.dsubst1 .zero; rw [Ty.dsubst1_dshift] at h; exact h
  have hBody1 : HasType S Φ Γ2 ((Tm.pair xLine (.plam qSq)).dsubst1 .one) fib.tshift := by
    have h := hBodyFib.dsubst1 .one; rw [Ty.dsubst1_dshift] at h; exact h
  have hCenter2 : HasType S Φ Γ2 (.pair (.var 1) (.plam (Tm.var 1).dshift)) fib.tshift := by
    have h := hCenter.tshift hΓ1 hFib
    rw [Tm.tshift] at h; exact h
  have hFib2Eq : fib.tshift = hfiber A2 A2 idFn.tshift.tshift (.var 1) := by
    rw [Ty.tshift, hfiber_tren]; rfl
  have hBody0' : HasType S Φ Γ2 ((Tm.pair xLine (.plam qSq)).dsubst1 .zero) (hfiber A2 A2 idFn.tshift.tshift (.var 1)) := by
    rw [← hFib2Eq]; exact hBody0
  have hCenter2' : HasType S Φ Γ2 (.pair (.var 1) (.plam (Tm.var 1).dshift)) (hfiber A2 A2 idFn.tshift.tshift (.var 1)) := by
    rw [← hFib2Eq]; exact hCenter2
  have hFib2Cod : TyWf S Φ (.snoc Γ2 A2)
      (.pathP A2.dshift.tshift (.app idFn.tshift.tshift.tshift (.var 0)) (Tm.var 1).tshift) := by
    have h : TyWf S Φ Γ2 (hfiber A2 A2 idFn.tshift.tshift (.var 1)) := by
      rw [← hFib2Eq]; exact TyWf.tshift hΓ1 hFib hFib
    exact h.inv_sigma.2
  have hEnd0 : TmEq S Φ Γ2
      ((Tm.pair xLine (.plam qSq)).dsubst1 .zero)
      (.pair (.var 1) (.plam (Tm.var 1).dshift)) (fib.tshift.dshift.dsubst1 .zero) := by
    rw [Ty.dsubst1_dshift, hFib2Eq]
    have hPlam0 := hPlamQ.dsubst1 .zero
    have hP0Ty : (Ty.pathP A2.dshift.dshift (.app idFn.tshift.tshift.dshift xLine) (Tm.var 1).dshift).dsubst1 .zero =
        .pathP A2.dshift (.app idFn.tshift.tshift (xLine.dsubst1 .zero)) (.var 1) := by
      simp only [Ty.dsubst1, Ty.dsubst, Tm.dsubst, Ty.dshift, Tm.dshift, Ty.dsubst_comp, Tm.dsubst_comp,
        DSub.single_shift, Tm.dsubst_id]
      congr 1
    rw [hP0Ty] at hPlam0
    have hCenterP2 : HasType S Φ Γ2 (.plam (Tm.var 1).dshift)
        (.pathP A2.dshift (.app idFn.tshift.tshift (.var 1)) (.var 1)) := by
      have h := hCenterPath.tshift hΓ1 hFib
      rw [hCenterPathTy] at h
      simp only [Ty.tshift, Tm.tshift, Ty.tren, Tm.tren] at h
      have h1 : A.tshift.dshift.tren TRen.shift = A2.dshift := by
        rw [← Ty.tshift, ty_dshift_tshift]
      have h2 : (Tm.var (d := d) (n := n + 1) 0).dshift.tren TRen.shift = (Tm.var 1).dshift := by
        rw [← Tm.tshift, tm_dshift_tshift]; rfl
      rw [h1, h2] at h; exact h
    have hFstEq : TmEq S Φ Γ2
        (.fst ((Tm.pair xLine (.plam qSq)).dsubst1 .zero))
        (.fst (.pair (.var 1) (.plam (Tm.var 1).dshift))) A2 := by
      have hf1 := TmEq.sigma_fst_beta hA2 hFib2Cod (by have h := hxLine.dsubst1 .zero; rw [Ty.dsubst1_dshift] at h; exact h)
        (by rw [hfiber_cod_tsubst1]; exact hPlam0)
      have hf2 := TmEq.sigma_fst_beta hA2 hFib2Cod hy2
        (by rw [hfiber_cod_tsubst1]; exact hCenterP2)
      exact hf1.trans (hxLine0.trans hf2.sym)
    refine .sigma_eta hBody0' hCenter2' hFstEq ?_
    have hSnd1 : HasType S Φ Γ2 (.snd ((Tm.pair xLine (.plam qSq)).dsubst1 .zero))
        (.pathP A2.dshift (.app idFn.tshift.tshift (.fst ((Tm.pair xLine (.plam qSq)).dsubst1 .zero))) (.var 1)) :=
      hfiber_snd hBody0'
    have hSnd2 : HasType S Φ Γ2 (.snd (.pair (.var 1) (.plam (Tm.var 1).dshift)))
        (.pathP A2.dshift (.app idFn.tshift.tshift (.fst ((Tm.pair xLine (.plam qSq)).dsubst1 .zero))) (.var 1)) := by
      have h := hfiber_snd hCenter2'
      have hAppEq : TmEq S Φ Γ2
          (.app idFn.tshift.tshift (.fst (.pair (.var 1) (.plam (Tm.var 1).dshift))))
          (.app idFn.tshift.tshift (.fst ((Tm.pair xLine (.plam qSq)).dsubst1 .zero))) A2 := by
        have hfn : HasType S Φ Γ2 idFn.tshift.tshift (.pi A2 A2.tshift) := by
          have hf := hidFn1.tshift hΓ1 hFib
          change HasType S _ _ _ (.pi A2 (A.tshift.tshift.tren (TRen.lift TRen.shift))) at hf
          rw [ty_tshift_tren_lift_shift] at hf; exact hf
        have ha := TmEq.app_cong (.refl hfn) hFstEq.sym
        rw [ty_tshift_tsubst1] at ha; exact ha
      have hTy : TyEq S Φ Γ2
          (.pathP A2.dshift (.app idFn.tshift.tshift (.fst (.pair (.var 1) (.plam (Tm.var 1).dshift)))) (.var 1))
          (.pathP A2.dshift (.app idFn.tshift.tshift (.fst ((Tm.pair xLine (.plam qSq)).dsubst1 .zero))) (.var 1)) :=
        .pathP (.refl hA2.dshift)
          (by rw [Ty.dsubst1_dshift]; exact hAppEq)
          (by rw [Ty.dsubst1_dshift]; exact .refl hy2)
      exact .conv h hTy
    rw [hfiber_cod_tsubst1]
    refine .pathP_eta hSnd1 hSnd2 ?_
    have hSndB1 := TmEq.sigma_snd_beta hA2 hFib2Cod
      (by have h := hxLine.dsubst1 .zero; rw [Ty.dsubst1_dshift] at h; exact h)
      (by rw [hfiber_cod_tsubst1]; exact hPlam0)
    have hP1 : TmEq S Φ.dshift Γ2.dshift
        (.papp (Tm.snd ((Tm.pair xLine (.plam qSq)).dsubst1 .zero)).dshift (.var 0))
        (qSq.dsubst (DSub.lift (DSub.single .zero))) A2.dshift := by
      rw [hfiber_cod_tsubst1] at hSndB1
      have h1 := TmEq.papp_cong hSndB1.dshift (.refl (.var 0))
      rw [ty_dshift_lift_dsubst1_var0] at h1
      have hPlam0' : HasType S Φ.dshift Γ2.dshift (qSq.dsubst (DSub.lift (DSub.single .zero))) A2.dshift := by
        have h := hqSq.dsubst (DSub.lift (DSub.single .zero))
        have h1 : FaceCtx.dsubst (DSub.lift (DSub.single .zero)) Φ.dshift.dshift = Φ.dshift := by
          rw [FaceCtx.dshift_dsubst, faceCtx_dsubst1_dshift]
        have h2 : Γ2.dshift.dshift.dsubst (DSub.lift (DSub.single .zero)) = Γ2.dshift := by
          simp only [Ctx.dshift, Ctx.dsubst_comp]; congr 1
        have h3 : A2.dshift.dshift.dsubst (DSub.lift (DSub.single .zero)) = A2.dshift := by
          simp only [Ty.dshift, Ty.dsubst_comp]; congr 1
        rw [h1, h2, h3] at h; exact h
      have hPlam0_e0 : TmEq S Φ Γ2
          ((qSq.dsubst (DSub.lift (DSub.single .zero))).dsubst1 .zero)
          (.app idFn.tshift.tshift (xLine.dsubst1 .zero)) (A2.dshift.dsubst1 .zero) := by
        have h := hqEnd0.dsubst1 .zero
        have h1 : (qSq.dsubst1 .zero).dsubst1 .zero = (qSq.dsubst (DSub.lift (DSub.single .zero))).dsubst1 .zero := by
          simp only [Tm.dsubst1, Tm.dsubst_comp]; congr 1
          funext j; refine Fin.cases rfl (fun k => Fin.cases rfl (fun _ => rfl) k) j
        rw [h1, Ty.dsubst1_dshift] at h
        have h2 : (Tm.app idFn.tshift.tshift.dshift xLine).dsubst1 .zero = .app idFn.tshift.tshift (xLine.dsubst1 .zero) := by
          simp only [Tm.dsubst1, Tm.dsubst, Tm.dsubst1_dshift]
        rw [h2] at h; exact h
      have hPlam0_e1 : TmEq S Φ Γ2
          ((qSq.dsubst (DSub.lift (DSub.single .zero))).dsubst1 .one)
          (.var 1) (A2.dshift.dsubst1 .one) := by
        have h := hqEnd1.dsubst1 .zero
        have h1 : (qSq.dsubst1 .one).dsubst1 .zero = (qSq.dsubst (DSub.lift (DSub.single .zero))).dsubst1 .one := by
          simp only [Tm.dsubst1, Tm.dsubst_comp]; congr 1
          funext j; refine Fin.cases rfl (fun k => Fin.cases rfl (fun _ => rfl) k) j
        rw [h1, Ty.dsubst1_dshift, Ty.dsubst1_dshift, Tm.dsubst1_dshift] at h
        rw [Ty.dsubst1_dshift]; exact h
      have hPlam0_wk : HasType S Φ.dshift.dshift Γ2.dshift.dshift
          ((qSq.dsubst (DSub.lift (DSub.single .zero))).dsubst DSub.wk1) A2.dshift.dshift := by
        have h := hPlam0'.dsubst DSub.wk1
        have hΓw : Γ2.dshift.dsubst DSub.wk1 = Γ2.dshift.dshift := by
          simp only [Ctx.dshift, Ctx.dsubst_comp, dsub_wk1_shift]
        have hAw : A2.dshift.dsubst DSub.wk1 = A2.dshift.dshift := by
          simp only [Ty.dshift, Ty.dsubst_comp, dsub_wk1_shift]
        rw [faceCtx_wk1_dshift, hΓw, hAw] at h; exact h
      have hBetaP := TmEq.papp_plam (.var 0) hA2.dshift.dshift hPlam0_wk
        (by
          have h := hPlam0_e0.dshift
          change TmEq S _ _ (Tm.dsubst DSub.shift _) _ (Ty.dsubst DSub.shift _) at h
          rw [Tm.dsubst1_dsubst, Ty.dsubst1_dsubst] at h
          change TmEq S _ _ _ _ ((A2.dshift.dsubst DSub.wk1).dsubst1 .zero) at h
          have hAeq : (A2.dshift.dsubst DSub.wk1).dsubst1 .zero = A2.dshift.dshift.dsubst1 .zero := by
            simp only [Ty.dshift, Ty.dsubst_comp, dsub_wk1_shift]
          rw [hAeq] at h; exact h)
        (by
          have h := hPlam0_e1.dshift
          change TmEq S _ _ (Tm.dsubst DSub.shift _) _ (Ty.dsubst DSub.shift _) at h
          rw [Tm.dsubst1_dsubst, Ty.dsubst1_dsubst] at h
          change TmEq S _ _ _ _ ((A2.dshift.dsubst DSub.wk1).dsubst1 .one) at h
          have hAeq : (A2.dshift.dsubst DSub.wk1).dsubst1 .one = A2.dshift.dshift.dsubst1 .one := by
            simp only [Ty.dshift, Ty.dsubst_comp, dsub_wk1_shift]
          rw [hAeq] at h; exact h)
      have hEq1 : ((qSq.dsubst (DSub.lift (DSub.single .zero))).dsubst DSub.wk1).dsubst1 (.var 0) =
          qSq.dsubst (DSub.lift (DSub.single .zero)) := by
        rw [Tm.dsubst1, Tm.dsubst_comp]
        have hi : DSub.comp (DSub.single (d := d + 1) (.var 0)) DSub.wk1 = DSub.id := by
          funext j; refine Fin.cases rfl (fun _ => rfl) j
        rw [hi, Tm.dsubst_id]
      rw [hEq1, Ty.dsubst1_dshift] at hBetaP
      exact h1.trans hBetaP
    have hSndB2 := TmEq.sigma_snd_beta hA2 hFib2Cod hy2
      (by rw [hfiber_cod_tsubst1]; exact hCenterP2)
    have hP2 : TmEq S Φ.dshift Γ2.dshift
        (.papp (Tm.snd (.pair (.var 1) (.plam (Tm.var 1).dshift))).dshift (.var 0))
        (Tm.var 1).dshift A2.dshift := by
      rw [hfiber_cod_tsubst1] at hSndB2
      have h1 := TmEq.papp_cong hSndB2.dshift (.refl (.var 0))
      rw [ty_dshift_lift_dsubst1_var0] at h1
      have hidBeta2 : TmEq S Φ Γ2 (.app idFn.tshift.tshift (.var 1)) (.var 1) A2 := by
        have h := TmEq.pi_beta hA2 (.var (.snoc hΓ2 hA2) 0) hy2
        change TmEq S Φ _ _ _ (A2.tshift.tsubst1 _) at h
        rw [ty_tshift_tsubst1] at h; exact h
      have hBetaP := TmEq.papp_plam (.var 0) hA2.dshift.dshift hy2.dshift.dshift
        (by rw [Tm.dsubst1_dshift, Ty.dsubst1_dshift]; exact hidBeta2.dshift.sym)
        (by rw [Tm.dsubst1_dshift, Ty.dsubst1_dshift]; exact .refl hy2.dshift)
      rw [Tm.dsubst1_dshift, Ty.dsubst1_dshift] at hBetaP
      have hplam : (Tm.plam (Tm.var (d := d) (n := n + 2) 1).dshift).dshift =
          .plam (Tm.var (d := d) (n := n + 2) 1).dshift.dshift := by
        change Tm.plam ((Tm.var (d := d) (n := n + 2) 1).dshift.dsubst (DSub.lift DSub.shift)) = _
        simp only [Tm.dshift, Tm.dsubst_comp]; congr 1
      rw [hplam] at h1
      exact h1.trans hBetaP
    exact hP1.trans (hqAt0.trans hP2.sym)
  have hBody1' : HasType S Φ Γ2 ((Tm.pair xLine (.plam qSq)).dsubst1 .one) (hfiber A2 A2 idFn.tshift.tshift (.var 1)) := by
    rw [← hFib2Eq]; exact hBody1
  have hEnd1 : TmEq S Φ Γ2
      ((Tm.pair xLine (.plam qSq)).dsubst1 .one)
      (.var 0) (fib.tshift.dshift.dsubst1 .one) := by
    rw [Ty.dsubst1_dshift, hFib2Eq]
    have hPlam1 := hPlamQ.dsubst1 .one
    have hP1Ty : (Ty.pathP A2.dshift.dshift (.app idFn.tshift.tshift.dshift xLine) (Tm.var 1).dshift).dsubst1 .one =
        .pathP A2.dshift (.app idFn.tshift.tshift (xLine.dsubst1 .one)) (.var 1) := by
      simp only [Ty.dsubst1, Ty.dsubst, Tm.dsubst, Ty.dshift, Tm.dshift, Ty.dsubst_comp, Tm.dsubst_comp,
        DSub.single_shift, Tm.dsubst_id]
      congr 1
    rw [hP1Ty] at hPlam1
    have hFstEq : TmEq S Φ Γ2
        (.fst ((Tm.pair xLine (.plam qSq)).dsubst1 .one)) (.fst (.var 0)) A2 := by
      have hf1 := TmEq.sigma_fst_beta hA2 hFib2Cod
        (by have h := hxLine.dsubst1 .one; rw [Ty.dsubst1_dshift] at h; exact h)
        (by rw [hfiber_cod_tsubst1]; exact hPlam1)
      exact hf1.trans hxLine1
    refine .sigma_eta hBody1' hfp2' hFstEq ?_
    have hSnd1 : HasType S Φ Γ2 (.snd ((Tm.pair xLine (.plam qSq)).dsubst1 .one))
        (.pathP A2.dshift (.app idFn.tshift.tshift (.fst ((Tm.pair xLine (.plam qSq)).dsubst1 .one))) (.var 1)) :=
      hfiber_snd hBody1'
    have hSnd2 : HasType S Φ Γ2 (.snd (.var 0))
        (.pathP A2.dshift (.app idFn.tshift.tshift (.fst ((Tm.pair xLine (.plam qSq)).dsubst1 .one))) (.var 1)) := by
      have hAppEq : TmEq S Φ Γ2
          (.app idFn.tshift.tshift (.fst (.var 0)))
          (.app idFn.tshift.tshift (.fst ((Tm.pair xLine (.plam qSq)).dsubst1 .one))) A2 := by
        have hfn : HasType S Φ Γ2 idFn.tshift.tshift (.pi A2 A2.tshift) := by
          have hf := hidFn1.tshift hΓ1 hFib
          change HasType S _ _ _ (.pi A2 (A.tshift.tshift.tren (TRen.lift TRen.shift))) at hf
          rw [ty_tshift_tren_lift_shift] at hf; exact hf
        have ha := TmEq.app_cong (.refl hfn) hFstEq.sym
        rw [ty_tshift_tsubst1] at ha; exact ha
      have hTy : TyEq S Φ Γ2
          (.pathP A2.dshift (.app idFn.tshift.tshift (.fst (.var 0))) (.var 1))
          (.pathP A2.dshift (.app idFn.tshift.tshift (.fst ((Tm.pair xLine (.plam qSq)).dsubst1 .one))) (.var 1)) :=
        .pathP (.refl hA2.dshift)
          (by rw [Ty.dsubst1_dshift]; exact hAppEq)
          (by rw [Ty.dsubst1_dshift]; exact .refl hy2)
      exact .conv hfpSnd hTy
    rw [hfiber_cod_tsubst1]
    refine .pathP_eta hSnd1 hSnd2 ?_
    have hSndB1 := TmEq.sigma_snd_beta hA2 hFib2Cod
      (by have h := hxLine.dsubst1 .one; rw [Ty.dsubst1_dshift] at h; exact h)
      (by rw [hfiber_cod_tsubst1]; exact hPlam1)
    have hP1 : TmEq S Φ.dshift Γ2.dshift
        (.papp (Tm.snd ((Tm.pair xLine (.plam qSq)).dsubst1 .one)).dshift (.var 0))
        (qSq.dsubst (DSub.lift (DSub.single .one))) A2.dshift := by
      rw [hfiber_cod_tsubst1] at hSndB1
      have h1 := TmEq.papp_cong hSndB1.dshift (.refl (.var 0))
      rw [ty_dshift_lift_dsubst1_var0] at h1
      have hPlam1' : HasType S Φ.dshift Γ2.dshift (qSq.dsubst (DSub.lift (DSub.single .one))) A2.dshift := by
        have h := hqSq.dsubst (DSub.lift (DSub.single .one))
        have h1 : FaceCtx.dsubst (DSub.lift (DSub.single .one)) Φ.dshift.dshift = Φ.dshift := by
          rw [FaceCtx.dshift_dsubst, faceCtx_dsubst1_dshift]
        have h2 : Γ2.dshift.dshift.dsubst (DSub.lift (DSub.single .one)) = Γ2.dshift := by
          simp only [Ctx.dshift, Ctx.dsubst_comp]; congr 1
        have h3 : A2.dshift.dshift.dsubst (DSub.lift (DSub.single .one)) = A2.dshift := by
          simp only [Ty.dshift, Ty.dsubst_comp]; congr 1
        rw [h1, h2, h3] at h; exact h
      have hPlam1_e0 : TmEq S Φ Γ2
          ((qSq.dsubst (DSub.lift (DSub.single .one))).dsubst1 .zero)
          (.app idFn.tshift.tshift (xLine.dsubst1 .one)) (A2.dshift.dsubst1 .zero) := by
        have h := hqEnd0.dsubst1 .one
        have h1 : (qSq.dsubst1 .zero).dsubst1 .one = (qSq.dsubst (DSub.lift (DSub.single .one))).dsubst1 .zero := by
          simp only [Tm.dsubst1, Tm.dsubst_comp]; congr 1
          funext j; refine Fin.cases rfl (fun k => Fin.cases rfl (fun _ => rfl) k) j
        rw [h1, Ty.dsubst1_dshift, Ty.dsubst1_dshift] at h
        have h2 : (Tm.app idFn.tshift.tshift.dshift xLine).dsubst1 .one = .app idFn.tshift.tshift (xLine.dsubst1 .one) := by
          simp only [Tm.dsubst1, Tm.dsubst, Tm.dsubst1_dshift]
        rw [h2] at h; rw [Ty.dsubst1_dshift]; exact h
      have hPlam1_e1 : TmEq S Φ Γ2
          ((qSq.dsubst (DSub.lift (DSub.single .one))).dsubst1 .one)
          (.var 1) (A2.dshift.dsubst1 .one) := by
        have h := hqEnd1.dsubst1 .one
        have h1 : (qSq.dsubst1 .one).dsubst1 .one = (qSq.dsubst (DSub.lift (DSub.single .one))).dsubst1 .one := by
          simp only [Tm.dsubst1, Tm.dsubst_comp]; congr 1
          funext j; refine Fin.cases rfl (fun k => Fin.cases rfl (fun _ => rfl) k) j
        rw [h1, Ty.dsubst1_dshift, Tm.dsubst1_dshift] at h; exact h
      have hPlam1_wk : HasType S Φ.dshift.dshift Γ2.dshift.dshift
          ((qSq.dsubst (DSub.lift (DSub.single .one))).dsubst DSub.wk1) A2.dshift.dshift := by
        have h := hPlam1'.dsubst DSub.wk1
        have hΓw : Γ2.dshift.dsubst DSub.wk1 = Γ2.dshift.dshift := by
          simp only [Ctx.dshift, Ctx.dsubst_comp, dsub_wk1_shift]
        have hAw : A2.dshift.dsubst DSub.wk1 = A2.dshift.dshift := by
          simp only [Ty.dshift, Ty.dsubst_comp, dsub_wk1_shift]
        rw [faceCtx_wk1_dshift, hΓw, hAw] at h; exact h
      have hBetaP := TmEq.papp_plam (.var 0) hA2.dshift.dshift hPlam1_wk
        (by
          have h := hPlam1_e0.dshift
          change TmEq S _ _ (Tm.dsubst DSub.shift _) _ (Ty.dsubst DSub.shift _) at h
          rw [Tm.dsubst1_dsubst, Ty.dsubst1_dsubst] at h
          change TmEq S _ _ _ _ ((A2.dshift.dsubst DSub.wk1).dsubst1 .zero) at h
          have hAeq : (A2.dshift.dsubst DSub.wk1).dsubst1 .zero = A2.dshift.dshift.dsubst1 .zero := by
            simp only [Ty.dshift, Ty.dsubst_comp, dsub_wk1_shift]
          rw [hAeq] at h; exact h)
        (by
          have h := hPlam1_e1.dshift
          change TmEq S _ _ (Tm.dsubst DSub.shift _) _ (Ty.dsubst DSub.shift _) at h
          rw [Tm.dsubst1_dsubst, Ty.dsubst1_dsubst] at h
          change TmEq S _ _ _ _ ((A2.dshift.dsubst DSub.wk1).dsubst1 .one) at h
          have hAeq : (A2.dshift.dsubst DSub.wk1).dsubst1 .one = A2.dshift.dshift.dsubst1 .one := by
            simp only [Ty.dshift, Ty.dsubst_comp, dsub_wk1_shift]
          rw [hAeq] at h; exact h)
      have hEq1 : ((qSq.dsubst (DSub.lift (DSub.single .one))).dsubst DSub.wk1).dsubst1 (.var 0) =
          qSq.dsubst (DSub.lift (DSub.single .one)) := by
        rw [Tm.dsubst1, Tm.dsubst_comp]
        have hi : DSub.comp (DSub.single (d := d + 1) (.var 0)) DSub.wk1 = DSub.id := by
          funext j; refine Fin.cases rfl (fun _ => rfl) j
        rw [hi, Tm.dsubst_id]
      rw [hEq1, Ty.dsubst1_dshift] at hBetaP
      exact h1.trans hBetaP
    exact hP1.trans hqAt1
  -- Assemble `isContr` pair and `equivTy` pair (both typing and congruence!)
  have hContrCod : TyWf S Φ Γ2
      (.pi fib.tshift (.pathP fib.dshift.tshift.tshift (.var 1) (.var 0))) := (isContr_tyWf hFib).inv_sigma.2
  have hContrSub : (Ty.pi fib.tshift (.pathP fib.dshift.tshift.tshift (.var 1) (.var 0))).tsubst1
      (.pair (.var 0) (.plam (Tm.var 0).dshift)) =
      .pi fib (.pathP fib.tshift.dshift (.pair (.var 1) (.plam (Tm.var 1).dshift)) (.var 0)) := by
    simp only [Ty.tsubst1, Ty.tsubst, Tm.tsubst, tsub_dshift_lift_single]
    congr 1
    · exact ty_tshift_tsubst1 fib _
    · congr 1
      rw [ty_tshift_lift_tsubst1, ty_dshift_tshift]
  have hContr : HasType S Φ (.snoc Γ A)
      (.pair (.pair (.var 0) (.plam (Tm.var 0).dshift)) (.lam fib (.plam (.pair xLine (.plam qSq)))))
      (isContr fib) :=
    .pair hFib hContrCod hCenter (by rw [hContrSub]; exact .lam hFib (.plam (TyWf.tshift hΓ1 hFib hFib).dshift hBodyFib hEnd0 hEnd1))
  have hContrEq : TmEq S Φ (.snoc Γ A)
      (.pair (.pair (.var 0) (.plam (Tm.var 0).dshift)) (.lam fib (.plam (.pair xLine (.plam qSq)))))
      (.pair (.pair (.var 0) (.plam (Tm.var 0).dshift)) (.lam fibB (.plam (.pair xLineB (.plam qSqB)))))
      (isContr fib) :=
    .pair_cong hFib hContrCod (.refl hCenter)
      (by rw [hContrSub]; exact .lam_cong hFib hFibEq (.plam_cong (TyWf.tshift hΓ1 hFib hFib).dshift hBodyFibEq hEnd0 hEnd1))
  have hEquivCod : TyWf S Φ (.snoc Γ (.pi A A.tshift)) (isEquivTy A.tshift A.tshift (.var 0)) :=
    (equivTy_tyWf hA hA).inv_sigma.2
  have hEqSub : (isEquivTy A.tshift A.tshift (.var 0)).tsubst1 idFn = isEquivTy A A idFn := by
    rw [Ty.tsubst1, isEquivTy_tsubst, ty_tshift_tsubst_single]; rfl
  refine ⟨.pair hFun hEquivCod hidFn (by rw [hEqSub]; exact .lam hA hContr),
          .pair_cong hFun hEquivCod hidFnEq (by rw [hEqSub]; exact .lam_cong hA hAB hContrEq),
          TmEq.sigma_fst_beta hFun hEquivCod hidFn (by rw [hEqSub]; exact .lam hA hContr)⟩

theorem idEquiv_hasType {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}
    (hA : TyWf S Φ Γ A) : HasType S Φ Γ (idEquiv A) (equivTy A A) :=
  (idEquiv_core hA (.refl hA)).1

theorem idEquiv_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n}
    (hA : TyWf S Φ Γ A) (hAB : TyEq S Φ Γ A B) :
    TmEq S Φ Γ (idEquiv A) (idEquiv B) (equivTy A A) :=
  (idEquiv_core hA hAB).2.1

theorem idEquiv_fst_beta {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}
    (hA : TyWf S Φ Γ A) : TmEq S Φ Γ (.fst (idEquiv A)) (.lam A (.var 0)) (.pi A A.tshift) :=
  (idEquiv_core hA (.refl hA)).2.2

end Feijoa.Rules
