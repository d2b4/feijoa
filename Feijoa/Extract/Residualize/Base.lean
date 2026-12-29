import Feijoa.Extract.CoreIR
import Feijoa.Extract.Reduce
import Feijoa.Rules.Inversion
import Feijoa.Extract.Residualize.BaseDefs

namespace Feijoa.Extract

open Feijoa.Syntax
open Feijoa.Rules

theorem isF2Skeleton_tsubst {d m n : Nat} (γ : TSub d m n) :
    ∀ (A : Ty d n), (A.tsubst γ).isF2Skeleton = A.isF2Skeleton
  | .empty | .unit | .bool | .nat | .pathP _ _ _ | .u _ | .el _ | .glue _ _ _ _ | .s1 | .susp _ | .trunc _ | .id _ _ _ | .quot _ _ | .pushout _ _ _ _ _ => rfl
  | .sum A B => by simp [Ty.tsubst, Ty.isF2Skeleton, isF2Skeleton_tsubst γ A, isF2Skeleton_tsubst γ B]
  | .pi A B | .sigma A B => by
      simp [Ty.tsubst, Ty.isF2Skeleton, isF2Skeleton_tsubst γ A, isF2Skeleton_tsubst (TSub.lift γ) B]
  | .list A => by
      simp [Ty.tsubst, Ty.isF2Skeleton, isF2Skeleton_tsubst γ A]

theorem eraseShape_dsubst {k d n : Nat} (σ : DSub k d) :
    ∀ (A : Ty d n), eraseShape (A.dsubst σ) = eraseShape A
  | .empty | .unit | .bool | .nat | .pathP _ _ _ | .u _ | .el _ | .glue _ _ _ _ | .s1 | .susp _ | .trunc _ | .id _ _ _ | .quot _ _ | .pushout _ _ _ _ _ => rfl
  | .sum A B | .sigma A B | .pi A B => by
      simp [Ty.dsubst, eraseShape, eraseShape_dsubst σ A, eraseShape_dsubst σ B]
  | .list A => by
      simp [Ty.dsubst, eraseShape, eraseShape_dsubst σ A]

theorem eraseShape_tsubst1 {d n : Nat} (A : Ty d (n + 1)) (u : Tm d n) :
    eraseShape (A.tsubst1 u) = eraseShape A :=
  eraseShape_tsubst (TSub.single u) A

theorem eraseShape_closedShift {d n : Nat} (A : Ty 0 0) :
    eraseShape (A.closedShift (d := d) (n := n)) = eraseShape A := by
  unfold Ty.closedShift
  rw [eraseShape_tren, eraseShape_dsubst]

theorem eraseTyOpt_dsubst {k d n : Nat} (σ : DSub k d) (A : Ty d n) :
    eraseTyOpt (A.dsubst σ) = eraseTyOpt A := by
  simp only [eraseTyOpt, eraseShape_dsubst]

theorem eraseTyOpt_tsubst {d m n : Nat} (γ : TSub d m n) (A : Ty d n) :
    eraseTyOpt (A.tsubst γ) = eraseTyOpt A := by
  simp only [eraseTyOpt, eraseShape_tsubst]

theorem eraseTyOpt_tsubst1 {d n : Nat} (A : Ty d (n + 1)) (u : Tm d n) :
    eraseTyOpt (A.tsubst1 u) = eraseTyOpt A :=
  eraseTyOpt_tsubst (TSub.single u) A

theorem eraseTyOpt_closedShift {d n : Nat} (A : Ty 0 0) :
    eraseTyOpt (A.closedShift (d := d) (n := n)) = eraseTyOpt A := by
  simp only [eraseTyOpt, eraseShape_closedShift]

/-- Canonical `EShape` of a first-order observable `DataTy`. -/
theorem DataTy.toEShape_ne_erased : ∀ (D : DataTy), D.toEShape ≠ .erased
  | .unit | .bool | .nat | .pair _ _ | .sum _ _ | .list _ => fun h => by cases h

theorem DataTy.toEShape_toIR : ∀ (D : DataTy), D.toEShape.toIR = some D.toIR
  | .unit | .bool | .nat => rfl
  | .pair A B => by simp [DataTy.toEShape, EShape.toIR, DataTy.toIR, A.toEShape_toIR, B.toEShape_toIR]
  | .sum A B => by simp [DataTy.toEShape, EShape.toIR, DataTy.toIR, A.toEShape_toIR, B.toEShape_toIR]
  | .list A => by simp [DataTy.toEShape, EShape.toIR, DataTy.toIR, A.toEShape_toIR]

theorem eraseShape_dataTy {d n : Nat} :
    ∀ (D : DataTy), eraseShape (D.toTy (d := d) (n := n)) = D.toEShape
  | .unit | .bool | .nat => rfl
  | .pair A B => by
      simp [DataTy.toTy, DataTy.toEShape, eraseShape, eraseShape_dataTy A, eraseShape_dataTy B,
        A.toEShape_ne_erased, B.toEShape_ne_erased]
  | .sum A B => by
      simp [DataTy.toTy, DataTy.toEShape, eraseShape, eraseShape_dataTy A, eraseShape_dataTy B]
  | .list A => by
      simp [DataTy.toTy, DataTy.toEShape, eraseShape, eraseShape_dataTy A]

theorem eraseTyOpt_dataTy {d n : Nat} (D : DataTy) :
    eraseTyOpt (D.toTy (d := d) (n := n)) = some D.toIR := by
  simp only [eraseTyOpt, eraseShape_dataTy, DataTy.toEShape_toIR]

theorem eraseCoreTy_ok_f2 {d n : Nat} {A : Ty d n} {e : Option IRTy}
    (h : eraseCoreTy A = .ok e) : A.isF2Skeleton = true := by
  unfold eraseCoreTy at h
  cases hsh : eraseCoreShape A with
  | error _ => rw [hsh] at h; cases h
  | ok sh => exact (eraseCoreShape_ok_eq hsh).2

theorem except_ok_bind {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => simp [bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, h⟩

theorem OptIRExpr.eval_weakenClosed {irΓ : List IRTy} :
    ∀ {e : Option IRTy} (o : OptIRExpr [] e) (ρ : EnvIR irΓ),
      (o.weakenClosed (irΓ := irΓ)).eval ρ = o.eval ()
  | none, .erased, _ => rfl
  | some _, .kept expr, ρ => expr.eval_weakenClosed ρ

/-! ## 3. Inversion lemmas, and the equality behind `--lift-bool` -/

theorem tm_closedShift_zero (t : Tm 0 0) : t.closedShift (d := 0) (n := 0) = t := by
  unfold Tm.closedShift
  have hd : DSub.closed (d := 0) = DSub.id := funext (fun i => Fin.elim0 i)
  have hr : TRen.closed (n := 0) = TRen.id := funext (fun i => Fin.elim0 i)
  rw [hd, hr, Tm.dsubst_id, Tm.tren_id]

theorem ty_closedShift_zero (A : Ty 0 0) : A.closedShift (d := 0) (n := 0) = A := by
  unfold Ty.closedShift
  have hd : DSub.closed (d := 0) = DSub.id := funext (fun i => Fin.elim0 i)
  have hr : TRen.closed (n := 0) = TRen.id := funext (fun i => Fin.elim0 i)
  rw [hd, hr, Ty.dsubst_id, Ty.tren_id]

theorem tyWf_inv_sigma {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)} :
    TyWf S Φ Γ (.sigma A B) → TyWf S Φ Γ A ∧ TyWf S Φ (.snoc Γ A) B
  | .sigma hA hB => ⟨hA, hB⟩

theorem tyWf_inv_pi {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)} :
    TyWf S Φ Γ (.pi A B) → TyWf S Φ Γ A ∧ TyWf S Φ (.snoc Γ A) B
  | .pi hA hB => ⟨hA, hB⟩

theorem tyWf_inv_sum {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n} :
    TyWf S Φ Γ (.sum A B) → TyWf S Φ Γ A ∧ TyWf S Φ Γ B
  | .sum hA hB => ⟨hA, hB⟩

theorem sigWf_lookup_def {S : Sig} (hSig : SigWf S) :
    ∀ {c : DeclId} {A : Ty 0 0} {body : Tm 0 0} {u : Nat},
      S.lookup c = some ⟨A, .defDecl body, u⟩ →
      A.lvlScoped u = true ∧ body.lvlScoped u = true ∧ HasType S [] .nil body A := by
  induction hSig with
  | nil => intro _ _ _ _ h; cases h
  | @defDecl S' A' body' u' _ hScA hScB _ hBody ih =>
      intro c A body u hc
      by_cases heq : c = S'.len
      · subst heq
        rw [Sig.lookup_snoc_eq] at hc
        injection hc with hd; injection hd with hA hK hu; injection hK with hB
        subst hA; subst hB; subst hu
        exact ⟨hScA, hScB, hBody.sigWeaken (SigPrefix.snoc S' _)⟩
      · rw [Sig.lookup_snoc_of_ne heq] at hc
        obtain ⟨h1, h2, h3⟩ := ih hc
        exact ⟨h1, h2, h3.sigWeaken (SigPrefix.snoc S' _)⟩
  | @opaqueDecl S' _ _ _ _ _ _ _ _ ih =>
      intro c A body u hc
      by_cases heq : c = S'.len
      · subst heq; rw [Sig.lookup_snoc_eq] at hc; cases hc
      · rw [Sig.lookup_snoc_of_ne heq] at hc
        obtain ⟨h1, h2, h3⟩ := ih hc
        exact ⟨h1, h2, h3.sigWeaken (SigPrefix.snoc S' _)⟩
  | @axiomDecl S' _ _ _ _ _ ih =>
      intro c A body u hc
      by_cases heq : c = S'.len
      · subst heq; rw [Sig.lookup_snoc_eq] at hc; cases hc
      · rw [Sig.lookup_snoc_of_ne heq] at hc
        obtain ⟨h1, h2, h3⟩ := ih hc
        exact ⟨h1, h2, h3.sigWeaken (SigPrefix.snoc S' _)⟩

theorem hasType_inv_ground {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {T : Ty d n}
    (h : HasType S Φ Γ t T) :
    (t = .tt → TyEq S Φ Γ .unit T) ∧
    (t = .true → TyEq S Φ Γ .bool T) ∧
    (t = .false → TyEq S Φ Γ .bool T) ∧
    (t = .zero → TyEq S Φ Γ .nat T) := by
  match h with
  | .tt hΓ => exact ⟨fun _ => .refl (.unit hΓ), (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
  | .true hΓ => exact ⟨(fun h => by cases h), fun _ => .refl (.bool hΓ), (fun h => by cases h), (fun h => by cases h)⟩
  | .false hΓ => exact ⟨(fun h => by cases h), (fun h => by cases h), fun _ => .refl (.bool hΓ), (fun h => by cases h)⟩
  | .zero hΓ => exact ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h), fun _ => .refl (.nat hΓ)⟩
  | .conv h' hEq =>
      have ih := hasType_inv_ground h'
      exact ⟨fun ht => (ih.1 ht).trans hEq, fun ht => (ih.2.1 ht).trans hEq,
        fun ht => (ih.2.2.1 ht).trans hEq, fun ht => (ih.2.2.2 ht).trans hEq⟩
  | .var _ _ | .const _ _ _ | .emptyRec _ _ | .boolRec _ _ _ _ | .succ _ | .natLit _ _
  | .natRec _ _ _ _ | .inl _ _ _ | .inr _ _ _ | .sumRec _ _ _ _ _ _ | .lam _ _
  | .app _ _ | .pair _ _ _ _ | .fst _ | .snd _ | .plam _ _ _ _ | .papp _ _
  | .abort _ _ | .split _ _ _ _ _ | .com _ _ _ _ | .fhcom _ _ _ _ _ | .ann _ _
  | .cEmpty _ _ | .cUnit _ _ | .cBool _ _ | .cNat _ _ | .cU _ _
  | .cSum _ _ | .cPi _ _ | .cSigma _ _ | .cPathP _ _ _ | .cGlue _ _ _
  | .lift _ | .glueTm _ _ _ _ _ _ | .unglue _ _ _ _ | .nil _ | .cons _ _ | .listRec _ _ _ _ _ | .cList _
  | .base _ | .loop _ _ | .s1Rec _ _ _ _ _ _ | .cS1 _ _
  | .north _ | .south _ | .merid _ _ | .suspRec _ _ _ _ _ _ _ _ | .coeSusp _ _ | .cSusp _
  | .inTrunc _ | .squash _ _ _ | .truncRec _ _ _ _ _ | .coeTrunc _ _ | .cTrunc _
  | .idIn _ _ _ _ _ | .idRec _ _ _ _ _ | .coeId _ _ _ _ | .cId _ _ _
  | .quotIn _ _ _ | .quotEq _ _ _ _ _ _ | .quotTrunc _ _ _ _ _ _ | .quotRec _ _ _ _ _ _ _ | .coeQuot _ _ _ | .cQuot _ _
  | .inlP _ _ _ _ _ _ | .inrP _ _ _ _ _ _ | .glueP _ _ _ _ _ _ _ | .pushoutRec _ _ _ _ _ _ _ _ _ _ _ _
  | .coePushout _ _ _ _ _ _ | .cPushout _ _ _ _ _ =>
      exact ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
termination_by structural h

/-- A composition along `boolRec C s p1 p2` depends on `s` only up to equality. -/
theorem com_el_papp_boolRec_tmEq {S : Sig} (hSig : SigWf S) {C : Ty 1 1} {s s' : Tm 0 0}
    {p1 p2 : Tm 1 0} {q : Dim 1} {r r' : Dim 0} {φ : Cof 0} {t0 : Tm 1 0} {b : Tm 0 0} {T : Ty 0 0}
    (ht : HasType S [] .nil (.com (.el (.papp (.boolRec C s.dshift p1 p2) q)) r r' φ t0 b) T)
    (hs : HasType S [] .nil s .bool → TmEq S [] .nil s s' .bool) :
    TmEq S [] .nil (.com (.el (.papp (.boolRec C s.dshift p1 p2) q)) r r' φ t0 b)
      (.com (.el (.papp (.boolRec C s'.dshift p1 p2) q)) r r' φ t0 b) T := by
    obtain ⟨hAwf, ht1, hb, hcap, hEq⟩ := ht.inv_com hSig
    obtain ⟨l, hpapp⟩ := hAwf.inv_el
    obtain ⟨Ap, a0, a1, hbr, hApEq⟩ := hpapp.inv_papp hSig
    obtain ⟨hC, hscrD, hp1, hp2, hCEq⟩ := hbr.inv_boolRec hSig
    have hscr0 : HasType S [] .nil s .bool := by
      have h0 := hscrD.dsubst (DSub.single (.zero (d := 0)))
      simp only [Tm.dshift, Tm.dsubst_comp, DSub.single_shift, Tm.dsubst_id, Ty.dsubst,
        FaceCtx.dshift, Ctx.dshift, Ctx.dsubst, FaceCtx.dsubst] at h0
      exact h0
    have hsEq := hs hscr0
    have hsEqD : TmEq S [] .nil s.dshift s'.dshift .bool := hsEq.dsubst DSub.shift
    have hbrEq : TmEq S [] .nil (.boolRec C s.dshift p1 p2) (.boolRec C s'.dshift p1 p2) (.pathP Ap a0 a1) :=
      (TmEq.boolRec_cong (.refl hC) hsEqD (.refl hp1) (.refl hp2)).conv hCEq
    have hpappEq : TmEq S [] .nil (.papp (.boolRec C s.dshift p1 p2) q) (.papp (.boolRec C s'.dshift p1 p2) q) (.u l) :=
      (TmEq.papp_cong hbrEq (.refl q)).conv hApEq
    have hTyStep : TyEq S [] .nil (.el (.papp (.boolRec C s.dshift p1 p2) q)) (.el (.papp (.boolRec C s'.dshift p1 p2) q)) :=
      TyEq.el_cong hpappEq
    have hteq := (TmEq.com_cong hTyStep (.refl r) (.refl r')
      ⟨.head [] φ, .head [] φ⟩ (.refl ht1) (.refl hb) hcap).conv hEq
    exact hteq

/-- The hoist of `--lift-bool` as an equality: a composition along `boolRec C s p1 p2` is the
    composition along the branch that `s` equals. -/
theorem com_el_papp_boolRec_branch {S : Sig} (hSig : SigWf S) {C : Ty 1 1} {s : Tm 0 0}
    {p1 p2 : Tm 1 0} {q : Dim 1} {r r' : Dim 0} {φ : Cof 0} {t0 : Tm 1 0} {b : Tm 0 0} {T : Ty 0 0}
    (ht : HasType S [] .nil (.com (.el (.papp (.boolRec C s.dshift p1 p2) q)) r r' φ t0 b) T) :
    ∀ v : Bool, TmEq S [] .nil s (DataTy.reify .bool v) .bool →
      TmEq S [] .nil (.com (.el (.papp (.boolRec C s.dshift p1 p2) q)) r r' φ t0 b)
        (.com (.el (.papp (if v then p1 else p2) q)) r r' φ t0 b) T
  | true, hs =>
      have h := com_el_papp_boolRec_tmEq hSig ht fun _ => hs
      h.trans (tmEq_com_line hSig (fun hA => by
        obtain ⟨_, hpapp⟩ := hA.inv_el
        obtain ⟨_, _, _, hbr, hAp⟩ := hpapp.inv_papp hSig
        obtain ⟨hC, _, h1, h2, hEq⟩ := hbr.inv_boolRec hSig
        exact .el_cong ((TmEq.papp_cong ((TmEq.boolRec_true hC h1 h2).conv hEq) (.refl q)).conv hAp))
        (h.hasTypes hSig).2)
  | false, hs =>
      have h := com_el_papp_boolRec_tmEq hSig ht fun _ => hs
      h.trans (tmEq_com_line hSig (fun hA => by
        obtain ⟨_, hpapp⟩ := hA.inv_el
        obtain ⟨_, _, _, hbr, hAp⟩ := hpapp.inv_papp hSig
        obtain ⟨hC, _, h1, h2, hEq⟩ := hbr.inv_boolRec hSig
        exact .el_cong ((TmEq.papp_cong ((TmEq.boolRec_false hC h1 h2).conv hEq) (.refl q)).conv hAp))
        (h.hasTypes hSig).2)

/-- A literal equals its unary numeral (`M10.0n`). -/
theorem natLit_tmEq_reifyNat {S : Sig} : ∀ k : Nat, TmEq S [] .nil (.natLit k) (reifyNat k) .nat
  | 0 => .natLit_zero .nil
  | k + 1 => (TmEq.natLit_succ k .nil).trans (.succ_cong (natLit_tmEq_reifyNat k))



end Feijoa.Extract
