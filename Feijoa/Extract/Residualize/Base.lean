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

theorem TyFills.isF2Skeleton_eq {D : Prop} {d n : Nat} :
    ∀ {A A' : Ty d n}, TyFills D A A' → A.isF2Skeleton = A'.isF2Skeleton
  | _, _, .leaf | _, _, .pathP _ _ _ | _, _, .el _ | _, _, .glue _ _ _ | _, _, .id _ _ _
  | _, _, .quot _ _ | _, _, .pushout _ _ _ _ _ => rfl
  | _, _, .unOp (op := op) hA => by
      cases op <;> simp [Ty.isF2Skeleton, hA.isF2Skeleton_eq]
  | _, _, .sum hA hB | _, _, .binder hA hB => by
      simp [Ty.isF2Skeleton, hA.isF2Skeleton_eq, hB.isF2Skeleton_eq]

theorem TyFills.eraseShape_eq {D : Prop} {d n : Nat} :
    ∀ {A A' : Ty d n}, TyFills D A A' → eraseShape A = eraseShape A'
  | _, _, .leaf | _, _, .pathP _ _ _ | _, _, .el _ | _, _, .glue _ _ _ | _, _, .id _ _ _
  | _, _, .quot _ _ | _, _, .pushout _ _ _ _ _ => rfl
  | _, _, .unOp (op := op) hA => by
      cases op <;> simp [eraseShape, hA.eraseShape_eq]
  | _, _, .sum hA hB => by simp [eraseShape, hA.eraseShape_eq, hB.eraseShape_eq]
  | _, _, .binder (op := op) hA hB => by
      cases op <;> simp [eraseShape, hA.eraseShape_eq, hB.eraseShape_eq]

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

/-! ## 3. Computational `defDecl`-Only Reduction (`CStep`, `CSteps`, `BigEval`) -/

/-- One-step computational weak-head reduction (unfolds ONLY transparent `defDecl`;
    never unfolds `opaqueDecl` or `axiomDecl`). -/
inductive CStep (S : Sig) : Tm 0 0 → Tm 0 0 → Prop where
  | const_def {c : DeclId} {ls : List Lvl} {A : Ty 0 0} {body : Tm 0 0} {u : Nat} :
      S.lookup c = some ⟨A, .defDecl body, u⟩ → ls.length = u →
      CStep S (.const c ls) (body.lsubst ls)
  | ann_beta {t : Tm 0 0} {A : Ty 0 0} :
      CStep S (.ann t A) t
  | boolRec_step {C : Ty 0 1} {t t' u0 u1 : Tm 0 0} :
      CStep S t t' → CStep S (.boolRec C t u0 u1) (.boolRec C t' u0 u1)
  | boolRec_true {C : Ty 0 1} {u0 u1 : Tm 0 0} :
      CStep S (.boolRec C .true u0 u1) u0
  | boolRec_false {C : Ty 0 1} {u0 u1 : Tm 0 0} :
      CStep S (.boolRec C .false u0 u1) u1
  | natRec_step {C : Ty 0 1} {z : Tm 0 0} {s : Tm 0 2} {t t' : Tm 0 0} :
      CStep S t t' → CStep S (.natRec C z s t) (.natRec C z s t')
  | natLit_zero : CStep S (.natLit 0) .zero
  | natLit_succ (k : Nat) : CStep S (.natLit (k + 1)) (.succ (.natLit k))
  | natRec_zero {C : Ty 0 1} {z : Tm 0 0} {s : Tm 0 2} :
      CStep S (.natRec C z s .zero) z
  | natRec_succ {C : Ty 0 1} {z : Tm 0 0} {s : Tm 0 2} {t : Tm 0 0} :
      CStep S (.natRec C z s (.succ t)) (s.tsubst2 t (.natRec C z s t))
  | sumRec_step {C : Ty 0 1} {u v : Tm 0 1} {t t' : Tm 0 0} :
      CStep S t t' → CStep S (.sumRec C u v t) (.sumRec C u v t')
  | sumRec_inl {C : Ty 0 1} {u v : Tm 0 1} {a : Tm 0 0} :
      CStep S (.sumRec C u v (.inl a)) (u.tsubst1 a)
  | sumRec_inr {C : Ty 0 1} {u v : Tm 0 1} {b : Tm 0 0} :
      CStep S (.sumRec C u v (.inr b)) (v.tsubst1 b)
  | listRec_step {C : Ty 0 1} {z : Tm 0 0} {c : Tm 0 3} {xs xs' : Tm 0 0} :
      CStep S xs xs' → CStep S (.listRec C z c xs) (.listRec C z c xs')
  | listRec_nil {C : Ty 0 1} {z : Tm 0 0} {c : Tm 0 3} :
      CStep S (.listRec C z c .nil) z
  | listRec_cons {C : Ty 0 1} {z : Tm 0 0} {c : Tm 0 3} {h t : Tm 0 0} :
      CStep S (.listRec C z c (.cons h t)) (c.tsubst3 h t (.listRec C z c t))
  | app_step {f f' u : Tm 0 0} :
      CStep S f f' → CStep S (.app f u) (.app f' u)
  | pi_beta {A : Ty 0 0} {t : Tm 0 1} {u : Tm 0 0} :
      CStep S (.app (.lam A t) u) (t.tsubst1 u)
  | fst_step {p p' : Tm 0 0} :
      CStep S p p' → CStep S (.fst p) (.fst p')
  | sigma_fst {t u : Tm 0 0} :
      CStep S (.fst (.pair t u)) t
  | snd_step {p p' : Tm 0 0} :
      CStep S p p' → CStep S (.snd p) (.snd p')
  | sigma_snd {t u : Tm 0 0} :
      CStep S (.snd (.pair t u)) u
  | papp_step {p p' : Tm 0 0} {r : Dim 0} :
      CStep S p p' → CStep S (.papp p r) (.papp p' r)
  | papp_plam {t : Tm 1 0} {r : Dim 0} :
      CStep S (.papp (.plam t) r) (t.dsubst1 r)
  | split_l {φ ψ : Cof 0} {t u : Tm 0 0} :
      extCofEval0 φ = true → CStep S (.split φ t ψ u) t
  | split_r {φ ψ : Cof 0} {t u : Tm 0 0} :
      extCofEval0 ψ = true → CStep S (.split φ t ψ u) u
  | com_refl {A : Ty 1 0} {r : Dim 0} {φ : Cof 0} {t : Tm 1 0} {b : Tm 0 0} :
      CStep S (.com A r r φ t b) b
  | com_face {A : Ty 1 0} {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} {b : Tm 0 0} :
      extCofEval0 φ = true → CStep S (.com A r r' φ t b) (t.dsubst1 r')
  | com_cap_step {A : Ty 1 0} {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} {b b' : Tm 0 0} :
      CStep S b b' → CStep S (.com A r r' φ t b) (.com A r r' φ t b')
  | com_unit {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} {b : Tm 0 0} :
      CStep S (.com .unit r r' φ t b) .tt
  | com_pi {A : Ty 1 0} {B : Ty 1 1} {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} {b : Tm 0 0} :
      CStep S (.com (.pi A B) r r' φ t b) (comPiReduct A B r r' φ t b)
  | com_sigma {A : Ty 1 0} {B : Ty 1 1} {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} {b : Tm 0 0} :
      CStep S (.com (.sigma A B) r r' φ t b) (comSigmaReduct A B r r' φ t b)
  | com_pathP {A : Ty 2 0} {a0 a1 : Tm 1 0} {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} {b : Tm 0 0} :
      CStep S (.com (.pathP A a0 a1) r r' φ t b) (comPathPReduct A a0 a1 r r' φ t b)
  | com_fhcom {A : Ty 0 0} {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} {b : Tm 0 0} :
      A.isDiscreteHead = true → CStep S (.com A.dshift r r' φ t b) (.fhcom A r r' φ t b)
  | com_sum_inl {A B : Ty 1 0} {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} {u : Tm 0 0} :
      isRefutable0 φ = true →
      CStep S (.com (.sum A B) r r' φ t (.inl u)) (.inl (.com A r r' φ .abort u))
  | com_sum_inr {A B : Ty 1 0} {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} {v : Tm 0 0} :
      isRefutable0 φ = true →
      CStep S (.com (.sum A B) r r' φ t (.inr v)) (.inr (.com B r r' φ .abort v))
  | com_list_nil {A : Ty 1 0} {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} :
      isRefutable0 φ = true →
      CStep S (.com (.list A) r r' φ t .nil) .nil
  | com_list_cons {A : Ty 1 0} {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} {bh bt : Tm 0 0} :
      isRefutable0 φ = true →
      CStep S (.com (.list A) r r' φ t (.cons bh bt))
        (.cons (.com A r r' φ .abort bh) (.com (.list A) r r' φ .abort bt))
  | fhcom_refl {A : Ty 0 0} {r : Dim 0} {φ : Cof 0} {t : Tm 1 0} {b : Tm 0 0} :
      CStep S (.fhcom A r r φ t b) b
  | fhcom_face {A : Ty 0 0} {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} {b : Tm 0 0} :
      extCofEval0 φ = true → CStep S (.fhcom A r r' φ t b) (t.dsubst1 r')
  | fhcom_cap_step {A : Ty 0 0} {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} {b b' : Tm 0 0} :
      CStep S b b' → CStep S (.fhcom A r r' φ t b) (.fhcom A r r' φ t b')
  | fhcom_true {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} :
      isRefutable0 φ = true → CStep S (.fhcom .bool r r' φ t .true) .true
  | fhcom_false {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} :
      isRefutable0 φ = true → CStep S (.fhcom .bool r r' φ t .false) .false
  | fhcom_zero {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} :
      isRefutable0 φ = true → CStep S (.fhcom .nat r r' φ t .zero) .zero
  | fhcom_succ {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} {u : Tm 0 0} :
      isRefutable0 φ = true →
      CStep S (.fhcom .nat r r' φ t (.succ u)) (.succ (.fhcom .nat r r' φ .abort u))
  | fhcom_inl {A B : Ty 0 0} {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} {u : Tm 0 0} :
      isRefutable0 φ = true →
      CStep S (.fhcom (.sum A B) r r' φ t (.inl u)) (.inl (.com A.dshift r r' φ .abort u))
  | fhcom_inr {A B : Ty 0 0} {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} {v : Tm 0 0} :
      isRefutable0 φ = true →
      CStep S (.fhcom (.sum A B) r r' φ t (.inr v)) (.inr (.com B.dshift r r' φ .abort v))
  | fhcom_nil {A : Ty 0 0} {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} :
      isRefutable0 φ = true →
      CStep S (.fhcom (.list A) r r' φ t .nil) .nil
  | fhcom_cons {A : Ty 0 0} {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} {bh bt : Tm 0 0} :
      isRefutable0 φ = true →
      CStep S (.fhcom (.list A) r r' φ t (.cons bh bt))
        (.cons (.com A.dshift r r' φ .abort bh) (.fhcom (.list A) r r' φ .abort bt))
  -- F3: open defDecl-only reduction & --lift-bool universe-path scrutinee steps
  | red {t t' : Tm 0 0} :
      TmRed S t t' → CStep S t t'
  | com_el_papp_boolRec_step {C : Ty 1 1} {s s' : Tm 0 0} {p1 p2 : Tm 1 0} {q : Dim 1}
      {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} {b : Tm 0 0} :
      CStep S s s' →
      CStep S (.com (.el (.papp (.boolRec C s.dshift p1 p2) q)) r r' φ t b)
              (.com (.el (.papp (.boolRec C s'.dshift p1 p2) q)) r r' φ t b)

/-- Reflexive-transitive closure of `CStep S`. -/
inductive CSteps (S : Sig) : Tm 0 0 → Tm 0 0 → Prop where
  | refl {t : Tm 0 0} : CSteps S t t
  | step {t1 t2 t3 : Tm 0 0} : CStep S t1 t2 → CSteps S t2 t3 → CSteps S t1 t3

theorem CSteps.single {S : Sig} {t1 t2 : Tm 0 0} (h : CStep S t1 t2) : CSteps S t1 t2 :=
  .step h .refl

theorem CSteps.trans {S : Sig} {t1 t2 t3 : Tm 0 0}
    (h1 : CSteps S t1 t2) (h2 : CSteps S t2 t3) : CSteps S t1 t3 := by
  induction h1 with
  | refl => exact h2
  | step hs _ ih => exact .step hs (ih h2)

theorem CSteps.boolRec {S : Sig} {C : Ty 0 1} {t t' u0 u1 : Tm 0 0}
    (h : CSteps S t t') : CSteps S (.boolRec C t u0 u1) (.boolRec C t' u0 u1) := by
  induction h with
  | refl => exact .refl
  | step hs _ ih => exact .step (.boolRec_step hs) ih

theorem CSteps.natRec {S : Sig} {C : Ty 0 1} {z : Tm 0 0} {s : Tm 0 2} {t t' : Tm 0 0}
    (h : CSteps S t t') : CSteps S (.natRec C z s t) (.natRec C z s t') := by
  induction h with
  | refl => exact .refl
  | step hs _ ih => exact .step (.natRec_step hs) ih

theorem CSteps.sumRec {S : Sig} {C : Ty 0 1} {u v : Tm 0 1} {t t' : Tm 0 0}
    (h : CSteps S t t') : CSteps S (.sumRec C u v t) (.sumRec C u v t') := by
  induction h with
  | refl => exact .refl
  | step hs _ ih => exact .step (.sumRec_step hs) ih

theorem CSteps.listRec {S : Sig} {C : Ty 0 1} {z : Tm 0 0} {c : Tm 0 3} {xs xs' : Tm 0 0}
    (h : CSteps S xs xs') : CSteps S (.listRec C z c xs) (.listRec C z c xs') := by
  induction h with
  | refl => exact .refl
  | step hs _ ih => exact .step (.listRec_step hs) ih

theorem CSteps.app {S : Sig} {f f' u : Tm 0 0} (h : CSteps S f f') :
    CSteps S (.app f u) (.app f' u) := by
  induction h with
  | refl => exact .refl
  | step hs _ ih => exact .step (.app_step hs) ih

theorem CSteps.fst {S : Sig} {p p' : Tm 0 0} (h : CSteps S p p') :
    CSteps S (.fst p) (.fst p') := by
  induction h with
  | refl => exact .refl
  | step hs _ ih => exact .step (.fst_step hs) ih

theorem CSteps.snd {S : Sig} {p p' : Tm 0 0} (h : CSteps S p p') :
    CSteps S (.snd p) (.snd p') := by
  induction h with
  | refl => exact .refl
  | step hs _ ih => exact .step (.snd_step hs) ih

theorem CSteps.com_cap {S : Sig} {A : Ty 1 0} {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0}
    {b b' : Tm 0 0} (h : CSteps S b b') : CSteps S (.com A r r' φ t b) (.com A r r' φ t b') := by
  induction h with
  | refl => exact .refl
  | step hs _ ih => exact .step (.com_cap_step hs) ih

theorem CSteps.fhcom_cap {S : Sig} {A : Ty 0 0} {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0}
    {b b' : Tm 0 0} (h : CSteps S b b') : CSteps S (.fhcom A r r' φ t b) (.fhcom A r r' φ t b') := by
  induction h with
  | refl => exact .refl
  | step hs _ ih => exact .step (.fhcom_cap_step hs) ih

theorem CSteps.com_el_papp_boolRec {S : Sig} {C : Ty 1 1} {s s' : Tm 0 0} {p1 p2 : Tm 1 0}
    {q : Dim 1} {r r' : Dim 0} {φ : Cof 0} {t : Tm 1 0} {b : Tm 0 0}
    (h : CSteps S s s') :
    CSteps S (.com (.el (.papp (.boolRec C s.dshift p1 p2) q)) r r' φ t b)
             (.com (.el (.papp (.boolRec C s'.dshift p1 p2) q)) r r' φ t b) := by
  induction h with
  | refl => exact .refl
  | step hs _ ih => exact .step (.com_el_papp_boolRec_step hs) ih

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

theorem tyWf_inv_pathP {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {a0 a1 : Tm d n} :
    TyWf S Φ Γ (.pathP A a0 a1) →
      TyWf S Φ.dshift Γ.dshift A ∧ HasType S Φ Γ a0 (A.dsubst1 .zero) ∧ HasType S Φ Γ a1 (A.dsubst1 .one)
  | .pathP hA h0 h1 => ⟨hA, h0, h1⟩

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

/-- Every `CStep` on a well-typed closed term preserves both `TmEq` and `HasType`. -/
theorem CStep.preserves {S : Sig} (hSig : SigWf S) {t t' : Tm 0 0} {T : Ty 0 0}
    (hstep : CStep S t t') (ht : HasType S [] .nil t T) :
    TmEq S [] .nil t t' T ∧ HasType S [] .nil t' T := by
  induction hstep generalizing T with
  | @const_def c ls A body u hc hlen =>
      obtain ⟨decl, hc', _, hEq⟩ := ht.inv_const hSig
      rw [hc] at hc'; injection hc' with hd; subst hd
      have hdelta : TmEq S [] .nil (.const c ls) (body.lsubst ls).closedShift (A.lsubst ls).closedShift :=
        TmEq.const_delta (S := S) (d := 0) (n := 0) (Φ := []) .nil hc hlen
      rw [tm_closedShift_zero, ty_closedShift_zero] at hdelta
      rw [ty_closedShift_zero] at hEq
      have hteq := TmEq.conv hdelta hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | ann_beta =>
      obtain ⟨hA, ht', hEq⟩ := ht.inv_ann hSig
      have hteq := (TmEq.ann_beta hA ht').conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | boolRec_step hs ih =>
      obtain ⟨hC, hscr, h0, h1, hEq⟩ := ht.inv_boolRec hSig
      obtain ⟨hteq, _⟩ := ih hscr
      have hcon := (TmEq.boolRec_cong (.refl hC) hteq (.refl h0) (.refl h1)).conv hEq
      exact ⟨hcon, (hcon.hasTypes hSig).2⟩
  | boolRec_true =>
      obtain ⟨hC, _, h0, h1, hEq⟩ := ht.inv_boolRec hSig
      have hteq := (TmEq.boolRec_true hC h0 h1).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | boolRec_false =>
      obtain ⟨hC, _, h0, h1, hEq⟩ := ht.inv_boolRec hSig
      have hteq := (TmEq.boolRec_false hC h0 h1).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | natRec_step hs ih =>
      obtain ⟨hC, hz, hstep', hscr, hEq⟩ := ht.inv_natRec hSig
      obtain ⟨hteq, _⟩ := ih hscr
      have hcon := (TmEq.natRec_cong hC (.refl hC) (.refl hz) (.refl hstep') hteq).conv hEq
      exact ⟨hcon, (hcon.hasTypes hSig).2⟩
  | natLit_zero =>
      have hteq := (TmEq.natLit_zero .nil).conv (ht.inv_natLit hSig)
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | natLit_succ k =>
      have hteq := (TmEq.natLit_succ k .nil).conv (ht.inv_natLit hSig)
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | natRec_zero =>
      obtain ⟨hC, hz, hstep', _, hEq⟩ := ht.inv_natRec hSig
      have hteq := (TmEq.natRec_zero hC hz hstep').conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | natRec_succ =>
      obtain ⟨hC, hz, hstep', hscr, hEq⟩ := ht.inv_natRec hSig
      obtain ⟨ht', _⟩ := hscr.inv_succ hSig
      have hteq := (TmEq.natRec_succ hC hz hstep' ht').conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | sumRec_step hs ih =>
      obtain ⟨A, B, hA, hB, hC, hu, hv, hscr, hEq⟩ := ht.inv_sumRec hSig
      obtain ⟨hteq, _⟩ := ih hscr
      have hcon := (TmEq.sumRec_cong hA hB (.refl hC) (.refl hu) (.refl hv) hteq).conv hEq
      exact ⟨hcon, (hcon.hasTypes hSig).2⟩
  | sumRec_inl =>
      obtain ⟨A, B, hA, hB, hC, hu, hv, hscr, hEq⟩ := ht.inv_sumRec hSig
      obtain ⟨A', B', _, _, ha, hsum⟩ := hscr.inv_inl hSig
      obtain ⟨hAA', _⟩ := hsum.sum_inj hSig
      have hteq := (TmEq.sumRec_inl hA hB hC hu hv (.conv ha hAA')).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | sumRec_inr =>
      obtain ⟨A, B, hA, hB, hC, hu, hv, hscr, hEq⟩ := ht.inv_sumRec hSig
      obtain ⟨A', B', _, _, hb, hsum⟩ := hscr.inv_inr hSig
      obtain ⟨_, hBB'⟩ := hsum.sum_inj hSig
      have hteq := (TmEq.sumRec_inr hA hB hC hu hv (.conv hb hBB')).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | listRec_step hs ih =>
      obtain ⟨A, hA, hC, hz, hc, hscr, hEq⟩ := ht.inv_listRec hSig
      obtain ⟨hteq, _⟩ := ih hscr
      have hcon := (TmEq.listRec_cong hA hC (.refl hC) (.refl hz) (.refl hc) hteq).conv hEq
      exact ⟨hcon, (hcon.hasTypes hSig).2⟩
  | listRec_nil =>
      obtain ⟨A, hA, hC, hz, hc, _, hEq⟩ := ht.inv_listRec hSig
      have hteq := (TmEq.listRec_nil hA hC hz hc).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | listRec_cons =>
      obtain ⟨A, hA, hC, hz, hc, hscr, hEq⟩ := ht.inv_listRec hSig
      obtain ⟨_, _, hh, htl, hlist⟩ := hscr.inv_cons hSig
      have hteq := (TmEq.listRec_cons hA hC hz hc (.conv hh hlist.list_inj) (.conv htl hlist)).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | app_step hs ih =>
      obtain ⟨A, B, hf, hu, hEq⟩ := ht.inv_app hSig
      obtain ⟨hteq, _⟩ := ih hf
      have hcon := (TmEq.app_cong hteq (.refl hu)).conv hEq
      exact ⟨hcon, (hcon.hasTypes hSig).2⟩
  | pi_beta =>
      obtain ⟨A, B, hf, hu, hEq⟩ := ht.inv_app hSig
      obtain ⟨B', hA', hbody, hpi⟩ := hf.inv_lam hSig
      obtain ⟨hA'A, hB'B⟩ := hpi.pi_inj hSig
      have hu' : HasType S [] .nil _ _ := .conv hu hA'A.sym
      have hbeta := TmEq.pi_beta hA' hbody hu'
      have hBsub : TyEq S [] .nil (B'.tsubst1 _) (B.tsubst1 _) := hB'B.tsubst1 .nil hu'
      have hteq := (hbeta.conv hBsub).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | fst_step hs ih =>
      obtain ⟨A, B, hp, hEq⟩ := ht.inv_fst hSig
      obtain ⟨hteq, _⟩ := ih hp
      have hcon := (TmEq.fst_cong hteq).conv hEq
      exact ⟨hcon, (hcon.hasTypes hSig).2⟩
  | sigma_fst =>
      obtain ⟨A, B, hp, hEq⟩ := ht.inv_fst hSig
      obtain ⟨A', B', hA', hB', ht1, ht2, hsig⟩ := hp.inv_pair hSig
      obtain ⟨hA'A, _⟩ := hsig.sigma_inj hSig
      have hteq := ((TmEq.sigma_fst_beta hA' hB' ht1 ht2).conv hA'A).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | snd_step hs ih =>
      obtain ⟨A, B, hp, hEq⟩ := ht.inv_snd hSig
      obtain ⟨hteq, _⟩ := ih hp
      have hcon := (TmEq.snd_cong hteq).conv hEq
      exact ⟨hcon, (hcon.hasTypes hSig).2⟩
  | sigma_snd =>
      obtain ⟨A, B, hp, hEq⟩ := ht.inv_snd hSig
      obtain ⟨A', B', hA', hB', ht1, ht2, hsig⟩ := hp.inv_pair hSig
      obtain ⟨hA'A, hB'B⟩ := hsig.sigma_inj hSig
      have hbeta := TmEq.sigma_snd_beta hA' hB' ht1 ht2
      have hBsub1 : TyEq S [] .nil (B'.tsubst1 _) (B.tsubst1 _) := hB'B.tsubst1 .nil ht1
      have hBwf : TyWf S [] (.snoc .nil A) B := (tyWf_inv_sigma (hp.tyWf hSig)).2
      have hfstEq : TmEq S [] .nil (.fst (.pair _ _)) _ A :=
        (TmEq.sigma_fst_beta hA' hB' ht1 ht2).conv hA'A
      have hBsub2 : TyEq S [] .nil (B.tsubst1 _) (B.tsubst1 (.fst (.pair _ _))) :=
        (TyEq.tsubst1_cong .nil hBwf (.fst hp) hfstEq).sym
      have hteq := ((hbeta.conv hBsub1).conv hBsub2).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | papp_step hs ih =>
      obtain ⟨A, a0, a1, hp, hEq⟩ := ht.inv_papp hSig
      obtain ⟨hteq, _⟩ := ih hp
      have hcon := (TmEq.papp_cong hteq (.refl _)).conv hEq
      exact ⟨hcon, (hcon.hasTypes hSig).2⟩
  | @papp_plam _ r =>
      obtain ⟨A, a0, a1, hp, hEq⟩ := ht.inv_papp hSig
      obtain ⟨A', a0', a1', hA', hbody, h0, h1, hpath⟩ := hp.inv_plam hSig
      have hA'A := hpath.pathP_inj hSig
      have hbeta := TmEq.papp_plam r hA' hbody h0 h1
      have hteq := (hbeta.conv (hA'A.dsubst1 r)).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | split_l hφ =>
      obtain ⟨_, hTwf, ht1, hu1, hov⟩ := ht.inv_split hSig
      have hteq := TmEq.split_l (extCofEval0_sound hφ) hTwf ht1 hu1 hov
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | split_r hψ =>
      obtain ⟨_, hTwf, ht1, hu1, hov⟩ := ht.inv_split hSig
      have hteq := TmEq.split_r (extCofEval0_sound hψ) hTwf ht1 hu1 hov
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | com_refl =>
      obtain ⟨hA, ht1, hb, hcap, hEq⟩ := ht.inv_com hSig
      have hteq := (TmEq.com_refl (.refl _) hA ht1 hb hcap).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | com_face hφ =>
      obtain ⟨hA, ht1, hb, hcap, hEq⟩ := ht.inv_com hSig
      have hteq := (TmEq.com_face (extCofEval0_sound hφ) hA ht1 hb hcap).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | com_cap_step hs ih =>
      obtain ⟨hA, ht1, hb, hcap, hEq⟩ := ht.inv_com hSig
      obtain ⟨hbeq, _⟩ := ih hb
      have hcon := (TmEq.com_cong (.refl hA) (.refl _) (.refl _)
        ⟨.head [] _, .head [] _⟩ (.refl ht1) hbeq hcap).conv hEq
      exact ⟨hcon, (hcon.hasTypes hSig).2⟩
  | @com_unit _ r' _ _ _ =>
      obtain ⟨_, ht1, hb, hcap, hEq⟩ := ht.inv_com hSig
      have hteq := TmEq.conv (TmEq.com_unit (r' := r') ht1 hb hcap) hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | com_pi =>
      obtain ⟨hPi, ht1, hb, hcap, hEq⟩ := ht.inv_com hSig
      obtain ⟨hA, hB⟩ := tyWf_inv_pi hPi
      have hteq := (TmEq.com_pi hA hB ht1 hb hcap).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | com_sigma =>
      obtain ⟨hSigTy, ht1, hb, hcap, hEq⟩ := ht.inv_com hSig
      obtain ⟨hA, hB⟩ := tyWf_inv_sigma hSigTy
      have hteq := (TmEq.com_sigma hA hB ht1 hb hcap).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | com_pathP =>
      obtain ⟨hPathTy, ht1, hb, hcap, hEq⟩ := ht.inv_com hSig
      obtain ⟨hA, h0, h1⟩ := tyWf_inv_pathP hPathTy
      have hteq := (TmEq.com_pathP hA h0 h1 ht1 hb hcap).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | @com_fhcom A r r' φ t0 b hd =>
      obtain ⟨hAd, ht1, hb, hcap, hEq⟩ := ht.inv_com hSig
      have hA : TyWf S [] .nil A := by
        have h' := hAd.dsubst (DSub.single r)
        simp only [Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id] at h'
        exact h'
      have hb' : HasType S [] .nil b A := by
        simp only [Ty.dsubst1, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id] at hb
        exact hb
      have hcap' : TmEq S [φ] .nil (t0.dsubst1 r) b A := by
        simp only [Ty.dsubst1, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id] at hcap
        exact hcap
      have hEq' : TyEq S [] .nil A T := by
        simp only [Ty.dsubst1, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id] at hEq
        exact hEq
      have hteq := (TmEq.com_fhcom (r' := r') hd hA ht1 hb' hcap').conv hEq'
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | @com_sum_inl A B r r' φ t0 u href =>
      obtain ⟨hSum, ht1, hb, hcap, hEq⟩ := ht.inv_com hSig
      obtain ⟨hA, hB⟩ := tyWf_inv_sum hSum
      obtain ⟨_, _, _, _, hu0, hSumEq⟩ := hb.inv_inl hSig
      obtain ⟨hA0A, _⟩ := hSumEq.sum_inj hSig
      have hu : HasType S [] .nil u (A.dsubst1 r) := .conv hu0 hA0A
      have hbot : CofEntails (d := 0) [φ] .cbot := isRefutable0_sound href
      have hbotD : CofEntails (d := 1) [φ.dshift] .cbot := hbot.dshift
      have ht0 : HasType S [φ.dshift] .nil .abort A := .abort hbotD (hA.faceCons _)
      have htEq : TmEq S [φ.dshift] .nil t0 (.inl .abort) (.sum A B) :=
        .absurd hbotD ht1 (.inl (hA.faceCons _) (hB.faceCons _) ht0)
      have hcap0 : TmEq S [φ] .nil (Tm.abort.dsubst1 r) u (A.dsubst1 r) :=
        .absurd hbot (.abort hbot ((hA.dsubst1 r).faceCons _)) (hu.faceCons _)
      have hteq := (TmEq.com_sum_inl hA hB ht1 ht0 htEq hb hu (.refl hb) hcap hcap0).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | @com_sum_inr A B r r' φ t0 v href =>
      obtain ⟨hSum, ht1, hb, hcap, hEq⟩ := ht.inv_com hSig
      obtain ⟨hA, hB⟩ := tyWf_inv_sum hSum
      obtain ⟨_, _, _, _, hv0, hSumEq⟩ := hb.inv_inr hSig
      obtain ⟨_, hB0B⟩ := hSumEq.sum_inj hSig
      have hv : HasType S [] .nil v (B.dsubst1 r) := .conv hv0 hB0B
      have hbot : CofEntails (d := 0) [φ] .cbot := isRefutable0_sound href
      have hbotD : CofEntails (d := 1) [φ.dshift] .cbot := hbot.dshift
      have ht0 : HasType S [φ.dshift] .nil .abort B := .abort hbotD (hB.faceCons _)
      have htEq : TmEq S [φ.dshift] .nil t0 (.inr .abort) (.sum A B) :=
        .absurd hbotD ht1 (.inr (hA.faceCons _) (hB.faceCons _) ht0)
      have hcap0 : TmEq S [φ] .nil (Tm.abort.dsubst1 r) v (B.dsubst1 r) :=
        .absurd hbot (.abort hbot ((hB.dsubst1 r).faceCons _)) (hv.faceCons _)
      have hteq := (TmEq.com_sum_inr hA hB ht1 ht0 htEq hb hv (.refl hb) hcap hcap0).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | @com_list_nil A r r' φ t0 href =>
      obtain ⟨hList, ht1, hb, _, hEq⟩ := ht.inv_com hSig
      have hA := hList.inv_list
      have hbotD : CofEntails (d := 1) [φ.dshift] .cbot := (isRefutable0_sound href).dshift
      have htEq : TmEq S [φ.dshift] .nil t0 .nil (.list A) :=
        .absurd hbotD ht1 (.nil (hA.faceCons _))
      have hteq := (TmEq.com_list_nil (r := r) (r' := r') hA ht1 htEq hb (.refl hb)).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | @com_list_cons A r r' φ t0 bh bt href =>
      obtain ⟨hList, ht1, hb, hcap, hEq⟩ := ht.inv_com hSig
      have hA := hList.inv_list
      obtain ⟨_, _, hbh0, hbt0, hListEq⟩ := hb.inv_cons hSig
      have hbh : HasType S [] .nil bh (A.dsubst1 r) := .conv hbh0 hListEq.list_inj
      have hbt : HasType S [] .nil bt (.list (A.dsubst1 r)) := .conv hbt0 hListEq
      have hbot : CofEntails (d := 0) [φ] .cbot := isRefutable0_sound href
      have hbotD : CofEntails (d := 1) [φ.dshift] .cbot := hbot.dshift
      have hth : HasType S [φ.dshift] .nil .abort A := .abort hbotD (hA.faceCons _)
      have htt : HasType S [φ.dshift] .nil .abort (.list A) := .abort hbotD (.list (hA.faceCons _))
      have htEq : TmEq S [φ.dshift] .nil t0 (.cons .abort .abort) (.list A) :=
        .absurd hbotD ht1 (.cons hth htt)
      have hcapH : TmEq S [φ] .nil (Tm.abort.dsubst1 r) bh (A.dsubst1 r) :=
        .absurd hbot (.abort hbot ((hA.dsubst1 r).faceCons _)) (hbh.faceCons _)
      have hcapT : TmEq S [φ] .nil (Tm.abort.dsubst1 r) bt (.list (A.dsubst1 r)) :=
        .absurd hbot (.abort hbot (.list ((hA.dsubst1 r).faceCons _))) (hbt.faceCons _)
      have hteq := (TmEq.com_list_cons (r' := r') hA ht1 hth htt htEq hb hbh hbt (.refl hb) hcap hcapH hcapT).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | fhcom_refl =>
      obtain ⟨hd, hA, ht1, hb, hcap, hEq⟩ := ht.inv_fhcom hSig
      have hteq := (TmEq.fhcom_refl hd (.refl _) hA ht1 hb hcap).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | @fhcom_face _ _ r' _ _ _ hφ =>
      obtain ⟨hd, hA, ht1, hb, hcap, hEq⟩ := ht.inv_fhcom hSig
      have hteq := (TmEq.fhcom_face (r' := r') hd (extCofEval0_sound hφ) hA ht1 hb hcap).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | @fhcom_cap_step _ r r' _ _ _ _ hs ih =>
      obtain ⟨hd, hA, ht1, hb, hcap, hEq⟩ := ht.inv_fhcom hSig
      obtain ⟨hbeq, _⟩ := ih hb
      have hcon := (TmEq.fhcom_cong hd hd (.refl hA) (.refl r) (.refl r')
        ⟨.head [] _, .head [] _⟩ (.refl ht1) hbeq hcap).conv hEq
      exact ⟨hcon, (hcon.hasTypes hSig).2⟩
  | @fhcom_true r r' φ t0 href =>
      obtain ⟨_, _, ht1, hb, _, hEq⟩ := ht.inv_fhcom hSig
      have hbotD : CofEntails (d := 1) [φ.dshift] .cbot := (isRefutable0_sound href).dshift
      have htEq : TmEq S [φ.dshift] .nil t0 .true .bool := .absurd hbotD ht1 (.true .nil)
      have hteq := (TmEq.fhcom_true (r := r) (r' := r') ht1 hb htEq (.refl hb)).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | @fhcom_false r r' φ t0 href =>
      obtain ⟨_, _, ht1, hb, _, hEq⟩ := ht.inv_fhcom hSig
      have hbotD : CofEntails (d := 1) [φ.dshift] .cbot := (isRefutable0_sound href).dshift
      have htEq : TmEq S [φ.dshift] .nil t0 .false .bool := .absurd hbotD ht1 (.false .nil)
      have hteq := (TmEq.fhcom_false (r := r) (r' := r') ht1 hb htEq (.refl hb)).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | @fhcom_zero r r' φ t0 href =>
      obtain ⟨_, _, ht1, hb, _, hEq⟩ := ht.inv_fhcom hSig
      have hbotD : CofEntails (d := 1) [φ.dshift] .cbot := (isRefutable0_sound href).dshift
      have htEq : TmEq S [φ.dshift] .nil t0 .zero .nat := .absurd hbotD ht1 (.zero .nil)
      have hteq := (TmEq.fhcom_zero (r := r) (r' := r') ht1 hb htEq (.refl hb)).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | @fhcom_succ r r' φ t0 u href =>
      obtain ⟨_, _, ht1, hb, hcap, hEq⟩ := ht.inv_fhcom hSig
      obtain ⟨hu, _⟩ := hb.inv_succ hSig
      have hbot : CofEntails (d := 0) [φ] .cbot := isRefutable0_sound href
      have hbotD : CofEntails (d := 1) [φ.dshift] .cbot := hbot.dshift
      have ht0' : HasType S [φ.dshift] .nil .abort .nat := .abort hbotD (.nat .nil)
      have htEq : TmEq S [φ.dshift] .nil t0 (.succ .abort) .nat := .absurd hbotD ht1 (.succ ht0')
      have hcap0 : TmEq S [φ] .nil (Tm.abort.dsubst1 r) u .nat :=
        .absurd hbot (.abort hbot (.nat .nil)) (hu.faceCons _)
      have hteq := (TmEq.fhcom_succ (r' := r') ht1 ht0' htEq hb hu (.refl hb) hcap hcap0).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | @fhcom_inl A B r r' φ t0 u href =>
      obtain ⟨_, hSum, ht1, hb, hcap, hEq⟩ := ht.inv_fhcom hSig
      obtain ⟨hA, hB⟩ := tyWf_inv_sum hSum
      obtain ⟨_, _, _, _, hu0, hSumEq⟩ := hb.inv_inl hSig
      obtain ⟨hA0A, _⟩ := hSumEq.sum_inj hSig
      have hu : HasType S [] .nil u A := .conv hu0 hA0A
      have hbot : CofEntails (d := 0) [φ] .cbot := isRefutable0_sound href
      have hbotD : CofEntails (d := 1) [φ.dshift] .cbot := hbot.dshift
      have ht0' : HasType S [φ.dshift] .nil .abort A.dshift := .abort hbotD (hA.dshift.faceCons _)
      have htEq : TmEq S [φ.dshift] .nil t0 (.inl .abort) (Ty.sum A B).dshift :=
        .absurd hbotD ht1 (.inl (hA.dshift.faceCons _) (hB.dshift.faceCons _) ht0')
      have hcap0 : TmEq S [φ] .nil (Tm.abort.dsubst1 r) u A :=
        .absurd hbot (.abort hbot (hA.faceCons _)) (hu.faceCons _)
      have hteq := (TmEq.fhcom_inl (r' := r') hA hB ht1 ht0' htEq hb hu (.refl hb) hcap hcap0).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | @fhcom_inr A B r r' φ t0 v href =>
      obtain ⟨_, hSum, ht1, hb, hcap, hEq⟩ := ht.inv_fhcom hSig
      obtain ⟨hA, hB⟩ := tyWf_inv_sum hSum
      obtain ⟨_, _, _, _, hv0, hSumEq⟩ := hb.inv_inr hSig
      obtain ⟨_, hB0B⟩ := hSumEq.sum_inj hSig
      have hv : HasType S [] .nil v B := .conv hv0 hB0B
      have hbot : CofEntails (d := 0) [φ] .cbot := isRefutable0_sound href
      have hbotD : CofEntails (d := 1) [φ.dshift] .cbot := hbot.dshift
      have ht0' : HasType S [φ.dshift] .nil .abort B.dshift := .abort hbotD (hB.dshift.faceCons _)
      have htEq : TmEq S [φ.dshift] .nil t0 (.inr .abort) (Ty.sum A B).dshift :=
        .absurd hbotD ht1 (.inr (hA.dshift.faceCons _) (hB.dshift.faceCons _) ht0')
      have hcap0 : TmEq S [φ] .nil (Tm.abort.dsubst1 r) v B :=
        .absurd hbot (.abort hbot (hB.faceCons _)) (hv.faceCons _)
      have hteq := (TmEq.fhcom_inr (r' := r') hA hB ht1 ht0' htEq hb hv (.refl hb) hcap hcap0).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | @fhcom_nil A r r' φ t0 href =>
      obtain ⟨_, hList, ht1, hb, _, hEq⟩ := ht.inv_fhcom hSig
      have hA := hList.inv_list
      have hbotD : CofEntails (d := 1) [φ.dshift] .cbot := (isRefutable0_sound href).dshift
      have htEq : TmEq S [φ.dshift] .nil t0 .nil (Ty.list A).dshift :=
        .absurd hbotD ht1 (.nil (hA.dshift.faceCons _))
      have hteq := (TmEq.fhcom_nil (r := r) (r' := r') hA ht1 htEq hb (.refl hb)).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | @fhcom_cons A r r' φ t0 bh bt href =>
      obtain ⟨_, hList, ht1, hb, hcap, hEq⟩ := ht.inv_fhcom hSig
      have hA := hList.inv_list
      obtain ⟨_, _, hbh0, hbt0, hListEq⟩ := hb.inv_cons hSig
      have hbh : HasType S [] .nil bh A := .conv hbh0 hListEq.list_inj
      have hbt : HasType S [] .nil bt (.list A) := .conv hbt0 hListEq
      have hbot : CofEntails (d := 0) [φ] .cbot := isRefutable0_sound href
      have hbotD : CofEntails (d := 1) [φ.dshift] .cbot := hbot.dshift
      have hth : HasType S [φ.dshift] .nil .abort A.dshift := .abort hbotD (hA.dshift.faceCons _)
      have htt : HasType S [φ.dshift] .nil .abort (Ty.list A).dshift :=
        .abort hbotD (.list (hA.dshift.faceCons _))
      have htEq : TmEq S [φ.dshift] .nil t0 (.cons .abort .abort) (Ty.list A).dshift :=
        .absurd hbotD ht1 (.cons hth htt)
      have hcapH : TmEq S [φ] .nil (Tm.abort.dsubst1 r) bh A :=
        .absurd hbot (.abort hbot (hA.faceCons _)) (hbh.faceCons _)
      have hcapT : TmEq S [φ] .nil (Tm.abort.dsubst1 r) bt (.list A) :=
        .absurd hbot (.abort hbot (.list (hA.faceCons _))) (hbt.faceCons _)
      have hteq := (TmEq.fhcom_cons (r' := r') hA ht1 hth htt htEq hb hbh hbt (.refl hb) hcap hcapH hcapT).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩
  | red hred =>
      exact hred.sound hSig ht
  | @com_el_papp_boolRec_step C s s' p1 p2 q r r' φ t0 b hs ih =>
      obtain ⟨hAwf, ht1, hb, hcap, hEq⟩ := ht.inv_com hSig
      obtain ⟨l, hpapp⟩ := hAwf.inv_el
      obtain ⟨Ap, a0, a1, hbr, hApEq⟩ := hpapp.inv_papp hSig
      obtain ⟨hC, hscrD, hp1, hp2, hCEq⟩ := hbr.inv_boolRec hSig
      have hscr0 : HasType S [] .nil s .bool := by
        have h0 := hscrD.dsubst (DSub.single (.zero (d := 0)))
        simp only [Tm.dshift, Tm.dsubst_comp, DSub.single_shift, Tm.dsubst_id, Ty.dsubst,
          FaceCtx.dshift, Ctx.dshift, Ctx.dsubst, FaceCtx.dsubst] at h0
        exact h0
      obtain ⟨hsEq, _⟩ := ih hscr0
      have hsEqD : TmEq S [] .nil s.dshift s'.dshift .bool := hsEq.dsubst DSub.shift
      have hbrEq : TmEq S [] .nil (.boolRec C s.dshift p1 p2) (.boolRec C s'.dshift p1 p2) (.pathP Ap a0 a1) :=
        (TmEq.boolRec_cong (.refl hC) hsEqD (.refl hp1) (.refl hp2)).conv hCEq
      have hpappEq : TmEq S [] .nil (.papp (.boolRec C s.dshift p1 p2) q) (.papp (.boolRec C s'.dshift p1 p2) q) (.u l) :=
        (TmEq.papp_cong hbrEq (.refl q)).conv hApEq
      have hTyStep : TyEq S [] .nil (.el (.papp (.boolRec C s.dshift p1 p2) q)) (.el (.papp (.boolRec C s'.dshift p1 p2) q)) :=
        TyEq.el_cong hpappEq
      have hteq := (TmEq.com_cong hTyStep (.refl r) (.refl r')
        ⟨.head [] φ, .head [] φ⟩ (.refl ht1) (.refl hb) hcap).conv hEq
      exact ⟨hteq, (hteq.hasTypes hSig).2⟩

theorem CSteps.preserves {S : Sig} (hSig : SigWf S) {t t' : Tm 0 0} {T : Ty 0 0}
    (hsteps : CSteps S t t') (ht : HasType S [] .nil t T) :
    TmEq S [] .nil t t' T ∧ HasType S [] .nil t' T := by
  induction hsteps with
  | refl => exact ⟨.refl ht, ht⟩
  | step hs _ ih =>
      obtain ⟨h1, ht2⟩ := hs.preserves hSig ht
      obtain ⟨h2, ht3⟩ := ih ht2
      exact ⟨h1.trans h2, ht3⟩

/-- Canonical big-step evaluation of a closed `F1` term to a canonical `DataTy` value
    using strictly `defDecl`-only `CSteps`. -/
inductive BigEval (S : Sig) : DataTy → Tm 0 0 → Tm 0 0 → Prop where
  | unit {t : Tm 0 0} : CSteps S t .tt → BigEval S .unit t .tt
  | bTrue {t : Tm 0 0} : CSteps S t .true → BigEval S .bool t .true
  | bFalse {t : Tm 0 0} : CSteps S t .false → BigEval S .bool t .false
  | zero {t : Tm 0 0} : CSteps S t .zero → BigEval S .nat t .zero
  | succ {t u v : Tm 0 0} :
      CSteps S t (.succ u) → BigEval S .nat u v → BigEval S .nat t (.succ v)
  | pair {A B : DataTy} {t t1 t2 v1 v2 : Tm 0 0} :
      CSteps S t (.pair t1 t2) → BigEval S A t1 v1 → BigEval S B t2 v2 →
      BigEval S (.pair A B) t (.pair v1 v2)
  | inl {A B : DataTy} {t u v : Tm 0 0} :
      CSteps S t (.inl u) → BigEval S A u v → BigEval S (.sum A B) t (.inl v)
  | inr {A B : DataTy} {t u v : Tm 0 0} :
      CSteps S t (.inr u) → BigEval S B u v → BigEval S (.sum A B) t (.inr v)
  | nil {A : DataTy} {t : Tm 0 0} :
      CSteps S t .nil → BigEval S (.list A) t .nil
  | cons {A : DataTy} {t h tl vh vtl : Tm 0 0} :
      CSteps S t (.cons h tl) → BigEval S A h vh → BigEval S (.list A) tl vtl →
      BigEval S (.list A) t (.cons vh vtl)

theorem BigEval.expand {S : Sig} {D : DataTy} {t1 t2 v : Tm 0 0}
    (hsteps : CSteps S t1 t2) (hb : BigEval S D t2 v) : BigEval S D t1 v := by
  cases hb with
  | unit h => exact .unit (hsteps.trans h)
  | bTrue h => exact .bTrue (hsteps.trans h)
  | bFalse h => exact .bFalse (hsteps.trans h)
  | zero h => exact .zero (hsteps.trans h)
  | succ h hu => exact .succ (hsteps.trans h) hu
  | pair h h1 h2 => exact .pair (hsteps.trans h) h1 h2
  | inl h hu => exact .inl (hsteps.trans h) hu
  | inr h hu => exact .inr (hsteps.trans h) hu
  | nil h => exact .nil (hsteps.trans h)
  | cons h h1 h2 => exact .cons (hsteps.trans h) h1 h2

theorem BigEval.tmEq_nat {S : Sig} (hSig : SigWf S) {t v : Tm 0 0}
    (hb : BigEval S .nat t v) (ht : HasType S [] .nil t .nat) :
    TmEq S [] .nil t v .nat := by
  generalize hD : DataTy.nat = D at hb
  induction hb with
  | zero hst => exact (hst.preserves hSig ht).1
  | succ hst hbu ih =>
      obtain ⟨h1, hts⟩ := hst.preserves hSig ht
      obtain ⟨hu, _⟩ := hts.inv_succ hSig
      exact h1.trans (.succ_cong (ih hu rfl))
  | unit _ | bTrue _ | bFalse _ | pair _ _ _ | inl _ _ | inr _ _ | nil _ | cons _ _ _ => cases hD

/-- A literal evaluates to its unary numeral (`M10.0n`), by `CStep.natLit_zero` and
    `CStep.natLit_succ`. -/
theorem BigEval.natLit {S : Sig} : ∀ k : Nat, BigEval S .nat (.natLit k) (reifyNat k)
  | 0 => .zero (CSteps.single .natLit_zero)
  | k + 1 => .succ (CSteps.single (.natLit_succ k)) (BigEval.natLit k)

/-- A literal is its unary numeral (`natLit_zero`, `natLit_succ`). -/
theorem natLit_tmEq_reifyNat {S : Sig} : ∀ k : Nat, TmEq S [] .nil (.natLit k) (reifyNat k) .nat
  | 0 => .natLit_zero .nil
  | k + 1 => (TmEq.natLit_succ k .nil).trans (.succ_cong (natLit_tmEq_reifyNat k))



end Feijoa.Extract
