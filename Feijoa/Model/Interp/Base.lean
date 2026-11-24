import Feijoa.Model.Kan

/-!
# Semantic Contexts, Judgments, Type Rules & Tarski `El` Decoding (`Feijoa.Model.Interp.Base`)
-/

namespace Feijoa.Model

open Feijoa.Syntax
open Feijoa.Rules

/-! ## 1. Semantic Contexts, Judgments & Core Algebra -/

/-- Tail of a parallel term substitution (dropping variable 0). -/
def tsubTail {d m n : Nat} (σ : TSub d m (n + 1)) : TSub d m n :=
  fun x => σ x.succ

/-- Extend a parallel term substitution at variable 0. -/
def tsubCons {d m n : Nat} (a : Tm d m) (σ : TSub d m n) : TSub d m (n + 1) :=
  Fin.cases a σ

/-- Semantic context relation: two term-closed parallel substitutions `σ1, σ2` are related
    at context `Γ` under cube map `ρ : DSub k d`. -/
def CtxRel (S : Sig) : {d n : Nat} → Ctx d n → {k : Nat} → DSub k d → TSub k 0 n → TSub k 0 n → Prop
  | _, _, .nil, _, _, _, _ => True
  | _, _, .snoc Γ A, _, ρ, σ1, σ2 =>
      CtxRel S Γ ρ (tsubTail σ1) (tsubTail σ2) ∧
      ∃ (l : Nat) (R : CubPer _),
        SemTyAt S l ((A.dsubst ρ).tsubst (tsubTail σ1)) ((A.dsubst ρ).tsubst (tsubTail σ2)) R ∧
        R.rel DSub.id (σ1 0) (σ2 0)

/-- Semantic type equality at a uniform finite universe level `l`. -/
def TyEqOk (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n) : Prop :=
  ∃ l : Nat, ∀ {k : Nat} {ρ : DSub k d} {σ1 σ2 : TSub k 0 n},
    FaceSat ρ Φ → CtxRel S Γ ρ σ1 σ2 →
    ∃ R : CubPer k, SemTyAt S l ((A.dsubst ρ).tsubst σ1) ((B.dsubst ρ).tsubst σ2) R

/-- Semantic type well-formedness (`A ≡ A`). -/
abbrev TyOk (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A : Ty d n) : Prop :=
  TyEqOk S Φ Γ A A

/-- Semantic context well-formedness. -/
def CtxOk (S : Sig) {d : Nat} (Φ : FaceCtx d) : {n : Nat} → Ctx d n → Prop
  | _, .nil => True
  | _, .snoc Γ A => CtxOk S Φ Γ ∧ TyOk S Φ Γ A

/-- Semantic term equality (universal over the type's level `l` and PER `R`). -/
def TmEqOk (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) : Prop :=
  ∀ {k : Nat} {ρ : DSub k d} {σ1 σ2 : TSub k 0 n},
    FaceSat ρ Φ → CtxRel S Γ ρ σ1 σ2 →
    ∀ {l : Nat} {R : CubPer k},
      SemTyAt S l ((A.dsubst ρ).tsubst σ1) ((A.dsubst ρ).tsubst σ2) R →
      R.rel DSub.id ((t.dsubst ρ).tsubst σ1) ((u.dsubst ρ).tsubst σ2)

/-- Semantic term typing (`t ≡ t : A`). -/
abbrev TermOk (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n) (A : Ty d n) : Prop :=
  TmEqOk S Φ Γ t t A

/-- Semantic validity of prefix `S` inside ambient signature `S_top`. -/
def SigOk (S_top S : Sig) : Prop :=
  ∀ (c : DeclId) (decl : Decl), S.lookup c = some decl →
    (∀ (ls1 ls2 : List Lvl), ls1.length = decl.levelParams → Lvl.ListEqv ls1 ls2 →
      TyEqOk S_top [] .nil (decl.ty.lsubst ls1) (decl.ty.lsubst ls2)) ∧
    ∃ body : Tm 0 0,
      (decl.kind = .defDecl body ∨ decl.kind = .opaqueDecl body) ∧
      (∀ (ls1 ls2 : List Lvl), ls1.length = decl.levelParams → Lvl.ListEqv ls1 ls2 →
        TmEqOk S_top [] .nil (body.lsubst ls1) (body.lsubst ls2) (decl.ty.lsubst ls1))

/-! ### 1A. Context, Substitution & Face Helpers -/

private theorem tsub_tail_dsubst {m k n : Nat} (τ : DSub m k) (σ : TSub k 0 (n + 1)) :
    tsubTail (TSub.dsubst τ σ) = TSub.dsubst τ (tsubTail σ) := rfl

theorem tsub_cons_tail {k n : Nat} (a : Tm k 0) (σ : TSub k 0 n) :
    tsubTail (tsubCons a σ) = σ := by
  funext x; rfl

theorem tsub_cons_zero {k n : Nat} (a : Tm k 0) (σ : TSub k 0 n) :
    (tsubCons a σ) 0 = a := rfl

private theorem tsub_dsubst_cons {m k n : Nat} (τ : DSub m k) (a : Tm k 0) (σ : TSub k 0 n) :
    TSub.dsubst τ (tsubCons a σ) = tsubCons (a.dsubst τ) (TSub.dsubst τ σ) := by
  funext x
  refine Fin.cases rfl (fun j => rfl) x

private theorem tsub_comp_cons_lift {k n : Nat} (a : Tm k 0) (σ : TSub k 0 n) :
    TSub.comp (TSub.single a) (TSub.lift σ) = tsubCons a σ := by
  funext x
  refine Fin.cases ?_ (fun j => ?_) x
  · rfl
  · simp [TSub.comp, TSub.lift, tsubCons, TSub.single, Tm.tsubst_tren]
    exact Tm.tsubst_id _

theorem ty_tsubst_cons {k n : Nat} (B : Ty k (n + 1)) (a : Tm k 0) (σ : TSub k 0 n) :
    B.tsubst (tsubCons a σ) = (B.tsubst (TSub.lift σ)).tsubst1 a := by
  rw [Ty.tsubst1, Ty.tsubst_comp, tsub_comp_cons_lift]

theorem tm_tsubst_cons {k n : Nat} (t : Tm k (n + 1)) (a : Tm k 0) (σ : TSub k 0 n) :
    t.tsubst (tsubCons a σ) = (t.tsubst (TSub.lift σ)).tsubst1 a := by
  rw [Tm.tsubst1, Tm.tsubst_comp, tsub_comp_cons_lift]

theorem ty_tsubst_cons2 {k n : Nat} (C : Ty k (n + 2)) (a b : Tm k 0) (σ : TSub k 0 n) :
    C.tsubst (tsubCons b (tsubCons a σ)) = (C.tsubst (TSub.lift2 σ)).tsubst2 a b := by
  rw [Ty.tsubst2, Ty.tsubst_comp]
  congr 1; funext x
  refine Fin.cases rfl (fun j => Fin.cases rfl (fun i => ?_) j) x
  simp only [TSub.comp, TSub.lift2, TSub.lift, tsubCons, TSub.pair2, Fin.cases_succ,
    Tm.tsubst_tren, TRen.shift]
  exact (Tm.tsubst_id (σ i)).symm

theorem tm_tsubst_cons2 {k n : Nat} (s : Tm k (n + 2)) (a b : Tm k 0) (σ : TSub k 0 n) :
    s.tsubst (tsubCons b (tsubCons a σ)) = (s.tsubst (TSub.lift2 σ)).tsubst2 a b := by
  rw [Tm.tsubst2, Tm.tsubst_comp]
  congr 1; funext x
  refine Fin.cases rfl (fun j => Fin.cases rfl (fun i => ?_) j) x
  simp only [TSub.comp, TSub.lift2, TSub.lift, tsubCons, TSub.pair2, Fin.cases_succ,
    Tm.tsubst_tren, TRen.shift]
  exact (Tm.tsubst_id (σ i)).symm

theorem ty_tsubst_cons3 {k n : Nat} (C : Ty k (n + 3)) (a b c : Tm k 0) (σ : TSub k 0 n) :
    C.tsubst (tsubCons c (tsubCons b (tsubCons a σ))) = (C.tsubst (TSub.lift3 σ)).tsubst3 a b c := by
  rw [Ty.tsubst3, Ty.tsubst_comp]
  congr 1; funext x
  refine Fin.cases rfl (fun j => Fin.cases rfl (fun l => Fin.cases rfl (fun i => ?_) l) j) x
  simp only [TSub.comp, TSub.lift3, TSub.lift2, TSub.lift, tsubCons, TSub.pair3, Fin.cases_succ,
    Tm.tsubst_tren, TRen.shift]
  exact (Tm.tsubst_id (σ i)).symm

theorem tm_tsubst_cons3 {k n : Nat} (s : Tm k (n + 3)) (a b c : Tm k 0) (σ : TSub k 0 n) :
    s.tsubst (tsubCons c (tsubCons b (tsubCons a σ))) = (s.tsubst (TSub.lift3 σ)).tsubst3 a b c := by
  rw [Tm.tsubst3, Tm.tsubst_comp]
  congr 1; funext x
  refine Fin.cases rfl (fun j => Fin.cases rfl (fun l => Fin.cases rfl (fun i => ?_) l) j) x
  simp only [TSub.comp, TSub.lift3, TSub.lift2, TSub.lift, tsubCons, TSub.pair3, Fin.cases_succ,
    Tm.tsubst_tren, TRen.shift]
  exact (Tm.tsubst_id (σ i)).symm

private theorem ty_tshift_tsubst_cons {k n : Nat} (A : Ty k n) (σ : TSub k 0 (n + 1)) :
    A.tshift.tsubst σ = A.tsubst (tsubTail σ) := by
  rw [Ty.tshift, Ty.tsubst_tren]; rfl

theorem tm_tshift_tsubst_cons {k n : Nat} (t : Tm k n) (σ : TSub k 0 (n + 1)) :
    t.tshift.tsubst σ = t.tsubst (tsubTail σ) := by
  rw [Tm.tshift, Tm.tsubst_tren]; rfl

theorem ty_dshift_dsubst_eval {k d n : Nat} (A : Ty d n) (ρ : DSub k d) (σ : TSub k 0 n) :
    ((A.dshift.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ)) = ((A.dsubst ρ).tsubst σ).dshift := by
  rw [Ty.dshift, Ty.dsubst_comp, DSub.shift_lift, ← Ty.dsubst_comp]
  exact (Ty.tsubst_dsubst_comm DSub.shift σ (A.dsubst ρ)).symm

private theorem tm_dshift_dsubst_eval {k d n : Nat} (t : Tm d n) (ρ : DSub k d) (σ : TSub k 0 n) :
    ((t.dshift.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ)) = ((t.dsubst ρ).tsubst σ).dshift := by
  rw [Tm.dshift, Tm.dsubst_comp, DSub.shift_lift, ← Tm.dsubst_comp]
  exact (Tm.tsubst_dsubst_comm DSub.shift σ (t.dsubst ρ)).symm

theorem ty_eval_dsubst1 {k d n : Nat} (A : Ty (d + 1) n) (r : Dim d)
    (ρ : DSub k d) (σ : TSub k 0 n) :
    ((A.dsubst1 r).dsubst ρ).tsubst σ =
      ((A.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ)).dsubst1 (r.subst ρ) := by
  rw [Ty.dsubst1_dsubst, Ty.dsubst1, Ty.dsubst1, Ty.tsubst_dsubst_comm]
  congr 1; funext x
  simp only [TSub.dsubst, TSub.dshift, Tm.dsubst_comp, DSub.single_shift, Tm.dsubst_id]

theorem tm_eval_dsubst1 {k d n : Nat} (t : Tm (d + 1) n) (r : Dim d)
    (ρ : DSub k d) (σ : TSub k 0 n) :
    ((t.dsubst1 r).dsubst ρ).tsubst σ =
      ((t.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ)).dsubst1 (r.subst ρ) := by
  rw [Tm.dsubst1_dsubst, Tm.dsubst1, Tm.dsubst1, Tm.tsubst_dsubst_comm]
  congr 1; funext x
  simp only [TSub.dsubst, TSub.dshift, Tm.dsubst_comp, DSub.single_shift, Tm.dsubst_id]

theorem ty_eval_tsubst1 {k d n : Nat} (C : Ty d (n + 1)) (t : Tm d n)
    (ρ : DSub k d) (σ : TSub k 0 n) :
    ((C.tsubst1 t).dsubst ρ).tsubst σ =
      ((C.dsubst ρ).tsubst (TSub.lift σ)).tsubst1 ((t.dsubst ρ).tsubst σ) := by
  rw [Ty.tsubst1_dsubst, Ty.tsubst1_tsubst]

theorem tm_eval_tsubst1 {k d n : Nat} (u : Tm d (n + 1)) (t : Tm d n)
    (ρ : DSub k d) (σ : TSub k 0 n) :
    ((u.tsubst1 t).dsubst ρ).tsubst σ =
      ((u.dsubst ρ).tsubst (TSub.lift σ)).tsubst1 ((t.dsubst ρ).tsubst σ) := by
  rw [Tm.tsubst1_dsubst, Tm.tsubst1_tsubst]

theorem ty_eval_closedShift {k d n : Nat} (A : Ty 0 0) (ρ : DSub k d) (σ : TSub k 0 n) :
    ((A.closedShift (d := d) (n := n)).dsubst ρ).tsubst σ = A.closedShift := by
  rw [Ty.closedShift_dsubst, Ty.closedShift_tsubst]

theorem tm_eval_closedShift {k d n : Nat} (t : Tm 0 0) (ρ : DSub k d) (σ : TSub k 0 n) :
    ((t.closedShift (d := d) (n := n)).dsubst ρ).tsubst σ = t.closedShift := by
  rw [Tm.closedShift_dsubst, Tm.closedShift_tsubst]

theorem ty_closedShift_dsubst0 {k : Nat} (A : Ty 0 0) :
    ((A.dsubst (DSub.closed (d := k))).tsubst TSub.id) = A.closedShift := by
  have h0 : TSub.ofRen (d := k) (TRen.closed (n := 0)) = TSub.id := funext fun x => Fin.elim0 x
  rw [Ty.tsubst_id, Ty.closedShift, ← Ty.tsubst_ofRen, h0, Ty.tsubst_id]

theorem tm_closedShift_dsubst0 {k : Nat} (t : Tm 0 0) :
    ((t.dsubst (DSub.closed (d := k))).tsubst TSub.id) = t.closedShift := by
  have h0 : TSub.ofRen (d := k) (TRen.closed (n := 0)) = TSub.id := funext fun x => Fin.elim0 x
  rw [Tm.tsubst_id, Tm.closedShift, ← Tm.tsubst_ofRen, h0, Tm.tsubst_id]

theorem dsubExt_comp_shift {k d : Nat} (ρ : DSub k d) (r : Dim k) :
    DSub.comp (dsubExt ρ r) DSub.shift = ρ := by
  rw [dsubExt, ← DSub.comp_assoc, dsub_lift_comp_shift, DSub.comp_assoc, DSub.single_shift, DSub.id_comp]

theorem dsubExt_zero {k d : Nat} (ρ : DSub k d) (r : Dim k) :
    dsubExt ρ r 0 = r := by
  simp [dsubExt, DSub.comp, DSub.lift, DSub.single]

private theorem faceSat_cons_tail {k d : Nat} {ρ : DSub k d} {φ : Cof d} {Φ : FaceCtx d}
    (h : FaceSat ρ (φ :: Φ)) : FaceSat ρ Φ :=
  fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ)

theorem faceSat_dshift_lift {k d : Nat} {ρ : DSub k d} {Φ : FaceCtx d}
    (h : FaceSat ρ Φ) : FaceSat (DSub.lift ρ) Φ.dshift :=
  faceSat_dshift h

theorem faceSat_dshift_cons_lift {k d : Nat} {ρ : DSub k d} {φ : Cof d} {Φ : FaceCtx d}
    (hΦ : FaceSat ρ Φ) (hφ : CofSat ρ φ) : FaceSat (DSub.lift ρ) (φ.dshift :: Φ.dshift) := by
  refine faceSat_cons ?_ (faceSat_dshift_lift hΦ)
  rw [Cof.dshift, cofSat_dsubst, dsub_lift_comp_shift]
  exact cofSat_mono DSub.shift ρ φ hφ

theorem ctxRel_sym {S : Sig} :
    ∀ {d n : Nat} {Γ : Ctx d n} {k : Nat} {ρ : DSub k d} {σ1 σ2 : TSub k 0 n},
      CtxRel S Γ ρ σ1 σ2 → CtxRel S Γ ρ σ2 σ1
  | _, _, .nil, _, _, _, _, _ => trivial
  | _, _, .snoc _ _, _, _, _, _, h => by
      obtain ⟨hΓ, l, R, hA, ha⟩ := h
      exact ⟨ctxRel_sym hΓ, l, R, semTyAt_sym hA, (semTyAt_valid hA).sym ha⟩

private theorem ctxRel_trans {S : Sig} :
    ∀ {d n : Nat} {Γ : Ctx d n} {k : Nat} {ρ : DSub k d} {σ1 σ2 σ3 : TSub k 0 n},
      CtxRel S Γ ρ σ1 σ2 → CtxRel S Γ ρ σ2 σ3 → CtxRel S Γ ρ σ1 σ3
  | _, _, .nil, _, _, _, _, _, _, _ => trivial
  | _, _, .snoc _ _, _, _, _, _, _, h1, h2 => by
      obtain ⟨hΓ1, l1, R1, hA1, ha1⟩ := h1
      obtain ⟨hΓ2, l2, R2, hA2, ha2⟩ := h2
      have h1' := semTyAt_mono (Nat.le_max_left l1 l2) hA1
      have h2' := semTyAt_mono (Nat.le_max_right l1 l2) hA2
      have hEq : R1 = R2 := semTyAt_unique_mid h1' h2'
      subst hEq
      exact ⟨ctxRel_trans hΓ1 hΓ2, max l1 l2, R1, semTyAt_trans h1' h2', (semTyAt_valid h1').trans ha1 ha2⟩

theorem ctxRel_refl_left {S : Sig} {d n k : Nat} {Γ : Ctx d n} {ρ : DSub k d}
    {σ1 σ2 : TSub k 0 n} (h : CtxRel S Γ ρ σ1 σ2) : CtxRel S Γ ρ σ1 σ1 :=
  ctxRel_trans h (ctxRel_sym h)

theorem ctxRel_refl_right {S : Sig} {d n k : Nat} {Γ : Ctx d n} {ρ : DSub k d}
    {σ1 σ2 : TSub k 0 n} (h : CtxRel S Γ ρ σ1 σ2) : CtxRel S Γ ρ σ2 σ2 :=
  ctxRel_trans (ctxRel_sym h) h

theorem ctxRel_res {S : Sig} :
    ∀ {d n : Nat} {Γ : Ctx d n} {m k : Nat} (τ : DSub m k) {ρ : DSub k d} {σ1 σ2 : TSub k 0 n},
      CtxRel S Γ ρ σ1 σ2 → CtxRel S Γ (DSub.comp τ ρ) (TSub.dsubst τ σ1) (TSub.dsubst τ σ2)
  | _, _, .nil, _, _, _, _, _, _, _ => trivial
  | _, _, .snoc _ _, _, _, τ, _, _, _, h => by
      obtain ⟨hΓ, l, R, hA, ha⟩ := h
      refine ⟨ctxRel_res τ hΓ, l, R.res τ, ?_, ?_⟩
      · have h0 := semTyAt_dsubst τ hA
        simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, tsub_tail_dsubst] using h0
      · simpa only [CubPer.res_rel, DSub.id_comp, DSub.comp_id, TSub.dsubst] using (semTyAt_valid hA).res τ ha

theorem ctxRel_snoc_ext {S : Sig} {d n k l : Nat} {Γ : Ctx d n} {A : Ty d n}
    {ρ : DSub k d} {σ1 σ2 : TSub k 0 n} {a1 a2 : Tm k 0} {R : CubPer k}
    (hΓ : CtxRel S Γ ρ σ1 σ2)
    (hA : SemTyAt S l ((A.dsubst ρ).tsubst σ1) ((A.dsubst ρ).tsubst σ2) R)
    (ha : R.rel DSub.id a1 a2) :
    CtxRel S (.snoc Γ A) ρ (tsubCons a1 σ1) (tsubCons a2 σ2) :=
  ⟨by simpa only [tsub_cons_tail] using hΓ, l, R, by simpa only [tsub_cons_tail] using hA, ha⟩

theorem ctxRel_lookup {S : Sig} :
    ∀ {d n : Nat} {Γ : Ctx d n} {k : Nat} {ρ : DSub k d} {σ1 σ2 : TSub k 0 n},
      CtxRel S Γ ρ σ1 σ2 → ∀ x : Fin n,
        ∃ (l : Nat) (R : CubPer k),
          SemTyAt S l (((Γ.lookup x).dsubst ρ).tsubst σ1) (((Γ.lookup x).dsubst ρ).tsubst σ2) R ∧
          R.rel DSub.id (σ1 x) (σ2 x)
  | _, _, .nil, _, _, _, _, _, x => Fin.elim0 x
  | _, _, .snoc Γ A, _, ρ, σ1, σ2, h, x => by
      obtain ⟨hΓ, l, R, hA, ha⟩ := h
      refine Fin.cases ?_ (fun j => ?_) x
      · refine ⟨l, R, ?_, ha⟩
        change SemTyAt S l ((A.tshift.dsubst ρ).tsubst σ1) ((A.tshift.dsubst ρ).tsubst σ2) R
        rw [Ty.tshift, Ty.dsubst_tren_comm, ← Ty.tshift, ty_tshift_tsubst_cons, ty_tshift_tsubst_cons]
        exact hA
      · obtain ⟨l', R', hA', hj⟩ := ctxRel_lookup hΓ j
        refine ⟨l', R', ?_, hj⟩
        change SemTyAt S l' (((Γ.lookup j).tshift.dsubst ρ).tsubst σ1)
          (((Γ.lookup j).tshift.dsubst ρ).tsubst σ2) R'
        rw [Ty.tshift, Ty.dsubst_tren_comm, ← Ty.tshift, ty_tshift_tsubst_cons, ty_tshift_tsubst_cons]
        exact hA'

theorem ctxRel_dshift_iff {S : Sig} :
    ∀ {d n : Nat} {Γ : Ctx d n} {k : Nat} {ρ : DSub k (d + 1)} {σ1 σ2 : TSub k 0 n},
      CtxRel S Γ.dshift ρ σ1 σ2 ↔ CtxRel S Γ (DSub.comp ρ DSub.shift) σ1 σ2
  | _, _, .nil, _, _, _, _ => Iff.rfl
  | _, _, .snoc Γ A, _, ρ, σ1, σ2 => by
      simp only [Ctx.dshift, Ctx.dsubst, CtxRel, Ty.dsubst_comp]
      exact and_congr (ctxRel_dshift_iff (Γ := Γ)) Iff.rfl

theorem ctxRel_dshift_lift {S : Sig} {d n k : Nat} {Γ : Ctx d n} {ρ : DSub k d}
    {σ1 σ2 : TSub k 0 n} (h : CtxRel S Γ ρ σ1 σ2) :
    CtxRel S Γ.dshift (DSub.lift ρ) (TSub.dshift σ1) (TSub.dshift σ2) := by
  rw [ctxRel_dshift_iff, dsub_lift_comp_shift]
  exact ctxRel_res DSub.shift h

theorem tyEqOk_refl_left {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B : Ty d n} (h : TyEqOk S Φ Γ A B) : TyOk S Φ Γ A := by
  obtain ⟨l, h⟩ := h
  refine ⟨l, fun hΦ hΓ => ?_⟩
  obtain ⟨R, h12⟩ := h hΦ hΓ
  obtain ⟨R2, h22⟩ := h hΦ (ctxRel_refl_right hΓ)
  have hEq : R = R2 := semTyAt_unique_right h12 h22
  subst hEq
  exact ⟨R, semTyAt_trans h12 (semTyAt_sym h22)⟩

theorem tyEqOk_refl_right {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B : Ty d n} (h : TyEqOk S Φ Γ A B) : TyOk S Φ Γ B := by
  obtain ⟨l, h⟩ := h
  refine ⟨l, fun hΦ hΓ => ?_⟩
  obtain ⟨R, h12⟩ := h hΦ hΓ
  obtain ⟨R1, h11⟩ := h hΦ (ctxRel_refl_left hΓ)
  have hEq : R1 = R := semTyAt_unique_left h11 h12
  subst hEq
  exact ⟨R1, semTyAt_trans (semTyAt_sym h11) h12⟩

theorem tyEqOk_sym {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B : Ty d n} (h : TyEqOk S Φ Γ A B) : TyEqOk S Φ Γ B A := by
  obtain ⟨l, h⟩ := h
  refine ⟨l, fun hΦ hΓ => ?_⟩
  obtain ⟨R, hBA⟩ := h hΦ (ctxRel_sym hΓ)
  exact ⟨R, semTyAt_sym hBA⟩

theorem tyEqOk_trans {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B C : Ty d n} (h1 : TyEqOk S Φ Γ A B) (h2 : TyEqOk S Φ Γ B C) :
    TyEqOk S Φ Γ A C := by
  obtain ⟨l1, h1⟩ := h1
  obtain ⟨l2, h2⟩ := h2
  refine ⟨max l1 l2, fun hΦ hΓ => ?_⟩
  obtain ⟨R1, hAB⟩ := h1 hΦ hΓ
  obtain ⟨R2, hBC⟩ := h2 hΦ (ctxRel_refl_right hΓ)
  have h1' := semTyAt_mono (Nat.le_max_left l1 l2) hAB
  have h2' := semTyAt_mono (Nat.le_max_right l1 l2) hBC
  have hEq : R1 = R2 := semTyAt_unique_mid h1' h2'
  subst hEq
  exact ⟨R1, semTyAt_trans h1' h2'⟩

theorem tmEqOk_refl_left {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t u : Tm d n} {A : Ty d n} (h : TmEqOk S Φ Γ t u A) : TermOk S Φ Γ t A := by
  intro k ρ σ1 σ2 hΦ hΓ l R hA
  have hRv := semTyAt_valid hA
  have h12 := h hΦ hΓ hA
  have h22 := h hΦ (ctxRel_refl_right hΓ) (semTyAt_refl_right hA)
  exact hRv.trans h12 (hRv.sym h22)

theorem tmEqOk_refl_right {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t u : Tm d n} {A : Ty d n} (h : TmEqOk S Φ Γ t u A) : TermOk S Φ Γ u A := by
  intro k ρ σ1 σ2 hΦ hΓ l R hA
  have hRv := semTyAt_valid hA
  have h11 := h hΦ (ctxRel_refl_left hΓ) (semTyAt_refl_left hA)
  have h12 := h hΦ hΓ hA
  exact hRv.trans (hRv.sym h11) h12

theorem tmEqOk_sym {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t u : Tm d n} {A : Ty d n} (h : TmEqOk S Φ Γ t u A) : TmEqOk S Φ Γ u t A := by
  intro k ρ σ1 σ2 hΦ hΓ l R hA
  exact (semTyAt_valid hA).sym (h hΦ (ctxRel_sym hΓ) (semTyAt_sym hA))

theorem tmEqOk_trans {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t u w : Tm d n} {A : Ty d n}
    (h1 : TmEqOk S Φ Γ t u A) (h2 : TmEqOk S Φ Γ u w A) : TmEqOk S Φ Γ t w A := by
  intro k ρ σ1 σ2 hΦ hΓ l R hA
  exact (semTyAt_valid hA).trans (h1 hΦ hΓ hA) (h2 hΦ (ctxRel_refl_right hΓ) (semTyAt_refl_right hA))

theorem tmEqOk_conv {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t u : Tm d n} {A B : Ty d n}
    (ht : TmEqOk S Φ Γ t u A) (hAB : TyEqOk S Φ Γ A B) : TmEqOk S Φ Γ t u B := by
  obtain ⟨lAB, hAB⟩ := hAB
  intro k ρ σ1 σ2 hΦ hΓ lB RB hB
  obtain ⟨R12, hAB12⟩ := hAB hΦ hΓ
  obtain ⟨R11, hAB11⟩ := hAB hΦ (ctxRel_refl_left hΓ)
  obtain ⟨R22, hAB22⟩ := hAB hΦ (ctxRel_refl_right hΓ)
  let l := max lB lAB
  have hB' := semTyAt_mono (Nat.le_max_left lB lAB) hB
  have h12' := semTyAt_mono (Nat.le_max_right lB lAB) hAB12
  have h11' := semTyAt_mono (Nat.le_max_right lB lAB) hAB11
  have h22' := semTyAt_mono (Nat.le_max_right lB lAB) hAB22
  have hEq12 : R12 = RB := semTyAt_unique_right h12' hB'
  have hEq11 : R11 = RB := semTyAt_unique_mid h11' hB'
  have hEq22 : R22 = RB := semTyAt_unique_right h22' hB'
  subst hEq12; subst hEq11; subst hEq22
  exact ht hΦ hΓ (semTyAt_trans h11' (semTyAt_trans hB' (semTyAt_sym h22')))

/-- Constructive `FamPer` for a 1-free-variable type `B` at level `l` via `ElPer`. -/
def elFamPer (S : Sig) (l : Nat) {k : Nat} (B : Ty k 1) : FamPer k where
  rel {_} ψ a u1 u2 := (ElPer S l ((B.dsubst ψ).tsubst1 a)).rel DSub.id u1 u2

theorem elFamPer_at_eq {S : Sig} {l k m : Nat} {B1 : Ty k 1} {B2 : Ty m 0}
    {ψ : DSub m k} {a : Tm m 0} {R : CubPer m}
    (h : SemTyAt S l ((B1.dsubst ψ).tsubst1 a) B2 R) :
    (elFamPer S l B1).at ψ a = R := by
  have h1 := semTyAt_refl_left h
  ext p τ u1 u2
  simp only [FamPer.at_rel, elFamPer]
  have hD := semTyAt_dsubst τ h1
  rw [Ty.tsubst1_dsubst, Ty.dsubst_comp] at hD
  rw [elPer_eq hD, CubPer.res_rel_id]

theorem semTyAt_step_left {S : Sig} {l d : Nat} {T1 T1' T2 : Ty d 0} {R : CubPer d}
    (h : SemTyAt S l T1' T2 R)
    (hs : ∀ {k : Nat} (ψ : DSub k d), TyStep S (T1.dsubst ψ) (T1'.dsubst ψ)) :
    SemTyAt S l T1 T2 R :=
  semTyAt_coh_exp h fun ψ =>
    ⟨T1'.dsubst ψ, T2.dsubst ψ, R.res ψ, R.res ψ, TySteps.head (hs ψ) .refl, .refl,
      semTyAt_dsubst ψ (semTyAt_refl_left h), semTyAt_dsubst ψ (semTyAt_refl_right h)⟩

private theorem tyOk_tshift {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n}
    (hB : TyOk S Φ Γ B) : TyOk S Φ (.snoc Γ A) B.tshift := by
  obtain ⟨l, hB⟩ := hB
  refine ⟨l, fun hΦ hΓ => ?_⟩
  obtain ⟨R, hR⟩ := hB hΦ hΓ.1
  refine ⟨R, ?_⟩
  simp only [Ty.tshift, Ty.dsubst_tren_comm]
  rw [← Ty.tshift, ty_tshift_tsubst_cons, ty_tshift_tsubst_cons]
  exact hR

theorem ctxOk_lookup {S : Sig} :
    ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n},
      CtxOk S Φ Γ → ∀ x : Fin n, TyOk S Φ Γ (Γ.lookup x)
  | _, _, _, .nil, _, x => Fin.elim0 x
  | _, _, _, .snoc _ _, h, x =>
      Fin.cases (tyOk_tshift h.2) (fun j => tyOk_tshift (ctxOk_lookup h.1 j)) x

theorem tyOk_closedShift {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty 0 0} (hA : TyOk S [] .nil A) : TyOk S Φ Γ (A.closedShift (d := d) (n := n)) := by
  obtain ⟨l, hA⟩ := hA
  refine ⟨l, fun {k} _ _ _ _ _ => ?_⟩
  obtain ⟨R, hR⟩ := hA (k := k) (ρ := DSub.closed) (σ1 := TSub.id) (σ2 := TSub.id) (faceSat_nil _) trivial
  rw [ty_closedShift_dsubst0] at hR
  rw [ty_eval_closedShift, ty_eval_closedShift]
  exact ⟨R, hR⟩

theorem tyOk_dsubst1 {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} (r : Dim d) (hA : TyOk S Φ.dshift Γ.dshift A) :
    TyOk S Φ Γ (A.dsubst1 r) := by
  obtain ⟨l, hA⟩ := hA
  refine ⟨l, fun {k ρ σ1 σ2} hΦ hΓ => ?_⟩
  obtain ⟨R, hR⟩ := hA (faceSat_dshift_lift hΦ) (ctxRel_dshift_lift hΓ)
  have hD := semTyAt_dsubst (DSub.single (r.subst ρ)) hR
  rw [← Ty.dsubst1, ← Ty.dsubst1, ← ty_eval_dsubst1, ← ty_eval_dsubst1] at hD
  exact ⟨R.res _, hD⟩

theorem tyOk_tsubst1 {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {C : Ty d (n + 1)} {t : Tm d n}
    (hA : TyOk S Φ Γ A) (hC : TyOk S Φ (.snoc Γ A) C) (ht : TermOk S Φ Γ t A) :
    TyOk S Φ Γ (C.tsubst1 t) := by
  obtain ⟨lA, hA⟩ := hA
  obtain ⟨lC, hC⟩ := hC
  refine ⟨lC, fun {k ρ σ1 σ2} hΦ hΓ => ?_⟩
  obtain ⟨RA, hRA⟩ := hA hΦ hΓ
  have ht' := ht hΦ hΓ hRA
  obtain ⟨RC, hRC⟩ := hC hΦ (ctxRel_snoc_ext hΓ hRA ht')
  rw [ty_tsubst_cons, ty_tsubst_cons, ← ty_eval_tsubst1, ← ty_eval_tsubst1] at hRC
  exact ⟨RC, hRC⟩

theorem tyOk_weaken_face {S : Sig} {d n : Nat} {Φ : FaceCtx d} {φ : Cof d} {Γ : Ctx d n}
    {A : Ty d n} (hA : TyOk S Φ Γ A) : TyOk S (φ :: Φ) Γ A := by
  obtain ⟨l, hA⟩ := hA
  exact ⟨l, fun hΦ hΓ => hA (faceSat_cons_tail hΦ) hΓ⟩

/-! ## 2. Type Formation, Type Equality & Structural Injectivity Helpers -/

theorem tyOk_empty {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} :
    TyOk S Φ Γ .empty := ⟨0, fun _ _ => ⟨EmptyPer, semTyAt_empty⟩⟩

theorem tyOk_unit {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} :
    TyOk S Φ Γ .unit := ⟨0, fun _ _ => ⟨UnitPer S, semTyAt_unit⟩⟩

theorem tyOk_bool {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} :
    TyOk S Φ Γ .bool := ⟨0, fun _ _ => ⟨BoolPer S, semTyAt_bool⟩⟩

theorem tyOk_nat {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} :
    TyOk S Φ Γ .nat := ⟨0, fun _ _ => ⟨NatPer S, semTyAt_nat⟩⟩

theorem tyOk_s1 {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} :
    TyOk S Φ Γ .s1 := ⟨0, fun _ _ => ⟨S1Per S, semTyAt_s1⟩⟩

theorem tyOk_u {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Lvl) :
    TyOk S Φ Γ (.u l) := ⟨l.eval0 + 1, fun _ _ => ⟨UnivPer S l.eval0, semTyAt_u (Nat.lt_succ_self l.eval0)⟩⟩

theorem tyEqOk_u_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l1 l2 : Lvl}
    (hl : Lvl.Eqv l1 l2) : TyEqOk S Φ Γ (.u l1) (.u l2) :=
  ⟨l1.eval0 + 1, fun _ _ => ⟨UnivPer S l1.eval0, semTyAt_u_eq (hl (fun _ => 0)) (Nat.lt_succ_self _)⟩⟩

theorem tyEqOk_sum {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A A' B B' : Ty d n} (hA : TyEqOk S Φ Γ A A') (hB : TyEqOk S Φ Γ B B') :
    TyEqOk S Φ Γ (.sum A B) (.sum A' B') := by
  obtain ⟨lA, hA⟩ := hA
  obtain ⟨lB, hB⟩ := hB
  refine ⟨max lA lB, fun hΦ hΓ => ?_⟩
  obtain ⟨RA, hRA⟩ := hA hΦ hΓ
  obtain ⟨RB, hRB⟩ := hB hΦ hΓ
  exact ⟨SumPer S RA RB, semTyAt_sum (semTyAt_mono (Nat.le_max_left lA lB) hRA)
    (semTyAt_mono (Nat.le_max_right lA lB) hRB)⟩

theorem tyEqOk_list {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A A' : Ty d n} (hA : TyEqOk S Φ Γ A A') :
    TyEqOk S Φ Γ (.list A) (.list A') := by
  obtain ⟨lA, hA⟩ := hA
  refine ⟨lA, fun hΦ hΓ => ?_⟩
  obtain ⟨RA, hRA⟩ := hA hΦ hΓ
  exact ⟨ListPer S RA, semTyAt_list hRA⟩

theorem tyEqOk_pi {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A A' : Ty d n} {B B' : Ty d (n + 1)}
    (hA : TyEqOk S Φ Γ A A') (hB : TyEqOk S Φ (.snoc Γ A) B B') :
    TyEqOk S Φ Γ (.pi A B) (.pi A' B') := by
  have hAA := tyEqOk_refl_left hA
  obtain ⟨lA, hA⟩ := hA
  obtain ⟨lAA, hAA⟩ := hAA
  obtain ⟨lB, hB⟩ := hB
  let l := max (max lA lAA) lB
  refine ⟨l, fun {k ρ σ1 σ2} hΦ hΓ => ?_⟩
  obtain ⟨RA, hRA⟩ := hA hΦ hΓ
  obtain ⟨RAA, hRAA⟩ := hAA hΦ hΓ
  have hRA' := semTyAt_mono (Nat.le_trans (Nat.le_max_left lA lAA) (Nat.le_max_left _ lB)) hRA
  have hRAA' := semTyAt_mono (Nat.le_trans (Nat.le_max_right lA lAA) (Nat.le_max_left _ lB)) hRAA
  have hEq : RA = RAA := semTyAt_unique_left hRA' hRAA'
  subst hEq
  let RB : FamPer k := elFamPer S l ((B.dsubst ρ).tsubst (TSub.lift σ1))
  refine ⟨PiPer RA RB, semTyAt_pi hRA' fun {m} ψ {a1 a2} ha => ?_⟩
  have hΓψ := ctxRel_res ψ hΓ
  have hAψ : SemTyAt S l ((A.dsubst (DSub.comp ψ ρ)).tsubst (TSub.dsubst ψ σ1))
      ((A.dsubst (DSub.comp ψ ρ)).tsubst (TSub.dsubst ψ σ2)) (RA.res ψ) := by
    have h0 := semTyAt_dsubst ψ hRAA'
    simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] using h0
  obtain ⟨R, hR⟩ := hB (faceSat_mono ψ hΦ) (ctxRel_snoc_ext hΓψ hAψ (by rwa [CubPer.res_rel_id]))
  have hR' := semTyAt_mono (l2 := l) (by omega) hR
  have hL : (B.dsubst (DSub.comp ψ ρ)).tsubst (tsubCons a1 (TSub.dsubst ψ σ1)) =
      ((((B.dsubst ρ).tsubst (TSub.lift σ1)).dsubst ψ).tsubst1 a1) := by
    rw [ty_tsubst_cons, Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift]
  have hRhs : (B'.dsubst (DSub.comp ψ ρ)).tsubst (tsubCons a2 (TSub.dsubst ψ σ2)) =
      ((((B'.dsubst ρ).tsubst (TSub.lift σ2)).dsubst ψ).tsubst1 a2) := by
    rw [ty_tsubst_cons, Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift]
  rw [hL, hRhs] at hR'
  rwa [elFamPer_at_eq hR']

theorem tyEqOk_sigma {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A A' : Ty d n} {B B' : Ty d (n + 1)}
    (hA : TyEqOk S Φ Γ A A') (hB : TyEqOk S Φ (.snoc Γ A) B B') :
    TyEqOk S Φ Γ (.sigma A B) (.sigma A' B') := by
  have hAA := tyEqOk_refl_left hA
  obtain ⟨lA, hA⟩ := hA
  obtain ⟨lAA, hAA⟩ := hAA
  obtain ⟨lB, hB⟩ := hB
  let l := max (max lA lAA) lB
  refine ⟨l, fun {k ρ σ1 σ2} hΦ hΓ => ?_⟩
  obtain ⟨RA, hRA⟩ := hA hΦ hΓ
  obtain ⟨RAA, hRAA⟩ := hAA hΦ hΓ
  have hRA' := semTyAt_mono (Nat.le_trans (Nat.le_max_left lA lAA) (Nat.le_max_left _ lB)) hRA
  have hRAA' := semTyAt_mono (Nat.le_trans (Nat.le_max_right lA lAA) (Nat.le_max_left _ lB)) hRAA
  have hEq : RA = RAA := semTyAt_unique_left hRA' hRAA'
  subst hEq
  let RB : FamPer k := elFamPer S l ((B.dsubst ρ).tsubst (TSub.lift σ1))
  refine ⟨SigmaPer RA RB, semTyAt_sigma hRA' fun {m} ψ {a1 a2} ha => ?_⟩
  have hΓψ := ctxRel_res ψ hΓ
  have hAψ : SemTyAt S l ((A.dsubst (DSub.comp ψ ρ)).tsubst (TSub.dsubst ψ σ1))
      ((A.dsubst (DSub.comp ψ ρ)).tsubst (TSub.dsubst ψ σ2)) (RA.res ψ) := by
    have h0 := semTyAt_dsubst ψ hRAA'
    simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] using h0
  obtain ⟨R, hR⟩ := hB (faceSat_mono ψ hΦ) (ctxRel_snoc_ext hΓψ hAψ (by rwa [CubPer.res_rel_id]))
  have hR' := semTyAt_mono (l2 := l) (by omega) hR
  have hL : (B.dsubst (DSub.comp ψ ρ)).tsubst (tsubCons a1 (TSub.dsubst ψ σ1)) =
      ((((B.dsubst ρ).tsubst (TSub.lift σ1)).dsubst ψ).tsubst1 a1) := by
    rw [ty_tsubst_cons, Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift]
  have hRhs : (B'.dsubst (DSub.comp ψ ρ)).tsubst (tsubCons a2 (TSub.dsubst ψ σ2)) =
      ((((B'.dsubst ρ).tsubst (TSub.lift σ2)).dsubst ψ).tsubst1 a2) := by
    rw [ty_tsubst_cons, Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift]
  rw [hL, hRhs] at hR'
  rwa [elFamPer_at_eq hR']

theorem tyEqOk_pathP {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A A' : Ty (d + 1) n} {a0 a0' a1 a1' : Tm d n}
    (hA : TyEqOk S Φ.dshift Γ.dshift A A')
    (ha0 : TmEqOk S Φ Γ a0 a0' (A.dsubst1 .zero))
    (ha1 : TmEqOk S Φ Γ a1 a1' (A.dsubst1 .one)) :
    TyEqOk S Φ Γ (.pathP A a0 a1) (.pathP A' a0' a1') := by
  have hAA := tyEqOk_refl_left hA
  obtain ⟨lA, hA⟩ := hA
  obtain ⟨lAA, hAA⟩ := hAA
  let l := max lA lAA
  refine ⟨l, fun {k ρ σ1 σ2} hΦ hΓ => ?_⟩
  obtain ⟨RA, hRA⟩ := hA (faceSat_dshift_lift hΦ) (ctxRel_dshift_lift hΓ)
  obtain ⟨RAA, hRAA⟩ := hAA (faceSat_dshift_lift hΦ) (ctxRel_dshift_lift hΓ)
  have hRA' := semTyAt_mono (Nat.le_max_left lA lAA) hRA
  have hRAA' := semTyAt_mono (Nat.le_max_right lA lAA) hRAA
  have hEq : RA = RAA := semTyAt_unique_left hRA' hRAA'
  subst hEq
  have h0Ty : SemTyAt S l (((A.dsubst1 .zero).dsubst ρ).tsubst σ1)
      (((A.dsubst1 .zero).dsubst ρ).tsubst σ2) (RA.res (DSub.single .zero)) := by
    have h0 := semTyAt_dsubst (DSub.single .zero) hRAA'
    rw [ty_eval_dsubst1, ty_eval_dsubst1]
    exact h0
  have h1Ty : SemTyAt S l (((A.dsubst1 .one).dsubst ρ).tsubst σ1)
      (((A.dsubst1 .one).dsubst ρ).tsubst σ2) (RA.res (DSub.single .one)) := by
    have h0 := semTyAt_dsubst (DSub.single .one) hRAA'
    rw [ty_eval_dsubst1, ty_eval_dsubst1]
    exact h0
  have h0 := ha0 hΦ hΓ h0Ty
  have h1 := ha1 hΦ hΓ h1Ty
  rw [CubPer.res_rel_id] at h0 h1
  refine ⟨PathPPer RA ((a0.dsubst ρ).tsubst σ1) ((a1.dsubst ρ).tsubst σ1), ?_⟩
  simp only [Ty.dsubst, Ty.tsubst]
  exact semTyAt_pathP hRA' h0 h1

theorem tyEqOk_el {S : Sig} {d n : Nat} {l : Lvl} {Φ : FaceCtx d} {Γ : Ctx d n}
    {a a' : Tm d n} (ha : TmEqOk S Φ Γ a a' (.u l)) :
    TyEqOk S Φ Γ (.el a) (.el a') := by
  refine ⟨l.eval0, fun hΦ hΓ => ?_⟩
  exact ha hΦ hΓ (semTyAt_u (l := l.eval0 + 1) (Nat.lt_succ_self l.eval0))

theorem tyEqOk_glue {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {φ1 φ2 : Cof d} {T1 T2 B1 B2 : Ty d n} {e1 e2 : Tm d n}
    (hφ : CofEq Φ φ1 φ2)
    (hT : TyEqOk S (φ1 :: Φ) Γ T1 T2)
    (hB : TyEqOk S Φ Γ B1 B2)
    (he : TmEqOk S (φ1 :: Φ) Γ e1 e2 (equivTy T1 B1)) :
    TyEqOk S Φ Γ (.glue φ1 T1 e1 B1) (.glue φ2 T2 e2 B2) := by
  have hTT := tyEqOk_refl_left hT
  have hBB := tyEqOk_refl_left hB
  obtain ⟨lT, hT⟩ := hT
  obtain ⟨lTT, hTT⟩ := hTT
  obtain ⟨lB, hB⟩ := hB
  obtain ⟨lBB, hBB⟩ := hBB
  let l := max (max lT lTT) (max lB lBB)
  refine ⟨l, fun {k ρ σ1 σ2} hΦ hΓ => ?_⟩
  obtain ⟨RB, hRB⟩ := hB hΦ hΓ
  obtain ⟨RBB, hRBB⟩ := hBB hΦ hΓ
  have hRB' := semTyAt_mono (l2 := l) (by omega) hRB
  have hRBB' := semTyAt_mono (l2 := l) (by omega) hRBB
  have hEqB : RB = RBB := semTyAt_unique_left hRB' hRBB'
  subst hEqB
  let RT : CubPer k := SplitTyPer S l ((T1.dsubst ρ).tsubst σ1)
  have hφ' : ∀ {m : Nat} (ψ : DSub m k), CofSat ψ (φ1.dsubst ρ) ↔ CofSat ψ (φ2.dsubst ρ) := fun ψ => by
    rw [cofSat_dsubst, cofSat_dsubst]
    exact cofEq_models hφ (DSub.comp ψ ρ) (faceSat_mono ψ hΦ)
  have hG : ∀ {m : Nat} (ψ : DSub m k), CofSat ψ (φ1.dsubst ρ) →
      SemTyAt S l (((T1.dsubst ρ).tsubst σ1).dsubst ψ) (((T2.dsubst ρ).tsubst σ2).dsubst ψ) (RT.res ψ) := by
    intro m ψ hψ
    rw [cofSat_dsubst] at hψ
    have hΦψ := faceSat_cons hψ (faceSat_mono ψ hΦ)
    obtain ⟨R, hR⟩ := hT hΦψ (ctxRel_res ψ hΓ)
    have hR' := semTyAt_mono (l2 := l) (by omega) hR
    rw [← Ty.dsubst_comp, ← Ty.dsubst_comp, ← Ty.tsubst_dsubst_comm, ← Ty.tsubst_dsubst_comm] at hR'
    rwa [splitTyPer_res_eq hR']
  have he' : ∀ {m : Nat} (ψ : DSub m k), CofSat ψ (φ1.dsubst ρ) →
      (EquivPer (RT.res ψ) (RB.res ψ)).rel DSub.id
        (((e1.dsubst ρ).tsubst σ1).dsubst ψ) (((e2.dsubst ρ).tsubst σ2).dsubst ψ) := by
    intro m ψ hψ
    rw [cofSat_dsubst] at hψ
    have hΦψ := faceSat_cons hψ (faceSat_mono ψ hΦ)
    have hΓψ := ctxRel_res ψ hΓ
    obtain ⟨R1, hT1⟩ := hTT hΦψ hΓψ
    have hT1' := semTyAt_mono (l2 := l) (by omega) hT1
    rw [← Ty.dsubst_comp, ← Ty.tsubst_dsubst_comm, ← Ty.tsubst_dsubst_comm] at hT1'
    have hEqT : RT.res ψ = R1 := splitTyPer_res_eq hT1'
    rw [← hEqT] at hT1'
    have hBψ := semTyAt_dsubst ψ hRBB'
    have hEqvTy := semTyAt_equivTy hT1' hBψ
    have h0 := he hΦψ hΓψ (by
      rw [equivTy_dsubst, equivTy_tsubst, equivTy_tsubst]
      simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] using hEqvTy)
    simpa only [Tm.tsubst_dsubst_comm, Tm.dsubst_comp] using h0
  refine ⟨GluePer (φ1.dsubst ρ) ((e1.dsubst ρ).tsubst σ1) RT RB, ?_⟩
  simp only [Ty.dsubst, Ty.tsubst]
  exact semTyAt_glue hφ' hG hRB' he'

theorem tyEqOk_glue_face {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {φ : Cof d} {T B : Ty d n} {e : Tm d n}
    (hφ : CofEntails Φ φ) (hT : TyOk S (φ :: Φ) Γ T) :
    TyEqOk S Φ Γ (.glue φ T e B) T := by
  obtain ⟨l, hT⟩ := hT
  refine ⟨l, fun {k ρ σ1 σ2} hΦ hΓ => ?_⟩
  have hφρ : CofSat ρ φ := cofEntails_models hφ ρ hΦ
  obtain ⟨RT, hRT⟩ := hT (faceSat_cons hφρ hΦ) hΓ
  have hφId : CofSat DSub.id (φ.dsubst ρ) :=
    (cofSat_dsubst DSub.id ρ φ).mpr (by simpa only [DSub.id_comp] using hφρ)
  have hFace := semTyAt_glue_face (B := (B.dsubst ρ).tsubst σ1) (e := (e.dsubst ρ).tsubst σ1)
    hφId (semTyAt_refl_left hRT)
  refine ⟨RT, ?_⟩
  simp only [Ty.dsubst, Ty.tsubst]
  exact semTyAt_trans hFace hRT

theorem tyEqOk_absurd {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B : Ty d n} (hbot : CofEntails Φ .cbot) : TyEqOk S Φ Γ A B :=
  ⟨0, fun {k ρ _ _} hΦ _ => False.elim (by simpa [CofSat] using cofEntails_models hbot ρ hΦ)⟩

theorem tyEqOk_split {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {φ ψ : Cof d} {A B : Ty d n}
    (hcov : CofEntails Φ (.cor φ ψ))
    (h1 : TyEqOk S (φ :: Φ) Γ A B) (h2 : TyEqOk S (ψ :: Φ) Γ A B) :
    TyEqOk S Φ Γ A B := by
  obtain ⟨l1, h1⟩ := h1
  obtain ⟨l2, h2⟩ := h2
  refine ⟨max l1 l2, fun hΦ hΓ => ?_⟩
  rcases cofEntails_models hcov _ hΦ with hφ | hψ
  · obtain ⟨R, hR⟩ := h1 (faceSat_cons hφ hΦ) hΓ
    exact ⟨R, semTyAt_mono (Nat.le_max_left l1 l2) hR⟩
  · obtain ⟨R, hR⟩ := h2 (faceSat_cons hψ hΦ) hΓ
    exact ⟨R, semTyAt_mono (Nat.le_max_right l1 l2) hR⟩

theorem tyEqOk_sum_inj_l {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A1 B1 A2 B2 : Ty d n} (h : TyEqOk S Φ Γ (.sum A1 B1) (.sum A2 B2)) :
    TyEqOk S Φ Γ A1 A2 := by
  obtain ⟨l, h⟩ := h
  refine ⟨l, fun hΦ hΓ => ?_⟩
  obtain ⟨R, hR⟩ := h hΦ hΓ
  obtain ⟨RA, _, hA, _, _⟩ := semTyAt_sum_inj hR
  exact ⟨RA, hA⟩

theorem tyEqOk_sum_inj_r {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A1 B1 A2 B2 : Ty d n} (h : TyEqOk S Φ Γ (.sum A1 B1) (.sum A2 B2)) :
    TyEqOk S Φ Γ B1 B2 := by
  obtain ⟨l, h⟩ := h
  refine ⟨l, fun hΦ hΓ => ?_⟩
  obtain ⟨R, hR⟩ := h hΦ hΓ
  obtain ⟨_, RB, _, hB, _⟩ := semTyAt_sum_inj hR
  exact ⟨RB, hB⟩

theorem tyEqOk_list_inj {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A1 A2 : Ty d n} (h : TyEqOk S Φ Γ (.list A1) (.list A2)) :
    TyEqOk S Φ Γ A1 A2 := by
  obtain ⟨l, h⟩ := h
  refine ⟨l, fun hΦ hΓ => ?_⟩
  obtain ⟨R, hR⟩ := h hΦ hΓ
  obtain ⟨RA, hA, _⟩ := semTyAt_list_inj hR
  exact ⟨RA, hA⟩

theorem tyEqOk_pi_inj_dom {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A1 A2 : Ty d n} {B1 B2 : Ty d (n + 1)} (h : TyEqOk S Φ Γ (.pi A1 B1) (.pi A2 B2)) :
    TyEqOk S Φ Γ A1 A2 := by
  obtain ⟨l, h⟩ := h
  refine ⟨l, fun hΦ hΓ => ?_⟩
  obtain ⟨R, hR⟩ := h hΦ hΓ
  obtain ⟨RA, _, hA, _, _⟩ := semTyAt_pi_inj hR
  exact ⟨RA, hA⟩

theorem tyEqOk_pi_inj_cod {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A1 A2 : Ty d n} {B1 B2 : Ty d (n + 1)} {a : Tm d n}
    (h : TyEqOk S Φ Γ (.pi A1 B1) (.pi A2 B2)) (ha : TermOk S Φ Γ a A1) :
    TyEqOk S Φ Γ (B1.tsubst1 a) (B2.tsubst1 a) := by
  obtain ⟨l, h⟩ := h
  refine ⟨l, fun hΦ hΓ => ?_⟩
  obtain ⟨R, hR⟩ := h hΦ hΓ
  obtain ⟨RA, RB, hA12, hB, _⟩ := semTyAt_pi_inj hR
  obtain ⟨R2, hR2⟩ := h hΦ (ctxRel_refl_right hΓ)
  obtain ⟨RA2, _, hA22, _, _⟩ := semTyAt_pi_inj hR2
  have hEq : RA = RA2 := semTyAt_unique_right hA12 hA22
  subst hEq
  have ha' := ha hΦ hΓ (semTyAt_trans hA12 (semTyAt_sym hA22))
  have hCod := hB DSub.id ha'
  rw [Ty.dsubst_id, Ty.dsubst_id, ← ty_eval_tsubst1, ← ty_eval_tsubst1] at hCod
  exact ⟨RB.at DSub.id _, hCod⟩

theorem tyEqOk_sigma_inj_dom {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A1 A2 : Ty d n} {B1 B2 : Ty d (n + 1)} (h : TyEqOk S Φ Γ (.sigma A1 B1) (.sigma A2 B2)) :
    TyEqOk S Φ Γ A1 A2 := by
  obtain ⟨l, h⟩ := h
  refine ⟨l, fun hΦ hΓ => ?_⟩
  obtain ⟨R, hR⟩ := h hΦ hΓ
  obtain ⟨RA, _, hA, _, _⟩ := semTyAt_sigma_inj hR
  exact ⟨RA, hA⟩

theorem tyEqOk_sigma_inj_cod {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A1 A2 : Ty d n} {B1 B2 : Ty d (n + 1)} {a : Tm d n}
    (h : TyEqOk S Φ Γ (.sigma A1 B1) (.sigma A2 B2)) (ha : TermOk S Φ Γ a A1) :
    TyEqOk S Φ Γ (B1.tsubst1 a) (B2.tsubst1 a) := by
  obtain ⟨l, h⟩ := h
  refine ⟨l, fun hΦ hΓ => ?_⟩
  obtain ⟨R, hR⟩ := h hΦ hΓ
  obtain ⟨RA, RB, hA12, hB, _⟩ := semTyAt_sigma_inj hR
  obtain ⟨R2, hR2⟩ := h hΦ (ctxRel_refl_right hΓ)
  obtain ⟨RA2, _, hA22, _, _⟩ := semTyAt_sigma_inj hR2
  have hEq : RA = RA2 := semTyAt_unique_right hA12 hA22
  subst hEq
  have ha' := ha hΦ hΓ (semTyAt_trans hA12 (semTyAt_sym hA22))
  have hCod := hB DSub.id ha'
  rw [Ty.dsubst_id, Ty.dsubst_id, ← ty_eval_tsubst1, ← ty_eval_tsubst1] at hCod
  exact ⟨RB.at DSub.id _, hCod⟩

theorem tyEqOk_pathP_inj_ty {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A1 A2 : Ty (d + 1) n} {a0 a1 b0 b1 : Tm d n} (r : Dim d)
    (h : TyEqOk S Φ Γ (.pathP A1 a0 a1) (.pathP A2 b0 b1)) :
    TyEqOk S Φ Γ (A1.dsubst1 r) (A2.dsubst1 r) := by
  obtain ⟨l, h⟩ := h
  refine ⟨l, fun {k ρ σ1 σ2} hΦ hΓ => ?_⟩
  obtain ⟨R, hR⟩ := h hΦ hΓ
  obtain ⟨RA, hA, _, _, _⟩ := semTyAt_pathP_inj hR
  have hD := semTyAt_dsubst (DSub.single (r.subst ρ)) hA
  rw [← Ty.dsubst1, ← Ty.dsubst1, ← ty_eval_dsubst1, ← ty_eval_dsubst1] at hD
  exact ⟨RA.res _, hD⟩

theorem tyEqOk_u_pred_inj {S : Sig} {d n : Nat} {l1 l2 : Lvl} {Φ : FaceCtx d} {Γ : Ctx d n}
    (h : TyEqOk S Φ Γ (.u (.succ l1)) (.u (.succ l2))) : TyEqOk S Φ Γ (.u l1) (.u l2) := by
  obtain ⟨l, h⟩ := h
  refine ⟨max l1.eval0 l2.eval0 + 1, fun hΦ hΓ => ?_⟩
  obtain ⟨R, hR⟩ := h hΦ hΓ
  obtain ⟨heq, _, _⟩ := semTyAt_u_inj hR
  have hll : l1.eval0 = l2.eval0 := Nat.succ.inj heq
  exact ⟨UnivPer S l1.eval0, semTyAt_u_eq hll (by omega)⟩

theorem tyEqOk_u_succ_cong {S : Sig} {d n : Nat} {l1 l2 : Lvl} {Φ : FaceCtx d} {Γ : Ctx d n}
    (h : TyEqOk S Φ Γ (.u l1) (.u l2)) : TyEqOk S Φ Γ (.u (.succ l1)) (.u (.succ l2)) := by
  obtain ⟨l, h⟩ := h
  refine ⟨max l1.eval0 l2.eval0 + 2, fun hΦ hΓ => ?_⟩
  obtain ⟨R, hR⟩ := h hΦ hΓ
  obtain ⟨heq, _, _⟩ := semTyAt_u_inj hR
  exact ⟨UnivPer S (l1.eval0 + 1),
    semTyAt_u_eq (congrArg Nat.succ heq) (show l1.eval0 + 1 < max l1.eval0 l2.eval0 + 2 by omega)⟩

theorem tyEqOk_u_lmax_cong {S : Sig} {d n : Nat} {l1 l1' l2 l2' : Lvl}
    {Φ : FaceCtx d} {Γ : Ctx d n}
    (h1 : TyEqOk S Φ Γ (.u l1) (.u l1')) (h2 : TyEqOk S Φ Γ (.u l2) (.u l2')) :
    TyEqOk S Φ Γ (.u (.lmax l1 l2)) (.u (.lmax l1' l2')) := by
  obtain ⟨_, h1⟩ := h1
  obtain ⟨_, h2⟩ := h2
  refine ⟨max l1.eval0 l2.eval0 + 1, fun hΦ hΓ => ?_⟩
  obtain ⟨_, hR1⟩ := h1 hΦ hΓ
  obtain ⟨_, hR2⟩ := h2 hΦ hΓ
  obtain ⟨heq1, _, _⟩ := semTyAt_u_inj hR1
  obtain ⟨heq2, _, _⟩ := semTyAt_u_inj hR2
  have heq : (Lvl.lmax l1 l2).eval0 = (Lvl.lmax l1' l2').eval0 := by
    show Nat.max l1.eval0 l2.eval0 = Nat.max l1'.eval0 l2'.eval0; rw [heq1, heq2]
  exact ⟨UnivPer S (Lvl.lmax l1 l2).eval0, semTyAt_u_eq heq (Nat.lt_succ_self _)⟩

/-! ### 2A. Tarski `El` Decoding Equations -/

theorem tyEqOk_el_cEmpty {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Lvl) :
    TyEqOk S Φ Γ (.el (.cEmpty l)) .empty :=
  ⟨0, fun _ _ => ⟨EmptyPer, semTyAt_step_left semTyAt_empty fun _ => .el_cEmpty l⟩⟩

theorem tyEqOk_el_cUnit {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Lvl) :
    TyEqOk S Φ Γ (.el (.cUnit l)) .unit :=
  ⟨0, fun _ _ => ⟨UnitPer S, semTyAt_step_left semTyAt_unit fun _ => .el_cUnit l⟩⟩

theorem tyEqOk_el_cBool {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Lvl) :
    TyEqOk S Φ Γ (.el (.cBool l)) .bool :=
  ⟨0, fun _ _ => ⟨BoolPer S, semTyAt_step_left semTyAt_bool fun _ => .el_cBool l⟩⟩

theorem tyEqOk_el_cNat {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Lvl) :
    TyEqOk S Φ Γ (.el (.cNat l)) .nat :=
  ⟨0, fun _ _ => ⟨NatPer S, semTyAt_step_left semTyAt_nat fun _ => .el_cNat l⟩⟩

theorem tyEqOk_el_cS1 {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Lvl) :
    TyEqOk S Φ Γ (.el (.cS1 l)) .s1 :=
  ⟨0, fun _ _ => ⟨S1Per S, semTyAt_step_left semTyAt_s1 fun _ => .el_cS1 l⟩⟩

theorem tyEqOk_el_cU {S : Sig} {d n : Nat} {l j : Lvl} {Φ : FaceCtx d} {Γ : Ctx d n}
    (hjl : Lvl.Lt j l) : TyEqOk S Φ Γ (.el (.cU l j)) (.u j) :=
  ⟨l.eval0, fun _ _ => ⟨UnivPer S j.eval0, semTyAt_step_left (semTyAt_u (hjl (fun _ => 0))) fun _ => .el_cU l j⟩⟩

theorem tyEqOk_el_cSum {S : Sig} {d n : Nat} {l1 l2 : Lvl} {Φ : FaceCtx d} {Γ : Ctx d n}
    {a b : Tm d n} (ha : TermOk S Φ Γ a (.u l1)) (hb : TermOk S Φ Γ b (.u l2)) :
    TyEqOk S Φ Γ (.el (.cSum a b)) (.sum (.el a) (.el b)) := by
  obtain ⟨lS, hS⟩ := tyEqOk_sum (tyEqOk_el ha) (tyEqOk_el hb)
  refine ⟨lS, fun hΦ hΓ => ?_⟩
  obtain ⟨R, hR⟩ := hS hΦ hΓ
  exact ⟨R, semTyAt_step_left hR fun _ => .el_cSum _ _⟩

theorem tyEqOk_el_cList {S : Sig} {d n : Nat} {l : Lvl} {Φ : FaceCtx d} {Γ : Ctx d n}
    {a : Tm d n} (ha : TermOk S Φ Γ a (.u l)) :
    TyEqOk S Φ Γ (.el (.cList a)) (.list (.el a)) := by
  obtain ⟨lL, hL⟩ := tyEqOk_list (tyEqOk_el ha)
  refine ⟨lL, fun hΦ hΓ => ?_⟩
  obtain ⟨R, hR⟩ := hL hΦ hΓ
  exact ⟨R, semTyAt_step_left hR fun _ => .el_cList _⟩

theorem tyEqOk_el_cPi {S : Sig} {d n : Nat} {l1 l2 : Lvl} {Φ : FaceCtx d} {Γ : Ctx d n}
    {a : Tm d n} {b : Tm d (n + 1)}
    (ha : TermOk S Φ Γ a (.u l1)) (hb : TermOk S Φ (.snoc Γ (.el a)) b (.u l2)) :
    TyEqOk S Φ Γ (.el (.cPi a b)) (.pi (.el a) (.el b)) := by
  obtain ⟨lP, hP⟩ := tyEqOk_pi (tyEqOk_el ha) (tyEqOk_el hb)
  refine ⟨lP, fun hΦ hΓ => ?_⟩
  obtain ⟨R, hR⟩ := hP hΦ hΓ
  exact ⟨R, semTyAt_step_left hR fun _ => .el_cPi _ _⟩

theorem tyEqOk_el_cSigma {S : Sig} {d n : Nat} {l1 l2 : Lvl} {Φ : FaceCtx d} {Γ : Ctx d n}
    {a : Tm d n} {b : Tm d (n + 1)}
    (ha : TermOk S Φ Γ a (.u l1)) (hb : TermOk S Φ (.snoc Γ (.el a)) b (.u l2)) :
    TyEqOk S Φ Γ (.el (.cSigma a b)) (.sigma (.el a) (.el b)) := by
  obtain ⟨lS, hS⟩ := tyEqOk_sigma (tyEqOk_el ha) (tyEqOk_el hb)
  refine ⟨lS, fun hΦ hΓ => ?_⟩
  obtain ⟨R, hR⟩ := hS hΦ hΓ
  exact ⟨R, semTyAt_step_left hR fun _ => .el_cSigma _ _⟩

theorem tyEqOk_el_cPathP {S : Sig} {d n : Nat} {l : Lvl} {Φ : FaceCtx d} {Γ : Ctx d n}
    {a : Tm (d + 1) n} {a0 a1 : Tm d n}
    (ha : TermOk S Φ.dshift Γ.dshift a (.u l))
    (ha0 : TermOk S Φ Γ a0 (.el (a.dsubst1 .zero)))
    (ha1 : TermOk S Φ Γ a1 (.el (a.dsubst1 .one))) :
    TyEqOk S Φ Γ (.el (.cPathP a a0 a1)) (.pathP (.el a) a0 a1) := by
  obtain ⟨lP, hP⟩ := tyEqOk_pathP (tyEqOk_el ha) ha0 ha1
  refine ⟨lP, fun hΦ hΓ => ?_⟩
  obtain ⟨R, hR⟩ := hP hΦ hΓ
  exact ⟨R, semTyAt_step_left hR fun _ => .el_cPathP _ _ _⟩

theorem tyEqOk_el_cGlue {S : Sig} {d n : Nat} {l : Lvl} {Φ : FaceCtx d} {Γ : Ctx d n}
    {φ : Cof d} {t e b : Tm d n}
    (ht : TermOk S (φ :: Φ) Γ t (.u l))
    (hb : TermOk S Φ Γ b (.u l))
    (he : TermOk S (φ :: Φ) Γ e (equivTy (.el t) (.el b))) :
    TyEqOk S Φ Γ (.el (.cGlue φ t e b)) (.glue φ (.el t) e (.el b)) := by
  refine ⟨l.eval0, fun {k ρ σ1 σ2} hΦ hΓ => ?_⟩
  obtain ⟨RB, hRB⟩ := hb hΦ hΓ (semTyAt_u (l := l.eval0 + 1) (Nat.lt_succ_self l.eval0))
  let t1 := (t.dsubst ρ).tsubst σ1
  let t2 := (t.dsubst ρ).tsubst σ2
  let e1 := (e.dsubst ρ).tsubst σ1
  let e2 := (e.dsubst ρ).tsubst σ2
  let b1 := (b.dsubst ρ).tsubst σ1
  let b2 := (b.dsubst ρ).tsubst σ2
  let φ' := φ.dsubst ρ
  let RT := SplitElPer S l.eval0 t1
  have ht' : ∀ {m : Nat} (ψ : DSub m k), CofSat ψ φ' →
      (UnivPer S l.eval0).rel ψ (t1.dsubst ψ) (t2.dsubst ψ) := fun ψ hψ => by
    rw [cofSat_dsubst] at hψ
    have h0 := ht (faceSat_cons hψ (faceSat_mono ψ hΦ)) (ctxRel_res ψ hΓ)
      (semTyAt_u (l := l.eval0 + 1) (Nat.lt_succ_self l.eval0))
    obtain ⟨R, hR⟩ := h0
    rw [← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm, ← Tm.tsubst_dsubst_comm] at hR
    exact ⟨R, hR⟩
  have hG : ∀ {m : Nat} (ψ : DSub m k), CofSat ψ φ' →
      SemTyAt S l.eval0 ((Ty.el t1).dsubst ψ) ((Ty.el t2).dsubst ψ) (RT.res ψ) := fun ψ hψ => by
    obtain ⟨R, hR⟩ := ht' ψ hψ
    rwa [splitElPer_res_eq hR]
  have he' : ∀ {m : Nat} (ψ : DSub m k), CofSat ψ φ' →
      (EquivPer (RT.res ψ) (RB.res ψ)).rel DSub.id (e1.dsubst ψ) (e2.dsubst ψ) := fun ψ hψ => by
    rw [cofSat_dsubst] at hψ
    have hΦψ := faceSat_cons hψ (faceSat_mono ψ hΦ)
    have hΓψ := ctxRel_res ψ hΓ
    have hTψ := hG ψ (by rwa [cofSat_dsubst])
    have hBψ := semTyAt_dsubst ψ hRB
    have hEqvTy := semTyAt_equivTy hTψ hBψ
    have h0 := he hΦψ hΓψ (by
      rw [equivTy_dsubst, equivTy_tsubst, equivTy_tsubst]
      simpa only [t1, t2, b1, b2, Ty.dsubst, Ty.tsubst, Tm.tsubst_dsubst_comm, Tm.dsubst_comp] using hEqvTy)
    simpa only [e1, e2, Tm.tsubst_dsubst_comm, Tm.dsubst_comp] using h0
  have h2 := semTyAt_glue (fun _ => Iff.rfl) hG hRB he'
  refine ⟨GluePer φ' e1 RT RB, semTyAt_coh_exp h2 fun ψ => ?_⟩
  by_cases hψ : CofSat ψ φ'
  · have ht1 := (cofEvalId_dsubst_iff ψ φ').mpr hψ
    have hFace := semTyAt_glue_face (B := (Ty.el b1).dsubst ψ) (e := e1.dsubst ψ)
      ((cofSat_dsubst DSub.id ψ φ').mpr (by simpa only [DSub.id_comp] using hψ))
      (semTyAt_refl_left (hG ψ hψ))
    have hEq := gluePer_res_true (e := e1) (RT := RT) (RB := RB) hψ
    rw [← hEq] at hFace
    exact ⟨(Ty.el t1).dsubst ψ, (Ty.glue φ' (.el t2) e2 (.el b2)).dsubst ψ,
      (GluePer φ' e1 RT RB).res ψ, (GluePer φ' e1 RT RB).res ψ,
      TySteps.head (.el_step (.cGlue_face _ _ _ _ ht1)) .refl, .refl,
      semTyAt_sym hFace, semTyAt_dsubst ψ (semTyAt_refl_right h2)⟩
  · have hf1 := (cofEvalId_dsubst_false_iff ψ φ').mpr hψ
    exact ⟨(Ty.glue φ' (.el t1) e1 (.el b1)).dsubst ψ, (Ty.glue φ' (.el t2) e2 (.el b2)).dsubst ψ,
      (GluePer φ' e1 RT RB).res ψ, (GluePer φ' e1 RT RB).res ψ,
      TySteps.head (.el_cGlue _ _ _ _ hf1) .refl, .refl,
      semTyAt_dsubst ψ (semTyAt_refl_left h2), semTyAt_dsubst ψ (semTyAt_refl_right h2)⟩

theorem tyEqOk_el_lift {S : Sig} {d n : Nat} {l : Lvl} {Φ : FaceCtx d} {Γ : Ctx d n}
    {a : Tm d n} (ha : TermOk S Φ Γ a (.u l)) :
    TyEqOk S Φ Γ (.el (.lift a)) (.el a) := by
  obtain ⟨lE, hE⟩ := tyEqOk_el ha
  refine ⟨lE, fun hΦ hΓ => ?_⟩
  obtain ⟨R, hR⟩ := hE hΦ hΓ
  exact ⟨R, semTyAt_step_left hR fun _ => .el_lift _⟩

end Feijoa.Model
