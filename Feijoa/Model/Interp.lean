import Feijoa.Model.Kan

/-!
# Semantic Soundness of Full Fragment `F3` (`Feijoa.Model.Interp`)

Proves full semantic soundness of all five mutual declarative judgments of
Fragment `F3` (`CtxWf`, `TyWf`, `HasType`, `TyEq`, `TmEq`) and global
assumption-free signatures (`SigWf`) in the stratified open-dimension Cartesian
cubical PER model (`Feijoa.Model.Universe` + `Feijoa.Model.Kan`):

- `CtxRel`, `TyEqOk`, `TyOk`, `CtxOk`, `TmEqOk`, `TermOk`, `SigOk`
- Soundness of every `F1`–`F3` rule including predicative Tarski universes `U l`/`El`/`lift`,
  `Glue`/`glueTm`/`unglue`, Angiuli et al. §§2.11–2.12 `com` in `Glue` and `U l`,
  `fhcom` equations, and all 9 structural type-former injectivity rules
- `interp_ctxWf`, `interp_tyWf`, `interp_hasType`, `interp_tyEq`, `interp_tmEq`
- `sigWf_ok` & `sigWf_sound`

All proofs stay strictly within `[propext, Quot.sound]` (zero `Classical.choice`).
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
    TyOk S_top [] .nil decl.ty ∧
    ∃ body : Tm 0 0,
      (decl.kind = .defDecl body ∨ decl.kind = .opaqueDecl body) ∧
      TermOk S_top [] .nil body decl.ty

/-! ### 1A. Context, Substitution & Face Helpers -/

private theorem tsub_tail_dsubst {m k n : Nat} (τ : DSub m k) (σ : TSub k 0 (n + 1)) :
    tsubTail (TSub.dsubst τ σ) = TSub.dsubst τ (tsubTail σ) := rfl

private theorem tsub_cons_tail {k n : Nat} (a : Tm k 0) (σ : TSub k 0 n) :
    tsubTail (tsubCons a σ) = σ := by
  funext x; rfl

private theorem tsub_cons_zero {k n : Nat} (a : Tm k 0) (σ : TSub k 0 n) :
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

private theorem ty_tsubst_cons {k n : Nat} (B : Ty k (n + 1)) (a : Tm k 0) (σ : TSub k 0 n) :
    B.tsubst (tsubCons a σ) = (B.tsubst (TSub.lift σ)).tsubst1 a := by
  rw [Ty.tsubst1, Ty.tsubst_comp, tsub_comp_cons_lift]

private theorem tm_tsubst_cons {k n : Nat} (t : Tm k (n + 1)) (a : Tm k 0) (σ : TSub k 0 n) :
    t.tsubst (tsubCons a σ) = (t.tsubst (TSub.lift σ)).tsubst1 a := by
  rw [Tm.tsubst1, Tm.tsubst_comp, tsub_comp_cons_lift]

private theorem ty_tsubst_cons2 {k n : Nat} (C : Ty k (n + 2)) (a b : Tm k 0) (σ : TSub k 0 n) :
    C.tsubst (tsubCons b (tsubCons a σ)) = (C.tsubst (TSub.lift2 σ)).tsubst2 a b := by
  rw [Ty.tsubst2, Ty.tsubst_comp]
  congr 1; funext x
  refine Fin.cases rfl (fun j => Fin.cases rfl (fun i => ?_) j) x
  simp only [TSub.comp, TSub.lift2, TSub.lift, tsubCons, TSub.pair2, Fin.cases_succ,
    Tm.tsubst_tren, TRen.shift]
  exact (Tm.tsubst_id (σ i)).symm

private theorem tm_tsubst_cons2 {k n : Nat} (s : Tm k (n + 2)) (a b : Tm k 0) (σ : TSub k 0 n) :
    s.tsubst (tsubCons b (tsubCons a σ)) = (s.tsubst (TSub.lift2 σ)).tsubst2 a b := by
  rw [Tm.tsubst2, Tm.tsubst_comp]
  congr 1; funext x
  refine Fin.cases rfl (fun j => Fin.cases rfl (fun i => ?_) j) x
  simp only [TSub.comp, TSub.lift2, TSub.lift, tsubCons, TSub.pair2, Fin.cases_succ,
    Tm.tsubst_tren, TRen.shift]
  exact (Tm.tsubst_id (σ i)).symm

private theorem ty_tshift_tsubst_cons {k n : Nat} (A : Ty k n) (σ : TSub k 0 (n + 1)) :
    A.tshift.tsubst σ = A.tsubst (tsubTail σ) := by
  rw [Ty.tshift, Ty.tsubst_tren]; rfl

private theorem tm_tshift_tsubst_cons {k n : Nat} (t : Tm k n) (σ : TSub k 0 (n + 1)) :
    t.tshift.tsubst σ = t.tsubst (tsubTail σ) := by
  rw [Tm.tshift, Tm.tsubst_tren]; rfl

private theorem ty_dshift_dsubst_eval {k d n : Nat} (A : Ty d n) (ρ : DSub k d) (σ : TSub k 0 n) :
    ((A.dshift.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ)) = ((A.dsubst ρ).tsubst σ).dshift := by
  rw [Ty.dshift, Ty.dsubst_comp, DSub.shift_lift, ← Ty.dsubst_comp]
  exact (Ty.tsubst_dsubst_comm DSub.shift σ (A.dsubst ρ)).symm

private theorem tm_dshift_dsubst_eval {k d n : Nat} (t : Tm d n) (ρ : DSub k d) (σ : TSub k 0 n) :
    ((t.dshift.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ)) = ((t.dsubst ρ).tsubst σ).dshift := by
  rw [Tm.dshift, Tm.dsubst_comp, DSub.shift_lift, ← Tm.dsubst_comp]
  exact (Tm.tsubst_dsubst_comm DSub.shift σ (t.dsubst ρ)).symm

private theorem ty_eval_dsubst1 {k d n : Nat} (A : Ty (d + 1) n) (r : Dim d)
    (ρ : DSub k d) (σ : TSub k 0 n) :
    ((A.dsubst1 r).dsubst ρ).tsubst σ =
      ((A.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ)).dsubst1 (r.subst ρ) := by
  rw [Ty.dsubst1_dsubst, Ty.dsubst1, Ty.dsubst1, Ty.tsubst_dsubst_comm]
  congr 1; funext x
  simp only [TSub.dsubst, TSub.dshift, Tm.dsubst_comp, DSub.single_shift, Tm.dsubst_id]

private theorem tm_eval_dsubst1 {k d n : Nat} (t : Tm (d + 1) n) (r : Dim d)
    (ρ : DSub k d) (σ : TSub k 0 n) :
    ((t.dsubst1 r).dsubst ρ).tsubst σ =
      ((t.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ)).dsubst1 (r.subst ρ) := by
  rw [Tm.dsubst1_dsubst, Tm.dsubst1, Tm.dsubst1, Tm.tsubst_dsubst_comm]
  congr 1; funext x
  simp only [TSub.dsubst, TSub.dshift, Tm.dsubst_comp, DSub.single_shift, Tm.dsubst_id]

private theorem ty_eval_tsubst1 {k d n : Nat} (C : Ty d (n + 1)) (t : Tm d n)
    (ρ : DSub k d) (σ : TSub k 0 n) :
    ((C.tsubst1 t).dsubst ρ).tsubst σ =
      ((C.dsubst ρ).tsubst (TSub.lift σ)).tsubst1 ((t.dsubst ρ).tsubst σ) := by
  rw [Ty.tsubst1_dsubst, Ty.tsubst1_tsubst]

private theorem tm_eval_tsubst1 {k d n : Nat} (u : Tm d (n + 1)) (t : Tm d n)
    (ρ : DSub k d) (σ : TSub k 0 n) :
    ((u.tsubst1 t).dsubst ρ).tsubst σ =
      ((u.dsubst ρ).tsubst (TSub.lift σ)).tsubst1 ((t.dsubst ρ).tsubst σ) := by
  rw [Tm.tsubst1_dsubst, Tm.tsubst1_tsubst]

private theorem ty_eval_closedShift {k d n : Nat} (A : Ty 0 0) (ρ : DSub k d) (σ : TSub k 0 n) :
    ((A.closedShift (d := d) (n := n)).dsubst ρ).tsubst σ = A.closedShift := by
  rw [Ty.closedShift_dsubst, Ty.closedShift_tsubst]

private theorem tm_eval_closedShift {k d n : Nat} (t : Tm 0 0) (ρ : DSub k d) (σ : TSub k 0 n) :
    ((t.closedShift (d := d) (n := n)).dsubst ρ).tsubst σ = t.closedShift := by
  rw [Tm.closedShift_dsubst, Tm.closedShift_tsubst]

private theorem ty_closedShift_dsubst0 {k : Nat} (A : Ty 0 0) :
    ((A.dsubst (DSub.closed (d := k))).tsubst TSub.id) = A.closedShift := by
  have h0 : TSub.ofRen (d := k) (TRen.closed (n := 0)) = TSub.id := funext fun x => Fin.elim0 x
  rw [Ty.tsubst_id, Ty.closedShift, ← Ty.tsubst_ofRen, h0, Ty.tsubst_id]

private theorem tm_closedShift_dsubst0 {k : Nat} (t : Tm 0 0) :
    ((t.dsubst (DSub.closed (d := k))).tsubst TSub.id) = t.closedShift := by
  have h0 : TSub.ofRen (d := k) (TRen.closed (n := 0)) = TSub.id := funext fun x => Fin.elim0 x
  rw [Tm.tsubst_id, Tm.closedShift, ← Tm.tsubst_ofRen, h0, Tm.tsubst_id]

private theorem dsubExt_comp_shift {k d : Nat} (ρ : DSub k d) (r : Dim k) :
    DSub.comp (dsubExt ρ r) DSub.shift = ρ := by
  rw [dsubExt, ← DSub.comp_assoc, dsub_lift_comp_shift, DSub.comp_assoc, DSub.single_shift, DSub.id_comp]

private theorem dsubExt_zero {k d : Nat} (ρ : DSub k d) (r : Dim k) :
    dsubExt ρ r 0 = r := by
  simp [dsubExt, DSub.comp, DSub.lift, DSub.single]

private theorem faceSat_cons_tail {k d : Nat} {ρ : DSub k d} {φ : Cof d} {Φ : FaceCtx d}
    (h : FaceSat ρ (φ :: Φ)) : FaceSat ρ Φ :=
  fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ)

private theorem faceSat_dshift_lift {k d : Nat} {ρ : DSub k d} {Φ : FaceCtx d}
    (h : FaceSat ρ Φ) : FaceSat (DSub.lift ρ) Φ.dshift :=
  faceSat_dshift h

private theorem faceSat_dshift_cons_lift {k d : Nat} {ρ : DSub k d} {φ : Cof d} {Φ : FaceCtx d}
    (hΦ : FaceSat ρ Φ) (hφ : CofSat ρ φ) : FaceSat (DSub.lift ρ) (φ.dshift :: Φ.dshift) := by
  refine faceSat_cons ?_ (faceSat_dshift_lift hΦ)
  rw [Cof.dshift, cofSat_dsubst, dsub_lift_comp_shift]
  exact cofSat_mono DSub.shift ρ φ hφ

private theorem ctxRel_sym {S : Sig} :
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

private theorem ctxRel_refl_left {S : Sig} {d n k : Nat} {Γ : Ctx d n} {ρ : DSub k d}
    {σ1 σ2 : TSub k 0 n} (h : CtxRel S Γ ρ σ1 σ2) : CtxRel S Γ ρ σ1 σ1 :=
  ctxRel_trans h (ctxRel_sym h)

private theorem ctxRel_refl_right {S : Sig} {d n k : Nat} {Γ : Ctx d n} {ρ : DSub k d}
    {σ1 σ2 : TSub k 0 n} (h : CtxRel S Γ ρ σ1 σ2) : CtxRel S Γ ρ σ2 σ2 :=
  ctxRel_trans (ctxRel_sym h) h

private theorem ctxRel_res {S : Sig} :
    ∀ {d n : Nat} {Γ : Ctx d n} {m k : Nat} (τ : DSub m k) {ρ : DSub k d} {σ1 σ2 : TSub k 0 n},
      CtxRel S Γ ρ σ1 σ2 → CtxRel S Γ (DSub.comp τ ρ) (TSub.dsubst τ σ1) (TSub.dsubst τ σ2)
  | _, _, .nil, _, _, _, _, _, _, _ => trivial
  | _, _, .snoc _ _, _, _, τ, _, _, _, h => by
      obtain ⟨hΓ, l, R, hA, ha⟩ := h
      refine ⟨ctxRel_res τ hΓ, l, R.res τ, ?_, ?_⟩
      · have h0 := semTyAt_dsubst τ hA
        simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, tsub_tail_dsubst] using h0
      · simpa only [CubPer.res_rel, DSub.id_comp, DSub.comp_id, TSub.dsubst] using (semTyAt_valid hA).res τ ha

private theorem ctxRel_snoc_ext {S : Sig} {d n k l : Nat} {Γ : Ctx d n} {A : Ty d n}
    {ρ : DSub k d} {σ1 σ2 : TSub k 0 n} {a1 a2 : Tm k 0} {R : CubPer k}
    (hΓ : CtxRel S Γ ρ σ1 σ2)
    (hA : SemTyAt S l ((A.dsubst ρ).tsubst σ1) ((A.dsubst ρ).tsubst σ2) R)
    (ha : R.rel DSub.id a1 a2) :
    CtxRel S (.snoc Γ A) ρ (tsubCons a1 σ1) (tsubCons a2 σ2) :=
  ⟨by simpa only [tsub_cons_tail] using hΓ, l, R, by simpa only [tsub_cons_tail] using hA, ha⟩

private theorem ctxRel_lookup {S : Sig} :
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

private theorem ctxRel_dshift_iff {S : Sig} :
    ∀ {d n : Nat} {Γ : Ctx d n} {k : Nat} {ρ : DSub k (d + 1)} {σ1 σ2 : TSub k 0 n},
      CtxRel S Γ.dshift ρ σ1 σ2 ↔ CtxRel S Γ (DSub.comp ρ DSub.shift) σ1 σ2
  | _, _, .nil, _, _, _, _ => Iff.rfl
  | _, _, .snoc Γ A, _, ρ, σ1, σ2 => by
      simp only [Ctx.dshift, Ctx.dsubst, CtxRel, Ty.dsubst_comp]
      exact and_congr (ctxRel_dshift_iff (Γ := Γ)) Iff.rfl

private theorem ctxRel_dshift_lift {S : Sig} {d n k : Nat} {Γ : Ctx d n} {ρ : DSub k d}
    {σ1 σ2 : TSub k 0 n} (h : CtxRel S Γ ρ σ1 σ2) :
    CtxRel S Γ.dshift (DSub.lift ρ) (TSub.dshift σ1) (TSub.dshift σ2) := by
  rw [ctxRel_dshift_iff, dsub_lift_comp_shift]
  exact ctxRel_res DSub.shift h

private theorem tyEqOk_refl_left {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B : Ty d n} (h : TyEqOk S Φ Γ A B) : TyOk S Φ Γ A := by
  obtain ⟨l, h⟩ := h
  refine ⟨l, fun hΦ hΓ => ?_⟩
  obtain ⟨R, h12⟩ := h hΦ hΓ
  obtain ⟨R2, h22⟩ := h hΦ (ctxRel_refl_right hΓ)
  have hEq : R = R2 := semTyAt_unique_right h12 h22
  subst hEq
  exact ⟨R, semTyAt_trans h12 (semTyAt_sym h22)⟩

private theorem tyEqOk_refl_right {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B : Ty d n} (h : TyEqOk S Φ Γ A B) : TyOk S Φ Γ B := by
  obtain ⟨l, h⟩ := h
  refine ⟨l, fun hΦ hΓ => ?_⟩
  obtain ⟨R, h12⟩ := h hΦ hΓ
  obtain ⟨R1, h11⟩ := h hΦ (ctxRel_refl_left hΓ)
  have hEq : R1 = R := semTyAt_unique_left h11 h12
  subst hEq
  exact ⟨R1, semTyAt_trans (semTyAt_sym h11) h12⟩

private theorem tyEqOk_sym {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B : Ty d n} (h : TyEqOk S Φ Γ A B) : TyEqOk S Φ Γ B A := by
  obtain ⟨l, h⟩ := h
  refine ⟨l, fun hΦ hΓ => ?_⟩
  obtain ⟨R, hBA⟩ := h hΦ (ctxRel_sym hΓ)
  exact ⟨R, semTyAt_sym hBA⟩

private theorem tyEqOk_trans {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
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

private theorem tmEqOk_refl_left {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t u : Tm d n} {A : Ty d n} (h : TmEqOk S Φ Γ t u A) : TermOk S Φ Γ t A := by
  intro k ρ σ1 σ2 hΦ hΓ l R hA
  have hRv := semTyAt_valid hA
  have h12 := h hΦ hΓ hA
  have h22 := h hΦ (ctxRel_refl_right hΓ) (semTyAt_refl_right hA)
  exact hRv.trans h12 (hRv.sym h22)

private theorem tmEqOk_refl_right {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t u : Tm d n} {A : Ty d n} (h : TmEqOk S Φ Γ t u A) : TermOk S Φ Γ u A := by
  intro k ρ σ1 σ2 hΦ hΓ l R hA
  have hRv := semTyAt_valid hA
  have h11 := h hΦ (ctxRel_refl_left hΓ) (semTyAt_refl_left hA)
  have h12 := h hΦ hΓ hA
  exact hRv.trans (hRv.sym h11) h12

private theorem tmEqOk_sym {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t u : Tm d n} {A : Ty d n} (h : TmEqOk S Φ Γ t u A) : TmEqOk S Φ Γ u t A := by
  intro k ρ σ1 σ2 hΦ hΓ l R hA
  exact (semTyAt_valid hA).sym (h hΦ (ctxRel_sym hΓ) (semTyAt_sym hA))

private theorem tmEqOk_trans {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t u w : Tm d n} {A : Ty d n}
    (h1 : TmEqOk S Φ Γ t u A) (h2 : TmEqOk S Φ Γ u w A) : TmEqOk S Φ Γ t w A := by
  intro k ρ σ1 σ2 hΦ hΓ l R hA
  exact (semTyAt_valid hA).trans (h1 hΦ hΓ hA) (h2 hΦ (ctxRel_refl_right hΓ) (semTyAt_refl_right hA))

private theorem tmEqOk_conv {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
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
private def elFamPer (S : Sig) (l : Nat) {k : Nat} (B : Ty k 1) : FamPer k where
  rel {_} ψ a u1 u2 := (ElPer S l ((B.dsubst ψ).tsubst1 a)).rel DSub.id u1 u2

private theorem elFamPer_at_eq {S : Sig} {l k m : Nat} {B1 : Ty k 1} {B2 : Ty m 0}
    {ψ : DSub m k} {a : Tm m 0} {R : CubPer m}
    (h : SemTyAt S l ((B1.dsubst ψ).tsubst1 a) B2 R) :
    (elFamPer S l B1).at ψ a = R := by
  have h1 := semTyAt_refl_left h
  ext p τ u1 u2
  simp only [FamPer.at_rel, elFamPer]
  have hD := semTyAt_dsubst τ h1
  rw [Ty.tsubst1_dsubst, Ty.dsubst_comp] at hD
  rw [elPer_eq hD, CubPer.res_rel_id]

private theorem semTyAt_step_left {S : Sig} {l d : Nat} {T1 T1' T2 : Ty d 0} {R : CubPer d}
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

private theorem ctxOk_lookup {S : Sig} :
    ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n},
      CtxOk S Φ Γ → ∀ x : Fin n, TyOk S Φ Γ (Γ.lookup x)
  | _, _, _, .nil, _, x => Fin.elim0 x
  | _, _, _, .snoc _ _, h, x =>
      Fin.cases (tyOk_tshift h.2) (fun j => tyOk_tshift (ctxOk_lookup h.1 j)) x

private theorem tyOk_closedShift {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty 0 0} (hA : TyOk S [] .nil A) : TyOk S Φ Γ (A.closedShift (d := d) (n := n)) := by
  obtain ⟨l, hA⟩ := hA
  refine ⟨l, fun {k} _ _ _ _ _ => ?_⟩
  obtain ⟨R, hR⟩ := hA (k := k) (ρ := DSub.closed) (σ1 := TSub.id) (σ2 := TSub.id) (faceSat_nil _) trivial
  rw [ty_closedShift_dsubst0] at hR
  rw [ty_eval_closedShift, ty_eval_closedShift]
  exact ⟨R, hR⟩

private theorem tyOk_dsubst1 {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} (r : Dim d) (hA : TyOk S Φ.dshift Γ.dshift A) :
    TyOk S Φ Γ (A.dsubst1 r) := by
  obtain ⟨l, hA⟩ := hA
  refine ⟨l, fun {k ρ σ1 σ2} hΦ hΓ => ?_⟩
  obtain ⟨R, hR⟩ := hA (faceSat_dshift_lift hΦ) (ctxRel_dshift_lift hΓ)
  have hD := semTyAt_dsubst (DSub.single (r.subst ρ)) hR
  rw [← Ty.dsubst1, ← Ty.dsubst1, ← ty_eval_dsubst1, ← ty_eval_dsubst1] at hD
  exact ⟨R.res _, hD⟩

private theorem tyOk_tsubst1 {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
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

private theorem tyOk_weaken_face {S : Sig} {d n : Nat} {Φ : FaceCtx d} {φ : Cof d} {Γ : Ctx d n}
    {A : Ty d n} (hA : TyOk S Φ Γ A) : TyOk S (φ :: Φ) Γ A := by
  obtain ⟨l, hA⟩ := hA
  exact ⟨l, fun hΦ hΓ => hA (faceSat_cons_tail hΦ) hΓ⟩

/-! ## 2. Type Formation, Type Equality & Structural Injectivity Helpers -/

private theorem tyOk_empty {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} :
    TyOk S Φ Γ .empty := ⟨0, fun _ _ => ⟨EmptyPer, semTyAt_empty⟩⟩

private theorem tyOk_unit {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} :
    TyOk S Φ Γ .unit := ⟨0, fun _ _ => ⟨UnitPer S, semTyAt_unit⟩⟩

private theorem tyOk_bool {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} :
    TyOk S Φ Γ .bool := ⟨0, fun _ _ => ⟨BoolPer S, semTyAt_bool⟩⟩

private theorem tyOk_nat {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} :
    TyOk S Φ Γ .nat := ⟨0, fun _ _ => ⟨NatPer S, semTyAt_nat⟩⟩

private theorem tyOk_u {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Nat) :
    TyOk S Φ Γ (.u l) := ⟨l + 1, fun _ _ => ⟨UnivPer S l, semTyAt_u (Nat.lt_succ_self l)⟩⟩

private theorem tyEqOk_sum {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A A' B B' : Ty d n} (hA : TyEqOk S Φ Γ A A') (hB : TyEqOk S Φ Γ B B') :
    TyEqOk S Φ Γ (.sum A B) (.sum A' B') := by
  obtain ⟨lA, hA⟩ := hA
  obtain ⟨lB, hB⟩ := hB
  refine ⟨max lA lB, fun hΦ hΓ => ?_⟩
  obtain ⟨RA, hRA⟩ := hA hΦ hΓ
  obtain ⟨RB, hRB⟩ := hB hΦ hΓ
  exact ⟨SumPer S RA RB, semTyAt_sum (semTyAt_mono (Nat.le_max_left lA lB) hRA)
    (semTyAt_mono (Nat.le_max_right lA lB) hRB)⟩

private theorem tyEqOk_pi {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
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

private theorem tyEqOk_sigma {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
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

private theorem tyEqOk_pathP {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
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

private theorem tyEqOk_el {S : Sig} {d n l : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {a a' : Tm d n} (ha : TmEqOk S Φ Γ a a' (.u l)) :
    TyEqOk S Φ Γ (.el a) (.el a') := by
  refine ⟨l, fun hΦ hΓ => ?_⟩
  exact ha hΦ hΓ (semTyAt_u (l := l + 1) (Nat.lt_succ_self l))

private theorem tyEqOk_glue {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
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

private theorem tyEqOk_glue_face {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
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

private theorem tyEqOk_absurd {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B : Ty d n} (hbot : CofEntails Φ .cbot) : TyEqOk S Φ Γ A B :=
  ⟨0, fun {k ρ _ _} hΦ _ => False.elim (by simpa [CofSat] using cofEntails_models hbot ρ hΦ)⟩

private theorem tyEqOk_split {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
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

private theorem tyEqOk_sum_inj_l {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A1 B1 A2 B2 : Ty d n} (h : TyEqOk S Φ Γ (.sum A1 B1) (.sum A2 B2)) :
    TyEqOk S Φ Γ A1 A2 := by
  obtain ⟨l, h⟩ := h
  refine ⟨l, fun hΦ hΓ => ?_⟩
  obtain ⟨R, hR⟩ := h hΦ hΓ
  obtain ⟨RA, _, hA, _, _⟩ := semTyAt_sum_inj hR
  exact ⟨RA, hA⟩

private theorem tyEqOk_sum_inj_r {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A1 B1 A2 B2 : Ty d n} (h : TyEqOk S Φ Γ (.sum A1 B1) (.sum A2 B2)) :
    TyEqOk S Φ Γ B1 B2 := by
  obtain ⟨l, h⟩ := h
  refine ⟨l, fun hΦ hΓ => ?_⟩
  obtain ⟨R, hR⟩ := h hΦ hΓ
  obtain ⟨_, RB, _, hB, _⟩ := semTyAt_sum_inj hR
  exact ⟨RB, hB⟩

private theorem tyEqOk_pi_inj_dom {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A1 A2 : Ty d n} {B1 B2 : Ty d (n + 1)} (h : TyEqOk S Φ Γ (.pi A1 B1) (.pi A2 B2)) :
    TyEqOk S Φ Γ A1 A2 := by
  obtain ⟨l, h⟩ := h
  refine ⟨l, fun hΦ hΓ => ?_⟩
  obtain ⟨R, hR⟩ := h hΦ hΓ
  obtain ⟨RA, _, hA, _, _⟩ := semTyAt_pi_inj hR
  exact ⟨RA, hA⟩

private theorem tyEqOk_pi_inj_cod {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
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

private theorem tyEqOk_sigma_inj_dom {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A1 A2 : Ty d n} {B1 B2 : Ty d (n + 1)} (h : TyEqOk S Φ Γ (.sigma A1 B1) (.sigma A2 B2)) :
    TyEqOk S Φ Γ A1 A2 := by
  obtain ⟨l, h⟩ := h
  refine ⟨l, fun hΦ hΓ => ?_⟩
  obtain ⟨R, hR⟩ := h hΦ hΓ
  obtain ⟨RA, _, hA, _, _⟩ := semTyAt_sigma_inj hR
  exact ⟨RA, hA⟩

private theorem tyEqOk_sigma_inj_cod {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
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

private theorem tyEqOk_pathP_inj_ty {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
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

private theorem tyEqOk_u_pred_inj {S : Sig} {d n l1 l2 : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    (h : TyEqOk S Φ Γ (.u (l1 + 1)) (.u (l2 + 1))) : TyEqOk S Φ Γ (.u l1) (.u l2) := by
  obtain ⟨l, h⟩ := h
  refine ⟨max l1 l2 + 1, fun hΦ hΓ => ?_⟩
  obtain ⟨R, hR⟩ := h hΦ hΓ
  obtain ⟨heq, _, _⟩ := semTyAt_u_inj hR
  have hll : l1 = l2 := Nat.succ.inj heq
  subst hll
  exact ⟨UnivPer S l1, semTyAt_u (by omega)⟩

private theorem tyEqOk_u_succ_cong {S : Sig} {d n l1 l2 : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    (h : TyEqOk S Φ Γ (.u l1) (.u l2)) : TyEqOk S Φ Γ (.u (l1 + 1)) (.u (l2 + 1)) := by
  obtain ⟨l, h⟩ := h
  refine ⟨max l1 l2 + 2, fun hΦ hΓ => ?_⟩
  obtain ⟨R, hR⟩ := h hΦ hΓ
  obtain ⟨heq, _, _⟩ := semTyAt_u_inj hR
  subst heq
  exact ⟨UnivPer S (l1 + 1), semTyAt_u (by omega)⟩

/-! ### 2A. Tarski `El` Decoding Equations -/

private theorem tyEqOk_el_cEmpty {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Nat) :
    TyEqOk S Φ Γ (.el (.cEmpty l)) .empty :=
  ⟨0, fun _ _ => ⟨EmptyPer, semTyAt_step_left semTyAt_empty fun _ => .el_cEmpty l⟩⟩

private theorem tyEqOk_el_cUnit {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Nat) :
    TyEqOk S Φ Γ (.el (.cUnit l)) .unit :=
  ⟨0, fun _ _ => ⟨UnitPer S, semTyAt_step_left semTyAt_unit fun _ => .el_cUnit l⟩⟩

private theorem tyEqOk_el_cBool {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Nat) :
    TyEqOk S Φ Γ (.el (.cBool l)) .bool :=
  ⟨0, fun _ _ => ⟨BoolPer S, semTyAt_step_left semTyAt_bool fun _ => .el_cBool l⟩⟩

private theorem tyEqOk_el_cNat {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Nat) :
    TyEqOk S Φ Γ (.el (.cNat l)) .nat :=
  ⟨0, fun _ _ => ⟨NatPer S, semTyAt_step_left semTyAt_nat fun _ => .el_cNat l⟩⟩

private theorem tyEqOk_el_cU {S : Sig} {d n l j : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    (hjl : j < l) : TyEqOk S Φ Γ (.el (.cU l j)) (.u j) :=
  ⟨l, fun _ _ => ⟨UnivPer S j, semTyAt_step_left (semTyAt_u hjl) fun _ => .el_cU l j⟩⟩

private theorem tyEqOk_el_cSum {S : Sig} {d n l : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {a b : Tm d n} (ha : TermOk S Φ Γ a (.u l)) (hb : TermOk S Φ Γ b (.u l)) :
    TyEqOk S Φ Γ (.el (.cSum a b)) (.sum (.el a) (.el b)) := by
  obtain ⟨lS, hS⟩ := tyEqOk_sum (tyEqOk_el ha) (tyEqOk_el hb)
  refine ⟨lS, fun hΦ hΓ => ?_⟩
  obtain ⟨R, hR⟩ := hS hΦ hΓ
  exact ⟨R, semTyAt_step_left hR fun _ => .el_cSum _ _⟩

private theorem tyEqOk_el_cPi {S : Sig} {d n l : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {a : Tm d n} {b : Tm d (n + 1)}
    (ha : TermOk S Φ Γ a (.u l)) (hb : TermOk S Φ (.snoc Γ (.el a)) b (.u l)) :
    TyEqOk S Φ Γ (.el (.cPi a b)) (.pi (.el a) (.el b)) := by
  obtain ⟨lP, hP⟩ := tyEqOk_pi (tyEqOk_el ha) (tyEqOk_el hb)
  refine ⟨lP, fun hΦ hΓ => ?_⟩
  obtain ⟨R, hR⟩ := hP hΦ hΓ
  exact ⟨R, semTyAt_step_left hR fun _ => .el_cPi _ _⟩

private theorem tyEqOk_el_cSigma {S : Sig} {d n l : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {a : Tm d n} {b : Tm d (n + 1)}
    (ha : TermOk S Φ Γ a (.u l)) (hb : TermOk S Φ (.snoc Γ (.el a)) b (.u l)) :
    TyEqOk S Φ Γ (.el (.cSigma a b)) (.sigma (.el a) (.el b)) := by
  obtain ⟨lS, hS⟩ := tyEqOk_sigma (tyEqOk_el ha) (tyEqOk_el hb)
  refine ⟨lS, fun hΦ hΓ => ?_⟩
  obtain ⟨R, hR⟩ := hS hΦ hΓ
  exact ⟨R, semTyAt_step_left hR fun _ => .el_cSigma _ _⟩

private theorem tyEqOk_el_cPathP {S : Sig} {d n l : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {a : Tm (d + 1) n} {a0 a1 : Tm d n}
    (ha : TermOk S Φ.dshift Γ.dshift a (.u l))
    (ha0 : TermOk S Φ Γ a0 (.el (a.dsubst1 .zero)))
    (ha1 : TermOk S Φ Γ a1 (.el (a.dsubst1 .one))) :
    TyEqOk S Φ Γ (.el (.cPathP a a0 a1)) (.pathP (.el a) a0 a1) := by
  obtain ⟨lP, hP⟩ := tyEqOk_pathP (tyEqOk_el ha) ha0 ha1
  refine ⟨lP, fun hΦ hΓ => ?_⟩
  obtain ⟨R, hR⟩ := hP hΦ hΓ
  exact ⟨R, semTyAt_step_left hR fun _ => .el_cPathP _ _ _⟩

private theorem tyEqOk_el_cGlue {S : Sig} {d n l : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {φ : Cof d} {t e b : Tm d n}
    (ht : TermOk S (φ :: Φ) Γ t (.u l))
    (hb : TermOk S Φ Γ b (.u l))
    (he : TermOk S (φ :: Φ) Γ e (equivTy (.el t) (.el b))) :
    TyEqOk S Φ Γ (.el (.cGlue φ t e b)) (.glue φ (.el t) e (.el b)) := by
  refine ⟨l, fun {k ρ σ1 σ2} hΦ hΓ => ?_⟩
  obtain ⟨RB, hRB⟩ := hb hΦ hΓ (semTyAt_u (l := l + 1) (Nat.lt_succ_self l))
  let t1 := (t.dsubst ρ).tsubst σ1
  let t2 := (t.dsubst ρ).tsubst σ2
  let e1 := (e.dsubst ρ).tsubst σ1
  let e2 := (e.dsubst ρ).tsubst σ2
  let b1 := (b.dsubst ρ).tsubst σ1
  let b2 := (b.dsubst ρ).tsubst σ2
  let φ' := φ.dsubst ρ
  let RT := SplitElPer S l t1
  have ht' : ∀ {m : Nat} (ψ : DSub m k), CofSat ψ φ' →
      (UnivPer S l).rel ψ (t1.dsubst ψ) (t2.dsubst ψ) := fun ψ hψ => by
    rw [cofSat_dsubst] at hψ
    have h0 := ht (faceSat_cons hψ (faceSat_mono ψ hΦ)) (ctxRel_res ψ hΓ)
      (semTyAt_u (l := l + 1) (Nat.lt_succ_self l))
    obtain ⟨R, hR⟩ := h0
    rw [← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm, ← Tm.tsubst_dsubst_comm] at hR
    exact ⟨R, hR⟩
  have hG : ∀ {m : Nat} (ψ : DSub m k), CofSat ψ φ' →
      SemTyAt S l ((Ty.el t1).dsubst ψ) ((Ty.el t2).dsubst ψ) (RT.res ψ) := fun ψ hψ => by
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

private theorem tyEqOk_el_lift {S : Sig} {d n l : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {a : Tm d n} (ha : TermOk S Φ Γ a (.u l)) :
    TyEqOk S Φ Γ (.el (.lift a)) (.el a) := by
  obtain ⟨lE, hE⟩ := tyEqOk_el ha
  refine ⟨lE, fun hΦ hΓ => ?_⟩
  obtain ⟨R, hR⟩ := hE hΦ hΓ
  exact ⟨R, semTyAt_step_left hR fun _ => .el_lift _⟩

/-! ## 3. Core Term Typing, Eliminators, β/η & Partial Systems -/

private theorem termOk_var {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (x : Fin n) :
    TermOk S Φ Γ (.var x) (Γ.lookup x) := by
  intro k ρ σ1 σ2 _ hΓ l R hA
  obtain ⟨l', R', hA', hx⟩ := ctxRel_lookup hΓ x
  have h1 := semTyAt_mono (Nat.le_max_left l l') hA
  have h2 := semTyAt_mono (Nat.le_max_right l l') hA'
  have hEq : R = R' := semTyAt_unique_left h1 h2
  subst hEq; exact hx

private theorem termOk_const {S_top S : Sig} (hPref : SigPrefix S S_top) (hSigOk : SigOk S_top S)
    {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {c : DeclId} {decl : Decl}
    (hlook : S.lookup c = some decl) :
    TermOk S_top Φ Γ (.const c) decl.ty.closedShift := by
  intro k ρ σ1 σ2 _ _ l R hA
  obtain ⟨_, body, hkind, hbody⟩ := hSigOk c decl hlook
  have htop : S_top.lookup c = some decl := hPref c decl hlook
  rw [ty_eval_closedShift, ty_eval_closedShift] at hA
  have hA0 : SemTyAt S_top l ((decl.ty.dsubst (DSub.closed (d := k))).tsubst TSub.id)
      ((decl.ty.dsubst (DSub.closed (d := k))).tsubst TSub.id) R := by
    rwa [ty_closedShift_dsubst0]
  have hb := hbody (k := k) (ρ := DSub.closed) (σ1 := TSub.id) (σ2 := TSub.id) (faceSat_nil _) trivial hA0
  rw [tm_closedShift_dsubst0] at hb
  have hStep : ∀ {m : Nat} (τ : DSub m k), Steps S_top ((Tm.const c).dsubst τ) (body.closedShift.dsubst τ) := by
    intro m τ
    rcases hkind with hdef | hopq
    · have hdecl : decl = ⟨decl.ty, .defDecl body⟩ := by cases decl; cases hdef; rfl
      rw [hdecl] at htop
      simpa only [Tm.dsubst, Tm.closedShift_dsubst] using Steps.single (Step.const_def htop)
    · have hdecl : decl = ⟨decl.ty, .opaqueDecl body⟩ := by cases decl; cases hopq; rfl
      rw [hdecl] at htop
      simpa only [Tm.dsubst, Tm.closedShift_dsubst] using Steps.single (Step.const_opaque htop)
  exact (semTyAt_valid hA).coh_exp_step_both hb hStep hStep

private theorem tmEqOk_const_delta {S_top S : Sig} (hPref : SigPrefix S S_top) (hSigOk : SigOk S_top S)
    {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {c : DeclId} {A : Ty 0 0} {body : Tm 0 0}
    (hlook : S.lookup c = some ⟨A, .defDecl body⟩) :
    TmEqOk S_top Φ Γ (.const c) body.closedShift A.closedShift := by
  intro k ρ σ1 σ2 _ _ l R hA
  obtain ⟨_, body', hkind, hbody⟩ := hSigOk c ⟨A, .defDecl body⟩ hlook
  have hbeq : body' = body := by rcases hkind with h | h <;> cases h; rfl
  subst hbeq
  have htop : S_top.lookup c = some ⟨A, .defDecl body'⟩ := hPref c _ hlook
  rw [ty_eval_closedShift, ty_eval_closedShift] at hA
  have hA0 : SemTyAt S_top l ((A.dsubst (DSub.closed (d := k))).tsubst TSub.id)
      ((A.dsubst (DSub.closed (d := k))).tsubst TSub.id) R := by
    rwa [ty_closedShift_dsubst0]
  have hb := hbody (k := k) (ρ := DSub.closed) (σ1 := TSub.id) (σ2 := TSub.id) (faceSat_nil _) trivial hA0
  rw [tm_closedShift_dsubst0] at hb
  simp only [Tm.dsubst, Tm.tsubst, tm_eval_closedShift]
  refine (semTyAt_valid hA).coh_exp_step_left hb fun τ => ?_
  simpa only [Tm.dsubst, Tm.closedShift_dsubst] using Steps.single (Step.const_def htop)

private theorem tmEqOk_ann_beta {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t : Tm d n} {A : Ty d n} (ht : TermOk S Φ Γ t A) :
    TmEqOk S Φ Γ (.ann t A) t A := by
  intro k ρ σ1 σ2 hΦ hΓ l R hA
  exact (semTyAt_valid hA).coh_exp_step_left (ht hΦ hΓ hA) fun _ => Steps.single (.ann _ _)

private theorem tmEqOk_ann_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t t' : Tm d n} {A A' : Ty d n} (ht : TmEqOk S Φ Γ t t' A) :
    TmEqOk S Φ Γ (.ann t A) (.ann t' A') A := by
  intro k ρ σ1 σ2 hΦ hΓ l R hA
  exact (semTyAt_valid hA).coh_exp_step_both (ht hΦ hΓ hA)
    (fun _ => Steps.single (.ann _ _)) (fun _ => Steps.single (.ann _ _))

private theorem termOk_tt {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} :
    TermOk S Φ Γ .tt .unit := by
  intro k ρ σ1 σ2 _ _ l R hA
  have hEq : R = UnitPer S := semTyAt_unique_left hA semTyAt_unit
  subst hEq; exact fun {_} _ => ⟨.refl, .refl⟩

private theorem tmEqOk_unit_eta {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t u : Tm d n} (ht : TermOk S Φ Γ t .unit) (hu : TermOk S Φ Γ u .unit) :
    TmEqOk S Φ Γ t u .unit := by
  intro k ρ σ1 σ2 hΦ hΓ l R hA
  have hEq : R = UnitPer S := semTyAt_unique_left hA semTyAt_unit
  subst hEq
  have ht' : (UnitPer S).rel DSub.id ((t.dsubst ρ).tsubst σ1) ((t.dsubst ρ).tsubst σ1) :=
    ht hΦ (ctxRel_refl_left hΓ) (semTyAt_unit (l := 0))
  have hu' : (UnitPer S).rel DSub.id ((u.dsubst ρ).tsubst σ2) ((u.dsubst ρ).tsubst σ2) :=
    hu hΦ (ctxRel_refl_right hΓ) (semTyAt_unit (l := 0))
  exact fun {_} τ => ⟨(ht' τ).1, (hu' τ).2⟩

private theorem termOk_true {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} :
    TermOk S Φ Γ .true .bool := by
  intro k ρ σ1 σ2 _ _ l R hA
  have hEq : R = BoolPer S := semTyAt_unique_left hA semTyAt_bool
  subst hEq; exact Or.inl fun _ => ⟨.refl, .refl⟩

private theorem termOk_false {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} :
    TermOk S Φ Γ .false .bool := by
  intro k ρ σ1 σ2 _ _ l R hA
  have hEq : R = BoolPer S := semTyAt_unique_left hA semTyAt_bool
  subst hEq; exact Or.inr fun _ => ⟨.refl, .refl⟩

private theorem termOk_zero {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} :
    TermOk S Φ Γ .zero .nat := by
  intro k ρ σ1 σ2 _ _ l R hA
  have hEq : R = NatPer S := semTyAt_unique_left hA semTyAt_nat
  subst hEq; exact ⟨0, fun _ => ⟨.refl, .refl⟩⟩

private theorem tmEqOk_succ_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t t' : Tm d n} (ht : TmEqOk S Φ Γ t t' .nat) :
    TmEqOk S Φ Γ (.succ t) (.succ t') .nat := by
  intro k ρ σ1 σ2 hΦ hΓ l R hA
  have hEq : R = NatPer S := semTyAt_unique_left hA semTyAt_nat
  subst hEq
  obtain ⟨m, hm⟩ := ht hΦ hΓ (semTyAt_nat (l := 0))
  refine ⟨m + 1, fun τ => ⟨_, _, .refl, .refl, ?_⟩⟩
  have hres := (perValid_natPerN (S := S) m (d := k)).res τ hm
  cases m <;> exact fun {_} => hres

private theorem tmEqOk_emptyRec_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {C C' : Ty d (n + 1)} {t t' : Tm d n} (ht : TmEqOk S Φ Γ t t' .empty) :
    TmEqOk S Φ Γ (.emptyRec C t) (.emptyRec C' t') (C.tsubst1 t) := by
  intro k ρ σ1 σ2 hΦ hΓ _ _ _
  exact False.elim (ht hΦ hΓ (semTyAt_empty (l := 0)))

private theorem tmEqOk_boolRec_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {C C' : Ty d (n + 1)} {t t' u0 u0' u1 u1' : Tm d n}
    (hC : TyEqOk S Φ (.snoc Γ .bool) C C')
    (ht : TmEqOk S Φ Γ t t' .bool)
    (hu0 : TmEqOk S Φ Γ u0 u0' (C.tsubst1 .true))
    (hu1 : TmEqOk S Φ Γ u1 u1' (C.tsubst1 .false)) :
    TmEqOk S Φ Γ (.boolRec C t u0 u1) (.boolRec C' t' u0' u1') (C.tsubst1 t) := by
  have hCC := tyEqOk_refl_left hC
  obtain ⟨lC, hCC⟩ := hCC
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  have hRv := semTyAt_valid hR
  have hbool := ht hΦ hΓ (semTyAt_bool (l := 0))
  rcases hbool with hT | hF
  · have htTrue : (BoolPer S).rel DSub.id ((t.dsubst ρ).tsubst σ1) .true :=
      Or.inl fun τ => ⟨(hT τ).1, .refl⟩
    have hCT : ∃ RT, SemTyAt S lC (((C.tsubst1 .true).dsubst ρ).tsubst σ1)
        (((C.tsubst1 .true).dsubst ρ).tsubst σ2) RT := by
      obtain ⟨RT, hRT⟩ := hCC hΦ (ctxRel_snoc_ext hΓ (semTyAt_bool (l := 0)) (a1 := .true) (a2 := .true)
        (Or.inl fun _ => ⟨.refl, .refl⟩))
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRT
      refine ⟨RT, ?_⟩
      simpa only [ty_eval_tsubst1, Tm.dsubst, Tm.tsubst] using hRT
    obtain ⟨RT, hRT⟩ := hCT
    obtain ⟨Rmid, hRmid⟩ := hCC hΦ (ctxRel_snoc_ext (ctxRel_refl_left hΓ) (semTyAt_bool (l := 0)) htTrue)
    rw [ty_tsubst_cons, ty_tsubst_cons, ← ty_eval_tsubst1] at hRmid
    have hEq1 : R = Rmid := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lC) hR)
      (semTyAt_mono (Nat.le_max_right l lC) hRmid)
    have hEq2 : Rmid = RT := semTyAt_unique_mid hRmid (by simpa only [ty_eval_tsubst1, Tm.dsubst, Tm.tsubst] using hRT)
    subst hEq1; subst hEq2
    have hu := hu0 hΦ hΓ hRT
    refine hRv.coh_exp hu fun τ => ⟨((u0.dsubst ρ).tsubst σ1).dsubst τ,
      ((u0'.dsubst ρ).tsubst σ2).dsubst τ, ?_, ?_, hRv.res τ (hRv.refl_left hu), hRv.res τ (hRv.refl_right hu)⟩
    · simp only [Tm.dsubst, Tm.tsubst]
      exact (steps_boolRec (hT τ).1).trans (Steps.single (.boolRec_true _ _ _))
    · simp only [Tm.dsubst, Tm.tsubst]
      exact (steps_boolRec (hT τ).2).trans (Steps.single (.boolRec_true _ _ _))
  · have htFalse : (BoolPer S).rel DSub.id ((t.dsubst ρ).tsubst σ1) .false :=
      Or.inr fun τ => ⟨(hF τ).1, .refl⟩
    have hCF : ∃ RF, SemTyAt S lC (((C.tsubst1 .false).dsubst ρ).tsubst σ1)
        (((C.tsubst1 .false).dsubst ρ).tsubst σ2) RF := by
      obtain ⟨RF, hRF⟩ := hCC hΦ (ctxRel_snoc_ext hΓ (semTyAt_bool (l := 0)) (a1 := .false) (a2 := .false)
        (Or.inr fun _ => ⟨.refl, .refl⟩))
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRF
      refine ⟨RF, ?_⟩
      simpa only [ty_eval_tsubst1, Tm.dsubst, Tm.tsubst] using hRF
    obtain ⟨RF, hRF⟩ := hCF
    obtain ⟨Rmid, hRmid⟩ := hCC hΦ (ctxRel_snoc_ext (ctxRel_refl_left hΓ) (semTyAt_bool (l := 0)) htFalse)
    rw [ty_tsubst_cons, ty_tsubst_cons, ← ty_eval_tsubst1] at hRmid
    have hEq1 : R = Rmid := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lC) hR)
      (semTyAt_mono (Nat.le_max_right l lC) hRmid)
    have hEq2 : Rmid = RF := semTyAt_unique_mid hRmid (by simpa only [ty_eval_tsubst1, Tm.dsubst, Tm.tsubst] using hRF)
    subst hEq1; subst hEq2
    have hu := hu1 hΦ hΓ hRF
    refine hRv.coh_exp hu fun τ => ⟨((u1.dsubst ρ).tsubst σ1).dsubst τ,
      ((u1'.dsubst ρ).tsubst σ2).dsubst τ, ?_, ?_, hRv.res τ (hRv.refl_left hu), hRv.res τ (hRv.refl_right hu)⟩
    · simp only [Tm.dsubst, Tm.tsubst]
      exact (steps_boolRec (hF τ).1).trans (Steps.single (.boolRec_false _ _ _))
    · simp only [Tm.dsubst, Tm.tsubst]
      exact (steps_boolRec (hF τ).2).trans (Steps.single (.boolRec_false _ _ _))

private theorem tmEqOk_boolRec_true {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {C : Ty d (n + 1)} {u0 u1 : Tm d n} (hu0 : TermOk S Φ Γ u0 (C.tsubst1 .true)) :
    TmEqOk S Φ Γ (.boolRec C .true u0 u1) u0 (C.tsubst1 .true) := by
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  exact (semTyAt_valid hR).coh_exp_step_left (hu0 hΦ hΓ hR) fun _ => Steps.single (.boolRec_true _ _ _)

private theorem tmEqOk_boolRec_false {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {C : Ty d (n + 1)} {u0 u1 : Tm d n} (hu1 : TermOk S Φ Γ u1 (C.tsubst1 .false)) :
    TmEqOk S Φ Γ (.boolRec C .false u0 u1) u1 (C.tsubst1 .false) := by
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  exact (semTyAt_valid hR).coh_exp_step_left (hu1 hΦ hΓ hR) fun _ => Steps.single (.boolRec_false _ _ _)

/-- Closed canonical numeral `n : Nat` at open dimension `d`. -/
private def numTm {d : Nat} : Nat → Tm d 0
  | 0 => .zero
  | m + 1 => .succ (numTm m)

private theorem numTm_dsubst {m k : Nat} (τ : DSub m k) : ∀ n : Nat, (numTm n).dsubst τ = numTm n
  | 0 => rfl
  | n + 1 => congrArg Tm.succ (numTm_dsubst τ n)

private theorem numTm_natPerN {S : Sig} : ∀ (n : Nat) {d k : Nat} {ψ : DSub k d},
    (NatPerN S n).rel ψ (numTm n) (numTm n)
  | 0, _, _, _ => fun τ => by rw [numTm_dsubst]; exact ⟨.refl, .refl⟩
  | n + 1, _, _, _ => fun τ => by
      rw [numTm_dsubst]
      exact ⟨numTm n, numTm n, .refl, .refl, numTm_natPerN n⟩

/-- Key property of `NatPerN S n`: every `NatPerN S n` is a subsingleton PER
    (any two terms evaluating to numeral `n` are related at every restriction). -/
private theorem natPerN_subsingleton {S : Sig} :
    ∀ (n : Nat) {d1 d2 d3 k : Nat} {ψ1 : DSub k d1} {ψ2 : DSub k d2} {ψ3 : DSub k d3}
      {u1 u2 : Tm k 0},
      (NatPerN S n).rel ψ1 u1 u1 → (NatPerN S n).rel ψ2 u2 u2 → (NatPerN S n).rel ψ3 u1 u2
  | 0, _, _, _, _, _, _, _, _, _, h1, h2 => fun τ => ⟨(h1 τ).1, (h2 τ).1⟩
  | n + 1, _, _, _, _, _, _, _, _, _, h1, h2 => fun τ => by
      obtain ⟨v1, _, hs1, _, hv1⟩ := h1 τ
      obtain ⟨v2, _, hs2, _, hv2⟩ := h2 τ
      have hv1' := (perValid_natPerN (S := S) n (d := _)).refl_left hv1
      have hv2' := (perValid_natPerN (S := S) n (d := _)).refl_left hv2
      exact ⟨v1, v2, hs1, hs2, natPerN_subsingleton n hv1' hv2'⟩

private theorem tmEqOk_natRec_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {C C' : Ty d (n + 1)} {z z' : Tm d n} {s s' : Tm d (n + 2)} {t t' : Tm d n}
    (hC : TyOk S Φ (.snoc Γ .nat) C)
    (hz : TmEqOk S Φ Γ z z' (C.tsubst1 .zero))
    (hs : TmEqOk S Φ (.snoc (.snoc Γ .nat) C) s s' (C.tsubst TSub.natStep))
    (ht : TmEqOk S Φ Γ t t' .nat) :
    TmEqOk S Φ Γ (.natRec C z s t) (.natRec C' z' s' t') (C.tsubst1 t) := by
  obtain ⟨lC, hC⟩ := hC
  have hInd : ∀ (m : Nat) {C_l C_r : Ty d (n + 1)} {z z' : Tm d n} {s s' : Tm d (n + 2)},
      TmEqOk S Φ Γ z z' (C.tsubst1 .zero) →
      TmEqOk S Φ (.snoc (.snoc Γ .nat) C) s s' (C.tsubst TSub.natStep) →
      ∀ {k : Nat} {ρ : DSub k d} {σ1 σ2 : TSub k 0 n} {u1 u2 : Tm k 0},
        FaceSat ρ Φ → CtxRel S Γ ρ σ1 σ2 →
        (NatPerN S m (d := k)).rel DSub.id u1 u2 →
        ∀ {l : Nat} {Trhs : Ty k 0} {R : CubPer k},
          SemTyAt S l (((C.dsubst ρ).tsubst (TSub.lift σ1)).tsubst1 u1) Trhs R →
          R.rel DSub.id
            (.natRec ((C_l.dsubst ρ).tsubst (TSub.lift σ1)) ((z.dsubst ρ).tsubst σ1) ((s.dsubst ρ).tsubst (TSub.lift2 σ1)) u1)
            (.natRec ((C_r.dsubst ρ).tsubst (TSub.lift σ2)) ((z'.dsubst ρ).tsubst σ2) ((s'.dsubst ρ).tsubst (TSub.lift2 σ2)) u2) := by
    intro m
    induction m with
    | zero =>
      intro C_l C_r z z' s s' hz _ k ρ σ1 σ2 u1 u2 hΦ hΓ hu l Trhs R hR
      have hRv := semTyAt_valid hR
      have hu0 : (NatPer S).rel DSub.id u1 .zero := ⟨0, fun τ => ⟨(hu τ).1, .refl⟩⟩
      obtain ⟨RZ, hRZ⟩ := hC hΦ (ctxRel_snoc_ext hΓ (semTyAt_nat (l := 0)) (a1 := .zero) (a2 := .zero)
        ⟨0, fun _ => ⟨.refl, .refl⟩⟩)
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRZ
      obtain ⟨Rmid, hRmid⟩ := hC hΦ (ctxRel_snoc_ext (ctxRel_refl_left hΓ) (semTyAt_nat (l := 0)) hu0)
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRmid
      have hEq1 : R = Rmid := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lC) hR)
        (semTyAt_mono (Nat.le_max_right l lC) hRmid)
      have hEq2 : Rmid = RZ := semTyAt_unique_mid hRmid hRZ
      subst hEq1; subst hEq2
      have hz' := hz hΦ hΓ (by simpa only [ty_eval_tsubst1, Tm.dsubst, Tm.tsubst] using hRZ)
      refine hRv.coh_exp hz' fun τ => ⟨((z.dsubst ρ).tsubst σ1).dsubst τ,
        ((z'.dsubst ρ).tsubst σ2).dsubst τ, ?_, ?_, hRv.res τ (hRv.refl_left hz'), hRv.res τ (hRv.refl_right hz')⟩
      · simp only [Tm.dsubst]
        exact (steps_natRec (hu τ).1).trans (Steps.single (.natRec_zero _ _ _))
      · simp only [Tm.dsubst]
        exact (steps_natRec (hu τ).2).trans (Steps.single (.natRec_zero _ _ _))
    | succ m ih =>
      intro C_l C_r z z' s s' hz hs k ρ σ1 σ2 u1 u2 hΦ hΓ hu l Trhs R hR
      have hRv := semTyAt_valid hR
      let C1 := (C_l.dsubst ρ).tsubst (TSub.lift σ1)
      let C2 := (C_r.dsubst ρ).tsubst (TSub.lift σ2)
      let z1 := (z.dsubst ρ).tsubst σ1
      let z2 := (z'.dsubst ρ).tsubst σ2
      let s1 := (s.dsubst ρ).tsubst (TSub.lift2 σ1)
      let s2 := (s'.dsubst ρ).tsubst (TSub.lift2 σ2)
      let rec1 := Tm.natRec C1 z1 s1 (numTm m)
      let rec2 := Tm.natRec C2 z2 s2 (numTm m)
      let w1 := s1.tsubst2 (numTm m) rec1
      let w2 := s2.tsubst2 (numTm m) rec2
      have hNumM : (NatPerN S m (d := k)).rel DSub.id (numTm m) (numTm m) := numTm_natPerN m
      have hSuccNum : (NatPer S).rel DSub.id u1 (.succ (numTm m)) :=
        ⟨m + 1, natPerN_subsingleton (m + 1) (d1 := k) (d2 := k) (d3 := k)
          (ψ1 := DSub.id) (ψ2 := DSub.id) (ψ3 := DSub.id)
          ((perValid_natPerN (m + 1) (d := k)).refl_left (ψ := DSub.id) hu)
          (numTm_natPerN (m + 1) (d := k) (ψ := DSub.id))⟩
      obtain ⟨RCm, hRCm⟩ := hC hΦ (ctxRel_snoc_ext (A := .nat) hΓ (semTyAt_nat (l := 0)) ⟨m, hNumM⟩)
      have hRec : RCm.rel DSub.id rec1 rec2 := by
        rw [ty_tsubst_cons, ty_tsubst_cons] at hRCm
        exact ih hz hs hΦ hΓ hNumM hRCm
      have hΓ2 := ctxRel_snoc_ext (ctxRel_snoc_ext (A := .nat) hΓ (semTyAt_nat (l := 0)) ⟨m, hNumM⟩) hRCm hRec
      obtain ⟨Rmid, hRmid⟩ := hC hΦ (ctxRel_snoc_ext (A := .nat) (ctxRel_refl_left hΓ) (semTyAt_nat (l := 0)) hSuccNum)
      obtain ⟨Rstep, hRstep⟩ := hC hΦ (ctxRel_snoc_ext (A := .nat) hΓ (semTyAt_nat (l := 0)) ⟨m + 1, numTm_natPerN (m + 1) (d := k) (ψ := DSub.id)⟩)
      rw [ty_tsubst_cons, ty_tsubst_cons] at hRmid hRstep
      have hEq1 : R = Rmid := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lC) hR)
        (semTyAt_mono (Nat.le_max_right l lC) hRmid)
      have hEq2 : Rmid = Rstep := semTyAt_unique_mid hRmid hRstep
      subst hEq1; subst hEq2
      have hNatStepEq : ∀ {p : Nat} (ρ' : DSub p d) (σ' : TSub p 0 n) (a b : Tm p 0),
          ((C.tsubst TSub.natStep).dsubst ρ').tsubst (tsubCons b (tsubCons a σ')) =
          ((C.dsubst ρ').tsubst (TSub.lift σ')).tsubst1 (.succ a) := by
        intro p ρ' σ' a b
        rw [Ty.tsubst_dsubst_comm, TSub.natStep_dsubst, ty_tsubst_cons2, Ty.natStep_tsubst,
          Ty.tsubst2, Ty.tsubst_comp, TSub.pair2_natStep, Ty.tsubst1]
      have hw12 : R.rel DSub.id w1 w2 := by
        have hSt : SemTyAt S lC
            (((C.tsubst TSub.natStep).dsubst ρ).tsubst (tsubCons rec1 (tsubCons (numTm m) σ1)))
            (((C.tsubst TSub.natStep).dsubst ρ).tsubst (tsubCons rec2 (tsubCons (numTm m) σ2))) R := by
          rw [hNatStepEq, hNatStepEq]; exact hRstep
        have h0 := hs hΦ hΓ2 hSt
        rwa [tm_tsubst_cons2, tm_tsubst_cons2] at h0
      refine hRv.coh_exp hw12 fun {p} τ => ?_
      obtain ⟨v1, v2, hs1, hs2, hv12⟩ := hu τ
      have hv1 : (NatPerN S m (d := p)).rel DSub.id v1 (numTm m) :=
        natPerN_subsingleton m ((perValid_natPerN m).refl_left hv12) (numTm_natPerN m (d := p) (ψ := DSub.id))
      have hv2 : (NatPerN S m (d := p)).rel DSub.id v2 (numTm m) :=
        natPerN_subsingleton m ((perValid_natPerN m).refl_right hv12) (numTm_natPerN m (d := p) (ψ := DSub.id))
      have hv1s : (NatPer S).rel DSub.id (.succ v1) (.succ (numTm m)) :=
        ⟨m + 1, fun η => ⟨v1.dsubst η, numTm m, .refl, by simp only [Tm.dsubst, numTm_dsubst]; exact .refl, by
          have hres := (perValid_natPerN (S := S) m (d := p)).res η hv1
          rw [numTm_dsubst] at hres
          cases m <;> exact fun {_} => hres⟩⟩
      have hv2s : (NatPer S).rel DSub.id (.succ v2) (.succ (numTm m)) :=
        ⟨m + 1, fun η => ⟨v2.dsubst η, numTm m, .refl, by simp only [Tm.dsubst, numTm_dsubst]; exact .refl, by
          have hres := (perValid_natPerN (S := S) m (d := p)).res η hv2
          rw [numTm_dsubst] at hres
          cases m <;> exact fun {_} => hres⟩⟩
      have hΦτ := faceSat_mono τ hΦ
      have hΓτ := ctxRel_res τ hΓ
      have hStepτ : SemTyAt S lC
          (((C.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ1))).tsubst1 (.succ (numTm m)))
          (((C.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ2))).tsubst1 (.succ (numTm m)))
          (R.res τ) := by
        have h0 := semTyAt_dsubst τ hRstep
        rw [Ty.tsubst1_dsubst, Ty.tsubst1_dsubst, Ty.tsubst_dsubst_comm, Ty.tsubst_dsubst_comm,
          Ty.dsubst_comp, TSub.dsubst_lift, TSub.dsubst_lift] at h0
        simpa only [numTm, Tm.dsubst, numTm_dsubst] using h0
      have hEval1 : ∀ (X : Ty d (n + 1)), (X.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ1)) =
          ((X.dsubst ρ).tsubst (TSub.lift σ1)).dsubst τ := fun X => by
        rw [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift]
      have hEval2 : ∀ (X : Ty d (n + 1)), (X.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ2)) =
          ((X.dsubst ρ).tsubst (TSub.lift σ2)).dsubst τ := fun X => by
        rw [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift]
      -- Left branch: `s1[τ][v1, natRec ... v1] ~ w1[τ]`
      have hΓ1τ := ctxRel_refl_left hΓτ
      obtain ⟨R1v, hR1v⟩ := hC hΦτ (ctxRel_snoc_ext (A := .nat) hΓ1τ (semTyAt_nat (l := 0)) ⟨m, hv1⟩)
      have hRec1v : R1v.rel DSub.id
          (.natRec (C1.dsubst τ) (z1.dsubst τ) (s1.dsubst τ) v1) (rec1.dsubst τ) := by
        have h0 := ih (C_l := C_l) (C_r := C_l) (tmEqOk_refl_left hz) (tmEqOk_refl_left hs)
          hΦτ hΓ1τ hv1 (by rwa [ty_tsubst_cons, ty_tsubst_cons] at hR1v)
        rw [hEval1 C_l, ← TSub.dsubst_lift2, ← Tm.dsubst_comp, ← Tm.dsubst_comp,
          ← Tm.tsubst_dsubst_comm, ← Tm.tsubst_dsubst_comm] at h0
        simpa only [rec1, Tm.dsubst, numTm_dsubst] using h0
      obtain ⟨R1s, hR1s⟩ := hC hΦτ (ctxRel_snoc_ext (A := .nat) hΓ1τ (semTyAt_nat (l := 0)) hv1s)
      rw [ty_tsubst_cons, ty_tsubst_cons] at hR1s
      have hR1sEq : R1s = R.res τ := semTyAt_unique_mid hR1s hStepτ
      subst hR1sEq
      have hΓ1v2 := ctxRel_snoc_ext (ctxRel_snoc_ext (A := .nat) hΓ1τ (semTyAt_nat (l := 0)) ⟨m, hv1⟩) hR1v hRec1v
      have hLeftRel : R.rel τ ((s1.dsubst τ).tsubst2 v1 (.natRec (C1.dsubst τ) (z1.dsubst τ) (s1.dsubst τ) v1))
          (w1.dsubst τ) := by
        have h0 := (tmEqOk_refl_left hs) hΦτ hΓ1v2 (by rw [hNatStepEq, hNatStepEq]; exact hR1s)
        rw [tm_tsubst_cons2, tm_tsubst_cons2, ← TSub.dsubst_lift2, ← Tm.dsubst_comp,
          ← Tm.tsubst_dsubst_comm] at h0
        simpa only [CubPer.res_rel, DSub.id_comp, w1, Tm.tsubst2_dsubst, numTm_dsubst] using h0
      -- Right branch: `s2[τ][v2, natRec ... v2] ~ w2[τ]`
      have hΓ2τ := ctxRel_refl_right hΓτ
      obtain ⟨R2v, hR2v⟩ := hC hΦτ (ctxRel_snoc_ext (A := .nat) hΓ2τ (semTyAt_nat (l := 0)) ⟨m, hv2⟩)
      have hRec2v : R2v.rel DSub.id
          (.natRec (C2.dsubst τ) (z2.dsubst τ) (s2.dsubst τ) v2) (rec2.dsubst τ) := by
        have h0 := ih (C_l := C_r) (C_r := C_r) (tmEqOk_refl_right hz) (tmEqOk_refl_right hs)
          hΦτ hΓ2τ hv2 (by rwa [ty_tsubst_cons, ty_tsubst_cons] at hR2v)
        rw [hEval2 C_r, ← TSub.dsubst_lift2, ← Tm.dsubst_comp, ← Tm.dsubst_comp,
          ← Tm.tsubst_dsubst_comm, ← Tm.tsubst_dsubst_comm] at h0
        simpa only [rec2, Tm.dsubst, numTm_dsubst] using h0
      obtain ⟨R2s, hR2s⟩ := hC hΦτ (ctxRel_snoc_ext (A := .nat) hΓ2τ (semTyAt_nat (l := 0)) hv2s)
      rw [ty_tsubst_cons, ty_tsubst_cons] at hR2s
      have hR2sEq : R2s = R.res τ := semTyAt_unique_right hR2s hStepτ
      subst hR2sEq
      have hΓ2v2 := ctxRel_snoc_ext (ctxRel_snoc_ext (A := .nat) hΓ2τ (semTyAt_nat (l := 0)) ⟨m, hv2⟩) hR2v hRec2v
      have hRightRel : R.rel τ ((s2.dsubst τ).tsubst2 v2 (.natRec (C2.dsubst τ) (z2.dsubst τ) (s2.dsubst τ) v2))
          (w2.dsubst τ) := by
        have h0 := (tmEqOk_refl_right hs) hΦτ hΓ2v2 (by rw [hNatStepEq, hNatStepEq]; exact hR2s)
        rw [tm_tsubst_cons2, tm_tsubst_cons2, ← TSub.dsubst_lift2, ← Tm.dsubst_comp,
          ← Tm.tsubst_dsubst_comm] at h0
        simpa only [CubPer.res_rel, DSub.id_comp, w2, Tm.tsubst2_dsubst, numTm_dsubst] using h0
      exact ⟨(s1.dsubst τ).tsubst2 v1 (.natRec (C1.dsubst τ) (z1.dsubst τ) (s1.dsubst τ) v1),
        (s2.dsubst τ).tsubst2 v2 (.natRec (C2.dsubst τ) (z2.dsubst τ) (s2.dsubst τ) v2),
        (steps_natRec hs1).trans (Steps.single (.natRec_succ _ _ _ _)),
        (steps_natRec hs2).trans (Steps.single (.natRec_succ _ _ _ _)),
        hLeftRel, hRightRel⟩
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨m, hm⟩ := ht hΦ hΓ (semTyAt_nat (l := 0))
  rw [ty_eval_tsubst1, ty_eval_tsubst1] at hR
  exact hInd m hz hs hΦ hΓ hm hR

private theorem tmEqOk_natRec_zero {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {C : Ty d (n + 1)} {z : Tm d n} {s : Tm d (n + 2)}
    (hz : TermOk S Φ Γ z (C.tsubst1 .zero)) :
    TmEqOk S Φ Γ (.natRec C z s .zero) z (C.tsubst1 .zero) := by
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  exact (semTyAt_valid hR).coh_exp_step_left (hz hΦ hΓ hR) fun _ => Steps.single (.natRec_zero _ _ _)

private theorem tmEqOk_natRec_succ {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {C : Ty d (n + 1)} {z : Tm d n} {s : Tm d (n + 2)} {t : Tm d n}
    (hC : TyOk S Φ (.snoc Γ .nat) C)
    (hz : TermOk S Φ Γ z (C.tsubst1 .zero))
    (hs : TermOk S Φ (.snoc (.snoc Γ .nat) C) s (C.tsubst TSub.natStep))
    (ht : TermOk S Φ Γ t .nat) :
    TmEqOk S Φ Γ (.natRec C z s (.succ t)) (s.tsubst2 t (.natRec C z s t)) (C.tsubst1 (.succ t)) := by
  have hRec : TermOk S Φ Γ (.natRec C z s t) (C.tsubst1 t) := tmEqOk_natRec_cong hC hz hs ht
  obtain ⟨lC, hC⟩ := hC
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  have ht' := ht hΦ hΓ (semTyAt_nat (l := 0))
  obtain ⟨RCt, hRCt⟩ := hC hΦ (ctxRel_snoc_ext (A := .nat) hΓ (semTyAt_nat (l := 0)) ht')
  rw [ty_tsubst_cons, ty_tsubst_cons, ← ty_eval_tsubst1, ← ty_eval_tsubst1] at hRCt
  have hRec' := hRec hΦ hΓ hRCt
  have hΓ2 := ctxRel_snoc_ext (ctxRel_snoc_ext (A := .nat) hΓ (semTyAt_nat (l := 0)) ht')
    (by rwa [ty_eval_tsubst1, ty_eval_tsubst1, ← ty_tsubst_cons, ← ty_tsubst_cons] at hRCt) hRec'
  have hSt : SemTyAt S l
      (((C.tsubst TSub.natStep).dsubst ρ).tsubst (tsubCons ((Tm.natRec C z s t).dsubst ρ |>.tsubst σ1)
        (tsubCons ((t.dsubst ρ).tsubst σ1) σ1)))
      (((C.tsubst TSub.natStep).dsubst ρ).tsubst (tsubCons ((Tm.natRec C z s t).dsubst ρ |>.tsubst σ2)
        (tsubCons ((t.dsubst ρ).tsubst σ2) σ2))) R := by
    have hEq : ∀ (σ : TSub k 0 n) (b : Tm k 0),
        ((C.tsubst TSub.natStep).dsubst ρ).tsubst (tsubCons b (tsubCons ((t.dsubst ρ).tsubst σ) σ)) =
        (((C.tsubst1 (.succ t)).dsubst ρ).tsubst σ) := fun σ b => by
      rw [Ty.tsubst_dsubst_comm, TSub.natStep_dsubst, ty_tsubst_cons2, Ty.natStep_tsubst,
        Ty.tsubst2, Ty.tsubst_comp, TSub.pair2_natStep, Ty.tsubst1, ty_eval_tsubst1]
      rfl
    rwa [hEq, hEq]
  have hs' := hs hΦ hΓ2 hSt
  rw [tm_tsubst_cons2, tm_tsubst_cons2] at hs'
  have hRhs : ((s.tsubst2 t (.natRec C z s t)).dsubst ρ).tsubst σ2 =
      ((s.dsubst ρ).tsubst (TSub.lift2 σ2)).tsubst2 ((t.dsubst ρ).tsubst σ2)
        (((Tm.natRec C z s t).dsubst ρ).tsubst σ2) := by
    rw [Tm.tsubst2_dsubst, Tm.tsubst2_tsubst]
  rw [hRhs]
  refine (semTyAt_valid hR).coh_exp_step_left hs' fun τ => ?_
  simp only [Tm.dsubst, Tm.tsubst, Tm.tsubst2_dsubst]
  exact Steps.single (.natRec_succ _ _ _ _)

private theorem tmEqOk_inl_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B : Ty d n} {t t' : Tm d n} (ht : TmEqOk S Φ Γ t t' A) :
    TmEqOk S Φ Γ (.inl t) (.inl t') (.sum A B) := by
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨RA, RB, hA, _, hEq⟩ := semTyAt_sum_inj hR
  subst hEq
  have ha := ht hΦ hΓ hA
  have hAv := semTyAt_valid hA
  exact Or.inl ⟨_, _, ha, fun τ => ⟨_, _, .refl, .refl, hAv.res τ (hAv.refl_left ha), hAv.res τ (hAv.refl_right ha)⟩⟩

private theorem tmEqOk_inr_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B : Ty d n} {u u' : Tm d n} (hu : TmEqOk S Φ Γ u u' B) :
    TmEqOk S Φ Γ (.inr u) (.inr u') (.sum A B) := by
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨RA, RB, _, hB, hEq⟩ := semTyAt_sum_inj hR
  subst hEq
  have hb := hu hΦ hΓ hB
  have hBv := semTyAt_valid hB
  exact Or.inr ⟨_, _, hb, fun τ => ⟨_, _, .refl, .refl, hBv.res τ (hBv.refl_left hb), hBv.res τ (hBv.refl_right hb)⟩⟩

private theorem tmEqOk_sumRec_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B : Ty d n} {C C' : Ty d (n + 1)} {u u' v v' : Tm d (n + 1)} {t t' : Tm d n}
    (hA : TyOk S Φ Γ A) (hB : TyOk S Φ Γ B)
    (hC : TyOk S Φ (.snoc Γ (.sum A B)) C)
    (hu : TmEqOk S Φ (.snoc Γ A) u u' (C.tsubst TSub.inlSub))
    (hv : TmEqOk S Φ (.snoc Γ B) v v' (C.tsubst TSub.inrSub))
    (ht : TmEqOk S Φ Γ t t' (.sum A B)) :
    TmEqOk S Φ Γ (.sumRec C u v t) (.sumRec C' u' v' t') (C.tsubst1 t) := by
  obtain ⟨lA, hA⟩ := hA
  obtain ⟨lB, hB⟩ := hB
  obtain ⟨lC, hC⟩ := hC
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  have hRv := semTyAt_valid hR
  obtain ⟨RA, hRA⟩ := hA hΦ hΓ
  obtain ⟨RB, hRB⟩ := hB hΦ hΓ
  have hAv := semTyAt_valid hRA
  have hBv := semTyAt_valid hRB
  have hSum := semTyAt_sum (semTyAt_mono (Nat.le_max_left lA lB) hRA)
    (semTyAt_mono (Nat.le_max_right lA lB) hRB)
  have ht' := ht hΦ hΓ hSum
  rcases ht' with ⟨a1, a2, ha12, hst⟩ | ⟨b1, b2, hb12, hst⟩
  · have htInl : (SumPer S RA RB).rel DSub.id ((t.dsubst ρ).tsubst σ1) (.inl a1) :=
      Or.inl ⟨a1, a1, hAv.refl_left ha12, fun τ => by
        obtain ⟨w1, _, hs1, _, hw1, _⟩ := hst τ
        exact ⟨w1, a1.dsubst τ, hs1, .refl, hw1, hAv.res τ (hAv.refl_left ha12)⟩⟩
    have hInl12 : (SumPer S RA RB).rel DSub.id (.inl a1) (.inl a2) :=
      Or.inl ⟨a1, a2, ha12, fun τ => ⟨a1.dsubst τ, a2.dsubst τ, .refl, .refl,
        hAv.res τ (hAv.refl_left ha12), hAv.res τ (hAv.refl_right ha12)⟩⟩
    obtain ⟨Rmid, hRmid⟩ := hC hΦ (ctxRel_snoc_ext (ctxRel_refl_left hΓ) (semTyAt_refl_left hSum) htInl)
    obtain ⟨Rinl, hRinl⟩ := hC hΦ (ctxRel_snoc_ext hΓ hSum hInl12)
    rw [ty_tsubst_cons, ty_tsubst_cons] at hRmid hRinl
    rw [ty_eval_tsubst1, ty_eval_tsubst1] at hR
    have hEq1 : R = Rmid := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lC) hR)
      (semTyAt_mono (Nat.le_max_right l lC) hRmid)
    have hEq2 : Rmid = Rinl := semTyAt_unique_mid hRmid hRinl
    subst hEq1; subst hEq2
    have hInlEq : ∀ {p : Nat} (ρ' : DSub p d) (σ : TSub p 0 n) (a : Tm p 0),
        ((C.tsubst TSub.inlSub).dsubst ρ').tsubst (tsubCons a σ) =
        ((C.dsubst ρ').tsubst (TSub.lift σ)).tsubst1 (.inl a) := fun ρ' σ a => by
      rw [Ty.tsubst_dsubst_comm, TSub.inlSub_dsubst, ty_tsubst_cons, Ty.inlSub_tsubst,
        Ty.tsubst1, Ty.tsubst_comp, TSub.single_inlSub, Ty.tsubst1]
    have hu' := hu hΦ (ctxRel_snoc_ext hΓ hRA ha12) (by rw [hInlEq, hInlEq]; exact hRinl)
    rw [tm_tsubst_cons, tm_tsubst_cons] at hu'
    refine hRv.coh_exp hu' fun {p} τ => ?_
    obtain ⟨w1, w2, hs1, hs2, hw1, hw2⟩ := hst τ
    rw [DSub.comp_id] at hw1 hw2
    have hΦτ := faceSat_mono τ hΦ
    have hΓτ := ctxRel_res τ hΓ
    have hRinlτ : SemTyAt S lC
        (((C.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ1))).tsubst1 (.inl (a1.dsubst τ)))
        (((C.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ2))).tsubst1 (.inl (a2.dsubst τ)))
        (R.res τ) := by
      have h0 := semTyAt_dsubst τ hRinl
      rw [Ty.tsubst1_dsubst, Ty.tsubst1_dsubst] at h0
      simpa only [Tm.dsubst, Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift] using h0
    have hRAτ : SemTyAt S lA ((A.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1))
        ((A.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2)) (RA.res τ) := by
      have h0 := semTyAt_dsubst τ hRA; simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] using h0
    have hSumτ : SemTyAt S (max lA lB)
        (((Ty.sum A B).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1))
        (((Ty.sum A B).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2)) ((SumPer S RA RB).res τ) := by
      have h0 := semTyAt_dsubst τ hSum
      simpa only [Ty.dsubst, Ty.tsubst, Ty.tsubst_dsubst_comm, Ty.dsubst_comp] using h0
    have hw1' : (RA.res τ).rel DSub.id w1 (a1.dsubst τ) := by simpa only [CubPer.res_rel, DSub.id_comp] using hw1
    have hw2' : (RA.res τ).rel DSub.id w2 (a2.dsubst τ) := by simpa only [CubPer.res_rel, DSub.id_comp] using hw2
    have hInlW1 : ((SumPer S RA RB).res τ).rel DSub.id (.inl w1) (.inl (a1.dsubst τ)) := by
      rw [sumPer_res]
      have hAvτ := hAv.res_valid τ
      exact Or.inl ⟨w1, a1.dsubst τ, hw1', fun η => ⟨w1.dsubst η, (a1.dsubst τ).dsubst η, .refl, .refl,
        hAvτ.res η (hAvτ.refl_left hw1'), hAvτ.res η (hAvτ.refl_right hw1')⟩⟩
    have hInlW2 : ((SumPer S RA RB).res τ).rel DSub.id (.inl w2) (.inl (a2.dsubst τ)) := by
      rw [sumPer_res]
      have hAvτ := hAv.res_valid τ
      exact Or.inl ⟨w2, a2.dsubst τ, hw2', fun η => ⟨w2.dsubst η, (a2.dsubst τ).dsubst η, .refl, .refl,
        hAvτ.res η (hAvτ.refl_left hw2'), hAvτ.res η (hAvτ.refl_right hw2')⟩⟩
    obtain ⟨R1w, hR1w⟩ := hC hΦτ (ctxRel_snoc_ext (ctxRel_refl_left hΓτ) (semTyAt_refl_left hSumτ) hInlW1)
    rw [ty_tsubst_cons, ty_tsubst_cons] at hR1w
    have hR1wEq : R1w = R.res τ := semTyAt_unique_mid hR1w hRinlτ
    subst hR1wEq
    have hL : R.rel τ (((u.dsubst ρ).tsubst (TSub.lift σ1) |>.dsubst τ).tsubst1 w1)
        ((((u.dsubst ρ).tsubst (TSub.lift σ1)).tsubst1 a1).dsubst τ) := by
      have h0 := (tmEqOk_refl_left hu) hΦτ (ctxRel_snoc_ext (ctxRel_refl_left hΓτ) (semTyAt_refl_left hRAτ) hw1')
        (by rw [hInlEq, hInlEq]; exact hR1w)
      rw [tm_tsubst_cons, tm_tsubst_cons] at h0
      rw [Tm.tsubst1_dsubst]
      simpa only [CubPer.res_rel, DSub.id_comp, Tm.tsubst_dsubst_comm, Tm.dsubst_comp, TSub.dsubst_lift] using h0
    obtain ⟨R2w, hR2w⟩ := hC hΦτ (ctxRel_snoc_ext (ctxRel_refl_right hΓτ) (semTyAt_refl_right hSumτ) hInlW2)
    rw [ty_tsubst_cons, ty_tsubst_cons] at hR2w
    have hR2wEq : R2w = R.res τ := semTyAt_unique_right hR2w hRinlτ
    subst hR2wEq
    have hRhs : R.rel τ (((u'.dsubst ρ).tsubst (TSub.lift σ2) |>.dsubst τ).tsubst1 w2)
        ((((u'.dsubst ρ).tsubst (TSub.lift σ2)).tsubst1 a2).dsubst τ) := by
      have h0 := (tmEqOk_refl_right hu) hΦτ (ctxRel_snoc_ext (ctxRel_refl_right hΓτ) (semTyAt_refl_right hRAτ) hw2')
        (by rw [hInlEq, hInlEq]; exact hR2w)
      rw [tm_tsubst_cons, tm_tsubst_cons] at h0
      rw [Tm.tsubst1_dsubst]
      simpa only [CubPer.res_rel, DSub.id_comp, Tm.tsubst_dsubst_comm, Tm.dsubst_comp, TSub.dsubst_lift] using h0
    exact ⟨_, _, (steps_sumRec hs1).trans (Steps.single (.sumRec_inl _ _ _ _)),
      (steps_sumRec hs2).trans (Steps.single (.sumRec_inl _ _ _ _)), hL, hRhs⟩
  · have htInr : (SumPer S RA RB).rel DSub.id ((t.dsubst ρ).tsubst σ1) (.inr b1) :=
      Or.inr ⟨b1, b1, hBv.refl_left hb12, fun τ => by
        obtain ⟨w1, _, hs1, _, hw1, _⟩ := hst τ
        exact ⟨w1, b1.dsubst τ, hs1, .refl, hw1, hBv.res τ (hBv.refl_left hb12)⟩⟩
    have hInr12 : (SumPer S RA RB).rel DSub.id (.inr b1) (.inr b2) :=
      Or.inr ⟨b1, b2, hb12, fun τ => ⟨b1.dsubst τ, b2.dsubst τ, .refl, .refl,
        hBv.res τ (hBv.refl_left hb12), hBv.res τ (hBv.refl_right hb12)⟩⟩
    obtain ⟨Rmid, hRmid⟩ := hC hΦ (ctxRel_snoc_ext (ctxRel_refl_left hΓ) (semTyAt_refl_left hSum) htInr)
    obtain ⟨Rinr, hRinr⟩ := hC hΦ (ctxRel_snoc_ext hΓ hSum hInr12)
    rw [ty_tsubst_cons, ty_tsubst_cons] at hRmid hRinr
    rw [ty_eval_tsubst1, ty_eval_tsubst1] at hR
    have hEq1 : R = Rmid := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lC) hR)
      (semTyAt_mono (Nat.le_max_right l lC) hRmid)
    have hEq2 : Rmid = Rinr := semTyAt_unique_mid hRmid hRinr
    subst hEq1; subst hEq2
    have hInrEq : ∀ {p : Nat} (ρ' : DSub p d) (σ : TSub p 0 n) (b : Tm p 0),
        ((C.tsubst TSub.inrSub).dsubst ρ').tsubst (tsubCons b σ) =
        ((C.dsubst ρ').tsubst (TSub.lift σ)).tsubst1 (.inr b) := fun ρ' σ b => by
      rw [Ty.tsubst_dsubst_comm, TSub.inrSub_dsubst, ty_tsubst_cons, Ty.inrSub_tsubst,
        Ty.tsubst1, Ty.tsubst_comp, TSub.single_inrSub, Ty.tsubst1]
    have hv' := hv hΦ (ctxRel_snoc_ext hΓ hRB hb12) (by rw [hInrEq, hInrEq]; exact hRinr)
    rw [tm_tsubst_cons, tm_tsubst_cons] at hv'
    refine hRv.coh_exp hv' fun {p} τ => ?_
    obtain ⟨w1, w2, hs1, hs2, hw1, hw2⟩ := hst τ
    rw [DSub.comp_id] at hw1 hw2
    have hΦτ := faceSat_mono τ hΦ
    have hΓτ := ctxRel_res τ hΓ
    have hRinrτ : SemTyAt S lC
        (((C.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ1))).tsubst1 (.inr (b1.dsubst τ)))
        (((C.dsubst (DSub.comp τ ρ)).tsubst (TSub.lift (TSub.dsubst τ σ2))).tsubst1 (.inr (b2.dsubst τ)))
        (R.res τ) := by
      have h0 := semTyAt_dsubst τ hRinr
      rw [Ty.tsubst1_dsubst, Ty.tsubst1_dsubst] at h0
      simpa only [Tm.dsubst, Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift] using h0
    have hRBτ : SemTyAt S lB ((B.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1))
        ((B.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2)) (RB.res τ) := by
      have h0 := semTyAt_dsubst τ hRB; simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] using h0
    have hSumτ : SemTyAt S (max lA lB)
        (((Ty.sum A B).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1))
        (((Ty.sum A B).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2)) ((SumPer S RA RB).res τ) := by
      have h0 := semTyAt_dsubst τ hSum
      simpa only [Ty.dsubst, Ty.tsubst, Ty.tsubst_dsubst_comm, Ty.dsubst_comp] using h0
    have hw1' : (RB.res τ).rel DSub.id w1 (b1.dsubst τ) := by simpa only [CubPer.res_rel, DSub.id_comp] using hw1
    have hw2' : (RB.res τ).rel DSub.id w2 (b2.dsubst τ) := by simpa only [CubPer.res_rel, DSub.id_comp] using hw2
    have hInrW1 : ((SumPer S RA RB).res τ).rel DSub.id (.inr w1) (.inr (b1.dsubst τ)) := by
      rw [sumPer_res]
      have hBvτ := hBv.res_valid τ
      exact Or.inr ⟨w1, b1.dsubst τ, hw1', fun η => ⟨w1.dsubst η, (b1.dsubst τ).dsubst η, .refl, .refl,
        hBvτ.res η (hBvτ.refl_left hw1'), hBvτ.res η (hBvτ.refl_right hw1')⟩⟩
    have hInrW2 : ((SumPer S RA RB).res τ).rel DSub.id (.inr w2) (.inr (b2.dsubst τ)) := by
      rw [sumPer_res]
      have hBvτ := hBv.res_valid τ
      exact Or.inr ⟨w2, b2.dsubst τ, hw2', fun η => ⟨w2.dsubst η, (b2.dsubst τ).dsubst η, .refl, .refl,
        hBvτ.res η (hBvτ.refl_left hw2'), hBvτ.res η (hBvτ.refl_right hw2')⟩⟩
    obtain ⟨R1w, hR1w⟩ := hC hΦτ (ctxRel_snoc_ext (ctxRel_refl_left hΓτ) (semTyAt_refl_left hSumτ) hInrW1)
    rw [ty_tsubst_cons, ty_tsubst_cons] at hR1w
    have hR1wEq : R1w = R.res τ := semTyAt_unique_mid hR1w hRinrτ
    subst hR1wEq
    have hL : R.rel τ (((v.dsubst ρ).tsubst (TSub.lift σ1) |>.dsubst τ).tsubst1 w1)
        ((((v.dsubst ρ).tsubst (TSub.lift σ1)).tsubst1 b1).dsubst τ) := by
      have h0 := (tmEqOk_refl_left hv) hΦτ (ctxRel_snoc_ext (ctxRel_refl_left hΓτ) (semTyAt_refl_left hRBτ) hw1')
        (by rw [hInrEq, hInrEq]; exact hR1w)
      rw [tm_tsubst_cons, tm_tsubst_cons] at h0
      rw [Tm.tsubst1_dsubst]
      simpa only [CubPer.res_rel, DSub.id_comp, Tm.tsubst_dsubst_comm, Tm.dsubst_comp, TSub.dsubst_lift] using h0
    obtain ⟨R2w, hR2w⟩ := hC hΦτ (ctxRel_snoc_ext (ctxRel_refl_right hΓτ) (semTyAt_refl_right hSumτ) hInrW2)
    rw [ty_tsubst_cons, ty_tsubst_cons] at hR2w
    have hR2wEq : R2w = R.res τ := semTyAt_unique_right hR2w hRinrτ
    subst hR2wEq
    have hRhs : R.rel τ (((v'.dsubst ρ).tsubst (TSub.lift σ2) |>.dsubst τ).tsubst1 w2)
        ((((v'.dsubst ρ).tsubst (TSub.lift σ2)).tsubst1 b2).dsubst τ) := by
      have h0 := (tmEqOk_refl_right hv) hΦτ (ctxRel_snoc_ext (ctxRel_refl_right hΓτ) (semTyAt_refl_right hRBτ) hw2')
        (by rw [hInrEq, hInrEq]; exact hR2w)
      rw [tm_tsubst_cons, tm_tsubst_cons] at h0
      rw [Tm.tsubst1_dsubst]
      simpa only [CubPer.res_rel, DSub.id_comp, Tm.tsubst_dsubst_comm, Tm.dsubst_comp, TSub.dsubst_lift] using h0
    exact ⟨_, _, (steps_sumRec hs1).trans (Steps.single (.sumRec_inr _ _ _ _)),
      (steps_sumRec hs2).trans (Steps.single (.sumRec_inr _ _ _ _)), hL, hRhs⟩

private theorem tmEqOk_sumRec_inl {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {C : Ty d (n + 1)} {u v : Tm d (n + 1)} {a : Tm d n}
    (hA : TyOk S Φ Γ A)
    (hu : TermOk S Φ (.snoc Γ A) u (C.tsubst TSub.inlSub))
    (ha : TermOk S Φ Γ a A) :
    TmEqOk S Φ Γ (.sumRec C u v (.inl a)) (u.tsubst1 a) (C.tsubst1 (.inl a)) := by
  obtain ⟨lA, hA⟩ := hA
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨RA, hRA⟩ := hA hΦ hΓ
  have ha' := ha hΦ hΓ hRA
  have hInlEq : ∀ (σ : TSub k 0 n),
      ((C.tsubst TSub.inlSub).dsubst ρ).tsubst (tsubCons ((a.dsubst ρ).tsubst σ) σ) =
      ((C.tsubst1 (.inl a)).dsubst ρ).tsubst σ := fun σ => by
    rw [Ty.tsubst_dsubst_comm, TSub.inlSub_dsubst, ty_tsubst_cons, Ty.inlSub_tsubst,
      Ty.tsubst1, Ty.tsubst_comp, TSub.single_inlSub, Ty.tsubst1, ty_eval_tsubst1]
    rfl
  have hu' := hu hΦ (ctxRel_snoc_ext hΓ hRA ha') (by rwa [hInlEq, hInlEq])
  rw [tm_tsubst_cons, tm_tsubst_cons, ← tm_eval_tsubst1, ← tm_eval_tsubst1] at hu'
  refine (semTyAt_valid hR).coh_exp_step_left hu' fun τ => ?_
  rw [tm_eval_tsubst1, Tm.tsubst1_dsubst]
  exact Steps.single (.sumRec_inl _ _ _ _)

private theorem tmEqOk_sumRec_inr {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {B : Ty d n} {C : Ty d (n + 1)} {u v : Tm d (n + 1)} {b : Tm d n}
    (hB : TyOk S Φ Γ B)
    (hv : TermOk S Φ (.snoc Γ B) v (C.tsubst TSub.inrSub))
    (hb : TermOk S Φ Γ b B) :
    TmEqOk S Φ Γ (.sumRec C u v (.inr b)) (v.tsubst1 b) (C.tsubst1 (.inr b)) := by
  obtain ⟨lB, hB⟩ := hB
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨RB, hRB⟩ := hB hΦ hΓ
  have hb' := hb hΦ hΓ hRB
  have hInrEq : ∀ (σ : TSub k 0 n),
      ((C.tsubst TSub.inrSub).dsubst ρ).tsubst (tsubCons ((b.dsubst ρ).tsubst σ) σ) =
      ((C.tsubst1 (.inr b)).dsubst ρ).tsubst σ := fun σ => by
    rw [Ty.tsubst_dsubst_comm, TSub.inrSub_dsubst, ty_tsubst_cons, Ty.inrSub_tsubst,
      Ty.tsubst1, Ty.tsubst_comp, TSub.single_inrSub, Ty.tsubst1, ty_eval_tsubst1]
    rfl
  have hv' := hv hΦ (ctxRel_snoc_ext hΓ hRB hb') (by rwa [hInrEq, hInrEq])
  rw [tm_tsubst_cons, tm_tsubst_cons, ← tm_eval_tsubst1, ← tm_eval_tsubst1] at hv'
  refine (semTyAt_valid hR).coh_exp_step_left hv' fun τ => ?_
  rw [tm_eval_tsubst1, Tm.tsubst1_dsubst]
  exact Steps.single (.sumRec_inr _ _ _ _)

private theorem tmEqOk_lam_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A A' : Ty d n} {B : Ty d (n + 1)} {t t' : Tm d (n + 1)}
    (ht : TmEqOk S Φ (.snoc Γ A) t t' B) :
    TmEqOk S Φ Γ (.lam A t) (.lam A' t') (.pi A B) := by
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨RA, RB, hA, hB, hEq⟩ := semTyAt_pi_inj hR
  subst hEq
  refine lam_ok (fun ha => semTyAt_valid (hB _ ha)) fun {m} τ {a1 a2} ha => ?_
  rw [DSub.comp_id] at ha
  have hΦτ := faceSat_mono τ hΦ
  have hΓτ := ctxRel_res τ hΓ
  have hAτ : SemTyAt S l ((A.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1))
      ((A.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2)) (RA.res τ) := by
    have h0 := semTyAt_dsubst τ hA
    simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] using h0
  have ha' : (RA.res τ).rel DSub.id a1 a2 := by simpa only [CubPer.res_rel, DSub.id_comp] using ha
  have hBτ := hB τ ha
  have hB' : SemTyAt S l ((B.dsubst (DSub.comp τ ρ)).tsubst (tsubCons a1 (TSub.dsubst τ σ1)))
      ((B.dsubst (DSub.comp τ ρ)).tsubst (tsubCons a2 (TSub.dsubst τ σ2))) (RB.at τ a1) := by
    rw [ty_tsubst_cons, ty_tsubst_cons]
    simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift] using hBτ
  have ht' := ht hΦτ (ctxRel_snoc_ext hΓτ hAτ ha') hB'
  rw [tm_tsubst_cons, tm_tsubst_cons] at ht'
  simpa only [Tm.tsubst_dsubst_comm, Tm.dsubst_comp, TSub.dsubst_lift, DSub.comp_id] using ht'

private theorem tmEqOk_app_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {B : Ty d (n + 1)} {f f' u u' : Tm d n}
    (hPi : TyOk S Φ Γ (.pi A B))
    (hf : TmEqOk S Φ Γ f f' (.pi A B)) (hu : TmEqOk S Φ Γ u u' A) :
    TmEqOk S Φ Γ (.app f u) (.app f' u') (B.tsubst1 u) := by
  obtain ⟨lP, hPi⟩ := hPi
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨RP, hRP⟩ := hPi hΦ hΓ
  obtain ⟨RA, RB, hA, hB, hEq⟩ := semTyAt_pi_inj hRP
  subst hEq
  have hf' : (PiPer RA RB).rel DSub.id ((f.dsubst ρ).tsubst σ1) ((f'.dsubst ρ).tsubst σ2) := hf hΦ hΓ hRP
  have hu' := hu hΦ hΓ hA
  have hCod := hB DSub.id hu'
  rw [Ty.dsubst_id, Ty.dsubst_id, ← ty_eval_tsubst1, ← ty_eval_tsubst1] at hCod
  have hREq : R = RB.at DSub.id ((u.dsubst ρ).tsubst σ1) :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lP) hR) (semTyAt_mono (Nat.le_max_right l lP) hCod)
  subst R
  exact app_ok hf' hu'

private theorem tmEqOk_pi_beta {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {B : Ty d (n + 1)} {t : Tm d (n + 1)} {u : Tm d n}
    (hA : TyOk S Φ Γ A) (ht : TermOk S Φ (.snoc Γ A) t B) (hu : TermOk S Φ Γ u A) :
    TmEqOk S Φ Γ (.app (.lam A t) u) (t.tsubst1 u) (B.tsubst1 u) := by
  obtain ⟨lA, hA⟩ := hA
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨RA, hRA⟩ := hA hΦ hΓ
  have hu' := hu hΦ hΓ hRA
  have hB : SemTyAt S l ((B.dsubst ρ).tsubst (tsubCons ((u.dsubst ρ).tsubst σ1) σ1))
      ((B.dsubst ρ).tsubst (tsubCons ((u.dsubst ρ).tsubst σ2) σ2)) R := by
    rwa [ty_tsubst_cons, ty_tsubst_cons, ← ty_eval_tsubst1, ← ty_eval_tsubst1]
  have ht' := ht hΦ (ctxRel_snoc_ext hΓ hRA hu') hB
  rw [tm_tsubst_cons, tm_tsubst_cons, ← tm_eval_tsubst1, ← tm_eval_tsubst1] at ht'
  refine (semTyAt_valid hR).coh_exp_step_left ht' fun τ => ?_
  rw [tm_eval_tsubst1, Tm.tsubst1_dsubst]
  exact Steps.single (.app_lam _ _ _)

private theorem tmEqOk_pi_eta {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {B : Ty d (n + 1)} {f g : Tm d n}
    (heq : TmEqOk S Φ (.snoc Γ A) (.app f.tshift (.var 0)) (.app g.tshift (.var 0)) B) :
    TmEqOk S Φ Γ f g (.pi A B) := by
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨RA, RB, hA, hB, hEq⟩ := semTyAt_pi_inj hR
  subst hEq
  intro m τ a1 a2 ha
  rw [DSub.comp_id] at ha
  have hΦτ := faceSat_mono τ hΦ
  have hΓτ := ctxRel_res τ hΓ
  have hAτ : SemTyAt S l ((A.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1))
      ((A.dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2)) (RA.res τ) := by
    have h0 := semTyAt_dsubst τ hA
    simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] using h0
  have ha' : (RA.res τ).rel DSub.id a1 a2 := by simpa only [CubPer.res_rel, DSub.id_comp] using ha
  have hB' : SemTyAt S l ((B.dsubst (DSub.comp τ ρ)).tsubst (tsubCons a1 (TSub.dsubst τ σ1)))
      ((B.dsubst (DSub.comp τ ρ)).tsubst (tsubCons a2 (TSub.dsubst τ σ2))) (RB.at τ a1) := by
    rw [ty_tsubst_cons, ty_tsubst_cons]
    simpa only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift] using hB τ ha
  have h0 := heq hΦτ (ctxRel_snoc_ext hΓτ hAτ ha') hB'
  simp only [Tm.dsubst, Tm.tsubst, Tm.tshift, Tm.dsubst_tren_comm] at h0
  rw [← Tm.tshift, ← Tm.tshift, tm_tshift_tsubst_cons, tm_tshift_tsubst_cons,
    tsub_cons_tail, tsub_cons_tail, tsub_cons_zero, tsub_cons_zero,
    ← Tm.dsubst_comp, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm, ← Tm.tsubst_dsubst_comm] at h0
  simpa only [FamPer.at_rel, DSub.id_comp, DSub.comp_id, Tm.dsubst_id] using h0

private theorem tmEqOk_pair_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {B : Ty d (n + 1)} {t t' u u' : Tm d n}
    (ht : TmEqOk S Φ Γ t t' A) (hu : TmEqOk S Φ Γ u u' (B.tsubst1 t)) :
    TmEqOk S Φ Γ (.pair t u) (.pair t' u') (.sigma A B) := by
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨RA, RB, hA, hB, hEq⟩ := semTyAt_sigma_inj hR
  subst hEq
  have ht' := ht hΦ hΓ hA
  have htSelf := (tmEqOk_refl_left ht) hΦ hΓ hA
  have hCod := hB DSub.id htSelf
  rw [Ty.dsubst_id, Ty.dsubst_id, ← ty_eval_tsubst1, ← ty_eval_tsubst1] at hCod
  have hu' := hu hΦ hΓ hCod
  have hBeq : ∀ {m : Nat} {τ : DSub m k} {a1 a2 : Tm m 0}, RA.rel τ a1 a2 → RB.at τ a1 = RB.at τ a2 := by
    intro m τ a1 a2 ha
    exact semTyAt_unique_right (hB τ ha) (hB τ ((semTyAt_valid hA).refl_right ha))
  exact pair_ok (semTyAt_valid hA) (fun ha => semTyAt_valid (hB _ ha)) hBeq ht' hu'

private theorem tmEqOk_fst_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {B : Ty d (n + 1)} {p p' : Tm d n}
    (hSig : TyOk S Φ Γ (.sigma A B)) (hp : TmEqOk S Φ Γ p p' (.sigma A B)) :
    TmEqOk S Φ Γ (.fst p) (.fst p') A := by
  obtain ⟨lS, hSig⟩ := hSig
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨RS, hRS⟩ := hSig hΦ hΓ
  obtain ⟨RA, RB, hA, _, hEq⟩ := semTyAt_sigma_inj hRS
  subst hEq
  have hREq : R = RA := semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lS) hR)
    (semTyAt_mono (Nat.le_max_right l lS) hA)
  subst R
  exact fst_ok (hp hΦ hΓ hRS)

private theorem tmEqOk_snd_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {B : Ty d (n + 1)} {p p' : Tm d n}
    (hSig : TyOk S Φ Γ (.sigma A B)) (hp : TmEqOk S Φ Γ p p' (.sigma A B)) :
    TmEqOk S Φ Γ (.snd p) (.snd p') (B.tsubst1 (.fst p)) := by
  obtain ⟨lS, hSig⟩ := hSig
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨RS, hRS⟩ := hSig hΦ hΓ
  obtain ⟨RA, RB, _, hB, hEq⟩ := semTyAt_sigma_inj hRS
  subst hEq
  have hp' := hp hΦ hΓ hRS
  have hpSelf := (tmEqOk_refl_left hp) hΦ hΓ hRS
  have hCod := hB DSub.id (fst_ok hpSelf)
  rw [Ty.dsubst_id, Ty.dsubst_id] at hCod
  have hREq : R = RB.at DSub.id (.fst ((p.dsubst ρ).tsubst σ1)) :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lS) hR)
      (semTyAt_mono (Nat.le_max_right l lS) (by simpa only [ty_eval_tsubst1, Tm.dsubst, Tm.tsubst] using hCod))
  subst R
  exact snd_ok hp'

private theorem tmEqOk_sigma_fst_beta {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {t u : Tm d n} (ht : TermOk S Φ Γ t A) :
    TmEqOk S Φ Γ (.fst (.pair t u)) t A := by
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  exact (semTyAt_valid hR).coh_exp_step_left (ht hΦ hΓ hR) fun _ => Steps.single (.fst_pair _ _)

private theorem tmEqOk_sigma_snd_beta {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {B : Ty d (n + 1)} {t u : Tm d n} (hu : TermOk S Φ Γ u (B.tsubst1 t)) :
    TmEqOk S Φ Γ (.snd (.pair t u)) u (B.tsubst1 t) := by
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  exact (semTyAt_valid hR).coh_exp_step_left (hu hΦ hΓ hR) fun _ => Steps.single (.snd_pair _ _)

private theorem tmEqOk_sigma_eta {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {B : Ty d (n + 1)} {p q : Tm d n}
    (hfst : TmEqOk S Φ Γ (.fst p) (.fst q) A)
    (hsnd : TmEqOk S Φ Γ (.snd p) (.snd q) (B.tsubst1 (.fst p))) :
    TmEqOk S Φ Γ p q (.sigma A B) := by
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨RA, RB, hA, hB, hEq⟩ := semTyAt_sigma_inj hR
  subst hEq
  have h1 := hfst hΦ hΓ hA
  have h1l := hfst hΦ (ctxRel_refl_left hΓ) (semTyAt_refl_left hA)
  have h1r := hfst hΦ (ctxRel_refl_right hΓ) (semTyAt_refl_right hA)
  have hAv := semTyAt_valid hA
  have hp1q1 : RA.rel DSub.id (.fst ((p.dsubst ρ).tsubst σ1)) (.fst ((p.dsubst ρ).tsubst σ2)) :=
    hAv.trans h1 (hAv.sym h1r)
  have hCod := hB DSub.id hp1q1
  rw [Ty.dsubst_id, Ty.dsubst_id] at hCod
  have h2 := hsnd hΦ hΓ (by simpa only [ty_eval_tsubst1, Tm.dsubst, Tm.tsubst] using hCod)
  exact ⟨h1, by simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id, Tm.dsubst, Tm.tsubst] using h2⟩

private theorem tmEqOk_plam_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {t t' : Tm (d + 1) n} {a0 a1 : Tm d n}
    (ht : TmEqOk S Φ.dshift Γ.dshift t t' A)
    (h0 : TmEqOk S Φ Γ (t.dsubst1 .zero) a0 (A.dsubst1 .zero))
    (h1 : TmEqOk S Φ Γ (t.dsubst1 .one) a1 (A.dsubst1 .one)) :
    TmEqOk S Φ Γ (.plam t) (.plam t') (.pathP A a0 a1) := by
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨RA, hA, _, _, hEq⟩ := semTyAt_pathP_inj hR
  subst hEq
  have hAv := semTyAt_valid hA
  have ht' : RA.rel (DSub.lift DSub.id)
      ((t.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1))
      ((t'.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)) := by
    rw [DSub.lift_id]
    exact ht (faceSat_dshift_lift hΦ) (ctxRel_dshift_lift hΓ) hA
  have hA0 : SemTyAt S l (((A.dsubst1 .zero).dsubst ρ).tsubst σ1) (((A.dsubst1 .zero).dsubst ρ).tsubst σ1)
      (RA.res (DSub.single .zero)) := by
    have hD := semTyAt_dsubst (DSub.single .zero) (semTyAt_refl_left hA)
    rw [ty_eval_dsubst1]; exact hD
  have hA1 : SemTyAt S l (((A.dsubst1 .one).dsubst ρ).tsubst σ1) (((A.dsubst1 .one).dsubst ρ).tsubst σ1)
      (RA.res (DSub.single .one)) := by
    have hD := semTyAt_dsubst (DSub.single .one) (semTyAt_refl_left hA)
    rw [ty_eval_dsubst1]; exact hD
  have h0' := h0 hΦ (ctxRel_refl_left hΓ) hA0
  have h1' := h1 hΦ (ctxRel_refl_left hΓ) hA1
  rw [tm_eval_dsubst1] at h0' h1'
  exact plam_ok hAv ht'
    (by simpa only [dsubExt_id, CubPer.res_rel, DSub.id_comp, Tm.dsubst_id, Dim.subst] using h0')
    (by simpa only [dsubExt_id, CubPer.res_rel, DSub.id_comp, Tm.dsubst_id, Dim.subst] using h1')

private theorem tmEqOk_papp_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {a0 a1 p p' : Tm d n} {r r' : Dim d}
    (hPath : TyOk S Φ Γ (.pathP A a0 a1))
    (hp : TmEqOk S Φ Γ p p' (.pathP A a0 a1))
    (hrr : CofEntails Φ (.ceq r r')) :
    TmEqOk S Φ Γ (.papp p r) (.papp p' r') (A.dsubst1 r) := by
  obtain ⟨lP, hPath⟩ := hPath
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨RP, hRP⟩ := hPath hΦ hΓ
  obtain ⟨RA, hA, _, _, hEq⟩ := semTyAt_pathP_inj hRP
  subst hEq
  have hrr' : r.subst ρ = r'.subst ρ := cofEntails_models hrr ρ hΦ
  have hD := semTyAt_dsubst (DSub.single (r.subst ρ)) hA
  rw [← Ty.dsubst1, ← Ty.dsubst1, ← ty_eval_dsubst1, ← ty_eval_dsubst1] at hD
  have hREq : R = RA.res (DSub.single (r.subst ρ)) :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lP) hR)
      (semTyAt_mono (Nat.le_max_right l lP) hD)
  subst R
  have hp' := papp_ok (hp hΦ hΓ hRP) (r.subst ρ)
  simp only [Tm.dsubst, Tm.tsubst, ← hrr', CubPer.res_rel, DSub.id_comp]
  simpa only [dsubExt_id] using hp'

private theorem tmEqOk_papp_plam {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {t : Tm (d + 1) n} (r : Dim d)
    (ht : TermOk S Φ.dshift Γ.dshift t A) :
    TmEqOk S Φ Γ (.papp (.plam t) r) (t.dsubst1 r) (A.dsubst1 r) := by
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  have hΦr : FaceSat (dsubExt ρ (r.subst ρ)) Φ.dshift := by
    rw [faceSat_dshift_iff, dsubExt_comp_shift]; exact hΦ
  have hΓr : CtxRel S Γ.dshift (dsubExt ρ (r.subst ρ)) σ1 σ2 := by
    rw [ctxRel_dshift_iff, dsubExt_comp_shift]; exact hΓ
  have hAr : SemTyAt S l ((A.dsubst (dsubExt ρ (r.subst ρ))).tsubst σ1)
      ((A.dsubst (dsubExt ρ (r.subst ρ))).tsubst σ2) R := by
    have hEq : ∀ (σ : TSub k 0 n),
        (A.dsubst (dsubExt ρ (r.subst ρ))).tsubst σ = ((A.dsubst1 r).dsubst ρ).tsubst σ := fun σ => by
      rw [Ty.dsubst1, Ty.dsubst_comp, dsub_comp_single]
    rwa [hEq, hEq]
  have ht' := ht hΦr hΓr hAr
  have htrEq : ∀ (σ : TSub k 0 n),
      (t.dsubst (dsubExt ρ (r.subst ρ))).tsubst σ = ((t.dsubst1 r).dsubst ρ).tsubst σ := fun σ => by
    rw [Tm.dsubst1, Tm.dsubst_comp, dsub_comp_single]
  rw [htrEq, htrEq] at ht'
  refine (semTyAt_valid hR).coh_exp_step_left ht' fun τ => ?_
  rw [tm_eval_dsubst1, Tm.dsubst1_dsubst]
  exact Steps.single (.papp_plam _ _)

private theorem tmEqOk_papp_zero {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {a0 a1 p : Tm d n}
    (hPath : TyOk S Φ Γ (.pathP A a0 a1))
    (hp : TermOk S Φ Γ p (.pathP A a0 a1)) :
    TmEqOk S Φ Γ (.papp p .zero) a0 (A.dsubst1 .zero) := by
  obtain ⟨lP, hPath⟩ := hPath
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨RP, hRP⟩ := hPath hΦ hΓ
  obtain ⟨RA, hA, ha0, _, hEq⟩ := semTyAt_pathP_inj hRP
  subst hEq
  have hD : SemTyAt S lP (((A.dsubst1 .zero).dsubst ρ).tsubst σ1)
      (((A.dsubst1 .zero).dsubst ρ).tsubst σ2) (RA.res (DSub.single .zero)) := by
    rw [ty_eval_dsubst1, ty_eval_dsubst1]; exact semTyAt_dsubst (DSub.single .zero) hA
  have hREq : R = RA.res (DSub.single .zero) :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lP) hR)
      (semTyAt_mono (Nat.le_max_right l lP) hD)
  subst R
  have hp' := papp_zero_eq (hp hΦ hΓ hRP)
  simpa only [CubPer.res_rel, DSub.id_comp, Tm.dsubst, Tm.tsubst, Dim.subst] using (semTyAt_valid hA).trans hp' ha0

private theorem tmEqOk_papp_one {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {a0 a1 p : Tm d n}
    (hPath : TyOk S Φ Γ (.pathP A a0 a1))
    (hp : TermOk S Φ Γ p (.pathP A a0 a1)) :
    TmEqOk S Φ Γ (.papp p .one) a1 (A.dsubst1 .one) := by
  obtain ⟨lP, hPath⟩ := hPath
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨RP, hRP⟩ := hPath hΦ hΓ
  obtain ⟨RA, hA, _, ha1, hEq⟩ := semTyAt_pathP_inj hRP
  subst hEq
  have hD : SemTyAt S lP (((A.dsubst1 .one).dsubst ρ).tsubst σ1)
      (((A.dsubst1 .one).dsubst ρ).tsubst σ2) (RA.res (DSub.single .one)) := by
    rw [ty_eval_dsubst1, ty_eval_dsubst1]; exact semTyAt_dsubst (DSub.single .one) hA
  have hREq : R = RA.res (DSub.single .one) :=
    semTyAt_unique_left (semTyAt_mono (Nat.le_max_left l lP) hR)
      (semTyAt_mono (Nat.le_max_right l lP) hD)
  subst R
  have hp' := papp_one_eq (hp hΦ hΓ hRP)
  simpa only [CubPer.res_rel, DSub.id_comp, Tm.dsubst, Tm.tsubst, Dim.subst] using (semTyAt_valid hA).trans hp' ha1

private theorem tmEqOk_pathP_eta {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {a0 a1 p q : Tm d n}
    (hp : TermOk S Φ Γ p (.pathP A a0 a1))
    (heq : TmEqOk S Φ.dshift Γ.dshift (.papp p.dshift (.var 0)) (.papp q.dshift (.var 0)) A) :
    TmEqOk S Φ Γ p q (.pathP A a0 a1) := by
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  obtain ⟨RA, hA, _, _, hEq⟩ := semTyAt_pathP_inj hR
  subst hEq
  have hp1 := hp hΦ (ctxRel_refl_left hΓ) (semTyAt_refl_left hR)
  refine ⟨fun {m} τ r => ?_, hp1.2.1, hp1.2.2⟩
  have hΦ' : FaceSat (dsubExt (DSub.comp τ ρ) r) Φ.dshift := by
    rw [faceSat_dshift_iff, dsubExt_comp_shift]; exact faceSat_mono τ hΦ
  have hΓ' : CtxRel S Γ.dshift (dsubExt (DSub.comp τ ρ) r) (TSub.dsubst τ σ1) (TSub.dsubst τ σ2) := by
    rw [ctxRel_dshift_iff, dsubExt_comp_shift]; exact ctxRel_res τ hΓ
  have hComp : DSub.comp (dsubExt τ r) (DSub.lift ρ) = dsubExt (DSub.comp τ ρ) r := by
    rw [dsubExt_comp_lift]
  have hA' : SemTyAt S l ((A.dsubst (dsubExt (DSub.comp τ ρ) r)).tsubst (TSub.dsubst τ σ1))
      ((A.dsubst (dsubExt (DSub.comp τ ρ) r)).tsubst (TSub.dsubst τ σ2)) (RA.res (dsubExt τ r)) := by
    have h0 := semTyAt_dsubst (dsubExt τ r) hA
    simp only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, hComp] at h0
    have hSub : ∀ (σ : TSub k 0 n), TSub.dsubst (dsubExt τ r) (TSub.dshift σ) = TSub.dsubst τ σ := fun σ => by
      funext x; simp only [TSub.dsubst, TSub.dshift, Tm.dsubst_comp, dsubExt_comp_shift]
    rwa [hSub, hSub] at h0
  have h0 := heq hΦ' hΓ' hA'
  simp only [Tm.dsubst, Tm.tsubst, Dim.subst, dsubExt_zero, Tm.dshift, Tm.dsubst_comp,
    dsubExt_comp_shift, CubPer.res_rel, DSub.id_comp] at h0
  rw [← Tm.dsubst_comp τ ρ p, ← Tm.dsubst_comp τ ρ q,
    ← Tm.tsubst_dsubst_comm τ σ1, ← Tm.tsubst_dsubst_comm τ σ2] at h0
  simpa only [DSub.comp_id] using h0

private theorem termOk_abort {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}
    (hbot : CofEntails Φ .cbot) : TermOk S Φ Γ .abort A :=
  fun hΦ _ _ => False.elim (by simpa [CofSat] using cofEntails_models hbot _ hΦ)

private theorem tmEqOk_absurd {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t u : Tm d n} {A : Ty d n} (hbot : CofEntails Φ .cbot) : TmEqOk S Φ Γ t u A :=
  fun hΦ _ _ => False.elim (by simpa [CofSat] using cofEntails_models hbot _ hΦ)

private theorem tmEqOk_split {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {φ ψ : Cof d} {t u : Tm d n} {A : Ty d n}
    (hcov : CofEntails Φ (.cor φ ψ))
    (h1 : TmEqOk S (φ :: Φ) Γ t u A) (h2 : TmEqOk S (ψ :: Φ) Γ t u A) :
    TmEqOk S Φ Γ t u A := by
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  rcases cofEntails_models hcov ρ hΦ with hφ | hψ
  · exact h1 (faceSat_cons hφ hΦ) hΓ hR
  · exact h2 (faceSat_cons hψ hΦ) hΓ hR

private theorem tmEqOk_split_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {φ1 φ2 ψ1 ψ2 : Cof d} {t1 t2 u1 u2 : Tm d n} {A : Ty d n}
    (hcov : CofEntails Φ (.cor φ1 ψ1))
    (hφ : CofEq Φ φ1 φ2) (hψ : CofEq Φ ψ1 ψ2)
    (ht : TmEqOk S (φ1 :: Φ) Γ t1 t2 A)
    (hu : TmEqOk S (ψ1 :: Φ) Γ u1 u2 A)
    (hov : TmEqOk S (φ1 :: ψ1 :: Φ) Γ t1 u1 A) :
    TmEqOk S Φ Γ (.split φ1 t1 ψ1 u1) (.split φ2 t2 ψ2 u2) A := by
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  refine split_ok (semTyAt_valid hR) (ψ := DSub.id)
    (fun τ => by
      rw [cofSat_dsubst, cofSat_dsubst]
      exact cofEq_models hφ _ (faceSat_mono τ hΦ))
    (fun τ => by
      rw [cofSat_dsubst, cofSat_dsubst]
      exact cofEq_models hψ _ (faceSat_mono τ hΦ))
    (by
      have h0 := cofEntails_models hcov ρ hΦ
      simpa only [CofSat, cofSat_dsubst, DSub.id_comp] using h0)
    (fun τ hτ => by
      rw [cofSat_dsubst] at hτ
      have hAτ := semTyAt_dsubst τ hR
      simp only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] at hAτ
      have h0 := ht (faceSat_cons hτ (faceSat_mono τ hΦ)) (ctxRel_res τ hΓ) hAτ
      simp only [← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm] at h0
      simpa only [CubPer.res_rel, DSub.id_comp, DSub.comp_id] using h0)
    (fun τ hτ => by
      rw [cofSat_dsubst] at hτ
      have hAτ := semTyAt_dsubst τ hR
      simp only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] at hAτ
      have h0 := hu (faceSat_cons hτ (faceSat_mono τ hΦ)) (ctxRel_res τ hΓ) hAτ
      simp only [← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm] at h0
      simpa only [CubPer.res_rel, DSub.id_comp, DSub.comp_id] using h0)
    (fun τ hτ1 hτ2 => by
      rw [cofSat_dsubst] at hτ1 hτ2
      have hAτ := semTyAt_dsubst τ (semTyAt_refl_left hR)
      simp only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] at hAτ
      have h0 := hov (faceSat_cons hτ1 (faceSat_cons hτ2 (faceSat_mono τ hΦ)))
        (ctxRel_refl_left (ctxRel_res τ hΓ)) hAτ
      simp only [← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm] at h0
      simpa only [CubPer.res_rel, DSub.id_comp, DSub.comp_id] using h0)

private theorem tmEqOk_split_l {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {φ ψ : Cof d} {t u : Tm d n} {A : Ty d n}
    (hφ : CofEntails Φ φ) (ht : TermOk S (φ :: Φ) Γ t A) :
    TmEqOk S Φ Γ (.split φ t ψ u) t A := by
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  have hRv := semTyAt_valid hR
  have hφρ : CofSat ρ φ := cofEntails_models hφ ρ hΦ
  have ht12 := ht (faceSat_cons hφρ hΦ) hΓ hR
  have hφId : CofSat DSub.id (φ.dsubst ρ) :=
    (cofSat_dsubst DSub.id ρ φ).mpr (by simpa only [DSub.id_comp] using hφρ)
  exact hRv.trans (split_l_eq hRv hφId (hRv.refl_left ht12)) ht12

private theorem tmEqOk_split_r {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {φ ψ : Cof d} {t u : Tm d n} {A : Ty d n}
    (hψ : CofEntails Φ ψ) (hu : TermOk S (ψ :: Φ) Γ u A)
    (hov : TmEqOk S (φ :: ψ :: Φ) Γ t u A) :
    TmEqOk S Φ Γ (.split φ t ψ u) u A := by
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  have hRv := semTyAt_valid hR
  have hψρ : CofSat ρ ψ := cofEntails_models hψ ρ hΦ
  have hu12 := hu (faceSat_cons hψρ hΦ) hΓ hR
  have hψId : CofSat DSub.id (ψ.dsubst ρ) :=
    (cofSat_dsubst DSub.id ρ ψ).mpr (by simpa only [DSub.id_comp] using hψρ)
  have hSp := split_r_eq hRv (ψ := DSub.id) hψId (hRv.refl_left hu12) fun τ hτ => by
    rw [cofSat_dsubst] at hτ
    have hAτ := semTyAt_dsubst τ (semTyAt_refl_left hR)
    simp only [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] at hAτ
    have h0 := hov (faceSat_cons hτ (faceSat_cons (cofSat_mono τ ρ ψ hψρ) (faceSat_mono τ hΦ)))
      (ctxRel_refl_left (ctxRel_res τ hΓ)) hAτ
    simp only [← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm] at h0
    simpa only [CubPer.res_rel, DSub.id_comp, DSub.comp_id] using h0
  exact hRv.trans hSp hu12


/-! ## 4. Fragment `F3` Term Rules: Universe Codes, `lift`, `Glue`, `com`, `fhcom` -/

private theorem semTyAt_steps_both {S : Sig} {l d : Nat} {T1 T1' T2 T2' : Ty d 0} {R : CubPer d}
    (h : SemTyAt S l T1' T2' R)
    (hs1 : ∀ {k : Nat} (ψ : DSub k d), TySteps S (T1.dsubst ψ) (T1'.dsubst ψ))
    (hs2 : ∀ {k : Nat} (ψ : DSub k d), TySteps S (T2.dsubst ψ) (T2'.dsubst ψ)) :
    SemTyAt S l T1 T2 R :=
  semTyAt_coh_exp h fun ψ =>
    ⟨T1'.dsubst ψ, T2'.dsubst ψ, R.res ψ, R.res ψ, hs1 ψ, hs2 ψ,
      semTyAt_dsubst ψ (semTyAt_refl_left h), semTyAt_dsubst ψ (semTyAt_refl_right h)⟩

private theorem semTyAt_step_right {S : Sig} {l d : Nat} {T1 T2 T2' : Ty d 0} {R : CubPer d}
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

private theorem termOk_cEmpty {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Nat) :
    TermOk S Φ Γ (.cEmpty l) (.u l) := by
  intro k ρ σ1 σ2 _ _ l0 R hR
  obtain ⟨_, _, hEq⟩ := semTyAt_u_inj hR
  subst hEq
  exact ⟨EmptyPer, semTyAt_steps_both semTyAt_empty
    (fun _ => TySteps.head (.el_cEmpty l) .refl) (fun _ => TySteps.head (.el_cEmpty l) .refl)⟩

private theorem termOk_cUnit {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Nat) :
    TermOk S Φ Γ (.cUnit l) (.u l) := by
  intro k ρ σ1 σ2 _ _ l0 R hR
  obtain ⟨_, _, hEq⟩ := semTyAt_u_inj hR
  subst hEq
  exact ⟨UnitPer S, semTyAt_steps_both semTyAt_unit
    (fun _ => TySteps.head (.el_cUnit l) .refl) (fun _ => TySteps.head (.el_cUnit l) .refl)⟩

private theorem termOk_cBool {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Nat) :
    TermOk S Φ Γ (.cBool l) (.u l) := by
  intro k ρ σ1 σ2 _ _ l0 R hR
  obtain ⟨_, _, hEq⟩ := semTyAt_u_inj hR
  subst hEq
  exact ⟨BoolPer S, semTyAt_steps_both semTyAt_bool
    (fun _ => TySteps.head (.el_cBool l) .refl) (fun _ => TySteps.head (.el_cBool l) .refl)⟩

private theorem termOk_cNat {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Nat) :
    TermOk S Φ Γ (.cNat l) (.u l) := by
  intro k ρ σ1 σ2 _ _ l0 R hR
  obtain ⟨_, _, hEq⟩ := semTyAt_u_inj hR
  subst hEq
  exact ⟨NatPer S, semTyAt_steps_both semTyAt_nat
    (fun _ => TySteps.head (.el_cNat l) .refl) (fun _ => TySteps.head (.el_cNat l) .refl)⟩

private theorem termOk_cU {S : Sig} {d n l j : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (hjl : j < l) :
    TermOk S Φ Γ (.cU l j) (.u l) := by
  intro k ρ σ1 σ2 _ _ l0 R hR
  obtain ⟨_, _, hEq⟩ := semTyAt_u_inj hR
  subst hEq
  exact ⟨UnivPer S j, semTyAt_steps_both (semTyAt_u hjl)
    (fun _ => TySteps.head (.el_cU l j) .refl) (fun _ => TySteps.head (.el_cU l j) .refl)⟩

private theorem tmEqOk_cSum_cong {S : Sig} {d n l : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {a a' b b' : Tm d n}
    (ha : TmEqOk S Φ Γ a a' (.u l)) (hb : TmEqOk S Φ Γ b b' (.u l)) :
    TmEqOk S Φ Γ (.cSum a b) (.cSum a' b') (.u l) := by
  intro k ρ σ1 σ2 hΦ hΓ l0 R hR
  obtain ⟨_, _, hEq⟩ := semTyAt_u_inj hR
  subst hEq
  obtain ⟨RA, hRA⟩ := ha hΦ hΓ (semTyAt_u (l := l + 1) (Nat.lt_succ_self l))
  obtain ⟨RB, hRB⟩ := hb hΦ hΓ (semTyAt_u (l := l + 1) (Nat.lt_succ_self l))
  exact ⟨SumPer S RA RB, semTyAt_steps_both (semTyAt_sum hRA hRB)
    (fun _ => TySteps.head (.el_cSum _ _) .refl) (fun _ => TySteps.head (.el_cSum _ _) .refl)⟩

private theorem tmEqOk_cPi_cong {S : Sig} {d n l : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {a a' : Tm d n} {b b' : Tm d (n + 1)}
    (ha : TmEqOk S Φ Γ a a' (.u l)) (hb : TmEqOk S Φ (.snoc Γ (.el a)) b b' (.u l)) :
    TmEqOk S Φ Γ (.cPi a b) (.cPi a' b') (.u l) := by
  intro k ρ σ1 σ2 hΦ hΓ l0 R hR
  obtain ⟨_, _, hEq⟩ := semTyAt_u_inj hR
  subst hEq
  obtain ⟨RA, hRA⟩ := ha hΦ hΓ (semTyAt_u (l := l + 1) (Nat.lt_succ_self l))
  let B1 : Ty k 1 := .el ((b.dsubst ρ).tsubst (TSub.lift σ1))
  let RB : FamPer k := elFamPer S l B1
  have hB : ∀ {m : Nat} (τ : DSub m k) {x1 x2 : Tm m 0}, RA.rel τ x1 x2 →
      SemTyAt S l ((B1.dsubst τ).tsubst1 x1)
        ((((Ty.el ((b'.dsubst ρ).tsubst (TSub.lift σ2))).dsubst τ).tsubst1 x2)) (RB.at τ x1) := by
    intro m τ x1 x2 hx
    have hΦτ := faceSat_mono τ hΦ
    have hΓτ := ctxRel_res τ hΓ
    have hAτ : SemTyAt S l (((Ty.el a).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1))
        (((Ty.el a).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2)) (RA.res τ) := by
      obtain ⟨RA1, hRA1⟩ := (tmEqOk_refl_left ha) hΦ hΓ (semTyAt_u (l := l + 1) (Nat.lt_succ_self l))
      have hEqA : RA1 = RA := semTyAt_unique_left hRA1 hRA
      rw [hEqA] at hRA1
      have hD := semTyAt_dsubst τ hRA1
      simpa only [Ty.dsubst, Ty.tsubst, Tm.tsubst_dsubst_comm, Tm.dsubst_comp] using hD
    have hx' : (RA.res τ).rel DSub.id x1 x2 := by simpa only [CubPer.res_rel, DSub.id_comp] using hx
    obtain ⟨Rx, hRx⟩ := hb hΦτ (ctxRel_snoc_ext hΓτ hAτ hx') (semTyAt_u (l := l + 1) (Nat.lt_succ_self l))
    rw [tm_tsubst_cons, tm_tsubst_cons] at hRx
    have hRx' : SemTyAt S l ((B1.dsubst τ).tsubst1 x1)
        (((Ty.el ((b'.dsubst ρ).tsubst (TSub.lift σ2))).dsubst τ).tsubst1 x2) Rx := by
      simpa only [B1, Ty.dsubst, Ty.tsubst1, Ty.tsubst, Tm.tsubst1, Tm.tsubst_dsubst_comm,
        Tm.dsubst_comp, TSub.dsubst_lift] using hRx
    rwa [elFamPer_at_eq hRx']
  exact ⟨PiPer RA RB, semTyAt_steps_both (semTyAt_pi hRA hB)
    (fun _ => TySteps.head (.el_cPi _ _) .refl) (fun _ => TySteps.head (.el_cPi _ _) .refl)⟩

private theorem tmEqOk_cSigma_cong {S : Sig} {d n l : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {a a' : Tm d n} {b b' : Tm d (n + 1)}
    (ha : TmEqOk S Φ Γ a a' (.u l)) (hb : TmEqOk S Φ (.snoc Γ (.el a)) b b' (.u l)) :
    TmEqOk S Φ Γ (.cSigma a b) (.cSigma a' b') (.u l) := by
  intro k ρ σ1 σ2 hΦ hΓ l0 R hR
  obtain ⟨_, _, hEq⟩ := semTyAt_u_inj hR
  subst hEq
  obtain ⟨RA, hRA⟩ := ha hΦ hΓ (semTyAt_u (l := l + 1) (Nat.lt_succ_self l))
  let B1 : Ty k 1 := .el ((b.dsubst ρ).tsubst (TSub.lift σ1))
  let RB : FamPer k := elFamPer S l B1
  have hB : ∀ {m : Nat} (τ : DSub m k) {x1 x2 : Tm m 0}, RA.rel τ x1 x2 →
      SemTyAt S l ((B1.dsubst τ).tsubst1 x1)
        ((((Ty.el ((b'.dsubst ρ).tsubst (TSub.lift σ2))).dsubst τ).tsubst1 x2)) (RB.at τ x1) := by
    intro m τ x1 x2 hx
    have hΦτ := faceSat_mono τ hΦ
    have hΓτ := ctxRel_res τ hΓ
    have hAτ : SemTyAt S l (((Ty.el a).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1))
        (((Ty.el a).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2)) (RA.res τ) := by
      obtain ⟨RA1, hRA1⟩ := (tmEqOk_refl_left ha) hΦ hΓ (semTyAt_u (l := l + 1) (Nat.lt_succ_self l))
      have hEqA : RA1 = RA := semTyAt_unique_left hRA1 hRA
      rw [hEqA] at hRA1
      have hD := semTyAt_dsubst τ hRA1
      simpa only [Ty.dsubst, Ty.tsubst, Tm.tsubst_dsubst_comm, Tm.dsubst_comp] using hD
    have hx' : (RA.res τ).rel DSub.id x1 x2 := by simpa only [CubPer.res_rel, DSub.id_comp] using hx
    obtain ⟨Rx, hRx⟩ := hb hΦτ (ctxRel_snoc_ext hΓτ hAτ hx') (semTyAt_u (l := l + 1) (Nat.lt_succ_self l))
    rw [tm_tsubst_cons, tm_tsubst_cons] at hRx
    have hRx' : SemTyAt S l ((B1.dsubst τ).tsubst1 x1)
        (((Ty.el ((b'.dsubst ρ).tsubst (TSub.lift σ2))).dsubst τ).tsubst1 x2) Rx := by
      simpa only [B1, Ty.dsubst, Ty.tsubst1, Ty.tsubst, Tm.tsubst1, Tm.tsubst_dsubst_comm,
        Tm.dsubst_comp, TSub.dsubst_lift] using hRx
    rwa [elFamPer_at_eq hRx']
  exact ⟨SigmaPer RA RB, semTyAt_steps_both (semTyAt_sigma hRA hB)
    (fun _ => TySteps.head (.el_cSigma _ _) .refl) (fun _ => TySteps.head (.el_cSigma _ _) .refl)⟩

private theorem tmEqOk_cPathP_cong {S : Sig} {d n l : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {a a' : Tm (d + 1) n} {a0 a0' a1 a1' : Tm d n}
    (ha : TmEqOk S Φ.dshift Γ.dshift a a' (.u l))
    (ha0 : TmEqOk S Φ Γ a0 a0' (.el (a.dsubst1 .zero)))
    (ha1 : TmEqOk S Φ Γ a1 a1' (.el (a.dsubst1 .one))) :
    TmEqOk S Φ Γ (.cPathP a a0 a1) (.cPathP a' a0' a1') (.u l) := by
  intro k ρ σ1 σ2 hΦ hΓ l0 R hR
  obtain ⟨_, _, hEq⟩ := semTyAt_u_inj hR
  subst hEq
  obtain ⟨RA, hRA⟩ := ha (faceSat_dshift_lift hΦ) (ctxRel_dshift_lift hΓ)
    (semTyAt_u (l := l + 1) (Nat.lt_succ_self l))
  obtain ⟨RA1, hRA1⟩ := (tmEqOk_refl_left ha) (faceSat_dshift_lift hΦ) (ctxRel_dshift_lift hΓ)
    (semTyAt_u (l := l + 1) (Nat.lt_succ_self l))
  have hEqA : RA1 = RA := semTyAt_unique_left hRA1 hRA
  rw [hEqA] at hRA1
  have hA0 : SemTyAt S l (((Ty.el (a.dsubst1 .zero)).dsubst ρ).tsubst σ1)
      (((Ty.el (a.dsubst1 .zero)).dsubst ρ).tsubst σ2) (RA.res (DSub.single .zero)) := by
    have hD := semTyAt_dsubst (DSub.single .zero) hRA1
    simp only [Ty.dsubst, Ty.tsubst, tm_eval_dsubst1, Dim.subst]
    exact hD
  have hA1 : SemTyAt S l (((Ty.el (a.dsubst1 .one)).dsubst ρ).tsubst σ1)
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

private theorem tmEqOk_cGlue_cong {S : Sig} {d n l : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {φ1 φ2 : Cof d} {t1 t2 e1 e2 b1 b2 : Tm d n}
    (hφ : CofEq Φ φ1 φ2)
    (ht : TmEqOk S (φ1 :: Φ) Γ t1 t2 (.u l))
    (hb : TmEqOk S Φ Γ b1 b2 (.u l))
    (he : TmEqOk S (φ1 :: Φ) Γ e1 e2 (equivTy (.el t1) (.el b1))) :
    TmEqOk S Φ Γ (.cGlue φ1 t1 e1 b1) (.cGlue φ2 t2 e2 b2) (.u l) := by
  intro k ρ σ1 σ2 hΦ hΓ l0 R hR
  obtain ⟨_, _, hEq⟩ := semTyAt_u_inj hR
  subst hEq
  obtain ⟨RB, hRB⟩ := hb hΦ hΓ (semTyAt_u (l := l + 1) (Nat.lt_succ_self l))
  obtain ⟨RB1, hRB1⟩ := (tmEqOk_refl_left hb) hΦ hΓ (semTyAt_u (l := l + 1) (Nat.lt_succ_self l))
  have hEqB : RB1 = RB := semTyAt_unique_left hRB1 hRB
  subst hEqB
  refine cGlue_ok
    (fun ψ => by rw [cofSat_dsubst, cofSat_dsubst]; exact cofEq_models hφ _ (faceSat_mono ψ hΦ))
    (fun ψ hψ => by
      rw [cofSat_dsubst] at hψ
      obtain ⟨RT, hRT⟩ := ht (faceSat_cons hψ (faceSat_mono ψ hΦ)) (ctxRel_res ψ hΓ)
        (semTyAt_u (l := l + 1) (Nat.lt_succ_self l))
      simp only [← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm] at hRT
      exact ⟨RT, hRT⟩)
    hRB
    (fun ψ hψ => by
      rw [cofSat_dsubst] at hψ
      have hΦψ := faceSat_cons hψ (faceSat_mono ψ hΦ)
      have hΓψ := ctxRel_res ψ hΓ
      obtain ⟨RT, hRT⟩ := (tmEqOk_refl_left ht) hΦψ hΓψ (semTyAt_u (l := l + 1) (Nat.lt_succ_self l))
      simp only [← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm] at hRT
      have hSp := splitElPer_res_eq hRT
      rw [hSp]
      have hBψ := semTyAt_dsubst ψ hRB1
      have hEqvTy := semTyAt_equivTy hRT hBψ
      have h0 := he hΦψ hΓψ (by
        rw [equivTy_dsubst, equivTy_tsubst, equivTy_tsubst]
        simpa only [Ty.dsubst, Ty.tsubst, Tm.tsubst_dsubst_comm, Tm.dsubst_comp] using hEqvTy)
      simpa only [Tm.tsubst_dsubst_comm, Tm.dsubst_comp] using h0)

private theorem tmEqOk_lift_cong {S : Sig} {d n l : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {a a' : Tm d n} (ha : TmEqOk S Φ Γ a a' (.u l)) :
    TmEqOk S Φ Γ (.lift a) (.lift a') (.u (l + 1)) := by
  intro k ρ σ1 σ2 hΦ hΓ l0 R hR
  obtain ⟨_, _, hEq⟩ := semTyAt_u_inj hR
  subst hEq
  obtain ⟨RA, hRA⟩ := ha hΦ hΓ (semTyAt_u (l := l + 1) (Nat.lt_succ_self l))
  exact ⟨RA, semTyAt_steps_both (semTyAt_mono (Nat.le_succ l) hRA)
    (fun _ => TySteps.head (.el_lift _) .refl) (fun _ => TySteps.head (.el_lift _) .refl)⟩

/-! ### 4B. Lift Commutation & `cGlue` Face Equations -/

private theorem tmEqOk_lift_cEmpty {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Nat) :
    TmEqOk S Φ Γ (.lift (.cEmpty l)) (.cEmpty (l + 1)) (.u (l + 1)) := by
  intro k ρ σ1 σ2 _ _ l0 R hR
  obtain ⟨_, _, hEq⟩ := semTyAt_u_inj hR
  subst hEq
  exact ⟨EmptyPer, semTyAt_steps_both semTyAt_empty
    (fun _ => TySteps.head (.el_lift _) (TySteps.head (.el_cEmpty l) .refl))
    (fun _ => TySteps.head (.el_cEmpty (l + 1)) .refl)⟩

private theorem tmEqOk_lift_cUnit {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Nat) :
    TmEqOk S Φ Γ (.lift (.cUnit l)) (.cUnit (l + 1)) (.u (l + 1)) := by
  intro k ρ σ1 σ2 _ _ l0 R hR
  obtain ⟨_, _, hEq⟩ := semTyAt_u_inj hR
  subst hEq
  exact ⟨UnitPer S, semTyAt_steps_both semTyAt_unit
    (fun _ => TySteps.head (.el_lift _) (TySteps.head (.el_cUnit l) .refl))
    (fun _ => TySteps.head (.el_cUnit (l + 1)) .refl)⟩

private theorem tmEqOk_lift_cBool {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Nat) :
    TmEqOk S Φ Γ (.lift (.cBool l)) (.cBool (l + 1)) (.u (l + 1)) := by
  intro k ρ σ1 σ2 _ _ l0 R hR
  obtain ⟨_, _, hEq⟩ := semTyAt_u_inj hR
  subst hEq
  exact ⟨BoolPer S, semTyAt_steps_both semTyAt_bool
    (fun _ => TySteps.head (.el_lift _) (TySteps.head (.el_cBool l) .refl))
    (fun _ => TySteps.head (.el_cBool (l + 1)) .refl)⟩

private theorem tmEqOk_lift_cNat {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Nat) :
    TmEqOk S Φ Γ (.lift (.cNat l)) (.cNat (l + 1)) (.u (l + 1)) := by
  intro k ρ σ1 σ2 _ _ l0 R hR
  obtain ⟨_, _, hEq⟩ := semTyAt_u_inj hR
  subst hEq
  exact ⟨NatPer S, semTyAt_steps_both semTyAt_nat
    (fun _ => TySteps.head (.el_lift _) (TySteps.head (.el_cNat l) .refl))
    (fun _ => TySteps.head (.el_cNat (l + 1)) .refl)⟩

private theorem tmEqOk_lift_cU {S : Sig} {d n l j : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (hjl : j < l) :
    TmEqOk S Φ Γ (.lift (.cU l j)) (.cU (l + 1) j) (.u (l + 1)) := by
  intro k ρ σ1 σ2 _ _ l0 R hR
  obtain ⟨_, _, hEq⟩ := semTyAt_u_inj hR
  subst hEq
  exact ⟨UnivPer S j, semTyAt_steps_both (semTyAt_u (Nat.lt_trans hjl (Nat.lt_succ_self l)))
    (fun _ => TySteps.head (.el_lift _) (TySteps.head (.el_cU l j) .refl))
    (fun _ => TySteps.head (.el_cU (l + 1) j) .refl)⟩

private theorem tmEqOk_lift_cSum {S : Sig} {d n l : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {a b : Tm d n} (ha : TermOk S Φ Γ a (.u l)) (hb : TermOk S Φ Γ b (.u l)) :
    TmEqOk S Φ Γ (.lift (.cSum a b)) (.cSum (.lift a) (.lift b)) (.u (l + 1)) := by
  intro k ρ σ1 σ2 hΦ hΓ l0 R hR
  obtain ⟨_, _, hEq⟩ := semTyAt_u_inj hR
  subst hEq
  obtain ⟨RA, hRA⟩ := ha hΦ hΓ (semTyAt_u (l := l + 1) (Nat.lt_succ_self l))
  obtain ⟨RB, hRB⟩ := hb hΦ hΓ (semTyAt_u (l := l + 1) (Nat.lt_succ_self l))
  have hRA' := semTyAt_step_right (T2 := .el (.lift ((a.dsubst ρ).tsubst σ2)))
    (semTyAt_mono (Nat.le_succ l) hRA) fun _ => .el_lift _
  have hRB' := semTyAt_step_right (T2 := .el (.lift ((b.dsubst ρ).tsubst σ2)))
    (semTyAt_mono (Nat.le_succ l) hRB) fun _ => .el_lift _
  exact ⟨SumPer S RA RB, semTyAt_steps_both (semTyAt_sum hRA' hRB')
    (fun _ => TySteps.head (.el_lift _) (TySteps.head (.el_cSum _ _) .refl))
    (fun _ => TySteps.head (.el_cSum _ _) .refl)⟩

private theorem tmEqOk_lift_cPi {S : Sig} {d n l : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {a : Tm d n} {b : Tm d (n + 1)}
    (ha : TermOk S Φ Γ a (.u l)) (hb : TermOk S Φ (.snoc Γ (.el a)) b (.u l)) :
    TmEqOk S Φ Γ (.lift (.cPi a b)) (.cPi (.lift a) (.lift b)) (.u (l + 1)) := by
  intro k ρ σ1 σ2 hΦ hΓ l0 R hR
  obtain ⟨_, _, hEq⟩ := semTyAt_u_inj hR
  subst hEq
  obtain ⟨RA, hRA⟩ := ha hΦ hΓ (semTyAt_u (l := l + 1) (Nat.lt_succ_self l))
  have hRA' := semTyAt_step_right (T2 := .el (.lift ((a.dsubst ρ).tsubst σ2)))
    (semTyAt_mono (Nat.le_succ l) hRA) fun _ => .el_lift _
  let B1 : Ty k 1 := .el ((b.dsubst ρ).tsubst (TSub.lift σ1))
  let RB : FamPer k := elFamPer S (l + 1) B1
  have hB : ∀ {m : Nat} (τ : DSub m k) {x1 x2 : Tm m 0}, RA.rel τ x1 x2 →
      SemTyAt S (l + 1) ((B1.dsubst τ).tsubst1 x1)
        (((Ty.el ((Tm.lift b |>.dsubst ρ).tsubst (TSub.lift σ2))).dsubst τ).tsubst1 x2) (RB.at τ x1) := by
    intro m τ x1 x2 hx
    have hΦτ := faceSat_mono τ hΦ
    have hΓτ := ctxRel_res τ hΓ
    have hAτ : SemTyAt S l (((Ty.el a).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1))
        (((Ty.el a).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2)) (RA.res τ) := by
      have hD := semTyAt_dsubst τ hRA
      simpa only [Ty.dsubst, Ty.tsubst, Tm.tsubst_dsubst_comm, Tm.dsubst_comp] using hD
    have hx' : (RA.res τ).rel DSub.id x1 x2 := by simpa only [CubPer.res_rel, DSub.id_comp] using hx
    obtain ⟨Rx, hRx⟩ := hb hΦτ (ctxRel_snoc_ext hΓτ hAτ hx') (semTyAt_u (l := l + 1) (Nat.lt_succ_self l))
    rw [tm_tsubst_cons, tm_tsubst_cons] at hRx
    have hRx0 : SemTyAt S l ((B1.dsubst τ).tsubst1 x1)
        (((Ty.el ((b.dsubst ρ).tsubst (TSub.lift σ2))).dsubst τ).tsubst1 x2) Rx := by
      simpa only [B1, Ty.dsubst, Ty.tsubst1, Ty.tsubst, Tm.tsubst1, Tm.tsubst_dsubst_comm,
        Tm.dsubst_comp, TSub.dsubst_lift] using hRx
    have hRx' : SemTyAt S (l + 1) ((B1.dsubst τ).tsubst1 x1)
        (((Ty.el ((Tm.lift b |>.dsubst ρ).tsubst (TSub.lift σ2))).dsubst τ).tsubst1 x2) Rx :=
      semTyAt_step_right (semTyAt_mono (Nat.le_succ l) hRx0) fun _ => .el_lift _
    rwa [elFamPer_at_eq hRx']
  exact ⟨PiPer RA RB, semTyAt_steps_both (semTyAt_pi hRA' hB)
    (fun _ => TySteps.head (.el_lift _) (TySteps.head (.el_cPi _ _) .refl))
    (fun _ => TySteps.head (.el_cPi _ _) .refl)⟩

private theorem tmEqOk_lift_cSigma {S : Sig} {d n l : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {a : Tm d n} {b : Tm d (n + 1)}
    (ha : TermOk S Φ Γ a (.u l)) (hb : TermOk S Φ (.snoc Γ (.el a)) b (.u l)) :
    TmEqOk S Φ Γ (.lift (.cSigma a b)) (.cSigma (.lift a) (.lift b)) (.u (l + 1)) := by
  intro k ρ σ1 σ2 hΦ hΓ l0 R hR
  obtain ⟨_, _, hEq⟩ := semTyAt_u_inj hR
  subst hEq
  obtain ⟨RA, hRA⟩ := ha hΦ hΓ (semTyAt_u (l := l + 1) (Nat.lt_succ_self l))
  have hRA' := semTyAt_step_right (T2 := .el (.lift ((a.dsubst ρ).tsubst σ2)))
    (semTyAt_mono (Nat.le_succ l) hRA) fun _ => .el_lift _
  let B1 : Ty k 1 := .el ((b.dsubst ρ).tsubst (TSub.lift σ1))
  let RB : FamPer k := elFamPer S (l + 1) B1
  have hB : ∀ {m : Nat} (τ : DSub m k) {x1 x2 : Tm m 0}, RA.rel τ x1 x2 →
      SemTyAt S (l + 1) ((B1.dsubst τ).tsubst1 x1)
        (((Ty.el ((Tm.lift b |>.dsubst ρ).tsubst (TSub.lift σ2))).dsubst τ).tsubst1 x2) (RB.at τ x1) := by
    intro m τ x1 x2 hx
    have hΦτ := faceSat_mono τ hΦ
    have hΓτ := ctxRel_res τ hΓ
    have hAτ : SemTyAt S l (((Ty.el a).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ1))
        (((Ty.el a).dsubst (DSub.comp τ ρ)).tsubst (TSub.dsubst τ σ2)) (RA.res τ) := by
      have hD := semTyAt_dsubst τ hRA
      simpa only [Ty.dsubst, Ty.tsubst, Tm.tsubst_dsubst_comm, Tm.dsubst_comp] using hD
    have hx' : (RA.res τ).rel DSub.id x1 x2 := by simpa only [CubPer.res_rel, DSub.id_comp] using hx
    obtain ⟨Rx, hRx⟩ := hb hΦτ (ctxRel_snoc_ext hΓτ hAτ hx') (semTyAt_u (l := l + 1) (Nat.lt_succ_self l))
    rw [tm_tsubst_cons, tm_tsubst_cons] at hRx
    have hRx0 : SemTyAt S l ((B1.dsubst τ).tsubst1 x1)
        (((Ty.el ((b.dsubst ρ).tsubst (TSub.lift σ2))).dsubst τ).tsubst1 x2) Rx := by
      simpa only [B1, Ty.dsubst, Ty.tsubst1, Ty.tsubst, Tm.tsubst1, Tm.tsubst_dsubst_comm,
        Tm.dsubst_comp, TSub.dsubst_lift] using hRx
    have hRx' : SemTyAt S (l + 1) ((B1.dsubst τ).tsubst1 x1)
        (((Ty.el ((Tm.lift b |>.dsubst ρ).tsubst (TSub.lift σ2))).dsubst τ).tsubst1 x2) Rx :=
      semTyAt_step_right (semTyAt_mono (Nat.le_succ l) hRx0) fun _ => .el_lift _
    rwa [elFamPer_at_eq hRx']
  exact ⟨SigmaPer RA RB, semTyAt_steps_both (semTyAt_sigma hRA' hB)
    (fun _ => TySteps.head (.el_lift _) (TySteps.head (.el_cSigma _ _) .refl))
    (fun _ => TySteps.head (.el_cSigma _ _) .refl)⟩

private theorem tmEqOk_lift_cPathP {S : Sig} {d n l : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {a : Tm (d + 1) n} {a0 a1 : Tm d n}
    (ha : TermOk S Φ.dshift Γ.dshift a (.u l))
    (ha0 : TermOk S Φ Γ a0 (.el (a.dsubst1 .zero)))
    (ha1 : TermOk S Φ Γ a1 (.el (a.dsubst1 .one))) :
    TmEqOk S Φ Γ (.lift (.cPathP a a0 a1)) (.cPathP (.lift a) a0 a1) (.u (l + 1)) := by
  intro k ρ σ1 σ2 hΦ hΓ l0 R hR
  obtain ⟨_, _, hEq⟩ := semTyAt_u_inj hR
  subst hEq
  obtain ⟨RA, hRA⟩ := ha (faceSat_dshift_lift hΦ) (ctxRel_dshift_lift hΓ)
    (semTyAt_u (l := l + 1) (Nat.lt_succ_self l))
  have hRA' : SemTyAt S (l + 1) (.el ((a.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1)))
      (.el ((Tm.lift a |>.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2))) RA :=
    semTyAt_step_right (semTyAt_mono (Nat.le_succ l) hRA) fun _ => .el_lift _
  have hA0 : SemTyAt S l (((Ty.el (a.dsubst1 .zero)).dsubst ρ).tsubst σ1)
      (((Ty.el (a.dsubst1 .zero)).dsubst ρ).tsubst σ2) (RA.res (DSub.single .zero)) := by
    have hD := semTyAt_dsubst (DSub.single .zero) hRA
    simp only [Ty.dsubst, Ty.tsubst, tm_eval_dsubst1, Dim.subst]
    exact hD
  have hA1 : SemTyAt S l (((Ty.el (a.dsubst1 .one)).dsubst ρ).tsubst σ1)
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

private theorem tmEqOk_lift_cGlue {S : Sig} {d n l : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {φ : Cof d} {t e b : Tm d n}
    (ht : TermOk S (φ :: Φ) Γ t (.u l))
    (hb : TermOk S Φ Γ b (.u l))
    (he : TermOk S (φ :: Φ) Γ e (equivTy (.el t) (.el b))) :
    TmEqOk S Φ Γ (.lift (.cGlue φ t e b)) (.cGlue φ (.lift t) e (.lift b)) (.u (l + 1)) := by
  intro k ρ σ1 σ2 hΦ hΓ l0 R hR
  obtain ⟨_, _, hEq⟩ := semTyAt_u_inj hR
  subst hEq
  obtain ⟨RB, hRB⟩ := hb hΦ hΓ (semTyAt_u (l := l + 1) (Nat.lt_succ_self l))
  have hRB' : SemTyAt S (l + 1) (.el ((b.dsubst ρ).tsubst σ1))
      (.el (((Tm.lift b).dsubst ρ).tsubst σ2)) RB :=
    semTyAt_step_right (semTyAt_mono (Nat.le_succ l) hRB) fun _ => .el_lift _
  have hGlue := semTyAt_el_cGlue (S := S) (j := l + 1)
    (φ1 := φ.dsubst ρ) (φ2 := φ.dsubst ρ)
    (t1 := (t.dsubst ρ).tsubst σ1) (t2 := ((Tm.lift t).dsubst ρ).tsubst σ2)
    (e1 := (e.dsubst ρ).tsubst σ1) (e2 := (e.dsubst ρ).tsubst σ2)
    (b1 := (b.dsubst ρ).tsubst σ1) (b2 := ((Tm.lift b).dsubst ρ).tsubst σ2)
    (fun _ => Iff.rfl)
    (fun ψ hψ => by
      rw [cofSat_dsubst] at hψ
      obtain ⟨RT, hRT⟩ := ht (faceSat_cons hψ (faceSat_mono ψ hΦ)) (ctxRel_res ψ hΓ)
        (semTyAt_u (l := l + 1) (Nat.lt_succ_self l))
      simp only [← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm] at hRT
      exact ⟨RT, semTyAt_step_right (semTyAt_mono (Nat.le_succ l) hRT) fun _ => .el_lift _⟩)
    hRB'
    (fun ψ hψ => by
      rw [cofSat_dsubst] at hψ
      have hΦψ := faceSat_cons hψ (faceSat_mono ψ hΦ)
      have hΓψ := ctxRel_res ψ hΓ
      obtain ⟨RT, hRT⟩ := ht hΦψ hΓψ (semTyAt_u (l := l + 1) (Nat.lt_succ_self l))
      simp only [← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm] at hRT
      have hSp := splitElPer_res_eq (semTyAt_mono (Nat.le_succ l) hRT)
      rw [hSp]
      have hBψ := semTyAt_dsubst ψ hRB
      have hEqvTy := semTyAt_equivTy hRT hBψ
      have h0 := he hΦψ hΓψ (by
        rw [equivTy_dsubst, equivTy_tsubst, equivTy_tsubst]
        simpa only [Ty.dsubst, Ty.tsubst, Tm.tsubst_dsubst_comm, Tm.dsubst_comp] using hEqvTy)
      simpa only [Tm.tsubst_dsubst_comm, Tm.dsubst_comp] using h0)
  exact ⟨_, semTyAt_step_left hGlue fun _ => .el_lift _⟩

private theorem tmEqOk_cGlue_face {S : Sig} {d n l : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {φ : Cof d} {t e b : Tm d n}
    (hφ : CofEntails Φ φ) (ht : TermOk S (φ :: Φ) Γ t (.u l)) :
    TmEqOk S Φ Γ (.cGlue φ t e b) t (.u l) := by
  intro k ρ σ1 σ2 hΦ hΓ l0 R hR
  obtain ⟨_, _, hEq⟩ := semTyAt_u_inj hR
  subst hEq
  have hφρ : CofSat ρ φ := cofEntails_models hφ ρ hΦ
  have ht12 := ht (faceSat_cons hφρ hΦ) hΓ (semTyAt_u (l := l + 1) (Nat.lt_succ_self l))
  have hUv : PerValid S (UnivPer S l (d := k)) := perValid_univ
  have hφId : CofSat DSub.id (φ.dsubst ρ) :=
    (cofSat_dsubst DSub.id ρ φ).mpr (by simpa only [DSub.id_comp] using hφρ)
  exact hUv.trans (cGlue_face_ok hφId (hUv.refl_left ht12)) ht12

/-! ### 4C. `Glue` Introduction, Elimination, β & Typed η -/

private theorem tmEqOk_glueTm_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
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

private theorem tmEqOk_unglue_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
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

private theorem tmEqOk_glueTm_face {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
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

private theorem tmEqOk_unglue_face {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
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

private theorem tmEqOk_unglue_beta {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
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

private theorem tmEqOk_glue_eta {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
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

private theorem tmEqOk_com_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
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

private theorem tmEqOk_fhcom_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A A' : Ty d n} {r1 r2 r1' r2' : Dim d} {φ1 φ2 : Cof d}
    {t1 t2 : Tm (d + 1) n} {b1 b2 : Tm d n}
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
  have hFh := semTyAt_fhcom hRAm (r1.subst ρ) (r1'.subst ρ) (φ1.dsubst ρ) (φ2.dsubst ρ)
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

private theorem tmEqOk_com_refl {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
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

private theorem tmEqOk_com_face {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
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

private theorem tmEqOk_com_fhcom {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hA : TyOk S Φ Γ A)
    (ht : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift t A.dshift)
    (hb : TermOk S Φ Γ b A)
    (hbd : TmEqOk S (φ :: Φ) Γ (t.dsubst1 r) b A) :
    TmEqOk S Φ Γ (.com A.dshift r r' φ t b) (.fhcom A r r' φ t b) A := by
  have hCong : TermOk S Φ Γ (.fhcom A r r' φ t b) A :=
    tmEqOk_fhcom_cong hA (CofEntails.refl r) (CofEntails.refl r')
      ⟨CofEntails.head _ _, CofEntails.head _ _⟩ ht hb hbd
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  have hRv := semTyAt_valid hR
  have hFh12 := hCong hΦ hΓ hR
  have hA1 := semTyAt_refl_left hR
  have hEq1 := semTyAt_com_fhcom_eq hA1 (r.subst ρ) (r'.subst ρ) (φ.dsubst ρ)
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

private theorem tmEqOk_com_pi {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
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

private theorem tmEqOk_com_sigma {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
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

private theorem tmEqOk_com_pathP {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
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

private theorem tmEqOk_com_sum_inl {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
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

private theorem tmEqOk_com_sum_inr {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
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

private theorem tmEqOk_com_glue {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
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

private theorem tmEqOk_com_u {S : Sig} {d n j : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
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
  have hUv : PerValid S (UnivPer S j (d := k)) := perValid_univ
  have hCom12 := hCong hΦ hΓ hR
  have hΓ2 := ctxRel_refl_right hΓ
  have hEq2 := semTyAt_com_u_eq (S := S) (j := j) (r.subst ρ) (r'.subst ρ) (α.dsubst ρ)
    ((t.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)) ((b.dsubst ρ).tsubst σ2)
    (fun τ hτ => by
      rw [cofSat_dsubst] at hτ
      have h0 := ht (faceSat_dshift_cons_lift (faceSat_mono τ hΦ) hτ)
        (ctxRel_dshift_lift (ctxRel_res τ hΓ2)) (semTyAt_u (l := j + 1) (Nat.lt_succ_self j))
      rw [← TSub.dsubst_dshift, ← DSub.lift_comp, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm] at h0
      exact h0)
    (hb hΦ hΓ2 (semTyAt_u (l := j + 1) (Nat.lt_succ_self j)))
    (fun τ hτ => by
      rw [cofSat_dsubst] at hτ
      have h0 := hbd (faceSat_cons hτ (faceSat_mono τ hΦ)) (ctxRel_res τ hΓ2)
        (semTyAt_u (l := j + 1) (Nat.lt_succ_self j))
      rw [← Tm.dsubst_comp, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm, ← Tm.tsubst_dsubst_comm,
        tm_eval_dsubst1] at h0
      exact h0)
  rw [comUReduct_dsubst, comUReduct_tsubst]
  exact hUv.trans hCom12 hEq2

private theorem tmEqOk_fhcom_refl {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hrr : CofEntails Φ (.ceq r r'))
    (ht : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift t A.dshift)
    (hb : TermOk S Φ Γ b A)
    (hbd : TmEqOk S (φ :: Φ) Γ (t.dsubst1 r) b A) :
    TmEqOk S Φ Γ (.fhcom A r r' φ t b) b A := by
  intro k ρ σ1 σ2 hΦ hΓ l R hR
  have hRv := semTyAt_valid hR
  have hb12 := hb hΦ hΓ hR
  have hA1 := semTyAt_refl_left hR
  have hEq1 := semTyAt_fhcom_refl_eq hA1 (r.subst ρ) (r'.subst ρ) (φ.dsubst ρ)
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

private theorem tmEqOk_fhcom_face {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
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
  have hEq1 := semTyAt_fhcom_face_eq hA1 (r.subst ρ) (r'.subst ρ) (φ.dsubst ρ)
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

private theorem tmEqOk_fhcom_true {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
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

private theorem tmEqOk_fhcom_false {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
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

private theorem tmEqOk_fhcom_zero {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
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

private theorem tmEqOk_fhcom_succ {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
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
    tmEqOk_fhcom_cong tyOk_nat (CofEntails.refl r) (CofEntails.refl r')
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

private theorem tmEqOk_fhcom_inl {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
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
    tmEqOk_fhcom_cong (tyEqOk_sum hA hB) (CofEntails.refl r) (CofEntails.refl r')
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

private theorem tmEqOk_fhcom_inr {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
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
    tmEqOk_fhcom_cong (tyEqOk_sum hA hB) (CofEntails.refl r) (CofEntails.refl r')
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

/-! ## 5. Mutual Soundness of All Five Declarative `F3` Judgments & `SigWf` -/

private theorem ctxOk_weaken_face {S : Sig} {d : Nat} {Φ : FaceCtx d} {φ : Cof d} :
    ∀ {n : Nat} {Γ : Ctx d n}, CtxOk S Φ Γ → CtxOk S (φ :: Φ) Γ
  | _, .nil, _ => trivial
  | _, .snoc _ _, h => ⟨ctxOk_weaken_face h.1, tyOk_weaken_face h.2⟩

set_option maxHeartbeats 1600000 in
mutual
  /-- Semantic soundness of `CtxWf`. -/
  theorem interp_ctxWf {S_top S : Sig} (hPref : SigPrefix S S_top) (hSigOk : SigOk S_top S) :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}, CtxWf S Φ Γ → CtxOk S_top Φ Γ
    | _, _, _, _, .nil => by trivial
    | _, _, _, _, .snoc hΓ hA => by exact ⟨interp_ctxWf hPref hSigOk hΓ, (interp_tyWf hPref hSigOk hA).2⟩

  /-- Semantic soundness of `TyWf`. -/
  theorem interp_tyWf {S_top S : Sig} (hPref : SigPrefix S S_top) (hSigOk : SigOk S_top S) :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n},
        TyWf S Φ Γ A → CtxOk S_top Φ Γ ∧ TyOk S_top Φ Γ A
    | _, _, _, _, _, .empty hΓ => by exact ⟨interp_ctxWf hPref hSigOk hΓ, tyOk_empty⟩
    | _, _, _, _, _, .unit hΓ => by exact ⟨interp_ctxWf hPref hSigOk hΓ, tyOk_unit⟩
    | _, _, _, _, _, .bool hΓ => by exact ⟨interp_ctxWf hPref hSigOk hΓ, tyOk_bool⟩
    | _, _, _, _, _, .nat hΓ => by exact ⟨interp_ctxWf hPref hSigOk hΓ, tyOk_nat⟩
    | _, _, _, _, _, .sum hA hB => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyWf hPref hSigOk hB
      exact ⟨hΓ, tyEqOk_sum hA' hB'⟩
    | _, _, _, _, _, .pi hA hB => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyWf hPref hSigOk hB
      exact ⟨hΓ, tyEqOk_pi hA' hB'⟩
    | _, _, _, _, _, .sigma hA hB => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyWf hPref hSigOk hB
      exact ⟨hΓ, tyEqOk_sigma hA' hB'⟩
    | _, _, _, _, _, .pathP hA ha0 ha1 => by
      have ⟨_, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨hΓ, _, ha0'⟩ := interp_hasType hPref hSigOk ha0
      have ⟨_, _, ha1'⟩ := interp_hasType hPref hSigOk ha1
      exact ⟨hΓ, tyEqOk_pathP hA' ha0' ha1'⟩
    | _, _, _, _, _, .u l hΓ => by exact ⟨interp_ctxWf hPref hSigOk hΓ, tyOk_u l⟩
    | _, _, _, _, _, .el ha => by
      have ⟨hΓ, _, ha'⟩ := interp_hasType hPref hSigOk ha
      exact ⟨hΓ, tyEqOk_el ha'⟩
    | _, _, _, _, _, .glue hT hB he => by
      have ⟨_, hT'⟩ := interp_tyWf hPref hSigOk hT
      have ⟨hΓ, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, _, he'⟩ := interp_hasType hPref hSigOk he
      exact ⟨hΓ, tyEqOk_glue ⟨CofEntails.head _ _, CofEntails.head _ _⟩ hT' hB' he'⟩

  /-- Semantic soundness of `HasType`. -/
  theorem interp_hasType {S_top S : Sig} (hPref : SigPrefix S S_top) (hSigOk : SigOk S_top S) :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n},
        HasType S Φ Γ t A → CtxOk S_top Φ Γ ∧ TyOk S_top Φ Γ A ∧ TermOk S_top Φ Γ t A
    | _, _, _, _, _, _, .var hΓ x => by
      have hΓ' := interp_ctxWf hPref hSigOk hΓ
      exact ⟨hΓ', ctxOk_lookup hΓ' x, termOk_var x⟩
    | _, _, _, _, _, _, .const hΓ hlook => by
      have hΓ' := interp_ctxWf hPref hSigOk hΓ
      exact ⟨hΓ', tyOk_closedShift (hSigOk _ _ hlook).1, termOk_const hPref hSigOk hlook⟩
    | _, _, _, _, _, _, .emptyRec hC ht => by
      have ⟨_, hC'⟩ := interp_tyWf hPref hSigOk hC
      have ⟨hΓ, _, ht'⟩ := interp_hasType hPref hSigOk ht
      exact ⟨hΓ, tyOk_tsubst1 tyOk_empty hC' ht', tmEqOk_emptyRec_cong ht'⟩
    | _, _, _, _, _, _, .tt hΓ => by exact ⟨interp_ctxWf hPref hSigOk hΓ, tyOk_unit, termOk_tt⟩
    | _, _, _, _, _, _, .true hΓ => by exact ⟨interp_ctxWf hPref hSigOk hΓ, tyOk_bool, termOk_true⟩
    | _, _, _, _, _, _, .false hΓ => by exact ⟨interp_ctxWf hPref hSigOk hΓ, tyOk_bool, termOk_false⟩
    | _, _, _, _, _, _, .boolRec hC ht hu0 hu1 => by
      have ⟨_, hC'⟩ := interp_tyWf hPref hSigOk hC
      have ⟨hΓ, _, ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨_, _, hu0'⟩ := interp_hasType hPref hSigOk hu0
      have ⟨_, _, hu1'⟩ := interp_hasType hPref hSigOk hu1
      exact ⟨hΓ, tyOk_tsubst1 tyOk_bool hC' ht', tmEqOk_boolRec_cong hC' ht' hu0' hu1'⟩
    | _, _, _, _, _, _, .zero hΓ => by exact ⟨interp_ctxWf hPref hSigOk hΓ, tyOk_nat, termOk_zero⟩
    | _, _, _, _, _, _, .succ ht => by
      have ⟨hΓ, _, ht'⟩ := interp_hasType hPref hSigOk ht
      exact ⟨hΓ, tyOk_nat, tmEqOk_succ_cong ht'⟩
    | _, _, _, _, _, _, .natRec hC hz hs ht => by
      have ⟨_, hC'⟩ := interp_tyWf hPref hSigOk hC
      have ⟨hΓ, _, hz'⟩ := interp_hasType hPref hSigOk hz
      have ⟨_, _, hs'⟩ := interp_hasType hPref hSigOk hs
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      exact ⟨hΓ, tyOk_tsubst1 tyOk_nat hC' ht', tmEqOk_natRec_cong hC' hz' hs' ht'⟩
    | _, _, _, _, _, _, .inl hA hB ht => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      exact ⟨hΓ, tyEqOk_sum hA' hB', tmEqOk_inl_cong ht'⟩
    | _, _, _, _, _, _, .inr hA hB hu => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, _, hu'⟩ := interp_hasType hPref hSigOk hu
      exact ⟨hΓ, tyEqOk_sum hA' hB', tmEqOk_inr_cong hu'⟩
    | _, _, _, _, _, _, .sumRec hA hB hC hu hv ht => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, hC'⟩ := interp_tyWf hPref hSigOk hC
      have ⟨_, _, hu'⟩ := interp_hasType hPref hSigOk hu
      have ⟨_, _, hv'⟩ := interp_hasType hPref hSigOk hv
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      exact ⟨hΓ, tyOk_tsubst1 (tyEqOk_sum hA' hB') hC' ht',
        tmEqOk_sumRec_cong hA' hB' hC' hu' hv' ht'⟩
    | _, _, _, _, _, _, .lam hA ht => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hB', ht'⟩ := interp_hasType hPref hSigOk ht
      exact ⟨hΓ, tyEqOk_pi hA' hB', tmEqOk_lam_cong ht'⟩
    | _, _, _, _, _, _, .app hf hu => by
      have ⟨hΓ, hPi', hf'⟩ := interp_hasType hPref hSigOk hf
      have ⟨_, _, hu'⟩ := interp_hasType hPref hSigOk hu
      exact ⟨hΓ, tyEqOk_pi_inj_cod hPi' hu', tmEqOk_app_cong hPi' hf' hu'⟩
    | _, _, _, _, _, _, .pair hA hB ht hu => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨_, _, hu'⟩ := interp_hasType hPref hSigOk hu
      exact ⟨hΓ, tyEqOk_sigma hA' hB', tmEqOk_pair_cong ht' hu'⟩
    | _, _, _, _, _, _, .fst hp => by
      have ⟨hΓ, hSig', hp'⟩ := interp_hasType hPref hSigOk hp
      exact ⟨hΓ, tyEqOk_sigma_inj_dom hSig', tmEqOk_fst_cong hSig' hp'⟩
    | _, _, _, _, _, _, .snd hp => by
      have ⟨hΓ, hSig', hp'⟩ := interp_hasType hPref hSigOk hp
      have hfst' : TermOk S_top _ _ (.fst _) _ := tmEqOk_fst_cong hSig' hp'
      exact ⟨hΓ, tyEqOk_sigma_inj_cod hSig' hfst', tmEqOk_snd_cong hSig' hp'⟩
    | _, _, _, _, _, _, .plam hA ht h0 h1 => by
      have ⟨_, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨hΓ, _, h0'⟩ := interp_tmEq hPref hSigOk h0
      have ⟨_, _, h1'⟩ := interp_tmEq hPref hSigOk h1
      exact ⟨hΓ, tyEqOk_pathP hA' (tmEqOk_refl_right h0') (tmEqOk_refl_right h1'),
        tmEqOk_plam_cong ht' h0' h1'⟩
    | _, _, _, _, _, _, .papp hp r => by
      have ⟨hΓ, hPath', hp'⟩ := interp_hasType hPref hSigOk hp
      exact ⟨hΓ, tyEqOk_pathP_inj_ty r hPath', tmEqOk_papp_cong hPath' hp' (CofEntails.refl r)⟩
    | _, _, _, _, _, _, .abort hbot hA => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      exact ⟨hΓ, hA', termOk_abort hbot⟩
    | _, _, _, _, _, _, .split hcov hA ht hu hov => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨_, _, hu'⟩ := interp_hasType hPref hSigOk hu
      have ⟨_, _, hov'⟩ := interp_tmEq hPref hSigOk hov
      exact ⟨hΓ, hA', tmEqOk_split_cong hcov ⟨CofEntails.head _ _, CofEntails.head _ _⟩
        ⟨CofEntails.head _ _, CofEntails.head _ _⟩ ht' hu' hov'⟩
    | _, _, _, _, _, _, .com hA ht hb hbd => by
      have ⟨_, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨hΓ, _, hb'⟩ := interp_hasType hPref hSigOk hb
      have ⟨_, _, hbd'⟩ := interp_tmEq hPref hSigOk hbd
      exact ⟨hΓ, tyOk_dsubst1 _ hA', tmEqOk_com_cong hA' (CofEntails.refl _) (CofEntails.refl _)
        ⟨CofEntails.head _ _, CofEntails.head _ _⟩ ht' hb' hbd'⟩
    | _, _, _, _, _, _, .fhcom _ hA ht hb hbd => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨_, _, hb'⟩ := interp_hasType hPref hSigOk hb
      have ⟨_, _, hbd'⟩ := interp_tmEq hPref hSigOk hbd
      exact ⟨hΓ, hA', tmEqOk_fhcom_cong hA' (CofEntails.refl _) (CofEntails.refl _)
        ⟨CofEntails.head _ _, CofEntails.head _ _⟩ ht' hb' hbd'⟩
    | _, _, _, _, _, _, .ann hA ht => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      exact ⟨hΓ, hA', tmEqOk_ann_cong ht'⟩
    | _, _, _, _, _, _, .cEmpty l hΓ => by exact ⟨interp_ctxWf hPref hSigOk hΓ, tyOk_u l, termOk_cEmpty l⟩
    | _, _, _, _, _, _, .cUnit l hΓ => by exact ⟨interp_ctxWf hPref hSigOk hΓ, tyOk_u l, termOk_cUnit l⟩
    | _, _, _, _, _, _, .cBool l hΓ => by exact ⟨interp_ctxWf hPref hSigOk hΓ, tyOk_u l, termOk_cBool l⟩
    | _, _, _, _, _, _, .cNat l hΓ => by exact ⟨interp_ctxWf hPref hSigOk hΓ, tyOk_u l, termOk_cNat l⟩
    | _, _, _, _, _, _, .cU hjl hΓ => by exact ⟨interp_ctxWf hPref hSigOk hΓ, tyOk_u _, termOk_cU hjl⟩
    | _, _, _, _, _, _, .cSum ha hb => by
      have ⟨hΓ, _, ha'⟩ := interp_hasType hPref hSigOk ha
      have ⟨_, _, hb'⟩ := interp_hasType hPref hSigOk hb
      exact ⟨hΓ, tyOk_u _, tmEqOk_cSum_cong ha' hb'⟩
    | _, _, _, _, _, _, .cPi ha hb => by
      have ⟨hΓ, _, ha'⟩ := interp_hasType hPref hSigOk ha
      have ⟨_, _, hb'⟩ := interp_hasType hPref hSigOk hb
      exact ⟨hΓ, tyOk_u _, tmEqOk_cPi_cong ha' hb'⟩
    | _, _, _, _, _, _, .cSigma ha hb => by
      have ⟨hΓ, _, ha'⟩ := interp_hasType hPref hSigOk ha
      have ⟨_, _, hb'⟩ := interp_hasType hPref hSigOk hb
      exact ⟨hΓ, tyOk_u _, tmEqOk_cSigma_cong ha' hb'⟩
    | _, _, _, _, _, _, .cPathP ha ha0 ha1 => by
      have ⟨_, _, ha'⟩ := interp_hasType hPref hSigOk ha
      have ⟨hΓ, _, ha0'⟩ := interp_hasType hPref hSigOk ha0
      have ⟨_, _, ha1'⟩ := interp_hasType hPref hSigOk ha1
      exact ⟨hΓ, tyOk_u _, tmEqOk_cPathP_cong ha' ha0' ha1'⟩
    | _, _, _, _, _, _, .cGlue ht hb he => by
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨hΓ, _, hb'⟩ := interp_hasType hPref hSigOk hb
      have ⟨_, _, he'⟩ := interp_hasType hPref hSigOk he
      exact ⟨hΓ, tyOk_u _, tmEqOk_cGlue_cong ⟨CofEntails.head _ _, CofEntails.head _ _⟩ ht' hb' he'⟩
    | _, _, _, _, _, _, .lift ha => by
      have ⟨hΓ, _, ha'⟩ := interp_hasType hPref hSigOk ha
      exact ⟨hΓ, tyOk_u _, tmEqOk_lift_cong ha'⟩
    | _, _, _, _, _, _, .glueTm hT hB he ht ha hcoh => by
      have ⟨_, hT'⟩ := interp_tyWf hPref hSigOk hT
      have ⟨hΓ, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, _, he'⟩ := interp_hasType hPref hSigOk he
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨_, _, ha'⟩ := interp_hasType hPref hSigOk ha
      have ⟨_, _, hcoh'⟩ := interp_tmEq hPref hSigOk hcoh
      exact ⟨hΓ, tyEqOk_glue ⟨CofEntails.head _ _, CofEntails.head _ _⟩ hT' hB' he',
        tmEqOk_glueTm_cong ⟨CofEntails.head _ _, CofEntails.head _ _⟩ hT' hB' he' ht' ha' hcoh'⟩
    | _, _, _, _, _, _, .unglue hT hB he hg => by
      have ⟨_, hT'⟩ := interp_tyWf hPref hSigOk hT
      have ⟨hΓ, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, _, he'⟩ := interp_hasType hPref hSigOk he
      have ⟨_, _, hg'⟩ := interp_hasType hPref hSigOk hg
      exact ⟨hΓ, hB', tmEqOk_unglue_cong ⟨CofEntails.head _ _, CofEntails.head _ _⟩ hT' hB' he' hg'⟩
    | _, _, _, _, _, _, .conv ht hAB => by
      have ⟨hΓ, _, ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨_, hAB'⟩ := interp_tyEq hPref hSigOk hAB
      exact ⟨hΓ, tyEqOk_refl_right hAB', tmEqOk_conv ht' hAB'⟩

  /-- Semantic soundness of `TyEq`. -/
  theorem interp_tyEq {S_top S : Sig} (hPref : SigPrefix S S_top) (hSigOk : SigOk S_top S) :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n},
        TyEq S Φ Γ A B → CtxOk S_top Φ Γ ∧ TyEqOk S_top Φ Γ A B
    | _, _, _, _, _, _, .refl hA => by exact interp_tyWf hPref hSigOk hA
    | _, _, _, _, _, _, .sym hAB => by
      have ⟨hΓ, hAB'⟩ := interp_tyEq hPref hSigOk hAB
      exact ⟨hΓ, tyEqOk_sym hAB'⟩
    | _, _, _, _, _, _, .trans hAB hBC => by
      have ⟨hΓ, hAB'⟩ := interp_tyEq hPref hSigOk hAB
      have ⟨_, hBC'⟩ := interp_tyEq hPref hSigOk hBC
      exact ⟨hΓ, tyEqOk_trans hAB' hBC'⟩
    | _, _, _, _, _, _, .absurd hbot hA _ => by
      have ⟨hΓ, _⟩ := interp_tyWf hPref hSigOk hA
      exact ⟨hΓ, tyEqOk_absurd hbot⟩
    | _, _, _, _, _, _, .split hcov hA _ h1 h2 => by
      have ⟨hΓ, _⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, h1'⟩ := interp_tyEq hPref hSigOk h1
      have ⟨_, h2'⟩ := interp_tyEq hPref hSigOk h2
      exact ⟨hΓ, tyEqOk_split hcov h1' h2'⟩
    | _, _, _, _, _, _, .sum hA hB => by
      have ⟨hΓ, hA'⟩ := interp_tyEq hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyEq hPref hSigOk hB
      exact ⟨hΓ, tyEqOk_sum hA' hB'⟩
    | _, _, _, _, _, _, .pi _ hA hB => by
      have ⟨hΓ, hA'⟩ := interp_tyEq hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyEq hPref hSigOk hB
      exact ⟨hΓ, tyEqOk_pi hA' hB'⟩
    | _, _, _, _, _, _, .sigma _ hA hB => by
      have ⟨hΓ, hA'⟩ := interp_tyEq hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyEq hPref hSigOk hB
      exact ⟨hΓ, tyEqOk_sigma hA' hB'⟩
    | _, _, _, _, _, _, .pathP hA ha0 ha1 => by
      have ⟨_, hA'⟩ := interp_tyEq hPref hSigOk hA
      have ⟨hΓ, _, ha0'⟩ := interp_tmEq hPref hSigOk ha0
      have ⟨_, _, ha1'⟩ := interp_tmEq hPref hSigOk ha1
      exact ⟨hΓ, tyEqOk_pathP hA' ha0' ha1'⟩
    | _, _, _, _, _, _, .el_cong ha => by
      have ⟨hΓ, _, ha'⟩ := interp_tmEq hPref hSigOk ha
      exact ⟨hΓ, tyEqOk_el ha'⟩
    | _, _, _, _, _, _, .el_cEmpty l hΓ => by exact ⟨interp_ctxWf hPref hSigOk hΓ, tyEqOk_el_cEmpty l⟩
    | _, _, _, _, _, _, .el_cUnit l hΓ => by exact ⟨interp_ctxWf hPref hSigOk hΓ, tyEqOk_el_cUnit l⟩
    | _, _, _, _, _, _, .el_cBool l hΓ => by exact ⟨interp_ctxWf hPref hSigOk hΓ, tyEqOk_el_cBool l⟩
    | _, _, _, _, _, _, .el_cNat l hΓ => by exact ⟨interp_ctxWf hPref hSigOk hΓ, tyEqOk_el_cNat l⟩
    | _, _, _, _, _, _, .el_cU hjl hΓ => by exact ⟨interp_ctxWf hPref hSigOk hΓ, tyEqOk_el_cU hjl⟩
    | _, _, _, _, _, _, .el_cSum ha hb => by
      have ⟨hΓ, _, ha'⟩ := interp_hasType hPref hSigOk ha
      have ⟨_, _, hb'⟩ := interp_hasType hPref hSigOk hb
      exact ⟨hΓ, tyEqOk_el_cSum ha' hb'⟩
    | _, _, _, _, _, _, .el_cPi ha hb => by
      have ⟨hΓ, _, ha'⟩ := interp_hasType hPref hSigOk ha
      have ⟨_, _, hb'⟩ := interp_hasType hPref hSigOk hb
      exact ⟨hΓ, tyEqOk_el_cPi ha' hb'⟩
    | _, _, _, _, _, _, .el_cSigma ha hb => by
      have ⟨hΓ, _, ha'⟩ := interp_hasType hPref hSigOk ha
      have ⟨_, _, hb'⟩ := interp_hasType hPref hSigOk hb
      exact ⟨hΓ, tyEqOk_el_cSigma ha' hb'⟩
    | _, _, _, _, _, _, .el_cPathP ha ha0 ha1 => by
      have ⟨_, _, ha'⟩ := interp_hasType hPref hSigOk ha
      have ⟨hΓ, _, ha0'⟩ := interp_hasType hPref hSigOk ha0
      have ⟨_, _, ha1'⟩ := interp_hasType hPref hSigOk ha1
      exact ⟨hΓ, tyEqOk_el_cPathP ha' ha0' ha1'⟩
    | _, _, _, _, _, _, .el_cGlue ht hb he => by
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨hΓ, _, hb'⟩ := interp_hasType hPref hSigOk hb
      have ⟨_, _, he'⟩ := interp_hasType hPref hSigOk he
      exact ⟨hΓ, tyEqOk_el_cGlue ht' hb' he'⟩
    | _, _, _, _, _, _, .el_lift ha => by
      have ⟨hΓ, _, ha'⟩ := interp_hasType hPref hSigOk ha
      exact ⟨hΓ, tyEqOk_el_lift ha'⟩
    | _, _, _, _, _, _, .glue_face hφ hT hB _ => by
      have ⟨_, hT'⟩ := interp_tyWf hPref hSigOk hT
      have ⟨hΓ, _⟩ := interp_tyWf hPref hSigOk hB
      exact ⟨hΓ, tyEqOk_glue_face hφ hT'⟩
    | _, _, _, _, _, _, .glue_cong hφ hT hB he => by
      have ⟨_, hT'⟩ := interp_tyEq hPref hSigOk hT
      have ⟨hΓ, hB'⟩ := interp_tyEq hPref hSigOk hB
      have ⟨_, _, he'⟩ := interp_tmEq hPref hSigOk he
      exact ⟨hΓ, tyEqOk_glue hφ hT' hB' he'⟩
    | _, _, _, _, _, _, .sum_inj_l h => by
      have ⟨hΓ, h'⟩ := interp_tyEq hPref hSigOk h
      exact ⟨hΓ, tyEqOk_sum_inj_l h'⟩
    | _, _, _, _, _, _, .sum_inj_r h => by
      have ⟨hΓ, h'⟩ := interp_tyEq hPref hSigOk h
      exact ⟨hΓ, tyEqOk_sum_inj_r h'⟩
    | _, _, _, _, _, _, .pi_inj_dom h => by
      have ⟨hΓ, h'⟩ := interp_tyEq hPref hSigOk h
      exact ⟨hΓ, tyEqOk_pi_inj_dom h'⟩
    | _, _, _, _, _, _, .pi_inj_cod h ha => by
      have ⟨hΓ, h'⟩ := interp_tyEq hPref hSigOk h
      have ⟨_, _, ha'⟩ := interp_hasType hPref hSigOk ha
      exact ⟨hΓ, tyEqOk_pi_inj_cod h' ha'⟩
    | _, _, _, _, _, _, .sigma_inj_dom h => by
      have ⟨hΓ, h'⟩ := interp_tyEq hPref hSigOk h
      exact ⟨hΓ, tyEqOk_sigma_inj_dom h'⟩
    | _, _, _, _, _, _, .sigma_inj_cod h ha => by
      have ⟨hΓ, h'⟩ := interp_tyEq hPref hSigOk h
      have ⟨_, _, ha'⟩ := interp_hasType hPref hSigOk ha
      exact ⟨hΓ, tyEqOk_sigma_inj_cod h' ha'⟩
    | _, _, _, _, _, _, .pathP_inj_ty r h => by
      have ⟨hΓ, h'⟩ := interp_tyEq hPref hSigOk h
      exact ⟨hΓ, tyEqOk_pathP_inj_ty r h'⟩
    | _, _, _, _, _, _, .u_pred_inj h => by
      have ⟨hΓ, h'⟩ := interp_tyEq hPref hSigOk h
      exact ⟨hΓ, tyEqOk_u_pred_inj h'⟩
    | _, _, _, _, _, _, .u_succ_cong h => by
      have ⟨hΓ, h'⟩ := interp_tyEq hPref hSigOk h
      exact ⟨hΓ, tyEqOk_u_succ_cong h'⟩

  /-- Semantic soundness of `TmEq`. -/
  theorem interp_tmEq {S_top S : Sig} (hPref : SigPrefix S S_top) (hSigOk : SigOk S_top S) :
      ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t u : Tm d n} {A : Ty d n},
        TmEq S Φ Γ t u A → CtxOk S_top Φ Γ ∧ TyOk S_top Φ Γ A ∧ TmEqOk S_top Φ Γ t u A
    | _, _, _, _, _, _, _, .refl ht => by exact interp_hasType hPref hSigOk ht
    | _, _, _, _, _, _, _, .sym htu => by
      have ⟨hΓ, hA, htu'⟩ := interp_tmEq hPref hSigOk htu
      exact ⟨hΓ, hA, tmEqOk_sym htu'⟩
    | _, _, _, _, _, _, _, .trans htu huw => by
      have ⟨hΓ, hA, htu'⟩ := interp_tmEq hPref hSigOk htu
      have ⟨_, _, huw'⟩ := interp_tmEq hPref hSigOk huw
      exact ⟨hΓ, hA, tmEqOk_trans htu' huw'⟩
    | _, _, _, _, _, _, _, .conv htu hAB => by
      have ⟨hΓ, _, htu'⟩ := interp_tmEq hPref hSigOk htu
      have ⟨_, hAB'⟩ := interp_tyEq hPref hSigOk hAB
      exact ⟨hΓ, tyEqOk_refl_right hAB', tmEqOk_conv htu' hAB'⟩
    | _, _, _, _, _, _, _, .absurd hbot ht _ => by
      have ⟨hΓ, hA, _⟩ := interp_hasType hPref hSigOk ht
      exact ⟨hΓ, hA, tmEqOk_absurd hbot⟩
    | _, _, _, _, _, _, _, .split hcov ht _ h1 h2 => by
      have ⟨hΓ, hA, _⟩ := interp_hasType hPref hSigOk ht
      have ⟨_, _, h1'⟩ := interp_tmEq hPref hSigOk h1
      have ⟨_, _, h2'⟩ := interp_tmEq hPref hSigOk h2
      exact ⟨hΓ, hA, tmEqOk_split hcov h1' h2'⟩
    | _, _, _, _, _, _, _, .const_delta hΓ hlook => by
      have hΓ' := interp_ctxWf hPref hSigOk hΓ
      exact ⟨hΓ', tyOk_closedShift (hSigOk _ _ hlook).1, tmEqOk_const_delta hPref hSigOk hlook⟩
    | _, _, _, _, _, _, _, .ann_beta hA ht => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      exact ⟨hΓ, hA', tmEqOk_ann_beta ht'⟩
    | _, _, _, _, _, _, _, .unit_eta ht hu => by
      have ⟨hΓ, hA, ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨_, _, hu'⟩ := interp_hasType hPref hSigOk hu
      exact ⟨hΓ, hA, tmEqOk_unit_eta ht' hu'⟩
    | _, _, _, _, _, _, _, .boolRec_true _ hu0 _ => by
      have ⟨hΓ, hA, hu0'⟩ := interp_hasType hPref hSigOk hu0
      exact ⟨hΓ, hA, tmEqOk_boolRec_true hu0'⟩
    | _, _, _, _, _, _, _, .boolRec_false _ _ hu1 => by
      have ⟨hΓ, hA, hu1'⟩ := interp_hasType hPref hSigOk hu1
      exact ⟨hΓ, hA, tmEqOk_boolRec_false hu1'⟩
    | _, _, _, _, _, _, _, .natRec_zero _ hz _ => by
      have ⟨hΓ, hA, hz'⟩ := interp_hasType hPref hSigOk hz
      exact ⟨hΓ, hA, tmEqOk_natRec_zero hz'⟩
    | _, _, _, _, _, _, _, .natRec_succ hC hz hs ht => by
      have ⟨_, hC'⟩ := interp_tyWf hPref hSigOk hC
      have ⟨hΓ, _, hz'⟩ := interp_hasType hPref hSigOk hz
      have ⟨_, _, hs'⟩ := interp_hasType hPref hSigOk hs
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      exact ⟨hΓ, tyOk_tsubst1 tyOk_nat hC' (tmEqOk_succ_cong ht'),
        tmEqOk_natRec_succ hC' hz' hs' ht'⟩
    | _, _, _, _, _, _, _, .sumRec_inl hA hB hC hu _ ha => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, hC'⟩ := interp_tyWf hPref hSigOk hC
      have ⟨_, _, hu'⟩ := interp_hasType hPref hSigOk hu
      have ⟨_, _, ha'⟩ := interp_hasType hPref hSigOk ha
      exact ⟨hΓ, tyOk_tsubst1 (tyEqOk_sum hA' hB') hC' (tmEqOk_inl_cong ha'),
        tmEqOk_sumRec_inl hA' hu' ha'⟩
    | _, _, _, _, _, _, _, .sumRec_inr hA hB hC _ hv hb => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, hC'⟩ := interp_tyWf hPref hSigOk hC
      have ⟨_, _, hv'⟩ := interp_hasType hPref hSigOk hv
      have ⟨_, _, hb'⟩ := interp_hasType hPref hSigOk hb
      exact ⟨hΓ, tyOk_tsubst1 (tyEqOk_sum hA' hB') hC' (tmEqOk_inr_cong hb'),
        tmEqOk_sumRec_inr hB' hv' hb'⟩
    | _, _, _, _, _, _, _, .pi_beta hA ht hu => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hB', ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨_, _, hu'⟩ := interp_hasType hPref hSigOk hu
      exact ⟨hΓ, tyOk_tsubst1 hA' hB' hu', tmEqOk_pi_beta hA' ht' hu'⟩
    | _, _, _, _, _, _, _, .pi_eta _ hf _ heq => by
      have ⟨hΓ, hPi', _⟩ := interp_hasType hPref hSigOk hf
      have ⟨_, _, heq'⟩ := interp_tmEq hPref hSigOk heq
      exact ⟨hΓ, hPi', tmEqOk_pi_eta heq'⟩
    | _, _, _, _, _, _, _, .sigma_fst_beta _ _ ht _ => by
      have ⟨hΓ, hA', ht'⟩ := interp_hasType hPref hSigOk ht
      exact ⟨hΓ, hA', tmEqOk_sigma_fst_beta ht'⟩
    | _, _, _, _, _, _, _, .sigma_snd_beta _ _ _ hu => by
      have ⟨hΓ, hB', hu'⟩ := interp_hasType hPref hSigOk hu
      exact ⟨hΓ, hB', tmEqOk_sigma_snd_beta hu'⟩
    | _, _, _, _, _, _, _, .sigma_eta hp _ hfst hsnd => by
      have ⟨hΓ, hSig', _⟩ := interp_hasType hPref hSigOk hp
      have ⟨_, _, hfst'⟩ := interp_tmEq hPref hSigOk hfst
      have ⟨_, _, hsnd'⟩ := interp_tmEq hPref hSigOk hsnd
      exact ⟨hΓ, hSig', tmEqOk_sigma_eta hfst' hsnd'⟩
    | _, _, _, _, _, _, _, .papp_plam r hA ht h0 _ => by
      have ⟨_, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨hΓ, _, _⟩ := interp_tmEq hPref hSigOk h0
      exact ⟨hΓ, tyOk_dsubst1 r hA', tmEqOk_papp_plam r ht'⟩
    | _, _, _, _, _, _, _, .papp_zero hp => by
      have ⟨hΓ, hPath', hp'⟩ := interp_hasType hPref hSigOk hp
      exact ⟨hΓ, tyEqOk_pathP_inj_ty .zero hPath', tmEqOk_papp_zero hPath' hp'⟩
    | _, _, _, _, _, _, _, .papp_one hp => by
      have ⟨hΓ, hPath', hp'⟩ := interp_hasType hPref hSigOk hp
      exact ⟨hΓ, tyEqOk_pathP_inj_ty .one hPath', tmEqOk_papp_one hPath' hp'⟩
    | _, _, _, _, _, _, _, .pathP_eta hp _ heq => by
      have ⟨hΓ, hPath', hp'⟩ := interp_hasType hPref hSigOk hp
      have ⟨_, _, heq'⟩ := interp_tmEq hPref hSigOk heq
      exact ⟨hΓ, hPath', tmEqOk_pathP_eta hp' heq'⟩
    | _, _, _, _, _, _, _, .split_l hφ hA ht _ _ => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      exact ⟨hΓ, hA', tmEqOk_split_l hφ ht'⟩
    | _, _, _, _, _, _, _, .split_r hψ hA _ hu hov => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, _, hu'⟩ := interp_hasType hPref hSigOk hu
      have ⟨_, _, hov'⟩ := interp_tmEq hPref hSigOk hov
      exact ⟨hΓ, hA', tmEqOk_split_r hψ hu' hov'⟩
    | _, _, _, _, _, _, _, .com_refl hrr hA _ hb _ => by
      have ⟨_, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨hΓ, _, hb'⟩ := interp_hasType hPref hSigOk hb
      exact ⟨hΓ, tyOk_dsubst1 _ hA', tmEqOk_com_refl hrr hb'⟩
    | _, _, _, _, _, _, _, .com_face hφ hA ht hb hbd => by
      have ⟨_, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨hΓ, _, _⟩ := interp_hasType hPref hSigOk hb
      have ⟨_, _, hbd'⟩ := interp_tmEq hPref hSigOk hbd
      exact ⟨hΓ, tyOk_dsubst1 _ hA', tmEqOk_com_face hφ ht' hbd'⟩
    | _, _, _, _, _, _, _, .com_fhcom _ hA ht hb hbd => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨_, _, hb'⟩ := interp_hasType hPref hSigOk hb
      have ⟨_, _, hbd'⟩ := interp_tmEq hPref hSigOk hbd
      exact ⟨hΓ, hA', tmEqOk_com_fhcom hA' ht' hb' hbd'⟩
    | _, _, _, _, _, _, _, .com_pi hA hB ht hb hbd => by
      have ⟨_, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨hΓ, _, hb'⟩ := interp_hasType hPref hSigOk hb
      have ⟨_, _, hbd'⟩ := interp_tmEq hPref hSigOk hbd
      exact ⟨hΓ, tyOk_dsubst1 _ (tyEqOk_pi hA' hB'), tmEqOk_com_pi hA' hB' ht' hb' hbd'⟩
    | _, _, _, _, _, _, _, .com_sigma hA hB ht hb hbd => by
      have ⟨_, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨hΓ, _, hb'⟩ := interp_hasType hPref hSigOk hb
      have ⟨_, _, hbd'⟩ := interp_tmEq hPref hSigOk hbd
      exact ⟨hΓ, tyOk_dsubst1 _ (tyEqOk_sigma hA' hB'), tmEqOk_com_sigma hA' hB' ht' hb' hbd'⟩
    | _, _, _, _, _, _, _, .com_pathP hA ha0 ha1 ht hb hbd => by
      have ⟨_, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, _, ha0'⟩ := interp_hasType hPref hSigOk ha0
      have ⟨_, _, ha1'⟩ := interp_hasType hPref hSigOk ha1
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨hΓ, _, hb'⟩ := interp_hasType hPref hSigOk hb
      have ⟨_, _, hbd'⟩ := interp_tmEq hPref hSigOk hbd
      exact ⟨hΓ, tyOk_dsubst1 _ (tyEqOk_pathP hA' ha0' ha1'),
        tmEqOk_com_pathP hA' ha0' ha1' ht' hb' hbd'⟩
    | _, _, _, _, _, _, _, .com_sum_inl hA hB ht ht0 hteq hb hb0 hbeq hbd hbd0 => by
      have ⟨_, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨_, _, ht0'⟩ := interp_hasType hPref hSigOk ht0
      have ⟨_, _, hteq'⟩ := interp_tmEq hPref hSigOk hteq
      have ⟨hΓ, _, hb'⟩ := interp_hasType hPref hSigOk hb
      have ⟨_, _, hb0'⟩ := interp_hasType hPref hSigOk hb0
      have ⟨_, _, hbeq'⟩ := interp_tmEq hPref hSigOk hbeq
      have ⟨_, _, hbd'⟩ := interp_tmEq hPref hSigOk hbd
      have ⟨_, _, hbd0'⟩ := interp_tmEq hPref hSigOk hbd0
      exact ⟨hΓ, tyOk_dsubst1 _ (tyEqOk_sum hA' hB'),
        tmEqOk_com_sum_inl hA' hB' ht' ht0' hteq' hb' hb0' hbeq' hbd' hbd0'⟩
    | _, _, _, _, _, _, _, .com_sum_inr hA hB ht ht0 hteq hb hb0 hbeq hbd hbd0 => by
      have ⟨_, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨_, _, ht0'⟩ := interp_hasType hPref hSigOk ht0
      have ⟨_, _, hteq'⟩ := interp_tmEq hPref hSigOk hteq
      have ⟨hΓ, _, hb'⟩ := interp_hasType hPref hSigOk hb
      have ⟨_, _, hb0'⟩ := interp_hasType hPref hSigOk hb0
      have ⟨_, _, hbeq'⟩ := interp_tmEq hPref hSigOk hbeq
      have ⟨_, _, hbd'⟩ := interp_tmEq hPref hSigOk hbd
      have ⟨_, _, hbd0'⟩ := interp_tmEq hPref hSigOk hbd0
      exact ⟨hΓ, tyOk_dsubst1 _ (tyEqOk_sum hA' hB'),
        tmEqOk_com_sum_inr hA' hB' ht' ht0' hteq' hb' hb0' hbeq' hbd' hbd0'⟩
    | _, _, _, _, _, _, _, .com_glue hT hB he ht hb hbd => by
      have ⟨_, hT'⟩ := interp_tyWf hPref hSigOk hT
      have ⟨_, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, _, he'⟩ := interp_hasType hPref hSigOk he
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨hΓ, _, hb'⟩ := interp_hasType hPref hSigOk hb
      have ⟨_, _, hbd'⟩ := interp_tmEq hPref hSigOk hbd
      exact ⟨hΓ, tyOk_dsubst1 _ (tyEqOk_glue ⟨CofEntails.head _ _, CofEntails.head _ _⟩ hT' hB' he'),
        tmEqOk_com_glue hT' hB' he' ht' hb' hbd'⟩
    | _, _, _, _, _, _, _, .com_u hΓ ht hb hbd => by
      have hΓ' := interp_ctxWf hPref hSigOk hΓ
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨_, _, hb'⟩ := interp_hasType hPref hSigOk hb
      have ⟨_, _, hbd'⟩ := interp_tmEq hPref hSigOk hbd
      exact ⟨hΓ', tyOk_u _, tmEqOk_com_u ht' hb' hbd'⟩
    | _, _, _, _, _, _, _, .lift_cEmpty l hΓ => by exact ⟨interp_ctxWf hPref hSigOk hΓ, tyOk_u _, tmEqOk_lift_cEmpty l⟩
    | _, _, _, _, _, _, _, .lift_cUnit l hΓ => by exact ⟨interp_ctxWf hPref hSigOk hΓ, tyOk_u _, tmEqOk_lift_cUnit l⟩
    | _, _, _, _, _, _, _, .lift_cBool l hΓ => by exact ⟨interp_ctxWf hPref hSigOk hΓ, tyOk_u _, tmEqOk_lift_cBool l⟩
    | _, _, _, _, _, _, _, .lift_cNat l hΓ => by exact ⟨interp_ctxWf hPref hSigOk hΓ, tyOk_u _, tmEqOk_lift_cNat l⟩
    | _, _, _, _, _, _, _, .lift_cU hjl hΓ => by exact ⟨interp_ctxWf hPref hSigOk hΓ, tyOk_u _, tmEqOk_lift_cU hjl⟩
    | _, _, _, _, _, _, _, .lift_cSum ha hb => by
      have ⟨hΓ, _, ha'⟩ := interp_hasType hPref hSigOk ha
      have ⟨_, _, hb'⟩ := interp_hasType hPref hSigOk hb
      exact ⟨hΓ, tyOk_u _, tmEqOk_lift_cSum ha' hb'⟩
    | _, _, _, _, _, _, _, .lift_cPi ha hb => by
      have ⟨hΓ, _, ha'⟩ := interp_hasType hPref hSigOk ha
      have ⟨_, _, hb'⟩ := interp_hasType hPref hSigOk hb
      exact ⟨hΓ, tyOk_u _, tmEqOk_lift_cPi ha' hb'⟩
    | _, _, _, _, _, _, _, .lift_cSigma ha hb => by
      have ⟨hΓ, _, ha'⟩ := interp_hasType hPref hSigOk ha
      have ⟨_, _, hb'⟩ := interp_hasType hPref hSigOk hb
      exact ⟨hΓ, tyOk_u _, tmEqOk_lift_cSigma ha' hb'⟩
    | _, _, _, _, _, _, _, .lift_cPathP ha ha0 ha1 => by
      have ⟨_, _, ha'⟩ := interp_hasType hPref hSigOk ha
      have ⟨hΓ, _, ha0'⟩ := interp_hasType hPref hSigOk ha0
      have ⟨_, _, ha1'⟩ := interp_hasType hPref hSigOk ha1
      exact ⟨hΓ, tyOk_u _, tmEqOk_lift_cPathP ha' ha0' ha1'⟩
    | _, _, _, _, _, _, _, .lift_cGlue ht hb he => by
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨hΓ, _, hb'⟩ := interp_hasType hPref hSigOk hb
      have ⟨_, _, he'⟩ := interp_hasType hPref hSigOk he
      exact ⟨hΓ, tyOk_u _, tmEqOk_lift_cGlue ht' hb' he'⟩
    | _, _, _, _, _, _, _, .cGlue_face hφ ht hb _ => by
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨hΓ, _, _⟩ := interp_hasType hPref hSigOk hb
      exact ⟨hΓ, tyOk_u _, tmEqOk_cGlue_face hφ ht'⟩
    | _, _, _, _, _, _, _, .glueTm_face hφ hT hB he ht _ _ => by
      have ⟨_, hT'⟩ := interp_tyWf hPref hSigOk hT
      have ⟨hΓ, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, _, he'⟩ := interp_hasType hPref hSigOk he
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      exact ⟨hΓ, tyEqOk_glue ⟨CofEntails.head _ _, CofEntails.head _ _⟩ hT' hB' he',
        tmEqOk_glueTm_face hφ hT' hB' he' ht'⟩
    | _, _, _, _, _, _, _, .unglue_face hφ hT hB he hg => by
      have ⟨_, hT'⟩ := interp_tyWf hPref hSigOk hT
      have ⟨hΓ, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, _, he'⟩ := interp_hasType hPref hSigOk he
      have ⟨_, _, hg'⟩ := interp_hasType hPref hSigOk hg
      exact ⟨hΓ, hB', tmEqOk_unglue_face hφ hT' hB' he' hg'⟩
    | _, _, _, _, _, _, _, .unglue_beta hT hB he ht ha hcoh => by
      have ⟨_, hT'⟩ := interp_tyWf hPref hSigOk hT
      have ⟨hΓ, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, _, he'⟩ := interp_hasType hPref hSigOk he
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨_, _, ha'⟩ := interp_hasType hPref hSigOk ha
      have ⟨_, _, hcoh'⟩ := interp_tmEq hPref hSigOk hcoh
      exact ⟨hΓ, hB', tmEqOk_unglue_beta hT' hB' he' ht' ha' hcoh'⟩
    | _, _, _, _, _, _, _, .glue_eta hT hB he hg1 hg2 hgT hu => by
      have ⟨_, hT'⟩ := interp_tyWf hPref hSigOk hT
      have ⟨hΓ, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, _, he'⟩ := interp_hasType hPref hSigOk he
      have ⟨_, _, hg1'⟩ := interp_hasType hPref hSigOk hg1
      have ⟨_, _, hg2'⟩ := interp_hasType hPref hSigOk hg2
      have ⟨_, _, hgT'⟩ := interp_tmEq hPref hSigOk hgT
      have ⟨_, _, hu'⟩ := interp_tmEq hPref hSigOk hu
      exact ⟨hΓ, tyEqOk_glue ⟨CofEntails.head _ _, CofEntails.head _ _⟩ hT' hB' he',
        tmEqOk_glue_eta hT' hB' he' hg1' hg2' hgT' hu'⟩
    | _, _, _, _, _, _, _, .fhcom_refl _ hrr hA ht hb hbd => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨_, _, hb'⟩ := interp_hasType hPref hSigOk hb
      have ⟨_, _, hbd'⟩ := interp_tmEq hPref hSigOk hbd
      exact ⟨hΓ, hA', tmEqOk_fhcom_refl hrr ht' hb' hbd'⟩
    | _, _, _, _, _, _, _, .fhcom_face _ hφ hA ht hb hbd => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨_, _, hb'⟩ := interp_hasType hPref hSigOk hb
      have ⟨_, _, hbd'⟩ := interp_tmEq hPref hSigOk hbd
      exact ⟨hΓ, hA', tmEqOk_fhcom_face hφ ht' hb' hbd'⟩
    | _, _, _, _, _, _, _, .fhcom_true _ hb ht hbeq => by
      have ⟨hΓ, _, _⟩ := interp_hasType hPref hSigOk hb
      have ⟨_, _, ht'⟩ := interp_tmEq hPref hSigOk ht
      have ⟨_, _, hbeq'⟩ := interp_tmEq hPref hSigOk hbeq
      exact ⟨hΓ, tyOk_bool, tmEqOk_fhcom_true ht' hbeq'⟩
    | _, _, _, _, _, _, _, .fhcom_false _ hb ht hbeq => by
      have ⟨hΓ, _, _⟩ := interp_hasType hPref hSigOk hb
      have ⟨_, _, ht'⟩ := interp_tmEq hPref hSigOk ht
      have ⟨_, _, hbeq'⟩ := interp_tmEq hPref hSigOk hbeq
      exact ⟨hΓ, tyOk_bool, tmEqOk_fhcom_false ht' hbeq'⟩
    | _, _, _, _, _, _, _, .fhcom_zero _ hb ht hbeq => by
      have ⟨hΓ, _, _⟩ := interp_hasType hPref hSigOk hb
      have ⟨_, _, ht'⟩ := interp_tmEq hPref hSigOk ht
      have ⟨_, _, hbeq'⟩ := interp_tmEq hPref hSigOk hbeq
      exact ⟨hΓ, tyOk_nat, tmEqOk_fhcom_zero ht' hbeq'⟩
    | _, _, _, _, _, _, _, .fhcom_succ ht ht0 hteq hb hb0 hbeq hbd hbd0 => by
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨_, _, ht0'⟩ := interp_hasType hPref hSigOk ht0
      have ⟨_, _, hteq'⟩ := interp_tmEq hPref hSigOk hteq
      have ⟨hΓ, _, hb'⟩ := interp_hasType hPref hSigOk hb
      have ⟨_, _, hb0'⟩ := interp_hasType hPref hSigOk hb0
      have ⟨_, _, hbeq'⟩ := interp_tmEq hPref hSigOk hbeq
      have ⟨_, _, hbd'⟩ := interp_tmEq hPref hSigOk hbd
      have ⟨_, _, hbd0'⟩ := interp_tmEq hPref hSigOk hbd0
      exact ⟨hΓ, tyOk_nat, tmEqOk_fhcom_succ ht' ht0' hteq' hb' hb0' hbeq' hbd' hbd0'⟩
    | _, _, _, _, _, _, _, .fhcom_inl hA hB ht ht0 hteq hb hb0 hbeq hbd hbd0 => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨_, _, ht0'⟩ := interp_hasType hPref hSigOk ht0
      have ⟨_, _, hteq'⟩ := interp_tmEq hPref hSigOk hteq
      have ⟨_, _, hb'⟩ := interp_hasType hPref hSigOk hb
      have ⟨_, _, hb0'⟩ := interp_hasType hPref hSigOk hb0
      have ⟨_, _, hbeq'⟩ := interp_tmEq hPref hSigOk hbeq
      have ⟨_, _, hbd'⟩ := interp_tmEq hPref hSigOk hbd
      have ⟨_, _, hbd0'⟩ := interp_tmEq hPref hSigOk hbd0
      exact ⟨hΓ, tyEqOk_sum hA' hB',
        tmEqOk_fhcom_inl hA' hB' ht' ht0' hteq' hb' hb0' hbeq' hbd' hbd0'⟩
    | _, _, _, _, _, _, _, .fhcom_inr hA hB ht ht0 hteq hb hb0 hbeq hbd hbd0 => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, _, ht'⟩ := interp_hasType hPref hSigOk ht
      have ⟨_, _, ht0'⟩ := interp_hasType hPref hSigOk ht0
      have ⟨_, _, hteq'⟩ := interp_tmEq hPref hSigOk hteq
      have ⟨_, _, hb'⟩ := interp_hasType hPref hSigOk hb
      have ⟨_, _, hb0'⟩ := interp_hasType hPref hSigOk hb0
      have ⟨_, _, hbeq'⟩ := interp_tmEq hPref hSigOk hbeq
      have ⟨_, _, hbd'⟩ := interp_tmEq hPref hSigOk hbd
      have ⟨_, _, hbd0'⟩ := interp_tmEq hPref hSigOk hbd0
      exact ⟨hΓ, tyEqOk_sum hA' hB',
        tmEqOk_fhcom_inr hA' hB' ht' ht0' hteq' hb' hb0' hbeq' hbd' hbd0'⟩
    | _, _, _, _, _, _, _, .emptyRec_cong hC ht => by
      have ⟨_, hC'⟩ := interp_tyEq hPref hSigOk hC
      have ⟨hΓ, _, ht'⟩ := interp_tmEq hPref hSigOk ht
      exact ⟨hΓ, tyOk_tsubst1 tyOk_empty (tyEqOk_refl_left hC') (tmEqOk_refl_left ht'),
        tmEqOk_emptyRec_cong ht'⟩
    | _, _, _, _, _, _, _, .boolRec_cong hC ht hu0 hu1 => by
      have ⟨_, hC'⟩ := interp_tyEq hPref hSigOk hC
      have ⟨hΓ, _, ht'⟩ := interp_tmEq hPref hSigOk ht
      have ⟨_, _, hu0'⟩ := interp_tmEq hPref hSigOk hu0
      have ⟨_, _, hu1'⟩ := interp_tmEq hPref hSigOk hu1
      exact ⟨hΓ, tyOk_tsubst1 tyOk_bool (tyEqOk_refl_left hC') (tmEqOk_refl_left ht'),
        tmEqOk_boolRec_cong hC' ht' hu0' hu1'⟩
    | _, _, _, _, _, _, _, .succ_cong ht => by
      have ⟨hΓ, _, ht'⟩ := interp_tmEq hPref hSigOk ht
      exact ⟨hΓ, tyOk_nat, tmEqOk_succ_cong ht'⟩
    | _, _, _, _, _, _, _, .natRec_cong hC _ hz hs ht => by
      have ⟨_, hC'⟩ := interp_tyWf hPref hSigOk hC
      have ⟨hΓ, _, hz'⟩ := interp_tmEq hPref hSigOk hz
      have ⟨_, _, hs'⟩ := interp_tmEq hPref hSigOk hs
      have ⟨_, _, ht'⟩ := interp_tmEq hPref hSigOk ht
      exact ⟨hΓ, tyOk_tsubst1 tyOk_nat hC' (tmEqOk_refl_left ht'),
        tmEqOk_natRec_cong hC' hz' hs' ht'⟩
    | _, _, _, _, _, _, _, .inl_cong hA hB ht => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, _, ht'⟩ := interp_tmEq hPref hSigOk ht
      exact ⟨hΓ, tyEqOk_sum hA' hB', tmEqOk_inl_cong ht'⟩
    | _, _, _, _, _, _, _, .inr_cong hA hB hu => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, _, hu'⟩ := interp_tmEq hPref hSigOk hu
      exact ⟨hΓ, tyEqOk_sum hA' hB', tmEqOk_inr_cong hu'⟩
    | _, _, _, _, _, _, _, .sumRec_cong hA hB hC hu hv ht => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, hC'⟩ := interp_tyEq hPref hSigOk hC
      have ⟨_, _, hu'⟩ := interp_tmEq hPref hSigOk hu
      have ⟨_, _, hv'⟩ := interp_tmEq hPref hSigOk hv
      have ⟨_, _, ht'⟩ := interp_tmEq hPref hSigOk ht
      exact ⟨hΓ, tyOk_tsubst1 (tyEqOk_sum hA' hB') (tyEqOk_refl_left hC') (tmEqOk_refl_left ht'),
        tmEqOk_sumRec_cong hA' hB' (tyEqOk_refl_left hC') hu' hv' ht'⟩
    | _, _, _, _, _, _, _, .lam_cong hA _ ht => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hB', ht'⟩ := interp_tmEq hPref hSigOk ht
      exact ⟨hΓ, tyEqOk_pi hA' hB', tmEqOk_lam_cong ht'⟩
    | _, _, _, _, _, _, _, .app_cong hf hu => by
      have ⟨hΓ, hPi', hf'⟩ := interp_tmEq hPref hSigOk hf
      have ⟨_, _, hu'⟩ := interp_tmEq hPref hSigOk hu
      exact ⟨hΓ, tyEqOk_pi_inj_cod hPi' (tmEqOk_refl_left hu'), tmEqOk_app_cong hPi' hf' hu'⟩
    | _, _, _, _, _, _, _, .pair_cong hA hB ht hu => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, hB'⟩ := interp_tyWf hPref hSigOk hB
      have ⟨_, _, ht'⟩ := interp_tmEq hPref hSigOk ht
      have ⟨_, _, hu'⟩ := interp_tmEq hPref hSigOk hu
      exact ⟨hΓ, tyEqOk_sigma hA' hB', tmEqOk_pair_cong ht' hu'⟩
    | _, _, _, _, _, _, _, .fst_cong hp => by
      have ⟨hΓ, hSig', hp'⟩ := interp_tmEq hPref hSigOk hp
      exact ⟨hΓ, tyEqOk_sigma_inj_dom hSig', tmEqOk_fst_cong hSig' hp'⟩
    | _, _, _, _, _, _, _, .snd_cong hp => by
      have ⟨hΓ, hSig', hp'⟩ := interp_tmEq hPref hSigOk hp
      have hfst' : TmEqOk S_top _ _ (.fst _) (.fst _) _ := tmEqOk_fst_cong hSig' hp'
      exact ⟨hΓ, tyEqOk_sigma_inj_cod hSig' (tmEqOk_refl_left hfst'), tmEqOk_snd_cong hSig' hp'⟩
    | _, _, _, _, _, _, _, .plam_cong hA ht h0 h1 => by
      have ⟨_, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, _, ht'⟩ := interp_tmEq hPref hSigOk ht
      have ⟨hΓ, _, h0'⟩ := interp_tmEq hPref hSigOk h0
      have ⟨_, _, h1'⟩ := interp_tmEq hPref hSigOk h1
      exact ⟨hΓ, tyEqOk_pathP hA' (tmEqOk_refl_right h0') (tmEqOk_refl_right h1'),
        tmEqOk_plam_cong ht' h0' h1'⟩
    | _, _, _, _, _, _, _, .papp_cong hp hrr => by
      have ⟨hΓ, hPath', hp'⟩ := interp_tmEq hPref hSigOk hp
      exact ⟨hΓ, tyEqOk_pathP_inj_ty _ hPath', tmEqOk_papp_cong hPath' hp' hrr⟩
    | _, _, _, _, _, _, _, .split_cong hcov hA hφ hψ ht hu hov => by
      have ⟨hΓ, hA'⟩ := interp_tyWf hPref hSigOk hA
      have ⟨_, _, ht'⟩ := interp_tmEq hPref hSigOk ht
      have ⟨_, _, hu'⟩ := interp_tmEq hPref hSigOk hu
      have ⟨_, _, hov'⟩ := interp_tmEq hPref hSigOk hov
      exact ⟨hΓ, hA', tmEqOk_split_cong hcov hφ hψ ht' hu' hov'⟩
    | _, _, _, _, _, _, _, .com_cong hA hrr hrr' hφ ht hb hbd => by
      have ⟨_, hA'⟩ := interp_tyEq hPref hSigOk hA
      have ⟨_, _, ht'⟩ := interp_tmEq hPref hSigOk ht
      have ⟨hΓ, _, hb'⟩ := interp_tmEq hPref hSigOk hb
      have ⟨_, _, hbd'⟩ := interp_tmEq hPref hSigOk hbd
      exact ⟨hΓ, tyOk_dsubst1 _ (tyEqOk_refl_left hA'), tmEqOk_com_cong hA' hrr hrr' hφ ht' hb' hbd'⟩
    | _, _, _, _, _, _, _, .fhcom_cong _ _ hA hrr hrr' hφ ht hb hbd => by
      have ⟨hΓ, hA'⟩ := interp_tyEq hPref hSigOk hA
      have ⟨_, _, ht'⟩ := interp_tmEq hPref hSigOk ht
      have ⟨_, _, hb'⟩ := interp_tmEq hPref hSigOk hb
      have ⟨_, _, hbd'⟩ := interp_tmEq hPref hSigOk hbd
      exact ⟨hΓ, tyEqOk_refl_left hA', tmEqOk_fhcom_cong hA' hrr hrr' hφ ht' hb' hbd'⟩
    | _, _, _, _, _, _, _, .ann_cong hA ht => by
      have ⟨hΓ, hA'⟩ := interp_tyEq hPref hSigOk hA
      have ⟨_, _, ht'⟩ := interp_tmEq hPref hSigOk ht
      exact ⟨hΓ, tyEqOk_refl_left hA', tmEqOk_ann_cong ht'⟩
    | _, _, _, _, _, _, _, .cSum_cong ha hb => by
      have ⟨hΓ, _, ha'⟩ := interp_tmEq hPref hSigOk ha
      have ⟨_, _, hb'⟩ := interp_tmEq hPref hSigOk hb
      exact ⟨hΓ, tyOk_u _, tmEqOk_cSum_cong ha' hb'⟩
    | _, _, _, _, _, _, _, .cPi_cong _ ha hb => by
      have ⟨hΓ, _, ha'⟩ := interp_tmEq hPref hSigOk ha
      have ⟨_, _, hb'⟩ := interp_tmEq hPref hSigOk hb
      exact ⟨hΓ, tyOk_u _, tmEqOk_cPi_cong ha' hb'⟩
    | _, _, _, _, _, _, _, .cSigma_cong _ ha hb => by
      have ⟨hΓ, _, ha'⟩ := interp_tmEq hPref hSigOk ha
      have ⟨_, _, hb'⟩ := interp_tmEq hPref hSigOk hb
      exact ⟨hΓ, tyOk_u _, tmEqOk_cSigma_cong ha' hb'⟩
    | _, _, _, _, _, _, _, .cPathP_cong ha ha0 ha1 => by
      have ⟨_, _, ha'⟩ := interp_tmEq hPref hSigOk ha
      have ⟨hΓ, _, ha0'⟩ := interp_tmEq hPref hSigOk ha0
      have ⟨_, _, ha1'⟩ := interp_tmEq hPref hSigOk ha1
      exact ⟨hΓ, tyOk_u _, tmEqOk_cPathP_cong ha' ha0' ha1'⟩
    | _, _, _, _, _, _, _, .cGlue_cong hφ ht hb he => by
      have ⟨_, _, ht'⟩ := interp_tmEq hPref hSigOk ht
      have ⟨hΓ, _, hb'⟩ := interp_tmEq hPref hSigOk hb
      have ⟨_, _, he'⟩ := interp_tmEq hPref hSigOk he
      exact ⟨hΓ, tyOk_u _, tmEqOk_cGlue_cong hφ ht' hb' he'⟩
    | _, _, _, _, _, _, _, .lift_cong ha => by
      have ⟨hΓ, _, ha'⟩ := interp_tmEq hPref hSigOk ha
      exact ⟨hΓ, tyOk_u _, tmEqOk_lift_cong ha'⟩
    | _, _, _, _, _, _, _, .glueTm_cong hφ hT hB he ht ha hcoh => by
      have ⟨_, hT'⟩ := interp_tyEq hPref hSigOk hT
      have ⟨hΓ, hB'⟩ := interp_tyEq hPref hSigOk hB
      have ⟨_, _, he'⟩ := interp_tmEq hPref hSigOk he
      have ⟨_, _, ht'⟩ := interp_tmEq hPref hSigOk ht
      have ⟨_, _, ha'⟩ := interp_tmEq hPref hSigOk ha
      have ⟨_, _, hcoh'⟩ := interp_tmEq hPref hSigOk hcoh
      exact ⟨hΓ, tyEqOk_glue ⟨CofEntails.head _ _, CofEntails.head _ _⟩
        (tyEqOk_refl_left hT') (tyEqOk_refl_left hB') (tmEqOk_refl_left he'),
        tmEqOk_glueTm_cong hφ hT' hB' he' ht' ha' hcoh'⟩
    | _, _, _, _, _, _, _, .unglue_cong hφ hT hB he hg => by
      have ⟨_, hT'⟩ := interp_tyWf hPref hSigOk hT
      have ⟨hΓ, hB'⟩ := interp_tyEq hPref hSigOk hB
      have ⟨_, _, he'⟩ := interp_tmEq hPref hSigOk he
      have ⟨_, _, hg'⟩ := interp_tmEq hPref hSigOk hg
      exact ⟨hΓ, tyEqOk_refl_left hB', tmEqOk_unglue_cong hφ hT' hB' he' hg'⟩
end

/-- Semantic soundness of any assumption-free well-formed signature prefix `S` inside `S_top`. -/
theorem sigWf_ok {S_top : Sig} :
    ∀ {S : Sig}, SigPrefix S S_top → AssumptionFree S → SigWf S → SigOk S_top S
  | .nil, _, _, .nil => fun _ _ h => by simp [Sig.lookup] at h
  | .snoc S ⟨A, .defDecl body⟩, hPref, ⟨hAF, _⟩, .defDecl hSig hA hbody => by
      have hPrefPrev : SigPrefix S S_top := SigPrefix.trans (SigPrefix.snoc S _) hPref
      have hPrev : SigOk S_top S := sigWf_ok hPrefPrev hAF hSig
      have ⟨_, hA'⟩ := interp_tyWf hPrefPrev hPrev hA
      have ⟨_, _, hb'⟩ := interp_hasType hPrefPrev hPrev hbody
      intro c decl hlook
      by_cases hEq : c = S.len
      · subst hEq
        rw [Sig.lookup_snoc_eq] at hlook
        cases hlook
        exact ⟨hA', body, Or.inl rfl, hb'⟩
      · rw [Sig.lookup_snoc_of_ne hEq] at hlook
        exact hPrev c decl hlook
  | .snoc S ⟨A, .opaqueDecl body⟩, hPref, ⟨hAF, _⟩, .opaqueDecl hSig hA hbody => by
      have hPrefPrev : SigPrefix S S_top := SigPrefix.trans (SigPrefix.snoc S _) hPref
      have hPrev : SigOk S_top S := sigWf_ok hPrefPrev hAF hSig
      have ⟨_, hA'⟩ := interp_tyWf hPrefPrev hPrev hA
      have ⟨_, _, hb'⟩ := interp_hasType hPrefPrev hPrev hbody
      intro c decl hlook
      by_cases hEq : c = S.len
      · subst hEq
        rw [Sig.lookup_snoc_eq] at hlook
        cases hlook
        exact ⟨hA', body, Or.inr rfl, hb'⟩
      · rw [Sig.lookup_snoc_of_ne hEq] at hlook
        exact hPrev c decl hlook
  | .snoc _ ⟨_, .axiomDecl⟩, _, ⟨_, hne⟩, .axiomDecl _ _ => False.elim (hne rfl)

/-- Every assumption-free well-formed `F3` signature is semantically valid in itself. -/
theorem sigWf_sound {S : Sig} (hAF : AssumptionFree S) (hSig : SigWf S) : SigOk S S :=
  sigWf_ok (SigPrefix.refl S) hAF hSig

end Feijoa.Model
