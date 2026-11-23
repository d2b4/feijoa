import Feijoa.Model.CubicalPer

/-!
# Semantic Soundness of Fragment `F2` (`Feijoa.Model.Interp`)

Proves full semantic soundness of all five mutual declarative judgments of
Fragment `F2` (`CtxWf`, `TyWf`, `HasType`, `TyEq`, `TmEq`) and global
assumption-free signatures (`SigWf`) in the cube-constant 0-dimensional
Cartesian cubical PER model:
- `SigOk S_top S`: every declaration in `S` has a structurally well-formed
  type and a semantically valid body evaluated in the ambient signature `S_top`.
- `interp_ctxWf`, `interp_tyWf`, `interp_hasType`, `interp_tyEq`, `interp_tmEq`:
  mutual structural soundness over all `F2` rules (`abort`, `split`, `com`,
  `fhcom`, `absurd`, `split_l/r/cong`, `com_*`, `fhcom_*`, `*_fhcom`, `papp_cong`,
  `com_cong`, `fhcom_cong`, and all `F1` rules).
- `sigWf_ok` & `sigWf_sound`: every assumption-free well-formed signature
  `SigWf S` satisfies `SigOk S S`.

All proofs stay strictly within `[propext, Quot.sound]`.
-/

namespace Feijoa.Model

open Feijoa.Syntax
open Feijoa.Rules

/-! ## 1. Ambient Signature Validity & Context Lookup Invariant -/

/-- Semantic validity of prefix `S` inside a fixed ambient signature `S_top`. -/
def SigOk (S_top S : Sig) : Prop :=
  ∀ (c : DeclId) (decl : Decl), S.lookup c = some decl →
    TyStructOk S_top [] .nil decl.ty ∧
    ∃ body : Tm 0 0,
      (decl.kind = .defDecl body ∨ decl.kind = .opaqueDecl body) ∧
      TermOk S_top [] .nil body decl.ty

/-- Every variable bound in `Γ` has a structurally well-formed type in `(Φ, Γ)`. -/
abbrev CtxTyOk (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) : Prop :=
  ∀ x : Fin n, TyStructOk S Φ Γ (Γ.lookup x)

theorem ctxTyOk_nil {S : Sig} {d : Nat} {Φ : FaceCtx d} : CtxTyOk S Φ (d := d) .nil :=
  fun x => Fin.elim0 x

theorem ctxTyOk_snoc {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}
    (hΓTy : CtxTyOk S Φ Γ) (hA : TyStructOk S Φ Γ A) : CtxTyOk S Φ (.snoc Γ A) := by
  intro x
  refine Fin.cases ?_ (fun j => ?_) x
  · exact tyStructOk_tshift hA
  · exact tyStructOk_tshift (hΓTy j)

private theorem tm_eval_closedShift0 {d n : Nat} (body : Tm 0 0) (ρ : DSub 0 d) (σ : TSub 0 0 n) :
    ((body.closedShift (d := d) (n := n)).dsubst ρ).tsubst σ = body := by
  rw [Tm.closedShift_dsubst, Tm.closedShift_tsubst, Tm.closedShift, ← Tm.tsubst_ofRen]
  rw [dsub00_eq_id DSub.closed, Tm.dsubst_id, tsub00_eq_id (TSub.ofRen TRen.closed), Tm.tsubst_id]

private theorem ty_eval_closedShift0 {d n : Nat} (A : Ty 0 0) (ρ : DSub 0 d) (σ : TSub 0 0 n) :
    ((A.closedShift (d := d) (n := n)).dsubst ρ).tsubst σ = A := by
  rw [Ty.closedShift_dsubst, Ty.closedShift_tsubst, Ty.closedShift, ← Ty.tsubst_ofRen]
  rw [dsub00_eq_id DSub.closed, Ty.dsubst_id, tsub00_eq_id (TSub.ofRen TRen.closed), Ty.tsubst_id]

private theorem single_comp_lift_shift {d : Nat} (r : Dim 0) (τ : DSub 0 d) :
    DSub.comp (DSub.comp (DSub.single r) (DSub.lift τ)) DSub.shift = τ := by
  rw [← DSub.comp_assoc, DSub.shift_lift, DSub.comp_assoc, DSub.single_shift, DSub.id_comp]

private theorem ty_dsubst_single_lift {d n : Nat} (A : Ty (d + 1) n) (r : Dim 0) (τ : DSub 0 d) :
    A.dsubst (DSub.comp (DSub.single r) (DSub.lift τ)) = (A.dsubst (DSub.lift τ)).dsubst1 r := by
  rw [Ty.dsubst1, Ty.dsubst_comp]

private theorem tm_dsubst_single_lift {d n : Nat} (t : Tm (d + 1) n) (r : Dim 0) (τ : DSub 0 d) :
    t.dsubst (DSub.comp (DSub.single r) (DSub.lift τ)) = (t.dsubst (DSub.lift τ)).dsubst1 r := by
  rw [Tm.dsubst1, Tm.dsubst_comp]

private theorem ty_dshift_dsubst_single_lift {d n : Nat} (A : Ty d n) (r : Dim 0) (τ : DSub 0 d) :
    A.dshift.dsubst (DSub.comp (DSub.single r) (DSub.lift τ)) = A.dsubst τ := by
  rw [Ty.dshift, Ty.dsubst_comp, single_comp_lift_shift]

private theorem faceSat_cons_tail {k d : Nat} {ρ : DSub k d} {φ : Cof d} {Φ : FaceCtx d}
    (h : FaceSat ρ (φ :: Φ)) : FaceSat ρ Φ :=
  fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ)

private theorem faceSat_cofEq_cons {d : Nat} {Φ : FaceCtx d} {φ1 φ2 : Cof d}
    (hφ : CofEq Φ φ1 φ2) {k : Nat} (ρ : DSub k d) :
    FaceSat ρ (φ1 :: Φ) ↔ FaceSat ρ (φ2 :: Φ) := by
  constructor
  · intro h
    have hΦ := faceSat_cons_tail h
    exact faceSat_cons ((cofEq_models hφ ρ hΦ).mp (h φ1 List.mem_cons_self)) hΦ
  · intro h
    have hΦ := faceSat_cons_tail h
    exact faceSat_cons ((cofEq_models hφ ρ hΦ).mpr (h φ2 List.mem_cons_self)) hΦ

private theorem faceSat_cofEq_dshift_cons {d : Nat} {Φ : FaceCtx d} {φ1 φ2 : Cof d}
    (hφ : CofEq Φ φ1 φ2) {k : Nat} (ρ : DSub k (d + 1)) :
    FaceSat ρ (φ1.dshift :: Φ.dshift) ↔ FaceSat ρ (φ2.dshift :: Φ.dshift) := by
  constructor
  · intro h
    have hΦ : FaceSat (DSub.comp ρ DSub.shift) Φ :=
      (faceSat_dshift_iff ρ Φ).mp (faceSat_cons_tail h)
    have h1 : CofSat (DSub.comp ρ DSub.shift) φ1 :=
      (cofSat_dsubst ρ DSub.shift φ1).mp (h φ1.dshift List.mem_cons_self)
    have h2 : CofSat ρ φ2.dshift :=
      (cofSat_dsubst ρ DSub.shift φ2).mpr ((cofEq_models hφ _ hΦ).mp h1)
    exact faceSat_cons h2 (faceSat_cons_tail h)
  · intro h
    have hΦ : FaceSat (DSub.comp ρ DSub.shift) Φ :=
      (faceSat_dshift_iff ρ Φ).mp (faceSat_cons_tail h)
    have h2 : CofSat (DSub.comp ρ DSub.shift) φ2 :=
      (cofSat_dsubst ρ DSub.shift φ2).mp (h φ2.dshift List.mem_cons_self)
    have h1 : CofSat ρ φ1.dshift :=
      (cofSat_dsubst ρ DSub.shift φ1).mpr ((cofEq_models hφ _ hΦ).mpr h2)
    exact faceSat_cons h1 (faceSat_cons_tail h)

/-! ## 2. Modular Semantic Rule Helpers (`TyEq` & `TmEq`) -/

private theorem tyEqOk_sum {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A A' B B' : Ty d n}
    (hA : TyEqOk S Φ Γ A A') (hB : TyEqOk S Φ Γ B B') :
    TyEqOk S Φ Γ (.sum A B) (.sum A' B') := by
  intro k ρ v1 v2 σ1 σ2 hρ hrel
  have hAe := hA hρ hrel
  have hBe := hB hρ hrel
  intro t1 t2
  simp only [Ty.dsubst, Ty.tsubst, valRel_sum]
  exact or_congr
    (exists_congr fun a1 => exists_congr fun a2 =>
      and_congr Iff.rfl (and_congr Iff.rfl (hAe a1 a2)))
    (exists_congr fun b1 => exists_congr fun b2 =>
      and_congr Iff.rfl (and_congr Iff.rfl (hBe b1 b2)))

private theorem tyEqOk_pi {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A A' : Ty d n} {B B' : Ty d (n + 1)}
    (hAOk : TyOk S Φ Γ A) (hAA' : TyEqOk S Φ Γ A A') (hBB' : TyEqOk S Φ (.snoc Γ A) B B') :
    TyEqOk S Φ Γ (.pi A B) (.pi A' B') := by
  intro k ρ v1 v2 σ1 σ2 hρ hrel
  have hAe := hAA' hρ hrel
  have ⟨hAv, _⟩ := hAOk hρ hrel
  intro f1 f2
  simp only [Ty.dsubst, Ty.tsubst, valRel_pi]
  constructor
  · intro hf a1 a2 ha
    have ha1 := (hAe a1 a2).mpr ha
    have hfa := hf a1 a2 ha1
    rw [Ty.tsubst_lift_tsubst1] at hfa ⊢
    have hBe := hBB' (v1 := v1) (v2 := v2)
      (σ1 := TSub.snoc σ1 a1) (σ2 := TSub.snoc σ2 a1) hρ ⟨hrel, hAv.refl_left ha1⟩
    exact (hBe _ _).mp hfa
  · intro hf a1 a2 ha
    have ha2 := (hAe a1 a2).mp ha
    have hfa := hf a1 a2 ha2
    rw [Ty.tsubst_lift_tsubst1] at hfa ⊢
    have hBe := hBB' (v1 := v1) (v2 := v2)
      (σ1 := TSub.snoc σ1 a1) (σ2 := TSub.snoc σ2 a1) hρ ⟨hrel, hAv.refl_left ha⟩
    exact (hBe _ _).mpr hfa

private theorem tyEqOk_sigma {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A A' : Ty d n} {B B' : Ty d (n + 1)}
    (hAOk : TyOk S Φ Γ A) (hAA' : TyEqOk S Φ Γ A A') (hBB' : TyEqOk S Φ (.snoc Γ A) B B') :
    TyEqOk S Φ Γ (.sigma A B) (.sigma A' B') := by
  intro k ρ v1 v2 σ1 σ2 hρ hrel
  have hAe := hAA' hρ hrel
  have ⟨hAv, _⟩ := hAOk hρ hrel
  intro p1 p2
  simp only [Ty.dsubst, Ty.tsubst, valRel_sigma]
  constructor
  · rintro ⟨hf, hs⟩
    refine ⟨(hAe _ _).mp hf, ?_⟩
    rw [Ty.tsubst_lift_tsubst1] at hs ⊢
    have hBe := hBB' (v1 := v1) (v2 := v2)
      (σ1 := TSub.snoc σ1 (.fst p1)) (σ2 := TSub.snoc σ2 (.fst p1)) hρ ⟨hrel, hAv.refl_left hf⟩
    exact (hBe _ _).mp hs
  · rintro ⟨hf', hs'⟩
    have hf := (hAe _ _).mpr hf'
    refine ⟨hf, ?_⟩
    rw [Ty.tsubst_lift_tsubst1] at hs' ⊢
    have hBe := hBB' (v1 := v1) (v2 := v2)
      (σ1 := TSub.snoc σ1 (.fst p1)) (σ2 := TSub.snoc σ2 (.fst p1)) hρ ⟨hrel, hAv.refl_left hf⟩
    exact (hBe _ _).mpr hs'

private theorem tyEqOk_pathP {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A A' : Ty (d + 1) n} {a0 a0' a1 a1' : Tm d n}
    (hΓ : CtxOk S Φ Γ) (hAOk : TyOk S Φ.dshift Γ.dshift A)
    (hAA' : TyEqOk S Φ.dshift Γ.dshift A A')
    (ha0 : TmEqOk S Φ Γ a0 a0' (A.dsubst1 .zero))
    (ha1 : TmEqOk S Φ Γ a1 a1' (A.dsubst1 .one)) :
    TyEqOk S Φ Γ (.pathP A a0 a1) (.pathP A' a0' a1') := by
  intro k ρ v1 v2 σ1 σ2 hρ hrel
  have hρL := faceSat_dshift hρ
  have hrel11 := hΓ.refl_left hρ hrel
  have ⟨hA0v, _⟩ := hAOk (v1 := vExt v1 .zero) (v2 := vExt v1 .zero) hρL
    (ctxRel_dshift_vExt .zero .zero hrel11)
  have ⟨hA1v, _⟩ := hAOk (v1 := vExt v1 .one) (v2 := vExt v1 .one) hρL
    (ctxRel_dshift_vExt .one .one hrel11)
  have hA0eq := hAA' (v1 := vExt v1 .zero) (v2 := vExt v2 .zero) hρL
    (ctxRel_dshift_vExt .zero .zero hrel)
  have hA1eq := hAA' (v1 := vExt v1 .one) (v2 := vExt v2 .one) hρL
    (ctxRel_dshift_vExt .one .one hrel)
  simp only [dsubst_vExt_lift, Ty.dsubst1_tsubst] at hA0v hA1v hA0eq hA1eq
  have ha0r := ha0 hρ hrel
  have ha1r := ha1 hρ hrel
  rw [Ty.dsubst1_eval] at ha0r ha1r
  intro p1 p2
  simp only [Ty.dsubst, Ty.tsubst, valRel_pathP]
  refine and_congr (hA0eq _ _) (and_congr (hA1eq _ _) (and_congr ?_ (and_congr ?_ (hA0eq _ _))))
  · constructor
    · intro h0; exact (hA0eq _ _).mp (hA0v.trans h0 ha0r)
    · intro h0; exact hA0v.trans ((hA0eq _ _).mpr h0) (hA0v.sym ha0r)
  · constructor
    · intro h1; exact (hA1eq _ _).mp (hA1v.trans h1 ha1r)
    · intro h1; exact hA1v.trans ((hA1eq _ _).mpr h1) (hA1v.sym ha1r)

private theorem tmEqOk_const_step {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {c : DeclId} {A : Ty 0 0} {body : Tm 0 0}
    (hstep : Step S (.const c) body)
    (hAOk : TyOk S [] .nil A) (hbody : TermOk S [] .nil body A) :
    TmEqOk S Φ Γ (.const c) body.closedShift A.closedShift := by
  intro k ρ v1 v2 σ1 σ2 _ _
  rw [ty_eval_closedShift0, tm_eval_closedShift0]
  have ⟨hAv, _⟩ := hAOk (k := 0) (ρ := DSub.id) (v1 := DSub.id) (v2 := DSub.id)
    (σ1 := TSub.id) (σ2 := TSub.id) (faceSat_nil _) trivial
  have hb := hbody (k := 0) (ρ := DSub.id) (v1 := DSub.id) (v2 := DSub.id)
    (σ1 := TSub.id) (σ2 := TSub.id) (faceSat_nil _) trivial
  simp only [DSub.comp_id, Ty.dsubst_id, Ty.tsubst_id, Tm.dsubst_id, Tm.tsubst_id] at hAv hb
  exact (hAv.exp (Steps.single hstep) .refl).mpr hb

private theorem tmEqOk_emptyRec {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {C C' : Ty d (n + 1)} {t t' : Tm d n}
    (ht : TmEqOk S Φ Γ t t' .empty) :
    TmEqOk S Φ Γ (.emptyRec C t) (.emptyRec C' t') (C.tsubst1 t) := by
  intro k ρ v1 v2 σ1 σ2 hρ hrel
  have he := ht hρ hrel
  simp only [Ty.dsubst, Ty.tsubst, valRel_empty] at he

private theorem tmEqOk_boolRec {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {C C' : Ty d (n + 1)} {t t' u0 u0' u1 u1' : Tm d n}
    (hΓ : CtxOk S Φ Γ) (hC : TyOk S Φ (.snoc Γ .bool) C)
    (ht : TmEqOk S Φ Γ t t' .bool)
    (hu0 : TmEqOk S Φ Γ u0 u0' (C.tsubst1 .true))
    (hu1 : TmEqOk S Φ Γ u1 u1' (C.tsubst1 .false)) :
    TmEqOk S Φ Γ (.boolRec C t u0 u1) (.boolRec C' t' u0' u1') (C.tsubst1 t) := by
  intro k ρ v1 v2 σ1 σ2 hρ hrel
  have hb := ht hρ hrel
  simp only [Ty.dsubst, Ty.tsubst, valRel_bool] at hb
  rw [Ty.tsubst1_eval]
  rcases hb with ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩
  · have ⟨hCv, hCeq⟩ := hC (v1 := v1) (v2 := v1)
      (σ1 := TSub.snoc σ1 ((t.dsubst (DSub.comp v1 ρ)).tsubst σ1))
      (σ2 := TSub.snoc σ1 .true) hρ
      ⟨hΓ.refl_left hρ hrel, (valRel_bool _ _).mpr (Or.inl ⟨ht1, .refl⟩)⟩
    have hstep1 : Steps S (Tm.tsubst σ1 (Tm.dsubst (DSub.comp v1 ρ) (.boolRec C t u0 u1)))
        (Tm.tsubst σ1 (Tm.dsubst (DSub.comp v1 ρ) u0)) :=
      (steps_boolRec ht1).trans (Steps.single (.boolRec_true _ _ _))
    have hstep2 : Steps S (Tm.tsubst σ2 (Tm.dsubst (DSub.comp v2 ρ) (.boolRec C' t' u0' u1')))
        (Tm.tsubst σ2 (Tm.dsubst (DSub.comp v2 ρ) u0')) :=
      (steps_boolRec ht2).trans (Steps.single (.boolRec_true _ _ _))
    have h0 := hu0 hρ hrel
    rw [Ty.tsubst1_eval] at h0
    exact (hCv.exp hstep1 hstep2).mpr ((hCeq _ _).mpr h0)
  · have ⟨hCv, hCeq⟩ := hC (v1 := v1) (v2 := v1)
      (σ1 := TSub.snoc σ1 ((t.dsubst (DSub.comp v1 ρ)).tsubst σ1))
      (σ2 := TSub.snoc σ1 .false) hρ
      ⟨hΓ.refl_left hρ hrel, (valRel_bool _ _).mpr (Or.inr ⟨ht1, .refl⟩)⟩
    have hstep1 : Steps S (Tm.tsubst σ1 (Tm.dsubst (DSub.comp v1 ρ) (.boolRec C t u0 u1)))
        (Tm.tsubst σ1 (Tm.dsubst (DSub.comp v1 ρ) u1)) :=
      (steps_boolRec ht1).trans (Steps.single (.boolRec_false _ _ _))
    have hstep2 : Steps S (Tm.tsubst σ2 (Tm.dsubst (DSub.comp v2 ρ) (.boolRec C' t' u0' u1')))
        (Tm.tsubst σ2 (Tm.dsubst (DSub.comp v2 ρ) u1')) :=
      (steps_boolRec ht2).trans (Steps.single (.boolRec_false _ _ _))
    have h1 := hu1 hρ hrel
    rw [Ty.tsubst1_eval] at h1
    exact (hCv.exp hstep1 hstep2).mpr ((hCeq _ _).mpr h1)

private theorem tmEqOk_natRec {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {C C' : Ty d (n + 1)} {z z' : Tm d n} {s s' : Tm d (n + 2)} {t t' : Tm d n}
    (hΓ : CtxOk S Φ Γ) (hC : TyOk S Φ (.snoc Γ .nat) C)
    (hz : TmEqOk S Φ Γ z z' (C.tsubst1 .zero))
    (hs : TmEqOk S Φ (.snoc (.snoc Γ .nat) C) s s' (C.tsubst TSub.natStep))
    (ht : TmEqOk S Φ Γ t t' .nat) :
    TmEqOk S Φ Γ (.natRec C z s t) (.natRec C' z' s' t') (C.tsubst1 t) := by
  intro k ρ v1 v2 σ1 σ2 hρ hrel
  have hn := (valRel_nat _ _).mp (ht hρ hrel)
  rw [Ty.tsubst1_eval]
  have hrec : ∀ {n1 n2 : Tm 0 0}, NatRel S n1 n2 →
      ValRel S ((C.dsubst (DSub.comp v1 ρ)).tsubst (TSub.snoc σ1 n1))
        (.natRec ((C.dsubst (DSub.comp v1 ρ)).tsubst (TSub.lift σ1))
          ((z.dsubst (DSub.comp v1 ρ)).tsubst σ1)
          ((s.dsubst (DSub.comp v1 ρ)).tsubst (TSub.lift2 σ1)) n1)
        (.natRec ((C'.dsubst (DSub.comp v2 ρ)).tsubst (TSub.lift σ2))
          ((z'.dsubst (DSub.comp v2 ρ)).tsubst σ2)
          ((s'.dsubst (DSub.comp v2 ρ)).tsubst (TSub.lift2 σ2)) n2) := by
    intro n1 n2 hnat
    induction hnat with
    | @zero t1 t2 h1 h2 =>
        have ⟨hCv, hCeq⟩ := hC (v1 := v1) (v2 := v1)
          (σ1 := TSub.snoc σ1 t1) (σ2 := TSub.snoc σ1 .zero) hρ
          ⟨hΓ.refl_left hρ hrel, (valRel_nat _ _).mpr (.zero h1 .refl)⟩
        have hs1 : Steps S (.natRec ((C.dsubst (DSub.comp v1 ρ)).tsubst (TSub.lift σ1))
            ((z.dsubst (DSub.comp v1 ρ)).tsubst σ1)
            ((s.dsubst (DSub.comp v1 ρ)).tsubst (TSub.lift2 σ1)) t1)
            ((z.dsubst (DSub.comp v1 ρ)).tsubst σ1) :=
          (steps_natRec h1).trans (Steps.single (.natRec_zero _ _ _))
        have hs2 : Steps S (.natRec ((C'.dsubst (DSub.comp v2 ρ)).tsubst (TSub.lift σ2))
            ((z'.dsubst (DSub.comp v2 ρ)).tsubst σ2)
            ((s'.dsubst (DSub.comp v2 ρ)).tsubst (TSub.lift2 σ2)) t2)
            ((z'.dsubst (DSub.comp v2 ρ)).tsubst σ2) :=
          (steps_natRec h2).trans (Steps.single (.natRec_zero _ _ _))
        have hz0 := hz hρ hrel
        rw [Ty.tsubst1_eval] at hz0
        exact (hCv.exp hs1 hs2).mpr ((hCeq _ _).mpr hz0)
    | @succ t1 t2 u1 u2 h1 h2 hsub ih =>
        have hsub11 := natRel_trans hsub (natRel_sym hsub)
        have ⟨hCv, hCeq⟩ := hC (v1 := v1) (v2 := v1)
          (σ1 := TSub.snoc σ1 t1) (σ2 := TSub.snoc σ1 (.succ u1)) hρ
          ⟨hΓ.refl_left hρ hrel, (valRel_nat _ _).mpr (.succ h1 .refl hsub11)⟩
        have hs1 : Steps S (.natRec ((C.dsubst (DSub.comp v1 ρ)).tsubst (TSub.lift σ1))
            ((z.dsubst (DSub.comp v1 ρ)).tsubst σ1)
            ((s.dsubst (DSub.comp v1 ρ)).tsubst (TSub.lift2 σ1)) t1)
            (((s.dsubst (DSub.comp v1 ρ)).tsubst (TSub.lift2 σ1)).tsubst2 u1
              (.natRec ((C.dsubst (DSub.comp v1 ρ)).tsubst (TSub.lift σ1))
                ((z.dsubst (DSub.comp v1 ρ)).tsubst σ1)
                ((s.dsubst (DSub.comp v1 ρ)).tsubst (TSub.lift2 σ1)) u1)) :=
          (steps_natRec h1).trans (Steps.single (.natRec_succ _ _ _ _))
        have hs2 : Steps S (.natRec ((C'.dsubst (DSub.comp v2 ρ)).tsubst (TSub.lift σ2))
            ((z'.dsubst (DSub.comp v2 ρ)).tsubst σ2)
            ((s'.dsubst (DSub.comp v2 ρ)).tsubst (TSub.lift2 σ2)) t2)
            (((s'.dsubst (DSub.comp v2 ρ)).tsubst (TSub.lift2 σ2)).tsubst2 u2
              (.natRec ((C'.dsubst (DSub.comp v2 ρ)).tsubst (TSub.lift σ2))
                ((z'.dsubst (DSub.comp v2 ρ)).tsubst σ2)
                ((s'.dsubst (DSub.comp v2 ρ)).tsubst (TSub.lift2 σ2)) u2)) :=
          (steps_natRec h2).trans (Steps.single (.natRec_succ _ _ _ _))
        have hstep := hs (v1 := v1) (v2 := v2)
          (σ1 := TSub.snoc (TSub.snoc σ1 u1) (.natRec ((C.dsubst (DSub.comp v1 ρ)).tsubst (TSub.lift σ1))
            ((z.dsubst (DSub.comp v1 ρ)).tsubst σ1)
            ((s.dsubst (DSub.comp v1 ρ)).tsubst (TSub.lift2 σ1)) u1))
          (σ2 := TSub.snoc (TSub.snoc σ2 u2) (.natRec ((C'.dsubst (DSub.comp v2 ρ)).tsubst (TSub.lift σ2))
            ((z'.dsubst (DSub.comp v2 ρ)).tsubst σ2)
            ((s'.dsubst (DSub.comp v2 ρ)).tsubst (TSub.lift2 σ2)) u2)) hρ
          ⟨⟨hrel, (valRel_nat _ _).mpr hsub⟩, ih⟩
        rw [Ty.natStep_eval, ← Tm.tsubst_lift2_tsubst2, ← Tm.tsubst_lift2_tsubst2] at hstep
        exact (hCv.exp hs1 hs2).mpr ((hCeq _ _).mpr hstep)
  exact hrec hn

private theorem tmEqOk_sumRec {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B : Ty d n} {C C' : Ty d (n + 1)} {u u' v v' : Tm d (n + 1)} {t t' : Tm d n}
    (hΓ : CtxOk S Φ Γ) (hA : TyOk S Φ Γ A) (hB : TyOk S Φ Γ B)
    (hC : TyOk S Φ (.snoc Γ (.sum A B)) C)
    (hu : TmEqOk S Φ (.snoc Γ A) u u' (C.tsubst TSub.inlSub))
    (hv : TmEqOk S Φ (.snoc Γ B) v v' (C.tsubst TSub.inrSub))
    (ht : TmEqOk S Φ Γ t t' (.sum A B)) :
    TmEqOk S Φ Γ (.sumRec C u v t) (.sumRec C' u' v' t') (C.tsubst1 t) := by
  intro k ρ v1 v2 σ1 σ2 hρ hrel
  have hsum := ht hρ hrel
  simp only [Ty.dsubst, Ty.tsubst, valRel_sum] at hsum
  rw [Ty.tsubst1_eval]
  rcases hsum with ⟨a1, a2, hs1, hs2, ha⟩ | ⟨b1, b2, hs1, hs2, hb⟩
  · have ⟨hAv, _⟩ := hA hρ hrel
    have ⟨hCv, hCeq⟩ := hC (v1 := v1) (v2 := v1)
      (σ1 := TSub.snoc σ1 ((t.dsubst (DSub.comp v1 ρ)).tsubst σ1))
      (σ2 := TSub.snoc σ1 (.inl a1)) hρ
      ⟨hΓ.refl_left hρ hrel, (valRel_sum _ _ _ _).mpr (Or.inl ⟨a1, a1, hs1, .refl, hAv.refl_left ha⟩)⟩
    have hstep1 : Steps S (Tm.tsubst σ1 (Tm.dsubst (DSub.comp v1 ρ) (.sumRec C u v t)))
        (((u.dsubst (DSub.comp v1 ρ)).tsubst (TSub.lift σ1)).tsubst1 a1) :=
      (steps_sumRec hs1).trans (Steps.single (.sumRec_inl _ _ _ _))
    have hstep2 : Steps S (Tm.tsubst σ2 (Tm.dsubst (DSub.comp v2 ρ) (.sumRec C' u' v' t')))
        (((u'.dsubst (DSub.comp v2 ρ)).tsubst (TSub.lift σ2)).tsubst1 a2) :=
      (steps_sumRec hs2).trans (Steps.single (.sumRec_inl _ _ _ _))
    have hu_r := hu (v1 := v1) (v2 := v2) (σ1 := TSub.snoc σ1 a1) (σ2 := TSub.snoc σ2 a2) hρ ⟨hrel, ha⟩
    rw [Ty.inlSub_eval, ← Tm.tsubst_lift_tsubst1, ← Tm.tsubst_lift_tsubst1] at hu_r
    exact (hCv.exp hstep1 hstep2).mpr ((hCeq _ _).mpr hu_r)
  · have ⟨hBv, _⟩ := hB hρ hrel
    have ⟨hCv, hCeq⟩ := hC (v1 := v1) (v2 := v1)
      (σ1 := TSub.snoc σ1 ((t.dsubst (DSub.comp v1 ρ)).tsubst σ1))
      (σ2 := TSub.snoc σ1 (.inr b1)) hρ
      ⟨hΓ.refl_left hρ hrel, (valRel_sum _ _ _ _).mpr (Or.inr ⟨b1, b1, hs1, .refl, hBv.refl_left hb⟩)⟩
    have hstep1 : Steps S (Tm.tsubst σ1 (Tm.dsubst (DSub.comp v1 ρ) (.sumRec C u v t)))
        (((v.dsubst (DSub.comp v1 ρ)).tsubst (TSub.lift σ1)).tsubst1 b1) :=
      (steps_sumRec hs1).trans (Steps.single (.sumRec_inr _ _ _ _))
    have hstep2 : Steps S (Tm.tsubst σ2 (Tm.dsubst (DSub.comp v2 ρ) (.sumRec C' u' v' t')))
        (((v'.dsubst (DSub.comp v2 ρ)).tsubst (TSub.lift σ2)).tsubst1 b2) :=
      (steps_sumRec hs2).trans (Steps.single (.sumRec_inr _ _ _ _))
    have hv_r := hv (v1 := v1) (v2 := v2) (σ1 := TSub.snoc σ1 b1) (σ2 := TSub.snoc σ2 b2) hρ ⟨hrel, hb⟩
    rw [Ty.inrSub_eval, ← Tm.tsubst_lift_tsubst1, ← Tm.tsubst_lift_tsubst1] at hv_r
    exact (hCv.exp hstep1 hstep2).mpr ((hCeq _ _).mpr hv_r)

private theorem tmEqOk_lam {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A A' : Ty d n} {B : Ty d (n + 1)} {t t' : Tm d (n + 1)}
    (hB : TyOk S Φ (.snoc Γ A) B) (ht : TmEqOk S Φ (.snoc Γ A) t t' B) :
    TmEqOk S Φ Γ (.lam A t) (.lam A' t') (.pi A B) := by
  intro k ρ v1 v2 σ1 σ2 hρ hrel
  simp only [Ty.dsubst, Ty.tsubst, valRel_pi]
  intro a1 a2 ha
  have hctx : CtxRel S (.snoc Γ A) (DSub.comp v1 ρ) (DSub.comp v2 ρ)
      (TSub.snoc σ1 a1) (TSub.snoc σ2 a2) := ⟨hrel, ha⟩
  have ⟨hBv, _⟩ := hB hρ hctx
  have htr := ht hρ hctx
  rw [Ty.tsubst_lift_tsubst1]
  have hs1 : Steps S (.app (Tm.tsubst σ1 (Tm.dsubst (DSub.comp v1 ρ) (.lam A t))) a1)
      ((t.dsubst (DSub.comp v1 ρ)).tsubst (TSub.snoc σ1 a1)) := by
    simp only [Tm.dsubst, Tm.tsubst]
    rw [← Tm.tsubst_lift_tsubst1]
    exact Steps.single (.app_lam _ _ _)
  have hs2 : Steps S (.app (Tm.tsubst σ2 (Tm.dsubst (DSub.comp v2 ρ) (.lam A' t'))) a2)
      ((t'.dsubst (DSub.comp v2 ρ)).tsubst (TSub.snoc σ2 a2)) := by
    simp only [Tm.dsubst, Tm.tsubst]
    rw [← Tm.tsubst_lift_tsubst1]
    exact Steps.single (.app_lam _ _ _)
  exact (hBv.exp hs1 hs2).mpr htr

private theorem tmEqOk_app {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {B : Ty d (n + 1)} {f f' u u' : Tm d n}
    (hf : TmEqOk S Φ Γ f f' (.pi A B)) (hu : TmEqOk S Φ Γ u u' A) :
    TmEqOk S Φ Γ (.app f u) (.app f' u') (B.tsubst1 u) := by
  intro k ρ v1 v2 σ1 σ2 hρ hrel
  have hf_r := hf hρ hrel
  simp only [Ty.dsubst, Ty.tsubst, valRel_pi] at hf_r
  have happ := hf_r _ _ (hu hρ hrel)
  rw [Ty.tsubst_lift_tsubst1] at happ
  rw [Ty.tsubst1_eval]
  exact happ

private theorem tmEqOk_pair {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {B : Ty d (n + 1)} {t t' u u' : Tm d n}
    (hΓ : CtxOk S Φ Γ) (hA : TyOk S Φ Γ A) (hB : TyOk S Φ (.snoc Γ A) B)
    (ht : TmEqOk S Φ Γ t t' A) (hu : TmEqOk S Φ Γ u u' (B.tsubst1 t)) :
    TmEqOk S Φ Γ (.pair t u) (.pair t' u') (.sigma A B) := by
  intro k ρ v1 v2 σ1 σ2 hρ hrel
  simp only [Ty.dsubst, Ty.tsubst, valRel_sigma]
  have ⟨hAv, _⟩ := hA hρ hrel
  have ht_r := ht hρ hrel
  have hu_r := hu hρ hrel
  rw [Ty.tsubst1_eval] at hu_r
  have hfst1 : Steps S (.fst (.pair ((t.dsubst (DSub.comp v1 ρ)).tsubst σ1) ((u.dsubst (DSub.comp v1 ρ)).tsubst σ1)))
      ((t.dsubst (DSub.comp v1 ρ)).tsubst σ1) := Steps.single (.fst_pair _ _)
  have hfst2 : Steps S (.fst (.pair ((t'.dsubst (DSub.comp v2 ρ)).tsubst σ2) ((u'.dsubst (DSub.comp v2 ρ)).tsubst σ2)))
      ((t'.dsubst (DSub.comp v2 ρ)).tsubst σ2) := Steps.single (.fst_pair _ _)
  have hsnd1 : Steps S (.snd (.pair ((t.dsubst (DSub.comp v1 ρ)).tsubst σ1) ((u.dsubst (DSub.comp v1 ρ)).tsubst σ1)))
      ((u.dsubst (DSub.comp v1 ρ)).tsubst σ1) := Steps.single (.snd_pair _ _)
  have hsnd2 : Steps S (.snd (.pair ((t'.dsubst (DSub.comp v2 ρ)).tsubst σ2) ((u'.dsubst (DSub.comp v2 ρ)).tsubst σ2)))
      ((u'.dsubst (DSub.comp v2 ρ)).tsubst σ2) := Steps.single (.snd_pair _ _)
  have hfst_rel : ValRel S ((A.dsubst (DSub.comp v1 ρ)).tsubst σ1)
      (.fst (.pair ((t.dsubst (DSub.comp v1 ρ)).tsubst σ1) ((u.dsubst (DSub.comp v1 ρ)).tsubst σ1)))
      ((t.dsubst (DSub.comp v1 ρ)).tsubst σ1) :=
    (hAv.exp hfst1 .refl).mpr (hAv.refl_left ht_r)
  have ⟨hBv, hBeq⟩ := hB (v1 := v1) (v2 := v1)
    (σ1 := TSub.snoc σ1 (.fst (.pair ((t.dsubst (DSub.comp v1 ρ)).tsubst σ1) ((u.dsubst (DSub.comp v1 ρ)).tsubst σ1))))
    (σ2 := TSub.snoc σ1 ((t.dsubst (DSub.comp v1 ρ)).tsubst σ1)) hρ
    ⟨hΓ.refl_left hρ hrel, hfst_rel⟩
  refine ⟨(hAv.exp hfst1 hfst2).mpr ht_r, ?_⟩
  rw [Ty.tsubst_lift_tsubst1]
  exact (hBv.exp hsnd1 hsnd2).mpr ((hBeq _ _).mpr hu_r)

private theorem tmEqOk_plam {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {t t' : Tm (d + 1) n} {a0 a1 : Tm d n}
    (hΓ : CtxOk S Φ Γ) (hA : TyOk S Φ.dshift Γ.dshift A)
    (ht : TmEqOk S Φ.dshift Γ.dshift t t' A)
    (h0 : TmEqOk S Φ Γ (t.dsubst1 .zero) a0 (A.dsubst1 .zero))
    (h1 : TmEqOk S Φ Γ (t.dsubst1 .one) a1 (A.dsubst1 .one)) :
    TmEqOk S Φ Γ (.plam t) (.plam t') (.pathP A a0 a1) := by
  intro k ρ v1 v2 σ1 σ2 hρ hrel
  simp only [Ty.dsubst, Ty.tsubst, valRel_pathP]
  have hρL := faceSat_dshift hρ
  have hrel11 := hΓ.refl_left hρ hrel
  have ⟨hA0v, _⟩ := hA (v1 := vExt v1 .zero) (v2 := vExt v1 .zero) hρL
    (ctxRel_dshift_vExt .zero .zero hrel11)
  have ⟨hA1v, _⟩ := hA (v1 := vExt v1 .one) (v2 := vExt v1 .one) hρL
    (ctxRel_dshift_vExt .one .one hrel11)
  have ht0 := ht (v1 := vExt v1 .zero) (v2 := vExt v2 .zero) hρL
    (ctxRel_dshift_vExt .zero .zero hrel)
  have ht1 := ht (v1 := vExt v1 .one) (v2 := vExt v2 .one) hρL
    (ctxRel_dshift_vExt .one .one hrel)
  have htRefl : TermOk S Φ.dshift Γ.dshift t A := tmEqOk_refl_left (ctxOk_dshift hΓ) hA ht
  have ht01 := htRefl (v1 := vExt v1 .zero) (v2 := vExt v1 .one)
    hρL (ctxRel_dshift_vExt .zero .one hrel11)
  simp only [dsubst_vExt_lift, tm_dsubst_vExt_lift, Ty.dsubst1_tsubst, Tm.dsubst1_tsubst] at hA0v hA1v ht0 ht1 ht01
  have h0r := h0 hρ hrel11
  have h1r := h1 hρ hrel11
  rw [Ty.dsubst1_eval, Tm.dsubst1_eval] at h0r h1r
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (hA0v.exp (Steps.single (.papp_plam _ _)) (Steps.single (.papp_plam _ _))).mpr ht0
  · exact (hA1v.exp (Steps.single (.papp_plam _ _)) (Steps.single (.papp_plam _ _))).mpr ht1
  · exact (hA0v.exp (Steps.single (.papp_plam _ _)) .refl).mpr h0r
  · exact (hA1v.exp (Steps.single (.papp_plam _ _)) .refl).mpr h1r
  · exact (hA0v.exp (Steps.single (.papp_plam _ _)) (Steps.single (.papp_plam _ _))).mpr ht01

private theorem tmEqOk_papp_gen {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {a0 a1 p p' : Tm d n} (r r' : Dim d)
    (hΓ : CtxOk S Φ Γ) (hA : TyOk S Φ.dshift Γ.dshift A)
    (hp : TmEqOk S Φ Γ p p' (.pathP A a0 a1)) :
    TmEqOk S Φ Γ (.papp p r) (.papp p' r') (A.dsubst1 r) := by
  intro k ρ v1 v2 σ1 σ2 hρ hrel
  have hρL := faceSat_dshift hρ
  have hrel11 := hΓ.refl_left hρ hrel
  have ⟨hA0v, hA01⟩ := hA (v1 := vExt v1 .zero) (v2 := vExt v1 .one) hρL
    (ctxRel_dshift_vExt .zero .one hrel11)
  have ⟨hA1v, _⟩ := hA (v1 := vExt v1 .one) (v2 := vExt v1 .one) hρL
    (ctxRel_dshift_vExt .one .one hrel11)
  simp only [dsubst_vExt_lift, Ty.dsubst1_tsubst] at hA0v hA1v hA01
  have hpr := hp hρ hrel
  simp only [Ty.dsubst, Ty.tsubst, valRel_pathP] at hpr
  obtain ⟨h0, h1, _, _, h01⟩ := hpr
  rw [Ty.dsubst1_eval]
  simp only [Tm.dsubst, Tm.tsubst]
  rcases dim0_cases (r.subst (DSub.comp v1 ρ)) with hr1 | hr1 <;>
    rcases dim0_cases (r'.subst (DSub.comp v2 ρ)) with hr2 | hr2
  · rw [hr1, hr2]; exact h0
  · rw [hr1, hr2]; exact hA0v.trans h01 ((hA01 _ _).mpr h1)
  · rw [hr1, hr2]; exact (hA01 _ _).mp (hA0v.trans (hA0v.sym h01) h0)
  · rw [hr1, hr2]; exact h1

private theorem tmEqOk_pi_eta {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {B : Ty d (n + 1)} {f g : Tm d n}
    (happ : TmEqOk S Φ (.snoc Γ A) (.app f.tshift (.var 0)) (.app g.tshift (.var 0)) B) :
    TmEqOk S Φ Γ f g (.pi A B) := by
  intro k ρ v1 v2 σ1 σ2 hρ hrel
  simp only [Ty.dsubst, Ty.tsubst, valRel_pi]
  intro a1 a2 ha
  have hr := happ (v1 := v1) (v2 := v2) (σ1 := TSub.snoc σ1 a1) (σ2 := TSub.snoc σ2 a2) hρ ⟨hrel, ha⟩
  simp only [Tm.dsubst, Tm.tsubst, Tm.tshift, Tm.dsubst_tren_comm, Tm.tsubst_tren, TRen.shift,
    TSub.snoc, Fin.cases_zero, Fin.cases_succ] at hr
  rw [Ty.tsubst_lift_tsubst1]
  exact hr

private theorem tmEqOk_pathP_eta {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {a0 a1 p q : Tm d n}
    (hΓ : CtxOk S Φ Γ) (hp : TermOk S Φ Γ p (.pathP A a0 a1))
    (happ : TmEqOk S Φ.dshift Γ.dshift (.papp p.dshift (.var 0)) (.papp q.dshift (.var 0)) A) :
    TmEqOk S Φ Γ p q (.pathP A a0 a1) := by
  intro k ρ v1 v2 σ1 σ2 hρ hrel
  have hρL := faceSat_dshift hρ
  have hpr := hp hρ (hΓ.refl_left hρ hrel)
  simp only [Ty.dsubst, Ty.tsubst, valRel_pathP] at hpr ⊢
  have hr0 := happ (v1 := vExt v1 .zero) (v2 := vExt v2 .zero) hρL
    (ctxRel_dshift_vExt .zero .zero hrel)
  have hr1 := happ (v1 := vExt v1 .one) (v2 := vExt v2 .one) hρL
    (ctxRel_dshift_vExt .one .one hrel)
  simp only [dsubst_vExt_lift, Ty.dsubst1_tsubst, Tm.dsubst, Tm.tsubst,
    Tm.dsubst_comp, vExt_comp_lift_shift, Dim.subst, DSub.comp, DSub.lift, DSub.single,
    Fin.cases_zero] at hr0 hr1
  exact ⟨hr0, hr1, hpr.2.2.1, hpr.2.2.2.1, hpr.2.2.2.2⟩

private theorem tmEqOk_split_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {φ1 φ2 ψ1 ψ2 : Cof d} {t1 t2 u1 u2 : Tm d n} {A : Ty d n}
    (hcov : CofEntails Φ (.cor φ1 ψ1))
    (hΓ : CtxOk S Φ Γ) (hA : TyOk S Φ Γ A)
    (hφ : CofEq Φ φ1 φ2) (hψ : CofEq Φ ψ1 ψ2)
    (ht : TmEqOk S (φ1 :: Φ) Γ t1 t2 A)
    (hu : TmEqOk S (ψ1 :: Φ) Γ u1 u2 A)
    (hov : TmEqOk S (φ1 :: ψ1 :: Φ) Γ t1 u1 A) :
    TmEqOk S Φ Γ (.split φ1 t1 ψ1 u1) (.split φ2 t2 ψ2 u2) A := by
  intro k ρ v1 v2 σ1 σ2 hρ hrel
  have ⟨hAv, hAeq⟩ := hA hρ hrel
  have hAv2 := hAv.of_eq hAeq
  have hρv1 : FaceSat (DSub.comp v1 ρ) Φ := faceSat_mono v1 hρ
  have hρv2 : FaceSat (DSub.comp v2 ρ) Φ := faceSat_mono v2 hρ
  rcases cofEntails_models hcov ρ hρ with hφρ | hψρ
  · have hφ1_v1 : cofEval0 (φ1.dsubst (DSub.comp v1 ρ)) = true :=
      (cofEval0_dsubst_iff _ _).mpr (cofSat_mono v1 ρ φ1 hφρ)
    have hφ2_v2 : cofEval0 (φ2.dsubst (DSub.comp v2 ρ)) = true :=
      (cofEval0_dsubst_iff _ _).mpr ((cofEq_models hφ _ hρv2).mp (cofSat_mono v2 ρ φ1 hφρ))
    have hs1 : Steps S (Tm.tsubst σ1 (Tm.dsubst (DSub.comp v1 ρ) (.split φ1 t1 ψ1 u1)))
        (Tm.tsubst σ1 (Tm.dsubst (DSub.comp v1 ρ) t1)) := Steps.single (.split_l _ _ _ _ hφ1_v1)
    have hs2 : Steps S (Tm.tsubst σ2 (Tm.dsubst (DSub.comp v2 ρ) (.split φ2 t2 ψ2 u2)))
        (Tm.tsubst σ2 (Tm.dsubst (DSub.comp v2 ρ) t2)) := Steps.single (.split_l _ _ _ _ hφ2_v2)
    exact (hAv.exp hs1 hs2).mpr (ht (faceSat_cons hφρ hρ) hrel)
  · have hψΦ := faceSat_cons hψρ hρ
    have hu12 := hu hψΦ hrel
    have hψ1_v1 : cofEval0 (ψ1.dsubst (DSub.comp v1 ρ)) = true :=
      (cofEval0_dsubst_iff _ _).mpr (cofSat_mono v1 ρ ψ1 hψρ)
    have hψ2_v2 : cofEval0 (ψ2.dsubst (DSub.comp v2 ρ)) = true :=
      (cofEval0_dsubst_iff _ _).mpr ((cofEq_models hψ _ hρv2).mp (cofSat_mono v2 ρ ψ1 hψρ))
    have hlhs : ValRel S ((A.dsubst (DSub.comp v1 ρ)).tsubst σ1)
        (((Tm.split φ1 t1 ψ1 u1).dsubst (DSub.comp v1 ρ)).tsubst σ1)
        ((u1.dsubst (DSub.comp v1 ρ)).tsubst σ1) := by
      cases h1 : cofEval0 (φ1.dsubst (DSub.comp v1 ρ)) with
      | true =>
          have hs1 : Steps S (Tm.tsubst σ1 (Tm.dsubst (DSub.comp v1 ρ) (.split φ1 t1 ψ1 u1)))
              (Tm.tsubst σ1 (Tm.dsubst (DSub.comp v1 ρ) t1)) := Steps.single (.split_l _ _ _ _ h1)
          have hov1 := hov (k := 0) (ρ := DSub.comp v1 ρ) (v1 := DSub.id) (v2 := DSub.id)
            (σ1 := σ1) (σ2 := σ1)
            (faceSat_cons ((cofEval0_dsubst_iff _ _).mp h1) (faceSat_cons (cofSat_mono v1 ρ ψ1 hψρ) hρv1))
            (by rw [DSub.id_comp]; exact hΓ.refl_left hρ hrel)
          rw [DSub.id_comp] at hov1
          exact (hAv.exp hs1 .refl).mpr hov1
      | false =>
          have hs1 : Steps S (Tm.tsubst σ1 (Tm.dsubst (DSub.comp v1 ρ) (.split φ1 t1 ψ1 u1)))
              (Tm.tsubst σ1 (Tm.dsubst (DSub.comp v1 ρ) u1)) := Steps.single (.split_r _ _ _ _ h1 hψ1_v1)
          exact (hAv.exp hs1 .refl).mpr (hAv.refl_left hu12)
    have hrhs : ValRel S ((A.dsubst (DSub.comp v2 ρ)).tsubst σ2)
        ((u2.dsubst (DSub.comp v2 ρ)).tsubst σ2)
        (((Tm.split φ2 t2 ψ2 u2).dsubst (DSub.comp v2 ρ)).tsubst σ2) := by
      cases h2 : cofEval0 (φ2.dsubst (DSub.comp v2 ρ)) with
      | true =>
          have hs2 : Steps S (Tm.tsubst σ2 (Tm.dsubst (DSub.comp v2 ρ) (.split φ2 t2 ψ2 u2)))
              (Tm.tsubst σ2 (Tm.dsubst (DSub.comp v2 ρ) t2)) := Steps.single (.split_l _ _ _ _ h2)
          have hφ1_v2 : CofSat (DSub.comp v2 ρ) φ1 :=
            (cofEq_models hφ _ hρv2).mpr ((cofEval0_dsubst_iff _ _).mp h2)
          have hrel22 := hΓ.refl_right hρ hrel
          have ht22 := ht (k := 0) (ρ := DSub.comp v2 ρ) (v1 := DSub.id) (v2 := DSub.id)
            (σ1 := σ2) (σ2 := σ2) (faceSat_cons hφ1_v2 hρv2) (by rw [DSub.id_comp]; exact hrel22)
          have hov2 := hov (k := 0) (ρ := DSub.comp v2 ρ) (v1 := DSub.id) (v2 := DSub.id)
            (σ1 := σ2) (σ2 := σ2)
            (faceSat_cons hφ1_v2 (faceSat_cons (cofSat_mono v2 ρ ψ1 hψρ) hρv2))
            (by rw [DSub.id_comp]; exact hrel22)
          have hu22 := hu (k := 0) (ρ := DSub.comp v2 ρ) (v1 := DSub.id) (v2 := DSub.id)
            (σ1 := σ2) (σ2 := σ2) (faceSat_cons (cofSat_mono v2 ρ ψ1 hψρ) hρv2)
            (by rw [DSub.id_comp]; exact hrel22)
          rw [DSub.id_comp] at ht22 hov2 hu22
          exact (hAv2.exp .refl hs2).mpr (hAv2.trans (hAv2.sym hu22) (hAv2.trans (hAv2.sym hov2) ht22))
      | false =>
          have hs2 : Steps S (Tm.tsubst σ2 (Tm.dsubst (DSub.comp v2 ρ) (.split φ2 t2 ψ2 u2)))
              (Tm.tsubst σ2 (Tm.dsubst (DSub.comp v2 ρ) u2)) := Steps.single (.split_r _ _ _ _ h2 hψ2_v2)
          exact (hAv2.exp .refl hs2).mpr ((hAeq _ _).mp (hAv.refl_right hu12))
    exact hAv.trans hlhs (hAv.trans hu12 ((hAeq _ _).mpr hrhs))

private theorem tube_cond_com {S : Sig} {d n k : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {r : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (ht : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift t A)
    (hcap : TmEqOk S (φ :: Φ) Γ (t.dsubst1 r) b (A.dsubst1 r))
    {ρ : DSub k d} (hρ : FaceSat ρ Φ) (v : DSub 0 k) {σ : TSub 0 0 n}
    (hσ : CtxRel S Γ (DSub.comp v ρ) (DSub.comp v ρ) σ σ)
    (hφ0 : cofEval0 (φ.dsubst (DSub.comp v ρ)) = true) :
    ValRel S (((A.dsubst (DSub.lift (DSub.comp v ρ))).tsubst (TSub.dshift σ)).dsubst1 .zero)
      (((t.dsubst (DSub.lift (DSub.comp v ρ))).tsubst (TSub.dshift σ)).dsubst1 .zero)
      (((t.dsubst (DSub.lift (DSub.comp v ρ))).tsubst (TSub.dshift σ)).dsubst1 .one) ∧
    ValRel S (((A.dsubst (DSub.lift (DSub.comp v ρ))).tsubst (TSub.dshift σ)).dsubst1
        (r.subst (DSub.comp v ρ)))
      (((t.dsubst (DSub.lift (DSub.comp v ρ))).tsubst (TSub.dshift σ)).dsubst1
        (r.subst (DSub.comp v ρ)))
      ((b.dsubst (DSub.comp v ρ)).tsubst σ) := by
  have hφv : CofSat (DSub.comp v ρ) φ := (cofEval0_dsubst_iff _ _).mp hφ0
  have hρv : FaceSat (DSub.comp v ρ) Φ := faceSat_mono v hρ
  have hρL : FaceSat (DSub.lift (DSub.comp v ρ)) (φ.dshift :: Φ.dshift) := by
    refine faceSat_cons ?_ (faceSat_dshift hρv)
    rw [Cof.dshift, cofSat_dsubst, DSub.shift_lift]
    exact cofSat_mono DSub.shift (DSub.comp v ρ) φ hφv
  have ht01 := ht (k := 1) (ρ := DSub.lift (DSub.comp v ρ))
    (v1 := DSub.single .zero) (v2 := DSub.single .one) (σ1 := σ) (σ2 := σ) hρL (by
      rw [ctxRel_dsubst_iff, single_comp_lift_shift, single_comp_lift_shift]
      exact hσ)
  rw [ty_dsubst_single_lift, tm_dsubst_single_lift, tm_dsubst_single_lift,
    Ty.dsubst1_tsubst, Tm.dsubst1_tsubst, Tm.dsubst1_tsubst] at ht01
  have hcap0 := hcap (k := 0) (ρ := DSub.comp v ρ) (v1 := DSub.id) (v2 := DSub.id)
    (σ1 := σ) (σ2 := σ) (faceSat_cons hφv hρv) (by rw [DSub.id_comp]; exact hσ)
  rw [DSub.id_comp, Ty.dsubst1_eval, Tm.dsubst1_eval] at hcap0
  exact ⟨ht01, hcap0⟩

private theorem tube_cond_fhcom {S : Sig} {d n k : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {r : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (ht : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift t A.dshift)
    (hcap : TmEqOk S (φ :: Φ) Γ (t.dsubst1 r) b A)
    {ρ : DSub k d} (hρ : FaceSat ρ Φ) (v : DSub 0 k) {σ : TSub 0 0 n}
    (hσ : CtxRel S Γ (DSub.comp v ρ) (DSub.comp v ρ) σ σ)
    (hφ0 : cofEval0 (φ.dsubst (DSub.comp v ρ)) = true) :
    ValRel S ((A.dsubst (DSub.comp v ρ)).tsubst σ)
      (((t.dsubst (DSub.lift (DSub.comp v ρ))).tsubst (TSub.dshift σ)).dsubst1 .zero)
      (((t.dsubst (DSub.lift (DSub.comp v ρ))).tsubst (TSub.dshift σ)).dsubst1 .one) ∧
    ValRel S ((A.dsubst (DSub.comp v ρ)).tsubst σ)
      (((t.dsubst (DSub.lift (DSub.comp v ρ))).tsubst (TSub.dshift σ)).dsubst1
        (r.subst (DSub.comp v ρ)))
      ((b.dsubst (DSub.comp v ρ)).tsubst σ) := by
  have hφv : CofSat (DSub.comp v ρ) φ := (cofEval0_dsubst_iff _ _).mp hφ0
  have hρv : FaceSat (DSub.comp v ρ) Φ := faceSat_mono v hρ
  have hρL : FaceSat (DSub.lift (DSub.comp v ρ)) (φ.dshift :: Φ.dshift) := by
    refine faceSat_cons ?_ (faceSat_dshift hρv)
    rw [Cof.dshift, cofSat_dsubst, DSub.shift_lift]
    exact cofSat_mono DSub.shift (DSub.comp v ρ) φ hφv
  have ht01 := ht (k := 1) (ρ := DSub.lift (DSub.comp v ρ))
    (v1 := DSub.single .zero) (v2 := DSub.single .one) (σ1 := σ) (σ2 := σ) hρL (by
      rw [ctxRel_dsubst_iff, single_comp_lift_shift, single_comp_lift_shift]
      exact hσ)
  rw [ty_dshift_dsubst_single_lift, tm_dsubst_single_lift, tm_dsubst_single_lift,
    Tm.dsubst1_tsubst, Tm.dsubst1_tsubst] at ht01
  have hcap0 := hcap (k := 0) (ρ := DSub.comp v ρ) (v1 := DSub.id) (v2 := DSub.id)
    (σ1 := σ) (σ2 := σ) (faceSat_cons hφv hρv) (by rw [DSub.id_comp]; exact hσ)
  rw [DSub.id_comp, Tm.dsubst1_eval] at hcap0
  exact ⟨ht01, hcap0⟩

/-- Evaluate a `com` term at any single vertex `(v ∘ ρ, σ)` and relate it to its cap `b`. -/
private theorem valRel_com_point {S : Sig} {d n k : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {r : Dim d} (r' : Dim d) {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hAS : TyStructOk S Φ.dshift Γ.dshift A)
    (ht : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift t A)
    (hb : TermOk S Φ Γ b (A.dsubst1 r))
    (hcap : TmEqOk S (φ :: Φ) Γ (t.dsubst1 r) b (A.dsubst1 r))
    {ρ : DSub k d} (hρ : FaceSat ρ Φ) (v : DSub 0 k) {σ : TSub 0 0 n}
    (hσ : CtxRel S Γ (DSub.comp v ρ) (DSub.comp v ρ) σ σ) :
    ValRel S (((A.dsubst1 r').dsubst (DSub.comp v ρ)).tsubst σ)
      (((Tm.com A r r' φ t b).dsubst (DSub.comp v ρ)).tsubst σ)
      ((b.dsubst (DSub.comp v ρ)).tsubst σ) := by
  have hlineS := tyStructOk_line hAS hρ v hσ
  have hb0 := hb (v1 := v) (v2 := v) hρ hσ
  rw [Ty.dsubst1_eval] at hb0 ⊢
  simp only [Tm.dsubst, Tm.tsubst]
  exact valRel_com0 _ hlineS hb0 (tube_cond_com ht hcap hρ v hσ)

/-- Evaluate an `fhcom` term at any single vertex `(v ∘ ρ, σ)` and target endpoint `s' : Dim 0`. -/
private theorem valRel_fhcom_point_any {S : Sig} {d n k : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {r : Dim d} (s' : Dim 0) {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hAOk : TyOk S Φ Γ A)
    (ht : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift t A.dshift)
    (hb : TermOk S Φ Γ b A)
    (hcap : TmEqOk S (φ :: Φ) Γ (t.dsubst1 r) b A)
    {ρ : DSub k d} (hρ : FaceSat ρ Φ) (v : DSub 0 k) {σ : TSub 0 0 n}
    (hσ : CtxRel S Γ (DSub.comp v ρ) (DSub.comp v ρ) σ σ) :
    ValRel S ((A.dsubst (DSub.comp v ρ)).tsubst σ)
      (.fhcom ((A.dsubst (DSub.comp v ρ)).tsubst σ)
        (r.subst (DSub.comp v ρ)) s' (φ.dsubst (DSub.comp v ρ))
        ((t.dsubst (DSub.lift (DSub.comp v ρ))).tsubst (TSub.dshift σ))
        ((b.dsubst (DSub.comp v ρ)).tsubst σ))
      ((b.dsubst (DSub.comp v ρ)).tsubst σ) := by
  have ⟨hAv, _⟩ := hAOk (v1 := v) (v2 := v) hρ hσ
  have hb0 := hb (v1 := v) (v2 := v) hρ hσ
  exact valRel_fhcom0 hAv hb0 (tube_cond_fhcom ht hcap hρ v hσ)

/-- Evaluate an `fhcom` term at any single vertex `(v ∘ ρ, σ)` and relate it to its cap `b`. -/
private theorem valRel_fhcom_point {S : Sig} {d n k : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {r : Dim d} (r' : Dim d) {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hAOk : TyOk S Φ Γ A)
    (ht : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift t A.dshift)
    (hb : TermOk S Φ Γ b A)
    (hcap : TmEqOk S (φ :: Φ) Γ (t.dsubst1 r) b A)
    {ρ : DSub k d} (hρ : FaceSat ρ Φ) (v : DSub 0 k) {σ : TSub 0 0 n}
    (hσ : CtxRel S Γ (DSub.comp v ρ) (DSub.comp v ρ) σ σ) :
    ValRel S ((A.dsubst (DSub.comp v ρ)).tsubst σ)
      (((Tm.fhcom A r r' φ t b).dsubst (DSub.comp v ρ)).tsubst σ)
      ((b.dsubst (DSub.comp v ρ)).tsubst σ) := by
  simp only [Tm.dsubst, Tm.tsubst]
  exact valRel_fhcom_point_any (r'.subst (DSub.comp v ρ)) hAOk ht hb hcap hρ v hσ

private theorem tmEqOk_com_cap {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {r : Dim d} (r' : Dim d) {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hΓ : CtxOk S Φ Γ) (hAS : TyStructOk S Φ.dshift Γ.dshift A)
    (ht : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift t A)
    (hb : TermOk S Φ Γ b (A.dsubst1 r))
    (hcap : TmEqOk S (φ :: Φ) Γ (t.dsubst1 r) b (A.dsubst1 r)) :
    TmEqOk S Φ Γ (.com A r r' φ t b) b (A.dsubst1 r') := by
  intro k ρ v1 v2 σ1 σ2 hρ hrel
  have hAline := tyStructOk_line hAS hρ v1 (hΓ.refl_left hρ hrel)
  have ⟨hAr'v, hAr'r⟩ := tyStructOk_line_valid hAline (r'.subst (DSub.comp v1 ρ)) (r.subst (DSub.comp v1 ρ))
  rw [← Ty.dsubst1_eval] at hAr'v
  rw [← Ty.dsubst1_eval, ← Ty.dsubst1_eval] at hAr'r
  have hcom1 := valRel_com_point r' hAS ht hb hcap hρ v1 (hΓ.refl_left hρ hrel)
  have hb12 := hb hρ hrel
  exact hAr'v.trans hcom1 ((hAr'r _ _).mpr hb12)

private theorem tmEqOk_fhcom_cap {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {r : Dim d} (r' : Dim d) {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hΓ : CtxOk S Φ Γ) (hAOk : TyOk S Φ Γ A)
    (ht : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift t A.dshift)
    (hb : TermOk S Φ Γ b A)
    (hcap : TmEqOk S (φ :: Φ) Γ (t.dsubst1 r) b A) :
    TmEqOk S Φ Γ (.fhcom A r r' φ t b) b A := by
  intro k ρ v1 v2 σ1 σ2 hρ hrel
  have ⟨hAv, _⟩ := hAOk hρ hrel
  have hf1 := valRel_fhcom_point r' hAOk ht hb hcap hρ v1 (hΓ.refl_left hρ hrel)
  exact hAv.trans hf1 (hb hρ hrel)

private theorem fhcomFill_eval0 {d n k : Nat} (A : Ty d n) (r : Dim d) (φ : Cof d)
    (t : Tm (d + 1) n) (b : Tm d n) (ρ : DSub k (d + 1)) (v : DSub 0 k) (σ : TSub 0 0 n) :
    ((fhcomFill A r φ t b).dsubst (DSub.comp v ρ)).tsubst σ =
      .fhcom ((A.dsubst (DSub.comp v (DSub.comp ρ DSub.shift))).tsubst σ)
        (r.subst (DSub.comp v (DSub.comp ρ DSub.shift)))
        ((Dim.var 0).subst (DSub.comp v ρ))
        (φ.dsubst (DSub.comp v (DSub.comp ρ DSub.shift)))
        ((t.dsubst (DSub.lift (DSub.comp v (DSub.comp ρ DSub.shift)))).tsubst (TSub.dshift σ))
        ((b.dsubst (DSub.comp v (DSub.comp ρ DSub.shift))).tsubst σ) := by
  have hwk : DSub.comp (DSub.lift (DSub.comp v ρ)) DSub.wk1 =
      DSub.lift (DSub.comp v (DSub.comp ρ DSub.shift)) := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    simp only [DSub.comp, DSub.wk1, DSub.lift, Fin.cases_succ, Dim.subst, DSub.shift]
  simp only [fhcomFill, Tm.dsubst, Tm.tsubst, Ty.dshift, Cof.dshift, Dim.dshift,
    Ty.dsubst_comp, Tm.dsubst_comp, Cof.dsubst_comp, Dim.subst_comp, hwk, DSub.comp_assoc]

/-- `fhcomFill A r φ t b` is semantically well-typed in `(Φ.dshift, Γ.dshift)` at `A.dshift`. -/
private theorem termOk_fhcomFill {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {r : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hΓ : CtxOk S Φ Γ) (hAOk : TyOk S Φ Γ A)
    (ht : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift t A.dshift)
    (hb : TermOk S Φ Γ b A)
    (hcap : TmEqOk S (φ :: Φ) Γ (t.dsubst1 r) b A) :
    TermOk S Φ.dshift Γ.dshift (fhcomFill A r φ t b) A.dshift := by
  intro k ρ v1 v2 σ1 σ2 hρ hrel
  have hρ' : FaceSat (DSub.comp ρ DSub.shift) Φ := (faceSat_dshift_iff ρ Φ).mp hρ
  rw [ctxRel_dsubst_iff, ← DSub.comp_assoc, ← DSub.comp_assoc] at hrel
  have ⟨hAv, hAeq⟩ := hAOk hρ' hrel
  rw [Ty.dshift, Ty.dsubst_comp, ← DSub.comp_assoc, fhcomFill_eval0, fhcomFill_eval0]
  have hf1' := valRel_fhcom_point_any ((Dim.var 0).subst (DSub.comp v1 ρ))
    hAOk ht hb hcap hρ' v1 (hΓ.refl_left hρ' hrel)
  have hf2' := valRel_fhcom_point_any ((Dim.var 0).subst (DSub.comp v2 ρ))
    hAOk ht hb hcap hρ' v2 (hΓ.refl_right hρ' hrel)
  exact hAv.trans hf1' (hAv.trans (hb hρ' hrel) (hAv.sym ((hAeq _ _).mpr hf2')))

/-- Under `φ.dshift`, `fhcomFill A r φ t b` is semantically equal to `t` at `A.dshift`. -/
private theorem tmEqOk_fhcomFill_eq_t {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {r : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hΓ : CtxOk S Φ Γ) (hAOk : TyOk S Φ Γ A)
    (ht : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift t A.dshift)
    (hb : TermOk S Φ Γ b A)
    (hcap : TmEqOk S (φ :: Φ) Γ (t.dsubst1 r) b A) :
    TmEqOk S (φ.dshift :: Φ.dshift) Γ.dshift (fhcomFill A r φ t b) t A.dshift := by
  intro k ρ v1 v2 σ1 σ2 hρ hrel
  have hφ1 := (cofSat_dsubst ρ DSub.shift φ).mp (hρ φ.dshift List.mem_cons_self)
  have hΦ1 := (faceSat_dshift_iff ρ Φ).mp (faceSat_cons_tail hρ)
  rw [ctxRel_dsubst_iff, ← DSub.comp_assoc, ← DSub.comp_assoc] at hrel
  rw [Ty.dshift, Ty.dsubst_comp, ← DSub.comp_assoc, fhcomFill_eval0]
  have ⟨hAv, _⟩ := hAOk (v1 := v1) (v2 := v1) hΦ1 (hΓ.refl_left hΦ1 hrel)
  have hfb1 := valRel_fhcom_point_any ((Dim.var 0).subst (DSub.comp v1 ρ))
    hAOk ht hb hcap hΦ1 v1 (hΓ.refl_left hΦ1 hrel)
  have hcap1 := hcap (k := 0) (ρ := DSub.comp v1 (DSub.comp ρ DSub.shift))
    (v1 := DSub.id) (v2 := DSub.id) (σ1 := σ1) (σ2 := σ1)
    (faceSat_cons (cofSat_mono v1 _ φ hφ1) (faceSat_mono v1 hΦ1))
    (by rw [DSub.id_comp]; exact hΓ.refl_left hΦ1 hrel)
  rw [DSub.id_comp, Tm.dsubst1_eval] at hcap1
  have ht_v1v2 : ValRel S ((A.dsubst (DSub.comp v1 (DSub.comp ρ DSub.shift))).tsubst σ1)
      (((t.dsubst (DSub.lift (DSub.comp v1 (DSub.comp ρ DSub.shift)))).tsubst (TSub.dshift σ1)).dsubst1
        (r.subst (DSub.comp v1 (DSub.comp ρ DSub.shift))))
      ((t.dsubst (DSub.comp v2 ρ)).tsubst σ2) := by
    have hρL : FaceSat (DSub.lift (DSub.comp ρ DSub.shift)) (φ.dshift :: Φ.dshift) := by
      refine faceSat_cons ?_ (faceSat_dshift hΦ1)
      rw [Cof.dshift, cofSat_dsubst, DSub.shift_lift]; exact cofSat_mono DSub.shift _ φ hφ1
    have h1 := ht (v1 := vExt v1 (r.subst (DSub.comp v1 (DSub.comp ρ DSub.shift))))
      (v2 := vExt v2 ((Dim.var 0).subst (DSub.comp v2 ρ))) hρL
      (ctxRel_dshift_vExt _ _ hrel)
    have hcomp2 : DSub.comp (vExt v2 ((Dim.var 0).subst (DSub.comp v2 ρ)))
        (DSub.lift (DSub.comp ρ DSub.shift)) = DSub.comp v2 ρ := by
      funext i; refine Fin.cases ?_ (fun j => ?_) i
      · simp only [DSub.comp, vExt, DSub.lift, DSub.single, Fin.cases_zero, Dim.subst]
      · exact congrFun (vExt_comp_lift_shift v2 ((Dim.var 0).subst (DSub.comp v2 ρ))
          (DSub.comp ρ DSub.shift)) j
    rw [Ty.dshift, Ty.dsubst_comp, vExt_comp_lift_shift,
      tm_dsubst_vExt_lift, Tm.dsubst1_tsubst, hcomp2] at h1
    exact h1
  exact hAv.trans hfb1 (hAv.trans (hAv.sym hcap1) ht_v1v2)

private theorem tmEqOk_com_face {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hφ : CofEntails Φ φ) (hΓ : CtxOk S Φ Γ) (hAS : TyStructOk S Φ.dshift Γ.dshift A)
    (ht : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift t A)
    (hb : TermOk S Φ Γ b (A.dsubst1 r))
    (hcap : TmEqOk S (φ :: Φ) Γ (t.dsubst1 r) b (A.dsubst1 r)) :
    TmEqOk S Φ Γ (.com A r r' φ t b) (t.dsubst1 r') (A.dsubst1 r') := by
  intro k ρ v1 v2 σ1 σ2 hρ hrel
  have hAr'S := tyStructOk_dsubst1 hAS r'
  have hcom_b := tmEqOk_com_cap r' hΓ hAS ht hb hcap hρ hrel
  have hφρ := cofEntails_models hφ ρ hρ
  have hφv2 := cofSat_mono v2 ρ φ hφρ
  have hρv2 := faceSat_mono v2 hρ
  have hrel22 := hΓ.refl_right hρ hrel
  have hcap2 := hcap (k := 0) (ρ := DSub.comp v2 ρ) (v1 := DSub.id) (v2 := DSub.id)
    (σ1 := σ2) (σ2 := σ2) (faceSat_cons hφv2 hρv2) (by rw [DSub.id_comp]; exact hrel22)
  rw [DSub.id_comp, Ty.dsubst1_eval, Tm.dsubst1_eval] at hcap2
  have hρL2 : FaceSat (DSub.lift (DSub.comp v2 ρ)) (φ.dshift :: Φ.dshift) := by
    refine faceSat_cons ?_ (faceSat_dshift hρv2)
    rw [Cof.dshift, cofSat_dsubst, DSub.shift_lift]
    exact cofSat_mono DSub.shift _ φ hφv2
  have ht_rr' := ht (k := 1) (ρ := DSub.lift (DSub.comp v2 ρ))
    (v1 := DSub.single (r.subst (DSub.comp v2 ρ)))
    (v2 := DSub.single (r'.subst (DSub.comp v2 ρ))) (σ1 := σ2) (σ2 := σ2) hρL2 (by
      rw [ctxRel_dsubst_iff, single_comp_lift_shift, single_comp_lift_shift]
      exact hrel22)
  rw [ty_dsubst_single_lift, tm_dsubst_single_lift, tm_dsubst_single_lift,
    Ty.dsubst1_tsubst, Tm.dsubst1_tsubst, Tm.dsubst1_tsubst] at ht_rr'
  have hline2 := tyStructOk_line hAS hρ v2 hrel22
  have ⟨hA2r_v, hA2r_r'⟩ := tyStructOk_line_valid hline2
    (r.subst (DSub.comp v2 ρ)) (r'.subst (DSub.comp v2 ρ))
  have hb2_tr' : ValRel S (((A.dsubst1 r').dsubst (DSub.comp v2 ρ)).tsubst σ2)
      ((b.dsubst (DSub.comp v2 ρ)).tsubst σ2)
      (((t.dsubst1 r').dsubst (DSub.comp v2 ρ)).tsubst σ2) := by
    rw [Ty.dsubst1_eval, Tm.dsubst1_eval]
    exact (hA2r_r' _ _).mp (hA2r_v.trans (hA2r_v.sym hcap2) ht_rr')
  have ⟨hAv1, hA12⟩ := tyStructOk_sound hΓ hAr'S hρ hrel
  exact hAv1.trans hcom_b ((hA12 _ _).mpr hb2_tr')

private theorem tmEqOk_com_fhcom {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hΓ : CtxOk S Φ Γ) (hAS : TyStructOk S Φ Γ A)
    (ht : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift t A.dshift)
    (hb : TermOk S Φ Γ b A)
    (hcap : TmEqOk S (φ :: Φ) Γ (t.dsubst1 r) b A) :
    TmEqOk S Φ Γ (.com A.dshift r r' φ t b) (.fhcom A r r' φ t b) A := by
  have hAOk : TyOk S Φ Γ A := tyStructOk_sound hΓ hAS
  have hASd : TyStructOk S Φ.dshift Γ.dshift A.dshift :=
    tyStructOk_dsubst DSub.shift (fun _ hρ => (faceSat_dshift_iff _ _).mp hρ) hAS
  have hb' : TermOk S Φ Γ b (A.dshift.dsubst1 r) := by rw [Ty.dsubst1_dshift]; exact hb
  have hcap' : TmEqOk S (φ :: Φ) Γ (t.dsubst1 r) b (A.dshift.dsubst1 r) := by
    rw [Ty.dsubst1_dshift]; exact hcap
  have hcom_b : TmEqOk S Φ Γ (.com A.dshift r r' φ t b) b (A.dshift.dsubst1 r') :=
    tmEqOk_com_cap r' hΓ hASd ht hb' hcap'
  rw [Ty.dsubst1_dshift] at hcom_b
  have hfh_b : TmEqOk S Φ Γ (.fhcom A r r' φ t b) b A := tmEqOk_fhcom_cap r' hΓ hAOk ht hb hcap
  intro k ρ v1 v2 σ1 σ2 hρ hrel
  exact tmEqOk_trans hΓ hAOk hcom_b (tmEqOk_sym hΓ hAOk hfh_b) hρ hrel

private theorem tmEqOk_com_pi {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A0 : Ty (d + 1) n} {B0 : Ty (d + 1) (n + 1)} {r r' : Dim d} {φ : Cof d}
    {t0 : Tm (d + 1) n} {b0 : Tm d n}
    (hΓ : CtxOk S Φ Γ)
    (hAS : TyStructOk S Φ.dshift Γ.dshift A0)
    (hBS : TyStructOk S Φ.dshift (.snoc Γ.dshift A0) B0)
    (ht : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift t0 (.pi A0 B0))
    (hb : TermOk S Φ Γ b0 ((Ty.pi A0 B0).dsubst1 r))
    (hcap : TmEqOk S (φ :: Φ) Γ (t0.dsubst1 r) b0 ((Ty.pi A0 B0).dsubst1 r)) :
    TmEqOk S Φ Γ (.com (.pi A0 B0) r r' φ t0 b0) (comPiReduct A0 B0 r r' φ t0 b0)
      ((Ty.pi A0 B0).dsubst1 r') := by
  intro k ρ v1 v2 σ1 σ2 hρ hrel
  have hPiS : TyStructOk S Φ.dshift Γ.dshift (.pi A0 B0) := ⟨hAS, hBS⟩
  have hPiR'S := tyStructOk_dsubst1 hPiS r'
  have hcom_b := tmEqOk_com_cap r' hΓ hPiS ht hb hcap hρ hrel
  have hrel22 := hΓ.refl_right hρ hrel
  let ⟨hA2S, hB2S⟩ := tyStructOk_line hPiS hρ v2 hrel22
  have hb2 := hb (v1 := v2) (v2 := v2) hρ hrel22
  rw [Ty.dsubst1_eval] at hb2
  have hred2 : ValRel S (((Ty.pi A0 B0).dsubst1 r').dsubst (DSub.comp v2 ρ) |>.tsubst σ2)
      (((comPiReduct A0 B0 r r' φ t0 b0).dsubst (DSub.comp v2 ρ)).tsubst σ2)
      ((b0.dsubst (DSub.comp v2 ρ)).tsubst σ2) := by
    rw [Ty.dsubst1_eval, comPiReduct_dsubst, comPiReduct_tsubst]
    exact valRel_comPiReduct0 hA2S hB2S hb2 (tube_cond_com ht hcap hρ v2 hrel22)
  have ⟨hAv1, hA12⟩ := tyStructOk_sound hΓ hPiR'S hρ hrel
  exact hAv1.trans hcom_b (hAv1.sym ((hA12 _ _).mpr hred2))

private theorem tmEqOk_com_sigma {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A0 : Ty (d + 1) n} {B0 : Ty (d + 1) (n + 1)} {r r' : Dim d} {φ : Cof d}
    {t0 : Tm (d + 1) n} {b0 : Tm d n}
    (hΓ : CtxOk S Φ Γ)
    (hAS : TyStructOk S Φ.dshift Γ.dshift A0)
    (hBS : TyStructOk S Φ.dshift (.snoc Γ.dshift A0) B0)
    (ht : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift t0 (.sigma A0 B0))
    (hb : TermOk S Φ Γ b0 ((Ty.sigma A0 B0).dsubst1 r))
    (hcap : TmEqOk S (φ :: Φ) Γ (t0.dsubst1 r) b0 ((Ty.sigma A0 B0).dsubst1 r)) :
    TmEqOk S Φ Γ (.com (.sigma A0 B0) r r' φ t0 b0) (comSigmaReduct A0 B0 r r' φ t0 b0)
      ((Ty.sigma A0 B0).dsubst1 r') := by
  intro k ρ v1 v2 σ1 σ2 hρ hrel
  have hSigS : TyStructOk S Φ.dshift Γ.dshift (.sigma A0 B0) := ⟨hAS, hBS⟩
  have hSigR'S := tyStructOk_dsubst1 hSigS r'
  have hcom_b := tmEqOk_com_cap r' hΓ hSigS ht hb hcap hρ hrel
  have hrel22 := hΓ.refl_right hρ hrel
  let ⟨hA2S, hB2S⟩ := tyStructOk_line hSigS hρ v2 hrel22
  have hb2 := hb (v1 := v2) (v2 := v2) hρ hrel22
  rw [Ty.dsubst1_eval] at hb2
  have hred2 : ValRel S (((Ty.sigma A0 B0).dsubst1 r').dsubst (DSub.comp v2 ρ) |>.tsubst σ2)
      (((comSigmaReduct A0 B0 r r' φ t0 b0).dsubst (DSub.comp v2 ρ)).tsubst σ2)
      ((b0.dsubst (DSub.comp v2 ρ)).tsubst σ2) := by
    rw [Ty.dsubst1_eval, comSigmaReduct_dsubst, comSigmaReduct_tsubst]
    exact valRel_comSigmaReduct0 hA2S hB2S hb2 (tube_cond_com ht hcap hρ v2 hrel22)
  have ⟨hAv1, hA12⟩ := tyStructOk_sound hΓ hSigR'S hρ hrel
  exact hAv1.trans hcom_b (hAv1.sym ((hA12 _ _).mpr hred2))

private theorem tmEqOk_com_pathP {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A0 : Ty (d + 2) n} {a0 a1 : Tm (d + 1) n} {r r' : Dim d} {φ : Cof d}
    {t0 : Tm (d + 1) n} {b0 : Tm d n}
    (hΓ : CtxOk S Φ Γ)
    (hAS : TyStructOk S Φ.dshift.dshift Γ.dshift.dshift A0)
    (ha0 : TermOk S Φ.dshift Γ.dshift a0 (A0.dsubst1 .zero))
    (ha1 : TermOk S Φ.dshift Γ.dshift a1 (A0.dsubst1 .one))
    (ht : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift t0 (.pathP A0 a0 a1))
    (hb : TermOk S Φ Γ b0 ((Ty.pathP A0 a0 a1).dsubst1 r))
    (hcap : TmEqOk S (φ :: Φ) Γ (t0.dsubst1 r) b0 ((Ty.pathP A0 a0 a1).dsubst1 r)) :
    TmEqOk S Φ Γ (.com (.pathP A0 a0 a1) r r' φ t0 b0)
      (comPathPReduct A0 a0 a1 r r' φ t0 b0) ((Ty.pathP A0 a0 a1).dsubst1 r') := by
  intro k ρ v1 v2 σ1 σ2 hρ hrel
  have hPathS : TyStructOk S Φ.dshift Γ.dshift (.pathP A0 a0 a1) := ⟨hAS, ha0, ha1⟩
  have hPathR'S := tyStructOk_dsubst1 hPathS r'
  have hcom_b := tmEqOk_com_cap r' hΓ hPathS ht hb hcap hρ hrel
  have hrel22 := hΓ.refl_right hρ hrel
  let ⟨hA2S, ha0_2, ha1_2⟩ := tyStructOk_line hPathS hρ v2 hrel22
  have hb2 := hb (v1 := v2) (v2 := v2) hρ hrel22
  rw [Ty.dsubst1_eval] at hb2
  have hred2 : ValRel S (((Ty.pathP A0 a0 a1).dsubst1 r').dsubst (DSub.comp v2 ρ) |>.tsubst σ2)
      (((comPathPReduct A0 a0 a1 r r' φ t0 b0).dsubst (DSub.comp v2 ρ)).tsubst σ2)
      ((b0.dsubst (DSub.comp v2 ρ)).tsubst σ2) := by
    rw [Ty.dsubst1_eval, comPathPReduct_dsubst, comPathPReduct_tsubst]
    exact valRel_comPathPReduct0 hA2S ha0_2 ha1_2 hb2 (tube_cond_com ht hcap hρ v2 hrel22)
  have ⟨hAv1, hA12⟩ := tyStructOk_sound hΓ hPathR'S hρ hrel
  exact hAv1.trans hcom_b (hAv1.sym ((hA12 _ _).mpr hred2))

private theorem tmEqOk_com_sum_inl {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A0 B0 : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d}
    {t t0 : Tm (d + 1) n} {b b0 : Tm d n}
    (hΓ : CtxOk S Φ Γ)
    (hAS : TyStructOk S Φ.dshift Γ.dshift A0)
    (hBS : TyStructOk S Φ.dshift Γ.dshift B0)
    (ht : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift t (.sum A0 B0))
    (ht0 : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift t0 A0)
    (hb : TermOk S Φ Γ b ((Ty.sum A0 B0).dsubst1 r))
    (hb0 : TermOk S Φ Γ b0 (A0.dsubst1 r))
    (hbeq : TmEqOk S Φ Γ b (.inl b0) ((Ty.sum A0 B0).dsubst1 r))
    (hcap : TmEqOk S (φ :: Φ) Γ (t.dsubst1 r) b ((Ty.sum A0 B0).dsubst1 r))
    (hcap0 : TmEqOk S (φ :: Φ) Γ (t0.dsubst1 r) b0 (A0.dsubst1 r)) :
    TmEqOk S Φ Γ (.com (.sum A0 B0) r r' φ t b) (.inl (.com A0 r r' φ t0 b0))
      ((Ty.sum A0 B0).dsubst1 r') := by
  have hSumS : TyStructOk S Φ.dshift Γ.dshift (.sum A0 B0) := ⟨hAS, hBS⟩
  have hSumR'Ok : TyOk S Φ Γ ((Ty.sum A0 B0).dsubst1 r') :=
    tyStructOk_sound hΓ (tyStructOk_dsubst1 hSumS r')
  have hcom_b : TmEqOk S Φ Γ (.com (.sum A0 B0) r r' φ t b) b ((Ty.sum A0 B0).dsubst1 r') :=
    tmEqOk_com_cap r' hΓ hSumS ht hb hcap
  have hcom0_b0 : TmEqOk S Φ Γ (.com A0 r r' φ t0 b0) b0 (A0.dsubst1 r') :=
    tmEqOk_com_cap r' hΓ hAS ht0 hb0 hcap0
  have hinl_com0 : TmEqOk S Φ Γ (.inl (.com A0 r r' φ t0 b0)) (.inl b0)
      ((Ty.sum A0 B0).dsubst1 r') :=
    fun hρ hrel => (valRel_sum _ _ _ _).mpr (Or.inl ⟨_, _, .refl, .refl, hcom0_b0 hρ hrel⟩)
  have hb_inlb0 : TmEqOk S Φ Γ b (.inl b0) ((Ty.sum A0 B0).dsubst1 r') := by
    intro k ρ v1 v2 σ1 σ2 hρ hrel
    have hline := tyStructOk_line hSumS hρ v1 (hΓ.refl_left hρ hrel)
    have ⟨_, hEqr'r⟩ := tyStructOk_line_valid hline (r'.subst (DSub.comp v1 ρ)) (r.subst (DSub.comp v1 ρ))
    rw [← Ty.dsubst1_eval, ← Ty.dsubst1_eval] at hEqr'r
    exact (hEqr'r _ _).mpr (hbeq hρ hrel)
  intro k ρ v1 v2 σ1 σ2 hρ hrel
  exact tmEqOk_trans hΓ hSumR'Ok hcom_b
    (tmEqOk_trans hΓ hSumR'Ok hb_inlb0 (tmEqOk_sym hΓ hSumR'Ok hinl_com0)) hρ hrel

private theorem tmEqOk_com_sum_inr {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A0 B0 : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d}
    {t t0 : Tm (d + 1) n} {b b0 : Tm d n}
    (hΓ : CtxOk S Φ Γ)
    (hAS : TyStructOk S Φ.dshift Γ.dshift A0)
    (hBS : TyStructOk S Φ.dshift Γ.dshift B0)
    (ht : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift t (.sum A0 B0))
    (ht0 : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift t0 B0)
    (hb : TermOk S Φ Γ b ((Ty.sum A0 B0).dsubst1 r))
    (hb0 : TermOk S Φ Γ b0 (B0.dsubst1 r))
    (hbeq : TmEqOk S Φ Γ b (.inr b0) ((Ty.sum A0 B0).dsubst1 r))
    (hcap : TmEqOk S (φ :: Φ) Γ (t.dsubst1 r) b ((Ty.sum A0 B0).dsubst1 r))
    (hcap0 : TmEqOk S (φ :: Φ) Γ (t0.dsubst1 r) b0 (B0.dsubst1 r)) :
    TmEqOk S Φ Γ (.com (.sum A0 B0) r r' φ t b) (.inr (.com B0 r r' φ t0 b0))
      ((Ty.sum A0 B0).dsubst1 r') := by
  have hSumS : TyStructOk S Φ.dshift Γ.dshift (.sum A0 B0) := ⟨hAS, hBS⟩
  have hSumR'Ok : TyOk S Φ Γ ((Ty.sum A0 B0).dsubst1 r') :=
    tyStructOk_sound hΓ (tyStructOk_dsubst1 hSumS r')
  have hcom_b : TmEqOk S Φ Γ (.com (.sum A0 B0) r r' φ t b) b ((Ty.sum A0 B0).dsubst1 r') :=
    tmEqOk_com_cap r' hΓ hSumS ht hb hcap
  have hcom0_b0 : TmEqOk S Φ Γ (.com B0 r r' φ t0 b0) b0 (B0.dsubst1 r') :=
    tmEqOk_com_cap r' hΓ hBS ht0 hb0 hcap0
  have hinr_com0 : TmEqOk S Φ Γ (.inr (.com B0 r r' φ t0 b0)) (.inr b0)
      ((Ty.sum A0 B0).dsubst1 r') :=
    fun hρ hrel => (valRel_sum _ _ _ _).mpr (Or.inr ⟨_, _, .refl, .refl, hcom0_b0 hρ hrel⟩)
  have hb_inrb0 : TmEqOk S Φ Γ b (.inr b0) ((Ty.sum A0 B0).dsubst1 r') := by
    intro k ρ v1 v2 σ1 σ2 hρ hrel
    have hline := tyStructOk_line hSumS hρ v1 (hΓ.refl_left hρ hrel)
    have ⟨_, hEqr'r⟩ := tyStructOk_line_valid hline (r'.subst (DSub.comp v1 ρ)) (r.subst (DSub.comp v1 ρ))
    rw [← Ty.dsubst1_eval, ← Ty.dsubst1_eval] at hEqr'r
    exact (hEqr'r _ _).mpr (hbeq hρ hrel)
  intro k ρ v1 v2 σ1 σ2 hρ hrel
  exact tmEqOk_trans hΓ hSumR'Ok hcom_b
    (tmEqOk_trans hΓ hSumR'Ok hb_inrb0 (tmEqOk_sym hΓ hSumR'Ok hinr_com0)) hρ hrel

private theorem tmEqOk_fhcom_face {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hφ : CofEntails Φ φ) (hΓ : CtxOk S Φ Γ) (hAOk : TyOk S Φ Γ A)
    (ht : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift t A.dshift)
    (hb : TermOk S Φ Γ b A)
    (hcap : TmEqOk S (φ :: Φ) Γ (t.dsubst1 r) b A) :
    TmEqOk S Φ Γ (.fhcom A r r' φ t b) (t.dsubst1 r') A := by
  intro k ρ v1 v2 σ1 σ2 hρ hrel
  have hfh_b := tmEqOk_fhcom_cap r' hΓ hAOk ht hb hcap hρ hrel
  have hφρ := cofEntails_models hφ ρ hρ
  have hφv2 := cofSat_mono v2 ρ φ hφρ
  have hρv2 := faceSat_mono v2 hρ
  have hrel22 := hΓ.refl_right hρ hrel
  have hcap2 := hcap (k := 0) (ρ := DSub.comp v2 ρ) (v1 := DSub.id) (v2 := DSub.id)
    (σ1 := σ2) (σ2 := σ2) (faceSat_cons hφv2 hρv2) (by rw [DSub.id_comp]; exact hrel22)
  rw [DSub.id_comp, Tm.dsubst1_eval] at hcap2
  have hρL2 : FaceSat (DSub.lift (DSub.comp v2 ρ)) (φ.dshift :: Φ.dshift) := by
    refine faceSat_cons ?_ (faceSat_dshift hρv2)
    rw [Cof.dshift, cofSat_dsubst, DSub.shift_lift]
    exact cofSat_mono DSub.shift _ φ hφv2
  have ht_rr' := ht (k := 1) (ρ := DSub.lift (DSub.comp v2 ρ))
    (v1 := DSub.single (r.subst (DSub.comp v2 ρ)))
    (v2 := DSub.single (r'.subst (DSub.comp v2 ρ))) (σ1 := σ2) (σ2 := σ2) hρL2 (by
      rw [ctxRel_dsubst_iff, single_comp_lift_shift, single_comp_lift_shift]
      exact hrel22)
  rw [ty_dshift_dsubst_single_lift, tm_dsubst_single_lift, tm_dsubst_single_lift,
    Tm.dsubst1_tsubst, Tm.dsubst1_tsubst] at ht_rr'
  have ⟨hAv1, hA12⟩ := hAOk hρ hrel
  have hAv2 := hAv1.of_eq hA12
  have hb2_tr' : ValRel S ((A.dsubst (DSub.comp v2 ρ)).tsubst σ2)
      ((b.dsubst (DSub.comp v2 ρ)).tsubst σ2)
      (((t.dsubst1 r').dsubst (DSub.comp v2 ρ)).tsubst σ2) := by
    rw [Tm.dsubst1_eval]
    exact hAv2.trans (hAv2.sym hcap2) ht_rr'
  exact hAv1.trans hfh_b ((hA12 _ _).mpr hb2_tr')

private theorem tmEqOk_fhcom_const {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n} {c : Tm d n}
    (hΓ : CtxOk S Φ Γ) (hAOk : TyOk S Φ Γ A)
    (ht : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift t A.dshift)
    (hb : TermOk S Φ Γ b A)
    (hteq : TmEqOk S (φ.dshift :: Φ.dshift) Γ.dshift t c.dshift A.dshift)
    (hbeq : TmEqOk S Φ Γ b c A) :
    TmEqOk S Φ Γ (.fhcom A r r' φ t b) c A := by
  have hcapOk : TmEqOk S (φ :: Φ) Γ (t.dsubst1 r) b A := by
    have htr_c : TmEqOk S (φ :: Φ) Γ (t.dsubst1 r) (c.dshift.dsubst1 r) (A.dshift.dsubst1 r) :=
      tmEqOk_dsubst1 (Φ := φ :: Φ) (by
        refine tmEqOk_faceWeaken (fun ρ hρ => ?_) hteq
        have h1 := (faceSat_dshift_iff ρ (φ :: Φ)).mp hρ
        exact faceSat_cons ((cofSat_dsubst ρ DSub.shift φ).mpr (h1 φ List.mem_cons_self))
          ((faceSat_dshift_iff ρ Φ).mpr (faceSat_cons_tail h1))) r
    rw [Ty.dsubst1_dshift, Tm.dsubst1_dshift] at htr_c
    intro k ρ v1 v2 σ1 σ2 hρ hrel
    exact tmEqOk_trans (ctxOk_faceWeaken (fun _ => faceSat_cons_tail) hΓ)
      (tyOk_faceWeaken (fun _ => faceSat_cons_tail) hAOk) htr_c
      (tmEqOk_faceWeaken (fun _ => faceSat_cons_tail) (tmEqOk_sym hΓ hAOk hbeq)) hρ hrel
  intro k ρ v1 v2 σ1 σ2 hρ hrel
  exact tmEqOk_trans hΓ hAOk (tmEqOk_fhcom_cap r' hΓ hAOk ht hb hcapOk) hbeq hρ hrel

private theorem tmEqOk_fhcom_inl {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A0 B0 : Ty d n} {r r' : Dim d} {φ : Cof d}
    {t t0 : Tm (d + 1) n} {b b0 : Tm d n}
    (hΓ : CtxOk S Φ Γ) (hAS : TyStructOk S Φ Γ A0) (hBS : TyStructOk S Φ Γ B0)
    (ht : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift t (.sum A0.dshift B0.dshift))
    (ht0 : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift t0 A0.dshift)
    (hb : TermOk S Φ Γ b (.sum A0 B0))
    (hb0 : TermOk S Φ Γ b0 A0)
    (hbeq : TmEqOk S Φ Γ b (.inl b0) (.sum A0 B0))
    (hcap : TmEqOk S (φ :: Φ) Γ (t.dsubst1 r) b (.sum A0 B0))
    (hcap0 : TmEqOk S (φ :: Φ) Γ (t0.dsubst1 r) b0 A0) :
    TmEqOk S Φ Γ (.fhcom (.sum A0 B0) r r' φ t b) (.inl (.com A0.dshift r r' φ t0 b0)) (.sum A0 B0) := by
  have hSumOk : TyOk S Φ Γ (.sum A0 B0) := tyStructOk_sound hΓ (A := .sum A0 B0) ⟨hAS, hBS⟩
  have hASd : TyStructOk S Φ.dshift Γ.dshift A0.dshift :=
    tyStructOk_dsubst DSub.shift (fun _ hρ => (faceSat_dshift_iff _ _).mp hρ) hAS
  have hb0' : TermOk S Φ Γ b0 (A0.dshift.dsubst1 r) := by rw [Ty.dsubst1_dshift]; exact hb0
  have hcap0' : TmEqOk S (φ :: Φ) Γ (t0.dsubst1 r) b0 (A0.dshift.dsubst1 r) := by
    rw [Ty.dsubst1_dshift]; exact hcap0
  have hcom0 : TmEqOk S Φ Γ (.com A0.dshift r r' φ t0 b0) b0 (A0.dshift.dsubst1 r') :=
    tmEqOk_com_cap r' hΓ hASd ht0 hb0' hcap0'
  rw [Ty.dsubst1_dshift] at hcom0
  have hinl_eq : TmEqOk S Φ Γ (.inl (.com A0.dshift r r' φ t0 b0)) (.inl b0) (.sum A0 B0) :=
    fun hρ hrel => (valRel_sum _ _ _ _).mpr (Or.inl ⟨_, _, .refl, .refl, hcom0 hρ hrel⟩)
  intro k ρ v1 v2 σ1 σ2 hρ hrel
  exact tmEqOk_trans hΓ hSumOk (tmEqOk_fhcom_cap r' hΓ hSumOk ht hb hcap)
    (tmEqOk_trans hΓ hSumOk hbeq (tmEqOk_sym hΓ hSumOk hinl_eq)) hρ hrel

private theorem tmEqOk_fhcom_inr {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A0 B0 : Ty d n} {r r' : Dim d} {φ : Cof d}
    {t t0 : Tm (d + 1) n} {b b0 : Tm d n}
    (hΓ : CtxOk S Φ Γ) (hAS : TyStructOk S Φ Γ A0) (hBS : TyStructOk S Φ Γ B0)
    (ht : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift t (.sum A0.dshift B0.dshift))
    (ht0 : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift t0 B0.dshift)
    (hb : TermOk S Φ Γ b (.sum A0 B0))
    (hb0 : TermOk S Φ Γ b0 B0)
    (hbeq : TmEqOk S Φ Γ b (.inr b0) (.sum A0 B0))
    (hcap : TmEqOk S (φ :: Φ) Γ (t.dsubst1 r) b (.sum A0 B0))
    (hcap0 : TmEqOk S (φ :: Φ) Γ (t0.dsubst1 r) b0 B0) :
    TmEqOk S Φ Γ (.fhcom (.sum A0 B0) r r' φ t b) (.inr (.com B0.dshift r r' φ t0 b0)) (.sum A0 B0) := by
  have hSumOk : TyOk S Φ Γ (.sum A0 B0) := tyStructOk_sound hΓ (A := .sum A0 B0) ⟨hAS, hBS⟩
  have hBSd : TyStructOk S Φ.dshift Γ.dshift B0.dshift :=
    tyStructOk_dsubst DSub.shift (fun _ hρ => (faceSat_dshift_iff _ _).mp hρ) hBS
  have hb0' : TermOk S Φ Γ b0 (B0.dshift.dsubst1 r) := by rw [Ty.dsubst1_dshift]; exact hb0
  have hcap0' : TmEqOk S (φ :: Φ) Γ (t0.dsubst1 r) b0 (B0.dshift.dsubst1 r) := by
    rw [Ty.dsubst1_dshift]; exact hcap0
  have hcom0 : TmEqOk S Φ Γ (.com B0.dshift r r' φ t0 b0) b0 (B0.dshift.dsubst1 r') :=
    tmEqOk_com_cap r' hΓ hBSd ht0 hb0' hcap0'
  rw [Ty.dsubst1_dshift] at hcom0
  have hinr_eq : TmEqOk S Φ Γ (.inr (.com B0.dshift r r' φ t0 b0)) (.inr b0) (.sum A0 B0) :=
    fun hρ hrel => (valRel_sum _ _ _ _).mpr (Or.inr ⟨_, _, .refl, .refl, hcom0 hρ hrel⟩)
  intro k ρ v1 v2 σ1 σ2 hρ hrel
  exact tmEqOk_trans hΓ hSumOk (tmEqOk_fhcom_cap r' hΓ hSumOk ht hb hcap)
    (tmEqOk_trans hΓ hSumOk hbeq (tmEqOk_sym hΓ hSumOk hinr_eq)) hρ hrel

private theorem tmEqOk_boolRec_fhcom {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {C : Ty d (n + 1)} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b u0 u1 : Tm d n}
    (hΓ : CtxOk S Φ Γ) (hΓb : CtxOk S Φ (.snoc Γ .bool))
    (hCS : TyStructOk S Φ (.snoc Γ .bool) C)
    (ht : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift t .bool)
    (hb : TermOk S Φ Γ b .bool)
    (hcap : TmEqOk S (φ :: Φ) Γ (t.dsubst1 r) b .bool)
    (hu0 : TermOk S Φ Γ u0 (C.tsubst1 .true))
    (hu1 : TermOk S Φ Γ u1 (C.tsubst1 .false)) :
    TmEqOk S Φ Γ (.boolRec C (.fhcom .bool r r' φ t b) u0 u1)
      (.com (C.dshift.tsubst1 (fhcomFill .bool r φ t b)) r r' φ
        (.boolRec C.dshift t u0.dshift u1.dshift) (.boolRec C b u0 u1))
      (C.tsubst1 (.fhcom .bool r r' φ t b)) := by
  have hBOk : TyOk S Φ Γ .bool := tyStructOk_sound hΓ (A := .bool) trivial
  have hCOk : TyOk S Φ (.snoc Γ .bool) C := tyStructOk_sound hΓb hCS
  have hfh_b : TmEqOk S Φ Γ (.fhcom .bool r r' φ t b) b .bool :=
    tmEqOk_fhcom_cap r' hΓ hBOk ht hb hcap
  have hCfhOk : TyOk S Φ Γ (C.tsubst1 (.fhcom .bool r r' φ t b)) :=
    tyStructOk_sound hΓ (tyStructOk_tsubst1 hCS (tmEqOk_refl_left hΓ hBOk hfh_b))
  have hlhs_b : TmEqOk S Φ Γ (.boolRec C (.fhcom .bool r r' φ t b) u0 u1)
      (.boolRec C b u0 u1) (C.tsubst1 (.fhcom .bool r r' φ t b)) :=
    tmEqOk_boolRec hΓ hCOk hfh_b hu0 hu1
  have hfillOk : TermOk S Φ.dshift Γ.dshift (fhcomFill .bool r φ t b) .bool :=
    termOk_fhcomFill hΓ hBOk ht hb hcap
  have hCSd : TyStructOk S Φ.dshift (.snoc Γ.dshift .bool) C.dshift :=
    tyStructOk_dsubst DSub.shift (fun _ hρ => (faceSat_dshift_iff _ _).mp hρ) hCS
  have hMS : TyStructOk S Φ.dshift Γ.dshift (C.dshift.tsubst1 (fhcomFill .bool r φ t b)) :=
    tyStructOk_tsubst1 hCSd hfillOk
  have hM_at : ∀ s : Dim d, (C.dshift.tsubst1 (fhcomFill .bool r φ t b)).dsubst1 s =
      C.tsubst1 (.fhcom .bool r s φ t b) := fun s => by
    rw [Ty.dsubst1, Ty.tsubst1_dsubst, ← Ty.dsubst1, Ty.dsubst1_dshift, ← Tm.dsubst1, fhcomFill_dsubst1]
  have hM_eq_b : ∀ s : Dim d, TyEqOk S Φ Γ (C.tsubst1 (.fhcom .bool r s φ t b)) (C.tsubst1 b) := by
    intro s k ρ v1 v2 σ1 σ2 hρ hrel
    rw [Ty.tsubst1_eval, Ty.tsubst1_eval]
    exact (hCOk (v1 := v1) (v2 := v2) (σ1 := TSub.snoc σ1 _) (σ2 := TSub.snoc σ2 _) hρ
      ⟨hrel, tmEqOk_fhcom_cap s hΓ hBOk ht hb hcap hρ hrel⟩).2
  have hfill_eq_t : TmEqOk S (φ.dshift :: Φ.dshift) Γ.dshift (fhcomFill .bool r φ t b) t .bool :=
    tmEqOk_fhcomFill_eq_t hΓ hBOk ht hb hcap
  have hΓdOk : CtxOk S (φ.dshift :: Φ.dshift) Γ.dshift :=
    ctxOk_faceWeaken (fun _ => faceSat_cons_tail) (ctxOk_dshift hΓ)
  have hCOkd : TyOk S (φ.dshift :: Φ.dshift) (.snoc Γ.dshift .bool) C.dshift :=
    tyOk_faceWeaken (fun _ => faceSat_cons_tail)
      (tyOk_dsubst DSub.shift (fun _ hρ => (faceSat_dshift_iff _ _).mp hρ) hCOk)
  have hu0d : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift u0.dshift (C.dshift.tsubst1 .true) := by
    have h : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift u0.dshift (C.tsubst1 .true).dshift :=
      tmEqOk_faceWeaken (fun _ => faceSat_cons_tail)
        (tmEqOk_dsubst DSub.shift (fun _ hρ => (faceSat_dshift_iff _ _).mp hρ) hu0)
    rw [Ty.dshift, Ty.tsubst1_dsubst] at h
    intro k ρ v1 v2 σ1 σ2 hρ hrel; exact h hρ hrel
  have hu1d : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift u1.dshift (C.dshift.tsubst1 .false) := by
    have h : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift u1.dshift (C.tsubst1 .false).dshift :=
      tmEqOk_faceWeaken (fun _ => faceSat_cons_tail)
        (tmEqOk_dsubst DSub.shift (fun _ hρ => (faceSat_dshift_iff _ _).mp hρ) hu1)
    rw [Ty.dshift, Ty.tsubst1_dsubst] at h
    intro k ρ v1 v2 σ1 σ2 hρ hrel; exact h hρ hrel
  have htubeOk : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift
      (.boolRec C.dshift t u0.dshift u1.dshift)
      (C.dshift.tsubst1 (fhcomFill .bool r φ t b)) := by
    refine tmEqOk_conv hΓdOk (tmEqOk_boolRec hΓdOk hCOkd ht hu0d hu1d) ?_
    intro k ρ v1 v2 σ1 σ2 hρ hrel
    rw [Ty.tsubst1_eval, Ty.tsubst1_eval]
    exact (hCOkd (v1 := v1) (v2 := v2) (σ1 := TSub.snoc σ1 _) (σ2 := TSub.snoc σ2 _) hρ
      ⟨hrel, tmEqOk_sym hΓdOk (tyOk_faceWeaken (fun _ => faceSat_cons_tail)
        (tyOk_dsubst DSub.shift (fun _ h => (faceSat_dshift_iff _ _).mp h) hBOk))
        hfill_eq_t hρ hrel⟩).2
  have hbaseOk : TermOk S Φ Γ (.boolRec C b u0 u1)
      ((C.dshift.tsubst1 (fhcomFill .bool r φ t b)).dsubst1 r) := by
    rw [hM_at r]
    intro k ρ v1 v2 σ1 σ2 hρ hrel
    exact tmEqOk_conv hΓ (tmEqOk_boolRec hΓ hCOk hb hu0 hu1) (tyEqOk_sym hΓ (hM_eq_b r)) hρ hrel
  have hcapRecOk : TmEqOk S (φ :: Φ) Γ
      ((Tm.boolRec C.dshift t u0.dshift u1.dshift).dsubst1 r)
      (.boolRec C b u0 u1)
      ((C.dshift.tsubst1 (fhcomFill .bool r φ t b)).dsubst1 r) := by
    rw [hM_at r]
    simp only [Tm.dsubst1, Tm.dsubst, Ty.dsubst1_dshift, Tm.dsubst1_dshift]
    have hΓφ : CtxOk S (φ :: Φ) Γ := ctxOk_faceWeaken (fun _ => faceSat_cons_tail) hΓ
    have hCφ : TyOk S (φ :: Φ) (.snoc Γ .bool) C :=
      tyOk_faceWeaken (fun _ => faceSat_cons_tail) hCOk
    have hrec : TmEqOk S (φ :: Φ) Γ (.boolRec C (t.dsubst1 r) u0 u1) (.boolRec C b u0 u1)
        (C.tsubst1 (t.dsubst1 r)) :=
      tmEqOk_boolRec hΓφ hCφ hcap
        (tmEqOk_faceWeaken (fun _ => faceSat_cons_tail) hu0)
        (tmEqOk_faceWeaken (fun _ => faceSat_cons_tail) hu1)
    have hEq1 : TyEqOk S (φ :: Φ) Γ (C.tsubst1 (t.dsubst1 r)) (C.tsubst1 b) := by
      intro k ρ v1 v2 σ1 σ2 hρ hrel
      rw [Ty.tsubst1_eval, Ty.tsubst1_eval]
      exact (hCφ (v1 := v1) (v2 := v2) (σ1 := TSub.snoc σ1 _) (σ2 := TSub.snoc σ2 _) hρ
        ⟨hrel, hcap hρ hrel⟩).2
    intro k ρ v1 v2 σ1 σ2 hρ hrel
    exact tmEqOk_conv hΓφ (tmEqOk_conv hΓφ hrec hEq1)
      (tyEqOk_faceWeaken (fun _ => faceSat_cons_tail) (tyEqOk_sym hΓ (hM_eq_b r))) hρ hrel
  have hrhs_b : TmEqOk S Φ Γ
      (.com (C.dshift.tsubst1 (fhcomFill .bool r φ t b)) r r' φ
        (.boolRec C.dshift t u0.dshift u1.dshift) (.boolRec C b u0 u1))
      (.boolRec C b u0 u1)
      ((C.dshift.tsubst1 (fhcomFill .bool r φ t b)).dsubst1 r') :=
    tmEqOk_com_cap r' hΓ hMS htubeOk hbaseOk hcapRecOk
  rw [hM_at r'] at hrhs_b
  intro k ρ v1 v2 σ1 σ2 hρ hrel
  exact tmEqOk_trans hΓ hCfhOk hlhs_b (tmEqOk_sym hΓ hCfhOk hrhs_b) hρ hrel

private theorem tmEqOk_natRec_fhcom {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {C : Ty d (n + 1)} {z : Tm d n} {s : Tm d (n + 2)} {r r' : Dim d} {φ : Cof d}
    {t : Tm (d + 1) n} {b : Tm d n}
    (hΓ : CtxOk S Φ Γ) (hΓn : CtxOk S Φ (.snoc Γ .nat))
    (hCS : TyStructOk S Φ (.snoc Γ .nat) C)
    (hz : TermOk S Φ Γ z (C.tsubst1 .zero))
    (hs : TermOk S Φ (.snoc (.snoc Γ .nat) C) s (C.tsubst TSub.natStep))
    (ht : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift t .nat)
    (hb : TermOk S Φ Γ b .nat)
    (hcap : TmEqOk S (φ :: Φ) Γ (t.dsubst1 r) b .nat) :
    TmEqOk S Φ Γ (.natRec C z s (.fhcom .nat r r' φ t b))
      (.com (C.dshift.tsubst1 (fhcomFill .nat r φ t b)) r r' φ
        (.natRec C.dshift z.dshift s.dshift t) (.natRec C z s b))
      (C.tsubst1 (.fhcom .nat r r' φ t b)) := by
  have hNOk : TyOk S Φ Γ .nat := tyStructOk_sound hΓ (A := .nat) trivial
  have hCOk : TyOk S Φ (.snoc Γ .nat) C := tyStructOk_sound hΓn hCS
  have hfh_b : TmEqOk S Φ Γ (.fhcom .nat r r' φ t b) b .nat :=
    tmEqOk_fhcom_cap r' hΓ hNOk ht hb hcap
  have hCfhOk : TyOk S Φ Γ (C.tsubst1 (.fhcom .nat r r' φ t b)) :=
    tyStructOk_sound hΓ (tyStructOk_tsubst1 hCS (tmEqOk_refl_left hΓ hNOk hfh_b))
  have hlhs_b : TmEqOk S Φ Γ (.natRec C z s (.fhcom .nat r r' φ t b))
      (.natRec C z s b) (C.tsubst1 (.fhcom .nat r r' φ t b)) :=
    tmEqOk_natRec hΓ hCOk hz hs hfh_b
  have hfillOk : TermOk S Φ.dshift Γ.dshift (fhcomFill .nat r φ t b) .nat :=
    termOk_fhcomFill hΓ hNOk ht hb hcap
  have hCSd : TyStructOk S Φ.dshift (.snoc Γ.dshift .nat) C.dshift :=
    tyStructOk_dsubst DSub.shift (fun _ hρ => (faceSat_dshift_iff _ _).mp hρ) hCS
  have hMS : TyStructOk S Φ.dshift Γ.dshift (C.dshift.tsubst1 (fhcomFill .nat r φ t b)) :=
    tyStructOk_tsubst1 hCSd hfillOk
  have hM_at : ∀ s0 : Dim d, (C.dshift.tsubst1 (fhcomFill .nat r φ t b)).dsubst1 s0 =
      C.tsubst1 (.fhcom .nat r s0 φ t b) := fun s0 => by
    rw [Ty.dsubst1, Ty.tsubst1_dsubst, ← Ty.dsubst1, Ty.dsubst1_dshift, ← Tm.dsubst1, fhcomFill_dsubst1]
  have hM_eq_b : ∀ s0 : Dim d, TyEqOk S Φ Γ (C.tsubst1 (.fhcom .nat r s0 φ t b)) (C.tsubst1 b) := by
    intro s0 k ρ v1 v2 σ1 σ2 hρ hrel
    rw [Ty.tsubst1_eval, Ty.tsubst1_eval]
    exact (hCOk (v1 := v1) (v2 := v2) (σ1 := TSub.snoc σ1 _) (σ2 := TSub.snoc σ2 _) hρ
      ⟨hrel, tmEqOk_fhcom_cap s0 hΓ hNOk ht hb hcap hρ hrel⟩).2
  have hfill_eq_t : TmEqOk S (φ.dshift :: Φ.dshift) Γ.dshift (fhcomFill .nat r φ t b) t .nat :=
    tmEqOk_fhcomFill_eq_t hΓ hNOk ht hb hcap
  have hΓdOk : CtxOk S (φ.dshift :: Φ.dshift) Γ.dshift :=
    ctxOk_faceWeaken (fun _ => faceSat_cons_tail) (ctxOk_dshift hΓ)
  have hCOkd : TyOk S (φ.dshift :: Φ.dshift) (.snoc Γ.dshift .nat) C.dshift :=
    tyOk_faceWeaken (fun _ => faceSat_cons_tail)
      (tyOk_dsubst DSub.shift (fun _ hρ => (faceSat_dshift_iff _ _).mp hρ) hCOk)
  have hzd : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift z.dshift (C.dshift.tsubst1 .zero) := by
    have h : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift z.dshift (C.tsubst1 .zero).dshift :=
      tmEqOk_faceWeaken (fun _ => faceSat_cons_tail)
        (tmEqOk_dsubst DSub.shift (fun _ hρ => (faceSat_dshift_iff _ _).mp hρ) hz)
    rw [Ty.dshift, Ty.tsubst1_dsubst] at h
    intro k ρ v1 v2 σ1 σ2 hρ hrel; exact h hρ hrel
  have hsd : TermOk S (φ.dshift :: Φ.dshift) (.snoc (.snoc Γ.dshift .nat) C.dshift)
      s.dshift (C.dshift.tsubst TSub.natStep) := by
    have h : TermOk S (φ.dshift :: Φ.dshift) (.snoc (.snoc Γ.dshift .nat) C.dshift)
        s.dshift (C.tsubst TSub.natStep).dshift :=
      tmEqOk_faceWeaken (fun _ => faceSat_cons_tail)
        (tmEqOk_dsubst DSub.shift (fun _ hρ => (faceSat_dshift_iff _ _).mp hρ) hs)
    simp only [Ty.dshift] at h; rw [Ty.natStep_dsubst] at h
    intro k ρ v1 v2 σ1 σ2 hρ hrel; exact h hρ hrel
  have htubeOk : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift
      (.natRec C.dshift z.dshift s.dshift t)
      (C.dshift.tsubst1 (fhcomFill .nat r φ t b)) := by
    refine tmEqOk_conv hΓdOk (tmEqOk_natRec hΓdOk hCOkd hzd hsd ht) ?_
    intro k ρ v1 v2 σ1 σ2 hρ hrel
    rw [Ty.tsubst1_eval, Ty.tsubst1_eval]
    exact (hCOkd (v1 := v1) (v2 := v2) (σ1 := TSub.snoc σ1 _) (σ2 := TSub.snoc σ2 _) hρ
      ⟨hrel, tmEqOk_sym hΓdOk (tyOk_faceWeaken (fun _ => faceSat_cons_tail)
        (tyOk_dsubst DSub.shift (fun _ h => (faceSat_dshift_iff _ _).mp h) hNOk))
        hfill_eq_t hρ hrel⟩).2
  have hbaseOk : TermOk S Φ Γ (.natRec C z s b)
      ((C.dshift.tsubst1 (fhcomFill .nat r φ t b)).dsubst1 r) := by
    rw [hM_at r]
    intro k ρ v1 v2 σ1 σ2 hρ hrel
    exact tmEqOk_conv hΓ (tmEqOk_natRec hΓ hCOk hz hs hb) (tyEqOk_sym hΓ (hM_eq_b r)) hρ hrel
  have hcapRecOk : TmEqOk S (φ :: Φ) Γ
      ((Tm.natRec C.dshift z.dshift s.dshift t).dsubst1 r)
      (.natRec C z s b)
      ((C.dshift.tsubst1 (fhcomFill .nat r φ t b)).dsubst1 r) := by
    rw [hM_at r]
    simp only [Tm.dsubst1, Tm.dsubst, Ty.dsubst1_dshift, Tm.dsubst1_dshift]
    have hΓφ : CtxOk S (φ :: Φ) Γ := ctxOk_faceWeaken (fun _ => faceSat_cons_tail) hΓ
    have hCφ : TyOk S (φ :: Φ) (.snoc Γ .nat) C :=
      tyOk_faceWeaken (fun _ => faceSat_cons_tail) hCOk
    have hrec : TmEqOk S (φ :: Φ) Γ (.natRec C z s (t.dsubst1 r)) (.natRec C z s b)
        (C.tsubst1 (t.dsubst1 r)) :=
      tmEqOk_natRec hΓφ hCφ
        (tmEqOk_faceWeaken (fun _ => faceSat_cons_tail) hz)
        (tmEqOk_faceWeaken (fun _ => faceSat_cons_tail) hs) hcap
    have hEq1 : TyEqOk S (φ :: Φ) Γ (C.tsubst1 (t.dsubst1 r)) (C.tsubst1 b) := by
      intro k ρ v1 v2 σ1 σ2 hρ hrel
      rw [Ty.tsubst1_eval, Ty.tsubst1_eval]
      exact (hCφ (v1 := v1) (v2 := v2) (σ1 := TSub.snoc σ1 _) (σ2 := TSub.snoc σ2 _) hρ
        ⟨hrel, hcap hρ hrel⟩).2
    intro k ρ v1 v2 σ1 σ2 hρ hrel
    exact tmEqOk_conv hΓφ (tmEqOk_conv hΓφ hrec hEq1)
      (tyEqOk_faceWeaken (fun _ => faceSat_cons_tail) (tyEqOk_sym hΓ (hM_eq_b r))) hρ hrel
  have hrhs_b : TmEqOk S Φ Γ
      (.com (C.dshift.tsubst1 (fhcomFill .nat r φ t b)) r r' φ
        (.natRec C.dshift z.dshift s.dshift t) (.natRec C z s b))
      (.natRec C z s b)
      ((C.dshift.tsubst1 (fhcomFill .nat r φ t b)).dsubst1 r') :=
    tmEqOk_com_cap r' hΓ hMS htubeOk hbaseOk hcapRecOk
  rw [hM_at r'] at hrhs_b
  intro k ρ v1 v2 σ1 σ2 hρ hrel
  exact tmEqOk_trans hΓ hCfhOk hlhs_b (tmEqOk_sym hΓ hCfhOk hrhs_b) hρ hrel

private theorem tmEqOk_sumRec_fhcom {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A0 B0 : Ty d n} {C : Ty d (n + 1)} {u v : Tm d (n + 1)} {r r' : Dim d} {φ : Cof d}
    {t : Tm (d + 1) n} {b : Tm d n}
    (hΓ : CtxOk S Φ Γ) (hΓs : CtxOk S Φ (.snoc Γ (.sum A0 B0)))
    (hAS : TyStructOk S Φ Γ A0) (hBS : TyStructOk S Φ Γ B0)
    (hCS : TyStructOk S Φ (.snoc Γ (.sum A0 B0)) C)
    (hu : TermOk S Φ (.snoc Γ A0) u (C.tsubst TSub.inlSub))
    (hv : TermOk S Φ (.snoc Γ B0) v (C.tsubst TSub.inrSub))
    (ht : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift t (Ty.sum A0 B0).dshift)
    (hb : TermOk S Φ Γ b (.sum A0 B0))
    (hcap : TmEqOk S (φ :: Φ) Γ (t.dsubst1 r) b (.sum A0 B0)) :
    TmEqOk S Φ Γ (.sumRec C u v (.fhcom (.sum A0 B0) r r' φ t b))
      (.com (C.dshift.tsubst1 (fhcomFill (.sum A0 B0) r φ t b)) r r' φ
        (.sumRec C.dshift u.dshift v.dshift t) (.sumRec C u v b))
      (C.tsubst1 (.fhcom (.sum A0 B0) r r' φ t b)) := by
  have hAOk : TyOk S Φ Γ A0 := tyStructOk_sound hΓ hAS
  have hBOk : TyOk S Φ Γ B0 := tyStructOk_sound hΓ hBS
  have hSumOk : TyOk S Φ Γ (.sum A0 B0) := tyStructOk_sound hΓ (A := .sum A0 B0) ⟨hAS, hBS⟩
  have hCOk : TyOk S Φ (.snoc Γ (.sum A0 B0)) C := tyStructOk_sound hΓs hCS
  have hfh_b : TmEqOk S Φ Γ (.fhcom (.sum A0 B0) r r' φ t b) b (.sum A0 B0) :=
    tmEqOk_fhcom_cap r' hΓ hSumOk ht hb hcap
  have hCfhOk : TyOk S Φ Γ (C.tsubst1 (.fhcom (.sum A0 B0) r r' φ t b)) :=
    tyStructOk_sound hΓ (tyStructOk_tsubst1 hCS (tmEqOk_refl_left hΓ hSumOk hfh_b))
  have hlhs_b : TmEqOk S Φ Γ (.sumRec C u v (.fhcom (.sum A0 B0) r r' φ t b))
      (.sumRec C u v b) (C.tsubst1 (.fhcom (.sum A0 B0) r r' φ t b)) :=
    tmEqOk_sumRec hΓ hAOk hBOk hCOk hu hv hfh_b
  have hfillOk : TermOk S Φ.dshift Γ.dshift (fhcomFill (.sum A0 B0) r φ t b) (Ty.sum A0 B0).dshift :=
    termOk_fhcomFill hΓ hSumOk ht hb hcap
  have hCSd : TyStructOk S Φ.dshift (.snoc Γ.dshift (Ty.sum A0 B0).dshift) C.dshift :=
    tyStructOk_dsubst DSub.shift (fun _ hρ => (faceSat_dshift_iff _ _).mp hρ) hCS
  have hMS : TyStructOk S Φ.dshift Γ.dshift (C.dshift.tsubst1 (fhcomFill (.sum A0 B0) r φ t b)) :=
    tyStructOk_tsubst1 hCSd hfillOk
  have hM_at : ∀ s0 : Dim d, (C.dshift.tsubst1 (fhcomFill (.sum A0 B0) r φ t b)).dsubst1 s0 =
      C.tsubst1 (.fhcom (.sum A0 B0) r s0 φ t b) := fun s0 => by
    rw [Ty.dsubst1, Ty.tsubst1_dsubst, ← Ty.dsubst1, Ty.dsubst1_dshift, ← Tm.dsubst1, fhcomFill_dsubst1]
  have hM_eq_b : ∀ s0 : Dim d, TyEqOk S Φ Γ (C.tsubst1 (.fhcom (.sum A0 B0) r s0 φ t b)) (C.tsubst1 b) := by
    intro s0 k ρ v1 v2 σ1 σ2 hρ hrel
    rw [Ty.tsubst1_eval, Ty.tsubst1_eval]
    exact (hCOk (v1 := v1) (v2 := v2) (σ1 := TSub.snoc σ1 _) (σ2 := TSub.snoc σ2 _) hρ
      ⟨hrel, tmEqOk_fhcom_cap s0 hΓ hSumOk ht hb hcap hρ hrel⟩).2
  have hfill_eq_t : TmEqOk S (φ.dshift :: Φ.dshift) Γ.dshift
      (fhcomFill (.sum A0 B0) r φ t b) t (Ty.sum A0 B0).dshift :=
    tmEqOk_fhcomFill_eq_t hΓ hSumOk ht hb hcap
  have hΓdOk : CtxOk S (φ.dshift :: Φ.dshift) Γ.dshift :=
    ctxOk_faceWeaken (fun _ => faceSat_cons_tail) (ctxOk_dshift hΓ)
  have hAdOk : TyOk S (φ.dshift :: Φ.dshift) Γ.dshift A0.dshift :=
    tyOk_faceWeaken (fun _ => faceSat_cons_tail)
      (tyOk_dsubst DSub.shift (fun _ hρ => (faceSat_dshift_iff _ _).mp hρ) hAOk)
  have hBdOk : TyOk S (φ.dshift :: Φ.dshift) Γ.dshift B0.dshift :=
    tyOk_faceWeaken (fun _ => faceSat_cons_tail)
      (tyOk_dsubst DSub.shift (fun _ hρ => (faceSat_dshift_iff _ _).mp hρ) hBOk)
  have hCOkd : TyOk S (φ.dshift :: Φ.dshift) (.snoc Γ.dshift (.sum A0.dshift B0.dshift)) C.dshift :=
    tyOk_faceWeaken (fun _ => faceSat_cons_tail)
      (tyOk_dsubst DSub.shift (fun _ hρ => (faceSat_dshift_iff _ _).mp hρ) hCOk)
  have hud : TermOk S (φ.dshift :: Φ.dshift) (.snoc Γ.dshift A0.dshift) u.dshift
      (C.dshift.tsubst TSub.inlSub) := by
    have h : TermOk S (φ.dshift :: Φ.dshift) (.snoc Γ.dshift A0.dshift) u.dshift
        (C.tsubst TSub.inlSub).dshift :=
      tmEqOk_faceWeaken (fun _ => faceSat_cons_tail)
        (tmEqOk_dsubst DSub.shift (fun _ hρ => (faceSat_dshift_iff _ _).mp hρ) hu)
    simp only [Ty.dshift] at h; rw [Ty.inlSub_dsubst] at h
    intro k ρ v1 v2 σ1 σ2 hρ hrel; exact h hρ hrel
  have hvd : TermOk S (φ.dshift :: Φ.dshift) (.snoc Γ.dshift B0.dshift) v.dshift
      (C.dshift.tsubst TSub.inrSub) := by
    have h : TermOk S (φ.dshift :: Φ.dshift) (.snoc Γ.dshift B0.dshift) v.dshift
        (C.tsubst TSub.inrSub).dshift :=
      tmEqOk_faceWeaken (fun _ => faceSat_cons_tail)
        (tmEqOk_dsubst DSub.shift (fun _ hρ => (faceSat_dshift_iff _ _).mp hρ) hv)
    simp only [Ty.dshift] at h; rw [Ty.inrSub_dsubst] at h
    intro k ρ v1 v2 σ1 σ2 hρ hrel; exact h hρ hrel
  have htubeOk : TermOk S (φ.dshift :: Φ.dshift) Γ.dshift
      (.sumRec C.dshift u.dshift v.dshift t)
      (C.dshift.tsubst1 (fhcomFill (.sum A0 B0) r φ t b)) := by
    refine tmEqOk_conv hΓdOk (tmEqOk_sumRec hΓdOk hAdOk hBdOk hCOkd hud hvd ht) ?_
    intro k ρ v1 v2 σ1 σ2 hρ hrel
    rw [Ty.tsubst1_eval, Ty.tsubst1_eval]
    exact (hCOkd (v1 := v1) (v2 := v2) (σ1 := TSub.snoc σ1 _) (σ2 := TSub.snoc σ2 _) hρ
      ⟨hrel, tmEqOk_sym hΓdOk (tyOk_faceWeaken (fun _ => faceSat_cons_tail)
        (tyOk_dsubst DSub.shift (fun _ h => (faceSat_dshift_iff _ _).mp h) hSumOk))
        hfill_eq_t hρ hrel⟩).2
  have hbaseOk : TermOk S Φ Γ (.sumRec C u v b)
      ((C.dshift.tsubst1 (fhcomFill (.sum A0 B0) r φ t b)).dsubst1 r) := by
    rw [hM_at r]
    intro k ρ v1 v2 σ1 σ2 hρ hrel
    exact tmEqOk_conv hΓ (tmEqOk_sumRec hΓ hAOk hBOk hCOk hu hv hb) (tyEqOk_sym hΓ (hM_eq_b r)) hρ hrel
  have hcapRecOk : TmEqOk S (φ :: Φ) Γ
      ((Tm.sumRec C.dshift u.dshift v.dshift t).dsubst1 r)
      (.sumRec C u v b)
      ((C.dshift.tsubst1 (fhcomFill (.sum A0 B0) r φ t b)).dsubst1 r) := by
    rw [hM_at r]
    simp only [Tm.dsubst1, Tm.dsubst, Ty.dsubst1_dshift, Tm.dsubst1_dshift]
    have hΓφ : CtxOk S (φ :: Φ) Γ := ctxOk_faceWeaken (fun _ => faceSat_cons_tail) hΓ
    have hCφ : TyOk S (φ :: Φ) (.snoc Γ (.sum A0 B0)) C :=
      tyOk_faceWeaken (fun _ => faceSat_cons_tail) hCOk
    have hrec : TmEqOk S (φ :: Φ) Γ (.sumRec C u v (t.dsubst1 r)) (.sumRec C u v b)
        (C.tsubst1 (t.dsubst1 r)) :=
      tmEqOk_sumRec hΓφ
        (tyOk_faceWeaken (fun _ => faceSat_cons_tail) hAOk)
        (tyOk_faceWeaken (fun _ => faceSat_cons_tail) hBOk) hCφ
        (tmEqOk_faceWeaken (fun _ => faceSat_cons_tail) hu)
        (tmEqOk_faceWeaken (fun _ => faceSat_cons_tail) hv) hcap
    have hEq1 : TyEqOk S (φ :: Φ) Γ (C.tsubst1 (t.dsubst1 r)) (C.tsubst1 b) := by
      intro k ρ v1 v2 σ1 σ2 hρ hrel
      rw [Ty.tsubst1_eval, Ty.tsubst1_eval]
      exact (hCφ (v1 := v1) (v2 := v2) (σ1 := TSub.snoc σ1 _) (σ2 := TSub.snoc σ2 _) hρ
        ⟨hrel, hcap hρ hrel⟩).2
    intro k ρ v1 v2 σ1 σ2 hρ hrel
    exact tmEqOk_conv hΓφ (tmEqOk_conv hΓφ hrec hEq1)
      (tyEqOk_faceWeaken (fun _ => faceSat_cons_tail) (tyEqOk_sym hΓ (hM_eq_b r))) hρ hrel
  have hrhs_b : TmEqOk S Φ Γ
      (.com (C.dshift.tsubst1 (fhcomFill (.sum A0 B0) r φ t b)) r r' φ
        (.sumRec C.dshift u.dshift v.dshift t) (.sumRec C u v b))
      (.sumRec C u v b)
      ((C.dshift.tsubst1 (fhcomFill (.sum A0 B0) r φ t b)).dsubst1 r') :=
    tmEqOk_com_cap r' hΓ hMS htubeOk hbaseOk hcapRecOk
  rw [hM_at r'] at hrhs_b
  intro k ρ v1 v2 σ1 σ2 hρ hrel
  exact tmEqOk_trans hΓ hCfhOk hlhs_b (tmEqOk_sym hΓ hCfhOk hrhs_b) hρ hrel

private theorem tmEqOk_com_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A1 A2 : Ty (d + 1) n} {r1 r2 r1' r2' : Dim d} {φ1 φ2 : Cof d}
    {t1 t2 : Tm (d + 1) n} {b1 b2 : Tm d n}
    (hΓ : CtxOk S Φ Γ) (hΓd : CtxOk S Φ.dshift Γ.dshift)
    (hΓdφ1 : CtxOk S (φ1.dshift :: Φ.dshift) Γ.dshift)
    (hA1S : TyStructOk S Φ.dshift Γ.dshift A1)
    (hA2S : TyStructOk S Φ.dshift Γ.dshift A2)
    (hA1r1S : TyStructOk S Φ Γ (A1.dsubst1 r1))
    (hAA' : TyEqOk S Φ.dshift Γ.dshift A1 A2)
    (hr1 : CofEntails Φ (.ceq r1 r2)) (hφ : CofEq Φ φ1 φ2)
    (ht12 : TmEqOk S (φ1.dshift :: Φ.dshift) Γ.dshift t1 t2 A1)
    (hb12 : TmEqOk S Φ Γ b1 b2 (A1.dsubst1 r1))
    (hcap1 : TmEqOk S (φ1 :: Φ) Γ (t1.dsubst1 r1) b1 (A1.dsubst1 r1)) :
    TmEqOk S Φ Γ (.com A1 r1 r1' φ1 t1 b1) (.com A2 r2 r2' φ2 t2 b2) (A1.dsubst1 r1') := by
  have hA1r1Ok : TyOk S Φ Γ (A1.dsubst1 r1) := tyStructOk_sound hΓ hA1r1S
  have hA1dOk : TyOk S Φ.dshift Γ.dshift A1 := tyStructOk_sound hΓd hA1S
  have ht1Ok : TermOk S (φ1.dshift :: Φ.dshift) Γ.dshift t1 A1 :=
    tmEqOk_refl_left hΓdφ1 (tyOk_faceWeaken (fun _ => faceSat_cons_tail) hA1dOk) ht12
  have hb1Ok : TermOk S Φ Γ b1 (A1.dsubst1 r1) := tmEqOk_refl_left hΓ hA1r1Ok hb12
  have ht2Ok_1 : TermOk S (φ1.dshift :: Φ.dshift) Γ.dshift t2 A1 :=
    tmEqOk_refl_right hΓdφ1 (tyOk_faceWeaken (fun _ => faceSat_cons_tail) hA1dOk) ht12
  have ht2Ok : TermOk S (φ2.dshift :: Φ.dshift) Γ.dshift t2 A2 :=
    tmEqOk_faceWeaken (fun ρ hρ => (faceSat_cofEq_dshift_cons hφ ρ).mpr hρ)
      (tmEqOk_conv hΓdφ1 ht2Ok_1 (tyEqOk_faceWeaken (fun _ => faceSat_cons_tail) hAA'))
  have hA1r1_A2r2 : TyEqOk S Φ Γ (A1.dsubst1 r1) (A2.dsubst1 r2) := by
    intro k ρ v1 v2 σ1 σ2 hρ hrel
    have hr12 := cofEntails_models hr1 ρ hρ
    have hreq : r2.subst (DSub.comp v2 ρ) = r1.subst (DSub.comp v2 ρ) :=
      (cofSat_mono v2 ρ (.ceq r1 r2) hr12).symm
    have h1 := tyEqOk_dsubst1 hAA' r1 hρ hrel
    rw [Ty.dsubst1_eval, Ty.dsubst1_eval] at h1 ⊢
    rw [hreq]; exact h1
  have hb2Ok : TermOk S Φ Γ b2 (A2.dsubst1 r2) :=
    tmEqOk_conv hΓ (tmEqOk_refl_right hΓ hA1r1Ok hb12) hA1r1_A2r2
  have hcap2Ok : TmEqOk S (φ2 :: Φ) Γ (t2.dsubst1 r2) b2 (A2.dsubst1 r2) := by
    have hΓφ1 : CtxOk S (φ1 :: Φ) Γ := ctxOk_faceWeaken (fun _ => faceSat_cons_tail) hΓ
    have hA1r1φ1 : TyOk S (φ1 :: Φ) Γ (A1.dsubst1 r1) :=
      tyOk_faceWeaken (fun _ => faceSat_cons_tail) hA1r1Ok
    have ht12_r1 : TmEqOk S (φ1 :: Φ) Γ (t1.dsubst1 r1) (t2.dsubst1 r1) (A1.dsubst1 r1) :=
      tmEqOk_dsubst1 (Φ := φ1 :: Φ) (by
        refine tmEqOk_faceWeaken (fun ρ hρ => ?_) ht12
        have h1 := (faceSat_dshift_iff ρ (φ1 :: Φ)).mp hρ
        exact faceSat_cons ((cofSat_dsubst ρ DSub.shift φ1).mpr (h1 φ1 List.mem_cons_self))
          ((faceSat_dshift_iff ρ Φ).mpr (faceSat_cons_tail h1))) r1
    have ht2_r2_r1 : TmEqOk S (φ1 :: Φ) Γ (t2.dsubst1 r2) (t2.dsubst1 r1) (A1.dsubst1 r1) := by
      intro k ρ v1 v2 σ1 σ2 hρ hrel
      have hreq : r2.subst (DSub.comp v1 ρ) = r1.subst (DSub.comp v1 ρ) :=
        (cofSat_mono v1 ρ (.ceq r1 r2) (cofEntails_models hr1 ρ (faceSat_cons_tail hρ))).symm
      have h := tmEqOk_refl_right hΓφ1 hA1r1φ1 ht12_r1 hρ hrel
      rw [Tm.dsubst1_eval] at h ⊢
      rw [hreq]; exact h
    have hchain : TmEqOk S (φ1 :: Φ) Γ (t2.dsubst1 r2) b2 (A1.dsubst1 r1) :=
      tmEqOk_trans hΓφ1 hA1r1φ1 ht2_r2_r1
        (tmEqOk_trans hΓφ1 hA1r1φ1 (tmEqOk_sym hΓφ1 hA1r1φ1 ht12_r1)
          (tmEqOk_trans hΓφ1 hA1r1φ1 hcap1 (tmEqOk_faceWeaken (fun _ => faceSat_cons_tail) hb12)))
    intro k ρ v1 v2 σ1 σ2 hρ hrel
    exact tmEqOk_faceWeaken (fun ρ hρ => (faceSat_cofEq_cons hφ ρ).mpr hρ)
      (tmEqOk_conv hΓφ1 hchain (tyEqOk_faceWeaken (fun _ => faceSat_cons_tail) hA1r1_A2r2)) hρ hrel
  intro k ρ v1 v2 σ1 σ2 hρ hrel
  have hcom1 := valRel_com_point r1' hA1S ht1Ok hb1Ok hcap1 hρ v1 (hΓ.refl_left hρ hrel)
  have hcom2 := valRel_com_point r2' hA2S ht2Ok hb2Ok hcap2Ok hρ v2 (hΓ.refl_right hρ hrel)
  have hline1 := tyStructOk_line hA1S hρ v1 (hΓ.refl_left hρ hrel)
  have ⟨hA1r1'v, hA1r1'_r1⟩ := tyStructOk_line_valid hline1
    (r1'.subst (DSub.comp v1 ρ)) (r1.subst (DSub.comp v1 ρ))
  rw [← Ty.dsubst1_eval] at hA1r1'v
  rw [← Ty.dsubst1_eval, ← Ty.dsubst1_eval] at hA1r1'_r1
  have hline2 := tyStructOk_line hA2S hρ v2 (hΓ.refl_right hρ hrel)
  have ⟨_, hA2r2'_r2⟩ := tyStructOk_line_valid hline2
    (r2'.subst (DSub.comp v2 ρ)) (r2.subst (DSub.comp v2 ρ))
  rw [← Ty.dsubst1_eval, ← Ty.dsubst1_eval] at hA2r2'_r2
  have hA1r1_A2r2_pt := hA1r1_A2r2 hρ hrel
  have hcom2_in1 : ValRel S (((A1.dsubst1 r1').dsubst (DSub.comp v1 ρ)).tsubst σ1)
      (((Tm.com A2 r2 r2' φ2 t2 b2).dsubst (DSub.comp v2 ρ)).tsubst σ2)
      ((b2.dsubst (DSub.comp v2 ρ)).tsubst σ2) :=
    (hA1r1'_r1 _ _).mpr ((hA1r1_A2r2_pt _ _).mpr ((hA2r2'_r2 _ _).mp hcom2))
  exact hA1r1'v.trans hcom1
    (hA1r1'v.trans ((hA1r1'_r1 _ _).mpr (hb12 hρ hrel)) (hA1r1'v.sym hcom2_in1))

private theorem tmEqOk_fhcom_cong {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A1 A2 : Ty d n} {r1 r2 r1' r2' : Dim d} {φ1 φ2 : Cof d}
    {t1 t2 : Tm (d + 1) n} {b1 b2 : Tm d n}
    (hΓ : CtxOk S Φ Γ) (hΓdφ1 : CtxOk S (φ1.dshift :: Φ.dshift) Γ.dshift)
    (hA1Ok : TyOk S Φ Γ A1) (hA2Ok : TyOk S Φ Γ A2)
    (hAA' : TyEqOk S Φ Γ A1 A2)
    (hr1 : CofEntails Φ (.ceq r1 r2)) (hφ : CofEq Φ φ1 φ2)
    (ht12 : TmEqOk S (φ1.dshift :: Φ.dshift) Γ.dshift t1 t2 A1.dshift)
    (hb12 : TmEqOk S Φ Γ b1 b2 A1)
    (hcap1 : TmEqOk S (φ1 :: Φ) Γ (t1.dsubst1 r1) b1 A1) :
    TmEqOk S Φ Γ (.fhcom A1 r1 r1' φ1 t1 b1) (.fhcom A2 r2 r2' φ2 t2 b2) A1 := by
  have hA1dOk : TyOk S (φ1.dshift :: Φ.dshift) Γ.dshift A1.dshift :=
    tyOk_faceWeaken (fun _ => faceSat_cons_tail)
      (tyOk_dsubst DSub.shift (fun _ hρ => (faceSat_dshift_iff _ _).mp hρ) hA1Ok)
  have ht1Ok : TermOk S (φ1.dshift :: Φ.dshift) Γ.dshift t1 A1.dshift :=
    tmEqOk_refl_left hΓdφ1 hA1dOk ht12
  have hb1Ok : TermOk S Φ Γ b1 A1 := tmEqOk_refl_left hΓ hA1Ok hb12
  have ht2Ok_1 : TermOk S (φ1.dshift :: Φ.dshift) Γ.dshift t2 A1.dshift :=
    tmEqOk_refl_right hΓdφ1 hA1dOk ht12
  have hAA'd : TyEqOk S (φ1.dshift :: Φ.dshift) Γ.dshift A1.dshift A2.dshift := by
    intro k ρ v1 v2 σ1 σ2 hρ hrel
    have hρ' := (faceSat_dshift_iff ρ Φ).mp (faceSat_cons_tail hρ)
    rw [ctxRel_dsubst_iff, ← DSub.comp_assoc, ← DSub.comp_assoc] at hrel
    rw [Ty.dshift, Ty.dsubst_comp, Ty.dsubst_comp, ← DSub.comp_assoc, ← DSub.comp_assoc]
    exact hAA' hρ' hrel
  have ht2Ok : TermOk S (φ2.dshift :: Φ.dshift) Γ.dshift t2 A2.dshift :=
    tmEqOk_faceWeaken (fun ρ hρ => (faceSat_cofEq_dshift_cons hφ ρ).mpr hρ)
      (tmEqOk_conv hΓdφ1 ht2Ok_1 hAA'd)
  have hb2Ok : TermOk S Φ Γ b2 A2 :=
    tmEqOk_conv hΓ (tmEqOk_refl_right hΓ hA1Ok hb12) hAA'
  have hcap2Ok : TmEqOk S (φ2 :: Φ) Γ (t2.dsubst1 r2) b2 A2 := by
    have hΓφ1 : CtxOk S (φ1 :: Φ) Γ := ctxOk_faceWeaken (fun _ => faceSat_cons_tail) hΓ
    have hA1φ1 : TyOk S (φ1 :: Φ) Γ A1 := tyOk_faceWeaken (fun _ => faceSat_cons_tail) hA1Ok
    have ht12_r1 : TmEqOk S (φ1 :: Φ) Γ (t1.dsubst1 r1) (t2.dsubst1 r1) A1 := by
      have h : TmEqOk S (φ1 :: Φ) Γ (t1.dsubst1 r1) (t2.dsubst1 r1) (A1.dshift.dsubst1 r1) :=
        tmEqOk_dsubst1 (Φ := φ1 :: Φ) (by
          refine tmEqOk_faceWeaken (fun ρ hρ => ?_) ht12
          have h1 := (faceSat_dshift_iff ρ (φ1 :: Φ)).mp hρ
          exact faceSat_cons ((cofSat_dsubst ρ DSub.shift φ1).mpr (h1 φ1 List.mem_cons_self))
            ((faceSat_dshift_iff ρ Φ).mpr (faceSat_cons_tail h1))) r1
      rw [Ty.dsubst1_dshift] at h
      intro k ρ v1 v2 σ1 σ2 hρ hrel; exact h hρ hrel
    have ht2_r2_r1 : TmEqOk S (φ1 :: Φ) Γ (t2.dsubst1 r2) (t2.dsubst1 r1) A1 := by
      intro k ρ v1 v2 σ1 σ2 hρ hrel
      have hreq : r2.subst (DSub.comp v1 ρ) = r1.subst (DSub.comp v1 ρ) :=
        (cofSat_mono v1 ρ (.ceq r1 r2) (cofEntails_models hr1 ρ (faceSat_cons_tail hρ))).symm
      have h := tmEqOk_refl_right hΓφ1 hA1φ1 ht12_r1 hρ hrel
      rw [Tm.dsubst1_eval] at h ⊢
      rw [hreq]; exact h
    have hchain : TmEqOk S (φ1 :: Φ) Γ (t2.dsubst1 r2) b2 A1 :=
      tmEqOk_trans hΓφ1 hA1φ1 ht2_r2_r1
        (tmEqOk_trans hΓφ1 hA1φ1 (tmEqOk_sym hΓφ1 hA1φ1 ht12_r1)
          (tmEqOk_trans hΓφ1 hA1φ1 hcap1 (tmEqOk_faceWeaken (fun _ => faceSat_cons_tail) hb12)))
    intro k ρ v1 v2 σ1 σ2 hρ hrel
    exact tmEqOk_faceWeaken (fun ρ hρ => (faceSat_cofEq_cons hφ ρ).mpr hρ)
      (tmEqOk_conv hΓφ1 hchain (tyEqOk_faceWeaken (fun _ => faceSat_cons_tail) hAA')) hρ hrel
  intro k ρ v1 v2 σ1 σ2 hρ hrel
  have hf1 := valRel_fhcom_point r1' hA1Ok ht1Ok hb1Ok hcap1 hρ v1 (hΓ.refl_left hρ hrel)
  have hf2 := valRel_fhcom_point r2' hA2Ok ht2Ok hb2Ok hcap2Ok hρ v2 (hΓ.refl_right hρ hrel)
  have ⟨hA1v, _⟩ := hA1Ok hρ hrel
  have hAA'pt := hAA' hρ hrel
  exact hA1v.trans hf1 (hA1v.trans (hb12 hρ hrel) (hA1v.sym ((hAA'pt _ _).mpr hf2)))

/-! ## 3. Mutual Structural Soundness (`interp_sound`) -/

set_option maxHeartbeats 800000 in
mutual
  theorem interp_ctxWf {S_top S : Sig} (hPre : SigPrefix S S_top) (hSig : SigOk S_top S)
      {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (h : CtxWfF2 S Φ Γ) :
      CtxOk S_top Φ Γ ∧ CtxTyOk S_top Φ Γ := by
    match h with
    | .nil => exact ⟨ctxOk_nil, ctxTyOk_nil⟩
    | .snoc hΓ hA =>
        have ⟨hΓOk, hΓTy⟩ := interp_ctxWf hPre hSig hΓ
        have ⟨_, _, hAS⟩ := interp_tyWf hPre hSig hA
        exact ⟨ctxOk_snoc hΓOk (tyStructOk_sound hΓOk hAS), ctxTyOk_snoc hΓTy hAS⟩

  theorem interp_tyWf {S_top S : Sig} (hPre : SigPrefix S S_top) (hSig : SigOk S_top S)
      {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} (h : TyWfF2 S Φ Γ A) :
      CtxOk S_top Φ Γ ∧ CtxTyOk S_top Φ Γ ∧ TyStructOk S_top Φ Γ A := by
    match h with
    | .empty hΓ | .unit hΓ | .bool hΓ | .nat hΓ =>
        have ⟨hΓOk, hΓTy⟩ := interp_ctxWf hPre hSig hΓ
        exact ⟨hΓOk, hΓTy, trivial⟩
    | .sum hA hB =>
        have ⟨hΓOk, hΓTy, hAS⟩ := interp_tyWf hPre hSig hA
        have ⟨_, _, hBS⟩ := interp_tyWf hPre hSig hB
        exact ⟨hΓOk, hΓTy, hAS, hBS⟩
    | .pi hA hB =>
        have ⟨hΓOk, hΓTy, hAS⟩ := interp_tyWf hPre hSig hA
        have ⟨_, _, hBS⟩ := interp_tyWf hPre hSig hB
        exact ⟨hΓOk, hΓTy, hAS, hBS⟩
    | .sigma hA hB =>
        have ⟨hΓOk, hΓTy, hAS⟩ := interp_tyWf hPre hSig hA
        have ⟨_, _, hBS⟩ := interp_tyWf hPre hSig hB
        exact ⟨hΓOk, hΓTy, hAS, hBS⟩
    | .pathP hA ha0 ha1 =>
        have ⟨_, _, hAS⟩ := interp_tyWf hPre hSig hA
        have ⟨hΓOk, hΓTy, _, ha0Ok⟩ := interp_hasType hPre hSig ha0
        have ⟨_, _, _, ha1Ok⟩ := interp_hasType hPre hSig ha1
        exact ⟨hΓOk, hΓTy, hAS, ha0Ok, ha1Ok⟩
    | .u hf3 _ _ | .el hf3 _ | .glue hf3 _ _ _ => nomatch hf3

  theorem interp_hasType {S_top S : Sig} (hPre : SigPrefix S S_top) (hSig : SigOk S_top S)
      {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n} (h : HasTypeF2 S Φ Γ t A) :
      CtxOk S_top Φ Γ ∧ CtxTyOk S_top Φ Γ ∧ TyStructOk S_top Φ Γ A ∧ TermOk S_top Φ Γ t A := by
    match h with
    | .var hΓ x =>
        have ⟨hΓOk, hΓTy⟩ := interp_ctxWf hPre hSig hΓ
        exact ⟨hΓOk, hΓTy, hΓTy x, fun hρ hrel => hΓOk.lookup hρ hrel x⟩
    | @HasTypeFrag.const false _ _ _ _ _ c decl hΓ hlu =>
        have ⟨hΓOk, hΓTy⟩ := interp_ctxWf hPre hSig hΓ
        have ⟨hAS, body, hkind, hbody⟩ := hSig c decl hlu
        have hAOk : TyOk S_top [] .nil decl.ty := tyStructOk_sound ctxOk_nil hAS
        have hstep : Step S_top (.const c) body := by
          have hlu' := hPre c decl hlu
          cases decl with | mk dty dkind =>
          dsimp only at hkind
          rcases hkind with hk | hk
          · rw [hk] at hlu'; exact .const_def hlu'
          · rw [hk] at hlu'; exact .const_opaque hlu'
        have hdelta : TmEqOk S_top Φ Γ (.const c) body.closedShift decl.ty.closedShift :=
          tmEqOk_const_step (Φ := Φ) (Γ := Γ) hstep hAOk hbody
        have hAS' := tyStructOk_closedShift (Φ := Φ) (Γ := Γ) hAS
        exact ⟨hΓOk, hΓTy, hAS', tmEqOk_refl_left hΓOk (tyStructOk_sound hΓOk hAS') hdelta⟩
    | .emptyRec hC ht =>
        have ⟨_, _, hCS⟩ := interp_tyWf hPre hSig hC
        have ⟨hΓOk, hΓTy, _, htOk⟩ := interp_hasType hPre hSig ht
        exact ⟨hΓOk, hΓTy, tyStructOk_tsubst1 hCS htOk, tmEqOk_emptyRec htOk⟩
    | .tt hΓ =>
        have ⟨hΓOk, hΓTy⟩ := interp_ctxWf hPre hSig hΓ
        exact ⟨hΓOk, hΓTy, trivial, fun _ _ => (valRel_unit _ _).mpr ⟨.refl, .refl⟩⟩
    | .true hΓ =>
        have ⟨hΓOk, hΓTy⟩ := interp_ctxWf hPre hSig hΓ
        exact ⟨hΓOk, hΓTy, trivial, fun _ _ => (valRel_bool _ _).mpr (Or.inl ⟨.refl, .refl⟩)⟩
    | .false hΓ =>
        have ⟨hΓOk, hΓTy⟩ := interp_ctxWf hPre hSig hΓ
        exact ⟨hΓOk, hΓTy, trivial, fun _ _ => (valRel_bool _ _).mpr (Or.inr ⟨.refl, .refl⟩)⟩
    | .boolRec hC ht hu0 hu1 =>
        have ⟨hΓbOk, _, hCS⟩ := interp_tyWf hPre hSig hC
        have ⟨hΓOk, hΓTy, _, htOk⟩ := interp_hasType hPre hSig ht
        have ⟨_, _, _, hu0Ok⟩ := interp_hasType hPre hSig hu0
        have ⟨_, _, _, hu1Ok⟩ := interp_hasType hPre hSig hu1
        exact ⟨hΓOk, hΓTy, tyStructOk_tsubst1 hCS htOk,
          tmEqOk_boolRec hΓOk (tyStructOk_sound hΓbOk hCS) htOk hu0Ok hu1Ok⟩
    | .zero hΓ =>
        have ⟨hΓOk, hΓTy⟩ := interp_ctxWf hPre hSig hΓ
        exact ⟨hΓOk, hΓTy, trivial, fun _ _ => (valRel_nat _ _).mpr (.zero .refl .refl)⟩
    | .succ ht =>
        have ⟨hΓOk, hΓTy, _, htOk⟩ := interp_hasType hPre hSig ht
        exact ⟨hΓOk, hΓTy, trivial,
          fun hρ hrel => (valRel_nat _ _).mpr (.succ .refl .refl ((valRel_nat _ _).mp (htOk hρ hrel)))⟩
    | .natRec hC hz hs ht =>
        have ⟨hΓnOk, _, hCS⟩ := interp_tyWf hPre hSig hC
        have ⟨hΓOk, hΓTy, _, hzOk⟩ := interp_hasType hPre hSig hz
        have ⟨_, _, _, hsOk⟩ := interp_hasType hPre hSig hs
        have ⟨_, _, _, htOk⟩ := interp_hasType hPre hSig ht
        exact ⟨hΓOk, hΓTy, tyStructOk_tsubst1 hCS htOk,
          tmEqOk_natRec hΓOk (tyStructOk_sound hΓnOk hCS) hzOk hsOk htOk⟩
    | .inl hA hB ht =>
        have ⟨hΓOk, hΓTy, hAS⟩ := interp_tyWf hPre hSig hA
        have ⟨_, _, hBS⟩ := interp_tyWf hPre hSig hB
        have ⟨_, _, _, htOk⟩ := interp_hasType hPre hSig ht
        exact ⟨hΓOk, hΓTy, ⟨hAS, hBS⟩,
          fun hρ hrel => (valRel_sum _ _ _ _).mpr (Or.inl ⟨_, _, .refl, .refl, htOk hρ hrel⟩)⟩
    | .inr hA hB hu =>
        have ⟨hΓOk, hΓTy, hAS⟩ := interp_tyWf hPre hSig hA
        have ⟨_, _, hBS⟩ := interp_tyWf hPre hSig hB
        have ⟨_, _, _, huOk⟩ := interp_hasType hPre hSig hu
        exact ⟨hΓOk, hΓTy, ⟨hAS, hBS⟩,
          fun hρ hrel => (valRel_sum _ _ _ _).mpr (Or.inr ⟨_, _, .refl, .refl, huOk hρ hrel⟩)⟩
    | .sumRec hA hB hC hu hv ht =>
        have ⟨hΓOk, hΓTy, hAS⟩ := interp_tyWf hPre hSig hA
        have ⟨_, _, hBS⟩ := interp_tyWf hPre hSig hB
        have ⟨hΓsOk, _, hCS⟩ := interp_tyWf hPre hSig hC
        have ⟨_, _, _, huOk⟩ := interp_hasType hPre hSig hu
        have ⟨_, _, _, hvOk⟩ := interp_hasType hPre hSig hv
        have ⟨_, _, _, htOk⟩ := interp_hasType hPre hSig ht
        exact ⟨hΓOk, hΓTy, tyStructOk_tsubst1 hCS htOk,
          tmEqOk_sumRec hΓOk (tyStructOk_sound hΓOk hAS) (tyStructOk_sound hΓOk hBS)
            (tyStructOk_sound hΓsOk hCS) huOk hvOk htOk⟩
    | .lam hA ht =>
        have ⟨hΓOk, hΓTy, hAS⟩ := interp_tyWf hPre hSig hA
        have ⟨hΓAOk, _, hBS, htOk⟩ := interp_hasType hPre hSig ht
        exact ⟨hΓOk, hΓTy, ⟨hAS, hBS⟩,
          tmEqOk_lam (tyStructOk_sound hΓAOk hBS) htOk⟩
    | .app hf hu =>
        have ⟨hΓOk, hΓTy, hPiS, hfOk⟩ := interp_hasType hPre hSig hf
        have ⟨_, _, _, huOk⟩ := interp_hasType hPre hSig hu
        let ⟨_, hBS⟩ := hPiS
        exact ⟨hΓOk, hΓTy, tyStructOk_tsubst1 hBS huOk, tmEqOk_app hfOk huOk⟩
    | .pair hA hB ht hu =>
        have ⟨hΓOk, hΓTy, hAS⟩ := interp_tyWf hPre hSig hA
        have ⟨hΓAOk, _, hBS⟩ := interp_tyWf hPre hSig hB
        have ⟨_, _, _, htOk⟩ := interp_hasType hPre hSig ht
        have ⟨_, _, _, huOk⟩ := interp_hasType hPre hSig hu
        exact ⟨hΓOk, hΓTy, ⟨hAS, hBS⟩,
          tmEqOk_pair hΓOk (tyStructOk_sound hΓOk hAS) (tyStructOk_sound hΓAOk hBS) htOk huOk⟩
    | .fst hp =>
        have ⟨hΓOk, hΓTy, hSigS, hpOk⟩ := interp_hasType hPre hSig hp
        let ⟨hAS, _⟩ := hSigS
        exact ⟨hΓOk, hΓTy, hAS, fun hρ hrel => ((valRel_sigma _ _ _ _).mp (hpOk hρ hrel)).1⟩
    | @HasTypeFrag.snd false _ _ _ _ _ A B p hp =>
        have ⟨hΓOk, hΓTy, hSigS, hpOk⟩ := interp_hasType hPre hSig hp
        let ⟨_, hBS⟩ := hSigS
        have hfstOk : TermOk S_top _ _ (.fst p) A :=
          fun hρ hrel => ((valRel_sigma _ _ _ _).mp (hpOk hρ hrel)).1
        refine ⟨hΓOk, hΓTy, tyStructOk_tsubst1 hBS hfstOk, fun hρ hrel => ?_⟩
        rw [Ty.tsubst1_eval, ← Ty.tsubst_lift_tsubst1]
        exact ((valRel_sigma _ _ _ _).mp (hpOk hρ hrel)).2
    | .plam hA ht h0 h1 =>
        have ⟨hΓdOk, _, hAS⟩ := interp_tyWf hPre hSig hA
        have ⟨_, _, _, htOk⟩ := interp_hasType hPre hSig ht
        have ⟨hΓOk, hΓTy, hA0S, h0Ok⟩ := interp_tmEq hPre hSig h0
        have ⟨_, _, hA1S, h1Ok⟩ := interp_tmEq hPre hSig h1
        exact ⟨hΓOk, hΓTy,
          ⟨hAS, tmEqOk_refl_right hΓOk (tyStructOk_sound hΓOk hA0S) h0Ok,
                tmEqOk_refl_right hΓOk (tyStructOk_sound hΓOk hA1S) h1Ok⟩,
          tmEqOk_plam hΓOk (tyStructOk_sound hΓdOk hAS) htOk h0Ok h1Ok⟩
    | .papp hp r =>
        have ⟨hΓOk, hΓTy, hPS, hpOk⟩ := interp_hasType hPre hSig hp
        let ⟨hAS, _, _⟩ := hPS
        exact ⟨hΓOk, hΓTy, tyStructOk_dsubst1 hAS r,
          tmEqOk_papp_gen r r hΓOk (tyStructOk_sound (ctxOk_dshift hΓOk) hAS) hpOk⟩
    | .abort hbot hA =>
        have ⟨hΓOk, hΓTy, hAS⟩ := interp_tyWf hPre hSig hA
        exact ⟨hΓOk, hΓTy, hAS, fun hρ _ => False.elim (by cases cofEntails_models hbot _ hρ)⟩
    | .split hcov hA ht hu hov =>
        have ⟨hΓOk, hΓTy, hAS⟩ := interp_tyWf hPre hSig hA
        have ⟨_, _, _, htOk⟩ := interp_hasType hPre hSig ht
        have ⟨_, _, _, huOk⟩ := interp_hasType hPre hSig hu
        have ⟨_, _, _, hovOk⟩ := interp_tmEq hPre hSig hov
        exact ⟨hΓOk, hΓTy, hAS,
          tmEqOk_split_cong hcov hΓOk (tyStructOk_sound hΓOk hAS)
            ⟨.head _ _, .head _ _⟩ ⟨.head _ _, .head _ _⟩ htOk huOk hovOk⟩
    | @HasTypeFrag.com false _ _ _ _ _ _ _ r' _ _ _ hA ht hb hcap =>
        have ⟨_, _, hAS⟩ := interp_tyWf hPre hSig hA
        have ⟨_, _, _, htOk⟩ := interp_hasType hPre hSig ht
        have ⟨hΓOk, hΓTy, _, hbOk⟩ := interp_hasType hPre hSig hb
        have ⟨_, _, _, hcapOk⟩ := interp_tmEq hPre hSig hcap
        have hAr'S := tyStructOk_dsubst1 hAS r'
        exact ⟨hΓOk, hΓTy, hAr'S,
          tmEqOk_refl_left hΓOk (tyStructOk_sound hΓOk hAr'S)
            (tmEqOk_com_cap r' hΓOk hAS htOk hbOk hcapOk)⟩
    | @HasTypeFrag.fhcom false _ _ _ _ _ _ _ r' _ _ _ _ hA ht hb hcap =>
        have ⟨hΓOk, hΓTy, hAS⟩ := interp_tyWf hPre hSig hA
        have ⟨_, _, _, htOk⟩ := interp_hasType hPre hSig ht
        have ⟨_, _, _, hbOk⟩ := interp_hasType hPre hSig hb
        have ⟨_, _, _, hcapOk⟩ := interp_tmEq hPre hSig hcap
        have hAOk : TyOk S_top _ _ _ := tyStructOk_sound hΓOk hAS
        exact ⟨hΓOk, hΓTy, hAS,
          tmEqOk_refl_left hΓOk hAOk (tmEqOk_fhcom_cap r' hΓOk hAOk htOk hbOk hcapOk)⟩
    | .ann hA ht =>
        have ⟨hΓOk, hΓTy, hAS⟩ := interp_tyWf hPre hSig hA
        have ⟨_, _, _, htOk⟩ := interp_hasType hPre hSig ht
        have hAOk : TyOk S_top _ _ _ := tyStructOk_sound hΓOk hAS
        refine ⟨hΓOk, hΓTy, hAS, fun hρ hrel => ?_⟩
        have ⟨hAv, _⟩ := hAOk hρ hrel
        exact (hAv.exp (Steps.single (.ann _ _)) (Steps.single (.ann _ _))).mpr (htOk hρ hrel)
    | .cEmpty hf3 _ _ | .cUnit hf3 _ _ | .cBool hf3 _ _ | .cNat hf3 _ _
    | .cU hf3 _ _ | .cSum hf3 _ _ | .cPi hf3 _ _ | .cSigma hf3 _ _
    | .cPathP hf3 _ _ _ | .cGlue hf3 _ _ _ | .lift hf3 _
    | .glueTm hf3 _ _ _ _ _ _ | .unglue hf3 _ _ _ _ => nomatch hf3
    | .conv ht hAB =>
        have ⟨hΓOk, hΓTy, _, htOk⟩ := interp_hasType hPre hSig ht
        have ⟨_, _, _, hBS, hEqOk⟩ := interp_tyEq hPre hSig hAB
        exact ⟨hΓOk, hΓTy, hBS, tmEqOk_conv hΓOk htOk hEqOk⟩

  theorem interp_tyEq {S_top S : Sig} (hPre : SigPrefix S S_top) (hSig : SigOk S_top S)
      {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n} (h : TyEqF2 S Φ Γ A B) :
      CtxOk S_top Φ Γ ∧ CtxTyOk S_top Φ Γ ∧
      TyStructOk S_top Φ Γ A ∧ TyStructOk S_top Φ Γ B ∧ TyEqOk S_top Φ Γ A B := by
    match h with
    | .refl hA =>
        have ⟨hΓOk, hΓTy, hAS⟩ := interp_tyWf hPre hSig hA
        exact ⟨hΓOk, hΓTy, hAS, hAS, tyEqOk_refl (tyStructOk_sound hΓOk hAS)⟩
    | .sym hAB =>
        have ⟨hΓOk, hΓTy, hAS, hBS, hEq⟩ := interp_tyEq hPre hSig hAB
        exact ⟨hΓOk, hΓTy, hBS, hAS, tyEqOk_sym hΓOk hEq⟩
    | .trans hAB hBC =>
        have ⟨hΓOk, hΓTy, hAS, _, hEq1⟩ := interp_tyEq hPre hSig hAB
        have ⟨_, _, _, hCS, hEq2⟩ := interp_tyEq hPre hSig hBC
        exact ⟨hΓOk, hΓTy, hAS, hCS, tyEqOk_trans hΓOk hEq1 hEq2⟩
    | .absurd hbot hA hB =>
        have ⟨hΓOk, hΓTy, hAS⟩ := interp_tyWf hPre hSig hA
        have ⟨_, _, hBS⟩ := interp_tyWf hPre hSig hB
        exact ⟨hΓOk, hΓTy, hAS, hBS, fun hρ _ => False.elim (by cases cofEntails_models hbot _ hρ)⟩
    | .split hcov hA hB h1 h2 =>
        have ⟨hΓOk, hΓTy, hAS⟩ := interp_tyWf hPre hSig hA
        have ⟨_, _, hBS⟩ := interp_tyWf hPre hSig hB
        have ⟨_, _, _, _, hEq1⟩ := interp_tyEq hPre hSig h1
        have ⟨_, _, _, _, hEq2⟩ := interp_tyEq hPre hSig h2
        refine ⟨hΓOk, hΓTy, hAS, hBS, fun hρ hrel => ?_⟩
        rcases cofEntails_models hcov _ hρ with hφ | hψ
        · exact hEq1 (faceSat_cons hφ hρ) hrel
        · exact hEq2 (faceSat_cons hψ hρ) hrel
    | .sum hA hB =>
        have ⟨hΓOk, hΓTy, hAS, hAS', hAe⟩ := interp_tyEq hPre hSig hA
        have ⟨_, _, hBS, hBS', hBe⟩ := interp_tyEq hPre hSig hB
        exact ⟨hΓOk, hΓTy, ⟨hAS, hBS⟩, ⟨hAS', hBS'⟩, tyEqOk_sum hAe hBe⟩
    | .pi hA hAA' hBB' =>
        have ⟨hΓOk, hΓTy, hAS⟩ := interp_tyWf hPre hSig hA
        have ⟨_, _, _, hAS', hAe⟩ := interp_tyEq hPre hSig hAA'
        have ⟨hΓAOk, _, hBS, hBS', hBe⟩ := interp_tyEq hPre hSig hBB'
        have hCtxEq : CtxEqRel S_top _ (.snoc Γ _) (.snoc Γ _) :=
          fun hρ => ctxRel_snoc_eq hΓOk hAe hρ
        exact ⟨hΓOk, hΓTy, ⟨hAS, hBS⟩, ⟨hAS', tyStructOk_ctxEq hΓAOk hCtxEq hBS'⟩,
          tyEqOk_pi (tyStructOk_sound hΓOk hAS) hAe hBe⟩
    | .sigma hA hAA' hBB' =>
        have ⟨hΓOk, hΓTy, hAS⟩ := interp_tyWf hPre hSig hA
        have ⟨_, _, _, hAS', hAe⟩ := interp_tyEq hPre hSig hAA'
        have ⟨hΓAOk, _, hBS, hBS', hBe⟩ := interp_tyEq hPre hSig hBB'
        have hCtxEq : CtxEqRel S_top _ (.snoc Γ _) (.snoc Γ _) :=
          fun hρ => ctxRel_snoc_eq hΓOk hAe hρ
        exact ⟨hΓOk, hΓTy, ⟨hAS, hBS⟩, ⟨hAS', tyStructOk_ctxEq hΓAOk hCtxEq hBS'⟩,
          tyEqOk_sigma (tyStructOk_sound hΓOk hAS) hAe hBe⟩
    | .pathP hA ha0 ha1 =>
        have ⟨hΓdOk, _, hAS, hAS', hAe⟩ := interp_tyEq hPre hSig hA
        have ⟨hΓOk, hΓTy, hA0S, ha0Ok⟩ := interp_tmEq hPre hSig ha0
        have ⟨_, _, hA1S, ha1Ok⟩ := interp_tmEq hPre hSig ha1
        have hA0Ok : TyOk S_top _ _ _ := tyStructOk_sound hΓOk hA0S
        have hA1Ok : TyOk S_top _ _ _ := tyStructOk_sound hΓOk hA1S
        exact ⟨hΓOk, hΓTy,
          ⟨hAS, tmEqOk_refl_left hΓOk hA0Ok ha0Ok, tmEqOk_refl_left hΓOk hA1Ok ha1Ok⟩,
          ⟨hAS',
            tmEqOk_conv hΓOk (tmEqOk_refl_right hΓOk hA0Ok ha0Ok) (tyEqOk_dsubst1 hAe .zero),
            tmEqOk_conv hΓOk (tmEqOk_refl_right hΓOk hA1Ok ha1Ok) (tyEqOk_dsubst1 hAe .one)⟩,
          tyEqOk_pathP hΓOk (tyStructOk_sound hΓdOk hAS) hAe ha0Ok ha1Ok⟩
    | .el_cong hf3 _ | .el_cEmpty hf3 _ _ | .el_cUnit hf3 _ _ | .el_cBool hf3 _ _
    | .el_cNat hf3 _ _ | .el_cU hf3 _ _ | .el_cSum hf3 _ _ | .el_cPi hf3 _ _
    | .el_cSigma hf3 _ _ | .el_cPathP hf3 _ _ _ | .el_cGlue hf3 _ _ _ | .el_lift hf3 _
    | .glue_face hf3 _ _ _ _ | .glue_cong hf3 _ _ _ _
    | .sum_inj_l hf3 _ | .sum_inj_r hf3 _ | .pi_inj_dom hf3 _ | .pi_inj_cod hf3 _ _
    | .sigma_inj_dom hf3 _ | .sigma_inj_cod hf3 _ _ | .pathP_inj_ty hf3 _ _
    | .u_pred_inj hf3 _ | .u_succ_cong hf3 _ => nomatch hf3

  theorem interp_tmEq {S_top S : Sig} (hPre : SigPrefix S S_top) (hSig : SigOk S_top S)
      {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t u : Tm d n} {A : Ty d n} (h : TmEqF2 S Φ Γ t u A) :
      CtxOk S_top Φ Γ ∧ CtxTyOk S_top Φ Γ ∧ TyStructOk S_top Φ Γ A ∧ TmEqOk S_top Φ Γ t u A := by
    match h with
    | .refl ht => exact interp_hasType hPre hSig ht
    | .sym htu =>
        have ⟨hΓOk, hΓTy, hAS, hEq⟩ := interp_tmEq hPre hSig htu
        exact ⟨hΓOk, hΓTy, hAS, tmEqOk_sym hΓOk (tyStructOk_sound hΓOk hAS) hEq⟩
    | .trans htu huw =>
        have ⟨hΓOk, hΓTy, hAS, h1⟩ := interp_tmEq hPre hSig htu
        have ⟨_, _, _, h2⟩ := interp_tmEq hPre hSig huw
        exact ⟨hΓOk, hΓTy, hAS, tmEqOk_trans hΓOk (tyStructOk_sound hΓOk hAS) h1 h2⟩
    | .conv htu hAB =>
        have ⟨hΓOk, hΓTy, _, h1⟩ := interp_tmEq hPre hSig htu
        have ⟨_, _, _, hBS, hEq⟩ := interp_tyEq hPre hSig hAB
        exact ⟨hΓOk, hΓTy, hBS, tmEqOk_conv hΓOk h1 hEq⟩
    | .absurd hbot ht _ =>
        have ⟨hΓOk, hΓTy, hAS, _⟩ := interp_hasType hPre hSig ht
        exact ⟨hΓOk, hΓTy, hAS, fun hρ _ => False.elim (by cases cofEntails_models hbot _ hρ)⟩
    | .split hcov ht _ h1 h2 =>
        have ⟨hΓOk, hΓTy, hAS, _⟩ := interp_hasType hPre hSig ht
        have ⟨_, _, _, hEq1⟩ := interp_tmEq hPre hSig h1
        have ⟨_, _, _, hEq2⟩ := interp_tmEq hPre hSig h2
        refine ⟨hΓOk, hΓTy, hAS, fun hρ hrel => ?_⟩
        rcases cofEntails_models hcov _ hρ with hφ | hψ
        · exact hEq1 (faceSat_cons hφ hρ) hrel
        · exact hEq2 (faceSat_cons hψ hρ) hrel
    | @TmEqFrag.const_delta false _ _ _ _ _ c0 A0 body0 hΓ hlu =>
        have ⟨hΓOk, hΓTy⟩ := interp_ctxWf hPre hSig hΓ
        have ⟨hAS, body', hkind, hbody'⟩ := hSig c0 ⟨A0, .defDecl body0⟩ hlu
        have hbeq : body' = body0 := by
          rcases hkind with hk | hk
          · injection hk with h; exact h.symm
          · cases hk
        subst hbeq
        have hstep : Step S_top (.const c0) body' := .const_def (hPre _ _ hlu)
        exact ⟨hΓOk, hΓTy, tyStructOk_closedShift hAS,
          tmEqOk_const_step hstep (tyStructOk_sound ctxOk_nil hAS) hbody'⟩
    | .ann_beta hA ht =>
        have ⟨hΓOk, hΓTy, hAS⟩ := interp_tyWf hPre hSig hA
        have ⟨_, _, _, htOk⟩ := interp_hasType hPre hSig ht
        have hAOk : TyOk S_top _ _ _ := tyStructOk_sound hΓOk hAS
        refine ⟨hΓOk, hΓTy, hAS, fun hρ hrel => ?_⟩
        have ⟨hAv, _⟩ := hAOk hρ hrel
        exact (hAv.exp (Steps.single (.ann _ _)) .refl).mpr (htOk hρ hrel)
    | .unit_eta ht hu =>
        have ⟨hΓOk, hΓTy, _, htOk⟩ := interp_hasType hPre hSig ht
        have ⟨_, _, _, huOk⟩ := interp_hasType hPre hSig hu
        refine ⟨hΓOk, hΓTy, trivial, fun hρ hrel => ?_⟩
        exact (valRel_unit _ _).mpr
          ⟨((valRel_unit _ _).mp (htOk hρ (hΓOk.refl_left hρ hrel))).1,
           ((valRel_unit _ _).mp (huOk hρ (hΓOk.refl_right hρ hrel))).2⟩
    | .boolRec_true hC hu0 _ =>
        have ⟨_, _, _⟩ := interp_tyWf hPre hSig hC
        have ⟨hΓOk, hΓTy, hCT, hu0Ok⟩ := interp_hasType hPre hSig hu0
        have hCOk : TyOk S_top _ _ _ := tyStructOk_sound hΓOk hCT
        refine ⟨hΓOk, hΓTy, hCT, fun hρ hrel => ?_⟩
        have ⟨hCv, _⟩ := hCOk hρ hrel
        exact (hCv.exp (Steps.single (.boolRec_true _ _ _)) .refl).mpr (hu0Ok hρ hrel)
    | .boolRec_false hC _ hu1 =>
        have ⟨_, _, _⟩ := interp_tyWf hPre hSig hC
        have ⟨hΓOk, hΓTy, hCF, hu1Ok⟩ := interp_hasType hPre hSig hu1
        have hCOk : TyOk S_top _ _ _ := tyStructOk_sound hΓOk hCF
        refine ⟨hΓOk, hΓTy, hCF, fun hρ hrel => ?_⟩
        have ⟨hCv, _⟩ := hCOk hρ hrel
        exact (hCv.exp (Steps.single (.boolRec_false _ _ _)) .refl).mpr (hu1Ok hρ hrel)
    | .natRec_zero hC hz _ =>
        have ⟨_, _, _⟩ := interp_tyWf hPre hSig hC
        have ⟨hΓOk, hΓTy, hCZ, hzOk⟩ := interp_hasType hPre hSig hz
        have hCOk : TyOk S_top _ _ _ := tyStructOk_sound hΓOk hCZ
        refine ⟨hΓOk, hΓTy, hCZ, fun hρ hrel => ?_⟩
        have ⟨hCv, _⟩ := hCOk hρ hrel
        exact (hCv.exp (Steps.single (.natRec_zero _ _ _)) .refl).mpr (hzOk hρ hrel)
    | @TmEqFrag.natRec_succ false _ _ _ _ _ C z s t0 hC hz hs ht =>
        have ⟨hΓnOk, _, hCS⟩ := interp_tyWf hPre hSig hC
        have ⟨hΓOk, hΓTy, _, hzOk⟩ := interp_hasType hPre hSig hz
        have ⟨_, _, _, hsOk⟩ := interp_hasType hPre hSig hs
        have ⟨_, _, _, htOk⟩ := interp_hasType hPre hSig ht
        have hCOk : TyOk S_top _ (.snoc Γ .nat) C := tyStructOk_sound hΓnOk hCS
        have hrecOk : TermOk S_top _ Γ (.natRec C z s t0) (C.tsubst1 t0) :=
          tmEqOk_natRec hΓOk hCOk hzOk hsOk htOk
        have hstOk : TermOk S_top _ Γ (.succ t0) .nat :=
          fun hρ hrel => (valRel_nat _ _).mpr (.succ .refl .refl ((valRel_nat _ _).mp (htOk hρ hrel)))
        have hCSucc := tyStructOk_tsubst1 hCS hstOk
        refine ⟨hΓOk, hΓTy, hCSucc, fun {k} {ρ} {v1} {v2} {σ1} {σ2} hρ hrel => ?_⟩
        have ⟨hCv, _⟩ := tyStructOk_sound hΓOk hCSucc hρ hrel
        have hrhs := hsOk (v1 := v1) (v2 := v2)
          (σ1 := TSub.snoc (TSub.snoc σ1 ((t0.dsubst (DSub.comp v1 ρ)).tsubst σ1))
            (((Tm.natRec C z s t0).dsubst (DSub.comp v1 ρ)).tsubst σ1))
          (σ2 := TSub.snoc (TSub.snoc σ2 ((t0.dsubst (DSub.comp v2 ρ)).tsubst σ2))
            (((Tm.natRec C z s t0).dsubst (DSub.comp v2 ρ)).tsubst σ2)) hρ
          ⟨⟨hrel, htOk hρ hrel⟩, by have hr := hrecOk hρ hrel; rw [Ty.tsubst1_eval] at hr; exact hr⟩
        rw [Ty.natStep_eval] at hrhs
        have hr2 : Tm.tsubst σ2 (Tm.dsubst (DSub.comp v2 ρ) (s.tsubst2 t0 (Tm.natRec C z s t0))) =
            Tm.tsubst (TSub.snoc (TSub.snoc σ2 ((t0.dsubst (DSub.comp v2 ρ)).tsubst σ2))
              (((Tm.natRec C z s t0).dsubst (DSub.comp v2 ρ)).tsubst σ2)) (Tm.dsubst (DSub.comp v2 ρ) s) := by
          rw [Tm.tsubst2_dsubst, Tm.tsubst2_tsubst, Tm.tsubst_lift2_tsubst2]
        rw [Ty.tsubst1_eval] at hCv ⊢
        rw [hr2]
        exact (hCv.exp (by
          have h1 : Step S_top (Tm.tsubst σ1 (Tm.dsubst (DSub.comp v1 ρ) (.natRec C z s (.succ t0))))
              (((s.dsubst (DSub.comp v1 ρ)).tsubst (TSub.lift2 σ1)).tsubst2
                ((t0.dsubst (DSub.comp v1 ρ)).tsubst σ1)
                (((Tm.natRec C z s t0).dsubst (DSub.comp v1 ρ)).tsubst σ1)) := .natRec_succ _ _ _ _
          rw [Tm.tsubst_lift2_tsubst2] at h1
          exact Steps.single h1) .refl).mpr hrhs
    | @TmEqFrag.sumRec_inl false _ _ _ _ _ A0 B0 C u0 v0 a0 hA hB hC hu _ ha =>
        have ⟨hΓOk, hΓTy, _⟩ := interp_tyWf hPre hSig hA
        have ⟨_, _, _⟩ := interp_tyWf hPre hSig hB
        have ⟨_, _, hCS⟩ := interp_tyWf hPre hSig hC
        have ⟨_, _, _, huOk⟩ := interp_hasType hPre hSig hu
        have ⟨_, _, _, haOk⟩ := interp_hasType hPre hSig ha
        have hinlOk : TermOk S_top _ Γ (.inl a0) (.sum A0 B0) :=
          fun hρ hrel => (valRel_sum _ _ _ _).mpr (Or.inl ⟨_, _, .refl, .refl, haOk hρ hrel⟩)
        have hCInl := tyStructOk_tsubst1 hCS hinlOk
        refine ⟨hΓOk, hΓTy, hCInl, fun {k} {ρ} {v1} {v2} {σ1} {σ2} hρ hrel => ?_⟩
        have ⟨hCv, _⟩ := tyStructOk_sound hΓOk hCInl hρ hrel
        have hrhs := huOk (v1 := v1) (v2 := v2)
          (σ1 := TSub.snoc σ1 ((a0.dsubst (DSub.comp v1 ρ)).tsubst σ1))
          (σ2 := TSub.snoc σ2 ((a0.dsubst (DSub.comp v2 ρ)).tsubst σ2)) hρ ⟨hrel, haOk hρ hrel⟩
        rw [Ty.inlSub_eval, ← Tm.tsubst1_eval, ← Tm.tsubst1_eval] at hrhs
        rw [Ty.tsubst1_eval] at hCv ⊢
        exact (hCv.exp (by
          have h1 : Step S_top (Tm.tsubst σ1 (Tm.dsubst (DSub.comp v1 ρ) (.sumRec C u0 v0 (.inl a0))))
              (((u0.dsubst (DSub.comp v1 ρ)).tsubst (TSub.lift σ1)).tsubst1
                ((a0.dsubst (DSub.comp v1 ρ)).tsubst σ1)) := .sumRec_inl _ _ _ _
          rw [Tm.tsubst_lift_tsubst1, ← Tm.tsubst1_eval] at h1
          exact Steps.single h1) .refl).mpr hrhs
    | @TmEqFrag.sumRec_inr false _ _ _ _ _ A0 B0 C u0 v0 b0 hA hB hC _ hv hb =>
        have ⟨hΓOk, hΓTy, _⟩ := interp_tyWf hPre hSig hA
        have ⟨_, _, _⟩ := interp_tyWf hPre hSig hB
        have ⟨_, _, hCS⟩ := interp_tyWf hPre hSig hC
        have ⟨_, _, _, hvOk⟩ := interp_hasType hPre hSig hv
        have ⟨_, _, _, hbOk⟩ := interp_hasType hPre hSig hb
        have hinrOk : TermOk S_top _ Γ (.inr b0) (.sum A0 B0) :=
          fun hρ hrel => (valRel_sum _ _ _ _).mpr (Or.inr ⟨_, _, .refl, .refl, hbOk hρ hrel⟩)
        have hCInr := tyStructOk_tsubst1 hCS hinrOk
        refine ⟨hΓOk, hΓTy, hCInr, fun {k} {ρ} {v1} {v2} {σ1} {σ2} hρ hrel => ?_⟩
        have ⟨hCv, _⟩ := tyStructOk_sound hΓOk hCInr hρ hrel
        have hrhs := hvOk (v1 := v1) (v2 := v2)
          (σ1 := TSub.snoc σ1 ((b0.dsubst (DSub.comp v1 ρ)).tsubst σ1))
          (σ2 := TSub.snoc σ2 ((b0.dsubst (DSub.comp v2 ρ)).tsubst σ2)) hρ ⟨hrel, hbOk hρ hrel⟩
        rw [Ty.inrSub_eval, ← Tm.tsubst1_eval, ← Tm.tsubst1_eval] at hrhs
        rw [Ty.tsubst1_eval] at hCv ⊢
        exact (hCv.exp (by
          have h1 : Step S_top (Tm.tsubst σ1 (Tm.dsubst (DSub.comp v1 ρ) (.sumRec C u0 v0 (.inr b0))))
              (((v0.dsubst (DSub.comp v1 ρ)).tsubst (TSub.lift σ1)).tsubst1
                ((b0.dsubst (DSub.comp v1 ρ)).tsubst σ1)) := .sumRec_inr _ _ _ _
          rw [Tm.tsubst_lift_tsubst1, ← Tm.tsubst1_eval] at h1
          exact Steps.single h1) .refl).mpr hrhs
    | @TmEqFrag.pi_beta false _ _ _ _ _ A0 B0 t0 u0 hA ht hu =>
        have ⟨hΓOk, hΓTy, _⟩ := interp_tyWf hPre hSig hA
        have ⟨_, _, hBS, htOk⟩ := interp_hasType hPre hSig ht
        have ⟨_, _, _, huOk⟩ := interp_hasType hPre hSig hu
        have hBuS := tyStructOk_tsubst1 hBS huOk
        refine ⟨hΓOk, hΓTy, hBuS, fun {k} {ρ} {v1} {v2} {σ1} {σ2} hρ hrel => ?_⟩
        have ⟨hBv, _⟩ := tyStructOk_sound hΓOk hBuS hρ hrel
        have hrhs := htOk (v1 := v1) (v2 := v2)
          (σ1 := TSub.snoc σ1 ((u0.dsubst (DSub.comp v1 ρ)).tsubst σ1))
          (σ2 := TSub.snoc σ2 ((u0.dsubst (DSub.comp v2 ρ)).tsubst σ2)) hρ ⟨hrel, huOk hρ hrel⟩
        rw [← Tm.tsubst1_eval, ← Tm.tsubst1_eval, ← Ty.tsubst1_eval] at hrhs
        exact (hBv.exp (by
          have h1 : Step S_top (Tm.tsubst σ1 (Tm.dsubst (DSub.comp v1 ρ) (.app (.lam A0 t0) u0)))
              (((t0.dsubst (DSub.comp v1 ρ)).tsubst (TSub.lift σ1)).tsubst1
                ((u0.dsubst (DSub.comp v1 ρ)).tsubst σ1)) := .app_lam _ _ _
          rw [Tm.tsubst_lift_tsubst1, ← Tm.tsubst1_eval] at h1
          exact Steps.single h1) .refl).mpr hrhs
    | .pi_eta _ hf _ happ =>
        have ⟨hΓOk, hΓTy, hPiS, _⟩ := interp_hasType hPre hSig hf
        have ⟨_, _, _, happOk⟩ := interp_tmEq hPre hSig happ
        exact ⟨hΓOk, hΓTy, hPiS, tmEqOk_pi_eta happOk⟩
    | .sigma_fst_beta hA _ ht _ =>
        have ⟨hΓOk, hΓTy, hAS⟩ := interp_tyWf hPre hSig hA
        have ⟨_, _, _, htOk⟩ := interp_hasType hPre hSig ht
        refine ⟨hΓOk, hΓTy, hAS, fun hρ hrel => ?_⟩
        have ⟨hAv, _⟩ := tyStructOk_sound hΓOk hAS hρ hrel
        exact (hAv.exp (Steps.single (.fst_pair _ _)) .refl).mpr (htOk hρ hrel)
    | .sigma_snd_beta _ _ _ hu =>
        have ⟨hΓOk, hΓTy, hBtS, huOk⟩ := interp_hasType hPre hSig hu
        refine ⟨hΓOk, hΓTy, hBtS, fun hρ hrel => ?_⟩
        have ⟨hBv, _⟩ := tyStructOk_sound hΓOk hBtS hρ hrel
        exact (hBv.exp (Steps.single (.snd_pair _ _)) .refl).mpr (huOk hρ hrel)
    | .sigma_eta hp _ hfst hsnd =>
        have ⟨hΓOk, hΓTy, hSigS, _⟩ := interp_hasType hPre hSig hp
        have ⟨_, _, _, hfstOk⟩ := interp_tmEq hPre hSig hfst
        have ⟨_, _, _, hsndOk⟩ := interp_tmEq hPre hSig hsnd
        refine ⟨hΓOk, hΓTy, hSigS, fun hρ hrel => ?_⟩
        simp only [Ty.dsubst, Ty.tsubst, valRel_sigma]
        have hs := hsndOk hρ hrel
        rw [Ty.tsubst1_eval, ← Ty.tsubst_lift_tsubst1] at hs
        exact ⟨hfstOk hρ hrel, hs⟩
    | @TmEqFrag.papp_plam false _ _ _ _ _ A0 t0 _ _ r hA ht h0 _ =>
        have ⟨_, _, hAS⟩ := interp_tyWf hPre hSig hA
        have ⟨_, _, _, htOk⟩ := interp_hasType hPre hSig ht
        have ⟨hΓOk, hΓTy, _, _⟩ := interp_tmEq hPre hSig h0
        have hArS := tyStructOk_dsubst1 hAS r
        have htrOk : TermOk S_top _ Γ (t0.dsubst1 r) (A0.dsubst1 r) := tmEqOk_dsubst1 htOk r
        refine ⟨hΓOk, hΓTy, hArS, fun {k} {ρ} {v1} {v2} {σ1} {σ2} hρ hrel => ?_⟩
        have ⟨hAv, _⟩ := tyStructOk_sound hΓOk hArS hρ hrel
        have hs1 : Steps S_top (Tm.tsubst σ1 (Tm.dsubst (DSub.comp v1 ρ) (.papp (.plam t0) r)))
            (Tm.tsubst σ1 (Tm.dsubst (DSub.comp v1 ρ) (t0.dsubst1 r))) := by
          have hs : Step S_top (Tm.tsubst σ1 (Tm.dsubst (DSub.comp v1 ρ) (.papp (.plam t0) r)))
              ((Tm.tsubst (TSub.dshift σ1) (Tm.dsubst (DSub.lift (DSub.comp v1 ρ)) t0)).dsubst1
                (r.subst (DSub.comp v1 ρ))) := .papp_plam _ _
          rw [← Tm.dsubst1_eval] at hs
          exact Steps.single hs
        exact (hAv.exp hs1 .refl).mpr (htrOk hρ hrel)
    | .papp_zero hp =>
        have ⟨hΓOk, hΓTy, hPS, hpOk⟩ := interp_hasType hPre hSig hp
        let ⟨hAS, _, _⟩ := hPS
        refine ⟨hΓOk, hΓTy, tyStructOk_dsubst1 hAS .zero, fun hρ hrel => ?_⟩
        have hpr := hpOk hρ hrel
        simp only [Ty.dsubst, Ty.tsubst, valRel_pathP] at hpr
        have ha0Ok := hPS.2.1 hρ hrel
        have ⟨hA0v, _⟩ := tyStructOk_sound hΓOk (tyStructOk_dsubst1 hAS .zero) hρ hrel
        rw [Ty.dsubst1_eval] at hA0v ha0Ok ⊢
        exact hA0v.trans hpr.2.2.1 ha0Ok
    | .papp_one hp =>
        have ⟨hΓOk, hΓTy, hPS, hpOk⟩ := interp_hasType hPre hSig hp
        let ⟨hAS, _, _⟩ := hPS
        refine ⟨hΓOk, hΓTy, tyStructOk_dsubst1 hAS .one, fun hρ hrel => ?_⟩
        have hpr := hpOk hρ hrel
        simp only [Ty.dsubst, Ty.tsubst, valRel_pathP] at hpr
        have ha1Ok := hPS.2.2 hρ hrel
        have ⟨hA1v, _⟩ := tyStructOk_sound hΓOk (tyStructOk_dsubst1 hAS .one) hρ hrel
        rw [Ty.dsubst1_eval] at hA1v ha1Ok ⊢
        exact hA1v.trans hpr.2.2.2.1 ha1Ok
    | .pathP_eta hp _ happ =>
        have ⟨hΓOk, hΓTy, hPS, hpOk⟩ := interp_hasType hPre hSig hp
        have ⟨_, _, _, happOk⟩ := interp_tmEq hPre hSig happ
        exact ⟨hΓOk, hΓTy, hPS, tmEqOk_pathP_eta hΓOk hpOk happOk⟩
    | .split_l hφ hA ht _ _ =>
        have ⟨hΓOk, hΓTy, hAS⟩ := interp_tyWf hPre hSig hA
        have ⟨_, _, _, htOk⟩ := interp_hasType hPre hSig ht
        have hAOk : TyOk S_top _ _ _ := tyStructOk_sound hΓOk hAS
        refine ⟨hΓOk, hΓTy, hAS, fun {k} {ρ} {v1} {v2} {σ1} {σ2} hρ hrel => ?_⟩
        have ⟨hAv, _⟩ := hAOk hρ hrel
        have hφρ := cofEntails_models hφ ρ hρ
        have hφv1 : cofEval0 (Cof.dsubst (DSub.comp v1 ρ) _) = true :=
          (cofEval0_dsubst_iff _ _).mpr (cofSat_mono v1 ρ _ hφρ)
        exact (hAv.exp (Steps.single (.split_l _ _ _ _ hφv1)) .refl).mpr (htOk (faceSat_cons hφρ hρ) hrel)
    | .split_r hψ hA _ hu hov =>
        have ⟨hΓOk, hΓTy, hAS⟩ := interp_tyWf hPre hSig hA
        have ⟨_, _, _, huOk⟩ := interp_hasType hPre hSig hu
        have ⟨_, _, _, hovOk⟩ := interp_tmEq hPre hSig hov
        have hAOk : TyOk S_top _ _ _ := tyStructOk_sound hΓOk hAS
        refine ⟨hΓOk, hΓTy, hAS, fun {k} {ρ} {v1} {v2} {σ1} {σ2} hρ hrel => ?_⟩
        have ⟨hAv, _⟩ := hAOk hρ hrel
        have hψρ := cofEntails_models hψ ρ hρ
        have hψv1 : cofEval0 (Cof.dsubst (DSub.comp v1 ρ) _) = true :=
          (cofEval0_dsubst_iff _ _).mpr (cofSat_mono v1 ρ _ hψρ)
        have hu12 := huOk (faceSat_cons hψρ hρ) hrel
        cases h1 : cofEval0 (Cof.dsubst (DSub.comp v1 ρ) _) with
        | true =>
            have hov1 := hovOk (k := 0) (ρ := DSub.comp v1 ρ) (v1 := DSub.id) (v2 := DSub.id)
              (σ1 := σ1) (σ2 := σ1)
              (faceSat_cons ((cofEval0_dsubst_iff _ _).mp h1)
                (faceSat_cons (cofSat_mono v1 ρ _ hψρ) (faceSat_mono v1 hρ)))
              (by rw [DSub.id_comp]; exact hΓOk.refl_left hρ hrel)
            rw [DSub.id_comp] at hov1
            exact (hAv.exp (Steps.single (.split_l _ _ _ _ h1)) .refl).mpr (hAv.trans hov1 hu12)
        | false =>
            exact (hAv.exp (Steps.single (.split_r _ _ _ _ h1 hψv1)) .refl).mpr hu12
    | @TmEqFrag.com_refl false _ _ _ _ _ _ _ r' _ _ _ _ hA ht hb hcap =>
        have ⟨_, _, hAS⟩ := interp_tyWf hPre hSig hA
        have ⟨_, _, _, htOk⟩ := interp_hasType hPre hSig ht
        have ⟨hΓOk, hΓTy, _, hbOk⟩ := interp_hasType hPre hSig hb
        have ⟨_, _, _, hcapOk⟩ := interp_tmEq hPre hSig hcap
        exact ⟨hΓOk, hΓTy, tyStructOk_dsubst1 hAS r', tmEqOk_com_cap r' hΓOk hAS htOk hbOk hcapOk⟩
    | @TmEqFrag.com_face false _ _ _ _ _ _ _ r' _ _ _ hφ hA ht hb hcap =>
        have ⟨_, _, hAS⟩ := interp_tyWf hPre hSig hA
        have ⟨_, _, _, htOk⟩ := interp_hasType hPre hSig ht
        have ⟨hΓOk, hΓTy, _, hbOk⟩ := interp_hasType hPre hSig hb
        have ⟨_, _, _, hcapOk⟩ := interp_tmEq hPre hSig hcap
        exact ⟨hΓOk, hΓTy, tyStructOk_dsubst1 hAS r',
          tmEqOk_com_face hφ hΓOk hAS htOk hbOk hcapOk⟩
    | .com_fhcom _ hA ht hb hcap =>
        have ⟨hΓOk, hΓTy, hAS⟩ := interp_tyWf hPre hSig hA
        have ⟨_, _, _, htOk⟩ := interp_hasType hPre hSig ht
        have ⟨_, _, _, hbOk⟩ := interp_hasType hPre hSig hb
        have ⟨_, _, _, hcapOk⟩ := interp_tmEq hPre hSig hcap
        exact ⟨hΓOk, hΓTy, hAS, tmEqOk_com_fhcom hΓOk hAS htOk hbOk hcapOk⟩
    | @TmEqFrag.com_pi false _ _ _ _ _ A0 B0 _ r' _ _ _ hA hB ht hb hcap =>
        have ⟨_, _, hAS⟩ := interp_tyWf hPre hSig hA
        have ⟨_, _, hBS⟩ := interp_tyWf hPre hSig hB
        have ⟨_, _, _, htOk⟩ := interp_hasType hPre hSig ht
        have ⟨hΓOk, hΓTy, _, hbOk⟩ := interp_hasType hPre hSig hb
        have ⟨_, _, _, hcapOk⟩ := interp_tmEq hPre hSig hcap
        exact ⟨hΓOk, hΓTy, tyStructOk_dsubst1 (A := .pi A0 B0) ⟨hAS, hBS⟩ r',
          tmEqOk_com_pi hΓOk hAS hBS htOk hbOk hcapOk⟩
    | @TmEqFrag.com_sigma false _ _ _ _ _ A0 B0 _ r' _ _ _ hA hB ht hb hcap =>
        have ⟨_, _, hAS⟩ := interp_tyWf hPre hSig hA
        have ⟨_, _, hBS⟩ := interp_tyWf hPre hSig hB
        have ⟨_, _, _, htOk⟩ := interp_hasType hPre hSig ht
        have ⟨hΓOk, hΓTy, _, hbOk⟩ := interp_hasType hPre hSig hb
        have ⟨_, _, _, hcapOk⟩ := interp_tmEq hPre hSig hcap
        exact ⟨hΓOk, hΓTy, tyStructOk_dsubst1 (A := .sigma A0 B0) ⟨hAS, hBS⟩ r',
          tmEqOk_com_sigma hΓOk hAS hBS htOk hbOk hcapOk⟩
    | @TmEqFrag.com_pathP false _ _ _ _ _ A0 a0 a1 _ r' _ _ _ hA ha0 ha1 ht hb hcap =>
        have ⟨_, _, hAS⟩ := interp_tyWf hPre hSig hA
        have ⟨_, _, _, ha0Ok⟩ := interp_hasType hPre hSig ha0
        have ⟨_, _, _, ha1Ok⟩ := interp_hasType hPre hSig ha1
        have ⟨_, _, _, htOk⟩ := interp_hasType hPre hSig ht
        have ⟨hΓOk, hΓTy, _, hbOk⟩ := interp_hasType hPre hSig hb
        have ⟨_, _, _, hcapOk⟩ := interp_tmEq hPre hSig hcap
        exact ⟨hΓOk, hΓTy, tyStructOk_dsubst1 (A := .pathP A0 a0 a1) ⟨hAS, ha0Ok, ha1Ok⟩ r',
          tmEqOk_com_pathP hΓOk hAS ha0Ok ha1Ok htOk hbOk hcapOk⟩
    | @TmEqFrag.com_sum_inl false _ _ _ _ _ A0 B0 _ r' _ _ _ _ _ hA hB ht ht0 _ hb hb0 hbeq hcap hcap0 =>
        have ⟨_, _, hAS⟩ := interp_tyWf hPre hSig hA
        have ⟨_, _, hBS⟩ := interp_tyWf hPre hSig hB
        have ⟨_, _, _, htOk⟩ := interp_hasType hPre hSig ht
        have ⟨_, _, _, ht0Ok⟩ := interp_hasType hPre hSig ht0
        have ⟨hΓOk, hΓTy, _, hbOk⟩ := interp_hasType hPre hSig hb
        have ⟨_, _, _, hb0Ok⟩ := interp_hasType hPre hSig hb0
        have ⟨_, _, _, hbeqOk⟩ := interp_tmEq hPre hSig hbeq
        have ⟨_, _, _, hcapOk⟩ := interp_tmEq hPre hSig hcap
        have ⟨_, _, _, hcap0Ok⟩ := interp_tmEq hPre hSig hcap0
        exact ⟨hΓOk, hΓTy, tyStructOk_dsubst1 (A := .sum A0 B0) ⟨hAS, hBS⟩ r',
          tmEqOk_com_sum_inl hΓOk hAS hBS htOk ht0Ok hbOk hb0Ok hbeqOk hcapOk hcap0Ok⟩
    | @TmEqFrag.com_sum_inr false _ _ _ _ _ A0 B0 _ r' _ _ _ _ _ hA hB ht ht0 _ hb hb0 hbeq hcap hcap0 =>
        have ⟨_, _, hAS⟩ := interp_tyWf hPre hSig hA
        have ⟨_, _, hBS⟩ := interp_tyWf hPre hSig hB
        have ⟨_, _, _, htOk⟩ := interp_hasType hPre hSig ht
        have ⟨_, _, _, ht0Ok⟩ := interp_hasType hPre hSig ht0
        have ⟨hΓOk, hΓTy, _, hbOk⟩ := interp_hasType hPre hSig hb
        have ⟨_, _, _, hb0Ok⟩ := interp_hasType hPre hSig hb0
        have ⟨_, _, _, hbeqOk⟩ := interp_tmEq hPre hSig hbeq
        have ⟨_, _, _, hcapOk⟩ := interp_tmEq hPre hSig hcap
        have ⟨_, _, _, hcap0Ok⟩ := interp_tmEq hPre hSig hcap0
        exact ⟨hΓOk, hΓTy, tyStructOk_dsubst1 (A := .sum A0 B0) ⟨hAS, hBS⟩ r',
          tmEqOk_com_sum_inr hΓOk hAS hBS htOk ht0Ok hbOk hb0Ok hbeqOk hcapOk hcap0Ok⟩
    | @TmEqFrag.fhcom_refl false _ _ _ _ _ _ _ r' _ _ _ _ _ hA ht hb hcap =>
        have ⟨hΓOk, hΓTy, hAS⟩ := interp_tyWf hPre hSig hA
        have ⟨_, _, _, htOk⟩ := interp_hasType hPre hSig ht
        have ⟨_, _, _, hbOk⟩ := interp_hasType hPre hSig hb
        have ⟨_, _, _, hcapOk⟩ := interp_tmEq hPre hSig hcap
        exact ⟨hΓOk, hΓTy, hAS, tmEqOk_fhcom_cap r' hΓOk (tyStructOk_sound hΓOk hAS) htOk hbOk hcapOk⟩
    | .fhcom_face _ hφ hA ht hb hcap =>
        have ⟨hΓOk, hΓTy, hAS⟩ := interp_tyWf hPre hSig hA
        have ⟨_, _, _, htOk⟩ := interp_hasType hPre hSig ht
        have ⟨_, _, _, hbOk⟩ := interp_hasType hPre hSig hb
        have ⟨_, _, _, hcapOk⟩ := interp_tmEq hPre hSig hcap
        exact ⟨hΓOk, hΓTy, hAS,
          tmEqOk_fhcom_face hφ hΓOk (tyStructOk_sound hΓOk hAS) htOk hbOk hcapOk⟩
    | .fhcom_true ht hb hteq hbeq =>
        have ⟨_, _, _, htOk⟩ := interp_hasType hPre hSig ht
        have ⟨hΓOk, hΓTy, _, hbOk⟩ := interp_hasType hPre hSig hb
        have ⟨_, _, _, hteqOk⟩ := interp_tmEq hPre hSig hteq
        have ⟨_, _, _, hbeqOk⟩ := interp_tmEq hPre hSig hbeq
        exact ⟨hΓOk, hΓTy, trivial,
          tmEqOk_fhcom_const hΓOk (tyStructOk_sound hΓOk (A := .bool) trivial) htOk hbOk hteqOk hbeqOk⟩
    | .fhcom_false ht hb hteq hbeq =>
        have ⟨_, _, _, htOk⟩ := interp_hasType hPre hSig ht
        have ⟨hΓOk, hΓTy, _, hbOk⟩ := interp_hasType hPre hSig hb
        have ⟨_, _, _, hteqOk⟩ := interp_tmEq hPre hSig hteq
        have ⟨_, _, _, hbeqOk⟩ := interp_tmEq hPre hSig hbeq
        exact ⟨hΓOk, hΓTy, trivial,
          tmEqOk_fhcom_const hΓOk (tyStructOk_sound hΓOk (A := .bool) trivial) htOk hbOk hteqOk hbeqOk⟩
    | .fhcom_zero ht hb hteq hbeq =>
        have ⟨_, _, _, htOk⟩ := interp_hasType hPre hSig ht
        have ⟨hΓOk, hΓTy, _, hbOk⟩ := interp_hasType hPre hSig hb
        have ⟨_, _, _, hteqOk⟩ := interp_tmEq hPre hSig hteq
        have ⟨_, _, _, hbeqOk⟩ := interp_tmEq hPre hSig hbeq
        exact ⟨hΓOk, hΓTy, trivial,
          tmEqOk_fhcom_const hΓOk (tyStructOk_sound hΓOk (A := .nat) trivial) htOk hbOk hteqOk hbeqOk⟩
    | @TmEqFrag.fhcom_succ false _ _ _ _ _ r r' φ t t0 b b0 ht ht0 _ hb hb0 hbeq hcap hcap0 =>
        have ⟨_, _, _, htOk⟩ := interp_hasType hPre hSig ht
        have ⟨_, _, _, ht0Ok⟩ := interp_hasType hPre hSig ht0
        have ⟨hΓOk, hΓTy, _, hbOk⟩ := interp_hasType hPre hSig hb
        have ⟨_, _, _, hb0Ok⟩ := interp_hasType hPre hSig hb0
        have ⟨_, _, _, hbeqOk⟩ := interp_tmEq hPre hSig hbeq
        have ⟨_, _, _, hcapOk⟩ := interp_tmEq hPre hSig hcap
        have ⟨_, _, _, hcap0Ok⟩ := interp_tmEq hPre hSig hcap0
        have hNOk : TyOk S_top _ Γ .nat := tyStructOk_sound hΓOk (A := .nat) trivial
        have hf_b : TmEqOk S_top _ Γ (.fhcom .nat r r' φ t b) b .nat :=
          tmEqOk_fhcom_cap r' hΓOk hNOk htOk hbOk hcapOk
        have hf0_b0 : TmEqOk S_top _ Γ (.fhcom .nat r r' φ t0 b0) b0 .nat :=
          tmEqOk_fhcom_cap r' hΓOk hNOk ht0Ok hb0Ok hcap0Ok
        have hsucc_eq : TmEqOk S_top _ Γ (.succ (.fhcom .nat r r' φ t0 b0)) (.succ b0) .nat :=
          fun hρ hrel => (valRel_nat _ _).mpr (.succ .refl .refl ((valRel_nat _ _).mp (hf0_b0 hρ hrel)))
        exact ⟨hΓOk, hΓTy, trivial,
          tmEqOk_trans hΓOk hNOk hf_b
            (tmEqOk_trans hΓOk hNOk hbeqOk (tmEqOk_sym hΓOk hNOk hsucc_eq))⟩
    | .fhcom_inl hA hB ht ht0 _ hb hb0 hbeq hcap hcap0 =>
        have ⟨hΓOk, hΓTy, hAS⟩ := interp_tyWf hPre hSig hA
        have ⟨_, _, hBS⟩ := interp_tyWf hPre hSig hB
        have ⟨_, _, _, htOk⟩ := interp_hasType hPre hSig ht
        have ⟨_, _, _, ht0Ok⟩ := interp_hasType hPre hSig ht0
        have ⟨_, _, _, hbOk⟩ := interp_hasType hPre hSig hb
        have ⟨_, _, _, hb0Ok⟩ := interp_hasType hPre hSig hb0
        have ⟨_, _, _, hbeqOk⟩ := interp_tmEq hPre hSig hbeq
        have ⟨_, _, _, hcapOk⟩ := interp_tmEq hPre hSig hcap
        have ⟨_, _, _, hcap0Ok⟩ := interp_tmEq hPre hSig hcap0
        exact ⟨hΓOk, hΓTy, ⟨hAS, hBS⟩,
          tmEqOk_fhcom_inl hΓOk hAS hBS htOk ht0Ok hbOk hb0Ok hbeqOk hcapOk hcap0Ok⟩
    | .fhcom_inr hA hB ht ht0 _ hb hb0 hbeq hcap hcap0 =>
        have ⟨hΓOk, hΓTy, hAS⟩ := interp_tyWf hPre hSig hA
        have ⟨_, _, hBS⟩ := interp_tyWf hPre hSig hB
        have ⟨_, _, _, htOk⟩ := interp_hasType hPre hSig ht
        have ⟨_, _, _, ht0Ok⟩ := interp_hasType hPre hSig ht0
        have ⟨_, _, _, hbOk⟩ := interp_hasType hPre hSig hb
        have ⟨_, _, _, hb0Ok⟩ := interp_hasType hPre hSig hb0
        have ⟨_, _, _, hbeqOk⟩ := interp_tmEq hPre hSig hbeq
        have ⟨_, _, _, hcapOk⟩ := interp_tmEq hPre hSig hcap
        have ⟨_, _, _, hcap0Ok⟩ := interp_tmEq hPre hSig hcap0
        exact ⟨hΓOk, hΓTy, ⟨hAS, hBS⟩,
          tmEqOk_fhcom_inr hΓOk hAS hBS htOk ht0Ok hbOk hb0Ok hbeqOk hcapOk hcap0Ok⟩
    | @TmEqFrag.emptyRec_fhcom false _ _ _ _ _ _ r r' φ t b hC ht hb hcap =>
        have ⟨_, _, hCS⟩ := interp_tyWf hPre hSig hC
        have ⟨_, _, _, htOk⟩ := interp_hasType hPre hSig ht
        have ⟨hΓOk, hΓTy, _, hbOk⟩ := interp_hasType hPre hSig hb
        have ⟨_, _, _, hcapOk⟩ := interp_tmEq hPre hSig hcap
        have hEOk : TyOk S_top _ Γ .empty := tyStructOk_sound hΓOk (A := .empty) trivial
        have hfhOk : TermOk S_top _ Γ (.fhcom .empty r r' φ t b) .empty :=
          tmEqOk_refl_left hΓOk hEOk (tmEqOk_fhcom_cap r' hΓOk hEOk htOk hbOk hcapOk)
        refine ⟨hΓOk, hΓTy, tyStructOk_tsubst1 hCS hfhOk, fun hρ hrel => ?_⟩
        exact False.elim ((valRel_empty _ _).mp (hbOk hρ hrel))
    | @TmEqFrag.boolRec_fhcom false _ _ _ _ _ _ r r' φ t b _ _ hC ht hb hcap hu0 hu1 =>
        have ⟨hΓbOk, _, hCS⟩ := interp_tyWf hPre hSig hC
        have ⟨_, _, _, htOk⟩ := interp_hasType hPre hSig ht
        have ⟨hΓOk, hΓTy, _, hbOk⟩ := interp_hasType hPre hSig hb
        have ⟨_, _, _, hcapOk⟩ := interp_tmEq hPre hSig hcap
        have ⟨_, _, _, hu0Ok⟩ := interp_hasType hPre hSig hu0
        have ⟨_, _, _, hu1Ok⟩ := interp_hasType hPre hSig hu1
        have hBOk : TyOk S_top _ Γ .bool := tyStructOk_sound hΓOk (A := .bool) trivial
        have hfhOk : TermOk S_top _ Γ (.fhcom .bool r r' φ t b) .bool :=
          tmEqOk_refl_left hΓOk hBOk (tmEqOk_fhcom_cap r' hΓOk hBOk htOk hbOk hcapOk)
        exact ⟨hΓOk, hΓTy, tyStructOk_tsubst1 hCS hfhOk,
          tmEqOk_boolRec_fhcom hΓOk hΓbOk hCS htOk hbOk hcapOk hu0Ok hu1Ok⟩
    | @TmEqFrag.natRec_fhcom false _ _ _ _ _ _ _ _ r r' φ t b hC hz hs ht hb hcap =>
        have ⟨hΓnOk, _, hCS⟩ := interp_tyWf hPre hSig hC
        have ⟨hΓOk, hΓTy, _, hzOk⟩ := interp_hasType hPre hSig hz
        have ⟨_, _, _, hsOk⟩ := interp_hasType hPre hSig hs
        have ⟨_, _, _, htOk⟩ := interp_hasType hPre hSig ht
        have ⟨_, _, _, hbOk⟩ := interp_hasType hPre hSig hb
        have ⟨_, _, _, hcapOk⟩ := interp_tmEq hPre hSig hcap
        have hNOk : TyOk S_top _ Γ .nat := tyStructOk_sound hΓOk (A := .nat) trivial
        have hfhOk : TermOk S_top _ Γ (.fhcom .nat r r' φ t b) .nat :=
          tmEqOk_refl_left hΓOk hNOk (tmEqOk_fhcom_cap r' hΓOk hNOk htOk hbOk hcapOk)
        exact ⟨hΓOk, hΓTy, tyStructOk_tsubst1 hCS hfhOk,
          tmEqOk_natRec_fhcom hΓOk hΓnOk hCS hzOk hsOk htOk hbOk hcapOk⟩
    | @TmEqFrag.sumRec_fhcom false _ _ _ _ _ A0 B0 _ _ _ r r' φ t b hA hB hC hu hv ht hb hcap =>
        have ⟨hΓOk, hΓTy, hAS⟩ := interp_tyWf hPre hSig hA
        have ⟨_, _, hBS⟩ := interp_tyWf hPre hSig hB
        have ⟨hΓsOk, _, hCS⟩ := interp_tyWf hPre hSig hC
        have ⟨_, _, _, huOk⟩ := interp_hasType hPre hSig hu
        have ⟨_, _, _, hvOk⟩ := interp_hasType hPre hSig hv
        have ⟨_, _, _, htOk⟩ := interp_hasType hPre hSig ht
        have ⟨_, _, _, hbOk⟩ := interp_hasType hPre hSig hb
        have ⟨_, _, _, hcapOk⟩ := interp_tmEq hPre hSig hcap
        have hSumOk : TyOk S_top _ Γ (.sum A0 B0) := tyStructOk_sound hΓOk (A := .sum A0 B0) ⟨hAS, hBS⟩
        have hfhOk : TermOk S_top _ Γ (.fhcom (.sum A0 B0) r r' φ t b) (.sum A0 B0) :=
          tmEqOk_refl_left hΓOk hSumOk (tmEqOk_fhcom_cap r' hΓOk hSumOk htOk hbOk hcapOk)
        exact ⟨hΓOk, hΓTy, tyStructOk_tsubst1 hCS hfhOk,
          tmEqOk_sumRec_fhcom hΓOk hΓsOk hAS hBS hCS huOk hvOk htOk hbOk hcapOk⟩
    | .emptyRec_cong hC ht =>
        have ⟨_, _, hCS, _, _⟩ := interp_tyEq hPre hSig hC
        have ⟨hΓOk, hΓTy, _, htOk⟩ := interp_tmEq hPre hSig ht
        exact ⟨hΓOk, hΓTy,
          tyStructOk_tsubst1 hCS (tmEqOk_refl_left hΓOk (tyStructOk_sound hΓOk (A := .empty) trivial) htOk),
          tmEqOk_emptyRec htOk⟩
    | .boolRec_cong hC ht hu0 hu1 =>
        have ⟨hΓbOk, _, hCS, _, _⟩ := interp_tyEq hPre hSig hC
        have ⟨hΓOk, hΓTy, _, htOk⟩ := interp_tmEq hPre hSig ht
        have ⟨_, _, _, hu0Ok⟩ := interp_tmEq hPre hSig hu0
        have ⟨_, _, _, hu1Ok⟩ := interp_tmEq hPre hSig hu1
        exact ⟨hΓOk, hΓTy,
          tyStructOk_tsubst1 hCS (tmEqOk_refl_left hΓOk (tyStructOk_sound hΓOk (A := .bool) trivial) htOk),
          tmEqOk_boolRec hΓOk (tyStructOk_sound hΓbOk hCS) htOk hu0Ok hu1Ok⟩
    | .succ_cong ht =>
        have ⟨hΓOk, hΓTy, _, htOk⟩ := interp_tmEq hPre hSig ht
        exact ⟨hΓOk, hΓTy, trivial,
          fun hρ hrel => (valRel_nat _ _).mpr (.succ .refl .refl ((valRel_nat _ _).mp (htOk hρ hrel)))⟩
    | .natRec_cong hC _ hz hs ht =>
        have ⟨hΓnOk, _, hCS⟩ := interp_tyWf hPre hSig hC
        have ⟨hΓOk, hΓTy, _, hzOk⟩ := interp_tmEq hPre hSig hz
        have ⟨_, _, _, hsOk⟩ := interp_tmEq hPre hSig hs
        have ⟨_, _, _, htOk⟩ := interp_tmEq hPre hSig ht
        exact ⟨hΓOk, hΓTy,
          tyStructOk_tsubst1 hCS (tmEqOk_refl_left hΓOk (tyStructOk_sound hΓOk (A := .nat) trivial) htOk),
          tmEqOk_natRec hΓOk (tyStructOk_sound hΓnOk hCS) hzOk hsOk htOk⟩
    | .inl_cong hA hB ht =>
        have ⟨hΓOk, hΓTy, hAS⟩ := interp_tyWf hPre hSig hA
        have ⟨_, _, hBS⟩ := interp_tyWf hPre hSig hB
        have ⟨_, _, _, htOk⟩ := interp_tmEq hPre hSig ht
        exact ⟨hΓOk, hΓTy, ⟨hAS, hBS⟩,
          fun hρ hrel => (valRel_sum _ _ _ _).mpr (Or.inl ⟨_, _, .refl, .refl, htOk hρ hrel⟩)⟩
    | .inr_cong hA hB hu =>
        have ⟨hΓOk, hΓTy, hAS⟩ := interp_tyWf hPre hSig hA
        have ⟨_, _, hBS⟩ := interp_tyWf hPre hSig hB
        have ⟨_, _, _, huOk⟩ := interp_tmEq hPre hSig hu
        exact ⟨hΓOk, hΓTy, ⟨hAS, hBS⟩,
          fun hρ hrel => (valRel_sum _ _ _ _).mpr (Or.inr ⟨_, _, .refl, .refl, huOk hρ hrel⟩)⟩
    | .sumRec_cong hA hB hC hu hv ht =>
        have ⟨hΓOk, hΓTy, hAS⟩ := interp_tyWf hPre hSig hA
        have ⟨_, _, hBS⟩ := interp_tyWf hPre hSig hB
        have ⟨hΓsOk, _, hCS, _, _⟩ := interp_tyEq hPre hSig hC
        have ⟨_, _, _, huOk⟩ := interp_tmEq hPre hSig hu
        have ⟨_, _, _, hvOk⟩ := interp_tmEq hPre hSig hv
        have ⟨_, _, hSumS, htOk⟩ := interp_tmEq hPre hSig ht
        exact ⟨hΓOk, hΓTy,
          tyStructOk_tsubst1 hCS (tmEqOk_refl_left hΓOk (tyStructOk_sound hΓOk hSumS) htOk),
          tmEqOk_sumRec hΓOk (tyStructOk_sound hΓOk hAS) (tyStructOk_sound hΓOk hBS)
            (tyStructOk_sound hΓsOk hCS) huOk hvOk htOk⟩
    | .lam_cong hA _ ht =>
        have ⟨hΓOk, hΓTy, hAS⟩ := interp_tyWf hPre hSig hA
        have ⟨hΓAOk, _, hBS, htOk⟩ := interp_tmEq hPre hSig ht
        exact ⟨hΓOk, hΓTy, ⟨hAS, hBS⟩, tmEqOk_lam (tyStructOk_sound hΓAOk hBS) htOk⟩
    | .app_cong hf hu =>
        have ⟨hΓOk, hΓTy, hPiS, hfOk⟩ := interp_tmEq hPre hSig hf
        have ⟨_, _, hAS, huOk⟩ := interp_tmEq hPre hSig hu
        let ⟨_, hBS⟩ := hPiS
        exact ⟨hΓOk, hΓTy,
          tyStructOk_tsubst1 hBS (tmEqOk_refl_left hΓOk (tyStructOk_sound hΓOk hAS) huOk),
          tmEqOk_app hfOk huOk⟩
    | .pair_cong hA hB ht hu =>
        have ⟨hΓOk, hΓTy, hAS⟩ := interp_tyWf hPre hSig hA
        have ⟨hΓAOk, _, hBS⟩ := interp_tyWf hPre hSig hB
        have ⟨_, _, _, htOk⟩ := interp_tmEq hPre hSig ht
        have ⟨_, _, _, huOk⟩ := interp_tmEq hPre hSig hu
        exact ⟨hΓOk, hΓTy, ⟨hAS, hBS⟩,
          tmEqOk_pair hΓOk (tyStructOk_sound hΓOk hAS) (tyStructOk_sound hΓAOk hBS) htOk huOk⟩
    | .fst_cong hp =>
        have ⟨hΓOk, hΓTy, hSigS, hpOk⟩ := interp_tmEq hPre hSig hp
        let ⟨hAS, _⟩ := hSigS
        exact ⟨hΓOk, hΓTy, hAS, fun hρ hrel => ((valRel_sigma _ _ _ _).mp (hpOk hρ hrel)).1⟩
    | @TmEqFrag.snd_cong false _ _ _ _ _ A0 B0 p0 p0' hp =>
        have ⟨hΓOk, hΓTy, hSigS, hpOk⟩ := interp_tmEq hPre hSig hp
        let ⟨hAS, hBS⟩ := hSigS
        have hfstEq : TmEqOk S_top _ Γ (.fst p0) (.fst p0') A0 :=
          fun hρ hrel => ((valRel_sigma _ _ _ _).mp (hpOk hρ hrel)).1
        refine ⟨hΓOk, hΓTy,
          tyStructOk_tsubst1 hBS (tmEqOk_refl_left hΓOk (tyStructOk_sound hΓOk hAS) hfstEq),
          fun hρ hrel => ?_⟩
        rw [Ty.tsubst1_eval, ← Ty.tsubst_lift_tsubst1]
        exact ((valRel_sigma _ _ _ _).mp (hpOk hρ hrel)).2
    | .plam_cong hA ht h0 h1 =>
        have ⟨hΓdOk, _, hAS⟩ := interp_tyWf hPre hSig hA
        have ⟨_, _, _, htOk⟩ := interp_tmEq hPre hSig ht
        have ⟨hΓOk, hΓTy, hA0S, h0Ok⟩ := interp_tmEq hPre hSig h0
        have ⟨_, _, hA1S, h1Ok⟩ := interp_tmEq hPre hSig h1
        exact ⟨hΓOk, hΓTy,
          ⟨hAS, tmEqOk_refl_right hΓOk (tyStructOk_sound hΓOk hA0S) h0Ok,
                tmEqOk_refl_right hΓOk (tyStructOk_sound hΓOk hA1S) h1Ok⟩,
          tmEqOk_plam hΓOk (tyStructOk_sound hΓdOk hAS) htOk h0Ok h1Ok⟩
    | @TmEqFrag.papp_cong false _ _ _ _ _ _ _ _ _ _ r r' hp _ =>
        have ⟨hΓOk, hΓTy, hPS, hpOk⟩ := interp_tmEq hPre hSig hp
        let ⟨hAS, _, _⟩ := hPS
        exact ⟨hΓOk, hΓTy, tyStructOk_dsubst1 hAS r,
          tmEqOk_papp_gen r r' hΓOk (tyStructOk_sound (ctxOk_dshift hΓOk) hAS) hpOk⟩
    | .split_cong hcov hA hφ hψ ht hu hov =>
        have ⟨hΓOk, hΓTy, hAS⟩ := interp_tyWf hPre hSig hA
        have ⟨_, _, _, htOk⟩ := interp_tmEq hPre hSig ht
        have ⟨_, _, _, huOk⟩ := interp_tmEq hPre hSig hu
        have ⟨_, _, _, hovOk⟩ := interp_tmEq hPre hSig hov
        exact ⟨hΓOk, hΓTy, hAS,
          tmEqOk_split_cong hcov hΓOk (tyStructOk_sound hΓOk hAS) hφ hψ htOk huOk hovOk⟩
    | @TmEqFrag.com_cong false _ _ _ _ _ _ _ _ _ r1' _ _ _ _ _ _ _ hAA' hr1 _ hφ ht12 hb12 hcap1 =>
        have ⟨hΓdOk, _, hA1S, hA2S, hAA'Ok⟩ := interp_tyEq hPre hSig hAA'
        have ⟨hΓdφ1Ok, _, _, ht12Ok⟩ := interp_tmEq hPre hSig ht12
        have ⟨hΓOk, hΓTy, hA1r1S, hb12Ok⟩ := interp_tmEq hPre hSig hb12
        have ⟨_, _, _, hcap1Ok⟩ := interp_tmEq hPre hSig hcap1
        exact ⟨hΓOk, hΓTy, tyStructOk_dsubst1 hA1S r1',
          tmEqOk_com_cong hΓOk hΓdOk hΓdφ1Ok hA1S hA2S hA1r1S hAA'Ok hr1 hφ ht12Ok hb12Ok hcap1Ok⟩
    | .fhcom_cong _ _ hAA' hr1 _ hφ ht12 hb12 hcap1 =>
        have ⟨hΓOk, hΓTy, hA1S, hA2S, hAA'Ok⟩ := interp_tyEq hPre hSig hAA'
        have ⟨hΓdφ1Ok, _, _, ht12Ok⟩ := interp_tmEq hPre hSig ht12
        have ⟨_, _, _, hb12Ok⟩ := interp_tmEq hPre hSig hb12
        have ⟨_, _, _, hcap1Ok⟩ := interp_tmEq hPre hSig hcap1
        exact ⟨hΓOk, hΓTy, hA1S,
          tmEqOk_fhcom_cong hΓOk hΓdφ1Ok (tyStructOk_sound hΓOk hA1S) (tyStructOk_sound hΓOk hA2S)
            hAA'Ok hr1 hφ ht12Ok hb12Ok hcap1Ok⟩
    | .ann_cong _ ht =>
        have ⟨hΓOk, hΓTy, hAS, htOk⟩ := interp_tmEq hPre hSig ht
        have hAOk : TyOk S_top _ _ _ := tyStructOk_sound hΓOk hAS
        refine ⟨hΓOk, hΓTy, hAS, fun hρ hrel => ?_⟩
        have ⟨hAv, _⟩ := hAOk hρ hrel
        exact (hAv.exp (Steps.single (.ann _ _)) (Steps.single (.ann _ _))).mpr (htOk hρ hrel)
    | .com_glue hf3 _ _ _ _ _ _ | .com_u hf3 _ _ _ _
    | .lift_cEmpty hf3 _ _ | .lift_cUnit hf3 _ _ | .lift_cBool hf3 _ _ | .lift_cNat hf3 _ _
    | .lift_cU hf3 _ _ | .lift_cSum hf3 _ _ | .lift_cPi hf3 _ _ | .lift_cSigma hf3 _ _
    | .lift_cPathP hf3 _ _ _ | .lift_cGlue hf3 _ _ _
    | .cGlue_face hf3 _ _ _ _ | .glueTm_face hf3 _ _ _ _ _ _ _
    | .unglue_face hf3 _ _ _ _ _ | .unglue_beta hf3 _ _ _ _ _ _
    | .glue_eta hf3 _ _ _ _ _ _ _
    | .cSum_cong hf3 _ _ | .cPi_cong hf3 _ _ _ | .cSigma_cong hf3 _ _ _
    | .cPathP_cong hf3 _ _ _ | .cGlue_cong hf3 _ _ _ _ | .lift_cong hf3 _
    | .glueTm_cong hf3 _ _ _ _ _ _ _ | .unglue_cong hf3 _ _ _ _ _ => nomatch hf3
end

/-! ## 4. Global Signature Soundness (`sigWf_ok`, `sigWf_sound`) -/

theorem sigWf_ok {S_top : Sig} :
    ∀ {S : Sig}, AssumptionFree S → SigWfF2 S → SigPrefix S S_top → SigOk S_top S
  | .nil, _, .nil, _ => fun _ _ hlu => by simp [Sig.lookup] at hlu
  | .snoc S ⟨A, .defDecl body⟩, hAF, .defDecl hSig hA hbody, hPre => by
      have hPre0 : SigPrefix S S_top := SigPrefix.trans (SigPrefix.snoc S _) hPre
      have hSig0 := sigWf_ok hAF.1 hSig hPre0
      have ⟨_, _, hAS⟩ := interp_tyWf hPre0 hSig0 hA
      have ⟨_, _, _, hbodyOk⟩ := interp_hasType hPre0 hSig0 hbody
      intro c decl hlu
      by_cases heq : c = S.len
      · subst heq
        rw [Sig.lookup_snoc_eq] at hlu
        injection hlu with hdecl; subst hdecl
        exact ⟨hAS, body, Or.inl rfl, hbodyOk⟩
      · rw [Sig.lookup_snoc_of_ne heq] at hlu
        exact hSig0 c decl hlu
  | .snoc S ⟨A, .opaqueDecl body⟩, hAF, .opaqueDecl hSig hA hbody, hPre => by
      have hPre0 : SigPrefix S S_top := SigPrefix.trans (SigPrefix.snoc S _) hPre
      have hSig0 := sigWf_ok hAF.1 hSig hPre0
      have ⟨_, _, hAS⟩ := interp_tyWf hPre0 hSig0 hA
      have ⟨_, _, _, hbodyOk⟩ := interp_hasType hPre0 hSig0 hbody
      intro c decl hlu
      by_cases heq : c = S.len
      · subst heq
        rw [Sig.lookup_snoc_eq] at hlu
        injection hlu with hdecl; subst hdecl
        exact ⟨hAS, body, Or.inr rfl, hbodyOk⟩
      · rw [Sig.lookup_snoc_of_ne heq] at hlu
        exact hSig0 c decl hlu
  | .snoc _ ⟨_, .axiomDecl⟩, hAF, .axiomDecl _ _, _ =>
      False.elim (hAF.2 rfl)

theorem sigWf_sound {S : Sig} (hAF : AssumptionFree S) (hSig : SigWfF2 S) : SigOk S S :=
  sigWf_ok hAF hSig (SigPrefix.refl S)

end Feijoa.Model
