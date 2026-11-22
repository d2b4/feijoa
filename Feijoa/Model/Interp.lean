import Feijoa.Model.CubicalPer

/-!
# Semantic Soundness of Fragment `F1` (`Feijoa.Model.Interp`)

Proves full semantic soundness of all five mutual declarative judgments of
Fragment `F1` (`CtxWf`, `TyWf`, `HasType`, `TyEq`, `TmEq`) and global
assumption-free signatures (`SigWf`) in the Cartesian cubical PER model:
- `SigOk S_top S`: every declaration in `S` has a structurally well-formed
  type and a semantically valid body evaluated in the ambient signature `S_top`.
- `interp_ctxWf`, `interp_tyWf`, `interp_hasType`, `interp_tyEq`, `interp_tmEq`:
  mutual structural soundness over all `F1` rules.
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
    TyStructOk S_top .nil decl.ty ∧
    ∃ body : Tm 0 0,
      (decl.kind = .defDecl body ∨ decl.kind = .opaqueDecl body) ∧
      TermOk S_top .nil body decl.ty

/-- Every variable bound in `Γ` has a structurally well-formed type in `Γ`. -/
abbrev CtxTyOk (S : Sig) {d n : Nat} (Γ : Ctx d n) : Prop :=
  ∀ x : Fin n, TyStructOk S Γ (Γ.lookup x)

theorem ctxTyOk_nil {S : Sig} {d : Nat} : CtxTyOk S (d := d) .nil :=
  fun x => Fin.elim0 x

theorem ctxTyOk_snoc {S : Sig} {d n : Nat} {Γ : Ctx d n} {A : Ty d n}
    (hΓTy : CtxTyOk S Γ) (hA : TyStructOk S Γ A) : CtxTyOk S (.snoc Γ A) := by
  intro x
  refine Fin.cases ?_ (fun j => ?_) x
  · exact tyStructOk_tshift hA
  · exact tyStructOk_tshift (hΓTy j)

private theorem dsub_single_var0_lift_shift {k : Nat} :
    DSub.comp (DSub.single (d := k + 1) (.var 0)) (DSub.lift (DSub.shift (d := k))) = DSub.id := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  simp only [DSub.comp, DSub.lift, DSub.shift, DSub.single, Fin.cases_succ, Dim.subst, DSub.id]

private theorem tm_eval_closedShift {d k n : Nat} (body : Tm 0 0) (ρ : DSub k d) (σ : TSub k 0 n) :
    ((body.closedShift (d := d) (n := n)).dsubst ρ).tsubst σ =
      (body.dsubst DSub.closed).tsubst Fin.elim0 := by
  rw [Tm.closedShift_dsubst, Tm.closedShift_tsubst, Tm.closedShift, ← Tm.tsubst_ofRen]
  congr 1; funext x; exact Fin.elim0 x

private theorem ty_eval_closedShift {d k n : Nat} (A : Ty 0 0) (ρ : DSub k d) (σ : TSub k 0 n) :
    ((A.closedShift (d := d) (n := n)).dsubst ρ).tsubst σ =
      (A.dsubst DSub.closed).tsubst Fin.elim0 := by
  rw [Ty.closedShift_dsubst, Ty.closedShift_tsubst, Ty.closedShift, ← Ty.tsubst_ofRen]
  congr 1; funext x; exact Fin.elim0 x

/-! ## 2. Modular Semantic Rule Helpers (`TyEq` & `TmEq`) -/

private theorem tyEqOk_dsubst1 {S : Sig} {d n : Nat} {Γ : Ctx d n} {A A' : Ty (d + 1) n}
    (hAA' : TyEqOk S Γ.dshift A A') (r : Dim d) : TyEqOk S Γ (A.dsubst1 r) (A'.dsubst1 r) := by
  intro k ρ σ1 σ2 hrel
  have h1 := hAA' (ctxRel_dshift_ext (r.subst ρ) hrel)
  simp only [Ty.dsubst1, Ty.dsubst_comp, DSub.single_lift] at h1 ⊢
  exact h1

private theorem tyEqOk_sum {S : Sig} {d n : Nat} {Γ : Ctx d n} {A A' B B' : Ty d n}
    (hA : TyEqOk S Γ A A') (hB : TyEqOk S Γ B B') : TyEqOk S Γ (.sum A B) (.sum A' B') := by
  intro k ρ σ1 σ2 hrel
  have hAe := hA hrel
  have hBe := hB hrel
  refine ⟨fun g t1 t2 => ?_⟩
  simp only [Ty.dsubst, Ty.tsubst, tyRel_sum]
  exact or_congr
    (exists_congr fun a1 => exists_congr fun a2 =>
      and_congr Iff.rfl (and_congr Iff.rfl (hAe.iff g a1 a2)))
    (exists_congr fun b1 => exists_congr fun b2 =>
      and_congr Iff.rfl (and_congr Iff.rfl (hBe.iff g b1 b2)))

private theorem tyEqOk_pi {S : Sig} {d n : Nat} {Γ : Ctx d n} {A A' : Ty d n}
    {B B' : Ty d (n + 1)} (hΓ : CtxOk S Γ) (hAOk : TyOk S Γ A)
    (hAA' : TyEqOk S Γ A A') (hBB' : TyEqOk S (.snoc Γ A) B B') :
    TyEqOk S Γ (.pi A B) (.pi A' B') := by
  intro k ρ σ1 σ2 hrel
  have hAe := hAA' hrel
  have ⟨hAv, _⟩ := hAOk hrel
  refine ⟨fun g f1 f2 => ?_⟩
  simp only [Ty.dsubst, Ty.tsubst, tyRel_pi]
  constructor
  · intro hf p q a1 a2 ha
    rw [Ty.dsubst_comp] at ha
    have ha1 : TyRel S (((A.dsubst ρ).tsubst σ1).dsubst (DSub.comp q g)) a1 a2 :=
      (hAe.iff (DSub.comp q g) a1 a2).mpr ha
    have hfa := hf q a1 a2 (by rw [Ty.dsubst_comp]; exact ha1)
    rw [Ty.dsubst_comp, Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift,
        Ty.tsubst_lift_tsubst1] at hfa ⊢
    have ha11 : TyRel S ((A.dsubst (DSub.comp (DSub.comp q g) ρ)).tsubst
        (TSub.dsubst (DSub.comp q g) σ1)) a1 a1 := by
      rw [← Ty.dsubst_comp, ← Ty.tsubst_dsubst_comm]
      exact (hAv.dsubst (DSub.comp q g)).refl_left0 ha1
    have hBe := hBB' (k := p) (ρ := DSub.comp (DSub.comp q g) ρ)
      (σ1 := TSub.snoc (TSub.dsubst (DSub.comp q g) σ1) a1)
      (σ2 := TSub.snoc (TSub.dsubst (DSub.comp q g) σ2) a1)
      ⟨hΓ.act (DSub.comp q g) hrel, ha11⟩
    exact (hBe.iff0 _ _).mp hfa
  · intro hf p q a1 a2 ha
    rw [Ty.dsubst_comp] at ha
    have ha2 : TyRel S (((A'.dsubst ρ).tsubst σ2).dsubst (DSub.comp q g)) a1 a2 :=
      (hAe.iff (DSub.comp q g) a1 a2).mp ha
    have hfa := hf q a1 a2 (by rw [Ty.dsubst_comp]; exact ha2)
    rw [Ty.dsubst_comp, Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift,
        Ty.tsubst_lift_tsubst1] at hfa ⊢
    have ha11 : TyRel S ((A.dsubst (DSub.comp (DSub.comp q g) ρ)).tsubst
        (TSub.dsubst (DSub.comp q g) σ1)) a1 a1 := by
      rw [← Ty.dsubst_comp, ← Ty.tsubst_dsubst_comm]
      exact (hAv.dsubst (DSub.comp q g)).refl_left0 ha
    have hBe := hBB' (k := p) (ρ := DSub.comp (DSub.comp q g) ρ)
      (σ1 := TSub.snoc (TSub.dsubst (DSub.comp q g) σ1) a1)
      (σ2 := TSub.snoc (TSub.dsubst (DSub.comp q g) σ2) a1)
      ⟨hΓ.act (DSub.comp q g) hrel, ha11⟩
    exact (hBe.iff0 _ _).mpr hfa

private theorem tyEqOk_sigma {S : Sig} {d n : Nat} {Γ : Ctx d n} {A A' : Ty d n}
    {B B' : Ty d (n + 1)} (hΓ : CtxOk S Γ) (hAOk : TyOk S Γ A)
    (hAA' : TyEqOk S Γ A A') (hBB' : TyEqOk S (.snoc Γ A) B B') :
    TyEqOk S Γ (.sigma A B) (.sigma A' B') := by
  intro k ρ σ1 σ2 hrel
  have hAe := hAA' hrel
  have ⟨hAv, _⟩ := hAOk hrel
  refine ⟨fun g p1 p2 => ?_⟩
  simp only [Ty.dsubst, Ty.tsubst, tyRel_sigma]
  constructor
  · rintro ⟨hf, hs⟩
    refine ⟨(hAe.iff g (.fst p1) (.fst p2)).mp hf, ?_⟩
    rw [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift, Ty.tsubst_lift_tsubst1] at hs ⊢
    have hf11 : TyRel S ((A.dsubst (DSub.comp g ρ)).tsubst (TSub.dsubst g σ1)) (.fst p1) (.fst p1) := by
      rw [← Ty.dsubst_comp, ← Ty.tsubst_dsubst_comm]
      exact (hAv.dsubst g).refl_left0 hf
    have hBe := hBB' (k := _) (ρ := DSub.comp g ρ)
      (σ1 := TSub.snoc (TSub.dsubst g σ1) (.fst p1))
      (σ2 := TSub.snoc (TSub.dsubst g σ2) (.fst p1))
      ⟨hΓ.act g hrel, hf11⟩
    exact (hBe.iff0 _ _).mp hs
  · rintro ⟨hf', hs'⟩
    have hf := (hAe.iff g (.fst p1) (.fst p2)).mpr hf'
    refine ⟨hf, ?_⟩
    rw [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift, Ty.tsubst_lift_tsubst1] at hs' ⊢
    have hf11 : TyRel S ((A.dsubst (DSub.comp g ρ)).tsubst (TSub.dsubst g σ1)) (.fst p1) (.fst p1) := by
      rw [← Ty.dsubst_comp, ← Ty.tsubst_dsubst_comm]
      exact (hAv.dsubst g).refl_left0 hf
    have hBe := hBB' (k := _) (ρ := DSub.comp g ρ)
      (σ1 := TSub.snoc (TSub.dsubst g σ1) (.fst p1))
      (σ2 := TSub.snoc (TSub.dsubst g σ2) (.fst p1))
      ⟨hΓ.act g hrel, hf11⟩
    exact (hBe.iff0 _ _).mpr hs'

private theorem tyEqOk_pathP {S : Sig} {d n : Nat} {Γ : Ctx d n}
    {A A' : Ty (d + 1) n} {a0 a0' a1 a1' : Tm d n}
    (hΓ : CtxOk S Γ) (hAOk : TyOk S Γ.dshift A)
    (hAA' : TyEqOk S Γ.dshift A A')
    (ha0 : TmEqOk S Γ a0 a0' (A.dsubst1 .zero))
    (ha1 : TmEqOk S Γ a1 a1' (A.dsubst1 .one)) :
    TyEqOk S Γ (.pathP A a0 a1) (.pathP A' a0' a1') := by
  intro k ρ σ1 σ2 hrel
  have ⟨hAv, _⟩ := hAOk (ctxRel_dshift_lift hΓ hrel)
  have hAe := hAA' (ctxRel_dshift_lift hΓ hrel)
  have ha0_r := ha0 hrel
  have ha1_r := ha1 hrel
  rw [Ty.dsubst1_eval] at ha0_r ha1_r
  refine ⟨fun g p1 p2 => ?_⟩
  simp only [Ty.dsubst, Ty.tsubst, tyRel_pathP]
  have h0eq : ∀ (T : Ty (k + 1) 0), (T.dsubst (DSub.lift g)).dsubst1 .zero =
      (T.dsubst1 .zero).dsubst g := fun T => (Ty.dsubst1_dsubst g T .zero).symm
  have h1eq : ∀ (T : Ty (k + 1) 0), (T.dsubst (DSub.lift g)).dsubst1 .one =
      (T.dsubst1 .one).dsubst g := fun T => (Ty.dsubst1_dsubst g T .one).symm
  have ha0g := (hAv.dsubst (DSub.single .zero)).act0 g ha0_r
  have ha1g := (hAv.dsubst (DSub.single .one)).act0 g ha1_r
  refine and_congr (hAe.iff (DSub.lift g) _ _) (and_congr ?_ ?_)
  · rw [h0eq, h0eq]
    have h0iff : ∀ t1 t2,
        TyRel S ((((A.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1)).dsubst1 .zero).dsubst g) t1 t2 ↔
        TyRel S ((((A'.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)).dsubst1 .zero).dsubst g) t1 t2 := by
      intro t1 t2
      rw [Ty.dsubst1, Ty.dsubst1, Ty.dsubst_comp, Ty.dsubst_comp]
      exact hAe.iff (DSub.comp g (DSub.single .zero)) t1 t2
    constructor
    · intro h0
      exact (h0iff _ _).mp ((hAv.dsubst (DSub.single .zero)).trans g h0 ha0g)
    · intro h0
      exact (hAv.dsubst (DSub.single .zero)).trans g ((h0iff _ _).mpr h0)
        ((hAv.dsubst (DSub.single .zero)).sym g ha0g)
  · rw [h1eq, h1eq]
    have h1iff : ∀ t1 t2,
        TyRel S ((((A.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ1)).dsubst1 .one).dsubst g) t1 t2 ↔
        TyRel S ((((A'.dsubst (DSub.lift ρ)).tsubst (TSub.dshift σ2)).dsubst1 .one).dsubst g) t1 t2 := by
      intro t1 t2
      rw [Ty.dsubst1, Ty.dsubst1, Ty.dsubst_comp, Ty.dsubst_comp]
      exact hAe.iff (DSub.comp g (DSub.single .one)) t1 t2
    constructor
    · intro h1
      exact (h1iff _ _).mp ((hAv.dsubst (DSub.single .one)).trans g h1 ha1g)
    · intro h1
      exact (hAv.dsubst (DSub.single .one)).trans g ((h1iff _ _).mpr h1)
        ((hAv.dsubst (DSub.single .one)).sym g ha1g)

private theorem tmEqOk_const_step {S : Sig} {d n : Nat} {Γ : Ctx d n}
    {c : DeclId} {A : Ty 0 0} {body : Tm 0 0}
    (hstep : ∀ {k : Nat}, Step S (d := k) (n := 0) (.const c) body.closedShift)
    (hAOk : TyOk S .nil A) (hbody : TermOk S .nil body A) :
    TmEqOk S Γ (.const c) body.closedShift A.closedShift := by
  intro k ρ σ1 σ2 _
  rw [ty_eval_closedShift, tm_eval_closedShift]
  have ⟨hAv, _⟩ := hAOk (k := k) (ρ := DSub.closed) (σ1 := Fin.elim0) (σ2 := Fin.elim0) trivial
  have hb := hbody (k := k) (ρ := DSub.closed) (σ1 := Fin.elim0) (σ2 := Fin.elim0) trivial
  have hst : Steps S (Tm.tsubst σ1 (Tm.dsubst ρ (.const c)))
      ((body.dsubst DSub.closed).tsubst Fin.elim0) := by
    have hs : Step S (.const c) (body.closedShift (d := k) (n := 0)) := hstep
    rw [Tm.closedShift, ← Tm.tsubst_ofRen] at hs
    have h0 : TSub.ofRen (d := k) (TRen.closed (n := 0)) = Fin.elim0 := by
      funext x; exact Fin.elim0 x
    rw [h0] at hs
    exact Steps.single hs
  exact (hAv.exp0 hst .refl).mpr hb

private theorem tmEqOk_emptyRec {S : Sig} {d n : Nat} {Γ : Ctx d n}
    {C C' : Ty d (n + 1)} {t t' : Tm d n}
    (ht : TmEqOk S Γ t t' .empty) :
    TmEqOk S Γ (.emptyRec C t) (.emptyRec C' t') (C.tsubst1 t) := by
  intro k ρ σ1 σ2 hrel
  have he := ht hrel
  simp only [Ty.dsubst, Ty.tsubst, tyRel_empty] at he

private theorem tmEqOk_boolRec {S : Sig} {d n : Nat} {Γ : Ctx d n}
    {C C' : Ty d (n + 1)} {t t' u0 u0' u1 u1' : Tm d n}
    (hΓ : CtxOk S Γ) (hC : TyOk S (.snoc Γ .bool) C)
    (ht : TmEqOk S Γ t t' .bool)
    (hu0 : TmEqOk S Γ u0 u0' (C.tsubst1 .true))
    (hu1 : TmEqOk S Γ u1 u1' (C.tsubst1 .false)) :
    TmEqOk S Γ (.boolRec C t u0 u1) (.boolRec C' t' u0' u1') (C.tsubst1 t) := by
  intro k ρ σ1 σ2 hrel
  have hb := ht hrel
  simp only [Ty.dsubst, Ty.tsubst, tyRel_bool] at hb
  rw [Ty.tsubst1_eval]
  rcases hb with ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩
  · have ⟨hCv, hCeq⟩ := hC (k := k) (ρ := ρ)
      (σ1 := TSub.snoc σ1 ((t.dsubst ρ).tsubst σ1)) (σ2 := TSub.snoc σ1 .true)
      ⟨hΓ.refl_left hrel, (tyRel_bool _ _).mpr (Or.inl ⟨ht1, .refl⟩)⟩
    have hstep1 : Steps S (Tm.tsubst σ1 (Tm.dsubst ρ (.boolRec C t u0 u1)))
        (Tm.tsubst σ1 (Tm.dsubst ρ u0)) :=
      (steps_boolRec ht1).trans (Steps.single (.boolRec_true _ _ _))
    have hstep2 : Steps S (Tm.tsubst σ2 (Tm.dsubst ρ (.boolRec C' t' u0' u1')))
        (Tm.tsubst σ2 (Tm.dsubst ρ u0')) :=
      (steps_boolRec ht2).trans (Steps.single (.boolRec_true _ _ _))
    have h0 := hu0 hrel
    rw [Ty.tsubst1_eval] at h0
    exact (hCv.exp0 hstep1 hstep2).mpr ((hCeq.iff0 _ _).mpr h0)
  · have ⟨hCv, hCeq⟩ := hC (k := k) (ρ := ρ)
      (σ1 := TSub.snoc σ1 ((t.dsubst ρ).tsubst σ1)) (σ2 := TSub.snoc σ1 .false)
      ⟨hΓ.refl_left hrel, (tyRel_bool _ _).mpr (Or.inr ⟨ht1, .refl⟩)⟩
    have hstep1 : Steps S (Tm.tsubst σ1 (Tm.dsubst ρ (.boolRec C t u0 u1)))
        (Tm.tsubst σ1 (Tm.dsubst ρ u1)) :=
      (steps_boolRec ht1).trans (Steps.single (.boolRec_false _ _ _))
    have hstep2 : Steps S (Tm.tsubst σ2 (Tm.dsubst ρ (.boolRec C' t' u0' u1')))
        (Tm.tsubst σ2 (Tm.dsubst ρ u1')) :=
      (steps_boolRec ht2).trans (Steps.single (.boolRec_false _ _ _))
    have h1 := hu1 hrel
    rw [Ty.tsubst1_eval] at h1
    exact (hCv.exp0 hstep1 hstep2).mpr ((hCeq.iff0 _ _).mpr h1)

private theorem tmEqOk_natRec {S : Sig} {d n : Nat} {Γ : Ctx d n}
    {C C' : Ty d (n + 1)} {z z' : Tm d n} {s s' : Tm d (n + 2)} {t t' : Tm d n}
    (hΓ : CtxOk S Γ) (hC : TyOk S (.snoc Γ .nat) C)
    (hz : TmEqOk S Γ z z' (C.tsubst1 .zero))
    (hs : TmEqOk S (.snoc (.snoc Γ .nat) C) s s' (C.tsubst TSub.natStep))
    (ht : TmEqOk S Γ t t' .nat) :
    TmEqOk S Γ (.natRec C z s t) (.natRec C' z' s' t') (C.tsubst1 t) := by
  intro k ρ σ1 σ2 hrel
  have hn := (tyRel_nat _ _).mp (ht hrel)
  rw [Ty.tsubst1_eval]
  have hrec : ∀ {n1 n2 : Tm k 0}, NatRel S k n1 n2 →
      TyRel S ((C.dsubst ρ).tsubst (TSub.snoc σ1 n1))
        (.natRec ((C.dsubst ρ).tsubst (TSub.lift σ1)) ((z.dsubst ρ).tsubst σ1)
          ((s.dsubst ρ).tsubst (TSub.lift2 σ1)) n1)
        (.natRec ((C'.dsubst ρ).tsubst (TSub.lift σ2)) ((z'.dsubst ρ).tsubst σ2)
          ((s'.dsubst ρ).tsubst (TSub.lift2 σ2)) n2) := by
    intro n1 n2 hnat
    induction hnat with
    | @zero t1 t2 h1 h2 =>
        have ⟨hCv, hCeq⟩ := hC (k := k) (ρ := ρ)
          (σ1 := TSub.snoc σ1 t1) (σ2 := TSub.snoc σ1 .zero)
          ⟨hΓ.refl_left hrel, (tyRel_nat _ _).mpr (.zero h1 .refl)⟩
        have hs1 : Steps S (.natRec ((C.dsubst ρ).tsubst (TSub.lift σ1)) ((z.dsubst ρ).tsubst σ1)
            ((s.dsubst ρ).tsubst (TSub.lift2 σ1)) t1) ((z.dsubst ρ).tsubst σ1) :=
          (steps_natRec h1).trans (Steps.single (.natRec_zero _ _ _))
        have hs2 : Steps S (.natRec ((C'.dsubst ρ).tsubst (TSub.lift σ2)) ((z'.dsubst ρ).tsubst σ2)
            ((s'.dsubst ρ).tsubst (TSub.lift2 σ2)) t2) ((z'.dsubst ρ).tsubst σ2) :=
          (steps_natRec h2).trans (Steps.single (.natRec_zero _ _ _))
        have hz0 := hz hrel
        rw [Ty.tsubst1_eval] at hz0
        exact (hCv.exp0 hs1 hs2).mpr ((hCeq.iff0 _ _).mpr hz0)
    | @succ t1 t2 u1 u2 h1 h2 hsub ih =>
        have hsub11 := natRel_trans hsub (natRel_sym hsub)
        have ⟨hCv, hCeq⟩ := hC (k := k) (ρ := ρ)
          (σ1 := TSub.snoc σ1 t1) (σ2 := TSub.snoc σ1 (.succ u1))
          ⟨hΓ.refl_left hrel, (tyRel_nat _ _).mpr (.succ h1 .refl hsub11)⟩
        have hs1 : Steps S (.natRec ((C.dsubst ρ).tsubst (TSub.lift σ1)) ((z.dsubst ρ).tsubst σ1)
            ((s.dsubst ρ).tsubst (TSub.lift2 σ1)) t1)
            (((s.dsubst ρ).tsubst (TSub.lift2 σ1)).tsubst2 u1
              (.natRec ((C.dsubst ρ).tsubst (TSub.lift σ1)) ((z.dsubst ρ).tsubst σ1)
                ((s.dsubst ρ).tsubst (TSub.lift2 σ1)) u1)) :=
          (steps_natRec h1).trans (Steps.single (.natRec_succ _ _ _ _))
        have hs2 : Steps S (.natRec ((C'.dsubst ρ).tsubst (TSub.lift σ2)) ((z'.dsubst ρ).tsubst σ2)
            ((s'.dsubst ρ).tsubst (TSub.lift2 σ2)) t2)
            (((s'.dsubst ρ).tsubst (TSub.lift2 σ2)).tsubst2 u2
              (.natRec ((C'.dsubst ρ).tsubst (TSub.lift σ2)) ((z'.dsubst ρ).tsubst σ2)
                ((s'.dsubst ρ).tsubst (TSub.lift2 σ2)) u2)) :=
          (steps_natRec h2).trans (Steps.single (.natRec_succ _ _ _ _))
        have hstep := hs (k := k) (ρ := ρ)
          (σ1 := TSub.snoc (TSub.snoc σ1 u1) (.natRec ((C.dsubst ρ).tsubst (TSub.lift σ1))
            ((z.dsubst ρ).tsubst σ1) ((s.dsubst ρ).tsubst (TSub.lift2 σ1)) u1))
          (σ2 := TSub.snoc (TSub.snoc σ2 u2) (.natRec ((C'.dsubst ρ).tsubst (TSub.lift σ2))
            ((z'.dsubst ρ).tsubst σ2) ((s'.dsubst ρ).tsubst (TSub.lift2 σ2)) u2))
          ⟨⟨hrel, (tyRel_nat _ _).mpr hsub⟩, ih⟩
        rw [Ty.natStep_eval, ← Tm.tsubst_lift2_tsubst2, ← Tm.tsubst_lift2_tsubst2] at hstep
        exact (hCv.exp0 hs1 hs2).mpr ((hCeq.iff0 _ _).mpr hstep)
  exact hrec hn

private theorem tmEqOk_sumRec {S : Sig} {d n : Nat} {Γ : Ctx d n}
    {A B : Ty d n} {C C' : Ty d (n + 1)} {u u' v v' : Tm d (n + 1)} {t t' : Tm d n}
    (hΓ : CtxOk S Γ) (hA : TyOk S Γ A) (hB : TyOk S Γ B)
    (hC : TyOk S (.snoc Γ (.sum A B)) C)
    (hu : TmEqOk S (.snoc Γ A) u u' (C.tsubst TSub.inlSub))
    (hv : TmEqOk S (.snoc Γ B) v v' (C.tsubst TSub.inrSub))
    (ht : TmEqOk S Γ t t' (.sum A B)) :
    TmEqOk S Γ (.sumRec C u v t) (.sumRec C' u' v' t') (C.tsubst1 t) := by
  intro k ρ σ1 σ2 hrel
  have hsum := ht hrel
  simp only [Ty.dsubst, Ty.tsubst, tyRel_sum] at hsum
  rw [Ty.tsubst1_eval]
  rcases hsum with ⟨a1, a2, hs1, hs2, ha⟩ | ⟨b1, b2, hs1, hs2, hb⟩
  · have ⟨hAv, _⟩ := hA hrel
    have ⟨hCv, hCeq⟩ := hC (k := k) (ρ := ρ)
      (σ1 := TSub.snoc σ1 ((t.dsubst ρ).tsubst σ1)) (σ2 := TSub.snoc σ1 (.inl a1))
      ⟨hΓ.refl_left hrel, (tyRel_sum _ _ _ _).mpr (Or.inl ⟨a1, a1, hs1, .refl, hAv.refl_left0 ha⟩)⟩
    have hstep1 : Steps S (Tm.tsubst σ1 (Tm.dsubst ρ (.sumRec C u v t)))
        (((u.dsubst ρ).tsubst (TSub.lift σ1)).tsubst1 a1) :=
      (steps_sumRec hs1).trans (Steps.single (.sumRec_inl _ _ _ _))
    have hstep2 : Steps S (Tm.tsubst σ2 (Tm.dsubst ρ (.sumRec C' u' v' t')))
        (((u'.dsubst ρ).tsubst (TSub.lift σ2)).tsubst1 a2) :=
      (steps_sumRec hs2).trans (Steps.single (.sumRec_inl _ _ _ _))
    have hu_r := hu (k := k) (ρ := ρ) (σ1 := TSub.snoc σ1 a1) (σ2 := TSub.snoc σ2 a2) ⟨hrel, ha⟩
    rw [Ty.inlSub_eval, ← Tm.tsubst_lift_tsubst1, ← Tm.tsubst_lift_tsubst1] at hu_r
    exact (hCv.exp0 hstep1 hstep2).mpr ((hCeq.iff0 _ _).mpr hu_r)
  · have ⟨hBv, _⟩ := hB hrel
    have ⟨hCv, hCeq⟩ := hC (k := k) (ρ := ρ)
      (σ1 := TSub.snoc σ1 ((t.dsubst ρ).tsubst σ1)) (σ2 := TSub.snoc σ1 (.inr b1))
      ⟨hΓ.refl_left hrel, (tyRel_sum _ _ _ _).mpr (Or.inr ⟨b1, b1, hs1, .refl, hBv.refl_left0 hb⟩)⟩
    have hstep1 : Steps S (Tm.tsubst σ1 (Tm.dsubst ρ (.sumRec C u v t)))
        (((v.dsubst ρ).tsubst (TSub.lift σ1)).tsubst1 b1) :=
      (steps_sumRec hs1).trans (Steps.single (.sumRec_inr _ _ _ _))
    have hstep2 : Steps S (Tm.tsubst σ2 (Tm.dsubst ρ (.sumRec C' u' v' t')))
        (((v'.dsubst ρ).tsubst (TSub.lift σ2)).tsubst1 b2) :=
      (steps_sumRec hs2).trans (Steps.single (.sumRec_inr _ _ _ _))
    have hv_r := hv (k := k) (ρ := ρ) (σ1 := TSub.snoc σ1 b1) (σ2 := TSub.snoc σ2 b2) ⟨hrel, hb⟩
    rw [Ty.inrSub_eval, ← Tm.tsubst_lift_tsubst1, ← Tm.tsubst_lift_tsubst1] at hv_r
    exact (hCv.exp0 hstep1 hstep2).mpr ((hCeq.iff0 _ _).mpr hv_r)

private theorem tmEqOk_lam {S : Sig} {d n : Nat} {Γ : Ctx d n}
    {A A' : Ty d n} {B : Ty d (n + 1)} {t t' : Tm d (n + 1)}
    (hΓ : CtxOk S Γ) (hB : TyOk S (.snoc Γ A) B) (ht : TmEqOk S (.snoc Γ A) t t' B) :
    TmEqOk S Γ (.lam A t) (.lam A' t') (.pi A B) := by
  intro k ρ σ1 σ2 hrel
  simp only [Ty.dsubst, Ty.tsubst, tyRel_pi]
  intro m h a1 a2 ha
  rw [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] at ha
  have hctx : CtxRel S (.snoc Γ A) (DSub.comp h ρ)
      (TSub.snoc (TSub.dsubst h σ1) a1) (TSub.snoc (TSub.dsubst h σ2) a2) :=
    ⟨hΓ.act h hrel, ha⟩
  have ⟨hBv, _⟩ := hB hctx
  have htr := ht hctx
  rw [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift, Ty.tsubst_lift_tsubst1]
  have hs1 : Steps S (.app (Tm.dsubst h (Tm.tsubst σ1 (Tm.dsubst ρ (.lam A t)))) a1)
      (Tm.tsubst (TSub.snoc (TSub.dsubst h σ1) a1) (Tm.dsubst (DSub.comp h ρ) t)) := by
    simp only [Tm.dsubst, Tm.tsubst]
    rw [Tm.tsubst_dsubst_comm, Tm.dsubst_comp, TSub.dsubst_lift, ← Tm.tsubst_lift_tsubst1]
    exact Steps.single (.app_lam _ _ _)
  have hs2 : Steps S (.app (Tm.dsubst h (Tm.tsubst σ2 (Tm.dsubst ρ (.lam A' t')))) a2)
      (Tm.tsubst (TSub.snoc (TSub.dsubst h σ2) a2) (Tm.dsubst (DSub.comp h ρ) t')) := by
    simp only [Tm.dsubst, Tm.tsubst]
    rw [Tm.tsubst_dsubst_comm, Tm.dsubst_comp, TSub.dsubst_lift, ← Tm.tsubst_lift_tsubst1]
    exact Steps.single (.app_lam _ _ _)
  exact (hBv.exp0 hs1 hs2).mpr htr

private theorem tmEqOk_app {S : Sig} {d n : Nat} {Γ : Ctx d n}
    {A : Ty d n} {B : Ty d (n + 1)} {f f' u u' : Tm d n}
    (hf : TmEqOk S Γ f f' (.pi A B)) (hu : TmEqOk S Γ u u' A) :
    TmEqOk S Γ (.app f u) (.app f' u') (B.tsubst1 u) := by
  intro k ρ σ1 σ2 hrel
  have hf_r := hf hrel
  simp only [Ty.dsubst, Ty.tsubst, tyRel_pi] at hf_r
  have hu_r := hu hrel
  have happ := hf_r DSub.id ((u.dsubst ρ).tsubst σ1) ((u'.dsubst ρ).tsubst σ2)
    (by rw [Ty.dsubst_id]; exact hu_r)
  rw [Ty.dsubst_id, Tm.dsubst_id, Tm.dsubst_id, Ty.tsubst_lift_tsubst1] at happ
  rw [Ty.tsubst1_eval]
  exact happ

private theorem tmEqOk_pair {S : Sig} {d n : Nat} {Γ : Ctx d n}
    {A : Ty d n} {B : Ty d (n + 1)} {t t' u u' : Tm d n}
    (hΓ : CtxOk S Γ) (hA : TyOk S Γ A) (hB : TyOk S (.snoc Γ A) B)
    (ht : TmEqOk S Γ t t' A) (hu : TmEqOk S Γ u u' (B.tsubst1 t)) :
    TmEqOk S Γ (.pair t u) (.pair t' u') (.sigma A B) := by
  intro k ρ σ1 σ2 hrel
  simp only [Ty.dsubst, Ty.tsubst, tyRel_sigma]
  have ⟨hAv, _⟩ := hA hrel
  have ht_r := ht hrel
  have hu_r := hu hrel
  rw [Ty.tsubst1_eval] at hu_r
  have hfst1 : Steps S (.fst (.pair ((t.dsubst ρ).tsubst σ1) ((u.dsubst ρ).tsubst σ1)))
      ((t.dsubst ρ).tsubst σ1) := Steps.single (.fst_pair _ _)
  have hfst2 : Steps S (.fst (.pair ((t'.dsubst ρ).tsubst σ2) ((u'.dsubst ρ).tsubst σ2)))
      ((t'.dsubst ρ).tsubst σ2) := Steps.single (.fst_pair _ _)
  have hsnd1 : Steps S (.snd (.pair ((t.dsubst ρ).tsubst σ1) ((u.dsubst ρ).tsubst σ1)))
      ((u.dsubst ρ).tsubst σ1) := Steps.single (.snd_pair _ _)
  have hsnd2 : Steps S (.snd (.pair ((t'.dsubst ρ).tsubst σ2) ((u'.dsubst ρ).tsubst σ2)))
      ((u'.dsubst ρ).tsubst σ2) := Steps.single (.snd_pair _ _)
  have hfst_rel : TyRel S ((A.dsubst ρ).tsubst σ1)
      (.fst (.pair ((t.dsubst ρ).tsubst σ1) ((u.dsubst ρ).tsubst σ1)))
      ((t.dsubst ρ).tsubst σ1) :=
    (hAv.exp0 hfst1 .refl).mpr (hAv.refl_left0 ht_r)
  have ⟨hBv, hBeq⟩ := hB (k := k) (ρ := ρ)
    (σ1 := TSub.snoc σ1 (.fst (.pair ((t.dsubst ρ).tsubst σ1) ((u.dsubst ρ).tsubst σ1))))
    (σ2 := TSub.snoc σ1 ((t.dsubst ρ).tsubst σ1))
    ⟨hΓ.refl_left hrel, hfst_rel⟩
  refine ⟨(hAv.exp0 hfst1 hfst2).mpr ht_r, ?_⟩
  rw [Ty.tsubst_lift_tsubst1]
  exact (hBv.exp0 hsnd1 hsnd2).mpr ((hBeq.iff0 _ _).mpr hu_r)

private theorem tmEqOk_plam {S : Sig} {d n : Nat} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {t t' : Tm (d + 1) n} {a0 a1 : Tm d n}
    (hΓ : CtxOk S Γ) (hA : TyOk S Γ.dshift A)
    (ht : TmEqOk S Γ.dshift t t' A)
    (h0 : TmEqOk S Γ (t.dsubst1 .zero) a0 (A.dsubst1 .zero))
    (h1 : TmEqOk S Γ (t.dsubst1 .one) a1 (A.dsubst1 .one)) :
    TmEqOk S Γ (.plam t) (.plam t') (.pathP A a0 a1) := by
  intro k ρ σ1 σ2 hrel
  simp only [Ty.dsubst, Ty.tsubst, tyRel_pathP]
  have hcl := ctxRel_dshift_lift hΓ hrel
  have ⟨hAv, _⟩ := hA hcl
  have htr := ht hcl
  have hstep1 : Steps S (.papp ((Tm.tsubst (TSub.dshift σ1) (Tm.dsubst (DSub.lift ρ) t)).plam).dshift (.var 0))
      (Tm.tsubst (TSub.dshift σ1) (Tm.dsubst (DSub.lift ρ) t)) := by
    have hs : Step S (.papp (.plam ((Tm.tsubst (TSub.dshift σ1) (Tm.dsubst (DSub.lift ρ) t)).dsubst
        (DSub.lift DSub.shift))) (.var 0))
        (((Tm.tsubst (TSub.dshift σ1) (Tm.dsubst (DSub.lift ρ) t)).dsubst
          (DSub.lift DSub.shift)).dsubst1 (.var 0)) := .papp_plam _ _
    rw [Tm.dsubst1, Tm.dsubst_comp, dsub_single_var0_lift_shift, Tm.dsubst_id] at hs
    exact Steps.single hs
  have hstep2 : Steps S (.papp ((Tm.tsubst (TSub.dshift σ2) (Tm.dsubst (DSub.lift ρ) t')).plam).dshift (.var 0))
      (Tm.tsubst (TSub.dshift σ2) (Tm.dsubst (DSub.lift ρ) t')) := by
    have hs : Step S (.papp (.plam ((Tm.tsubst (TSub.dshift σ2) (Tm.dsubst (DSub.lift ρ) t')).dsubst
        (DSub.lift DSub.shift))) (.var 0))
        (((Tm.tsubst (TSub.dshift σ2) (Tm.dsubst (DSub.lift ρ) t')).dsubst
          (DSub.lift DSub.shift)).dsubst1 (.var 0)) := .papp_plam _ _
    rw [Tm.dsubst1, Tm.dsubst_comp, dsub_single_var0_lift_shift, Tm.dsubst_id] at hs
    exact Steps.single hs
  have h0r := h0 (hΓ.refl_left hrel)
  have h1r := h1 (hΓ.refl_left hrel)
  rw [Ty.dsubst1_eval, Tm.dsubst1_eval] at h0r h1r
  refine ⟨(hAv.exp0 hstep1 hstep2).mpr htr, ?_, ?_⟩
  · exact ((hAv.dsubst (DSub.single .zero)).exp0 (Steps.single (.papp_plam _ _)) .refl).mpr h0r
  · exact ((hAv.dsubst (DSub.single .one)).exp0 (Steps.single (.papp_plam _ _)) .refl).mpr h1r

private theorem tmEqOk_papp {S : Sig} {d n : Nat} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {a0 a1 p p' : Tm d n} (r : Dim d)
    (hΓ : CtxOk S Γ) (hA : TyOk S Γ.dshift A)
    (hp : TmEqOk S Γ p p' (.pathP A a0 a1)) :
    TmEqOk S Γ (.papp p r) (.papp p' r) (A.dsubst1 r) := by
  intro k ρ σ1 σ2 hrel
  have ⟨hAv, _⟩ := hA (ctxRel_dshift_lift hΓ hrel)
  have hpr := hp hrel
  simp only [Ty.dsubst, Ty.tsubst, tyRel_pathP] at hpr
  have hact := hAv.act0 (DSub.single (r.subst ρ)) hpr.1
  simp only [Tm.dsubst, Tm.dsubst1_dshift, Dim.subst, DSub.single, Fin.cases_zero] at hact
  rw [Ty.dsubst1_eval]
  exact hact

private theorem tmEqOk_pi_eta {S : Sig} {d n : Nat} {Γ : Ctx d n}
    {A : Ty d n} {B : Ty d (n + 1)} {f g : Tm d n}
    (hΓ : CtxOk S Γ)
    (happ : TmEqOk S (.snoc Γ A) (.app f.tshift (.var 0)) (.app g.tshift (.var 0)) B) :
    TmEqOk S Γ f g (.pi A B) := by
  intro k ρ σ1 σ2 hrel
  simp only [Ty.dsubst, Ty.tsubst, tyRel_pi]
  intro m h a1 a2 ha
  rw [Ty.tsubst_dsubst_comm, Ty.dsubst_comp] at ha
  have hr := happ (k := m) (ρ := DSub.comp h ρ)
    (σ1 := TSub.snoc (TSub.dsubst h σ1) a1) (σ2 := TSub.snoc (TSub.dsubst h σ2) a2)
    ⟨hΓ.act h hrel, ha⟩
  simp only [Tm.dsubst, Tm.tsubst, Tm.tshift, Tm.dsubst_tren_comm, Tm.tsubst_tren, TRen.shift,
    TSub.snoc, Fin.cases_zero, Fin.cases_succ] at hr
  rw [← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm, ← Tm.dsubst_comp, ← Tm.tsubst_dsubst_comm] at hr
  rw [Ty.tsubst_dsubst_comm, Ty.dsubst_comp, TSub.dsubst_lift, Ty.tsubst_lift_tsubst1]
  exact hr

private theorem tmEqOk_pathP_eta {S : Sig} {d n : Nat} {Γ : Ctx d n}
    {A : Ty (d + 1) n} {a0 a1 p q : Tm d n}
    (hΓ : CtxOk S Γ) (hp : TermOk S Γ p (.pathP A a0 a1))
    (happ : TmEqOk S Γ.dshift (.papp p.dshift (.var 0)) (.papp q.dshift (.var 0)) A) :
    TmEqOk S Γ p q (.pathP A a0 a1) := by
  intro k ρ σ1 σ2 hrel
  have hpr := hp (hΓ.refl_left hrel)
  simp only [Ty.dsubst, Ty.tsubst, tyRel_pathP] at hpr ⊢
  have hr := happ (ctxRel_dshift_lift hΓ hrel)
  simp only [Tm.dsubst, Tm.tsubst, Dim.subst, DSub.lift, Fin.cases_zero,
    ← Tm.dshift_dsubst, ← Tm.dshift_tsubst] at hr
  exact ⟨hr, hpr.2.1, hpr.2.2⟩

/-! ## 3. Mutual Structural Soundness (`interp_sound`) -/

mutual
  theorem interp_ctxWf {S_top S : Sig} (hPre : SigPrefix S S_top) (hSig : SigOk S_top S)
      {d n : Nat} {Γ : Ctx d n} (h : CtxWf S Γ) :
      CtxOk S_top Γ ∧ CtxTyOk S_top Γ := by
    match h with
    | .nil => exact ⟨ctxOk_nil, ctxTyOk_nil⟩
    | .snoc hΓ hA =>
        have ⟨hΓOk, hΓTy⟩ := interp_ctxWf hPre hSig hΓ
        have ⟨_, _, hAS⟩ := interp_tyWf hPre hSig hA
        exact ⟨ctxOk_snoc hΓOk (tyStructOk_sound hΓOk hAS), ctxTyOk_snoc hΓTy hAS⟩

  theorem interp_tyWf {S_top S : Sig} (hPre : SigPrefix S S_top) (hSig : SigOk S_top S)
      {d n : Nat} {Γ : Ctx d n} {A : Ty d n} (h : TyWf S Γ A) :
      CtxOk S_top Γ ∧ CtxTyOk S_top Γ ∧ TyStructOk S_top Γ A := by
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

  theorem interp_hasType {S_top S : Sig} (hPre : SigPrefix S S_top) (hSig : SigOk S_top S)
      {d n : Nat} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n} (h : HasType S Γ t A) :
      CtxOk S_top Γ ∧ CtxTyOk S_top Γ ∧ TyStructOk S_top Γ A ∧ TermOk S_top Γ t A := by
    match h with
    | .var hΓ x =>
        have ⟨hΓOk, hΓTy⟩ := interp_ctxWf hPre hSig hΓ
        exact ⟨hΓOk, hΓTy, hΓTy x, fun hrel => hΓOk.lookup hrel x⟩
    | @HasType.const _ _ _ _ c decl hΓ hlu =>
        have ⟨hΓOk, hΓTy⟩ := interp_ctxWf hPre hSig hΓ
        have ⟨hAS, body, hkind, hbody⟩ := hSig c decl hlu
        have hAOk : TyOk S_top .nil decl.ty := tyStructOk_sound ctxOk_nil hAS
        have hstep : ∀ {k : Nat}, Step S_top (d := k) (n := 0) (.const c) body.closedShift := by
          intro k
          have hlu' := hPre c decl hlu
          cases decl with | mk dty dkind =>
          dsimp only at hkind
          rcases hkind with hk | hk
          · rw [hk] at hlu'; exact .const_def hlu'
          · rw [hk] at hlu'; exact .const_opaque hlu'
        have hdelta : TmEqOk S_top Γ (.const c) body.closedShift decl.ty.closedShift :=
          tmEqOk_const_step (Γ := Γ) hstep hAOk hbody
        have hAS' := tyStructOk_closedShift (Γ := Γ) hAS
        exact ⟨hΓOk, hΓTy, hAS', tmEqOk_refl_left hΓOk (tyStructOk_sound hΓOk hAS') hdelta⟩
    | .emptyRec hC ht =>
        have ⟨_, _, hCS⟩ := interp_tyWf hPre hSig hC
        have ⟨hΓOk, hΓTy, _, htOk⟩ := interp_hasType hPre hSig ht
        exact ⟨hΓOk, hΓTy, tyStructOk_tsubst1 hCS htOk, tmEqOk_emptyRec htOk⟩
    | .tt hΓ =>
        have ⟨hΓOk, hΓTy⟩ := interp_ctxWf hPre hSig hΓ
        exact ⟨hΓOk, hΓTy, trivial, fun _ => (tyRel_unit _ _).mpr ⟨.refl, .refl⟩⟩
    | .true hΓ =>
        have ⟨hΓOk, hΓTy⟩ := interp_ctxWf hPre hSig hΓ
        exact ⟨hΓOk, hΓTy, trivial, fun _ => (tyRel_bool _ _).mpr (Or.inl ⟨.refl, .refl⟩)⟩
    | .false hΓ =>
        have ⟨hΓOk, hΓTy⟩ := interp_ctxWf hPre hSig hΓ
        exact ⟨hΓOk, hΓTy, trivial, fun _ => (tyRel_bool _ _).mpr (Or.inr ⟨.refl, .refl⟩)⟩
    | .boolRec hC ht hu0 hu1 =>
        have ⟨hΓbOk, _, hCS⟩ := interp_tyWf hPre hSig hC
        have ⟨hΓOk, hΓTy, _, htOk⟩ := interp_hasType hPre hSig ht
        have ⟨_, _, _, hu0Ok⟩ := interp_hasType hPre hSig hu0
        have ⟨_, _, _, hu1Ok⟩ := interp_hasType hPre hSig hu1
        exact ⟨hΓOk, hΓTy, tyStructOk_tsubst1 hCS htOk,
          tmEqOk_boolRec hΓOk (tyStructOk_sound hΓbOk hCS) htOk hu0Ok hu1Ok⟩
    | .zero hΓ =>
        have ⟨hΓOk, hΓTy⟩ := interp_ctxWf hPre hSig hΓ
        exact ⟨hΓOk, hΓTy, trivial, fun _ => (tyRel_nat _ _).mpr (.zero .refl .refl)⟩
    | .succ ht =>
        have ⟨hΓOk, hΓTy, _, htOk⟩ := interp_hasType hPre hSig ht
        exact ⟨hΓOk, hΓTy, trivial,
          fun hrel => (tyRel_nat _ _).mpr (.succ .refl .refl ((tyRel_nat _ _).mp (htOk hrel)))⟩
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
          fun hrel => (tyRel_sum _ _ _ _).mpr (Or.inl ⟨_, _, .refl, .refl, htOk hrel⟩)⟩
    | .inr hA hB hu =>
        have ⟨hΓOk, hΓTy, hAS⟩ := interp_tyWf hPre hSig hA
        have ⟨_, _, hBS⟩ := interp_tyWf hPre hSig hB
        have ⟨_, _, _, huOk⟩ := interp_hasType hPre hSig hu
        exact ⟨hΓOk, hΓTy, ⟨hAS, hBS⟩,
          fun hrel => (tyRel_sum _ _ _ _).mpr (Or.inr ⟨_, _, .refl, .refl, huOk hrel⟩)⟩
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
          tmEqOk_lam hΓOk (tyStructOk_sound hΓAOk hBS) htOk⟩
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
        exact ⟨hΓOk, hΓTy, hAS, fun hrel => ((tyRel_sigma _ _ _ _).mp (hpOk hrel)).1⟩
    | @HasType.snd _ _ _ _ A B p hp =>
        have ⟨hΓOk, hΓTy, hSigS, hpOk⟩ := interp_hasType hPre hSig hp
        let ⟨_, hBS⟩ := hSigS
        have hfstOk : TermOk S_top Γ (.fst p) A :=
          fun hrel => ((tyRel_sigma _ _ _ _).mp (hpOk hrel)).1
        refine ⟨hΓOk, hΓTy, tyStructOk_tsubst1 hBS hfstOk, fun hrel => ?_⟩
        rw [Ty.tsubst1_eval, ← Ty.tsubst_lift_tsubst1]
        exact ((tyRel_sigma _ _ _ _).mp (hpOk hrel)).2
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
          tmEqOk_papp r hΓOk (tyStructOk_sound (ctxOk_dsubst DSub.shift hΓOk) hAS) hpOk⟩
    | .ann hA ht =>
        have ⟨hΓOk, hΓTy, hAS⟩ := interp_tyWf hPre hSig hA
        have ⟨_, _, _, htOk⟩ := interp_hasType hPre hSig ht
        have hAOk : TyOk S_top Γ A := tyStructOk_sound hΓOk hAS
        refine ⟨hΓOk, hΓTy, hAS, fun hrel => ?_⟩
        have ⟨hAv, _⟩ := hAOk hrel
        exact (hAv.exp0 (Steps.single (.ann _ _)) (Steps.single (.ann _ _))).mpr (htOk hrel)
    | .conv ht hAB =>
        have ⟨hΓOk, hΓTy, _, htOk⟩ := interp_hasType hPre hSig ht
        have ⟨_, _, _, hBS, hEqOk⟩ := interp_tyEq hPre hSig hAB
        exact ⟨hΓOk, hΓTy, hBS, tmEqOk_conv hΓOk htOk hEqOk⟩

  theorem interp_tyEq {S_top S : Sig} (hPre : SigPrefix S S_top) (hSig : SigOk S_top S)
      {d n : Nat} {Γ : Ctx d n} {A B : Ty d n} (h : TyEq S Γ A B) :
      CtxOk S_top Γ ∧ CtxTyOk S_top Γ ∧
      TyStructOk S_top Γ A ∧ TyStructOk S_top Γ B ∧ TyEqOk S_top Γ A B := by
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
    | .sum hA hB =>
        have ⟨hΓOk, hΓTy, hAS, hAS', hAe⟩ := interp_tyEq hPre hSig hA
        have ⟨_, _, hBS, hBS', hBe⟩ := interp_tyEq hPre hSig hB
        exact ⟨hΓOk, hΓTy, ⟨hAS, hBS⟩, ⟨hAS', hBS'⟩, tyEqOk_sum hAe hBe⟩
    | .pi hA hAA' hBB' =>
        have ⟨hΓOk, hΓTy, hAS⟩ := interp_tyWf hPre hSig hA
        have ⟨_, _, _, hAS', hAe⟩ := interp_tyEq hPre hSig hAA'
        have ⟨hΓAOk, _, hBS, hBS', hBe⟩ := interp_tyEq hPre hSig hBB'
        have hCtxEq : CtxEqRel S_top (.snoc Γ _) (.snoc Γ _) :=
          fun {_ _ _ _} => ctxRel_snoc_eq hΓOk hAe
        exact ⟨hΓOk, hΓTy, ⟨hAS, hBS⟩, ⟨hAS', tyStructOk_ctxEq hΓAOk hCtxEq hBS'⟩,
          tyEqOk_pi hΓOk (tyStructOk_sound hΓOk hAS) hAe hBe⟩
    | .sigma hA hAA' hBB' =>
        have ⟨hΓOk, hΓTy, hAS⟩ := interp_tyWf hPre hSig hA
        have ⟨_, _, _, hAS', hAe⟩ := interp_tyEq hPre hSig hAA'
        have ⟨hΓAOk, _, hBS, hBS', hBe⟩ := interp_tyEq hPre hSig hBB'
        have hCtxEq : CtxEqRel S_top (.snoc Γ _) (.snoc Γ _) :=
          fun {_ _ _ _} => ctxRel_snoc_eq hΓOk hAe
        exact ⟨hΓOk, hΓTy, ⟨hAS, hBS⟩, ⟨hAS', tyStructOk_ctxEq hΓAOk hCtxEq hBS'⟩,
          tyEqOk_sigma hΓOk (tyStructOk_sound hΓOk hAS) hAe hBe⟩
    | .pathP hA ha0 ha1 =>
        have ⟨hΓdOk, _, hAS, hAS', hAe⟩ := interp_tyEq hPre hSig hA
        have ⟨hΓOk, hΓTy, hA0S, ha0Ok⟩ := interp_tmEq hPre hSig ha0
        have ⟨_, _, hA1S, ha1Ok⟩ := interp_tmEq hPre hSig ha1
        have hA0Ok : TyOk S_top Γ _ := tyStructOk_sound hΓOk hA0S
        have hA1Ok : TyOk S_top Γ _ := tyStructOk_sound hΓOk hA1S
        exact ⟨hΓOk, hΓTy,
          ⟨hAS, tmEqOk_refl_left hΓOk hA0Ok ha0Ok, tmEqOk_refl_left hΓOk hA1Ok ha1Ok⟩,
          ⟨hAS',
            tmEqOk_conv hΓOk (tmEqOk_refl_right hΓOk hA0Ok ha0Ok) (tyEqOk_dsubst1 hAe .zero),
            tmEqOk_conv hΓOk (tmEqOk_refl_right hΓOk hA1Ok ha1Ok) (tyEqOk_dsubst1 hAe .one)⟩,
          tyEqOk_pathP hΓOk (tyStructOk_sound hΓdOk hAS) hAe ha0Ok ha1Ok⟩

  theorem interp_tmEq {S_top S : Sig} (hPre : SigPrefix S S_top) (hSig : SigOk S_top S)
      {d n : Nat} {Γ : Ctx d n} {t u : Tm d n} {A : Ty d n} (h : TmEq S Γ t u A) :
      CtxOk S_top Γ ∧ CtxTyOk S_top Γ ∧ TyStructOk S_top Γ A ∧ TmEqOk S_top Γ t u A := by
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
    | @TmEq.const_delta _ _ _ _ c0 A0 body0 hΓ hlu =>
        have ⟨hΓOk, hΓTy⟩ := interp_ctxWf hPre hSig hΓ
        have ⟨hAS, body', hkind, hbody'⟩ := hSig c0 ⟨A0, .defDecl body0⟩ hlu
        have hbeq : body' = body0 := by
          rcases hkind with hk | hk
          · injection hk with h; exact h.symm
          · cases hk
        subst hbeq
        have hstep : ∀ {k : Nat}, Step S_top (d := k) (n := 0) (.const c0) body'.closedShift :=
          fun {_} => .const_def (hPre _ _ hlu)
        exact ⟨hΓOk, hΓTy, tyStructOk_closedShift hAS,
          tmEqOk_const_step hstep (tyStructOk_sound ctxOk_nil hAS) hbody'⟩
    | .ann_beta hA ht =>
        have ⟨hΓOk, hΓTy, hAS⟩ := interp_tyWf hPre hSig hA
        have ⟨_, _, _, htOk⟩ := interp_hasType hPre hSig ht
        have hAOk : TyOk S_top Γ A := tyStructOk_sound hΓOk hAS
        refine ⟨hΓOk, hΓTy, hAS, fun hrel => ?_⟩
        have ⟨hAv, _⟩ := hAOk hrel
        exact (hAv.exp0 (Steps.single (.ann _ _)) .refl).mpr (htOk hrel)
    | .unit_eta ht hu =>
        have ⟨hΓOk, hΓTy, _, htOk⟩ := interp_hasType hPre hSig ht
        have ⟨_, _, _, huOk⟩ := interp_hasType hPre hSig hu
        refine ⟨hΓOk, hΓTy, trivial, fun hrel => ?_⟩
        exact (tyRel_unit _ _).mpr
          ⟨((tyRel_unit _ _).mp (htOk (hΓOk.refl_left hrel))).1,
           ((tyRel_unit _ _).mp (huOk (hΓOk.refl_right hrel))).2⟩
    | .boolRec_true hC hu0 _ =>
        have ⟨_, _, _⟩ := interp_tyWf hPre hSig hC
        have ⟨hΓOk, hΓTy, hCT, hu0Ok⟩ := interp_hasType hPre hSig hu0
        have hCOk : TyOk S_top Γ _ := tyStructOk_sound hΓOk hCT
        refine ⟨hΓOk, hΓTy, hCT, fun hrel => ?_⟩
        have ⟨hCv, _⟩ := hCOk hrel
        exact (hCv.exp0 (Steps.single (.boolRec_true _ _ _)) .refl).mpr (hu0Ok hrel)
    | .boolRec_false hC _ hu1 =>
        have ⟨_, _, _⟩ := interp_tyWf hPre hSig hC
        have ⟨hΓOk, hΓTy, hCF, hu1Ok⟩ := interp_hasType hPre hSig hu1
        have hCOk : TyOk S_top Γ _ := tyStructOk_sound hΓOk hCF
        refine ⟨hΓOk, hΓTy, hCF, fun hrel => ?_⟩
        have ⟨hCv, _⟩ := hCOk hrel
        exact (hCv.exp0 (Steps.single (.boolRec_false _ _ _)) .refl).mpr (hu1Ok hrel)
    | .natRec_zero hC hz _ =>
        have ⟨_, _, _⟩ := interp_tyWf hPre hSig hC
        have ⟨hΓOk, hΓTy, hCZ, hzOk⟩ := interp_hasType hPre hSig hz
        have hCOk : TyOk S_top Γ _ := tyStructOk_sound hΓOk hCZ
        refine ⟨hΓOk, hΓTy, hCZ, fun hrel => ?_⟩
        have ⟨hCv, _⟩ := hCOk hrel
        exact (hCv.exp0 (Steps.single (.natRec_zero _ _ _)) .refl).mpr (hzOk hrel)
    | @TmEq.natRec_succ _ _ _ _ C z s t0 hC hz hs ht =>
        have ⟨hΓnOk, _, hCS⟩ := interp_tyWf hPre hSig hC
        have ⟨hΓOk, hΓTy, _, hzOk⟩ := interp_hasType hPre hSig hz
        have ⟨_, _, _, hsOk⟩ := interp_hasType hPre hSig hs
        have ⟨_, _, _, htOk⟩ := interp_hasType hPre hSig ht
        have hCOk : TyOk S_top (.snoc Γ .nat) C := tyStructOk_sound hΓnOk hCS
        have hrecOk : TermOk S_top Γ (.natRec C z s t0) (C.tsubst1 t0) :=
          tmEqOk_natRec hΓOk hCOk hzOk hsOk htOk
        have hstOk : TermOk S_top Γ (.succ t0) .nat :=
          fun hrel => (tyRel_nat _ _).mpr (.succ .refl .refl ((tyRel_nat _ _).mp (htOk hrel)))
        have hCSucc := tyStructOk_tsubst1 hCS hstOk
        refine ⟨hΓOk, hΓTy, hCSucc, fun {k} {ρ} {σ1} {σ2} hrel => ?_⟩
        have ⟨hCv, _⟩ := tyStructOk_sound hΓOk hCSucc hrel
        have hrhs := hsOk (k := k) (ρ := ρ)
          (σ1 := TSub.snoc (TSub.snoc σ1 ((t0.dsubst ρ).tsubst σ1))
            (((Tm.natRec C z s t0).dsubst ρ).tsubst σ1))
          (σ2 := TSub.snoc (TSub.snoc σ2 ((t0.dsubst ρ).tsubst σ2))
            (((Tm.natRec C z s t0).dsubst ρ).tsubst σ2))
          ⟨⟨hrel, htOk hrel⟩, by have hr := hrecOk hrel; rw [Ty.tsubst1_eval] at hr; exact hr⟩
        rw [Ty.natStep_eval] at hrhs
        have hr2 : Tm.tsubst σ2 (Tm.dsubst ρ (s.tsubst2 t0 (Tm.natRec C z s t0))) =
            Tm.tsubst (TSub.snoc (TSub.snoc σ2 ((t0.dsubst ρ).tsubst σ2))
              (((Tm.natRec C z s t0).dsubst ρ).tsubst σ2)) (Tm.dsubst ρ s) := by
          rw [Tm.tsubst2_dsubst, Tm.tsubst2_tsubst, Tm.tsubst_lift2_tsubst2]
        rw [Ty.tsubst1_eval] at hCv ⊢
        rw [hr2]
        exact (hCv.exp0 (by
          have h1 : Step S_top (Tm.tsubst σ1 (Tm.dsubst ρ (.natRec C z s (.succ t0))))
              (((s.dsubst ρ).tsubst (TSub.lift2 σ1)).tsubst2 ((t0.dsubst ρ).tsubst σ1)
                (((Tm.natRec C z s t0).dsubst ρ).tsubst σ1)) := .natRec_succ _ _ _ _
          rw [Tm.tsubst_lift2_tsubst2] at h1
          exact Steps.single h1) .refl).mpr hrhs
    | @TmEq.sumRec_inl _ _ _ _ A0 B0 C u0 v0 a0 hA hB hC hu _ ha =>
        have ⟨hΓOk, hΓTy, _⟩ := interp_tyWf hPre hSig hA
        have ⟨_, _, _⟩ := interp_tyWf hPre hSig hB
        have ⟨_, _, hCS⟩ := interp_tyWf hPre hSig hC
        have ⟨_, _, _, huOk⟩ := interp_hasType hPre hSig hu
        have ⟨_, _, _, haOk⟩ := interp_hasType hPre hSig ha
        have hinlOk : TermOk S_top Γ (.inl a0) (.sum A0 B0) :=
          fun hrel => (tyRel_sum _ _ _ _).mpr (Or.inl ⟨_, _, .refl, .refl, haOk hrel⟩)
        have hCInl := tyStructOk_tsubst1 hCS hinlOk
        refine ⟨hΓOk, hΓTy, hCInl, fun {k} {ρ} {σ1} {σ2} hrel => ?_⟩
        have ⟨hCv, _⟩ := tyStructOk_sound hΓOk hCInl hrel
        have hrhs := huOk (k := k) (ρ := ρ)
          (σ1 := TSub.snoc σ1 ((a0.dsubst ρ).tsubst σ1))
          (σ2 := TSub.snoc σ2 ((a0.dsubst ρ).tsubst σ2)) ⟨hrel, haOk hrel⟩
        rw [Ty.inlSub_eval, ← Tm.tsubst1_eval, ← Tm.tsubst1_eval] at hrhs
        rw [Ty.tsubst1_eval] at hCv ⊢
        exact (hCv.exp0 (by
          have h1 : Step S_top (Tm.tsubst σ1 (Tm.dsubst ρ (.sumRec C u0 v0 (.inl a0))))
              (((u0.dsubst ρ).tsubst (TSub.lift σ1)).tsubst1 ((a0.dsubst ρ).tsubst σ1)) :=
            .sumRec_inl _ _ _ _
          rw [Tm.tsubst_lift_tsubst1, ← Tm.tsubst1_eval] at h1
          exact Steps.single h1) .refl).mpr hrhs
    | @TmEq.sumRec_inr _ _ _ _ A0 B0 C u0 v0 b0 hA hB hC _ hv hb =>
        have ⟨hΓOk, hΓTy, _⟩ := interp_tyWf hPre hSig hA
        have ⟨_, _, _⟩ := interp_tyWf hPre hSig hB
        have ⟨_, _, hCS⟩ := interp_tyWf hPre hSig hC
        have ⟨_, _, _, hvOk⟩ := interp_hasType hPre hSig hv
        have ⟨_, _, _, hbOk⟩ := interp_hasType hPre hSig hb
        have hinrOk : TermOk S_top Γ (.inr b0) (.sum A0 B0) :=
          fun hrel => (tyRel_sum _ _ _ _).mpr (Or.inr ⟨_, _, .refl, .refl, hbOk hrel⟩)
        have hCInr := tyStructOk_tsubst1 hCS hinrOk
        refine ⟨hΓOk, hΓTy, hCInr, fun {k} {ρ} {σ1} {σ2} hrel => ?_⟩
        have ⟨hCv, _⟩ := tyStructOk_sound hΓOk hCInr hrel
        have hrhs := hvOk (k := k) (ρ := ρ)
          (σ1 := TSub.snoc σ1 ((b0.dsubst ρ).tsubst σ1))
          (σ2 := TSub.snoc σ2 ((b0.dsubst ρ).tsubst σ2)) ⟨hrel, hbOk hrel⟩
        rw [Ty.inrSub_eval, ← Tm.tsubst1_eval, ← Tm.tsubst1_eval] at hrhs
        rw [Ty.tsubst1_eval] at hCv ⊢
        exact (hCv.exp0 (by
          have h1 : Step S_top (Tm.tsubst σ1 (Tm.dsubst ρ (.sumRec C u0 v0 (.inr b0))))
              (((v0.dsubst ρ).tsubst (TSub.lift σ1)).tsubst1 ((b0.dsubst ρ).tsubst σ1)) :=
            .sumRec_inr _ _ _ _
          rw [Tm.tsubst_lift_tsubst1, ← Tm.tsubst1_eval] at h1
          exact Steps.single h1) .refl).mpr hrhs
    | @TmEq.pi_beta _ _ _ _ A0 B0 t0 u0 hA ht hu =>
        have ⟨hΓOk, hΓTy, _⟩ := interp_tyWf hPre hSig hA
        have ⟨_, _, hBS, htOk⟩ := interp_hasType hPre hSig ht
        have ⟨_, _, _, huOk⟩ := interp_hasType hPre hSig hu
        have hBuS := tyStructOk_tsubst1 hBS huOk
        refine ⟨hΓOk, hΓTy, hBuS, fun {k} {ρ} {σ1} {σ2} hrel => ?_⟩
        have ⟨hBv, _⟩ := tyStructOk_sound hΓOk hBuS hrel
        have hrhs := htOk (k := k) (ρ := ρ)
          (σ1 := TSub.snoc σ1 ((u0.dsubst ρ).tsubst σ1))
          (σ2 := TSub.snoc σ2 ((u0.dsubst ρ).tsubst σ2)) ⟨hrel, huOk hrel⟩
        rw [← Tm.tsubst1_eval, ← Tm.tsubst1_eval, ← Ty.tsubst1_eval] at hrhs
        exact (hBv.exp0 (by
          have h1 : Step S_top (Tm.tsubst σ1 (Tm.dsubst ρ (.app (.lam A0 t0) u0)))
              (((t0.dsubst ρ).tsubst (TSub.lift σ1)).tsubst1 ((u0.dsubst ρ).tsubst σ1)) :=
            .app_lam _ _ _
          rw [Tm.tsubst_lift_tsubst1, ← Tm.tsubst1_eval] at h1
          exact Steps.single h1) .refl).mpr hrhs
    | .pi_eta hA hf _ happ =>
        have ⟨hΓOk, hΓTy, _, _⟩ := interp_hasType hPre hSig hf
        have ⟨_, _, hPiS, _⟩ := interp_hasType hPre hSig hf
        have ⟨_, _, _, happOk⟩ := interp_tmEq hPre hSig happ
        exact ⟨hΓOk, hΓTy, hPiS, tmEqOk_pi_eta hΓOk happOk⟩
    | .sigma_fst_beta hA _ ht _ =>
        have ⟨hΓOk, hΓTy, hAS⟩ := interp_tyWf hPre hSig hA
        have ⟨_, _, _, htOk⟩ := interp_hasType hPre hSig ht
        refine ⟨hΓOk, hΓTy, hAS, fun hrel => ?_⟩
        have ⟨hAv, _⟩ := tyStructOk_sound hΓOk hAS hrel
        exact (hAv.exp0 (Steps.single (.fst_pair _ _)) .refl).mpr (htOk hrel)
    | .sigma_snd_beta _ _ _ hu =>
        have ⟨hΓOk, hΓTy, hBtS, huOk⟩ := interp_hasType hPre hSig hu
        refine ⟨hΓOk, hΓTy, hBtS, fun hrel => ?_⟩
        have ⟨hBv, _⟩ := tyStructOk_sound hΓOk hBtS hrel
        exact (hBv.exp0 (Steps.single (.snd_pair _ _)) .refl).mpr (huOk hrel)
    | .sigma_eta hp _ hfst hsnd =>
        have ⟨hΓOk, hΓTy, hSigS, _⟩ := interp_hasType hPre hSig hp
        have ⟨_, _, _, hfstOk⟩ := interp_tmEq hPre hSig hfst
        have ⟨_, _, _, hsndOk⟩ := interp_tmEq hPre hSig hsnd
        refine ⟨hΓOk, hΓTy, hSigS, fun hrel => ?_⟩
        simp only [Ty.dsubst, Ty.tsubst, tyRel_sigma]
        have hs := hsndOk hrel
        rw [Ty.tsubst1_eval, ← Ty.tsubst_lift_tsubst1] at hs
        exact ⟨hfstOk hrel, hs⟩
    | @TmEq.papp_plam _ _ _ _ A0 t0 _ _ r hA ht _ _ =>
        have ⟨_, _, hAS⟩ := interp_tyWf hPre hSig hA
        have ⟨hΓdOk, _, _, htOk⟩ := interp_hasType hPre hSig ht
        have hΓOk : CtxOk S_top Γ := by
          have h := ctxOk_dsubst (DSub.single r) hΓdOk
          simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id] at h
          exact h
        have hΓTy : CtxTyOk S_top Γ := by
          intro x
          have h := (interp_tyWf hPre hSig hA).2.1 x
          have h' := tyStructOk_dsubst (DSub.single r) h
          rw [Ctx.lookup_dsubst] at h'
          simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id,
            Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id] at h'
          exact h'
        have hArS := tyStructOk_dsubst1 hAS r
        have htrOk : TermOk S_top Γ (t0.dsubst1 r) (A0.dsubst1 r) := tmEqOk_dsubst1 htOk r
        refine ⟨hΓOk, hΓTy, hArS, fun {k} {ρ} {σ1} {σ2} hrel => ?_⟩
        have ⟨hAv, _⟩ := tyStructOk_sound hΓOk hArS hrel
        have hs1 : Steps S_top (Tm.tsubst σ1 (Tm.dsubst ρ (.papp (.plam t0) r)))
            (Tm.tsubst σ1 (Tm.dsubst ρ (t0.dsubst1 r))) := by
          have hs : Step S_top (Tm.tsubst σ1 (Tm.dsubst ρ (.papp (.plam t0) r)))
              ((Tm.tsubst (TSub.dshift σ1) (Tm.dsubst (DSub.lift ρ) t0)).dsubst1 (r.subst ρ)) :=
            .papp_plam _ _
          rw [← Tm.dsubst1_eval] at hs
          exact Steps.single hs
        exact (hAv.exp0 hs1 .refl).mpr (htrOk hrel)
    | .papp_zero hp =>
        have ⟨hΓOk, hΓTy, hPS, hpOk⟩ := interp_hasType hPre hSig hp
        let ⟨hAS, _, _⟩ := hPS
        refine ⟨hΓOk, hΓTy, tyStructOk_dsubst1 hAS .zero, fun hrel => ?_⟩
        have hpr := hpOk hrel
        simp only [Ty.dsubst, Ty.tsubst, tyRel_pathP] at hpr
        have ha0Ok := hPS.2.1 hrel
        have ⟨hA0v, _⟩ := tyStructOk_sound hΓOk (tyStructOk_dsubst1 hAS .zero) hrel
        rw [Ty.dsubst1_eval] at hA0v ha0Ok ⊢
        exact hA0v.trans0 hpr.2.1 ha0Ok
    | .papp_one hp =>
        have ⟨hΓOk, hΓTy, hPS, hpOk⟩ := interp_hasType hPre hSig hp
        let ⟨hAS, _, _⟩ := hPS
        refine ⟨hΓOk, hΓTy, tyStructOk_dsubst1 hAS .one, fun hrel => ?_⟩
        have hpr := hpOk hrel
        simp only [Ty.dsubst, Ty.tsubst, tyRel_pathP] at hpr
        have ha1Ok := hPS.2.2 hrel
        have ⟨hA1v, _⟩ := tyStructOk_sound hΓOk (tyStructOk_dsubst1 hAS .one) hrel
        rw [Ty.dsubst1_eval] at hA1v ha1Ok ⊢
        exact hA1v.trans0 hpr.2.2 ha1Ok
    | .pathP_eta hp _ happ =>
        have ⟨hΓOk, hΓTy, hPS, hpOk⟩ := interp_hasType hPre hSig hp
        have ⟨_, _, _, happOk⟩ := interp_tmEq hPre hSig happ
        exact ⟨hΓOk, hΓTy, hPS, tmEqOk_pathP_eta hΓOk hpOk happOk⟩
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
          fun hrel => (tyRel_nat _ _).mpr (.succ .refl .refl ((tyRel_nat _ _).mp (htOk hrel)))⟩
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
          fun hrel => (tyRel_sum _ _ _ _).mpr (Or.inl ⟨_, _, .refl, .refl, htOk hrel⟩)⟩
    | .inr_cong hA hB hu =>
        have ⟨hΓOk, hΓTy, hAS⟩ := interp_tyWf hPre hSig hA
        have ⟨_, _, hBS⟩ := interp_tyWf hPre hSig hB
        have ⟨_, _, _, huOk⟩ := interp_tmEq hPre hSig hu
        exact ⟨hΓOk, hΓTy, ⟨hAS, hBS⟩,
          fun hrel => (tyRel_sum _ _ _ _).mpr (Or.inr ⟨_, _, .refl, .refl, huOk hrel⟩)⟩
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
        exact ⟨hΓOk, hΓTy, ⟨hAS, hBS⟩,
          tmEqOk_lam hΓOk (tyStructOk_sound hΓAOk hBS) htOk⟩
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
        exact ⟨hΓOk, hΓTy, hAS, fun hrel => ((tyRel_sigma _ _ _ _).mp (hpOk hrel)).1⟩
    | @TmEq.snd_cong _ _ _ _ A0 B0 p0 p0' hp =>
        have ⟨hΓOk, hΓTy, hSigS, hpOk⟩ := interp_tmEq hPre hSig hp
        let ⟨hAS, hBS⟩ := hSigS
        have hfstEq : TmEqOk S_top Γ (.fst p0) (.fst p0') A0 :=
          fun hrel => ((tyRel_sigma _ _ _ _).mp (hpOk hrel)).1
        refine ⟨hΓOk, hΓTy,
          tyStructOk_tsubst1 hBS (tmEqOk_refl_left hΓOk (tyStructOk_sound hΓOk hAS) hfstEq),
          fun hrel => ?_⟩
        rw [Ty.tsubst1_eval, ← Ty.tsubst_lift_tsubst1]
        exact ((tyRel_sigma _ _ _ _).mp (hpOk hrel)).2
    | .plam_cong hA ht h0 h1 =>
        have ⟨hΓdOk, _, hAS⟩ := interp_tyWf hPre hSig hA
        have ⟨_, _, _, htOk⟩ := interp_tmEq hPre hSig ht
        have ⟨hΓOk, hΓTy, hA0S, h0Ok⟩ := interp_tmEq hPre hSig h0
        have ⟨_, _, hA1S, h1Ok⟩ := interp_tmEq hPre hSig h1
        exact ⟨hΓOk, hΓTy,
          ⟨hAS, tmEqOk_refl_right hΓOk (tyStructOk_sound hΓOk hA0S) h0Ok,
                tmEqOk_refl_right hΓOk (tyStructOk_sound hΓOk hA1S) h1Ok⟩,
          tmEqOk_plam hΓOk (tyStructOk_sound hΓdOk hAS) htOk h0Ok h1Ok⟩
    | .papp_cong r hp =>
        have ⟨hΓOk, hΓTy, hPS, hpOk⟩ := interp_tmEq hPre hSig hp
        let ⟨hAS, _, _⟩ := hPS
        exact ⟨hΓOk, hΓTy, tyStructOk_dsubst1 hAS r,
          tmEqOk_papp r hΓOk (tyStructOk_sound (ctxOk_dsubst DSub.shift hΓOk) hAS) hpOk⟩
    | .ann_cong _ ht =>
        have ⟨hΓOk, hΓTy, hAS, htOk⟩ := interp_tmEq hPre hSig ht
        have hAOk : TyOk S_top Γ A := tyStructOk_sound hΓOk hAS
        refine ⟨hΓOk, hΓTy, hAS, fun hrel => ?_⟩
        have ⟨hAv, _⟩ := hAOk hrel
        exact (hAv.exp0 (Steps.single (.ann _ _)) (Steps.single (.ann _ _))).mpr (htOk hrel)
end

/-! ## 4. Global Signature Soundness (`sigWf_ok`, `sigWf_sound`) -/

theorem sigWf_ok {S_top : Sig} :
    ∀ {S : Sig}, AssumptionFree S → SigWf S → SigPrefix S S_top → SigOk S_top S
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

theorem sigWf_sound {S : Sig} (hAF : AssumptionFree S) (hSig : SigWf S) : SigOk S S :=
  sigWf_ok hAF hSig (SigPrefix.refl S)

end Feijoa.Model
