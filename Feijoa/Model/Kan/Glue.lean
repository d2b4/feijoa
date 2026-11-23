import Feijoa.Model.Kan.PiSigmaPath

/-!
# Kan Composition for `Glue` Types — Angiuli et al. §2.11 (`Feijoa.Model.Kan.Glue`)
-/

namespace Feijoa.Model

open Feijoa.Syntax
open Feijoa.Rules

/-! ## 5. Kan Composition for `Glue` (Angiuli et al. §2.11) -/

/-- Direct `KanTy` wrapper for `.pathP A1 a0 a1 ~ .pathP A2 b0 b1`. -/
theorem kanTy_pathP_direct {S : Sig} {l d : Nat} {A1 A2 : Ty (d + 1) 0} {a0 a1 b0 b1 : Tm d 0}
    {RA : CubPer (d + 1)}
    (hA : SemTyAt S l A1 A2 RA) (hKanA : KanTy S l A1 A2 RA)
    (h0 : RA.rel (DSub.single .zero) a0 b0) (h1 : RA.rel (DSub.single .one) a1 b1) :
    KanTy S l (.pathP A1 a0 a1) (.pathP A2 b0 b1) (PathPPer RA a0 a1) := by
  have hAv := semTyAt_valid hA
  exact fun {_} => kanTy_pathP hA hKanA fun ψ => by
    have hd0 : DSub.comp ψ (DSub.single .zero) = dsubExt ψ .zero := by
      have := dsubExt_comp ψ DSub.id .zero
      simpa only [dsubExt_id, DSub.comp_id, Dim.subst] using this
    have hd1 : DSub.comp ψ (DSub.single .one) = dsubExt ψ .one := by
      have := dsubExt_comp ψ DSub.id .one
      simpa only [dsubExt_id, DSub.comp_id, Dim.subst] using this
    have h0ψ : RA.rel (dsubExt ψ .zero) (a0.dsubst ψ) (b0.dsubst ψ) := by
      have hr := hAv.res ψ h0; rwa [hd0] at hr
    have h1ψ : RA.rel (dsubExt ψ .one) (a1.dsubst ψ) (b1.dsubst ψ) := by
      have hr := hAv.res ψ h1; rwa [hd1] at hr
    exact ⟨A1.dsubst (DSub.lift ψ), A2.dsubst (DSub.lift ψ),
      a0.dsubst ψ, a1.dsubst ψ, b0.dsubst ψ, b1.dsubst ψ,
      .refl, .refl,
      semTyAt_dsubst (DSub.lift ψ) (semTyAt_refl_left hA),
      semTyAt_dsubst (DSub.lift ψ) (semTyAt_refl_right hA),
      hAv.refl_left h0ψ, hAv.sym h0ψ, hAv.refl_left h1ψ, hAv.sym h1ψ⟩

/-- Direct `KanTy` wrapper for `.sigma A1 B1 ~ .sigma A2 B2`. -/
theorem kanTy_sigma_direct {S : Sig} {l d : Nat} {A1 A2 : Ty d 0} {B1 B2 : Ty d 1}
    {RA : CubPer d} {RB : FamPer d}
    (hA : SemTyAt S l A1 A2 RA)
    (hB : ∀ {k : Nat} (ψ : DSub k d) {a1 a2 : Tm k 0}, RA.rel ψ a1 a2 →
      SemTyAt S l ((B1.dsubst ψ).tsubst1 a1) ((B2.dsubst ψ).tsubst1 a2) (RB.at ψ a1))
    (hKanA : KanTy S l A1 A2 RA)
    (hKanB : ∀ {k : Nat} (ψ : DSub k d) {a1 a2 : Tm k 0}, RA.rel ψ a1 a2 →
      KanTy S l ((B1.dsubst ψ).tsubst1 a1) ((B2.dsubst ψ).tsubst1 a2) (RB.at ψ a1)) :
    KanTy S l (.sigma A1 B1) (.sigma A2 B2) (SigmaPer RA RB) :=
  kanTy_sigma hA hB hKanA hKanB fun ψ =>
    ⟨A1.dsubst ψ, A2.dsubst ψ, B1.dsubst ψ, B2.dsubst ψ, .refl, .refl,
      semTyAt_dsubst ψ (semTyAt_refl_left hA), semTyAt_dsubst ψ (semTyAt_refl_right hA),
      fun {_} τ {a} ha => by
        rw [CubPer.res_rel] at ha
        simpa only [Ty.dsubst_comp, FamPer.res_at] using semTyAt_refl_left (hB (DSub.comp τ ψ) ha),
      fun {_} τ {a} ha => by
        rw [CubPer.res_rel] at ha
        simpa only [Ty.dsubst_comp, FamPer.res_at] using semTyAt_refl_right (hB (DSub.comp τ ψ) ha)⟩

private theorem ty_dshift_tshift_tsubst1_k {k d : Nat} (ψ : DSub k d) (A : Ty d 0) (u : Tm k 0) :
    (A.dshift.tshift.dsubst (DSub.lift ψ)).tsubst (TSub.dshift (TSub.single u)) = (A.dsubst ψ).dshift := by
  rw [Ty.tshift, Ty.dsubst_tren_comm, Ty.tsubst_tren]
  have h0 : (fun x : Fin 0 => TSub.dshift (TSub.single u) (TRen.shift x)) = TSub.id := by
    funext x; exact Fin.elim0 x
  rw [h0, Ty.tsubst_id, ← Ty.dshift_dsubst]

theorem tm_tshift_dsubst_tsubst1_k {k d : Nat} (ψ : DSub k d) (t : Tm d 0) (u : Tm k 0) :
    (t.tshift.dsubst ψ).tsubst1 u = t.dsubst ψ := by
  rw [Tm.tshift, Tm.dsubst_tren_comm, ← Tm.tshift, Tm.tsubst1_tshift]

/-- `hfiber T B fn b` is `KanTy` whenever `T` and `B` are `KanTy`. -/
theorem kanTy_hfiber {S : Sig} {l d : Nat} {T1 T2 B1 B2 : Ty d 0} {fn1 fn2 b1 b2 : Tm d 0}
    {RT RB : CubPer d}
    (hT : SemTyAt S l T1 T2 RT) (hB : SemTyAt S l B1 B2 RB)
    (hKanT : KanTy S l T1 T2 RT) (hKanB : KanTy S l B1 B2 RB)
    (hfn : (PiPer RT ⟨fun {_} ψ _ t1 t2 => RB.rel ψ t1 t2⟩).rel DSub.id fn1 fn2)
    (hb : RB.rel DSub.id b1 b2) :
    KanTy S l (hfiber T1 B1 fn1 b1) (hfiber T2 B2 fn2 b2) (HfiberPer RT RB fn1 b1) := by
  have hBv := semTyAt_valid hB
  have hAt : ∀ {k : Nat} (ψ : DSub k d) (a1 : Tm k 0),
      (FamPer.mk fun {_} ψ x t1 t2 =>
        (PathPPer (RB.res ψ).dshift (.app (fn1.dsubst ψ) x) (b1.dsubst ψ)).rel DSub.id t1 t2).at ψ a1 =
      PathPPer (RB.res ψ).dshift (.app (fn1.dsubst ψ) a1) (b1.dsubst ψ) := by
    intro k ψ a1
    ext m τ p1 p2
    simp only [FamPer.at_rel, PathPPer, CubPer.res_rel, DSub.comp_assoc, dsubExt_shift,
      Tm.dsubst_comp, DSub.comp_id, DSub.id_comp, Tm.dsubst_id, Tm.dsubst]
  have hsub : ∀ {k : Nat} (ψ : DSub k d) (B : Ty d 0) (fn b : Tm d 0) (a : Tm k 0),
      ((Ty.pathP B.dshift.tshift (.app fn.tshift (.var 0)) b.tshift).dsubst ψ).tsubst1 a =
      .pathP (B.dsubst ψ).dshift (.app (fn.dsubst ψ) a) (b.dsubst ψ) := by
    intro k ψ B fn b a
    simp only [Ty.dsubst, Tm.dsubst, Ty.tsubst1, Ty.tsubst, Tm.tsubst, TSub.single, Fin.cases_zero]
    rw [ty_dshift_tshift_tsubst1_k, ← Tm.tsubst1, ← Tm.tsubst1,
      tm_tshift_dsubst_tsubst1_k, tm_tshift_dsubst_tsubst1_k]
  exact fun {_} => kanTy_sigma_direct hT (fun {k} ψ {a1 a2} ha => by
    rw [hAt, hsub ψ B1 fn1 b1 a1, hsub ψ B2 fn2 b2 a2]
    have happ : RB.rel ψ (.app (fn1.dsubst ψ) a1) (.app (fn2.dsubst ψ) a2) := by
      have h := hfn ψ a1 a2 (by rwa [DSub.comp_id]); rwa [DSub.comp_id] at h
    have hbψ : RB.rel ψ (b1.dsubst ψ) (b2.dsubst ψ) := by
      simpa only [DSub.comp_id] using hBv.res ψ hb
    exact semTyAt_pathP (semTyAt_dsubst DSub.shift (semTyAt_dsubst ψ hB))
      (by simpa only [CubPer.res_rel, DSub.single_shift, DSub.id_comp] using happ)
      (by simpa only [CubPer.res_rel, DSub.single_shift, DSub.id_comp] using hbψ))
    hKanT (fun {k} ψ {a1 a2} ha => by
    rw [hAt, hsub ψ B1 fn1 b1 a1, hsub ψ B2 fn2 b2 a2]
    have happ : RB.rel ψ (.app (fn1.dsubst ψ) a1) (.app (fn2.dsubst ψ) a2) := by
      have h := hfn ψ a1 a2 (by rwa [DSub.comp_id]); rwa [DSub.comp_id] at h
    have hbψ : RB.rel ψ (b1.dsubst ψ) (b2.dsubst ψ) := by
      simpa only [DSub.comp_id] using hBv.res ψ hb
    exact fun {_} => kanTy_pathP_direct (semTyAt_dsubst DSub.shift (semTyAt_dsubst ψ hB))
      (kanTy_dsubst DSub.shift (kanTy_dsubst ψ hKanB))
      (by simpa only [CubPer.res_rel, DSub.single_shift, DSub.id_comp] using happ)
      (by simpa only [CubPer.res_rel, DSub.single_shift, DSub.id_comp] using hbψ))

/-- Semantic `glueToFiber`: on a face where `α1` holds and `unglue g ~ b`,
    `glueToFiber α f B g` lands in `HfiberPer RT RB fn b`. -/
theorem glueToFiber_ok {S : Sig} {k : Nat} {RT RB : CubPer k}
    (hTv : PerValid S RT) (hBv : PerValid S RB)
    {α1 α2 : Cof k} {f1 f2 g1 g2 b1 b2 : Tm k 0} {B1 B2 : Ty k 0}
    (hα1 : CofSat DSub.id α1)
    (hfn : (PiPer RT ⟨fun {_} ψ _ t1 t2 => RB.rel ψ t1 t2⟩).rel DSub.id (.fst f1) (.fst f2))
    (hg : RT.rel DSub.id g1 g2)
    (hu1 : RB.rel DSub.id (.unglue α1 f1 B1 g1) b1)
    (hu2 : RB.rel DSub.id (.unglue α2 f2 B2 g2) b2)
    (hb : RB.rel DSub.id b1 b2) :
    (HfiberPer RT RB (.fst f1) b1).rel DSub.id (glueToFiber α1 f1 B1 g1) (glueToFiber α2 f2 B2 g2) := by
  have hAt : ∀ {m : Nat} (ψ : DSub m k) (a1 : Tm m 0),
      (FamPer.mk fun {_} ψ x t1 t2 =>
        (PathPPer (RB.res ψ).dshift (.app ((Tm.fst f1).dsubst ψ) x) (b1.dsubst ψ)).rel DSub.id t1 t2).at ψ a1 =
      PathPPer (RB.res ψ).dshift (.app ((Tm.fst f1).dsubst ψ) a1) (b1.dsubst ψ) := by
    intro m ψ a1
    ext p τ p1 p2
    simp only [FamPer.at_rel, PathPPer, CubPer.res_rel, DSub.comp_assoc, dsubExt_shift,
      Tm.dsubst_comp, DSub.comp_id, DSub.id_comp, Tm.dsubst_id, Tm.dsubst]
  have hBeq : ∀ {m : Nat} {ψ : DSub m k} {a1 a2 : Tm m 0}, RT.rel ψ a1 a2 →
      (FamPer.mk fun {_} ψ x t1 t2 =>
        (PathPPer (RB.res ψ).dshift (.app ((Tm.fst f1).dsubst ψ) x) (b1.dsubst ψ)).rel DSub.id t1 t2).at ψ a1 =
      (FamPer.mk fun {_} ψ x t1 t2 =>
        (PathPPer (RB.res ψ).dshift (.app ((Tm.fst f1).dsubst ψ) x) (b1.dsubst ψ)).rel DSub.id t1 t2).at ψ a2 := by
    intro m ψ a1 a2 ha
    rw [hAt, hAt]
    have h1 := hfn ψ a1 a1 (by simpa only [DSub.comp_id] using hTv.refl_left ha)
    have h2 := hfn ψ a2 a1 (by simpa only [DSub.comp_id] using hTv.sym ha)
    rw [DSub.comp_id] at h1 h2
    exact pathPPer_eq_left ((hBv.res_valid ψ).res_valid DSub.shift)
      (by simpa only [CubPer.res_rel, DSub.single_shift, DSub.id_comp, Tm.dsubst] using hBv.trans h1 (hBv.sym h2))
  have hBv' : ∀ {m : Nat} {ψ : DSub m k} {a1 a2 : Tm m 0}, RT.rel ψ a1 a2 →
      PerValid S ((FamPer.mk fun {_} ψ x t1 t2 =>
        (PathPPer (RB.res ψ).dshift (.app ((Tm.fst f1).dsubst ψ) x) (b1.dsubst ψ)).rel DSub.id t1 t2).at ψ a1) := by
    intro m ψ a1 _ _
    rw [hAt]
    exact perValid_pathP ((hBv.res_valid ψ).res_valid DSub.shift)
  refine pair_ok hTv hBv' hBeq hg ?_
  have hu12 : RB.rel DSub.id (.unglue α1 f1 B1 g1) (.unglue α2 f2 B2 g2) :=
    hBv.trans hu1 (hBv.trans hb (hBv.sym hu2))
  have happ1 : RB.rel DSub.id (.app (.fst f1) g1) (.app (.fst f1) g1) := by
    have h1 := hfn DSub.id g1 g2 (by simpa only [DSub.comp_id] using hg)
    rw [DSub.comp_id, Tm.dsubst_id] at h1
    exact hBv.refl_left h1
  have huFace : RB.rel DSub.id (.unglue α1 f1 B1 g1) (.app (.fst f1) g1) :=
    unglue_face_eq hBv hα1 happ1
  have hPath : (PathPPer (RB.res DSub.id).dshift (.app (.fst f1) g1) b1).rel DSub.id
      (.plam (Tm.unglue α1 f1 B1 g1).dshift) (.plam (Tm.unglue α2 f2 B2 g2).dshift) := by
    refine plam_ok ((hBv.res_valid DSub.id).res_valid DSub.shift) ?_ ?_ ?_
    · simpa only [CubPer.res_rel, DSub.lift_id, DSub.comp_id, DSub.id_comp, Tm.dshift] using hBv.res DSub.shift hu12
    · simpa only [CubPer.res_rel, dsubExt_id, DSub.single_shift, DSub.id_comp, Tm.dsubst1_dshift,
        Tm.dsubst_id] using huFace
    · simpa only [CubPer.res_rel, dsubExt_id, DSub.single_shift, DSub.id_comp, Tm.dsubst1_dshift,
        Tm.dsubst_id] using hu1
  rw [hAt]
  simpa only [Tm.dsubst_id] using hPath

/-- Semantic `contrExtend`: extending a partial element in a contractible Kan type. -/
theorem contrExtend_ok {S : Sig} {l k : Nat} {A1 A2 : Ty k 0} {RA : CubPer k}
    (hA : SemTyAt S l A1 A2 RA) (hKanA : KanTy S l A1 A2 RA)
    {contr1 contr2 x1 x2 : Tm k 0} {β1 β2 : Cof k}
    (hcontr : (IsContrPer RA).rel DSub.id contr1 contr2)
    (hβ : ∀ {m : Nat} (τ : DSub m k), CofSat τ β1 ↔ CofSat τ β2)
    (hx : ∀ {m : Nat} (τ : DSub m k), CofSat τ β1 → RA.rel τ (x1.dsubst τ) (x2.dsubst τ)) :
    RA.rel DSub.id (contrExtend A1 contr1 β1 x1) (contrExtend A2 contr2 β2 x2) := by
  have hAv := semTyAt_valid hA
  have h0 := hKanA DSub.shift
    (semTyAt_dsubst DSub.shift (semTyAt_refl_left hA))
    (semTyAt_dsubst DSub.shift (semTyAt_refl_right hA))
    .zero .one β1 β2
    (.papp (.app (Tm.snd contr1).dshift x1.dshift) (.var 0))
    (.papp (.app (Tm.snd contr2).dshift x2.dshift) (.var 0))
    (.fst contr1) (.fst contr2)
    hβ ?_ ?_ ?_
  · simpa only [contrExtend, DSub.single_shift] using h0
  · intro m τ hτ
    have hxp := hx τ hτ
    have hp := hcontr.2 τ (x1.dsubst τ) (x2.dsubst τ) (by simpa only [CubPer.res_rel, DSub.comp_id] using hxp)
    have hpa := hp.1 DSub.shift (.var 0)
    simp only [CubPer.res_rel, DSub.comp_id, dsubExt_shift] at hpa
    rw [← dsub_lift_comp_shift] at hpa
    simpa only [Tm.dsubst, Tm.dshift, Tm.dsubst_comp, dsub_lift_comp_shift, Dim.subst_var,
      DSub.lift, Fin.cases_zero] using hpa
  · simpa only [DSub.single_shift] using hcontr.1
  · intro m τ hτ
    have hxp := hx τ hτ
    have hp := hcontr.2 τ (x1.dsubst τ) (x2.dsubst τ) (by simpa only [CubPer.res_rel, DSub.comp_id] using hxp)
    have hp0 := hp.2.1
    simp only [CubPer.res_rel, dsubExt_id, DSub.comp_id, DSub.id_comp, DSub.single_shift,
      Tm.dsubst_id] at hp0
    have hsub : DSub.comp τ (DSub.comp (DSub.single .zero) DSub.shift) = τ := by
      rw [DSub.single_shift, DSub.comp_id]
    rw [hsub]
    simpa only [Tm.dsubst1, Tm.dsubst, Tm.dshift, Tm.dsubst_comp, DSub.single_shift, Tm.dsubst_id,
      Dim.subst_var, DSub.single, Fin.cases_zero, Dim.subst_zero] using hp0

/-- Boundary equation for `contrExtend`: when `CofSat DSub.id β1`, `contrExtend A1 contr1 β1 x1 ~ x1`. -/
theorem contrExtend_face_eq {S : Sig} {k : Nat} {RA : CubPer k} (hAv : PerValid S RA)
    {A1 : Ty k 0} {contr1 x1 : Tm k 0} {β1 : Cof k}
    (hβ : CofSat DSub.id β1)
    (hcontr : (IsContrPer RA).rel DSub.id contr1 contr1)
    (hx : RA.rel DSub.id x1 x1) :
    RA.rel DSub.id (contrExtend A1 contr1 β1 x1) x1 := by
  have hp := hcontr.2 DSub.id x1 x1 (by simpa only [CubPer.res_rel, DSub.comp_id] using hx)
  have hp1 := hp.2.2
  simp only [CubPer.res_rel, dsubExt_id, DSub.comp_id, DSub.single_shift, Tm.dsubst_id] at hp1
  have h1 : ((Tm.papp (.app (Tm.snd contr1).dshift x1.dshift) (.var 0)).dsubst1 .one) =
      .papp (.app (.snd contr1) x1) .one := by
    simp only [Tm.dsubst1, Tm.dsubst, Tm.dshift, Tm.dsubst_comp, DSub.single_shift,
      Tm.dsubst_id, Dim.subst_var, DSub.single, Fin.cases_zero]
  have hCom := com_face_eq (hAv.res_valid DSub.shift)
    (A := A1.dshift) (r := .zero) (r' := .one) (φ := β1)
    (t := .papp (.app (Tm.snd contr1).dshift x1.dshift) (.var 0)) (b := .fst contr1)
    hβ
    (by
      rw [h1]
      show RA.rel (DSub.comp (DSub.single .one) DSub.shift) _ _
      rw [DSub.single_shift]
      exact hAv.refl_left hp1)
    (fun _ h01 => by cases h01)
  rw [h1] at hCom
  simp only [CubPer.res_rel, DSub.single_shift] at hCom
  exact hAv.trans hCom hp1

/-- Semantic `wglue`: constructs an adjusted `Glue` element agreeing on `α` and `β`. -/
theorem wglue_ok {S : Sig} {l k : Nat} {φ_ref : Cof k} {e_ref : Tm k 0} {RT RB : CubPer k}
    (hTv : ∀ {m : Nat} {τ : DSub m k}, CofSat τ φ_ref → PerValid S (RT.res τ))
    {B1 B2 : Ty k 0} (hB : SemTyAt S l B1 B2 RB) (hKanB : KanTy S l B1 B2 RB)
    {α1 α2 β1 β2 : Cof k} {T1 T2 : Ty k 0} {f1 f2 h1 h2 b1 b2 g1 g2 : Tm k 0}
    (hφ1 : ∀ {m : Nat} (τ : DSub m k), CofSat τ α1 ↔ CofSat τ φ_ref)
    (hφ2 : ∀ {m : Nat} (τ : DSub m k), CofSat τ α2 ↔ CofSat τ φ_ref)
    (he1 : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ_ref →
      (EquivPer (RT.res τ) (RB.res τ)).rel DSub.id (f1.dsubst τ) (e_ref.dsubst τ))
    (hh : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ_ref →
      (HfiberPer (RT.res τ) (RB.res τ) (.fst (e_ref.dsubst τ)) (b1.dsubst τ)).rel DSub.id
        (h1.dsubst τ) (h2.dsubst τ))
    (hb : RB.rel DSub.id b1 b2)
    (hβ : ∀ {m : Nat} (τ : DSub m k), CofSat τ β1 ↔ CofSat τ β2)
    (hOverlap1 : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ_ref → CofSat τ β1 →
      (HfiberPer (RT.res τ) (RB.res τ) (.fst (e_ref.dsubst τ)) (b1.dsubst τ)).rel DSub.id
        (h1.dsubst τ) (glueToFiber (α1.dsubst τ) (f1.dsubst τ) (B1.dsubst τ) (g1.dsubst τ)))
    (hgb1 : ∀ {m : Nat} (τ : DSub m k), CofSat τ β1 →
      RB.rel τ ((Tm.unglue α1 f1 B1 g1).dsubst τ) (b1.dsubst τ))
    (hgb2 : ∀ {m : Nat} (τ : DSub m k), CofSat τ β1 →
      RB.rel τ ((Tm.unglue α2 f2 B2 g2).dsubst τ) (b2.dsubst τ)) :
    (GluePer φ_ref e_ref RT RB).rel DSub.id
      (wglue α1 T1 f1 B1 h1 b1 β1 g1) (wglue α2 T2 f2 B2 h2 b2 β2 g2) := by
  have hBv := semTyAt_valid hB
  let tube1 : Tm (k + 1) 0 :=
    .split α1.dshift (.papp (Tm.snd h1).dshift (.var 0)) β1.dshift (Tm.unglue α1 f1 B1 g1).dshift
  let tube2 : Tm (k + 1) 0 :=
    .split α2.dshift (.papp (Tm.snd h2).dshift (.var 0)) β2.dshift (Tm.unglue α2 f2 B2 g2).dshift
  let base1 : Tm k 0 := .com B1.dshift .one .zero (.cor α1 β1) tube1 b1
  let base2 : Tm k 0 := .com B2.dshift .one .zero (.cor α2 β2) tube2 b2
  -- Helper: overlap between `papp (snd h1) r` and `unglue α1 f1 B1 g1` on `α1 ∧ β1`
  have hOvPath : ∀ {m : Nat} (τ : DSub m k) (r : Dim m),
      CofSat τ φ_ref → CofSat τ β1 →
      RB.rel τ (.papp (.snd (h1.dsubst τ)) r) ((Tm.unglue α1 f1 B1 g1).dsubst τ) := by
    intro m τ r hτα hτβ
    have hov := hOverlap1 τ hτα hτβ
    have hp := hov.2.1 DSub.id r
    simp only [CubPer.res_rel, dsubExt_shift, DSub.comp_id, DSub.id_comp, Tm.dsubst_id,
      glueToFiber] at hp
    have hSnd : RB.rel τ (.papp (.snd (.pair (g1.dsubst τ) (.plam ((Tm.unglue α1 f1 B1 g1).dsubst τ).dshift))) r)
        ((Tm.unglue α1 f1 B1 g1).dsubst τ) := by
      have huR : RB.rel τ ((Tm.unglue α1 f1 B1 g1).dsubst τ) ((Tm.unglue α1 f1 B1 g1).dsubst τ) :=
        hBv.refl_left (hgb1 τ hτβ)
      refine hBv.coh_exp_step_left huR (fun ρ => ?_)
      simp only [Tm.dsubst]
      have hs1 : Steps S (.papp (.snd (.pair ((g1.dsubst τ).dsubst ρ) (.plam (((Tm.unglue α1 f1 B1 g1).dsubst τ).dshift.dsubst (DSub.lift ρ))))) (r.subst ρ))
          (.papp (.plam (((Tm.unglue α1 f1 B1 g1).dsubst τ).dshift.dsubst (DSub.lift ρ))) (r.subst ρ)) :=
        Steps.single (Step.papp_step (Step.snd_pair _ _))
      have hs2 : Steps S (.papp (.plam (((Tm.unglue α1 f1 B1 g1).dsubst τ).dshift.dsubst (DSub.lift ρ))) (r.subst ρ))
          ((((Tm.unglue α1 f1 B1 g1).dsubst τ).dshift.dsubst (DSub.lift ρ)).dsubst1 (r.subst ρ)) :=
        Steps.single (Step.papp_plam _ _)
      have heq : ((((Tm.unglue α1 f1 B1 g1).dsubst τ).dshift.dsubst (DSub.lift ρ)).dsubst1 (r.subst ρ)) =
          ((Tm.unglue α1 f1 B1 g1).dsubst τ).dsubst ρ := by
        simp only [Tm.dsubst1, Tm.dshift, Tm.dsubst_comp, dsub_lift_comp_shift, DSub.comp_assoc,
          DSub.single_shift, DSub.id_comp]
      rw [heq] at hs2
      exact hs1.trans hs2
    exact hBv.trans hp hSnd
  -- Step 1: `base1 ~ base2` in `RB` via `hKanB DSub.shift`
  have hBase : RB.rel DSub.id base1 base2 := by
    have h0 := hKanB DSub.shift
      (semTyAt_dsubst DSub.shift (semTyAt_refl_left hB))
      (semTyAt_dsubst DSub.shift (semTyAt_refl_right hB))
      .one .zero (.cor α1 β1) (.cor α2 β2) tube1 tube2 b1 b2
      (fun τ => or_congr ((hφ1 τ).trans (hφ2 τ).symm) (hβ τ))
      (fun {m} τ hτ => by
        have hcov : CofSat DSub.id (.cor (α1.dshift.dsubst (DSub.lift τ)) (β1.dshift.dsubst (DSub.lift τ))) := by
          simp only [Cof.dshift, CofSat, cofSat_dsubst, DSub.id_comp, dsub_lift_comp_shift]
          rcases hτ with h1 | h2
          · exact Or.inl (cofSat_mono DSub.shift τ α1 h1)
          · exact Or.inr (cofSat_mono DSub.shift τ β1 h2)
        refine split_ok hBv
          (fun η => by
            simp only [Cof.dshift, cofSat_dsubst]
            rw [← DSub.comp_assoc η (DSub.lift τ) DSub.shift, dsub_lift_comp_shift]
            exact (hφ1 _).trans (hφ2 _).symm)
          (fun η => by
            simp only [Cof.dshift, cofSat_dsubst]
            rw [← DSub.comp_assoc η (DSub.lift τ) DSub.shift, dsub_lift_comp_shift]
            exact hβ _)
          hcov
          (fun {p} η hη => by
            simp only [Cof.dshift, cofSat_dsubst] at hη
            rw [← DSub.comp_assoc η (DSub.lift τ) DSub.shift, dsub_lift_comp_shift, DSub.comp_assoc] at hη
            have hηφ := (hφ1 _).mp hη
            have hhf := hh (DSub.comp (DSub.comp η DSub.shift) τ) hηφ
            have hp := hhf.2.1 DSub.id (η 0)
            simp only [CubPer.res_rel, dsubExt_shift, DSub.comp_id, DSub.id_comp, Tm.dsubst_id] at hp
            have hsub : DSub.comp η (DSub.comp (DSub.lift τ) DSub.shift) =
                DSub.comp (DSub.comp η DSub.shift) τ := by
              rw [dsub_lift_comp_shift, DSub.comp_assoc]
            rw [hsub]
            simpa only [Tm.dsubst, Tm.dshift, Tm.dsubst_comp, dsub_lift_comp_shift, DSub.comp_assoc,
              Dim.subst_var, DSub.lift, Fin.cases_zero] using hp)
          (fun {p} η hη => by
            simp only [Cof.dshift, cofSat_dsubst] at hη
            rw [← DSub.comp_assoc η (DSub.lift τ) DSub.shift, dsub_lift_comp_shift, DSub.comp_assoc] at hη
            have hsub : DSub.comp η (DSub.comp (DSub.lift τ) DSub.shift) =
                DSub.comp (DSub.comp η DSub.shift) τ := by
              rw [dsub_lift_comp_shift, DSub.comp_assoc]
            rw [hsub]
            have h1 := hgb1 (DSub.comp (DSub.comp η DSub.shift) τ) hη
            have h2 := hgb2 (DSub.comp (DSub.comp η DSub.shift) τ) hη
            have hbm := hBv.res (DSub.comp (DSub.comp η DSub.shift) τ) hb
            rw [DSub.comp_id] at hbm
            have h12 := hBv.trans h1 (hBv.trans hbm (hBv.sym h2))
            simpa only [Tm.dshift, Tm.dsubst_comp, dsub_lift_comp_shift, DSub.comp_assoc] using h12)
          (fun {p} η hη1 hη2 => by
            simp only [Cof.dshift, cofSat_dsubst] at hη1 hη2
            rw [← DSub.comp_assoc η (DSub.lift τ) DSub.shift, dsub_lift_comp_shift, DSub.comp_assoc] at hη1 hη2
            have hsub : DSub.comp η (DSub.comp (DSub.lift τ) DSub.shift) =
                DSub.comp (DSub.comp η DSub.shift) τ := by
              rw [dsub_lift_comp_shift, DSub.comp_assoc]
            rw [hsub]
            have hov := hOvPath (DSub.comp (DSub.comp η DSub.shift) τ) (η 0) ((hφ1 _).mp hη1) hη2
            simpa only [Tm.dsubst, Tm.dshift, Tm.dsubst_comp, Cof.dsubst_comp, Ty.dsubst_comp,
              dsub_lift_comp_shift, DSub.comp_assoc, Dim.subst_var, DSub.lift, Fin.cases_zero] using hov))
      (by simpa only [DSub.single_shift] using hb)
      (fun {m} τ hτ => by
        have hsub : DSub.comp τ (DSub.comp (DSub.single .one) DSub.shift) = τ := by
          rw [DSub.single_shift, DSub.comp_id]
        rw [hsub]
        have hTube1 : (tube1.dsubst1 .one).dsubst τ =
            .split (α1.dsubst τ) (.papp (.snd (h1.dsubst τ)) .one)
              (β1.dsubst τ) ((Tm.unglue α1 f1 B1 g1).dsubst τ) := by
          simp only [tube1, Tm.dsubst1, Tm.dsubst, Cof.dshift, Cof.dsubst_comp, Tm.dshift,
            Tm.dsubst_comp, Ty.dsubst_comp, DSub.single_shift, Cof.dsubst_id, Tm.dsubst_id,
            Ty.dsubst_id, Dim.subst_var, DSub.single, Fin.cases_zero, Dim.subst_one]
        rw [hTube1]
        rcases hτ with hα | hβτ
        · have hhf := hh τ ((hφ1 τ).mp hα)
          have hp1 := hhf.2.2.2
          simp only [CubPer.res_rel, dsubExt_shift, DSub.comp_id, DSub.id_comp, Tm.dsubst_id] at hp1
          have hSp := split_l_eq hBv (φ1 := α1.dsubst τ) (ψ1 := β1.dsubst τ)
            (u1 := (Tm.unglue α1 f1 B1 g1).dsubst τ)
            ((cofSat_dsubst DSub.id τ α1).mpr (by rwa [DSub.id_comp])) (hBv.refl_left hp1)
          exact hBv.trans hSp hp1
        · have hgb := hgb1 τ hβτ
          have hSp := split_r_eq hBv (φ1 := α1.dsubst τ) (ψ1 := β1.dsubst τ)
            (t1 := .papp (.snd (h1.dsubst τ)) .one)
            ((cofSat_dsubst DSub.id τ β1).mpr (by rwa [DSub.id_comp])) (hBv.refl_left hgb)
            (fun η hηα => by
              rw [cofSat_dsubst] at hηα
              have hov := hOvPath (DSub.comp η τ) .one ((hφ1 _).mp hηα) (cofSat_mono η τ β1 hβτ)
              simpa only [Tm.dsubst, Tm.dsubst_comp, Cof.dsubst_comp, Ty.dsubst_comp, Dim.subst_one] using hov)
          exact hBv.trans hSp hgb)
    simpa only [DSub.single_shift] using h0
  -- Step 2: coherence `e_ref.1 (fst h1) ~ base1` and `e_ref.1 (fst h2) ~ base2` on `φ_ref`
  have hCoh1 : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ_ref →
      RB.rel τ (.app (.fst (e_ref.dsubst τ)) ((Tm.fst h1).dsubst τ)) (base1.dsubst τ) := by
    intro m τ hτ
    have hhf := hh τ hτ
    have hp0 := hhf.2.2.1
    simp only [CubPer.res_rel, dsubExt_shift, DSub.comp_id, DSub.id_comp, Tm.dsubst_id] at hp0
    have hTube0 : (tube1.dsubst (DSub.lift τ)).dsubst1 .zero =
        .split (α1.dsubst τ) (.papp (.snd (h1.dsubst τ)) .zero)
          (β1.dsubst τ) ((Tm.unglue α1 f1 B1 g1).dsubst τ) := by
      simp only [tube1, Tm.dsubst1, Tm.dsubst, Cof.dshift, Cof.dsubst_comp, Tm.dshift,
        Tm.dsubst_comp, Ty.dsubst_comp, dsub_lift_comp_shift, DSub.comp_assoc, DSub.single_shift,
        DSub.id_comp, Dim.subst_var, DSub.lift, DSub.single, Fin.cases_zero]
    have hSp : RB.rel τ ((tube1.dsubst (DSub.lift τ)).dsubst1 .zero) (.papp (.snd (h1.dsubst τ)) .zero) := by
      rw [hTube0]
      exact split_l_eq hBv ((cofSat_dsubst DSub.id τ α1).mpr (by rw [DSub.id_comp]; exact (hφ1 τ).mpr hτ))
        (hBv.refl_left hp0)
    have hCom : RB.rel τ (base1.dsubst τ) ((tube1.dsubst (DSub.lift τ)).dsubst1 .zero) := by
      have h0 := com_face_eq (hBv.res_valid (DSub.comp (DSub.lift τ) DSub.shift))
        (A := B1.dshift.dsubst (DSub.lift τ)) (r := .one) (r' := .zero)
        (φ := (Cof.cor α1 β1).dsubst τ) (t := tube1.dsubst (DSub.lift τ)) (b := b1.dsubst τ)
        (Or.inl ((cofSat_dsubst DSub.id τ α1).mpr (by rw [DSub.id_comp]; exact (hφ1 τ).mpr hτ)))
        (by
          show RB.rel (DSub.comp (DSub.single .zero) (DSub.comp (DSub.lift τ) DSub.shift)) _ _
          rw [dsub_lift_comp_shift, DSub.comp_assoc, DSub.single_shift, DSub.id_comp]
          exact hBv.refl_left hSp)
        (fun _ h10 => by cases h10)
      simpa only [base1, Tm.dsubst, Dim.subst_one, Dim.subst_zero, CubPer.res_rel,
        dsub_lift_comp_shift, DSub.comp_assoc, DSub.single_shift, DSub.id_comp] using h0
    exact hBv.trans (hBv.sym hp0) (hBv.trans (hBv.sym hSp) (hBv.sym hCom))
  have hCoh2 : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ_ref →
      RB.rel τ (.app (.fst (e_ref.dsubst τ)) ((Tm.fst h2).dsubst τ)) (base2.dsubst τ) := by
    intro m τ hτ
    have hhf := hh τ hτ
    have hEv := perValid_equiv (hTv hτ) (hBv.res_valid τ)
    have heRef := hEv.refl_right (he1 τ hτ)
    have hFst : RB.rel τ (.app (.fst (e_ref.dsubst τ)) ((Tm.fst h1).dsubst τ))
        (.app (.fst (e_ref.dsubst τ)) ((Tm.fst h2).dsubst τ)) := by
      have h0 := heRef.1 DSub.id _ _ hhf.1
      simpa only [CubPer.res_rel, DSub.id_comp, Tm.dsubst_id, Tm.dsubst] using h0
    have hB12 : RB.rel τ (base1.dsubst τ) (base2.dsubst τ) := by
      simpa only [DSub.comp_id] using hBv.res τ hBase
    exact hBv.trans (hBv.sym hFst) (hBv.trans (hCoh1 τ hτ) hB12)
  -- Step 3: assemble via `glueTm_ok`
  refine glueTm_ok hTv hBv
    (fun τ => by rw [DSub.comp_id]; exact hφ1 τ)
    (fun τ => by rw [DSub.comp_id]; exact hφ2 τ)
    (fun τ hτ => by
      rw [DSub.comp_id] at hτ ⊢
      have h0 := (hh τ hτ).1
      simpa only [CubPer.res_rel, DSub.id_comp, Tm.dsubst] using h0)
    hBase
    (fun τ hτ => by rw [DSub.comp_id] at hτ ⊢; exact hCoh1 τ hτ)
    (fun τ hτ => by rw [DSub.comp_id] at hτ ⊢; exact hCoh2 τ hτ)

/-- Boundary equation for `wglue`: when `CofSat DSub.id β1`, `wglue α1 T1 f1 B1 h1 b1 β1 g1 ~ g1`. -/
theorem wglue_face_β_eq {S : Sig} {k : Nat} {φ_ref : Cof k} {e_ref : Tm k 0} {RT RB : CubPer k}
    (hTv : ∀ {m : Nat} {τ : DSub m k}, CofSat τ φ_ref → PerValid S (RT.res τ))
    (hBv : PerValid S RB)
    {α1 β1 : Cof k} {T1 B1 : Ty k 0} {f1 h1 b1 g1 : Tm k 0}
    (hβ : CofSat DSub.id β1)
    (hφ1 : ∀ {m : Nat} (τ : DSub m k), CofSat τ α1 ↔ CofSat τ φ_ref)
    (he1 : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ_ref →
      (EquivPer (RT.res τ) (RB.res τ)).rel DSub.id (f1.dsubst τ) (e_ref.dsubst τ))
    (hg : (GluePer φ_ref e_ref RT RB).rel DSub.id g1 g1)
    (hOverlap1 : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ_ref →
      (HfiberPer (RT.res τ) (RB.res τ) (.fst (e_ref.dsubst τ)) (b1.dsubst τ)).rel DSub.id
        (h1.dsubst τ) (glueToFiber (α1.dsubst τ) (f1.dsubst τ) (B1.dsubst τ) (g1.dsubst τ)))
    (hgb1 : ∀ {m : Nat} (τ : DSub m k),
      RB.rel τ ((Tm.unglue α1 f1 B1 g1).dsubst τ) (b1.dsubst τ)) :
    (GluePer φ_ref e_ref RT RB).rel DSub.id (wglue α1 T1 f1 B1 h1 b1 β1 g1) g1 := by
  let tube1 : Tm (k + 1) 0 :=
    .split α1.dshift (.papp (Tm.snd h1).dshift (.var 0)) β1.dshift (Tm.unglue α1 f1 B1 g1).dshift
  let base1 : Tm k 0 := .com B1.dshift .one .zero (.cor α1 β1) tube1 b1
  have hOvPath : ∀ {m : Nat} (τ : DSub m k) (r : Dim m), CofSat τ φ_ref →
      RB.rel τ (.papp (.snd (h1.dsubst τ)) r) ((Tm.unglue α1 f1 B1 g1).dsubst τ) := by
    intro m τ r hτα
    have hov := hOverlap1 τ hτα
    have hp := hov.2.1 DSub.id r
    simp only [CubPer.res_rel, dsubExt_shift, DSub.comp_id, DSub.id_comp, Tm.dsubst_id,
      glueToFiber] at hp
    have huR : RB.rel τ ((Tm.unglue α1 f1 B1 g1).dsubst τ) ((Tm.unglue α1 f1 B1 g1).dsubst τ) :=
      hBv.refl_left (hgb1 τ)
    have hSnd : RB.rel τ (.papp (.snd (.pair (g1.dsubst τ) (.plam ((Tm.unglue α1 f1 B1 g1).dsubst τ).dshift))) r)
        ((Tm.unglue α1 f1 B1 g1).dsubst τ) := by
      refine hBv.coh_exp_step_left huR (fun ρ => ?_)
      simp only [Tm.dsubst]
      have hs1 : Steps S (.papp (.snd (.pair ((g1.dsubst τ).dsubst ρ) (.plam (((Tm.unglue α1 f1 B1 g1).dsubst τ).dshift.dsubst (DSub.lift ρ))))) (r.subst ρ))
          (.papp (.plam (((Tm.unglue α1 f1 B1 g1).dsubst τ).dshift.dsubst (DSub.lift ρ))) (r.subst ρ)) :=
        Steps.single (Step.papp_step (Step.snd_pair _ _))
      have hs2 : Steps S (.papp (.plam (((Tm.unglue α1 f1 B1 g1).dsubst τ).dshift.dsubst (DSub.lift ρ))) (r.subst ρ))
          ((((Tm.unglue α1 f1 B1 g1).dsubst τ).dshift.dsubst (DSub.lift ρ)).dsubst1 (r.subst ρ)) :=
        Steps.single (Step.papp_plam _ _)
      have heq : ((((Tm.unglue α1 f1 B1 g1).dsubst τ).dshift.dsubst (DSub.lift ρ)).dsubst1 (r.subst ρ)) =
          ((Tm.unglue α1 f1 B1 g1).dsubst τ).dsubst ρ := by
        simp only [Tm.dsubst1, Tm.dshift, Tm.dsubst_comp, dsub_lift_comp_shift, DSub.comp_assoc,
          DSub.single_shift, DSub.id_comp]
      rw [heq] at hs2
      exact hs1.trans hs2
    exact hBv.trans hp hSnd
  have hFstG : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ_ref →
      RT.rel τ ((Tm.fst h1).dsubst τ) (g1.dsubst τ) := by
    intro m τ hτ
    have hov := (hOverlap1 τ hτ).1
    have hT := hTv hτ
    have hgR : (RT.res τ).rel DSub.id (g1.dsubst τ) (g1.dsubst τ) := by
      have h0 := (perValid_glue (fun h => hTv h) hBv (fun h => (perValid_equiv (hTv h) (hBv.res_valid _)).refl_right (he1 _ h))).res τ hg
      simp only [GluePer, DSub.comp_id, hτ, ↓reduceIte] at h0
      simpa only [CubPer.res_rel, DSub.id_comp] using h0
    have hFstPair : (RT.res τ).rel DSub.id
        (.fst (glueToFiber (α1.dsubst τ) (f1.dsubst τ) (B1.dsubst τ) (g1.dsubst τ))) (g1.dsubst τ) :=
      hT.coh_exp_step_left hgR (fun _ => Steps.single (Step.fst_pair _ _))
    simpa only [CubPer.res_rel, DSub.id_comp, Tm.dsubst] using hT.trans hov hFstPair
  have hBaseEq : ∀ {m : Nat} (σ : DSub m k),
      RB.rel σ (base1.dsubst σ) ((Tm.unglue α1 f1 B1 g1).dsubst σ) := by
    intro m σ
    have hβσ : CofSat DSub.id (β1.dsubst σ) :=
      (cofSat_dsubst DSub.id σ β1).mpr (by rw [DSub.id_comp]; exact cofSat_id_mono σ hβ)
    have hTube0 : (tube1.dsubst (DSub.lift σ)).dsubst1 .zero =
        .split (α1.dsubst σ) (.papp (.snd (h1.dsubst σ)) .zero)
          (β1.dsubst σ) ((Tm.unglue α1 f1 B1 g1).dsubst σ) := by
      simp only [tube1, Tm.dsubst1, Tm.dsubst, Cof.dshift, Cof.dsubst_comp, Tm.dshift,
        Tm.dsubst_comp, Ty.dsubst_comp, dsub_lift_comp_shift, DSub.comp_assoc, DSub.single_shift,
        DSub.id_comp, Dim.subst_var, DSub.lift, DSub.single, Fin.cases_zero]
    have hSp : RB.rel σ ((tube1.dsubst (DSub.lift σ)).dsubst1 .zero) ((Tm.unglue α1 f1 B1 g1).dsubst σ) := by
      rw [hTube0]
      exact split_r_eq hBv hβσ (hBv.refl_left (hgb1 σ)) (fun η hηα => by
        rw [cofSat_dsubst] at hηα
        have hov := hOvPath (DSub.comp η σ) .zero ((hφ1 _).mp hηα)
        simpa only [Tm.dsubst, Tm.dsubst_comp, Cof.dsubst_comp, Ty.dsubst_comp, Dim.subst_zero] using hov)
    have hCom : RB.rel σ (base1.dsubst σ) ((tube1.dsubst (DSub.lift σ)).dsubst1 .zero) := by
      have h0 := com_face_eq (hBv.res_valid (DSub.comp (DSub.lift σ) DSub.shift))
        (A := B1.dshift.dsubst (DSub.lift σ)) (r := .one) (r' := .zero)
        (φ := (Cof.cor α1 β1).dsubst σ) (t := tube1.dsubst (DSub.lift σ)) (b := b1.dsubst σ)
        (Or.inr hβσ)
        (by
          show RB.rel (DSub.comp (DSub.single .zero) (DSub.comp (DSub.lift σ) DSub.shift)) _ _
          rw [dsub_lift_comp_shift, DSub.comp_assoc, DSub.single_shift, DSub.id_comp]
          exact hBv.refl_left hSp)
        (fun _ h10 => by cases h10)
      simpa only [base1, Tm.dsubst, Dim.subst_one, Dim.subst_zero, CubPer.res_rel,
        dsub_lift_comp_shift, DSub.comp_assoc, DSub.single_shift, DSub.id_comp] using h0
    exact hBv.trans hCom hSp
  refine gluePer_ext (fun {m} τ hτ => ?_) (fun {m} σ hσ φa φb ea eb Ba Bb hφa hφb hea heb => ?_)
  · rw [DSub.comp_id] at hτ ⊢
    have hT := hTv hτ
    have hfg0 : (RT.res τ).rel DSub.id ((Tm.fst h1).dsubst τ) (g1.dsubst τ) := by
      simpa only [CubPer.res_rel, DSub.id_comp] using hFstG τ hτ
    have hFace : (RT.res τ).rel DSub.id ((wglue α1 T1 f1 B1 h1 b1 β1 g1).dsubst τ) ((Tm.fst h1).dsubst τ) :=
      glueTm_face_eq hT
        ((cofSat_dsubst DSub.id τ α1).mpr (by rw [DSub.id_comp]; exact (hφ1 τ).mpr hτ))
        (hT.refl_left hfg0)
    simpa only [CubPer.res_rel, DSub.id_comp] using hT.trans hFace hfg0
  · rw [DSub.comp_id] at hσ ⊢
    have hUbeta : RB.rel σ (.unglue φa ea Ba ((wglue α1 T1 f1 B1 h1 b1 β1 g1).dsubst σ)) (base1.dsubst σ) := by
      refine unglue_beta_eq
        (fun hτ => by rw [DSub.comp_id] at hφa; exact hTv ((hφa _).mp hτ)) hBv
        (fun τ => (hφa τ).trans (by rw [DSub.comp_id, cofSat_dsubst]; exact (hφ1 (DSub.comp τ σ)).symm))
        (fun τ hτ => by
          have hτ0 : CofSat (DSub.comp τ σ) φ_ref := by
            have h0 := (hφa τ).mp hτ; rwa [DSub.comp_id] at h0
          have hT := hTv hτ0
          rw [Tm.dsubst_comp]
          have h0 : (RT.res (DSub.comp τ σ)).rel DSub.id ((Tm.fst h1).dsubst (DSub.comp τ σ)) (g1.dsubst (DSub.comp τ σ)) := by
            simpa only [CubPer.res_rel, DSub.id_comp] using hFstG (DSub.comp τ σ) hτ0
          simpa only [CubPer.res_rel, DSub.id_comp] using hT.refl_left h0)
        (fun τ hτ => by
          have hτ0 : CofSat (DSub.comp τ σ) φ_ref := by
            have h0 := (hφa τ).mp hτ; rwa [DSub.comp_id] at h0
          have hEv := perValid_equiv (hTv hτ0) (hBv.res_valid (DSub.comp τ σ))
          have h0 := hea τ (by rwa [DSub.comp_id])
          rw [DSub.comp_id] at h0
          exact hEv.refl_left h0)
        (hBv.refl_left (hBaseEq σ))
        (fun τ hτ => by
          have hτ0 : CofSat (DSub.comp τ σ) φ_ref := by
            have h0 := (hφa τ).mp hτ; rwa [DSub.comp_id] at h0
          have hEv := perValid_equiv (hTv hτ0) (hBv.res_valid (DSub.comp τ σ))
          have hea0 := hea τ (by rwa [DSub.comp_id]); rw [DSub.comp_id] at hea0
          have he10 := he1 (DSub.comp τ σ) hτ0
          have heae1 := hEv.trans hea0 (hEv.sym he10)
          have hfg : (RT.res (DSub.comp τ σ)).rel DSub.id
              (((Tm.fst h1).dsubst σ).dsubst τ) (g1.dsubst (DSub.comp τ σ)) := by
            rw [Tm.dsubst_comp]
            simpa only [CubPer.res_rel, DSub.id_comp] using hFstG (DSub.comp τ σ) hτ0
          have hApp : RB.rel (DSub.comp τ σ)
              (.app (.fst (ea.dsubst τ)) (((Tm.fst h1).dsubst σ).dsubst τ))
              (.app (.fst (f1.dsubst (DSub.comp τ σ))) (g1.dsubst (DSub.comp τ σ))) := by
            have h0 := heae1.1 DSub.id _ _ hfg
            simpa only [CubPer.res_rel, DSub.id_comp, Tm.dsubst_id] using h0
          have hUface : RB.rel (DSub.comp τ σ)
              ((Tm.unglue α1 f1 B1 g1).dsubst (DSub.comp τ σ))
              (.app (.fst (f1.dsubst (DSub.comp τ σ))) (g1.dsubst (DSub.comp τ σ))) :=
            unglue_face_eq hBv
              ((cofSat_dsubst DSub.id (DSub.comp τ σ) α1).mpr (by rw [DSub.id_comp]; exact (hφ1 _).mpr hτ0))
              (hBv.refl_right hApp)
          have hBE := hBaseEq (DSub.comp τ σ)
          rw [← Tm.dsubst_comp τ σ base1] at hBE
          exact hBv.trans hApp (hBv.trans (hBv.sym hUface) (hBv.sym hBE)))
    have hUG : RB.rel σ ((Tm.unglue α1 f1 B1 g1).dsubst σ) (.unglue φb eb Bb (g1.dsubst σ)) := by
      have hgσ := (perValid_glue (fun h => hTv h) hBv
        (fun h => (perValid_equiv (hTv h) (hBv.res_valid _)).refl_right (he1 _ h))).res σ hg
      rw [DSub.comp_id] at hgσ
      exact unglue_ok hTv hBv
        (fun τ => by rw [cofSat_dsubst]; exact hφ1 (DSub.comp τ σ))
        (fun τ => by simpa only [DSub.comp_id] using hφb τ)
        (fun τ hτ => by rw [Tm.dsubst_comp]; exact he1 (DSub.comp τ σ) hτ)
        (fun τ hτ => by have h0 := heb τ (by rwa [DSub.comp_id]); rwa [DSub.comp_id] at h0)
        hgσ
    exact hBv.trans hUbeta (hBv.trans (hBaseEq σ) hUG)

/-- `HfiberPer` depends only on the equivalence class of `fn`. -/
theorem hfiberPer_eq_fn {S : Sig} {k : Nat} {RT RB : CubPer k}
    (hTv : PerValid S RT) (hBv : PerValid S RB)
    {fn1 fn2 b : Tm k 0}
    (hfn : (PiPer RT ⟨fun {_} ψ _ t1 t2 => RB.rel ψ t1 t2⟩).rel DSub.id fn1 fn2) :
    HfiberPer RT RB fn1 b = HfiberPer RT RB fn2 b := by
  apply CubPer.eq_of_iff
  intro m ψ p1 p2
  simp only [HfiberPer, SigmaPer]
  constructor <;> rintro ⟨hx, hs⟩
  · have hxr := hTv.refl_left hx
    have happ : RB.rel ψ (.app (fn1.dsubst ψ) (.fst p1)) (.app (fn2.dsubst ψ) (.fst p1)) := by
      have h0 := hfn ψ (.fst p1) (.fst p1) (by rwa [DSub.comp_id])
      rwa [DSub.comp_id] at h0
    have hpeq := pathPPer_eq_left (a1 := b.dsubst ψ) ((hBv.res_valid ψ).res_valid DSub.shift)
      (by simpa only [CubPer.res_rel, DSub.single_shift, DSub.id_comp] using happ)
    exact ⟨hx, by rw [← hpeq]; exact hs⟩
  · have hxr := hTv.refl_left hx
    have happ : RB.rel ψ (.app (fn1.dsubst ψ) (.fst p1)) (.app (fn2.dsubst ψ) (.fst p1)) := by
      have h0 := hfn ψ (.fst p1) (.fst p1) (by rwa [DSub.comp_id])
      rwa [DSub.comp_id] at h0
    have hpeq := pathPPer_eq_left (a1 := b.dsubst ψ) ((hBv.res_valid ψ).res_valid DSub.shift)
      (by simpa only [CubPer.res_rel, DSub.single_shift, DSub.id_comp] using happ)
    exact ⟨hx, by rw [hpeq]; exact hs⟩

/-- Helper: `unglue` respects `dsubst1` into `α[r]`, `f[r]`, `B[r]`. -/
private theorem unglue_dsubst1 {k : Nat} (α : Cof (k + 1)) (f t : Tm (k + 1) 0) (B : Ty (k + 1) 0) (r : Dim k) :
    (Tm.unglue α f B t).dsubst1 r = .unglue (α.dsubst1 r) (f.dsubst1 r) (B.dsubst1 r) (t.dsubst1 r) := rfl

/-- Semantic `icomGlue`: intermediate `Glue` composition + boundary equation on `c ∨ (r = r')`. -/
theorem icomGlue_ok_and_face {S : Sig} {l k : Nat}
    {φ_ref : Cof (k + 1)} {e_ref : Tm (k + 1) 0} {RT RB : CubPer (k + 1)}
    {α1 α2 : Cof (k + 1)} {T1 T2 B1 B2 : Ty (k + 1) 0} {f1 f2 : Tm (k + 1) 0}
    (hG : ∀ {m : Nat} (ψ : DSub m (k + 1)), CofSat ψ φ_ref →
      SemTyAt S l (T1.dsubst ψ) (T2.dsubst ψ) (RT.res ψ))
    (hKanG : ∀ {m : Nat} (ψ : DSub m (k + 1)), CofSat ψ φ_ref →
      KanTy S l (T1.dsubst ψ) (T2.dsubst ψ) (RT.res ψ))
    (hB : SemTyAt S l B1 B2 RB) (hKanB : KanTy S l B1 B2 RB)
    (hα1 : ∀ {m : Nat} (ψ : DSub m (k + 1)), CofSat ψ α1 ↔ CofSat ψ φ_ref)
    (hα2 : ∀ {m : Nat} (ψ : DSub m (k + 1)), CofSat ψ α2 ↔ CofSat ψ φ_ref)
    (he1 : ∀ {m : Nat} (ψ : DSub m (k + 1)), CofSat ψ φ_ref →
      (EquivPer (RT.res ψ) (RB.res ψ)).rel DSub.id (f1.dsubst ψ) (e_ref.dsubst ψ))
    (he2 : ∀ {m : Nat} (ψ : DSub m (k + 1)), CofSat ψ φ_ref →
      (EquivPer (RT.res ψ) (RB.res ψ)).rel DSub.id (f2.dsubst ψ) (e_ref.dsubst ψ))
    {r r' : Dim k} {c1 c2 : Cof k} {t1 t2 : Tm (k + 1) 0} {b1 b2 : Tm k 0}
    (hc : ∀ {m : Nat} (τ : DSub m k), CofSat τ c1 ↔ CofSat τ c2)
    (ht : ∀ {m : Nat} (τ : DSub m k), CofSat τ c1 →
      (GluePer φ_ref e_ref RT RB).rel (DSub.lift τ) (t1.dsubst (DSub.lift τ)) (t2.dsubst (DSub.lift τ)))
    (hb : (GluePer φ_ref e_ref RT RB).rel (DSub.single r) b1 b2)
    (hbd : ∀ {m : Nat} (τ : DSub m k), CofSat τ c1 →
      (GluePer φ_ref e_ref RT RB).rel (DSub.comp τ (DSub.single r)) ((t1.dsubst1 r).dsubst τ) (b1.dsubst τ)) :
    (GluePer φ_ref e_ref RT RB).rel (DSub.single r')
      (icomGlue α1 T1 f1 B1 r r' c1 t1 b1) (icomGlue α2 T2 f2 B2 r r' c2 t2 b2) ∧
    (CofSat DSub.id (.cor c1 (.ceq r r')) →
      (GluePer φ_ref e_ref RT RB).rel (DSub.single r')
        (icomGlue α1 T1 f1 B1 r r' c1 t1 b1) (.split c1 (t1.dsubst1 r') (.ceq r r') b1)) := by
  have hBv := semTyAt_valid hB
  have hTv : ∀ {m : Nat} {ψ : DSub m (k + 1)}, CofSat ψ φ_ref → PerValid S (RT.res ψ) :=
    fun h => semTyAt_valid (hG _ h)
  have heRef : ∀ {m : Nat} {ψ : DSub m (k + 1)}, CofSat ψ φ_ref →
      (EquivPer (RT.res ψ) (RB.res ψ)).rel DSub.id (e_ref.dsubst ψ) (e_ref.dsubst ψ) :=
    fun h => (perValid_equiv (hTv h) (hBv.res_valid _)).refl_right (he1 _ h)
  have hGv := perValid_glue hTv hBv heRef
  let α1' := α1.dsubst1 r'; let α2' := α2.dsubst1 r'
  let T1' := T1.dsubst1 r'; let T2' := T2.dsubst1 r'
  let f1' := f1.dsubst1 r'; let f2' := f2.dsubst1 r'
  let B1' := B1.dsubst1 r'; let B2' := B2.dsubst1 r'
  let b1' := Tm.com B1 r r' c1 (.unglue α1 f1 B1 t1) (.unglue (α1.dsubst1 r) (f1.dsubst1 r) (B1.dsubst1 r) b1)
  let b2' := Tm.com B2 r r' c2 (.unglue α2 f2 B2 t2) (.unglue (α2.dsubst1 r) (f2.dsubst1 r) (B2.dsubst1 r) b2)
  let δ1 := Cof.cor c1 (.ceq r r')
  let δ2 := Cof.cor c2 (.ceq r r')
  let g1 := Tm.split c1 (t1.dsubst1 r') (.ceq r r') b1
  let g2 := Tm.split c2 (t2.dsubst1 r') (.ceq r r') b2
  let Afib1 := hfiber T1' B1' (.fst f1') b1'
  let Afib2 := hfiber T2' B2' (.fst f2') b2'
  let h1 := contrExtend Afib1 (.app (.snd f1') b1') δ1 (glueToFiber α1' f1' B1' g1)
  let h2 := contrExtend Afib2 (.app (.snd f2') b2') δ2 (glueToFiber α2' f2' B2' g2)
  -- Step 1: `b1' ~ b2'` in `RB` at `DSub.single r'`
  have hTubeU : ∀ {m : Nat} (τ : DSub m k), CofSat τ c1 →
      RB.rel (DSub.lift τ) ((Tm.unglue α1 f1 B1 t1).dsubst (DSub.lift τ))
        ((Tm.unglue α2 f2 B2 t2).dsubst (DSub.lift τ)) := by
    intro m τ hτ
    exact unglue_ok hTv hBv
      (fun ρ => by rw [cofSat_dsubst]; exact hα1 _)
      (fun ρ => by rw [cofSat_dsubst]; exact hα2 _)
      (fun ρ hρ => by rw [Tm.dsubst_comp]; exact he1 _ hρ)
      (fun ρ hρ => by rw [Tm.dsubst_comp]; exact he2 _ hρ)
      (ht τ hτ)
  have hCapU : RB.rel (DSub.single r)
      (.unglue (α1.dsubst1 r) (f1.dsubst1 r) (B1.dsubst1 r) b1)
      (.unglue (α2.dsubst1 r) (f2.dsubst1 r) (B2.dsubst1 r) b2) :=
    unglue_ok hTv hBv
      (fun ρ => by rw [Cof.dsubst1, cofSat_dsubst]; exact hα1 _)
      (fun ρ => by rw [Cof.dsubst1, cofSat_dsubst]; exact hα2 _)
      (fun ρ hρ => by rw [Tm.dsubst1, Tm.dsubst_comp]; exact he1 _ hρ)
      (fun ρ hρ => by rw [Tm.dsubst1, Tm.dsubst_comp]; exact he2 _ hρ)
      hb
  have hBdU : ∀ {m : Nat} (τ : DSub m k), CofSat τ c1 →
      RB.rel (DSub.comp τ (DSub.single r))
        (((Tm.unglue α1 f1 B1 t1).dsubst1 r).dsubst τ)
        ((Tm.unglue (α1.dsubst1 r) (f1.dsubst1 r) (B1.dsubst1 r) b1).dsubst τ) := by
    intro m τ hτ
    exact unglue_ok hTv hBv
      (fun ρ => by simp only [cofSat_dsubst, DSub.comp_assoc]; exact hα1 _)
      (fun ρ => by simp only [Cof.dsubst1, cofSat_dsubst, DSub.comp_assoc]; exact hα1 _)
      (fun ρ hρ => by
        simp only [Tm.dsubst_comp, DSub.comp_assoc]
        exact he1 _ (by rwa [DSub.comp_assoc] at hρ))
      (fun ρ hρ => by
        simp only [Tm.dsubst1, Tm.dsubst_comp, DSub.comp_assoc]
        exact he1 _ (by rwa [DSub.comp_assoc] at hρ))
      (hbd τ hτ)
  have hb' : RB.rel (DSub.single r') b1' b2' :=
    KanTy.at_id hKanB (semTyAt_refl_left hB) (semTyAt_refl_right hB) r r' c1 c2
      (.unglue α1 f1 B1 t1) (.unglue α2 f2 B2 t2)
      (.unglue (α1.dsubst1 r) (f1.dsubst1 r) (B1.dsubst1 r) b1)
      (.unglue (α2.dsubst1 r) (f2.dsubst1 r) (B2.dsubst1 r) b2)
      hc hTubeU hCapU hBdU
  -- Step 2: `δ1 ↔ δ2`, `g1 ~ g2` on `δ1`, and `unglue α' f' B' g ~ b'` on `δ1`
  have hδ : ∀ {m : Nat} (τ : DSub m k), CofSat τ δ1 ↔ CofSat τ δ2 :=
    fun τ => or_congr (hc τ) Iff.rfl
  have hg_ok : ∀ {m : Nat} (τ : DSub m k), CofSat τ δ1 →
      (GluePer φ_ref e_ref RT RB).rel (DSub.comp τ (DSub.single r')) (g1.dsubst τ) (g2.dsubst τ) := by
    intro m τ hτ
    have hcov : CofSat DSub.id (.cor (c1.dsubst τ) ((Cof.ceq r r').dsubst τ)) := by
      rcases hτ with h1 | h2
      · exact Or.inl ((cofSat_dsubst DSub.id τ c1).mpr (by rwa [DSub.id_comp]))
      · exact Or.inr ((cofSat_dsubst DSub.id τ (.ceq r r')).mpr (by rwa [DSub.id_comp]))
    refine split_ok hGv
      (fun η => by rw [cofSat_dsubst, cofSat_dsubst]; exact hc _)
      (fun _ => Iff.rfl) hcov
      (fun η hη => by
        rw [cofSat_dsubst] at hη
        have h0 := hGv.res (DSub.single (r'.subst (DSub.comp η τ))) (ht (DSub.comp η τ) hη)
        rw [dsub_single_comp_lift, ← Tm.dsubst1, ← Tm.dsubst1,
          ← Tm.dsubst1_dsubst, ← Tm.dsubst1_dsubst] at h0
        simpa only [Tm.dsubst_comp, DSub.comp_assoc] using h0)
      (fun η hη => by
        rw [cofSat_dsubst] at hη
        have hrr : r.subst (DSub.comp η τ) = r'.subst (DSub.comp η τ) := hη
        have h0 := hGv.res (DSub.comp η τ) hb
        rw [dsub_comp_single, hrr, ← dsub_comp_single] at h0
        simpa only [Tm.dsubst_comp, DSub.comp_assoc] using h0)
      (fun η hη1 hη2 => by
        rw [cofSat_dsubst] at hη1 hη2
        have hrr : r.subst (DSub.comp η τ) = r'.subst (DSub.comp η τ) := hη2
        have h0 := hbd (DSub.comp η τ) hη1
        rw [dsub_comp_single, hrr, ← dsub_comp_single] at h0
        have heq : (t1.dsubst1 r).dsubst (DSub.comp η τ) = (t1.dsubst1 r').dsubst (DSub.comp η τ) := by
          rw [Tm.dsubst1_dsubst, Tm.dsubst1_dsubst, hrr]
        rw [heq] at h0
        simpa only [Tm.dsubst_comp, DSub.comp_assoc] using h0)
  have hgb1 : ∀ {m : Nat} (τ : DSub m k), CofSat τ δ1 →
      RB.rel (DSub.comp τ (DSub.single r')) ((Tm.unglue α1' f1' B1' g1).dsubst τ) (b1'.dsubst τ) := by
    intro m τ hτ
    have hg1r := hGv.refl_left (hg_ok τ hτ)
    rcases hτ with hcτ | hrrτ
    · have ht1r : (GluePer φ_ref e_ref RT RB).rel (DSub.comp τ (DSub.single r'))
          ((t1.dsubst1 r').dsubst τ) ((t1.dsubst1 r').dsubst τ) := by
        have h0 := hGv.res (DSub.single (r'.subst τ)) (ht τ hcτ)
        rw [dsub_single_comp_lift, ← Tm.dsubst1, ← Tm.dsubst1_dsubst] at h0
        exact hGv.refl_left h0
      have hSp : (GluePer φ_ref e_ref RT RB).rel (DSub.comp τ (DSub.single r'))
          (g1.dsubst τ) ((t1.dsubst1 r').dsubst τ) :=
        split_l_eq hGv ((cofSat_dsubst DSub.id τ c1).mpr (by rwa [DSub.id_comp])) ht1r
      have hUg : RB.rel (DSub.comp τ (DSub.single r'))
          ((Tm.unglue α1' f1' B1' g1).dsubst τ) (((Tm.unglue α1 f1 B1 t1).dsubst1 r').dsubst τ) :=
        unglue_ok hTv hBv
          (fun ρ => by simp only [α1', Cof.dsubst1, cofSat_dsubst, DSub.comp_assoc]; exact hα1 _)
          (fun ρ => by simp only [cofSat_dsubst, DSub.comp_assoc]; exact hα1 _)
          (fun ρ hρ => by
            simp only [f1', Tm.dsubst1, Tm.dsubst_comp, DSub.comp_assoc]
            exact he1 _ (by rwa [DSub.comp_assoc] at hρ))
          (fun ρ hρ => by
            simp only [Tm.dsubst_comp, DSub.comp_assoc]
            exact he1 _ (by rwa [DSub.comp_assoc] at hρ))
          hSp
      have hComF : RB.rel (DSub.comp τ (DSub.single r'))
          (b1'.dsubst τ) (((Tm.unglue α1 f1 B1 t1).dsubst1 r').dsubst τ) := by
        have h0 := com_face_eq (hBv.res_valid (DSub.lift τ))
          (A := B1.dsubst (DSub.lift τ)) (r := r.subst τ) (r' := r'.subst τ) (φ := c1.dsubst τ)
          (t := (Tm.unglue α1 f1 B1 t1).dsubst (DSub.lift τ))
          (b := (Tm.unglue (α1.dsubst1 r) (f1.dsubst1 r) (B1.dsubst1 r) b1).dsubst τ)
          ((cofSat_dsubst DSub.id τ c1).mpr (by rwa [DSub.id_comp]))
          (by
            show RB.rel (DSub.comp (DSub.single (r'.subst τ)) (DSub.lift τ)) _ _
            rw [dsub_single_comp_lift, ← Tm.dsubst1_dsubst]
            exact hBv.refl_right hUg)
          (fun η hrrη => by
            have hrr'' : r.subst (DSub.comp η τ) = r'.subst (DSub.comp η τ) := by
              simpa only [Dim.subst_comp] using hrrη
            have hbd0 := hBdU (DSub.comp η τ) (cofSat_mono η τ c1 hcτ)
            have heq : ((Tm.unglue α1 f1 B1 t1).dsubst1 r).dsubst (DSub.comp η τ) =
                ((Tm.unglue α1 f1 B1 t1).dsubst1 r').dsubst (DSub.comp η τ) := by
              rw [Tm.dsubst1_dsubst, Tm.dsubst1_dsubst, hrr'']
            rw [heq] at hbd0
            rw [CubPer.res_rel, ← DSub.comp_assoc η (DSub.single (r'.subst τ)) (DSub.lift τ),
              dsub_single_comp_lift, DSub.comp_assoc, dsub_comp_single, ← hrr'', ← dsub_comp_single,
              ← Tm.dsubst1_dsubst]
            simpa only [Tm.dsubst_comp, DSub.comp_assoc] using hBv.sym hbd0)
        rw [CubPer.res_rel, dsub_single_comp_lift, ← Tm.dsubst1_dsubst] at h0
        simpa only [b1', Tm.dsubst] using h0
      exact hBv.trans hUg (hBv.sym hComF)
    · have hrr : r.subst τ = r'.subst τ := hrrτ
      have hbτ : (GluePer φ_ref e_ref RT RB).rel (DSub.comp τ (DSub.single r')) (b1.dsubst τ) (b1.dsubst τ) := by
        have h0 := hGv.res τ (hGv.refl_left hb)
        rwa [dsub_comp_single, hrr, ← dsub_comp_single] at h0
      have hSp : (GluePer φ_ref e_ref RT RB).rel (DSub.comp τ (DSub.single r')) (g1.dsubst τ) (b1.dsubst τ) :=
        split_r_eq hGv ((cofSat_dsubst DSub.id τ (.ceq r r')).mpr (by rw [DSub.id_comp]; exact hrr)) hbτ
          (fun η hη => by
            rw [cofSat_dsubst] at hη
            have hrr' : r.subst (DSub.comp η τ) = r'.subst (DSub.comp η τ) := by
              rw [← Dim.subst_comp, ← Dim.subst_comp, hrr]
            have h0 := hbd (DSub.comp η τ) hη
            rw [dsub_comp_single, hrr', ← dsub_comp_single] at h0
            have heq : (t1.dsubst1 r).dsubst (DSub.comp η τ) = (t1.dsubst1 r').dsubst (DSub.comp η τ) := by
              rw [Tm.dsubst1_dsubst, Tm.dsubst1_dsubst, hrr']
            rw [heq] at h0
            simpa only [Tm.dsubst_comp, DSub.comp_assoc] using h0)
      have hUg : RB.rel (DSub.comp τ (DSub.single r'))
          ((Tm.unglue α1' f1' B1' g1).dsubst τ)
          ((Tm.unglue (α1.dsubst1 r) (f1.dsubst1 r) (B1.dsubst1 r) b1).dsubst τ) :=
        unglue_ok hTv hBv
          (fun ρ => by simp only [α1', Cof.dsubst1, cofSat_dsubst, DSub.comp_assoc]; exact hα1 _)
          (fun ρ => by
            have hrr' : r.subst (DSub.comp ρ τ) = r'.subst (DSub.comp ρ τ) := by
              rw [← Dim.subst_comp, ← Dim.subst_comp, hrr]
            simp only [Cof.dsubst1, cofSat_dsubst, DSub.comp_assoc]
            rw [dsub_comp_single, hrr', ← dsub_comp_single]
            exact hα1 _)
          (fun ρ hρ => by
            simp only [f1', Tm.dsubst1, Tm.dsubst_comp, DSub.comp_assoc]
            exact he1 _ (by rwa [DSub.comp_assoc] at hρ))
          (fun ρ hρ => by
            have hrr' : r.subst (DSub.comp ρ τ) = r'.subst (DSub.comp ρ τ) := by
              rw [← Dim.subst_comp, ← Dim.subst_comp, hrr]
            have hrEq : DSub.comp (DSub.comp ρ τ) (DSub.single r) = DSub.comp (DSub.comp ρ τ) (DSub.single r') := by
              rw [dsub_comp_single, dsub_comp_single, hrr']
            simp only [Tm.dsubst1, Tm.dsubst_comp, DSub.comp_assoc]
            rw [hrEq]
            exact he1 _ (by rwa [DSub.comp_assoc] at hρ))
          hSp
      have hComR : RB.rel (DSub.comp τ (DSub.single r'))
          (b1'.dsubst τ) ((Tm.unglue (α1.dsubst1 r) (f1.dsubst1 r) (B1.dsubst1 r) b1).dsubst τ) := by
        have h0 := com_refl_eq (hBv.res_valid (DSub.lift τ))
          (A := B1.dsubst (DSub.lift τ)) (φ := c1.dsubst τ)
          (t := (Tm.unglue α1 f1 B1 t1).dsubst (DSub.lift τ))
          (b := (Tm.unglue (α1.dsubst1 r) (f1.dsubst1 r) (B1.dsubst1 r) b1).dsubst τ)
          hrr
          (by
            show RB.rel (DSub.comp (DSub.single (r'.subst τ)) (DSub.lift τ)) _ _
            rw [dsub_single_comp_lift]
            exact hBv.refl_right hUg)
        simpa only [b1', Tm.dsubst, CubPer.res_rel, dsub_single_comp_lift] using h0
      exact hBv.trans hUg (hBv.sym hComR)
  have hgb2 : ∀ {m : Nat} (τ : DSub m k), CofSat τ δ1 →
      RB.rel (DSub.comp τ (DSub.single r')) ((Tm.unglue α2' f2' B2' g2).dsubst τ) (b2'.dsubst τ) := by
    intro m τ hτ
    have hU12 : RB.rel (DSub.comp τ (DSub.single r'))
        ((Tm.unglue α1' f1' B1' g1).dsubst τ) ((Tm.unglue α2' f2' B2' g2).dsubst τ) :=
      unglue_ok hTv hBv
        (fun ρ => by simp only [α1', Cof.dsubst1, cofSat_dsubst, DSub.comp_assoc]; exact hα1 _)
        (fun ρ => by simp only [α2', Cof.dsubst1, cofSat_dsubst, DSub.comp_assoc]; exact hα2 _)
        (fun ρ hρ => by
          simp only [f1', Tm.dsubst1, Tm.dsubst_comp, DSub.comp_assoc]
          exact he1 _ (by rwa [DSub.comp_assoc] at hρ))
        (fun ρ hρ => by
          simp only [f2', Tm.dsubst1, Tm.dsubst_comp, DSub.comp_assoc]
          exact he2 _ (by rwa [DSub.comp_assoc] at hρ))
        (hg_ok τ hτ)
    exact hBv.trans (hBv.sym hU12) (hBv.trans (hgb1 τ hτ) (hBv.res τ hb'))
  -- Step 3: `h1[τ] ~ h2[τ]` and `h1[τ] ~ glueToFiber ... (g1[τ])` on `CofSat τ (φ_ref.dsubst1 r')`
  have hH_ok : ∀ {m : Nat} (τ : DSub m k), CofSat τ (φ_ref.dsubst1 r') →
      (HfiberPer ((RT.res (DSub.single r')).res τ) ((RB.res (DSub.single r')).res τ)
        (.fst ((e_ref.dsubst1 r').dsubst τ)) ((b1').dsubst τ)).rel DSub.id
        (h1.dsubst τ) (h2.dsubst τ) ∧
      (CofSat τ δ1 →
        (HfiberPer ((RT.res (DSub.single r')).res τ) ((RB.res (DSub.single r')).res τ)
          (.fst ((e_ref.dsubst1 r').dsubst τ)) ((b1').dsubst τ)).rel DSub.id
          (h1.dsubst τ) (glueToFiber (α1'.dsubst τ) (f1'.dsubst τ) (B1'.dsubst τ) (g1.dsubst τ))) := by
    intro m τ hτφ'
    have hτφ : CofSat (DSub.comp τ (DSub.single r')) φ_ref := by
      rwa [Cof.dsubst1, cofSat_dsubst] at hτφ'
    let ψ : DSub m (k + 1) := DSub.comp τ (DSub.single r')
    have hGψ := hG ψ hτφ
    have hKanGψ : KanTy S l (T1.dsubst ψ) (T2.dsubst ψ) (RT.res ψ) := hKanG ψ hτφ
    have hBψ := semTyAt_dsubst ψ hB
    have hKanBψ : KanTy S l (B1.dsubst ψ) (B2.dsubst ψ) (RB.res ψ) := kanTy_dsubst ψ hKanB
    have hTvψ := hTv hτφ
    have hBvψ := hBv.res_valid ψ
    have hEvψ := perValid_equiv hTvψ hBvψ
    have hf1e : (EquivPer (RT.res ψ) (RB.res ψ)).rel DSub.id (f1'.dsubst τ) ((e_ref.dsubst1 r').dsubst τ) := by
      simpa only [f1', Tm.dsubst1, Tm.dsubst_comp, ψ] using he1 ψ hτφ
    have hf2e : (EquivPer (RT.res ψ) (RB.res ψ)).rel DSub.id (f2'.dsubst τ) ((e_ref.dsubst1 r').dsubst τ) := by
      simpa only [f2', Tm.dsubst1, Tm.dsubst_comp, ψ] using he2 ψ hτφ
    have hf12 := hEvψ.trans hf1e (hEvψ.sym hf2e)
    have hfn12 : (PiPer (RT.res ψ) ⟨fun {_} ρ _ u1 u2 => (RB.res ψ).rel ρ u1 u2⟩).rel DSub.id
        (.fst (f1'.dsubst τ)) (.fst (f2'.dsubst τ)) := hf12.1
    have hfn1e : (PiPer (RT.res ψ) ⟨fun {_} ρ _ u1 u2 => (RB.res ψ).rel ρ u1 u2⟩).rel DSub.id
        (.fst (f1'.dsubst τ)) (.fst ((e_ref.dsubst1 r').dsubst τ)) := hf1e.1
    have hb'ψ : (RB.res ψ).rel DSub.id (b1'.dsubst τ) (b2'.dsubst τ) := by
      simpa only [CubPer.res_rel, DSub.id_comp, ψ] using hBv.res τ hb'
    have hAfib : SemTyAt S l (Afib1.dsubst τ) (Afib2.dsubst τ)
        (HfiberPer (RT.res ψ) (RB.res ψ) (.fst (f1'.dsubst τ)) (b1'.dsubst τ)) := by
      simpa only [Afib1, Afib2, hfiber_dsubst, T1', T2', B1', B2', f1', f2', Ty.dsubst1,
        Ty.dsubst_comp, Tm.dsubst, ψ] using semTyAt_hfiber hGψ hBψ hfn12 hb'ψ
    have hKanAfib : KanTy S l (Afib1.dsubst τ) (Afib2.dsubst τ)
        (HfiberPer (RT.res ψ) (RB.res ψ) (.fst (f1'.dsubst τ)) (b1'.dsubst τ)) := by
      intro p
      simpa only [Afib1, Afib2, hfiber_dsubst, T1', T2', B1', B2', f1', f2', Ty.dsubst1,
        Ty.dsubst_comp, Tm.dsubst, ψ] using kanTy_hfiber hGψ hBψ hKanGψ hKanBψ hfn12 hb'ψ (k := p)
    have hContr : (IsContrPer (HfiberPer (RT.res ψ) (RB.res ψ) (.fst (f1'.dsubst τ)) (b1'.dsubst τ))).rel DSub.id
        (.app (.snd (f1'.dsubst τ)) (b1'.dsubst τ)) (.app (.snd (f2'.dsubst τ)) (b2'.dsubst τ)) := by
      have h0 := hf12.2 DSub.id (b1'.dsubst τ) (b2'.dsubst τ) (by simpa only [CubPer.res_rel, DSub.comp_id] using hb'ψ)
      simpa only [CubPer.res_rel, CubPer.res_id, DSub.comp_id, Tm.dsubst_id] using h0
    have hFibEq : HfiberPer (RT.res ψ) (RB.res ψ) (.fst (f1'.dsubst τ)) (b1'.dsubst τ) =
        HfiberPer ((RT.res (DSub.single r')).res τ) ((RB.res (DSub.single r')).res τ)
          (.fst ((e_ref.dsubst1 r').dsubst τ)) (b1'.dsubst τ) := by
      rw [CubPer.res_comp, CubPer.res_comp]
      exact hfiberPer_eq_fn hTvψ hBvψ hfn1e
    have hGTF : ∀ {p : Nat} (ρ : DSub p m), CofSat ρ (δ1.dsubst τ) →
        (HfiberPer (RT.res ψ) (RB.res ψ) (.fst (f1'.dsubst τ)) (b1'.dsubst τ)).rel ρ
          (((glueToFiber α1' f1' B1' g1).dsubst τ).dsubst ρ)
          (((glueToFiber α2' f2' B2' g2).dsubst τ).dsubst ρ) := by
      intro p ρ hρ
      rw [cofSat_dsubst] at hρ
      have hρψφ : CofSat (DSub.comp ρ ψ) φ_ref := cofSat_mono ρ ψ φ_ref hτφ
      have hgρ := hg_ok (DSub.comp ρ τ) hρ
      have hρψφ' : CofSat (DSub.comp (DSub.comp ρ τ) (DSub.single r')) φ_ref := by
        rwa [← DSub.comp_assoc]
      simp only [GluePer, hρψφ', ↓reduceIte] at hgρ
      have hα1ρ : CofSat DSub.id ((α1'.dsubst τ).dsubst ρ) := by
        rw [Cof.dsubst_comp]
        exact (cofSat_dsubst DSub.id _ α1').mpr (by
          simp only [α1', DSub.id_comp, Cof.dsubst1, cofSat_dsubst]
          exact (hα1 _).mpr hρψφ')
      have hgt : (HfiberPer (RT.res (DSub.comp ρ ψ)) (RB.res (DSub.comp ρ ψ))
          (.fst ((f1'.dsubst τ).dsubst ρ)) ((b1'.dsubst τ).dsubst ρ)).rel DSub.id
          (glueToFiber ((α1'.dsubst τ).dsubst ρ) ((f1'.dsubst τ).dsubst ρ) ((B1'.dsubst τ).dsubst ρ) ((g1.dsubst τ).dsubst ρ))
          (glueToFiber ((α2'.dsubst τ).dsubst ρ) ((f2'.dsubst τ).dsubst ρ) ((B2'.dsubst τ).dsubst ρ) ((g2.dsubst τ).dsubst ρ)) :=
        glueToFiber_ok (hTv hρψφ) (hBv.res_valid (DSub.comp ρ ψ)) hα1ρ
          (by
            intro q η a1 a2 ha
            have h0 := hfn12 (DSub.comp η ρ) a1 a2 (by simpa only [CubPer.res_rel, DSub.comp_id, DSub.comp_assoc] using ha)
            simpa only [CubPer.res_rel, DSub.comp_id, DSub.comp_assoc, Tm.dsubst_comp, Tm.dsubst] using h0)
          (by simpa only [CubPer.res_rel, DSub.id_comp, Tm.dsubst_comp, ψ, DSub.comp_assoc] using hgρ)
          (by
            have h0 := hgb1 (DSub.comp ρ τ) hρ
            simpa only [CubPer.res_rel, DSub.id_comp, DSub.comp_assoc, Tm.dsubst_comp, Tm.dsubst,
              Cof.dsubst_comp, Ty.dsubst_comp, ψ] using h0)
          (by
            have h0 := hgb2 (DSub.comp ρ τ) hρ
            simpa only [CubPer.res_rel, DSub.id_comp, DSub.comp_assoc, Tm.dsubst_comp, Tm.dsubst,
              Cof.dsubst_comp, Ty.dsubst_comp, ψ] using h0)
          (by
            have h0 := hBv.res (DSub.comp ρ τ) hb'
            simpa only [CubPer.res_rel, DSub.id_comp, DSub.comp_assoc, Tm.dsubst_comp, ψ] using h0)
      rw [← CubPer.res_rel_id, hfiberPer_res, CubPer.res_comp, CubPer.res_comp, Tm.dsubst]
      simpa only [glueToFiber_dsubst] using hgt
    have hCE := contrExtend_ok (β2 := δ2.dsubst τ) hAfib hKanAfib hContr
      (fun ρ => by rw [cofSat_dsubst, cofSat_dsubst]; exact hδ _) hGTF
    have h12 : (HfiberPer ((RT.res (DSub.single r')).res τ) ((RB.res (DSub.single r')).res τ)
        (.fst ((e_ref.dsubst1 r').dsubst τ)) (b1'.dsubst τ)).rel DSub.id (h1.dsubst τ) (h2.dsubst τ) := by
      rw [← hFibEq]
      simpa only [h1, h2, contrExtend_dsubst, Tm.dsubst] using hCE
    refine ⟨h12, fun hτδ => ?_⟩
    rw [← hFibEq]
    have hAfv := semTyAt_valid hAfib
    have hC1 := (perValid_isContr hAfv).refl_left hContr
    have hG1 := hAfv.refl_left (by
      simpa only [Tm.dsubst_id] using hGTF DSub.id
        ((cofSat_dsubst DSub.id τ δ1).mpr (by rwa [DSub.id_comp])))
    have hFace := contrExtend_face_eq (A1 := Afib1.dsubst τ) hAfv
      ((cofSat_dsubst DSub.id τ δ1).mpr (by rwa [DSub.id_comp])) hC1 hG1
    simpa only [h1, contrExtend_dsubst, glueToFiber_dsubst, Tm.dsubst] using hFace
  -- Step 4: assemble `wglue_ok` and `wglue_face_β_eq`
  have hB' : SemTyAt S l B1' B2' (RB.res (DSub.single r')) := semTyAt_dsubst (DSub.single r') hB
  have hKanB' : KanTy S l B1' B2' (RB.res (DSub.single r')) := kanTy_dsubst (DSub.single r') hKanB
  have hTv' : ∀ {m : Nat} {τ : DSub m k}, CofSat τ (φ_ref.dsubst1 r') →
      PerValid S ((RT.res (DSub.single r')).res τ) := fun h => by
    rw [CubPer.res_comp]; exact hTv ((cofSat_dsubst _ _ _).mp h)
  have hφ1' : ∀ {m : Nat} (τ : DSub m k), CofSat τ α1' ↔ CofSat τ (φ_ref.dsubst1 r') :=
    fun τ => by simp only [α1', Cof.dsubst1, cofSat_dsubst]; exact hα1 _
  have hφ2' : ∀ {m : Nat} (τ : DSub m k), CofSat τ α2' ↔ CofSat τ (φ_ref.dsubst1 r') :=
    fun τ => by simp only [α2', Cof.dsubst1, cofSat_dsubst]; exact hα2 _
  have he1' : ∀ {m : Nat} (τ : DSub m k), CofSat τ (φ_ref.dsubst1 r') →
      (EquivPer ((RT.res (DSub.single r')).res τ) ((RB.res (DSub.single r')).res τ)).rel DSub.id
        (f1'.dsubst τ) ((e_ref.dsubst1 r').dsubst τ) := fun τ hτ => by
    simp only [f1', CubPer.res_comp, Tm.dsubst1, Tm.dsubst_comp]
    exact he1 _ ((cofSat_dsubst _ _ _).mp hτ)
  have hWok := wglue_ok (T1 := T1') (T2 := T2') hTv' hB' hKanB' hφ1' hφ2' he1'
    (fun τ hτ => (hH_ok τ hτ).1)
    (by simpa only [CubPer.res_rel, DSub.id_comp] using hb')
    hδ
    (fun τ hτφ hτδ => (hH_ok τ hτφ).2 hτδ)
    (fun τ hτ => by simpa only [CubPer.res_rel] using hgb1 τ hτ)
    (fun τ hτ => by simpa only [CubPer.res_rel] using hgb2 τ hτ)
  have hResEq : GluePer (φ_ref.dsubst1 r') (e_ref.dsubst1 r') (RT.res (DSub.single r')) (RB.res (DSub.single r')) =
      (GluePer φ_ref e_ref RT RB).res (DSub.single r') :=
    (gluePer_res_false φ_ref e_ref RT RB (DSub.single r')).symm
  rw [hResEq, CubPer.res_rel, DSub.id_comp] at hWok
  refine ⟨hWok, fun hδ0 => ?_⟩
  have hWface := wglue_face_β_eq (T1 := T1') hTv' (hBv.res_valid (DSub.single r')) hδ0 hφ1' he1'
    (by
      rw [hResEq, CubPer.res_rel, DSub.id_comp]
      simpa only [Tm.dsubst_id, DSub.id_comp] using hGv.refl_left (hg_ok DSub.id hδ0))
    (fun τ hτ => (hH_ok τ hτ).2 (cofSat_id_mono τ hδ0))
    (fun τ => by simpa only [CubPer.res_rel] using hgb1 τ (cofSat_id_mono τ hδ0))
  rw [hResEq, CubPer.res_rel, DSub.id_comp] at hWface
  exact hWface

/-- Semantic `comGlueReduct` + boundary equations on `r = r'`, `c`, and `∀i. α`. -/
theorem comGlueReduct_ok_and_faces {S : Sig} {l k : Nat}
    {φ_ref : Cof (k + 1)} {e_ref : Tm (k + 1) 0} {RT RB : CubPer (k + 1)}
    {α1 α2 : Cof (k + 1)} {T1 T2 B1 B2 : Ty (k + 1) 0} {f1 f2 : Tm (k + 1) 0}
    (hG : ∀ {m : Nat} (ψ : DSub m (k + 1)), CofSat ψ φ_ref →
      SemTyAt S l (T1.dsubst ψ) (T2.dsubst ψ) (RT.res ψ))
    (hKanG : ∀ {m : Nat} (ψ : DSub m (k + 1)), CofSat ψ φ_ref →
      KanTy S l (T1.dsubst ψ) (T2.dsubst ψ) (RT.res ψ))
    (hB : SemTyAt S l B1 B2 RB) (hKanB : KanTy S l B1 B2 RB)
    (hα1 : ∀ {m : Nat} (ψ : DSub m (k + 1)), CofSat ψ α1 ↔ CofSat ψ φ_ref)
    (hα2 : ∀ {m : Nat} (ψ : DSub m (k + 1)), CofSat ψ α2 ↔ CofSat ψ φ_ref)
    (he1 : ∀ {m : Nat} (ψ : DSub m (k + 1)), CofSat ψ φ_ref →
      (EquivPer (RT.res ψ) (RB.res ψ)).rel DSub.id (f1.dsubst ψ) (e_ref.dsubst ψ))
    (he2 : ∀ {m : Nat} (ψ : DSub m (k + 1)), CofSat ψ φ_ref →
      (EquivPer (RT.res ψ) (RB.res ψ)).rel DSub.id (f2.dsubst ψ) (e_ref.dsubst ψ))
    {r r' : Dim k} {c1 c2 : Cof k} {t1 t2 : Tm (k + 1) 0} {b1 b2 : Tm k 0}
    (hc : ∀ {m : Nat} (τ : DSub m k), CofSat τ c1 ↔ CofSat τ c2)
    (ht : ∀ {m : Nat} (τ : DSub m k), CofSat τ c1 →
      (GluePer φ_ref e_ref RT RB).rel (DSub.lift τ) (t1.dsubst (DSub.lift τ)) (t2.dsubst (DSub.lift τ)))
    (hb : (GluePer φ_ref e_ref RT RB).rel (DSub.single r) b1 b2)
    (hbd : ∀ {m : Nat} (τ : DSub m k), CofSat τ c1 →
      (GluePer φ_ref e_ref RT RB).rel (DSub.comp τ (DSub.single r)) ((t1.dsubst1 r).dsubst τ) (b1.dsubst τ)) :
    (GluePer φ_ref e_ref RT RB).rel (DSub.single r')
      (comGlueReduct α1 T1 f1 B1 r r' c1 t1 b1) (comGlueReduct α2 T2 f2 B2 r r' c2 t2 b2) ∧
    (r = r' →
      (GluePer φ_ref e_ref RT RB).rel (DSub.single r')
        (comGlueReduct α1 T1 f1 B1 r r' c1 t1 b1) b1) ∧
    (CofSat DSub.id c1 →
      (GluePer φ_ref e_ref RT RB).rel (DSub.single r')
        (comGlueReduct α1 T1 f1 B1 r r' c1 t1 b1) (t1.dsubst1 r')) ∧
    (CofSat DSub.id (.call α1) →
      (GluePer φ_ref e_ref RT RB).rel (DSub.single r')
        (comGlueReduct α1 T1 f1 B1 r r' c1 t1 b1) (.com T1 r r' c1 t1 b1)) := by
  have hBv := semTyAt_valid hB
  have hTv : ∀ {m : Nat} {ψ : DSub m (k + 1)}, CofSat ψ φ_ref → PerValid S (RT.res ψ) :=
    fun h => semTyAt_valid (hG _ h)
  have heRef : ∀ {m : Nat} {ψ : DSub m (k + 1)}, CofSat ψ φ_ref →
      (EquivPer (RT.res ψ) (RB.res ψ)).rel DSub.id (e_ref.dsubst ψ) (e_ref.dsubst ψ) :=
    fun h => (perValid_equiv (hTv h) (hBv.res_valid _)).refl_right (he1 _ h)
  have hGv := perValid_glue hTv hBv heRef
  let fillT1 : Tm (k + 1) 0 := .com (T1.dsubst DSub.wk1) r.dshift (.var 0) c1.dshift (t1.dsubst DSub.wk1) b1.dshift
  let fillT2 : Tm (k + 1) 0 := .com (T2.dsubst DSub.wk1) r.dshift (.var 0) c2.dshift (t2.dsubst DSub.wk1) b2.dshift
  let c1_ext : Cof k := .cor c1 (.call α1)
  let c2_ext : Cof k := .cor c2 (.call α2)
  let t1_ext : Tm (k + 1) 0 := .split c1.dshift t1 (Cof.call α1).dshift fillT1
  let t2_ext : Tm (k + 1) 0 := .split c2.dshift t2 (Cof.call α2).dshift fillT2
  -- Helper: on `CofSat τ (.call α1)`, `fillT1[τ.lift] ~ fillT2[τ.lift]` and agrees with `t1` on `c1` and `b1` at `r`
  have hFillAt : ∀ {p : Nat} (η : DSub p (k + 1)), CofSat (DSub.comp η DSub.shift) (.call α1) →
      RT.rel η (fillT1.dsubst η) (fillT2.dsubst η) ∧
      (CofSat (DSub.comp η DSub.shift) c1 → RT.rel η (fillT1.dsubst η) (t1.dsubst η)) ∧
      (r.subst (DSub.comp η DSub.shift) = η 0 → RT.rel η (fillT1.dsubst η) (b1.dsubst (DSub.comp η DSub.shift))) := by
    intro p η hηall
    let ρ : DSub p k := DSub.comp η DSub.shift
    have hρall : CofSat (DSub.lift ρ) φ_ref := (hα1 (DSub.lift ρ)).mp hηall
    have hSub : DSub.comp (DSub.single (η 0)) (DSub.lift ρ) = η := dsub_factor_lift η
    have hηφ : CofSat η φ_ref := by rw [← hSub]; exact cofSat_mono (DSub.single (η 0)) (DSub.lift ρ) φ_ref hρall
    have hGρ := hG (DSub.lift ρ) hρall
    have hKanGρ : KanTy S l (T1.dsubst (DSub.lift ρ)) (T2.dsubst (DSub.lift ρ)) (RT.res (DSub.lift ρ)) :=
      hKanG (DSub.lift ρ) hρall
    have hFillEq : ∀ (T : Ty (k + 1) 0) (c : Cof k) (t : Tm (k + 1) 0) (b : Tm k 0),
        (Tm.com (T.dsubst DSub.wk1) r.dshift (.var 0) c.dshift (t.dsubst DSub.wk1) b.dshift).dsubst η =
        .com (T.dsubst (DSub.lift ρ)) (r.subst ρ) (η 0) (c.dsubst ρ) (t.dsubst (DSub.lift ρ)) (b.dsubst ρ) := by
      intro T c t b
      have h1 : DSub.comp (DSub.lift η) DSub.wk1 = DSub.lift ρ := dsub_lift_comp_wk1 η
      simp only [Tm.dsubst, Ty.dsubst_comp, Tm.dsubst_comp, Cof.dshift, Cof.dsubst_comp,
        Dim.dshift, Dim.subst_comp, Tm.dshift, Dim.subst_var, h1, ρ]
    have hFill12 : RT.rel η (fillT1.dsubst η) (fillT2.dsubst η) := by
      rw [hFillEq T1 c1 t1 b1, hFillEq T2 c2 t2 b2]
      have h0 := KanTy.at_id hKanGρ (semTyAt_refl_left hGρ) (semTyAt_refl_right hGρ)
        (r.subst ρ) (η 0) (c1.dsubst ρ) (c2.dsubst ρ)
        (t1.dsubst (DSub.lift ρ)) (t2.dsubst (DSub.lift ρ)) (b1.dsubst ρ) (b2.dsubst ρ)
        (fun ξ => by rw [cofSat_dsubst, cofSat_dsubst]; exact hc _)
        (fun ξ hξ => by
          rw [cofSat_dsubst] at hξ
          have h1 := ht (DSub.comp ξ ρ) hξ
          have hξφ : CofSat (DSub.lift (DSub.comp ξ ρ)) φ_ref := by
            rw [← DSub.lift_comp]; exact cofSat_mono (DSub.lift ξ) (DSub.lift ρ) φ_ref hρall
          simp only [GluePer, hξφ, ↓reduceIte] at h1
          simpa only [CubPer.res_rel, Tm.dsubst_comp, DSub.lift_comp] using h1)
        (by
          have h1 := hGv.res ρ hb
          have hρrφ : CofSat (DSub.comp ρ (DSub.single r)) φ_ref := by
            rw [← dsub_single_comp_lift]; exact cofSat_mono (DSub.single (r.subst ρ)) (DSub.lift ρ) φ_ref hρall
          simp only [GluePer, hρrφ, ↓reduceIte] at h1
          simpa only [CubPer.res_rel, dsub_single_comp_lift] using h1)
        (fun ξ hξ => by
          rw [cofSat_dsubst] at hξ
          have h1 := hbd (DSub.comp ξ ρ) hξ
          have hξrφ : CofSat (DSub.comp (DSub.comp ξ ρ) (DSub.single r)) φ_ref := by
            rw [← dsub_single_comp_lift, ← DSub.lift_comp, DSub.comp_assoc (DSub.single _)]
            exact cofSat_mono (DSub.comp (DSub.single (r.subst (DSub.comp ξ ρ))) (DSub.lift ξ)) (DSub.lift ρ) φ_ref hρall
          simp only [GluePer, hξrφ, ↓reduceIte] at h1
          rw [CubPer.res_rel, ← DSub.comp_assoc ξ, dsub_single_comp_lift, DSub.comp_assoc,
            ← Tm.dsubst1_dsubst, Tm.dsubst_comp, Tm.dsubst_comp]
          simpa only [Tm.dsubst1, Tm.dsubst_comp] using h1)
      simpa only [CubPer.res_rel, hSub] using h0
    refine ⟨hFill12, fun hηc => ?_, fun hηr => ?_⟩
    · rw [hFillEq T1 c1 t1 b1]
      have hTvρ := hTv hρall
      have htη : RT.rel η (t1.dsubst η) (t1.dsubst η) := by
        have h1 := hGv.res (DSub.single (η 0)) (ht ρ hηc)
        rw [hSub] at h1
        simp only [GluePer, hηφ, ↓reduceIte] at h1
        rw [Tm.dsubst_comp, Tm.dsubst_comp, hSub] at h1
        have h1' : (RT.res η).rel DSub.id (t1.dsubst η) (t2.dsubst η) := by
          simpa only [CubPer.res_rel, DSub.id_comp] using h1
        simpa only [CubPer.res_rel, DSub.id_comp] using (hTv hηφ).refl_left h1'
      have h0 := com_face_eq hTvρ
        (A := T1.dsubst (DSub.lift ρ)) (r := r.subst ρ) (r' := η 0) (φ := c1.dsubst ρ)
        (t := t1.dsubst (DSub.lift ρ)) (b := b1.dsubst ρ)
        ((cofSat_dsubst DSub.id ρ c1).mpr (by rwa [DSub.id_comp]))
        (by
          show RT.rel (DSub.comp (DSub.single (η 0)) (DSub.lift ρ)) _ _
          rw [hSub, Tm.dsubst1, Tm.dsubst_comp, hSub]
          exact htη)
        (fun ξ hrrξ => by
          have hbd1 := hbd (DSub.comp ξ ρ) (cofSat_mono ξ ρ c1 hηc)
          have hrr'' : r.subst (DSub.comp ξ ρ) = (η 0).subst ξ := by
            simpa only [Dim.subst_comp] using hrrξ
          have hξrφ : CofSat (DSub.comp (DSub.comp ξ ρ) (DSub.single r)) φ_ref := by
            rw [← dsub_single_comp_lift, ← DSub.lift_comp, DSub.comp_assoc (DSub.single _)]
            exact cofSat_mono (DSub.comp (DSub.single (r.subst (DSub.comp ξ ρ))) (DSub.lift ξ)) (DSub.lift ρ) φ_ref hρall
          simp only [GluePer, hξrφ, ↓reduceIte] at hbd1
          have hd : DSub.comp (DSub.comp ξ (DSub.single (η 0))) (DSub.lift ρ) =
              DSub.comp (DSub.comp ξ ρ) (DSub.single r) := by
            rw [dsub_comp_single, ← hrr'', ← Dim.subst_comp, ← dsub_comp_single,
              ← DSub.comp_assoc, dsub_single_comp_lift, DSub.comp_assoc]
          have htm : ((t1.dsubst (DSub.lift ρ)).dsubst1 (η 0)).dsubst ξ =
              (t1.dsubst1 r).dsubst (DSub.comp ξ ρ) := by
            rw [Tm.dsubst1, Tm.dsubst_comp, Tm.dsubst_comp, DSub.comp_assoc, hd, Tm.dsubst1, Tm.dsubst_comp]
            simp only [ρ, DSub.comp_assoc]
          rw [CubPer.res_rel, hd, htm]
          have hbd1' : (RT.res (DSub.comp (DSub.comp ξ ρ) (DSub.single r))).rel DSub.id
              ((t1.dsubst1 r).dsubst (DSub.comp ξ ρ)) ((b1.dsubst ρ).dsubst ξ) := by
            simpa only [CubPer.res_rel, DSub.id_comp, Tm.dsubst_comp] using hbd1
          have hsym := (hTv hξrφ).sym hbd1'
          simpa only [CubPer.res_rel, DSub.id_comp, Tm.dsubst_comp, DSub.comp_assoc, ρ] using hsym)
      rw [Tm.dsubst1, Tm.dsubst_comp, hSub] at h0
      simpa only [CubPer.res_rel, hSub] using h0
    · rw [hFillEq T1 c1 t1 b1]
      have hTvρ := hTv hρall
      have hbρ : RT.rel η (b1.dsubst ρ) (b1.dsubst ρ) := by
        have h1 := hGv.res ρ (hGv.refl_left hb)
        have hd : DSub.comp ρ (DSub.single r) = η := by
          rw [← dsub_single_comp_lift, hηr, hSub]
        rw [hd] at h1
        simp only [GluePer, hηφ, ↓reduceIte] at h1
        exact h1
      have h0 := com_refl_eq hTvρ
        (A := T1.dsubst (DSub.lift ρ)) (φ := c1.dsubst ρ)
        (t := t1.dsubst (DSub.lift ρ)) (b := b1.dsubst ρ)
        hηr
        (by
          show RT.rel (DSub.comp (DSub.single (η 0)) (DSub.lift ρ)) _ _
          rw [hSub]; exact hbρ)
      simpa only [CubPer.res_rel, hSub] using h0
  -- Check premises of `icomGlue_ok_and_face` for `c1_ext`, `c2_ext`, `t1_ext`, `t2_ext`
  have hcExt : ∀ {m : Nat} (τ : DSub m k), CofSat τ c1_ext ↔ CofSat τ c2_ext := fun τ =>
    or_congr (hc τ) ((hα1 (DSub.lift τ)).trans (hα2 (DSub.lift τ)).symm)
  have htExt : ∀ {m : Nat} (τ : DSub m k), CofSat τ c1_ext →
      (GluePer φ_ref e_ref RT RB).rel (DSub.lift τ)
        (t1_ext.dsubst (DSub.lift τ)) (t2_ext.dsubst (DSub.lift τ)) := by
    intro m τ hτ
    have hcov : CofSat DSub.id (.cor (c1.dshift.dsubst (DSub.lift τ)) ((Cof.call α1).dshift.dsubst (DSub.lift τ))) := by
      simp only [Cof.dshift, CofSat, cofSat_dsubst, DSub.id_comp, dsub_lift_comp_shift]
      rcases hτ with h1 | h2
      · exact Or.inl (cofSat_mono DSub.shift τ c1 h1)
      · exact Or.inr (cofSat_mono DSub.shift τ (.call α1) h2)
    refine split_ok hGv
      (fun η => by
        simp only [Cof.dshift, cofSat_dsubst]
        rw [← DSub.comp_assoc η (DSub.lift τ) DSub.shift, dsub_lift_comp_shift, DSub.comp_assoc]
        exact hc _)
      (fun η => by
        simp only [Cof.dshift, cofSat_dsubst]
        rw [← DSub.comp_assoc η (DSub.lift τ) DSub.shift, dsub_lift_comp_shift, DSub.comp_assoc]
        exact (hα1 _).trans (hα2 _).symm)
      hcov
      (fun η hη => by
        simp only [Cof.dshift, cofSat_dsubst] at hη
        rw [← DSub.comp_assoc η (DSub.lift τ) DSub.shift, dsub_lift_comp_shift, DSub.comp_assoc] at hη
        have h0 := hGv.res (DSub.single (η 0)) (ht (DSub.comp (DSub.comp η DSub.shift) τ) hη)
        have hsub : DSub.comp (DSub.single (η 0)) (DSub.lift (DSub.comp (DSub.comp η DSub.shift) τ)) =
            DSub.comp η (DSub.lift τ) := by
          rw [← DSub.lift_comp, DSub.comp_assoc, dsub_factor_lift]
        rw [Tm.dsubst_comp, Tm.dsubst_comp, hsub] at h0
        simpa only [Tm.dsubst_comp] using h0)
      (fun η hη => by
        simp only [Cof.dshift, cofSat_dsubst] at hη
        rw [← DSub.comp_assoc η (DSub.lift τ) DSub.shift, dsub_lift_comp_shift, DSub.comp_assoc] at hη
        have hηall : CofSat (DSub.comp (DSub.comp η (DSub.lift τ)) DSub.shift) (.call α1) := by
          rwa [← DSub.comp_assoc, dsub_lift_comp_shift, DSub.comp_assoc]
        have hηφ : CofSat (DSub.comp η (DSub.lift τ)) φ_ref := by
          rw [← dsub_factor_lift (DSub.comp η (DSub.lift τ))]
          exact cofSat_mono (DSub.single _) _ φ_ref ((hα1 _).mp hηall)
        simp only [GluePer, hηφ, ↓reduceIte, Tm.dsubst_comp]
        exact (hFillAt (DSub.comp η (DSub.lift τ)) hηall).1)
      (fun η hηc hηa => by
        simp only [Cof.dshift, cofSat_dsubst] at hηc hηa
        rw [← DSub.comp_assoc η (DSub.lift τ) DSub.shift, dsub_lift_comp_shift, DSub.comp_assoc] at hηc hηa
        have hηall : CofSat (DSub.comp (DSub.comp η (DSub.lift τ)) DSub.shift) (.call α1) := by
          rwa [← DSub.comp_assoc, dsub_lift_comp_shift, DSub.comp_assoc]
        have hηc' : CofSat (DSub.comp (DSub.comp η (DSub.lift τ)) DSub.shift) c1 := by
          rwa [← DSub.comp_assoc, dsub_lift_comp_shift, DSub.comp_assoc]
        have hηφ : CofSat (DSub.comp η (DSub.lift τ)) φ_ref := by
          rw [← dsub_factor_lift (DSub.comp η (DSub.lift τ))]
          exact cofSat_mono (DSub.single _) _ φ_ref ((hα1 _).mp hηall)
        simp only [GluePer, hηφ, ↓reduceIte, Tm.dsubst_comp]
        have h0 : (RT.res (DSub.comp η (DSub.lift τ))).rel DSub.id
            (fillT1.dsubst (DSub.comp η (DSub.lift τ))) (t1.dsubst (DSub.comp η (DSub.lift τ))) := by
          simpa only [CubPer.res_rel, DSub.id_comp] using (hFillAt (DSub.comp η (DSub.lift τ)) hηall).2.1 hηc'
        simpa only [CubPer.res_rel, DSub.id_comp] using (hTv hηφ).sym h0)
  have hbdExt : ∀ {m : Nat} (τ : DSub m k), CofSat τ c1_ext →
      (GluePer φ_ref e_ref RT RB).rel (DSub.comp τ (DSub.single r))
        ((t1_ext.dsubst1 r).dsubst τ) (b1.dsubst τ) := by
    intro m τ hτ
    have hEq : (t1_ext.dsubst1 r).dsubst τ =
        .split (c1.dsubst τ) ((t1.dsubst1 r).dsubst τ) ((Cof.call α1).dsubst τ) ((fillT1.dsubst1 r).dsubst τ) := by
      simp only [t1_ext, Tm.dsubst1, Tm.dsubst, Cof.dshift, Cof.dsubst_comp, DSub.single_shift,
        Cof.dsubst_id, Tm.dsubst_comp]
    rw [hEq]
    rcases hτ with hcτ | hallτ
    · have h0 := hbd τ hcτ
      exact hGv.trans (split_l_eq hGv ((cofSat_dsubst DSub.id τ c1).mpr (by rwa [DSub.id_comp])) (hGv.refl_left h0)) h0
    · have hηall : CofSat (DSub.comp (DSub.comp τ (DSub.single r)) DSub.shift) (.call α1) := by
        rw [← DSub.comp_assoc, DSub.single_shift, DSub.comp_id]; exact hallτ
      have hηr : r.subst (DSub.comp (DSub.comp τ (DSub.single r)) DSub.shift) = (DSub.comp τ (DSub.single r)) 0 := by
        rw [← DSub.comp_assoc, DSub.single_shift, DSub.comp_id]; rfl
      have hηφ : CofSat (DSub.comp τ (DSub.single r)) φ_ref := by
        rw [← dsub_single_comp_lift]; exact cofSat_mono (DSub.single (r.subst τ)) (DSub.lift τ) φ_ref ((hα1 _).mp hallτ)
      have hFillB : (GluePer φ_ref e_ref RT RB).rel (DSub.comp τ (DSub.single r))
          ((fillT1.dsubst1 r).dsubst τ) (b1.dsubst τ) := by
        simp only [GluePer, hηφ, ↓reduceIte, Tm.dsubst1, Tm.dsubst_comp]
        have h0 := (hFillAt (DSub.comp τ (DSub.single r)) hηall).2.2 hηr
        rwa [← DSub.comp_assoc, DSub.single_shift, DSub.comp_id] at h0
      have hSp := split_r_eq hGv ((cofSat_dsubst DSub.id τ (.call α1)).mpr (by rwa [DSub.id_comp]))
        (hGv.refl_left hFillB)
        (fun ξ hξ => by
          rw [cofSat_dsubst] at hξ
          have h0 := hbd (DSub.comp ξ τ) hξ
          have hfb := hGv.res ξ hFillB
          rw [← Tm.dsubst_comp, ← Tm.dsubst_comp, ← DSub.comp_assoc] at h0
          exact hGv.trans h0 (hGv.sym hfb))
      exact hGv.trans hSp hFillB
  obtain ⟨hIcom, hIface⟩ := icomGlue_ok_and_face hG hKanG hB hKanB hα1 hα2 he1 he2 hcExt htExt hb hbdExt
  refine ⟨hIcom, fun hrr => ?_, fun hc0 => ?_, fun hall0 => ?_⟩
  · subst hrr
    have h1 := hIface (Or.inr rfl)
    have hSp := split_r_eq hGv (φ1 := c1_ext) (ψ1 := .ceq r r) (t1 := t1_ext.dsubst1 r) (u1 := b1)
      rfl (hGv.refl_left hb) (fun τ hτ => by
        have h0 := hbdExt τ (by simpa only [DSub.comp_id] using hτ)
        simpa only [DSub.comp_id] using h0)
    exact hGv.trans h1 hSp
  · have h1 := hIface (Or.inl (Or.inl hc0))
    have ht1_ext_r' : (GluePer φ_ref e_ref RT RB).rel (DSub.single r') (t1_ext.dsubst1 r') (t1_ext.dsubst1 r') := by
      have h0 := hGv.res (DSub.single r') (htExt DSub.id (Or.inl hc0))
      rw [DSub.lift_id, Tm.dsubst_id, Tm.dsubst_id, DSub.comp_id, ← Tm.dsubst1] at h0
      exact hGv.refl_left h0
    have hSp1 := split_l_eq hGv (φ1 := c1_ext) (ψ1 := .ceq r r') (u1 := b1) (Or.inl hc0) ht1_ext_r'
    have ht1_r' : (GluePer φ_ref e_ref RT RB).rel (DSub.single r') (t1.dsubst1 r') (t1.dsubst1 r') := by
      have h0 := hGv.res (DSub.single r') (ht DSub.id hc0)
      rw [DSub.lift_id, Tm.dsubst_id, Tm.dsubst_id, DSub.comp_id, ← Tm.dsubst1] at h0
      exact hGv.refl_left h0
    have hEqT : t1_ext.dsubst1 r' = .split c1 (t1.dsubst1 r') (.call α1) (fillT1.dsubst1 r') := by
      simp only [t1_ext, Tm.dsubst1, Tm.dsubst, Cof.dshift, Cof.dsubst_comp, DSub.single_shift, Cof.dsubst_id]
    have hSp2 : (GluePer φ_ref e_ref RT RB).rel (DSub.single r') (t1_ext.dsubst1 r') (t1.dsubst1 r') := by
      rw [hEqT]; exact split_l_eq hGv hc0 ht1_r'
    exact hGv.trans h1 (hGv.trans hSp1 hSp2)
  · have h1 := hIface (Or.inl (Or.inr hall0))
    have ht1_ext_r' : (GluePer φ_ref e_ref RT RB).rel (DSub.single r') (t1_ext.dsubst1 r') (t1_ext.dsubst1 r') := by
      have h0 := hGv.res (DSub.single r') (htExt DSub.id (Or.inr hall0))
      rw [DSub.lift_id, Tm.dsubst_id, Tm.dsubst_id, DSub.comp_id, ← Tm.dsubst1] at h0
      exact hGv.refl_left h0
    have hSp1 := split_l_eq hGv (φ1 := c1_ext) (ψ1 := .ceq r r') (u1 := b1) (Or.inr hall0) ht1_ext_r'
    have hFillEq : fillT1.dsubst1 r' = .com T1 r r' c1 t1 b1 := by
      simp only [fillT1, Tm.dsubst1, Tm.dsubst, Ty.dsubst_comp, Tm.dsubst_comp,
        Cof.dshift, Cof.dsubst_comp, Dim.dshift, Dim.subst_comp, Tm.dshift,
        DSub.single_shift, DSub.lift_single_wk1, Ty.dsubst_id, Tm.dsubst_id,
        Cof.dsubst_id, Dim.subst_id, Dim.subst_var, DSub.single, Fin.cases_zero]
    have hηall : CofSat (DSub.comp (DSub.single r') DSub.shift) (.call α1) := by
      rw [DSub.single_shift]; exact hall0
    have hηφ : CofSat (DSub.single r') φ_ref := by
      have hall0' : CofSat DSub.id α1 := by simpa only [CofSat, DSub.lift_id] using hall0
      have h0 := (hα1 DSub.id).mp hall0'
      simpa only [DSub.comp_id] using cofSat_mono (DSub.single r') DSub.id φ_ref h0
    have hFillR : (GluePer φ_ref e_ref RT RB).rel (DSub.single r') (fillT1.dsubst1 r') (fillT1.dsubst1 r') := by
      simp only [GluePer, hηφ, ↓reduceIte, Tm.dsubst1]
      have h0 : (RT.res (DSub.single r')).rel DSub.id (fillT1.dsubst (DSub.single r')) (fillT2.dsubst (DSub.single r')) := by
        simpa only [CubPer.res_rel, DSub.id_comp] using (hFillAt (DSub.single r') hηall).1
      simpa only [CubPer.res_rel, DSub.id_comp] using (hTv hηφ).refl_left h0
    have hEqT : t1_ext.dsubst1 r' = .split c1 (t1.dsubst1 r') (.call α1) (fillT1.dsubst1 r') := by
      simp only [t1_ext, Tm.dsubst1, Tm.dsubst, Cof.dshift, Cof.dsubst_comp, DSub.single_shift, Cof.dsubst_id]
    have hSp2 : (GluePer φ_ref e_ref RT RB).rel (DSub.single r') (t1_ext.dsubst1 r') (fillT1.dsubst1 r') := by
      rw [hEqT]
      refine split_r_eq hGv hall0 hFillR (fun τ hτ => ?_)
      have hτall : CofSat (DSub.comp (DSub.comp τ (DSub.single r')) DSub.shift) (.call α1) := by
        rw [← DSub.comp_assoc, DSub.single_shift, DSub.comp_id]
        exact cofSat_id_mono τ hall0
      have hτc : CofSat (DSub.comp (DSub.comp τ (DSub.single r')) DSub.shift) c1 := by
        rwa [← DSub.comp_assoc, DSub.single_shift, DSub.comp_id]
      have hτφ : CofSat (DSub.comp τ (DSub.single r')) φ_ref := cofSat_mono τ (DSub.single r') φ_ref hηφ
      simp only [GluePer, hτφ, ↓reduceIte, Tm.dsubst1, Tm.dsubst_comp]
      have h0 : (RT.res (DSub.comp τ (DSub.single r'))).rel DSub.id
          (fillT1.dsubst (DSub.comp τ (DSub.single r'))) (t1.dsubst (DSub.comp τ (DSub.single r'))) := by
        simpa only [CubPer.res_rel, DSub.id_comp] using (hFillAt (DSub.comp τ (DSub.single r')) hτall).2.1 hτc
      simpa only [CubPer.res_rel, DSub.id_comp] using (hTv hτφ).sym h0
    rw [← hFillEq]
    exact hGv.trans h1 (hGv.trans hSp1 hSp2)

/-- `Glue` is `KanTy` (Angiuli et al. §2.11). -/
theorem kanTy_glue {S : Sig} {l d : Nat} {T1 T2 G10 G20 B10 B20 : Ty d 0}
    {φ : Cof d} {e : Tm d 0} {RT RB : CubPer d}
    (hG0 : ∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ →
      SemTyAt S l (G10.dsubst ψ) (G20.dsubst ψ) (RT.res ψ))
    (hB0 : SemTyAt S l B10 B20 RB)
    (he0 : ∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ →
      (EquivPer (RT.res ψ) (RB.res ψ)).rel DSub.id (e.dsubst ψ) (e.dsubst ψ))
    (hKanG0 : ∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ →
      KanTy S l (G10.dsubst ψ) (G20.dsubst ψ) (RT.res ψ))
    (hKanB0 : KanTy S l B10 B20 RB)
    (hKanFace : ∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ →
      KanTy S l (T1.dsubst ψ) (T2.dsubst ψ) (RT.res ψ))
    (hFace1 : ∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ →
      SemTyAt S l (T1.dsubst ψ) (G10.dsubst ψ) (RT.res ψ))
    (hFace2 : ∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ →
      SemTyAt S l (T2.dsubst ψ) (G20.dsubst ψ) (RT.res ψ))
    (hBr : ∀ {k : Nat} (ψ : DSub k d), ¬ CofSat ψ φ →
      ∃ (φ1 φ2 : Cof k) (G1 G2 B1 B2 : Ty k 0) (e1 e2 : Tm k 0),
        cofEvalId φ1 = false ∧ cofEvalId φ2 = false ∧
        TySteps S (T1.dsubst ψ) (.glue φ1 G1 e1 B1) ∧ TySteps S (T2.dsubst ψ) (.glue φ2 G2 e2 B2) ∧
        (∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 ↔ CofSat τ (φ.dsubst ψ)) ∧
        (∀ {m : Nat} (τ : DSub m k), CofSat τ φ2 ↔ CofSat τ (φ.dsubst ψ)) ∧
        (∀ {m : Nat} (τ : DSub m k), CofSat τ (φ.dsubst ψ) →
          SemTyAt S l (G1.dsubst τ) ((G10.dsubst ψ).dsubst τ) ((RT.res ψ).res τ)) ∧
        (∀ {m : Nat} (τ : DSub m k), CofSat τ (φ.dsubst ψ) →
          SemTyAt S l (G2.dsubst τ) ((G20.dsubst ψ).dsubst τ) ((RT.res ψ).res τ)) ∧
        SemTyAt S l B1 (B10.dsubst ψ) (RB.res ψ) ∧ SemTyAt S l B2 (B20.dsubst ψ) (RB.res ψ) ∧
        (∀ {m : Nat} (τ : DSub m k), CofSat τ (φ.dsubst ψ) →
          (EquivPer ((RT.res ψ).res τ) ((RB.res ψ).res τ)).rel DSub.id (e1.dsubst τ) ((e.dsubst ψ).dsubst τ) ∧
          (EquivPer ((RT.res ψ).res τ) ((RB.res ψ).res τ)).rel DSub.id (e2.dsubst τ) ((e.dsubst ψ).dsubst τ))) :
    KanTy S l T1 T2 (GluePer φ e RT RB) := by
  have hBv0 := semTyAt_valid hB0
  have hTv0 : ∀ {k : Nat} {ψ : DSub k d}, CofSat ψ φ → PerValid S (RT.res ψ) :=
    fun h => semTyAt_valid (hG0 _ h)
  have hGv0 := perValid_glue hTv0 hBv0 (fun h => he0 _ h)
  intro k σ A1 A2 hA1 hA2 r r' φ1 φ2 t1 t2 b1 b2 hφ ht hb hbd
  by_cases hσφ : CofSat σ φ
  · have hRes : (GluePer φ e RT RB).res σ = RT.res σ := gluePer_res_true hσφ
    rw [hRes] at hA1 hA2
    have h0 := KanTy.at_id (hKanFace σ hσφ) hA1 hA2 r r' φ1 φ2 t1 t2 b1 b2 hφ
      (fun τ hτ => by
        have h1 := ht τ hτ
        have hτφ : CofSat (DSub.comp (DSub.lift τ) σ) φ := cofSat_mono (DSub.lift τ) σ φ hσφ
        simp only [GluePer, hτφ, ↓reduceIte] at h1
        simpa only [CubPer.res_rel] using h1)
      (by
        have h1 := hb
        have hrφ : CofSat (DSub.comp (DSub.single r) σ) φ := cofSat_mono (DSub.single r) σ φ hσφ
        simp only [GluePer, hrφ, ↓reduceIte] at h1
        simpa only [CubPer.res_rel] using h1)
      (fun τ hτ => by
        have h1 := hbd τ hτ
        have hτrφ : CofSat (DSub.comp τ (DSub.comp (DSub.single r) σ)) φ := by
          rw [DSub.comp_assoc]
          exact cofSat_mono (DSub.comp τ (DSub.single r)) σ φ hσφ
        simp only [GluePer, hτrφ, ↓reduceIte] at h1
        simpa only [CubPer.res_rel, DSub.comp_assoc] using h1)
    have hr'φ : CofSat (DSub.comp (DSub.single r') σ) φ := cofSat_mono (DSub.single r') σ φ hσφ
    simp only [GluePer, hr'φ, ↓reduceIte]
    simpa only [CubPer.res_rel] using h0
  · -- Off the face `φ`: extract heads at any `ψ` with `¬ CofSat ψ φ`
    have hHead1Fn : ∀ {m : Nat} (ψ : DSub m d), ¬ CofSat ψ φ → ∀ {A : Ty m 0},
        SemTyAt S l A (T1.dsubst ψ) ((GluePer φ e RT RB).res ψ) →
        ∃ (α : Cof m) (G B : Ty m 0) (e' : Tm m 0),
          cofEvalId α = false ∧ TySteps S A (.glue α G e' B) ∧
          (∀ {p : Nat} (ρ : DSub p m), CofSat ρ α ↔ CofSat ρ (φ.dsubst ψ)) ∧
          (∀ {p : Nat} (ρ : DSub p m), CofSat ρ (φ.dsubst ψ) →
            SemTyAt S l (G.dsubst ρ) (G10.dsubst (DSub.comp ρ ψ)) (RT.res (DSub.comp ρ ψ))) ∧
          SemTyAt S l B (B10.dsubst ψ) (RB.res ψ) ∧
          (∀ {p : Nat} (ρ : DSub p m), CofSat ρ (φ.dsubst ψ) →
            (EquivPer (RT.res (DSub.comp ρ ψ)) (RB.res (DSub.comp ρ ψ))).rel DSub.id
              (e'.dsubst ρ) (e.dsubst (DSub.comp ρ ψ))) := by
      intro m ψ hψ A hA
      obtain ⟨φ1', _, G1', _, B1', _, e1', _, hf1', _, hs1', _, hφ1', _, hG1', _, hB1', _, he1'⟩ := hBr ψ hψ
      obtain ⟨α, G, B, e', hfα, hsA, hφα, hGG, hBB, hee⟩ := semTyAt_head_glue hA hf1' hs1' hφ1'
        (fun ρ hρ => semTyAt_refl_left (hG1' ρ hρ)) (semTyAt_refl_left hB1')
        (fun ρ hρ => (he1' ρ hρ).1)
      refine ⟨α, G, B, e', hfα, hsA, hφα, fun ρ hρ => ?_, semTyAt_trans hBB hB1', fun ρ hρ => ?_⟩
      · have h0 := semTyAt_trans (hGG ρ hρ) (hG1' ρ hρ)
        simpa only [Ty.dsubst_comp, CubPer.res_comp] using h0
      · have h0 := hee ρ hρ
        simpa only [CubPer.res_comp, Tm.dsubst_comp] using h0
    have hHead2Fn : ∀ {m : Nat} (ψ : DSub m d), ¬ CofSat ψ φ → ∀ {A : Ty m 0},
        SemTyAt S l A (T2.dsubst ψ) ((GluePer φ e RT RB).res ψ) →
        ∃ (α : Cof m) (G B : Ty m 0) (e' : Tm m 0),
          cofEvalId α = false ∧ TySteps S A (.glue α G e' B) ∧
          (∀ {p : Nat} (ρ : DSub p m), CofSat ρ α ↔ CofSat ρ (φ.dsubst ψ)) ∧
          (∀ {p : Nat} (ρ : DSub p m), CofSat ρ (φ.dsubst ψ) →
            SemTyAt S l (G.dsubst ρ) (G20.dsubst (DSub.comp ρ ψ)) (RT.res (DSub.comp ρ ψ))) ∧
          SemTyAt S l B (B20.dsubst ψ) (RB.res ψ) ∧
          (∀ {p : Nat} (ρ : DSub p m), CofSat ρ (φ.dsubst ψ) →
            (EquivPer (RT.res (DSub.comp ρ ψ)) (RB.res (DSub.comp ρ ψ))).rel DSub.id
              (e'.dsubst ρ) (e.dsubst (DSub.comp ρ ψ))) := by
      intro m ψ hψ A hA
      obtain ⟨_, φ2', _, G2', _, B2', _, e2', _, hf2', _, hs2', _, hφ2', _, hG2', _, hB2', he2'⟩ := hBr ψ hψ
      obtain ⟨α, G, B, e', hfα, hsA, hφα, hGG, hBB, hee⟩ := semTyAt_head_glue hA hf2' hs2' hφ2'
        (fun ρ hρ => semTyAt_refl_left (hG2' ρ hρ)) (semTyAt_refl_left hB2')
        (fun ρ hρ => (he2' ρ hρ).2)
      refine ⟨α, G, B, e', hfα, hsA, hφα, fun ρ hρ => ?_, semTyAt_trans hBB hB2', fun ρ hρ => ?_⟩
      · have h0 := semTyAt_trans (hGG ρ hρ) (hG2' ρ hρ)
        simpa only [Ty.dsubst_comp, CubPer.res_comp] using h0
      · have h0 := hee ρ hρ
        simpa only [CubPer.res_comp, Tm.dsubst_comp] using h0
    obtain ⟨α1, G1, B1, e1, _, _, hα1, hG1, hB1, he1⟩ := hHead1Fn σ hσφ hA1
    obtain ⟨α2, G2, B2, e2, _, _, hα2, hG2, hB2, he2⟩ := hHead2Fn σ hσφ hA2
    -- Helper: `comGlueReduct` well-typedness & boundaries at any restriction `τ : DSub m k`
    have hReductOk : ∀ {m : Nat} (τ : DSub m k)
        (α1' α2' : Cof (m + 1)) (G1' G2' B1' B2' : Ty (m + 1) 0) (e1' e2' : Tm (m + 1) 0),
        (∀ {p : Nat} (ρ : DSub p (m + 1)), CofSat ρ α1' ↔ CofSat ρ (φ.dsubst (DSub.comp (DSub.lift τ) σ))) →
        (∀ {p : Nat} (ρ : DSub p (m + 1)), CofSat ρ α2' ↔ CofSat ρ (φ.dsubst (DSub.comp (DSub.lift τ) σ))) →
        (∀ {p : Nat} (ρ : DSub p (m + 1)), CofSat ρ (φ.dsubst (DSub.comp (DSub.lift τ) σ)) →
          SemTyAt S l (G1'.dsubst ρ) (G10.dsubst (DSub.comp ρ (DSub.comp (DSub.lift τ) σ))) (RT.res (DSub.comp ρ (DSub.comp (DSub.lift τ) σ)))) →
        (∀ {p : Nat} (ρ : DSub p (m + 1)), CofSat ρ (φ.dsubst (DSub.comp (DSub.lift τ) σ)) →
          SemTyAt S l (G2'.dsubst ρ) (G20.dsubst (DSub.comp ρ (DSub.comp (DSub.lift τ) σ))) (RT.res (DSub.comp ρ (DSub.comp (DSub.lift τ) σ)))) →
        SemTyAt S l B1' (B10.dsubst (DSub.comp (DSub.lift τ) σ)) (RB.res (DSub.comp (DSub.lift τ) σ)) →
        SemTyAt S l B2' (B20.dsubst (DSub.comp (DSub.lift τ) σ)) (RB.res (DSub.comp (DSub.lift τ) σ)) →
        (∀ {p : Nat} (ρ : DSub p (m + 1)), CofSat ρ (φ.dsubst (DSub.comp (DSub.lift τ) σ)) →
          (EquivPer (RT.res (DSub.comp ρ (DSub.comp (DSub.lift τ) σ))) (RB.res (DSub.comp ρ (DSub.comp (DSub.lift τ) σ)))).rel DSub.id
            (e1'.dsubst ρ) (e.dsubst (DSub.comp ρ (DSub.comp (DSub.lift τ) σ)))) →
        (∀ {p : Nat} (ρ : DSub p (m + 1)), CofSat ρ (φ.dsubst (DSub.comp (DSub.lift τ) σ)) →
          (EquivPer (RT.res (DSub.comp ρ (DSub.comp (DSub.lift τ) σ))) (RB.res (DSub.comp ρ (DSub.comp (DSub.lift τ) σ)))).rel DSub.id
            (e2'.dsubst ρ) (e.dsubst (DSub.comp ρ (DSub.comp (DSub.lift τ) σ)))) →
        (GluePer φ e RT RB).rel (DSub.comp τ (DSub.comp (DSub.single r') σ))
          (comGlueReduct α1' G1' e1' B1' (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ))
          (comGlueReduct α2' G2' e2' B2' (r.subst τ) (r'.subst τ) (φ2.dsubst τ) (t2.dsubst (DSub.lift τ)) (b2.dsubst τ)) ∧
        (r.subst τ = r'.subst τ →
          (GluePer φ e RT RB).rel (DSub.comp τ (DSub.comp (DSub.single r') σ))
            (comGlueReduct α1' G1' e1' B1' (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ))
            (b1.dsubst τ)) ∧
        (CofSat τ φ1 →
          (GluePer φ e RT RB).rel (DSub.comp τ (DSub.comp (DSub.single r') σ))
            (comGlueReduct α1' G1' e1' B1' (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ))
            ((t1.dsubst1 r').dsubst τ)) ∧
        (CofSat (DSub.comp (DSub.lift τ) σ) φ →
          (GluePer φ e RT RB).rel (DSub.comp τ (DSub.comp (DSub.single r') σ))
            (comGlueReduct α1' G1' e1' B1' (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ))
            (.com G1' (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ))) := by
      intro m τ α1' α2' G1' G2' B1' B2' e1' e2' hα1' hα2' hG1' hG2' hB1' hB2' he1' he2'
      let ψ0 : DSub (m + 1) d := DSub.comp (DSub.lift τ) σ
      have hResG : GluePer (φ.dsubst ψ0) (e.dsubst ψ0) (RT.res ψ0) (RB.res ψ0) =
          (GluePer φ e RT RB).res ψ0 := (gluePer_res_false φ e RT RB ψ0).symm
      have hG12 : ∀ {p : Nat} (ρ : DSub p (m + 1)), CofSat ρ (φ.dsubst ψ0) →
          SemTyAt S l (G1'.dsubst ρ) (G2'.dsubst ρ) ((RT.res ψ0).res ρ) := fun ρ hρ => by
        rw [CubPer.res_comp]
        have hρ0 : CofSat (DSub.comp ρ ψ0) φ := (cofSat_dsubst ρ ψ0 φ).mp hρ
        exact semTyAt_trans (hG1' ρ hρ) (semTyAt_trans (hG0 _ hρ0) (semTyAt_sym (hG2' ρ hρ)))
      have hKanG12 : ∀ {p : Nat} (ρ : DSub p (m + 1)), CofSat ρ (φ.dsubst ψ0) →
          KanTy S l (G1'.dsubst ρ) (G2'.dsubst ρ) ((RT.res ψ0).res ρ) := fun ρ hρ => by
        rw [CubPer.res_comp]
        have hρ0 : CofSat (DSub.comp ρ ψ0) φ := (cofSat_dsubst ρ ψ0 φ).mp hρ
        exact fun {_} => kanTy_congr (hG1' ρ hρ) (hG2' ρ hρ) (hKanG0 _ hρ0)
      have hB12 : SemTyAt S l B1' B2' (RB.res ψ0) :=
        semTyAt_trans hB1' (semTyAt_trans (semTyAt_dsubst ψ0 hB0) (semTyAt_sym hB2'))
      have hKanB12 : KanTy S l B1' B2' (RB.res ψ0) :=
        kanTy_congr hB1' hB2' (kanTy_dsubst ψ0 hKanB0)
      have hRes := comGlueReduct_ok_and_faces (φ_ref := φ.dsubst ψ0) (e_ref := e.dsubst ψ0)
        (f1 := e1') (f2 := e2') hG12 hKanG12 hB12 hKanB12 hα1' hα2'
        (fun ρ hρ => by
          have h0 := he1' ρ hρ
          simpa only [CubPer.res_comp, Tm.dsubst_comp] using h0)
        (fun ρ hρ => by
          have h0 := he2' ρ hρ
          simpa only [CubPer.res_comp, Tm.dsubst_comp] using h0)
        (r := r.subst τ) (r' := r'.subst τ) (c1 := φ1.dsubst τ) (c2 := φ2.dsubst τ)
        (t1 := t1.dsubst (DSub.lift τ)) (t2 := t2.dsubst (DSub.lift τ))
        (b1 := b1.dsubst τ) (b2 := b2.dsubst τ)
        (fun ξ => by rw [cofSat_dsubst, cofSat_dsubst]; exact hφ _)
        (fun ξ hξ => by
          rw [cofSat_dsubst] at hξ
          rw [hResG, CubPer.res_rel, Tm.dsubst_comp, Tm.dsubst_comp, DSub.comp_assoc, DSub.lift_comp]
          exact ht (DSub.comp ξ τ) hξ)
        (by
          rw [hResG, CubPer.res_rel, DSub.comp_assoc, dsub_single_comp_lift, ← DSub.comp_assoc]
          exact hGv0.res τ hb)
        (fun ξ hξ => by
          rw [cofSat_dsubst] at hξ
          rw [hResG, CubPer.res_rel, ← DSub.comp_assoc ξ, DSub.comp_assoc (DSub.single _),
            dsub_single_comp_lift, ← DSub.comp_assoc, DSub.comp_assoc,
            ← Tm.dsubst1_dsubst, Tm.dsubst_comp, Tm.dsubst_comp]
          simpa only [Tm.dsubst1, Tm.dsubst_comp] using hbd (DSub.comp ξ τ) hξ)
      simp only [hResG, CubPer.res_rel, ψ0, DSub.comp_assoc, dsub_single_comp_lift] at hRes
      refine ⟨by simpa only [DSub.comp_assoc] using hRes.1,
        fun hrr => by simpa only [DSub.comp_assoc] using hRes.2.1 hrr,
        fun hφτ => ?_, fun hall => ?_⟩
      · have h0 := hRes.2.2.1 ((cofSat_dsubst DSub.id τ φ1).mpr (by rwa [DSub.id_comp]))
        rw [← Tm.dsubst1_dsubst] at h0
        simpa only [DSub.comp_assoc] using h0
      · have h0 := hRes.2.2.2 (by rw [CofSat, DSub.lift_id, hα1', cofSat_dsubst, DSub.id_comp]; exact hall)
        simpa only [DSub.comp_assoc] using h0
    -- Apply `com_from_reduct` with `w1`, `w2`
    have hFinal : ((GluePer φ e RT RB).res σ).rel (DSub.single r')
        (.com A1 r r' φ1 t1 b1) (.com A2 r r' φ2 t2 b2) := by
      refine com_from_reduct (RA := (GluePer φ e RT RB).res σ) (hGv0.res_valid σ) hφ
        (fun τ hτ => by simpa only [CubPer.res_rel] using ht τ hτ)
        (by simpa only [CubPer.res_rel] using hb)
        (fun τ hτ => by simpa only [CubPer.res_rel, DSub.comp_assoc] using hbd τ hτ)
        fun _ _ => ?_
      let w1 : Tm k 0 := comGlueReduct α1 G1 e1 B1 r r' φ1 t1 b1
      let w2 : Tm k 0 := comGlueReduct α2 G2 e2 B2 r r' φ2 t2 b2
      have hTop := hReductOk DSub.id α1 α2 G1 G2 B1 B2 e1 e2
        (fun {_} ρ => by simpa only [DSub.lift_id, DSub.id_comp] using hα1 ρ)
        (fun {_} ρ => by simpa only [DSub.lift_id, DSub.id_comp] using hα2 ρ)
        (fun {_} ρ hρ => by
          rw [DSub.lift_id, DSub.id_comp] at hρ ⊢
          exact hG1 ρ hρ)
        (fun {_} ρ hρ => by
          rw [DSub.lift_id, DSub.id_comp] at hρ ⊢
          exact hG2 ρ hρ)
        (by simpa only [DSub.lift_id, DSub.id_comp] using hB1)
        (by simpa only [DSub.lift_id, DSub.id_comp] using hB2)
        (fun {_} ρ hρ => by
          rw [DSub.lift_id, DSub.id_comp] at hρ ⊢
          exact he1 ρ hρ)
        (fun {_} ρ hρ => by
          rw [DSub.lift_id, DSub.id_comp] at hρ ⊢
          exact he2 ρ hρ)
      simp only [DSub.id_comp, DSub.lift_id, Dim.subst_id, Cof.dsubst_id, Tm.dsubst_id] at hTop
      have hRes1 := fun {m : Nat} (τ : DSub m k) =>
        hReductOk τ (α1.dsubst (DSub.lift τ)) (α2.dsubst (DSub.lift τ))
          (G1.dsubst (DSub.lift τ)) (G2.dsubst (DSub.lift τ))
          (B1.dsubst (DSub.lift τ)) (B2.dsubst (DSub.lift τ))
          (e1.dsubst (DSub.lift τ)) (e2.dsubst (DSub.lift τ))
          (fun ρ => by rw [cofSat_dsubst, hα1, cofSat_dsubst, cofSat_dsubst, DSub.comp_assoc])
          (fun ρ => by rw [cofSat_dsubst, hα2, cofSat_dsubst, cofSat_dsubst, DSub.comp_assoc])
          (fun ρ hρ => by
            rw [Ty.dsubst_comp, DSub.comp_assoc]
            rw [cofSat_dsubst, DSub.comp_assoc] at hρ
            exact hG1 (DSub.comp ρ (DSub.lift τ)) ((cofSat_dsubst _ _ _).mpr hρ))
          (fun ρ hρ => by
            rw [Ty.dsubst_comp, DSub.comp_assoc]
            rw [cofSat_dsubst, DSub.comp_assoc] at hρ
            exact hG2 (DSub.comp ρ (DSub.lift τ)) ((cofSat_dsubst _ _ _).mpr hρ))
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hB1)
          (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hB2)
          (fun ρ hρ => by
            rw [Tm.dsubst_comp, DSub.comp_assoc]
            rw [cofSat_dsubst, DSub.comp_assoc] at hρ
            exact he1 (DSub.comp ρ (DSub.lift τ)) ((cofSat_dsubst _ _ _).mpr hρ))
          (fun ρ hρ => by
            rw [Tm.dsubst_comp, DSub.comp_assoc]
            rw [cofSat_dsubst, DSub.comp_assoc] at hρ
            exact he2 (DSub.comp ρ (DSub.lift τ)) ((cofSat_dsubst _ _ _).mpr hρ))
      refine ⟨w1, w2, by simpa only [CubPer.res_rel] using hTop.1, fun τ hrrτ => ?_, fun τ hφτ => ?_,
        fun τ hrrτ hφτ => ?_⟩
      · have h1 := (hRes1 τ).2.1 hrrτ
        have hW12 := hGv0.res τ hTop.1
        have hbτ : (GluePer φ e RT RB).rel (DSub.comp τ (DSub.comp (DSub.single r') σ)) (b1.dsubst τ) (b2.dsubst τ) := by
          have h0 := hGv0.res τ hb
          rwa [DSub.comp_assoc, dsub_comp_single, hrrτ, ← dsub_comp_single, ← DSub.comp_assoc] at h0
        simp only [w1, w2, comGlueReduct_dsubst] at hW12 ⊢
        exact ⟨by simpa only [CubPer.res_rel, DSub.comp_assoc] using hGv0.sym h1,
               by simpa only [CubPer.res_rel, DSub.comp_assoc] using hGv0.trans (hGv0.sym hbτ) (hGv0.trans (hGv0.sym h1) hW12)⟩
      · have h1 := (hRes1 τ).2.2.1 hφτ
        have hW12 := hGv0.res τ hTop.1
        have htτ : (GluePer φ e RT RB).rel (DSub.comp τ (DSub.comp (DSub.single r') σ))
            ((t1.dsubst1 r').dsubst τ) ((t2.dsubst1 r').dsubst τ) := by
          have h0 := hGv0.res (DSub.single (r'.subst τ)) (ht τ hφτ)
          rwa [DSub.comp_assoc, dsub_single_comp_lift, ← DSub.comp_assoc,
            ← Tm.dsubst1, ← Tm.dsubst1, ← Tm.dsubst1_dsubst, ← Tm.dsubst1_dsubst] at h0
        simp only [w1, w2, comGlueReduct_dsubst] at hW12 ⊢
        exact ⟨by simpa only [CubPer.res_rel, DSub.comp_assoc] using hGv0.sym h1,
               by simpa only [CubPer.res_rel, DSub.comp_assoc] using hGv0.trans (hGv0.sym htτ) (hGv0.trans (hGv0.sym h1) hW12)⟩
      · by_cases hτall : CofSat (DSub.comp (DSub.lift τ) σ) φ
        · -- Face `∀i. φ` holds: `A1[τ.lift] ~ G1[τ.lift]` and `w1[τ] ~ com G1[τ.lift] ...`, use `Steps.refl`!
          have hW1G := (hRes1 τ).2.2.2 hτall
          have hW12 := hGv0.res τ hTop.1
          simp only [comGlueReduct_dsubst] at hW12
          have hA1G : SemTyAt S l (A1.dsubst (DSub.lift τ)) (G10.dsubst (DSub.comp (DSub.lift τ) σ))
              (RT.res (DSub.comp (DSub.lift τ) σ)) := by
            have h0 := semTyAt_dsubst (DSub.lift τ) hA1
            rw [Ty.dsubst_comp, CubPer.res_comp, gluePer_res_true hτall] at h0
            exact semTyAt_trans h0 (hFace1 _ hτall)
          have hA2G : SemTyAt S l (A2.dsubst (DSub.lift τ)) (G20.dsubst (DSub.comp (DSub.lift τ) σ))
              (RT.res (DSub.comp (DSub.lift τ) σ)) := by
            have h0 := semTyAt_dsubst (DSub.lift τ) hA2
            rw [Ty.dsubst_comp, CubPer.res_comp, gluePer_res_true hτall] at h0
            exact semTyAt_trans h0 (hFace2 _ hτall)
          have hG1' : SemTyAt S l (G1.dsubst (DSub.lift τ)) (G10.dsubst (DSub.comp (DSub.lift τ) σ))
              (RT.res (DSub.comp (DSub.lift τ) σ)) := by
            have h0 := hG1 (DSub.lift τ) ((cofSat_dsubst (DSub.lift τ) σ φ).mpr hτall)
            exact h0
          have hG1G2 : SemTyAt S l (G1.dsubst (DSub.lift τ)) (G20.dsubst (DSub.comp (DSub.lift τ) σ))
              (RT.res (DSub.comp (DSub.lift τ) σ)) :=
            semTyAt_trans hG1' (hG0 _ hτall)
          have hCom1 : RT.rel (DSub.comp τ (DSub.comp (DSub.single r') σ))
              (.com (A1.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ))
              (.com (G1.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ)) := by
            have h0 := KanTy.at_id (hKanG0 _ hτall) hA1G hG1G2
              (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (φ1.dsubst τ)
              (t1.dsubst (DSub.lift τ)) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ) (b1.dsubst τ)
              (fun _ => Iff.rfl)
              (fun ξ hξ => by
                rw [cofSat_dsubst] at hξ
                have h1 := hGv0.refl_left (ht (DSub.comp ξ τ) hξ)
                have hξφ : CofSat (DSub.comp (DSub.lift (DSub.comp ξ τ)) σ) φ := by
                  rw [← DSub.lift_comp, ← DSub.comp_assoc]; exact cofSat_mono (DSub.lift ξ) _ φ hτall
                simp only [GluePer, hξφ, ↓reduceIte] at h1
                simpa only [CubPer.res_rel, Tm.dsubst_comp, DSub.lift_comp, DSub.comp_assoc] using h1)
              (by
                have h1 := hGv0.res τ (hGv0.refl_left hb)
                have hrφ : CofSat (DSub.comp τ (DSub.comp (DSub.single r) σ)) φ := by
                  rw [DSub.comp_assoc, ← dsub_single_comp_lift, ← DSub.comp_assoc]
                  exact cofSat_mono (DSub.single (r.subst τ)) _ φ hτall
                simp only [GluePer, hrφ, ↓reduceIte] at h1
                simpa only [CubPer.res_rel, DSub.comp_assoc, dsub_single_comp_lift] using h1)
              (fun ξ hξ => by
                rw [cofSat_dsubst] at hξ
                have h1 := hbd (DSub.comp ξ τ) hξ
                have hξrφ : CofSat (DSub.comp (DSub.comp ξ τ) (DSub.comp (DSub.single r) σ)) φ := by
                  rw [DSub.comp_assoc, ← dsub_single_comp_lift, ← DSub.lift_comp,
                    DSub.comp_assoc (DSub.single _), ← DSub.comp_assoc _ (DSub.lift τ) σ]
                  exact cofSat_mono (DSub.comp (DSub.single (r.subst (DSub.comp ξ τ))) (DSub.lift ξ)) _ φ hτall
                simp only [GluePer, hξrφ, ↓reduceIte] at h1
                rw [CubPer.res_rel, ← DSub.comp_assoc ξ, DSub.comp_assoc (DSub.single _),
                  dsub_single_comp_lift, ← DSub.comp_assoc, DSub.comp_assoc,
                  ← Tm.dsubst1_dsubst, Tm.dsubst_comp, Tm.dsubst_comp]
                simpa only [Tm.dsubst1, Tm.dsubst_comp] using h1)
            simpa only [CubPer.res_rel, DSub.comp_assoc, dsub_single_comp_lift] using h0
          have hCom2 : RT.rel (DSub.comp τ (DSub.comp (DSub.single r') σ))
              (.com (A1.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ))
              (.com (A2.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (φ2.dsubst τ) (t2.dsubst (DSub.lift τ)) (b2.dsubst τ)) := by
            have h0 := KanTy.at_id (hKanG0 _ hτall) hA1G hA2G
              (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (φ2.dsubst τ)
              (t1.dsubst (DSub.lift τ)) (t2.dsubst (DSub.lift τ)) (b1.dsubst τ) (b2.dsubst τ)
              (fun ξ => by rw [cofSat_dsubst, cofSat_dsubst]; exact hφ _)
              (fun ξ hξ => by
                rw [cofSat_dsubst] at hξ
                have h1 := ht (DSub.comp ξ τ) hξ
                have hξφ : CofSat (DSub.comp (DSub.lift (DSub.comp ξ τ)) σ) φ := by
                  rw [← DSub.lift_comp, ← DSub.comp_assoc]; exact cofSat_mono (DSub.lift ξ) _ φ hτall
                simp only [GluePer, hξφ, ↓reduceIte] at h1
                simpa only [CubPer.res_rel, Tm.dsubst_comp, DSub.lift_comp, DSub.comp_assoc] using h1)
              (by
                have h1 := hGv0.res τ hb
                have hrφ : CofSat (DSub.comp τ (DSub.comp (DSub.single r) σ)) φ := by
                  rw [DSub.comp_assoc, ← dsub_single_comp_lift, ← DSub.comp_assoc]
                  exact cofSat_mono (DSub.single (r.subst τ)) _ φ hτall
                simp only [GluePer, hrφ, ↓reduceIte] at h1
                simpa only [CubPer.res_rel, DSub.comp_assoc, dsub_single_comp_lift] using h1)
              (fun ξ hξ => by
                rw [cofSat_dsubst] at hξ
                have h1 := hbd (DSub.comp ξ τ) hξ
                have hξrφ : CofSat (DSub.comp (DSub.comp ξ τ) (DSub.comp (DSub.single r) σ)) φ := by
                  rw [DSub.comp_assoc, ← dsub_single_comp_lift, ← DSub.lift_comp,
                    DSub.comp_assoc (DSub.single _), ← DSub.comp_assoc _ (DSub.lift τ) σ]
                  exact cofSat_mono (DSub.comp (DSub.single (r.subst (DSub.comp ξ τ))) (DSub.lift ξ)) _ φ hτall
                simp only [GluePer, hξrφ, ↓reduceIte] at h1
                rw [CubPer.res_rel, ← DSub.comp_assoc ξ, DSub.comp_assoc (DSub.single _),
                  dsub_single_comp_lift, ← DSub.comp_assoc, DSub.comp_assoc,
                  ← Tm.dsubst1_dsubst, Tm.dsubst_comp, Tm.dsubst_comp]
                simpa only [Tm.dsubst1, Tm.dsubst_comp] using h1)
            simpa only [CubPer.res_rel, DSub.comp_assoc, dsub_single_comp_lift] using h0
          have hr'φ : CofSat (DSub.comp τ (DSub.comp (DSub.single r') σ)) φ := by
            rw [DSub.comp_assoc, ← dsub_single_comp_lift, ← DSub.comp_assoc]
            exact cofSat_mono (DSub.single (r'.subst τ)) _ φ hτall
          have hCom1G : (GluePer φ e RT RB).rel (DSub.comp τ (DSub.comp (DSub.single r') σ))
              (.com (A1.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ))
              (.com (G1.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ)) := by
            simp only [GluePer, hr'φ, ↓reduceIte]; exact hCom1
          have hCom2G : (GluePer φ e RT RB).rel (DSub.comp τ (DSub.comp (DSub.single r') σ))
              (.com (A1.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ))
              (.com (A2.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (φ2.dsubst τ) (t2.dsubst (DSub.lift τ)) (b2.dsubst τ)) := by
            simp only [GluePer, hr'φ, ↓reduceIte]; exact hCom2
          have hEq1 : (GluePer φ e RT RB).rel (DSub.comp τ (DSub.comp (DSub.single r') σ))
              (.com (A1.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ))
              (w1.dsubst τ) := by
            simp only [w1, comGlueReduct_dsubst]
            exact hGv0.trans hCom1G (hGv0.sym hW1G)
          have hEq2 : (GluePer φ e RT RB).rel (DSub.comp τ (DSub.comp (DSub.single r') σ))
              (.com (A2.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ) (φ2.dsubst τ) (t2.dsubst (DSub.lift τ)) (b2.dsubst τ))
              (w2.dsubst τ) := by
            simp only [w2, comGlueReduct_dsubst]
            exact hGv0.trans (hGv0.sym hCom2G) (hGv0.trans (by simpa only [w1, comGlueReduct_dsubst] using hEq1) hW12)
          exact ⟨_, _, .refl, .refl,
            by simpa only [CubPer.res_rel, DSub.comp_assoc] using hEq1,
            by simpa only [CubPer.res_rel, DSub.comp_assoc] using hEq2⟩
        · -- Off `∀i. φ`: both `A1[τ.lift]` and `A2[τ.lift]` step to `.glue` with `cofEvalId α = false`!
          have hφτ2 : ¬ CofSat τ φ2 := fun hc => hφτ ((hφ τ).mpr hc)
          have hf1 := (cofEvalId_dsubst_false_iff τ φ1).mpr hφτ
          have hf2 := (cofEvalId_dsubst_false_iff τ φ2).mpr hφτ2
          obtain ⟨α1', G1', B1', e1', hfα1', hs1', hα1', hG1', hB1', he1'⟩ :=
            hHead1Fn (DSub.comp (DSub.lift τ) σ) hτall
              (by have h0 := semTyAt_dsubst (DSub.lift τ) hA1; rwa [Ty.dsubst_comp, CubPer.res_comp] at h0)
          obtain ⟨α2', G2', B2', e2', hfα2', hs2', hα2', hG2', hB2', he2'⟩ :=
            hHead2Fn (DSub.comp (DSub.lift τ) σ) hτall
              (by have h0 := semTyAt_dsubst (DSub.lift τ) hA2; rwa [Ty.dsubst_comp, CubPer.res_comp] at h0)
          have hStep1 : Steps S (.com (A1.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ)
              (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ))
              (comGlueReduct α1' G1' e1' B1' (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ)) :=
            (steps_com_ty hrrτ hf1 hs1').trans (Steps.single (Step.com_glue _ _ _ _ _ _ _ _ _ hrrτ hf1 hfα1'))
          have hStep2 : Steps S (.com (A2.dsubst (DSub.lift τ)) (r.subst τ) (r'.subst τ)
              (φ2.dsubst τ) (t2.dsubst (DSub.lift τ)) (b2.dsubst τ))
              (comGlueReduct α2' G2' e2' B2' (r.subst τ) (r'.subst τ) (φ2.dsubst τ) (t2.dsubst (DSub.lift τ)) (b2.dsubst τ)) :=
            (steps_com_ty hrrτ hf2 hs2').trans (Steps.single (Step.com_glue _ _ _ _ _ _ _ _ _ hrrτ hf2 hfα2'))
          have hRed12 := (hReductOk τ α1' α2' G1' G2' B1' B2' e1' e2' hα1' hα2' hG1' hG2' hB1' hB2' he1' he2').1
          have hRed1w := (hReductOk τ α1' (α2.dsubst (DSub.lift τ)) G1' (G2.dsubst (DSub.lift τ))
            B1' (B2.dsubst (DSub.lift τ)) e1' (e2.dsubst (DSub.lift τ))
            hα1'
            (fun ρ => by rw [cofSat_dsubst, hα2, cofSat_dsubst, cofSat_dsubst, DSub.comp_assoc])
            hG1'
            (fun ρ hρ => by
              rw [Ty.dsubst_comp, DSub.comp_assoc]
              rw [cofSat_dsubst, DSub.comp_assoc] at hρ
              exact hG2 (DSub.comp ρ (DSub.lift τ)) ((cofSat_dsubst _ _ _).mpr hρ))
            hB1'
            (by simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_dsubst (DSub.lift τ) hB2)
            he1'
            (fun ρ hρ => by
              rw [Tm.dsubst_comp, DSub.comp_assoc]
              rw [cofSat_dsubst, DSub.comp_assoc] at hρ
              exact he2 (DSub.comp ρ (DSub.lift τ)) ((cofSat_dsubst _ _ _).mpr hρ))).1
          have hW12 := hGv0.res τ hTop.1
          simp only [comGlueReduct_dsubst] at hW12
          have hEq1 : (GluePer φ e RT RB).rel (DSub.comp τ (DSub.comp (DSub.single r') σ))
              (comGlueReduct α1' G1' e1' B1' (r.subst τ) (r'.subst τ) (φ1.dsubst τ) (t1.dsubst (DSub.lift τ)) (b1.dsubst τ))
              (w1.dsubst τ) := by
            simp only [w1, comGlueReduct_dsubst]
            exact hGv0.trans hRed1w (hGv0.sym hW12)
          have hEq2 : (GluePer φ e RT RB).rel (DSub.comp τ (DSub.comp (DSub.single r') σ))
              (comGlueReduct α2' G2' e2' B2' (r.subst τ) (r'.subst τ) (φ2.dsubst τ) (t2.dsubst (DSub.lift τ)) (b2.dsubst τ))
              (w2.dsubst τ) := by
            simp only [w2, comGlueReduct_dsubst]
            exact hGv0.trans (hGv0.sym hRed12) hRed1w
          exact ⟨_, _, hStep1, hStep2,
            by simpa only [CubPer.res_rel, DSub.comp_assoc] using hEq1,
            by simpa only [CubPer.res_rel, DSub.comp_assoc] using hEq2⟩
    simpa only [CubPer.res_rel] using hFinal

end Feijoa.Model
