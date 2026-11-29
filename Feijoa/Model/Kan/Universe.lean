import Feijoa.Model.Kan.Glue
import Feijoa.Model.Kan.Susp
import Feijoa.Model.Kan.Trunc
import Feijoa.Model.Kan.Id
import Feijoa.Model.Kan.Quot
import Feijoa.Model.Kan.Pushout

/-!
# Kan Composition for Universes `U l` (§2.12) & Master `semTyAt_kanTy` (`Feijoa.Model.Kan.Universe`)
-/

namespace Feijoa.Model

open Feijoa.Syntax
open Feijoa.Rules

/-! ## 6. `idEquiv` and Kan Composition for Universes `U l` (Angiuli et al. §2.12) -/

private theorem idEquiv_tsubst_helper {m d : Nat} (A : Ty d 0) (ψ : DSub m d)
    (y : Tm m 0) (p : Tm m 0) :
    let idFn : Tm d 0 := .lam A (.var 0)
    let fib : Ty d 1 := hfiber A.tshift A.tshift idFn.tshift (.var 0)
    let A2 : Ty d 2 := A.tshift.tshift
    let φi : Cof (d + 1) := .cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one)
    let tubeX : Tm (d + 2) 2 :=
      .split (.ceq (.var 1) .zero) (Tm.var 1).dshift.dshift
             (.ceq (.var 1) .one) (.papp (Tm.snd (.var 0)).dshift.dshift (.var 0))
    let xLine : Tm (d + 1) 2 := Tm.hcom A2.dshift .one .zero φi tubeX (Tm.var 1).dshift
    let tubeQ : Tm (d + 3) 2 :=
      .split (.ceq (.var 2) .zero) (Tm.var 1).dshift.dshift.dshift
             (.ceq (.var 2) .one) (.papp (Tm.snd (.var 0)).dshift.dshift.dshift (.var 0))
    let qSq : Tm (d + 2) 2 := Tm.hcom A2.dshift.dshift .one (.var 0) φi.dshift tubeQ (Tm.var 1).dshift.dshift
    let body : Tm d 1 :=
      .pair (.pair (.var 0) (.plam (Tm.var 0).dshift)) (.lam fib (.plam (.pair xLine (.plam qSq))))
    let φi' : Cof (m + 1) := .cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one)
    let tubeX' : Tm (m + 2) 0 :=
      .split (.ceq (.var 1) .zero) y.dshift.dshift
             (.ceq (.var 1) .one) (.papp (Tm.snd p).dshift.dshift (.var 0))
    let xLine' : Tm (m + 1) 0 := Tm.hcom (A.dsubst ψ).dshift .one .zero φi' tubeX' y.dshift
    let tubeQ' : Tm (m + 3) 0 :=
      .split (.ceq (.var 2) .zero) y.dshift.dshift.dshift
             (.ceq (.var 2) .one) (.papp (Tm.snd p).dshift.dshift.dshift (.var 0))
    let qSq' : Tm (m + 2) 0 := Tm.hcom (A.dsubst ψ).dshift.dshift .one (.var 0) φi'.dshift tubeQ' y.dshift.dshift
    (((body.dsubst ψ).tsubst1 y) =
      .pair (.pair y (.plam y.dshift))
        (.lam (hfiber (A.dsubst ψ) (A.dsubst ψ) ((Tm.lam A (.var 0)).dsubst ψ) y)
          ((Tm.plam (.pair xLine (.plam qSq))).dsubst ψ |>.tsubst (TSub.lift (TSub.single y))))) ∧
    ((((Tm.plam (.pair xLine (.plam qSq))).dsubst ψ).tsubst (TSub.lift (TSub.single y))).tsubst1 p =
      .plam (.pair xLine' (.plam qSq'))) := by
  have hTy2 : ∀ (k : Nat) (σ : DSub k d) (γ : TSub k 0 2),
      ((A.tshift.tshift).dsubst σ).tsubst γ = A.dsubst σ := by
    intro k σ γ
    rw [Ty.tshift, Ty.tshift, Ty.dsubst_tren_comm, Ty.dsubst_tren_comm, Ty.tsubst_tren, Ty.tsubst_tren]
    have h0 : (fun x : Fin 0 => γ (TRen.shift (TRen.shift x))) = TSub.id := by funext x; exact Fin.elim0 x
    rw [h0, Ty.tsubst_id]
  have hPair : ∀ (k : Nat) (σ : DSub k m),
      TSub.dsubst σ (TSub.comp (TSub.single p) (TSub.lift (TSub.single y))) =
      TSub.pair2 (y.dsubst σ) (p.dsubst σ) := by
    intro k σ
    funext x
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun z => Fin.elim0 z) j) x
    · rfl
    · simp only [TSub.dsubst, TSub.comp, TSub.lift, TSub.single, TSub.pair2,
        Fin.cases_succ, Fin.cases_zero]
      change Tm.dsubst σ (y.tshift.tsubst1 p) = Tm.dsubst σ y
      rw [Tm.tsubst1_tshift]
  have hFib : ((hfiber A.tshift A.tshift (Tm.lam A (.var 0)).tshift (.var 0)).dsubst ψ).tsubst1 y =
      hfiber (A.dsubst ψ) (A.dsubst ψ) ((Tm.lam A (.var 0)).dsubst ψ) y := by
    simp only [hfiber_dsubst, Ty.tsubst1, hfiber_tsubst, Tm.dsubst, Tm.tsubst, TSub.single, Fin.cases_zero]
    rw [← Ty.tsubst1, ← Tm.tsubst1, tm_tshift_dsubst_tsubst1_k,
      Ty.tshift, Ty.dsubst_tren_comm, ← Ty.tshift, Ty.tsubst1_tshift]
    rfl
  refine ⟨?_, ?_⟩
  · simp only [Tm.dsubst, Tm.tsubst1, Tm.tsubst, TSub.single, Fin.cases_zero, hFib]
    rfl
  · rw [Tm.tsubst1, Tm.tsubst_comp]
    have h0 : TSub.dshift (TSub.comp (TSub.single p) (TSub.lift (TSub.single y))) =
        TSub.pair2 y.dshift p.dshift := hPair (m + 1) DSub.shift
    have h1 : (TSub.pair2 y.dshift p.dshift).dshift = TSub.pair2 y.dshift.dshift p.dshift.dshift := by
      funext x; refine Fin.cases rfl (fun j => Fin.cases rfl (fun z => Fin.elim0 z) j) x
    have h2 : (TSub.pair2 y.dshift.dshift p.dshift.dshift).dshift =
        TSub.pair2 y.dshift.dshift.dshift p.dshift.dshift.dshift := by
      funext x; refine Fin.cases rfl (fun j => Fin.cases rfl (fun z => Fin.elim0 z) j) x
    have hTyX : ((((A.tshift.tshift).dshift).dshift).dsubst (DSub.lift (DSub.lift ψ))).tsubst
        (TSub.pair2 y.dshift.dshift p.dshift.dshift) = (A.dsubst ψ).dshift.dshift := by
      rw [Ty.dshift, Ty.dshift, Ty.dsubst_comp, Ty.dsubst_comp, hTy2,
        ← Ty.dsubst_comp, ← Ty.dsubst_comp, ← Ty.dshift, ← Ty.dshift,
        ← Ty.dshift_dsubst, ← Ty.dshift_dsubst]
    have hTyQ : (((((A.tshift.tshift).dshift).dshift).dshift).dsubst (DSub.lift (DSub.lift (DSub.lift ψ)))).tsubst
        (TSub.pair2 y.dshift.dshift.dshift p.dshift.dshift.dshift) = (A.dsubst ψ).dshift.dshift.dshift := by
      rw [Ty.dshift, Ty.dshift, Ty.dshift, Ty.dsubst_comp, Ty.dsubst_comp, Ty.dsubst_comp, hTy2,
        ← Ty.dsubst_comp, ← Ty.dsubst_comp, ← Ty.dsubst_comp, ← Ty.dshift, ← Ty.dshift, ← Ty.dshift,
        ← Ty.dshift_dsubst, ← Ty.dshift_dsubst, ← Ty.dshift_dsubst]
    have hv1 : Dim.subst (DSub.lift (DSub.lift ψ)) (.var 1) = .var 1 := rfl
    have hv1s : Dim.subst (DSub.lift (DSub.lift ψ)) (Dim.subst DSub.shift (.var 0)) =
        Dim.subst DSub.shift (.var 0) := rfl
    have hv2 : Dim.subst (DSub.lift (DSub.lift (DSub.lift ψ))) (.var 2) = .var 2 := rfl
    have hv0a : Dim.subst (DSub.lift ψ) (.var 0) = .var 0 := rfl
    have hv0b : Dim.subst (DSub.lift (DSub.lift ψ)) (.var 0) = .var 0 := rfl
    have hv0c : Dim.subst (DSub.lift (DSub.lift (DSub.lift ψ))) (.var 0) = .var 0 := rfl
    simp only [Tm.hcom, Tm.dsubst, Cof.dsubst, Cof.dshift, Tm.tsubst, Dim.subst_zero, Dim.subst_one,
      hv1, hv1s, hv2, hv0a, hv0b, hv0c, h0, h1, h2, hTyX, hTyQ]
    rfl

/-- Semantic `idEquiv`: for any Kan type `A1 ~ A2`, `idEquiv A1 ~ idEquiv A2` in `EquivPer RA RA`. -/
theorem idEquiv_ok {S : Sig} {l d : Nat} {A1 A2 : Ty d 0} {RA : CubPer d}
    (hA : SemTyAt S l A1 A2 RA) (hKanA : KanTy S l A1 A2 RA) :
    (EquivPer RA RA).rel DSub.id (idEquiv A1) (idEquiv A2) := by
  have hAv := semTyAt_valid hA
  let idFn1 : Tm d 0 := .lam A1 (.var 0)
  let idFn2 : Tm d 0 := .lam A2 (.var 0)
  have hPiV : PerValid S (PiPer RA ⟨fun {_} ψ _ t1 t2 => RA.rel ψ t1 t2⟩) := perValid_arrow hAv hAv
  have hIdFn : (PiPer RA ⟨fun {_} ψ _ t1 t2 => RA.rel ψ t1 t2⟩).rel DSub.id idFn1 idFn2 := by
    refine lam_ok (fun {_} ρ {a1 _} _ => by
      have hEq : (FamPer.mk fun {_} ψ _ t1 t2 => RA.rel ψ t1 t2).at ρ a1 = RA.res ρ := rfl
      rw [hEq]; exact hAv.res_valid ρ) fun {_} ψ {a1 a2} ha => ?_
    simpa only [FamPer.at_rel, Tm.dsubst, Tm.tsubst1, Tm.tsubst, TSub.single, Fin.cases_zero,
      DSub.comp_id, DSub.id_comp] using ha
  have hIdBeta : ∀ {k : Nat} (ψ : DSub k d) {a : Tm k 0}, RA.rel ψ a a →
      RA.rel ψ (.app (idFn1.dsubst ψ) a) a := fun {_} ψ {a} ha => by
    have h0 := app_lam_eq (hAv.res_valid ψ) (ψ := DSub.id) (A := A1.dsubst ψ) (t := .var 0) (a := a)
      (by simpa only [CubPer.res_rel, DSub.id_comp, Tm.tsubst1, Tm.tsubst, TSub.single, Fin.cases_zero] using ha)
    simpa only [idFn1, Tm.dsubst, Tm.tsubst1, Tm.tsubst, TSub.single, Fin.cases_zero,
      CubPer.res_rel, DSub.id_comp] using h0
  have hAtEq : ∀ {k : Nat} (ψ : DSub k d) (f : Tm k 0),
      (FamPer.mk fun {_} ψ fn t1 t2 =>
        (IsEquivPer (RA.res ψ) (RA.res ψ) fn).rel DSub.id t1 t2).at ψ f =
      IsEquivPer (RA.res ψ) (RA.res ψ) f := by
    intro k ψ f; ext m τ u1 u2
    rw [FamPer.at_rel, ← CubPer.res_rel_id, isEquivPer_res, CubPer.res_comp]
  have hAtContr : ∀ {k : Nat} (ψ : DSub k d) (b : Tm k 0),
      (FamPer.mk fun {_} ψ b t1 t2 =>
        (IsContrPer (HfiberPer (RA.res ψ) (RA.res ψ) (idFn1.dsubst ψ) b)).rel DSub.id t1 t2).at ψ b =
      IsContrPer (HfiberPer (RA.res ψ) (RA.res ψ) (idFn1.dsubst ψ) b) := by
    intro k ψ b; ext m τ u1 u2
    rw [FamPer.at_rel, ← CubPer.res_rel_id, isContrPer_res, hfiberPer_res, CubPer.res_comp, Tm.dsubst_comp]
  have hEqValid : ∀ {k : Nat} {ψ : DSub k d} {f1 f2 : Tm k 0},
      (PiPer RA ⟨fun {_} ψ _ t1 t2 => RA.rel ψ t1 t2⟩).rel ψ f1 f2 →
      PerValid S ((FamPer.mk fun {_} ψ fn t1 t2 =>
        (IsEquivPer (RA.res ψ) (RA.res ψ) fn).rel DSub.id t1 t2).at ψ f1) := by
    intro k ψ f1 f2 hf
    rw [hAtEq]
    refine perValid_isEquiv (hAv.res_valid ψ) (hAv.res_valid ψ) fun τ a1 a2 ha => ?_
    have h1 := hf τ a1 a1 (hAv.refl_left (by simpa only [CubPer.res_rel, DSub.comp_id] using ha))
    have h2 := hf τ a2 a1 (hAv.sym (by simpa only [CubPer.res_rel, DSub.comp_id] using ha))
    simpa only [CubPer.res_rel, DSub.comp_id] using hAv.trans h1 (hAv.sym h2)
  have hEqCongr : ∀ {k : Nat} {ψ : DSub k d} {f1 f2 : Tm k 0},
      (PiPer RA ⟨fun {_} ψ _ t1 t2 => RA.rel ψ t1 t2⟩).rel ψ f1 f2 →
      (FamPer.mk fun {_} ψ fn t1 t2 =>
        (IsEquivPer (RA.res ψ) (RA.res ψ) fn).rel DSub.id t1 t2).at ψ f1 =
      (FamPer.mk fun {_} ψ fn t1 t2 =>
        (IsEquivPer (RA.res ψ) (RA.res ψ) fn).rel DSub.id t1 t2).at ψ f2 := by
    intro k ψ f1 f2 hf
    rw [hAtEq, hAtEq]
    apply CubPer.eq_of_iff; intro m τ e1 e2; simp only [IsEquivPer, PiPer]
    have hfib : ∀ {p : Nat} (ρ : DSub p m) (b : Tm p 0),
        HfiberPer ((RA.res ψ).res (DSub.comp ρ τ)) ((RA.res ψ).res (DSub.comp ρ τ)) (f1.dsubst (DSub.comp ρ τ)) b =
        HfiberPer ((RA.res ψ).res (DSub.comp ρ τ)) ((RA.res ψ).res (DSub.comp ρ τ)) (f2.dsubst (DSub.comp ρ τ)) b := by
      intro p ρ b
      refine hfiberPer_eq_fn ((hAv.res_valid ψ).res_valid _) ((hAv.res_valid ψ).res_valid _) fun η a1 a2 ha => ?_
      have h0 := hf (DSub.comp η (DSub.comp ρ τ)) a1 a2 (by simpa only [CubPer.res_rel, DSub.comp_id, DSub.comp_assoc] using ha)
      simpa only [CubPer.res_rel, DSub.comp_id, DSub.comp_assoc, Tm.dsubst_comp] using h0
    constructor <;> intro h p ρ b1 b2 hb
    · rw [← hfib ρ b1]; exact h ρ b1 b2 hb
    · rw [hfib ρ b1]; exact h ρ b1 b2 hb
  refine pair_ok hPiV hEqValid hEqCongr hIdFn ?_
  rw [hAtEq, CubPer.res_id]
  -- Now prove `IsEquivPer RA RA idFn1` for the second component `.lam A1 ... ~ .lam A2 ...`
  have hContrV : ∀ {k : Nat} {ψ : DSub k d} {b1 b2 : Tm k 0}, RA.rel ψ b1 b2 →
      PerValid S ((FamPer.mk fun {_} ψ b t1 t2 =>
        (IsContrPer (HfiberPer (RA.res ψ) (RA.res ψ) (idFn1.dsubst ψ) b)).rel DSub.id t1 t2).at ψ b1) := by
    intro k ψ b1 _ _
    rw [hAtContr]
    refine perValid_isContr (perValid_hfiber (hAv.res_valid ψ) (hAv.res_valid ψ) fun τ a1 a2 ha => ?_)
    have ha' : RA.rel (DSub.comp τ ψ) a1 a2 := by simpa only [CubPer.res_rel, DSub.comp_id] using ha
    have h1 := hAv.trans (hIdBeta _ (hAv.refl_left ha')) (hAv.trans ha' (hAv.sym (hIdBeta _ (hAv.refl_right ha'))))
    simpa only [CubPer.res_rel, DSub.comp_id, Tm.dsubst_comp] using h1
  intro k0
  refine lam_ok hContrV (fun {k} ψ {y1 y2} hy => ?_) (m := k0)
  rw [DSub.comp_id] at hy
  rw [hAtContr]
  have hSub1 := (idEquiv_tsubst_helper A1 ψ y1 y1).1
  have hSub2 := (idEquiv_tsubst_helper A2 ψ y2 y2).1
  rw [hSub1, hSub2]
  let RF : CubPer k := HfiberPer (RA.res ψ) (RA.res ψ) (idFn1.dsubst ψ) y1
  have hIdFnψ : (PiPer (RA.res ψ) ⟨fun {_} τ _ t1 t2 => (RA.res ψ).rel τ t1 t2⟩).rel DSub.id
      (idFn1.dsubst ψ) (idFn1.dsubst ψ) := fun τ a1 a2 ha => by
    have h0 := hIdFn (DSub.comp τ ψ) a1 a2 (by simpa only [CubPer.res_rel, DSub.comp_id, DSub.comp_assoc] using ha)
    have h1 := hAv.trans (hIdBeta (DSub.comp τ ψ) (hAv.refl_left (by simpa only [CubPer.res_rel, DSub.comp_id, DSub.comp_assoc] using ha)))
      (hAv.trans (by simpa only [CubPer.res_rel, DSub.comp_id, DSub.comp_assoc] using ha)
        (hAv.sym (hIdBeta (DSub.comp τ ψ) (hAv.refl_right (by simpa only [CubPer.res_rel, DSub.comp_id, DSub.comp_assoc] using ha)))))
    simpa only [CubPer.res_rel, DSub.comp_id, DSub.comp_assoc, Tm.dsubst_comp] using h1
  have hRFv : PerValid S RF := perValid_hfiber (hAv.res_valid ψ) (hAv.res_valid ψ) hIdFnψ
  -- Center of contraction: `.pair y1 (.plam y1.dshift) ~ .pair y2 (.plam y2.dshift)` in `RF`
  have hRFAt : ∀ {m : Nat} (τ : DSub m k) (x : Tm m 0),
      (FamPer.mk fun {_} τ x t1 t2 =>
        (PathPPer ((RA.res ψ).res τ).dshift (.app ((idFn1.dsubst ψ).dsubst τ) x) (y1.dsubst τ)).rel DSub.id t1 t2).at τ x =
      PathPPer ((RA.res ψ).res τ).dshift (.app ((idFn1.dsubst ψ).dsubst τ) x) (y1.dsubst τ) := by
    intro m τ x; ext p ρ u1 u2
    simp only [FamPer.at_rel, PathPPer, CubPer.res_rel, DSub.comp_assoc, dsubExt_shift,
      Tm.dsubst_comp, DSub.comp_id, DSub.id_comp, Tm.dsubst_id, Tm.dsubst]
  have hRFBv : ∀ {m : Nat} {τ : DSub m k} {x1 x2 : Tm m 0}, (RA.res ψ).rel τ x1 x2 →
      PerValid S ((FamPer.mk fun {_} τ x t1 t2 =>
        (PathPPer ((RA.res ψ).res τ).dshift (.app ((idFn1.dsubst ψ).dsubst τ) x) (y1.dsubst τ)).rel DSub.id t1 t2).at τ x1) :=
    fun {_ _ _ _} _ => by rw [hRFAt]; exact perValid_pathP (((hAv.res_valid ψ).res_valid _).res_valid DSub.shift)
  have hRFBeq : ∀ {m : Nat} {τ : DSub m k} {x1 x2 : Tm m 0}, (RA.res ψ).rel τ x1 x2 →
      (FamPer.mk fun {_} τ x t1 t2 =>
        (PathPPer ((RA.res ψ).res τ).dshift (.app ((idFn1.dsubst ψ).dsubst τ) x) (y1.dsubst τ)).rel DSub.id t1 t2).at τ x1 =
      (FamPer.mk fun {_} τ x t1 t2 =>
        (PathPPer ((RA.res ψ).res τ).dshift (.app ((idFn1.dsubst ψ).dsubst τ) x) (y1.dsubst τ)).rel DSub.id t1 t2).at τ x2 := by
    intro m τ x1 x2 hx
    rw [hRFAt, hRFAt]
    have h0 := hIdFnψ τ x1 x2 (by rwa [DSub.comp_id])
    exact pathPPer_eq_left (((hAv.res_valid ψ).res_valid τ).res_valid DSub.shift)
      (by simpa only [CubPer.res_rel, DSub.single_shift, DSub.id_comp, DSub.comp_id] using h0)
  have hCenter : RF.rel DSub.id (.pair y1 (.plam y1.dshift)) (.pair y2 (.plam y2.dshift)) := by
    refine pair_ok (hAv.res_valid ψ) hRFBv hRFBeq (by simpa only [CubPer.res_rel, DSub.id_comp] using hy) ?_
    rw [hRFAt]
    refine plam_ok (((hAv.res_valid ψ).res_valid DSub.id).res_valid DSub.shift) ?_ ?_ ?_
    · simpa only [CubPer.res_rel, DSub.lift_id, DSub.id_comp, DSub.comp_id, Tm.dshift] using hAv.res DSub.shift hy
    · have h0 := hIdBeta ψ (hAv.refl_left hy)
      simpa only [CubPer.res_rel, dsubExt_id, DSub.single_shift, DSub.id_comp, Tm.dsubst1_dshift,
        Tm.dsubst_id] using hAv.sym h0
    · simpa only [CubPer.res_rel, dsubExt_id, DSub.single_shift, DSub.id_comp, Tm.dsubst1_dshift,
        Tm.dsubst_id] using hAv.refl_left hy
  -- Pair with the contraction homotopy `.lam (hfiber ...) ...`
  have hICAt : ∀ {m : Nat} (τ : DSub m k) (c : Tm m 0),
      (FamPer.mk fun {_} τ c t1 t2 =>
        (PiPer (RF.res τ) ⟨fun {_} ρ x u1 u2 =>
          (PathPPer ((RF.res τ).res ρ).dshift (c.dsubst ρ) x).rel DSub.id u1 u2⟩).rel DSub.id t1 t2).at τ c =
      PiPer (RF.res τ) ⟨fun {_} ρ x u1 u2 =>
        (PathPPer ((RF.res τ).res ρ).dshift (c.dsubst ρ) x).rel DSub.id u1 u2⟩ := by
    intro m τ c; ext p ρ f1 f2
    simp only [FamPer.at_rel, PiPer, PathPPer, CubPer.res_rel, DSub.comp_assoc, dsubExt_shift,
      Tm.dsubst_comp, DSub.comp_id, DSub.id_comp, Tm.dsubst_id]
  have hICBv : ∀ {m : Nat} {τ : DSub m k} {c1 c2 : Tm m 0}, RF.rel τ c1 c2 →
      PerValid S ((FamPer.mk fun {_} τ c t1 t2 =>
        (PiPer (RF.res τ) ⟨fun {_} ρ x u1 u2 =>
          (PathPPer ((RF.res τ).res ρ).dshift (c.dsubst ρ) x).rel DSub.id u1 u2⟩).rel DSub.id t1 t2).at τ c1) := by
    intro m τ c1 _ _
    rw [hICAt]
    refine perValid_pi (hRFv.res_valid τ) (fun {_} ρ {x1 _} _ => ?_) (fun {_} ρ {x1 x2} hx => ?_)
    · have hEqP : (FamPer.mk fun {_} ρ x u1 u2 =>
          (PathPPer ((RF.res τ).res ρ).dshift (c1.dsubst ρ) x).rel DSub.id u1 u2).at ρ x1 =
          PathPPer ((RF.res τ).res ρ).dshift (c1.dsubst ρ) x1 := by
        ext q η u1 u2; simp only [FamPer.at_rel, PathPPer, CubPer.res_rel, DSub.comp_assoc, dsubExt_shift,
          Tm.dsubst_comp, DSub.comp_id, DSub.id_comp, Tm.dsubst_id]
      rw [hEqP]; exact perValid_pathP (((hRFv.res_valid τ).res_valid ρ).res_valid DSub.shift)
    · have hEqP : ∀ x, (FamPer.mk fun {_} ρ x u1 u2 =>
          (PathPPer ((RF.res τ).res ρ).dshift (c1.dsubst ρ) x).rel DSub.id u1 u2).at ρ x =
          PathPPer ((RF.res τ).res ρ).dshift (c1.dsubst ρ) x := fun x => by
        ext q η u1 u2; simp only [FamPer.at_rel, PathPPer, CubPer.res_rel, DSub.comp_assoc, dsubExt_shift,
          Tm.dsubst_comp, DSub.comp_id, DSub.id_comp, Tm.dsubst_id]
      rw [hEqP x1, hEqP x2]
      exact pathPPer_eq_right (((hRFv.res_valid τ).res_valid ρ).res_valid DSub.shift)
        (by simpa only [CubPer.res_rel, DSub.single_shift, DSub.id_comp] using hx)
  have hICBeq : ∀ {m : Nat} {τ : DSub m k} {c1 c2 : Tm m 0}, RF.rel τ c1 c2 →
      (FamPer.mk fun {_} τ c t1 t2 =>
        (PiPer (RF.res τ) ⟨fun {_} ρ x u1 u2 =>
          (PathPPer ((RF.res τ).res ρ).dshift (c.dsubst ρ) x).rel DSub.id u1 u2⟩).rel DSub.id t1 t2).at τ c1 =
      (FamPer.mk fun {_} τ c t1 t2 =>
        (PiPer (RF.res τ) ⟨fun {_} ρ x u1 u2 =>
          (PathPPer ((RF.res τ).res ρ).dshift (c.dsubst ρ) x).rel DSub.id u1 u2⟩).rel DSub.id t1 t2).at τ c2 := by
    intro m τ c1 c2 hc
    rw [hICAt, hICAt]
    apply CubPer.eq_of_iff; intro p ρ f1 f2; simp only [PiPer]
    have hpeq : ∀ {q : Nat} (η : DSub q p) (x : Tm q 0),
        PathPPer ((RF.res τ).res (DSub.comp η ρ)).dshift (c1.dsubst (DSub.comp η ρ)) x =
        PathPPer ((RF.res τ).res (DSub.comp η ρ)).dshift (c2.dsubst (DSub.comp η ρ)) x := fun η x =>
      pathPPer_eq_left (((hRFv.res_valid τ).res_valid (DSub.comp η ρ)).res_valid DSub.shift)
        (by simpa only [CubPer.res_rel, DSub.single_shift, DSub.id_comp, DSub.comp_assoc] using hRFv.res (DSub.comp η ρ) hc)
    constructor <;> intro h q η x1 x2 hx
    · rw [← hpeq η x1]; exact h η x1 x2 hx
    · rw [hpeq η x1]; exact h η x1 x2 hx
  refine pair_ok hRFv hICBv hICBeq hCenter ?_
  rw [hICAt, CubPer.res_id]
  have hEqP : ∀ {m : Nat} (τ : DSub m k) (x : Tm m 0),
      (FamPer.mk fun {_} τ x u1 u2 =>
        (PathPPer (RF.res τ).dshift ((Tm.pair y1 (.plam y1.dshift)).dsubst τ) x).rel DSub.id u1 u2).at τ x =
      PathPPer (RF.res τ).dshift ((Tm.pair y1 (.plam y1.dshift)).dsubst τ) x := by
    intro m τ x; ext p ρ u1 u2
    simp only [FamPer.at_rel, PathPPer, CubPer.res_rel, DSub.comp_assoc, dsubExt_shift,
      Tm.dsubst_comp, DSub.comp_id, DSub.id_comp, Tm.dsubst_id]
  intro m0
  refine lam_ok
    (fun {_} τ {x1 _} _ => by rw [hEqP]; exact perValid_pathP ((hRFv.res_valid τ).res_valid DSub.shift))
    (fun {m} τ {p1 p2} hp => ?_) (m := m0)
  rw [DSub.comp_id] at hp
  rw [hEqP]
  let ψ' : DSub m d := DSub.comp τ ψ
  let y1' : Tm m 0 := y1.dsubst τ
  let y2' : Tm m 0 := y2.dsubst τ
  have hy' : RA.rel ψ' y1' y2' := hAv.res τ hy
  -- Rewrite the substituted `lam` bodies into `plam (.pair xLine' (.plam qSq'))`
  have hLamSub : ∀ (A : Ty d 0) (y : Tm k 0) (p : Tm m 0),
      let idFn : Tm d 0 := .lam A (.var 0)
      let A2 : Ty d 2 := A.tshift.tshift
      let φi : Cof (d + 1) := .cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one)
      let tubeX : Tm (d + 2) 2 :=
        .split (.ceq (.var 1) .zero) (Tm.var 1).dshift.dshift
               (.ceq (.var 1) .one) (.papp (Tm.snd (.var 0)).dshift.dshift (.var 0))
      let xLine : Tm (d + 1) 2 := Tm.hcom A2.dshift .one .zero φi tubeX (Tm.var 1).dshift
      let tubeQ : Tm (d + 3) 2 :=
        .split (.ceq (.var 2) .zero) (Tm.var 1).dshift.dshift.dshift
               (.ceq (.var 2) .one) (.papp (Tm.snd (.var 0)).dshift.dshift.dshift (.var 0))
      let qSq : Tm (d + 2) 2 := Tm.hcom A2.dshift.dshift .one (.var 0) φi.dshift tubeQ (Tm.var 1).dshift.dshift
      let φi' : Cof (m + 1) := .cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one)
      let tubeX' : Tm (m + 2) 0 :=
        .split (.ceq (.var 1) .zero) (y.dsubst τ).dshift.dshift
               (.ceq (.var 1) .one) (.papp (Tm.snd p).dshift.dshift (.var 0))
      let xLine' : Tm (m + 1) 0 := Tm.hcom (A.dsubst ψ').dshift .one .zero φi' tubeX' (y.dsubst τ).dshift
      let tubeQ' : Tm (m + 3) 0 :=
        .split (.ceq (.var 2) .zero) (y.dsubst τ).dshift.dshift.dshift
               (.ceq (.var 2) .one) (.papp (Tm.snd p).dshift.dshift.dshift (.var 0))
      let qSq' : Tm (m + 2) 0 := Tm.hcom (A.dsubst ψ').dshift.dshift .one (.var 0) φi'.dshift tubeQ' (y.dsubst τ).dshift.dshift
      (((((Tm.plam (.pair xLine (.plam qSq))).dsubst ψ).tsubst (TSub.lift (TSub.single y))).dsubst τ).tsubst1 p) =
      .plam (.pair xLine' (.plam qSq')) := by
    intro A y p
    dsimp only
    rw [Tm.tsubst_dsubst_comm, Tm.dsubst_comp]
    have hL : TSub.dsubst τ (TSub.lift (TSub.single y)) = TSub.lift (TSub.single (y.dsubst τ)) := by
      funext x; refine Fin.cases rfl (fun j => Fin.cases ?_ (fun z => Fin.elim0 z) j) x
      simp only [TSub.dsubst, TSub.lift, TSub.single, Fin.cases_succ, Fin.cases_zero,
        Tm.dsubst_tren_comm]
    rw [hL]
    exact (idEquiv_tsubst_helper A ψ' (y.dsubst τ) p).2
  rw [hLamSub A1 y1 p1, hLamSub A2 y2 p2]
  -- Define `qSq1`, `qSq2`, `xLine1`, `xLine2`
  let φi : Cof (m + 1) := .cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one)
  let tubeX1 : Tm (m + 2) 0 :=
    .split (.ceq (.var 1) .zero) y1'.dshift.dshift
           (.ceq (.var 1) .one) (.papp (Tm.snd p1).dshift.dshift (.var 0))
  let tubeX2 : Tm (m + 2) 0 :=
    .split (.ceq (.var 1) .zero) y2'.dshift.dshift
           (.ceq (.var 1) .one) (.papp (Tm.snd p2).dshift.dshift (.var 0))
  let xLine1 : Tm (m + 1) 0 := Tm.hcom (A1.dsubst ψ').dshift .one .zero φi tubeX1 y1'.dshift
  let xLine2 : Tm (m + 1) 0 := Tm.hcom (A2.dsubst ψ').dshift .one .zero φi tubeX2 y2'.dshift
  let tubeQ1 : Tm (m + 3) 0 :=
    .split (.ceq (.var 2) .zero) y1'.dshift.dshift.dshift
           (.ceq (.var 2) .one) (.papp (Tm.snd p1).dshift.dshift.dshift (.var 0))
  let tubeQ2 : Tm (m + 3) 0 :=
    .split (.ceq (.var 2) .zero) y2'.dshift.dshift.dshift
           (.ceq (.var 2) .one) (.papp (Tm.snd p2).dshift.dshift.dshift (.var 0))
  let qSq1 : Tm (m + 2) 0 := Tm.hcom (A1.dsubst ψ').dshift.dshift .one (.var 0) φi.dshift tubeQ1 y1'.dshift.dshift
  let qSq2 : Tm (m + 2) 0 := Tm.hcom (A2.dsubst ψ').dshift.dshift .one (.var 0) φi.dshift tubeQ2 y2'.dshift.dshift
  -- Notice `qSq_i.dsubst1 .zero = xLine_i`!
  have hQ0 : ∀ (A : Ty d 0) (y' p : Tm m 0),
      (Tm.hcom (A.dsubst ψ').dshift.dshift .one (.var 0) φi.dshift
        (.split (.ceq (.var 2) .zero) y'.dshift.dshift.dshift
                (.ceq (.var 2) .one) (.papp (Tm.snd p).dshift.dshift.dshift (.var 0)))
        y'.dshift.dshift).dsubst1 .zero =
      Tm.hcom (A.dsubst ψ').dshift .one .zero φi
        (.split (.ceq (.var 1) .zero) y'.dshift.dshift
                (.ceq (.var 1) .one) (.papp (Tm.snd p).dshift.dshift (.var 0)))
        y'.dshift := by
    intro A y' p
    have hD3 : (DSub.comp (DSub.lift (DSub.single .zero))
        (DSub.comp DSub.shift (DSub.comp DSub.shift DSub.shift)) : DSub (m + 2) m) =
        DSub.comp DSub.shift DSub.shift := by
      funext i; rfl
    have hD2 : (DSub.comp (DSub.single .zero) (DSub.comp DSub.shift DSub.shift) : DSub (m + 1) m) = DSub.shift := by
      rw [DSub.comp_assoc, DSub.single_shift, DSub.id_comp]
    have hA' : (((A.dsubst ψ').dshift.dshift.dshift).dsubst (DSub.lift (DSub.single .zero))) =
        (A.dsubst ψ').dshift.dshift := by
      generalize A.dsubst ψ' = B
      simp only [Ty.dshift, Ty.dsubst_comp, hD3]
    have hT' : ∀ t : Tm m 0, (t.dshift.dshift.dshift).dsubst (DSub.lift (DSub.single .zero)) = t.dshift.dshift := by
      intro t; simp only [Tm.dshift, Tm.dsubst_comp, hD3]
    have hY' : (y'.dshift.dshift).dsubst (DSub.single .zero) = y'.dshift := by
      simp only [Tm.dshift, Tm.dsubst_comp, hD2]
    have hC' : φi.dshift.dsubst (DSub.single .zero) = φi := by
      simp only [Cof.dshift, Cof.dsubst_comp, DSub.single_shift, Cof.dsubst_id]
    have hv0 : Dim.subst (DSub.single (.zero : Dim (m + 1))) (.var 0) = .zero := rfl
    have hv2 : Dim.subst (DSub.lift (DSub.single (.zero : Dim (m + 1)))) (.var 2) = .var 1 := rfl
    have hv0l : Dim.subst (DSub.lift (DSub.single (.zero : Dim (m + 1)))) (.var 0) = .var 0 := rfl
    simp only [Tm.hcom, Tm.dsubst1, Tm.dsubst, Cof.dsubst, Dim.subst_zero, Dim.subst_one,
      hv0, hv2, hv0l, hA', hT', hY', hC']
  -- Step A: `qSq1 ~ qSq2` in `RA` at `DSub.comp DSub.shift (DSub.comp DSub.shift ψ')` via `hKanA`!
  let σQ : DSub (m + 3) d := DSub.comp DSub.shift (DSub.comp DSub.shift (DSub.comp DSub.shift ψ'))
  have hQ12 : RA.rel (DSub.comp DSub.shift (DSub.comp DSub.shift ψ')) qSq1 qSq2 := by
    have h0 := hKanA σQ
      (by
        have h1 := semTyAt_dsubst σQ (semTyAt_refl_left hA)
        simpa only [Ty.dshift, Ty.dsubst_comp, σQ] using h1)
      (by
        have h1 := semTyAt_dsubst σQ (semTyAt_refl_right hA)
        simpa only [Ty.dshift, Ty.dsubst_comp, σQ] using h1)
      .one (.var 0) φi.dshift φi.dshift tubeQ1 tubeQ2 y1'.dshift.dshift y2'.dshift.dshift
      (fun _ => Iff.rfl)
      (fun {p} ρ hρ => by
        have hcov : CofSat DSub.id (.cor ((Cof.ceq (.var 2) .zero).dsubst (DSub.lift ρ))
            ((Cof.ceq (.var 2) .one).dsubst (DSub.lift ρ))) := by
          simp only [CofSat, Cof.dsubst, Dim.subst_var, Dim.subst_zero, Dim.subst_one, Dim.subst_id]
          rcases hρ with h0 | h1
          · left; have h0' : ρ 1 = .zero := h0; change (ρ 1).dshift = .zero; rw [h0']; rfl
          · right; have h1' : ρ 1 = .one := h1; change (ρ 1).dshift = .one; rw [h1']; rfl
        refine split_ok hAv (fun _ => Iff.rfl) (fun _ => Iff.rfl) hcov
          (fun {q} η _ => by
            have hsub : DSub.comp η (DSub.comp (DSub.lift ρ) σQ) =
                DSub.comp (DSub.comp (DSub.comp (DSub.comp η DSub.shift) ρ) (DSub.comp DSub.shift DSub.shift)) ψ' := by
              simp only [σQ, dsub_lift_comp_shift, DSub.comp_assoc]
            rw [hsub]
            simpa only [Tm.dshift, Tm.dsubst_comp, dsub_lift_comp_shift, DSub.comp_assoc] using
              hAv.res (DSub.comp (DSub.comp (DSub.comp η DSub.shift) ρ) (DSub.comp DSub.shift DSub.shift)) hy')
          (fun {q} η _ => by
            let ζ : DSub q m := DSub.comp (DSub.comp (DSub.comp η DSub.shift) ρ) (DSub.comp DSub.shift DSub.shift)
            have hsub : DSub.comp η (DSub.comp (DSub.lift ρ) σQ) = DSub.comp ζ ψ' := by
              simp only [σQ, ζ, dsub_lift_comp_shift, DSub.comp_assoc]
            rw [hsub]
            have hp0 := hp.2.1 ζ (η 0)
            simp only [CubPer.res_rel, dsubExt_shift, DSub.comp_id] at hp0
            simpa only [Tm.dsubst, Tm.dshift, Tm.dsubst_comp, dsub_lift_comp_shift, DSub.comp_assoc,
              Dim.subst_var, DSub.lift, Fin.cases_zero, ζ, ψ'] using hp0)
          (fun {q} η h0 h1 => by
            simp only [Cof.dsubst, CofSat, Dim.subst_var, Dim.subst_zero, Dim.subst_one] at h0 h1
            exact absurd (h0.symm.trans h1) (fun hc => by cases hc)))
      (by
        have hsub : DSub.comp (DSub.single .one) σQ = DSub.comp DSub.shift (DSub.comp DSub.shift ψ') := by
          simp only [σQ, DSub.comp_assoc, DSub.single_shift, DSub.id_comp]
        rw [hsub]
        simpa only [Tm.dshift, Tm.dsubst_comp, DSub.comp_assoc] using hAv.res (DSub.comp DSub.shift DSub.shift) hy')
      (fun {p} ρ hρ => by
        have hsub : DSub.comp ρ (DSub.comp (DSub.single .one) σQ) =
            DSub.comp (DSub.comp ρ (DSub.comp DSub.shift DSub.shift)) ψ' := by
          simp only [σQ, DSub.comp_assoc, DSub.single_shift, DSub.id_comp]
        rw [hsub]
        have hT1 : (tubeQ1.dsubst1 .one).dsubst ρ =
            .split (.ceq (ρ 1) .zero) (y1'.dsubst (DSub.comp ρ (DSub.comp DSub.shift DSub.shift)))
              (.ceq (ρ 1) .one) (.papp ((Tm.snd p1).dsubst (DSub.comp ρ (DSub.comp DSub.shift DSub.shift))) .one) := by
          have hv2 : Dim.subst ρ (Dim.subst (DSub.single .one) (.var 2)) = ρ 1 := rfl
          have hv0 : Dim.subst ρ (Dim.subst (DSub.single .one) (.var 0)) = .one := rfl
          simp only [tubeQ1, Tm.dsubst1, Tm.dsubst, Cof.dsubst, Tm.dshift, Tm.dsubst_comp,
            DSub.comp_assoc, DSub.single_shift, DSub.id_comp, Dim.subst_zero, Dim.subst_one, hv2, hv0]
        have hB1 : (y1'.dshift.dshift).dsubst ρ = y1'.dsubst (DSub.comp ρ (DSub.comp DSub.shift DSub.shift)) := by
          simp only [Tm.dshift, Tm.dsubst_comp, DSub.comp_assoc]
        rw [hT1, hB1]
        rcases hρ with h0 | h1
        · have h0' : ρ 1 = .zero := h0
          rw [h0']
          exact split_l_eq hAv rfl (hAv.res _ (hAv.refl_left hy'))
        · have h1' : ρ 1 = .one := h1
          rw [h1']
          have hp1 := hp.2.2.2
          simp only [CubPer.res_rel, dsubExt_shift, DSub.id_comp, Tm.dsubst_id] at hp1
          have hp1ρ := hAv.res (DSub.comp ρ (DSub.comp DSub.shift DSub.shift)) hp1
          simp only [Tm.dsubst, Dim.subst_one, DSub.comp_assoc] at hp1ρ
          have hSp := split_r_eq hAv (φ1 := .ceq .one .zero) (ψ1 := .ceq .one .one)
            (t1 := y1'.dsubst (DSub.comp ρ (DSub.comp DSub.shift DSub.shift)))
            rfl (hAv.refl_left hp1ρ) (fun _ hc => absurd hc (by simp [CofSat]))
          simpa only [Tm.dsubst, DSub.comp_assoc, ψ'] using hAv.trans hSp hp1ρ)
    have hsub : DSub.comp (DSub.single (.var 0)) σQ = DSub.comp DSub.shift (DSub.comp DSub.shift ψ') := by
      simp only [σQ, DSub.comp_assoc, DSub.single_shift, DSub.id_comp]
    rw [hsub] at h0
    simpa only [qSq1, qSq2, Tm.hcom, Ty.dshift, Ty.dsubst_comp, σQ] using h0
  -- Step B: `xLine1 ~ xLine2` immediately from `hQ12` at `j = 0`!
  have hX12 : RA.rel (DSub.comp DSub.shift ψ') xLine1 xLine2 := by
    have h0 := hAv.res (DSub.single .zero) hQ12
    rw [DSub.comp_assoc, DSub.single_shift, DSub.id_comp, ← Tm.dsubst1, ← Tm.dsubst1, hQ0, hQ0] at h0
    exact h0
  -- Step C: `qSq1` at `j = 1` equals `y1'↑`
  have hQ1At1 : RA.rel (DSub.comp DSub.shift ψ') (qSq1.dsubst1 .one) y1'.dshift := by
    have hEq : qSq1.dsubst1 .one =
        .com ((A1.dsubst ψ').dshift.dshift.dshift.dsubst (DSub.lift (DSub.single .one))) .one .one
          (φi.dshift.dsubst (DSub.single .one)) (tubeQ1.dsubst (DSub.lift (DSub.single .one)))
          (y1'.dshift.dshift.dsubst (DSub.single .one)) := by
      simp only [qSq1, Tm.hcom, Tm.dsubst1, Tm.dsubst, Dim.subst_one, Dim.subst_var,
        DSub.single, Fin.cases_zero]
    rw [hEq]
    have hY' : y1'.dshift.dshift.dsubst (DSub.single .one) = y1'.dshift := by
      simp only [Tm.dshift, Tm.dsubst_comp, DSub.comp_assoc, DSub.single_shift, DSub.id_comp]
    rw [hY']
    have h0 := com_refl_eq (hAv.res_valid (DSub.comp DSub.shift (DSub.comp DSub.shift ψ')))
      (A := (A1.dsubst ψ').dshift.dshift.dshift.dsubst (DSub.lift (DSub.single .one)))
      (r := .one) (φ := φi.dshift.dsubst (DSub.single .one))
      (t := tubeQ1.dsubst (DSub.lift (DSub.single .one))) (b := y1'.dshift) rfl
      (by
        show RA.rel (DSub.comp (DSub.single .one) (DSub.comp DSub.shift (DSub.comp DSub.shift ψ'))) _ _
        rw [DSub.comp_assoc, DSub.single_shift, DSub.id_comp]
        simpa only [Tm.dshift] using hAv.res DSub.shift (hAv.refl_left hy'))
    simpa only [CubPer.res_rel, DSub.comp_assoc, DSub.single_shift, DSub.id_comp] using h0
  -- Step D: For the outer path body: `.pair xLine1 (.plam qSq1) ~ .pair xLine2 (.plam qSq2)` in `RF.res τ |>.dshift`!
  have hBody : (RF.res τ).dshift.rel DSub.id (.pair xLine1 (.plam qSq1)) (.pair xLine2 (.plam qSq2)) := by
    have hResRF : (RF.res τ).dshift =
        HfiberPer ((RA.res ψ').dshift) ((RA.res ψ').dshift) (idFn1.dsubst (DSub.comp DSub.shift ψ')) y1'.dshift := by
      simp only [RF, hfiberPer_res, CubPer.res_comp, Tm.dsubst_comp, ψ', y1', DSub.comp_assoc]
    rw [hResRF]
    have hIdFn' : (PiPer (RA.res ψ').dshift ⟨fun {_} ρ _ u1 u2 => (RA.res ψ').dshift.rel ρ u1 u2⟩).rel DSub.id
        (idFn1.dsubst (DSub.comp DSub.shift ψ')) (idFn1.dsubst (DSub.comp DSub.shift ψ')) := fun ρ a1 a2 ha => by
      have ha' : RA.rel (DSub.comp ρ (DSub.comp DSub.shift ψ')) a1 a2 := by
        simpa only [CubPer.res_rel, DSub.comp_id, DSub.comp_assoc] using ha
      have h1 := hAv.trans (hIdBeta _ (hAv.refl_left ha')) (hAv.trans ha' (hAv.sym (hIdBeta _ (hAv.refl_right ha'))))
      simpa only [CubPer.res_rel, DSub.comp_id, DSub.comp_assoc, Tm.dsubst_comp] using h1
    have hAvS : PerValid S (RA.res ψ').dshift := (hAv.res_valid ψ').res_valid DSub.shift
    have hBAt : ∀ {p : Nat} (ρ : DSub p (m + 1)) (x : Tm p 0),
        (FamPer.mk fun {_} ρ x u1 u2 =>
          (PathPPer ((RA.res ψ').dshift.res ρ).dshift
            (.app ((idFn1.dsubst (DSub.comp DSub.shift ψ')).dsubst ρ) x) (y1'.dshift.dsubst ρ)).rel DSub.id u1 u2).at ρ x =
        PathPPer ((RA.res ψ').dshift.res ρ).dshift
          (.app ((idFn1.dsubst (DSub.comp DSub.shift ψ')).dsubst ρ) x) (y1'.dshift.dsubst ρ) := by
      intro p ρ x; ext q η u1 u2
      simp only [FamPer.at_rel, PathPPer, CubPer.res_rel, DSub.comp_assoc, dsubExt_shift,
        Tm.dsubst_comp, DSub.comp_id, DSub.id_comp, Tm.dsubst_id, Tm.dsubst]
    refine pair_ok hAvS
      (fun {_ _ _ _} _ => by rw [hBAt]; exact perValid_pathP ((hAvS.res_valid _).res_valid DSub.shift))
      (fun {_} ρ {a1 a2} ha => by
        rw [hBAt, hBAt]
        have h0 := hIdFn' ρ a1 a2 (by rwa [DSub.comp_id])
        exact pathPPer_eq_left ((hAvS.res_valid ρ).res_valid DSub.shift)
          (by simpa only [CubPer.res_rel, DSub.single_shift, DSub.id_comp, DSub.comp_id] using h0))
      (by simpa only [CubPer.res_rel, DSub.id_comp] using hX12) ?_
    rw [hBAt]
    refine plam_ok ((hAvS.res_valid DSub.id).res_valid DSub.shift) ?_ ?_ ?_
    · simpa only [CubPer.res_rel, DSub.lift_id, DSub.id_comp, DSub.comp_id, DSub.comp_assoc] using hQ12
    · have h0 := hIdBeta (DSub.comp DSub.shift ψ') (hAv.refl_left hX12)
      have hQ0' : qSq1.dsubst1 .zero = xLine1 := hQ0 A1 y1' p1
      simpa only [CubPer.res_rel, dsubExt_id, DSub.comp_id, DSub.comp_assoc, DSub.single_shift,
        DSub.id_comp, Tm.dsubst_id, hQ0', ψ'] using hAv.sym h0
    · simpa only [CubPer.res_rel, dsubExt_id, DSub.comp_id, DSub.comp_assoc, DSub.single_shift,
        DSub.id_comp, Tm.dsubst_id] using hQ1At1
  -- Step E: Outer path endpoints at `i = 0` and `i = 1`!
  -- Endpoint `i = 0`: `qSq1[lift (single 0)] ~ y1'↑` (and hence `xLine1[0] ~ y1'`)
  have hQAtI0 : RA.rel (DSub.comp DSub.shift ψ') (qSq1.dsubst (DSub.lift (DSub.single .zero))) y1'.dshift := by
    have hTube0 : ∀ r : Dim (m + 1),
        (tubeQ1.dsubst (DSub.lift (DSub.lift (DSub.single .zero)))).dsubst1 r =
        .split (.ceq .zero .zero) y1'.dshift (.ceq .zero .one) (.papp (Tm.snd p1).dshift r) := by
      intro r
      have h1 : DSub.comp (DSub.single r) (DSub.comp (DSub.lift (DSub.lift (DSub.single .zero))) (DSub.comp DSub.shift (DSub.comp DSub.shift DSub.shift))) = DSub.shift := by
        funext i; simp only [DSub.comp, DSub.single, DSub.lift, DSub.shift, Fin.cases_succ, Dim.subst]
      have h2 : Dim.subst (DSub.single r) (Dim.subst (DSub.lift (DSub.lift (DSub.single .zero))) (.var 2)) = .zero := rfl
      have h3 : Dim.subst (DSub.single r) (Dim.subst (DSub.lift (DSub.lift (DSub.single .zero))) (.var 0)) = r := rfl
      simp only [tubeQ1, Tm.dsubst1, Tm.dsubst, Cof.dsubst, Tm.dshift, Tm.dsubst_comp,
        Dim.subst_zero, Dim.subst_one, h1, h2, h3]
    have hSp : ∀ (r : Dim (m + 1)),
        RA.rel (DSub.comp DSub.shift ψ')
          ((tubeQ1.dsubst (DSub.lift (DSub.lift (DSub.single .zero)))).dsubst1 r) y1'.dshift := fun r => by
      rw [hTube0 r]
      exact split_l_eq hAv rfl (hAv.res DSub.shift (hAv.refl_left hy'))
    have hCom := com_face_eq (hAv.res_valid (DSub.comp DSub.shift (DSub.comp DSub.shift ψ')))
      (A := (A1.dsubst ψ').dshift.dshift.dshift.dsubst (DSub.lift (DSub.lift (DSub.single .zero))))
      (r := .one) (r' := .var 0) (φ := φi.dshift.dsubst (DSub.lift (DSub.single .zero)))
      (t := tubeQ1.dsubst (DSub.lift (DSub.lift (DSub.single .zero))))
      (b := y1'.dshift.dshift.dsubst (DSub.lift (DSub.single .zero)))
      (Or.inl rfl)
      (by
        show RA.rel (DSub.comp (DSub.single (.var 0)) (DSub.comp DSub.shift (DSub.comp DSub.shift ψ'))) _ _
        rw [DSub.comp_assoc, DSub.single_shift, DSub.id_comp]
        exact hAv.refl_left (hSp (.var 0)))
      (fun η _ => by
        rw [CubPer.res_rel, ← DSub.comp_assoc η, DSub.comp_assoc (DSub.single _), DSub.single_shift, DSub.id_comp]
        have hY : y1'.dshift.dshift.dsubst (DSub.lift (DSub.single .zero)) = y1'.dshift := by
          have hSub : (DSub.comp (DSub.lift (DSub.single .zero)) (DSub.comp DSub.shift DSub.shift) : DSub (m + 1) m) = DSub.shift := by
            funext i; rfl
          simp only [Tm.dshift, Tm.dsubst_comp, hSub]
        rw [hY]
        exact hAv.sym (hAv.res η (hSp (.var 0))))
    have hEq : qSq1.dsubst (DSub.lift (DSub.single .zero)) =
        .com ((A1.dsubst ψ').dshift.dshift.dshift.dsubst (DSub.lift (DSub.lift (DSub.single .zero))))
          .one (.var 0) (φi.dshift.dsubst (DSub.lift (DSub.single .zero)))
          (tubeQ1.dsubst (DSub.lift (DSub.lift (DSub.single .zero))))
          (y1'.dshift.dshift.dsubst (DSub.lift (DSub.single .zero))) := by
      simp only [qSq1, Tm.hcom, Tm.dsubst, Dim.subst_one, Dim.subst_var, DSub.lift, Fin.cases_zero]
    rw [hEq]
    simp only [CubPer.res_rel, DSub.comp_assoc, DSub.single_shift, DSub.id_comp] at hCom
    exact hAv.trans hCom (hSp (.var 0))
  -- Endpoint `i = 1`: `qSq1[lift (single 1)] ~ .papp (Tm.snd p1).dshift (.var 0)`
  have hQAtI1 : RA.rel (DSub.comp DSub.shift ψ') (qSq1.dsubst (DSub.lift (DSub.single .one)))
      (.papp (Tm.snd p1).dshift (.var 0)) := by
    have hTube1 : ∀ r : Dim (m + 1),
        (tubeQ1.dsubst (DSub.lift (DSub.lift (DSub.single .one)))).dsubst1 r =
        .split (.ceq .one .zero) y1'.dshift (.ceq .one .one) (.papp (Tm.snd p1).dshift r) := by
      intro r
      have h1 : DSub.comp (DSub.single r) (DSub.comp (DSub.lift (DSub.lift (DSub.single .one))) (DSub.comp DSub.shift (DSub.comp DSub.shift DSub.shift))) = DSub.shift := by
        funext i; simp only [DSub.comp, DSub.single, DSub.lift, DSub.shift, Fin.cases_succ, Dim.subst]
      have h2 : Dim.subst (DSub.single r) (Dim.subst (DSub.lift (DSub.lift (DSub.single .one))) (.var 2)) = .one := rfl
      have h3 : Dim.subst (DSub.single r) (Dim.subst (DSub.lift (DSub.lift (DSub.single .one))) (.var 0)) = r := rfl
      simp only [tubeQ1, Tm.dsubst1, Tm.dsubst, Cof.dsubst, Tm.dshift, Tm.dsubst_comp,
        Dim.subst_zero, Dim.subst_one, h1, h2, h3]
    have hSp : ∀ (r : Dim (m + 1)),
        RA.rel (DSub.comp DSub.shift ψ')
          ((tubeQ1.dsubst (DSub.lift (DSub.lift (DSub.single .one)))).dsubst1 r)
          (.papp (Tm.snd p1).dshift r) := fun r => by
      rw [hTube1 r]
      have hpR : RA.rel (DSub.comp DSub.shift ψ') (.papp (Tm.snd p1).dshift r) (.papp (Tm.snd p1).dshift r) := by
        have h0 := hp.2.1 DSub.shift r
        simp only [CubPer.res_rel, dsubExt_shift, DSub.comp_id] at h0
        simpa only [ψ', DSub.comp_assoc] using hAv.refl_left h0
      exact split_r_eq hAv rfl hpR (fun _ hc => absurd hc (by simp [CofSat]))
    have hCom := com_face_eq (hAv.res_valid (DSub.comp DSub.shift (DSub.comp DSub.shift ψ')))
      (A := (A1.dsubst ψ').dshift.dshift.dshift.dsubst (DSub.lift (DSub.lift (DSub.single .one))))
      (r := .one) (r' := .var 0) (φ := φi.dshift.dsubst (DSub.lift (DSub.single .one)))
      (t := tubeQ1.dsubst (DSub.lift (DSub.lift (DSub.single .one))))
      (b := y1'.dshift.dshift.dsubst (DSub.lift (DSub.single .one)))
      (Or.inr rfl)
      (by
        show RA.rel (DSub.comp (DSub.single (.var 0)) (DSub.comp DSub.shift (DSub.comp DSub.shift ψ'))) _ _
        rw [DSub.comp_assoc, DSub.single_shift, DSub.id_comp]
        exact hAv.refl_left (hSp (.var 0)))
      (fun η h1η => by
        rw [CubPer.res_rel, ← DSub.comp_assoc η, DSub.comp_assoc (DSub.single _), DSub.single_shift, DSub.id_comp]
        have hY : y1'.dshift.dshift.dsubst (DSub.lift (DSub.single .one)) = y1'.dshift := by
          have hSub : (DSub.comp (DSub.lift (DSub.single .one)) (DSub.comp DSub.shift DSub.shift) : DSub (m + 1) m) = DSub.shift := by
            funext i; rfl
          simp only [Tm.dshift, Tm.dsubst_comp, hSub]
        rw [hY]
        have hη0 : η 0 = .one := by simpa only [Dim.subst_one, Dim.subst_var] using h1η.symm
        have hp1 := hp.2.2.2
        simp only [CubPer.res_rel, dsubExt_shift, DSub.id_comp, Tm.dsubst_id] at hp1
        have hp1η := hAv.res (DSub.comp η DSub.shift) hp1
        simp only [Tm.dsubst, Dim.subst_one, DSub.comp_assoc] at hp1η
        have hSpη := hAv.res η (hSp (.var 0))
        simp only [Tm.dsubst, Tm.dshift, Tm.dsubst_comp, Dim.subst_var, hη0, DSub.comp_assoc] at hSpη
        have hYη : y1'.dshift.dsubst η = y1'.dsubst (DSub.comp η DSub.shift) := by
          simp only [Tm.dshift, Tm.dsubst_comp]
        rw [hYη]
        simp only [Tm.dsubst1, Tm.dsubst_comp, ψ', DSub.comp_assoc]
        exact hAv.trans (hAv.sym (by simpa only [ψ', DSub.comp_assoc] using hp1η))
          (hAv.sym (by simpa only [Tm.dsubst1, Tm.dsubst_comp, ψ', DSub.comp_assoc] using hSpη)))
    have hEq : qSq1.dsubst (DSub.lift (DSub.single .one)) =
        .com ((A1.dsubst ψ').dshift.dshift.dshift.dsubst (DSub.lift (DSub.lift (DSub.single .one))))
          .one (.var 0) (φi.dshift.dsubst (DSub.lift (DSub.single .one)))
          (tubeQ1.dsubst (DSub.lift (DSub.lift (DSub.single .one))))
          (y1'.dshift.dshift.dsubst (DSub.lift (DSub.single .one))) := by
      simp only [qSq1, Tm.hcom, Tm.dsubst, Dim.subst_one, Dim.subst_var, DSub.lift, Fin.cases_zero]
    rw [hEq]
    simp only [CubPer.res_rel, DSub.comp_assoc, DSub.single_shift, DSub.id_comp] at hCom
    exact hAv.trans hCom (hSp (.var 0))
  -- Assemble the outer `plam_ok`!
  have hQ0' : qSq1.dsubst1 .zero = xLine1 := hQ0 A1 y1' p1
  refine plam_ok ((hRFv.res_valid τ).res_valid DSub.shift) hBody ?_ ?_
  · -- At `i = 0`: `(.pair xLine1 (.plam qSq1)).dsubst1 .zero ~ .pair y1' (.plam y1'.dshift)` in `RF.res τ`
    have hX0 : RA.rel ψ' (xLine1.dsubst1 .zero) y1' := by
      have h0 := hAv.res (DSub.single .zero) hQAtI0
      rw [DSub.comp_assoc, DSub.single_shift, DSub.id_comp, Tm.dsubst_comp] at h0
      have h1 : (DSub.comp (DSub.single .zero) (DSub.lift (DSub.single .zero)) : DSub m (m + 2)) =
          DSub.comp (DSub.single .zero) (DSub.single .zero) := by
        funext i; refine Fin.cases rfl (fun j => Fin.cases rfl (fun z => rfl) j) i
      rw [h1, ← Tm.dsubst_comp, ← Tm.dsubst1, ← Tm.dsubst1, hQ0'] at h0
      simpa only [Tm.dshift, Tm.dsubst_comp, DSub.single_shift, Tm.dsubst_id] using h0
    have hRes0 : (RF.res τ).dshift.rel (dsubExt DSub.id .zero)
        ((Tm.pair xLine1 (.plam qSq1)).dsubst1 .zero) ((Tm.pair y1 (.plam y1.dshift)).dsubst τ) := by
      have hEq : (RF.res τ).dshift.rel (dsubExt DSub.id .zero) = (RF.res τ).rel DSub.id := by
        funext u1 u2; simp only [CubPer.res_rel, dsubExt_id, DSub.single_shift]
      rw [hEq, ← CubPer.res_rel_id, CubPer.res_id]
      rw [hfiberPer_res, CubPer.res_comp, Tm.dsubst_comp]
      have hAv' := hAv.res_valid ψ'
      have hIdFn' : (PiPer (RA.res ψ') ⟨fun {_} ρ _ u1 u2 => (RA.res ψ').rel ρ u1 u2⟩).rel DSub.id
          (idFn1.dsubst ψ') (idFn1.dsubst ψ') := fun ρ a1 a2 ha => by
        have ha' : RA.rel (DSub.comp ρ ψ') a1 a2 := by simpa only [CubPer.res_rel, DSub.comp_id] using ha
        have h1 := hAv.trans (hIdBeta _ (hAv.refl_left ha')) (hAv.trans ha' (hAv.sym (hIdBeta _ (hAv.refl_right ha'))))
        simpa only [CubPer.res_rel, DSub.comp_id, Tm.dsubst_comp] using h1
      have hBAt : ∀ {p : Nat} (ρ : DSub p m) (x : Tm p 0),
          (FamPer.mk fun {_} ρ x u1 u2 =>
            (PathPPer ((RA.res ψ').res ρ).dshift (.app ((idFn1.dsubst ψ').dsubst ρ) x) (y1'.dsubst ρ)).rel DSub.id u1 u2).at ρ x =
          PathPPer ((RA.res ψ').res ρ).dshift (.app ((idFn1.dsubst ψ').dsubst ρ) x) (y1'.dsubst ρ) := by
        intro p ρ x; ext q η u1 u2
        simp only [FamPer.at_rel, PathPPer, CubPer.res_rel, DSub.comp_assoc, dsubExt_shift,
          Tm.dsubst_comp, DSub.comp_id, DSub.id_comp, Tm.dsubst_id, Tm.dsubst]
      refine pair_ok hAv'
        (fun {_ _ _ _} _ => by rw [hBAt]; exact perValid_pathP ((hAv'.res_valid _).res_valid DSub.shift))
        (fun {_} ρ {a1 a2} ha => by
          rw [hBAt, hBAt]
          have h0 := hIdFn' ρ a1 a2 (by rwa [DSub.comp_id])
          exact pathPPer_eq_left ((hAv'.res_valid ρ).res_valid DSub.shift)
            (by simpa only [CubPer.res_rel, DSub.single_shift, DSub.id_comp, DSub.comp_id] using h0))
        (by simpa only [CubPer.res_rel, DSub.id_comp] using hX0) ?_
      rw [hBAt]
      refine plam_ok ((hAv'.res_valid DSub.id).res_valid DSub.shift) ?_ ?_ ?_
      · simpa only [CubPer.res_rel, DSub.lift_id, DSub.id_comp, DSub.comp_id, y1', Tm.dshift_dsubst] using hQAtI0
      · have h0 := hIdBeta ψ' (hAv.refl_left hX0)
        have hQ00 : (qSq1.dsubst (DSub.lift (DSub.single .zero))).dsubst1 .zero = xLine1.dsubst1 .zero := by
          rw [Tm.dsubst1, Tm.dsubst_comp]
          have h1 : (DSub.comp (DSub.single .zero) (DSub.lift (DSub.single .zero)) : DSub m (m + 2)) =
              DSub.comp (DSub.single .zero) (DSub.single .zero) := by
            funext i; refine Fin.cases rfl (fun j => Fin.cases rfl (fun z => rfl) j) i
          rw [h1, ← Tm.dsubst_comp, ← Tm.dsubst1, ← Tm.dsubst1, hQ0']
        simpa only [CubPer.res_rel, dsubExt_id, DSub.comp_id, DSub.comp_assoc, DSub.single_shift,
          DSub.id_comp, Tm.dsubst_id, hQ00, Tm.dsubst1, ψ'] using hAv.sym h0
      · have h1 := hAv.res (DSub.single .one) hQAtI0
        rw [DSub.comp_assoc, DSub.single_shift, DSub.id_comp] at h1
        have h1' : RA.rel ψ' ((qSq1.dsubst (DSub.lift (DSub.single .zero))).dsubst1 .one) y1' := by
          rw [Tm.dsubst1]; simpa only [Tm.dshift, Tm.dsubst_comp, DSub.single_shift, Tm.dsubst_id] using h1
        simpa only [CubPer.res_rel, dsubExt_id, DSub.comp_id, DSub.comp_assoc, DSub.single_shift,
          DSub.id_comp, Tm.dsubst_id] using h1'
    simpa only [Tm.dsubst_id, DSub.comp_id] using hRes0
  · -- At `i = 1`: `(.pair xLine1 (.plam qSq1)).dsubst1 .one ~ p1` in `RF.res τ`
    have hX1 : RA.rel ψ' (xLine1.dsubst1 .one) (.fst p1) := by
      have h0 := hAv.res (DSub.single .zero) hQAtI1
      rw [DSub.comp_assoc, DSub.single_shift, DSub.id_comp, Tm.dsubst_comp] at h0
      have h1 : (DSub.comp (DSub.single .zero) (DSub.lift (DSub.single .one)) : DSub m (m + 2)) =
          DSub.comp (DSub.single .one) (DSub.single .zero) := by
        funext i; refine Fin.cases rfl (fun j => Fin.cases rfl (fun z => rfl) j) i
      rw [h1, ← Tm.dsubst_comp, ← Tm.dsubst1, ← Tm.dsubst1, hQ0'] at h0
      simp only [Tm.dsubst, Tm.dshift, Tm.dsubst_comp, DSub.single_shift, Tm.dsubst_id, Dim.subst_var,
        DSub.single, Fin.cases_zero] at h0
      have hp0 := hp.2.2.1
      simp only [CubPer.res_rel, dsubExt_shift, DSub.id_comp, Tm.dsubst_id, Tm.dsubst_comp] at hp0
      have hbeta := hIdBeta ψ' (hAv.refl_left (by simpa only [CubPer.res_rel, DSub.comp_assoc] using hp.1))
      exact hAv.trans h0 (hAv.trans hp0 hbeta)
    have hRes1 : (RF.res τ).dshift.rel (dsubExt DSub.id .one)
        ((Tm.pair xLine1 (.plam qSq1)).dsubst1 .one) p1 := by
      have hEq : (RF.res τ).dshift.rel (dsubExt DSub.id .one) = (RF.res τ).rel DSub.id := by
        funext u1 u2; simp only [CubPer.res_rel, dsubExt_id, DSub.single_shift]
      rw [hEq, ← CubPer.res_rel_id, CubPer.res_id]
      rw [hfiberPer_res, CubPer.res_comp, Tm.dsubst_comp]
      have hAv' := hAv.res_valid ψ'
      have hIdFn' : (PiPer (RA.res ψ') ⟨fun {_} ρ _ u1 u2 => (RA.res ψ').rel ρ u1 u2⟩).rel DSub.id
          (idFn1.dsubst ψ') (idFn1.dsubst ψ') := fun ρ a1 a2 ha => by
        have ha' : RA.rel (DSub.comp ρ ψ') a1 a2 := by simpa only [CubPer.res_rel, DSub.comp_id] using ha
        have h1 := hAv.trans (hIdBeta _ (hAv.refl_left ha')) (hAv.trans ha' (hAv.sym (hIdBeta _ (hAv.refl_right ha'))))
        simpa only [CubPer.res_rel, DSub.comp_id, Tm.dsubst_comp] using h1
      have hFst1 : (RA.res ψ').rel DSub.id (.fst ((Tm.pair xLine1 (.plam qSq1)).dsubst1 .one)) (.fst p1) := by
        exact hAv'.coh_exp_step_left (ψ := DSub.id) (by simpa only [CubPer.res_rel, DSub.id_comp] using hX1)
          (fun _ => Steps.single (Step.fst_pair _ _))
      have hSnd1 : (PathPPer ((RA.res ψ').res DSub.id).dshift
          (.app ((idFn1.dsubst ψ').dsubst DSub.id) (.fst ((Tm.pair xLine1 (.plam qSq1)).dsubst1 .one)))
          (y1'.dsubst DSub.id)).rel DSub.id
          (.snd ((Tm.pair xLine1 (.plam qSq1)).dsubst1 .one)) (.snd p1) := by
        have hFstEq := pathPPer_eq_left (a1 := y1'.dsubst DSub.id)
          (((hAv'.res_valid DSub.id).res_valid DSub.shift))
          (by
            have h0 := hIdFn' DSub.id _ _ (by simpa only [DSub.comp_id] using hFst1)
            simpa only [CubPer.res_rel, DSub.single_shift, DSub.id_comp, DSub.comp_id] using h0)
        rw [hFstEq]
        refine (perValid_pathP ((hAv'.res_valid DSub.id).res_valid DSub.shift)).coh_exp_step_left
          (ψ := DSub.id) ?_ (fun _ => Steps.single (Step.snd_pair _ _))
        have hQPlam : (PathPPer ((RA.res ψ').res DSub.id).dshift
            (.app ((idFn1.dsubst ψ').dsubst DSub.id) (.fst p1)) (y1'.dsubst DSub.id)).rel DSub.id
            (.plam (qSq1.dsubst (DSub.lift (DSub.single .one)))) (.snd p1) := by
          refine ⟨fun ρ s => ?_, ?_, ?_⟩
          · have hq := hAv.res (DSub.comp (DSub.single s) (DSub.lift ρ)) hQAtI1
            have hSub : (DSub.comp (DSub.comp (DSub.single s) (DSub.lift ρ)) DSub.shift) = ρ := by
              funext i; simp only [DSub.comp, DSub.single, DSub.lift, DSub.shift, Fin.cases_succ, Dim.subst]
              cases ρ i <;> rfl
            rw [DSub.comp_assoc, hSub] at hq
            have hPapp := papp_plam_eq hAv (t := (qSq1.dsubst (DSub.lift (DSub.single .one))).dsubst (DSub.lift ρ)) (r := s)
              (by rw [Tm.dsubst1, Tm.dsubst_comp]; exact hAv.refl_left hq)
            rw [Tm.dsubst1, Tm.dsubst_comp, Tm.dsubst_comp] at hPapp
            have hRhs : ((Tm.papp (Tm.snd p1).dshift (.var 0)).dsubst (DSub.comp (DSub.single s) (DSub.lift ρ))) =
                .papp ((Tm.snd p1).dsubst ρ) s := by
              simp only [Tm.dsubst, Tm.dshift, Tm.dsubst_comp, hSub, Dim.subst_var, DSub.comp,
                DSub.lift, DSub.single, Fin.cases_zero]
            rw [hRhs, Tm.dsubst_comp, DSub.comp_assoc] at hq
            simpa only [CubPer.res_rel, dsubExt_shift, DSub.comp_id, DSub.id_comp, Tm.dsubst,
              Tm.dsubst_comp, ψ', DSub.comp_assoc] using hAv.trans hPapp (by simpa only [Tm.dsubst, ψ', DSub.comp_assoc] using hq)
          · have hq := hAv.res (DSub.single .zero) hQAtI1
            rw [DSub.comp_assoc, DSub.single_shift, DSub.id_comp] at hq
            have hPapp := papp_plam_eq hAv (t := qSq1.dsubst (DSub.lift (DSub.single .one))) (r := .zero)
              (by rw [Tm.dsubst1]; exact hAv.refl_left hq)
            rw [Tm.dsubst1, Tm.dsubst_comp] at hPapp
            simp only [Tm.dsubst, Tm.dshift, Tm.dsubst_comp, DSub.single_shift, Tm.dsubst_id,
              Dim.subst_var, DSub.single, Fin.cases_zero] at hq
            have hp0 := hp.2.2.1
            simp only [CubPer.res_rel, dsubExt_shift, DSub.id_comp, Tm.dsubst_id, Tm.dsubst_comp] at hp0
            simpa only [CubPer.res_rel, dsubExt_id, DSub.comp_id, DSub.comp_assoc, DSub.single_shift,
              DSub.id_comp, Tm.dsubst_id] using hAv.trans hPapp (hAv.trans hq hp0)
          · have hq := hAv.res (DSub.single .one) hQAtI1
            rw [DSub.comp_assoc, DSub.single_shift, DSub.id_comp] at hq
            have hPapp := papp_plam_eq hAv (t := qSq1.dsubst (DSub.lift (DSub.single .one))) (r := .one)
              (by rw [Tm.dsubst1]; exact hAv.refl_left hq)
            rw [Tm.dsubst1, Tm.dsubst_comp] at hPapp
            simp only [Tm.dsubst, Tm.dshift, Tm.dsubst_comp, DSub.single_shift, Tm.dsubst_id,
              Dim.subst_var, DSub.single, Fin.cases_zero] at hq
            have hp1 := hp.2.2.2
            simp only [CubPer.res_rel, dsubExt_shift, DSub.id_comp, Tm.dsubst_id] at hp1
            simpa only [CubPer.res_rel, dsubExt_id, DSub.comp_id, DSub.comp_assoc, DSub.single_shift,
              DSub.id_comp, Tm.dsubst_id] using hAv.trans hPapp (hAv.trans hq hp1)
        exact hQPlam
      exact ⟨hFst1, hSnd1⟩
    simpa only [Tm.dsubst_id] using hRes1

/-! ### 6B. Constructive `SplitElPer`, `cGlue` Decoding, `comUReduct_ok`, and `kanTy_u` -/

/-- Constructive PER extraction for a partial universe code `t : Tm d 0` at level `j`
    (no `Classical.choice`). At any restriction `ψ` where `El (t[ψ])` is a semantic type
    at level `j`, `(SplitElPer S j t).res ψ` equals its unique PER. -/
def SplitElPer (S : Sig) (j : Nat) {d : Nat} (t : Tm d 0) : CubPer d where
  rel {_} ψ u1 u2 :=
    ∃ R : CubPer _, SemTyAt S j (.el (t.dsubst ψ)) (.el (t.dsubst ψ)) R ∧ R.rel DSub.id u1 u2

theorem splitElPer_res_eq {S : Sig} {j k d : Nat} {t1 : Tm d 0} {T2 : Ty k 0}
    {ψ : DSub k d} {R : CubPer k}
    (h : SemTyAt S j (.el (t1.dsubst ψ)) T2 R) :
    (SplitElPer S j t1).res ψ = R := by
  have h1 := semTyAt_refl_left h
  ext m τ u1 u2
  simp only [SplitElPer, CubPer.res_rel]
  constructor
  · rintro ⟨R', hR', hu⟩
    have hD := semTyAt_dsubst τ h1
    simp only [Ty.dsubst, Tm.dsubst_comp] at hD
    rw [semTyAt_unique_left hR' hD] at hu
    simpa only [CubPer.res_rel, DSub.id_comp] using hu
  · intro hu
    have hD := semTyAt_dsubst τ h1
    simp only [Ty.dsubst, Tm.dsubst_comp] at hD
    exact ⟨R.res τ, hD, by simpa only [CubPer.res_rel, DSub.id_comp] using hu⟩

/-- Decoding of `cGlue` at level `j`: `El (cGlue φ1 t1 e1 b1) = El (cGlue φ2 t2 e2 b2)`
    with PER `GluePer φ1 e1 (SplitElPer S j t1) RB`. Handles both `CofSat DSub.id φ1`
    and `¬ CofSat DSub.id φ1` uniformly via coherent expansion. -/
theorem semTyAt_el_cGlue {S : Sig} {j d : Nat} {φ1 φ2 : Cof d}
    {t1 t2 e1 e2 b1 b2 : Tm d 0} {RB : CubPer d}
    (hφ : ∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ1 ↔ CofSat ψ φ2)
    (ht : ∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ1 →
      (UnivPer S j).rel ψ (t1.dsubst ψ) (t2.dsubst ψ))
    (hb : SemTyAt S j (.el b1) (.el b2) RB)
    (he : ∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ1 →
      (EquivPer ((SplitElPer S j t1).res ψ) (RB.res ψ)).rel DSub.id (e1.dsubst ψ) (e2.dsubst ψ)) :
    SemTyAt S j (.el (.cGlue φ1 t1 e1 b1)) (.el (.cGlue φ2 t2 e2 b2))
      (GluePer φ1 e1 (SplitElPer S j t1) RB) := by
  have hGlue : SemTyAt S j (.glue φ1 (.el t1) e1 (.el b1)) (.glue φ2 (.el t2) e2 (.el b2))
      (GluePer φ1 e1 (SplitElPer S j t1) RB) :=
    semTyAt_glue hφ
      (fun ψ hψ => by
        obtain ⟨R, hR⟩ := ht ψ hψ
        rw [splitElPer_res_eq hR]
        exact hR)
      hb he
  refine semTyAt_coh_exp hGlue fun ψ => ?_
  by_cases hψ : CofSat ψ φ1
  · have hψ2 := (hφ ψ).mp hψ
    have ht1 : cofEvalId (φ1.dsubst ψ) = true := (cofEvalId_dsubst_iff ψ φ1).mpr hψ
    have ht2 : cofEvalId (φ2.dsubst ψ) = true := (cofEvalId_dsubst_iff ψ φ2).mpr hψ2
    obtain ⟨R, hR⟩ := ht ψ hψ
    have hG1 := semTyAt_glue_face (S := S) (l := j) (φ := φ1.dsubst ψ) (G := .el (t1.dsubst ψ))
      (e := e1.dsubst ψ) (B := .el (b1.dsubst ψ))
      ((cofSat_dsubst DSub.id ψ φ1).mpr (by simpa only [DSub.id_comp] using hψ))
      (semTyAt_refl_left hR)
    have hG2 := semTyAt_glue_face (S := S) (l := j) (φ := φ2.dsubst ψ) (G := .el (t2.dsubst ψ))
      (e := e2.dsubst ψ) (B := .el (b2.dsubst ψ))
      ((cofSat_dsubst DSub.id ψ φ2).mpr (by simpa only [DSub.id_comp] using hψ2))
      (semTyAt_refl_right hR)
    exact ⟨.el (t1.dsubst ψ), .el (t2.dsubst ψ), R, R,
      TySteps.head (.el_step (.cGlue_face _ _ _ _ ht1)) .refl,
      TySteps.head (.el_step (.cGlue_face _ _ _ _ ht2)) .refl,
      semTyAt_sym hG1, semTyAt_sym hG2⟩
  · have hψ2 : ¬ CofSat ψ φ2 := fun h => hψ ((hφ ψ).mpr h)
    have hf1 : cofEvalId (φ1.dsubst ψ) = false := (cofEvalId_dsubst_false_iff ψ φ1).mpr hψ
    have hf2 : cofEvalId (φ2.dsubst ψ) = false := (cofEvalId_dsubst_false_iff ψ φ2).mpr hψ2
    exact ⟨(Ty.glue φ1 (.el t1) e1 (.el b1)).dsubst ψ, (Ty.glue φ2 (.el t2) e2 (.el b2)).dsubst ψ,
      (GluePer φ1 e1 (SplitElPer S j t1) RB).res ψ, (GluePer φ1 e1 (SplitElPer S j t1) RB).res ψ,
      TySteps.head (.el_cGlue _ _ _ _ hf1) .refl,
      TySteps.head (.el_cGlue _ _ _ _ hf2) .refl,
      semTyAt_dsubst ψ (semTyAt_refl_left hGlue),
      semTyAt_dsubst ψ (semTyAt_refl_right hGlue)⟩

/-- `cGlue` code equality in `UnivPer S j`. -/
theorem cGlue_ok {S : Sig} {j d : Nat} {φ1 φ2 : Cof d}
    {t1 t2 e1 e2 b1 b2 : Tm d 0} {RB : CubPer d}
    (hφ : ∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ1 ↔ CofSat ψ φ2)
    (ht : ∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ1 →
      (UnivPer S j).rel ψ (t1.dsubst ψ) (t2.dsubst ψ))
    (hb : SemTyAt S j (.el b1) (.el b2) RB)
    (he : ∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ1 →
      (EquivPer ((SplitElPer S j t1).res ψ) (RB.res ψ)).rel DSub.id (e1.dsubst ψ) (e2.dsubst ψ)) :
    (UnivPer S j).rel DSub.id (.cGlue φ1 t1 e1 b1) (.cGlue φ2 t2 e2 b2) :=
  ⟨_, semTyAt_el_cGlue hφ ht hb he⟩

/-- `cGlue` face equation in `UnivPer S j`: when `CofSat DSub.id φ`, `cGlue φ t e b ~ t`. -/
theorem cGlue_face_ok {S : Sig} {j d : Nat} {φ : Cof d} {t e b : Tm d 0}
    (hφ : CofSat DSub.id φ) (ht : (UnivPer S j).rel DSub.id t t) :
    (UnivPer S j).rel DSub.id (.cGlue φ t e b) t := by
  refine (perValid_univ (S := S) (j := j)).coh_exp_step_left (ψ := DSub.id) ht fun τ => ?_
  have hτ : CofSat τ φ := by simpa only [DSub.comp_id] using cofSat_mono τ DSub.id φ hφ
  have htrue : cofEvalId (φ.dsubst τ) = true := (cofEvalId_dsubst_iff τ φ).mpr hτ
  exact Steps.single (.cGlue_face _ _ _ _ htrue)

/-- `IsEquivPer` is invariant under equivalent functions. -/
theorem isEquivPer_eq_fn {S : Sig} {k : Nat} {RT RB : CubPer k}
    (hTv : PerValid S RT) (hBv : PerValid S RB)
    {fn1 fn2 : Tm k 0}
    (hfn : (PiPer RT ⟨fun {_} ψ _ t1 t2 => RB.rel ψ t1 t2⟩).rel DSub.id fn1 fn2) :
    IsEquivPer RT RB fn1 = IsEquivPer RT RB fn2 := by
  apply CubPer.eq_of_iff
  intro m ψ u1 u2
  simp only [IsEquivPer, PiPer]
  have hfib : ∀ {p : Nat} (ρ : DSub p m) (b : Tm p 0),
      HfiberPer (RT.res (DSub.comp ρ ψ)) (RB.res (DSub.comp ρ ψ))
        (fn1.dsubst (DSub.comp ρ ψ)) b =
      HfiberPer (RT.res (DSub.comp ρ ψ)) (RB.res (DSub.comp ρ ψ))
        (fn2.dsubst (DSub.comp ρ ψ)) b := fun ρ b =>
    hfiberPer_eq_fn (hTv.res_valid _) (hBv.res_valid _) fun σ a1 a2 ha => by
      have h0 := hfn (DSub.comp σ (DSub.comp ρ ψ)) a1 a2
        (by simpa only [CubPer.res_rel, DSub.comp_id, DSub.comp_assoc] using ha)
      simpa only [CubPer.res_rel, DSub.comp_id, DSub.comp_assoc, Tm.dsubst_comp] using h0
  constructor <;> intro h p ρ b1 b2 hb
  · rw [← hfib ρ b1]; exact h ρ b1 b2 hb
  · rw [hfib ρ b1]; exact h ρ b1 b2 hb

/-- Equivalence half of `comUReduct` on face `α` (Angiuli et al. §2.12). -/
private def uEquiv {d : Nat} (r r' : Dim d) (t : Tm (d + 1) 0) : Tm d 0 :=
  let A_line : Ty (d + 1) 0 := .el t
  let A_r' : Ty d 0 := .el (t.dsubst1 r')
  let f_j : Tm (d + 1) 0 :=
    .lam A_r'.dshift (Tm.coe (A_line.tshift.dsubst DSub.wk1) r'.dshift (.var 0) (.var 0))
  let f_r : Tm d 0 :=
    .lam A_r' (Tm.coe A_line.tshift r' r (.var 0))
  let E_line : Ty (d + 1) 0 := isEquivTy A_r'.dshift A_line f_j
  .pair f_r (Tm.coe E_line r' r (.snd (idEquiv A_r')))

private theorem uEquiv_dsubst {k d : Nat} (σ : DSub k d) (r r' : Dim d) (t : Tm (d + 1) 0) :
    (uEquiv r r' t).dsubst σ = uEquiv (r.subst σ) (r'.subst σ) (t.dsubst (DSub.lift σ)) := by
  simp only [uEquiv, Tm.coe, Tm.dsubst, Ty.dsubst, Cof.dsubst, isEquivTy_dsubst,
    idEquiv_dsubst, Ty.tshift, Ty.dsubst_tren_comm, Dim.dshift_subst,
    Tm.dsubst_comp, DSub.single_lift, DSub.lift_wk1,
    Dim.subst_zero, Dim.subst_one, Dim.subst_var]
  simp only [DSub.comp_assoc]
  rfl

/-- Semantic soundness and reflexivity of `uEquiv r r' t` at level `j < l`, given
    `KanTy` for all semantic types at level `j`. -/
private theorem uEquiv_ok {S : Sig} {l j p : Nat} (hj : j < l)
    (ihBelow : ∀ {j' : Nat}, j' < l → ∀ {d' : Nat} {T1 T2 : Ty d' 0} {R : CubPer d'},
      SemTyAt S j' T1 T2 R → KanTy S j' T1 T2 R)
    {t1 t2 : Tm (p + 1) 0} {R_line : CubPer (p + 1)}
    (hLine : SemTyAt S j (.el t1) (.el t2) R_line)
    (r r' : Dim p) :
    (EquivPer (R_line.res (DSub.single r')) (R_line.res (DSub.single r))).rel DSub.id
      (uEquiv r r' t1) (uEquiv r r' t2) ∧
    (r = r' →
      (EquivPer (R_line.res (DSub.single r')) (R_line.res (DSub.single r'))).rel DSub.id
        (uEquiv r' r' t1) (idEquiv (.el (t1.dsubst1 r')))) := by
  have hLv := semTyAt_valid hLine
  have hKanLine : KanTy S j (.el t1) (.el t2) R_line := ihBelow hj hLine
  let A_line1 : Ty (p + 1) 0 := .el t1
  let A_line2 : Ty (p + 1) 0 := .el t2
  let A_r'1 : Ty p 0 := .el (t1.dsubst1 r')
  let A_r'2 : Ty p 0 := .el (t2.dsubst1 r')
  let R_r' : CubPer p := R_line.res (DSub.single r')
  let R_r : CubPer p := R_line.res (DSub.single r)
  have hA_r' : SemTyAt S j A_r'1 A_r'2 R_r' := semTyAt_dsubst (DSub.single r') hLine
  have hKanA_r' : KanTy S j A_r'1 A_r'2 R_r' := ihBelow hj hA_r'
  have hRv' : PerValid S R_r' := semTyAt_valid hA_r'
  have hRv : PerValid S R_r := hLv.res_valid (DSub.single r)
  let f_j1 : Tm (p + 1) 0 :=
    .lam A_r'1.dshift (Tm.coe (A_line1.tshift.dsubst DSub.wk1) r'.dshift (.var 0) (.var 0))
  let f_j2 : Tm (p + 1) 0 :=
    .lam A_r'2.dshift (Tm.coe (A_line2.tshift.dsubst DSub.wk1) r'.dshift (.var 0) (.var 0))
  let f_r1 : Tm p 0 := .lam A_r'1 (Tm.coe A_line1.tshift r' r (.var 0))
  let f_r2 : Tm p 0 := .lam A_r'2 (Tm.coe A_line2.tshift r' r (.var 0))
  let E_line1 : Ty (p + 1) 0 := isEquivTy A_r'1.dshift A_line1 f_j1
  let E_line2 : Ty (p + 1) 0 := isEquivTy A_r'2.dshift A_line2 f_j2
  -- Helper: substitution of `f_j` body at `ν : DSub q (p + 1)` and `a : Tm q 0`
  have hCoeSub : ∀ {q : Nat} (ν : DSub q (p + 1)) (A : Ty (p + 1) 0) (a : Tm q 0),
      ((Tm.coe (A.tshift.dsubst DSub.wk1) r'.dshift (.var 0) (.var 0)).dsubst ν).tsubst1 a =
      Tm.coe (A.dsubst (DSub.comp (DSub.lift ν) DSub.wk1)) (r'.dshift.subst ν) (ν 0) a := by
    intro q ν A a
    simp only [Tm.coe, Tm.dsubst, Cof.dsubst, Tm.tsubst1, Tm.tsubst, TSub.single, Fin.cases_zero,
      Dim.subst_var, Dim.subst_zero, Dim.subst_one, Ty.dsubst_comp]
    congr 1
    rw [Ty.tshift, Ty.dsubst_tren_comm, ← Ty.tshift, tsub_dshift_single, ← Ty.tsubst1, Ty.tsubst1_tshift]
  -- Step 1: `f_j1 ~ f_j2` in `PiPer R_r'.dshift R_line`
  have hf_j : (PiPer R_r'.dshift ⟨fun {_} ν _ u1 u2 => R_line.rel ν u1 u2⟩).rel DSub.id f_j1 f_j2 := by
    refine lam_ok (fun {_ _ _ _} _ => hLv.res_valid _) fun {q} ν {a1 a2} ha => ?_
    rw [DSub.comp_id] at ha
    have hσ0 : DSub.comp (DSub.single (r'.dshift.subst ν)) (DSub.comp (DSub.lift ν) DSub.wk1) =
        DSub.comp (DSub.comp ν DSub.shift) (DSub.single r') := by
      funext i
      refine Fin.cases ?_ (fun y => ?_) i
      · simp only [DSub.comp, DSub.single, DSub.lift, DSub.wk1, DSub.shift, Fin.cases_zero,
          Dim.dshift, Dim.subst]
        cases r' <;> rfl
      · simp only [DSub.comp, DSub.single, DSub.lift, DSub.wk1, DSub.shift, Fin.cases_succ,
          Dim.dshift, Dim.subst]
        cases ν y.succ <;> rfl
    have hσ1 : DSub.comp (DSub.single (ν 0)) (DSub.comp (DSub.lift ν) DSub.wk1) = ν := by
      funext i
      refine Fin.cases ?_ (fun y => ?_) i
      · rfl
      · simp only [DSub.comp, DSub.single, DSub.lift, DSub.wk1, DSub.shift, Fin.cases_succ,
          Dim.subst]
        cases ν y.succ <;> rfl
    have hCoe := hKanLine (DSub.comp (DSub.lift ν) DSub.wk1)
      (semTyAt_dsubst _ (semTyAt_refl_left hLine))
      (semTyAt_dsubst _ (semTyAt_refl_right hLine))
      (r'.dshift.subst ν) (ν 0) .cbot .cbot .abort .abort a1 a2
      (fun _ => Iff.rfl)
      (fun _ hbot => absurd hbot (by simp [CofSat]))
      (by rw [hσ0]; simpa only [CubPer.res_rel, R_r', DSub.comp_assoc] using ha)
      (fun _ hbot => absurd hbot (by simp [CofSat]))
    rw [hσ1] at hCoe
    rw [hCoeSub ν A_line1 a1, hCoeSub ν A_line2 a2]
    simpa only [FamPer.at_rel, DSub.id_comp, DSub.comp_id, Tm.coe] using hCoe
  -- Step 2: `f_j.dsubst1 s = .lam A_r' (Tm.coe A_line.tshift r' s (.var 0))` for any `s : Dim p`
  have hf_j_at : ∀ (A_l : Ty (p + 1) 0) (A_0 : Ty p 0) (s : Dim p),
      (Tm.lam A_0.dshift (Tm.coe (A_l.tshift.dsubst DSub.wk1) r'.dshift (.var 0) (.var 0))).dsubst1 s =
      .lam A_0 (Tm.coe A_l.tshift r' s (.var 0)) := by
    intro A_l A_0 s
    simp only [Tm.dsubst1, Tm.coe, Tm.dsubst, Cof.dsubst, Ty.dshift, Ty.dsubst_comp,
      DSub.single_shift, Ty.dsubst_id, dsub_lift_single_wk1, Dim.dshift, Dim.subst_comp,
      Dim.subst_id, Dim.subst_var, Dim.subst_zero, Dim.subst_one, DSub.single, Fin.cases_zero]
  have hf_r1_eq : f_j1.dsubst1 r = f_r1 := hf_j_at A_line1 A_r'1 r
  have hf_r2_eq : f_j2.dsubst1 r = f_r2 := hf_j_at A_line2 A_r'2 r
  -- Step 3: `f_j1.dsubst1 r' ~ .fst (idEquiv A_r'1)` in `PiPer R_r' R_r'`
  have hPiR'v : PerValid S (PiPer R_r' ⟨fun {_} ν _ u1 u2 => R_r'.rel ν u1 u2⟩) :=
    perValid_arrow hRv' hRv'
  have hIdOk := idEquiv_ok hA_r' hKanA_r'
  have hF_r'_id : (PiPer R_r' ⟨fun {_} ν _ u1 u2 => R_r'.rel ν u1 u2⟩).rel DSub.id
      (f_j1.dsubst1 r') (.fst (idEquiv A_r'1)) := by
    rw [hf_j_at A_line1 A_r'1 r']
    have hIdLam : (PiPer R_r' ⟨fun {_} ν _ u1 u2 => R_r'.rel ν u1 u2⟩).rel DSub.id
        (.lam A_r'1 (.var 0)) (.fst (idEquiv A_r'1)) := by
      have hIdRefl : (PiPer R_r' ⟨fun {_} ν _ u1 u2 => R_r'.rel ν u1 u2⟩).rel DSub.id
          (.lam A_r'1 (.var 0)) (.lam A_r'1 (.var 0)) :=
        lam_ok (fun {_ _ _ _} _ => hRv'.res_valid _)
          (fun {_} ν {a1 a2} ha => by
            simpa only [FamPer.at_rel, DSub.id_comp, DSub.comp_id, Tm.dsubst, Tm.tsubst1,
              Tm.tsubst, TSub.single, Fin.cases_zero] using ha)
      have hStep : (PiPer R_r' ⟨fun {_} ν _ u1 u2 => R_r'.rel ν u1 u2⟩).rel DSub.id
          (.fst (idEquiv A_r'1)) (.lam A_r'1 (.var 0)) :=
        hPiR'v.coh_exp_step_left (ψ := DSub.id) hIdRefl
          (fun τ => Steps.single (Step.fst_pair _ _))
      exact fun {_} => hPiR'v.sym hStep
    have hMid : (PiPer R_r' ⟨fun {_} ν _ u1 u2 => R_r'.rel ν u1 u2⟩).rel DSub.id
        (.lam A_r'1 (Tm.coe A_line1.tshift r' r' (.var 0))) (.lam A_r'1 (.var 0)) := by
      refine lam_ok (fun {_ _ _ _} _ => hRv'.res_valid _) fun {q} ν {a1 a2} ha => ?_
      rw [DSub.comp_id] at ha
      have hSub : ((Tm.coe A_line1.tshift r' r' (.var 0)).dsubst ν).tsubst1 a1 =
          Tm.coe (A_line1.dsubst (DSub.lift ν)) (r'.subst ν) (r'.subst ν) a1 := by
        simp only [Tm.coe, Tm.dsubst, Cof.dsubst, Tm.tsubst1, Tm.tsubst, TSub.single, Fin.cases_zero,
          Dim.subst_zero, Dim.subst_one]
        congr 1
        rw [Ty.tshift, Ty.dsubst_tren_comm, ← Ty.tshift, tsub_dshift_single, ← Ty.tsubst1, Ty.tsubst1_tshift]
      rw [hSub]
      have hRefl := com_refl_eq (hLv.res_valid (DSub.lift ν)) (A := A_line1.dsubst (DSub.lift ν))
        (r := r'.subst ν) (r' := r'.subst ν) (φ := .cbot) (t := .abort) (b := a1) rfl
        (by
          rw [CubPer.res_rel, dsub_single_comp_lift]
          exact hRv'.refl_left ha)
      rw [CubPer.res_rel, dsub_single_comp_lift] at hRefl
      simpa only [FamPer.at_rel, DSub.id_comp, DSub.comp_id, Tm.coe, R_r', Tm.dsubst, Tm.tsubst1,
        Tm.tsubst, TSub.single, Fin.cases_zero] using hRv'.trans hRefl ha
    exact fun {_} => hPiR'v.trans hMid hIdLam
  -- Step 4: `E_line1 ~ E_line2` at level `j` and hence `KanTy` by `ihBelow hj`!
  have hE_line : SemTyAt S j E_line1 E_line2 (IsEquivPer R_r'.dshift R_line f_j1) :=
    semTyAt_isEquivTy (semTyAt_dsubst DSub.shift hA_r') hLine hf_j
  have hKanE : KanTy S j E_line1 E_line2 (IsEquivPer R_r'.dshift R_line f_j1) := ihBelow hj hE_line
  -- Step 5: `Tm.coe E_line1 r' r (.snd (idEquiv A_r'1)) ~ Tm.coe E_line2 r' r (.snd (idEquiv A_r'2))`
  have hResE_r' : (IsEquivPer R_r'.dshift R_line f_j1).res (DSub.single r') =
      IsEquivPer R_r' R_r' (.fst (idEquiv A_r'1)) := by
    rw [isEquivPer_res, CubPer.res_comp, DSub.single_shift, CubPer.res_id]
    exact isEquivPer_eq_fn hRv' hRv' hF_r'_id
  have hResE_r : (IsEquivPer R_r'.dshift R_line f_j1).res (DSub.single r) =
      IsEquivPer R_r' R_r f_r1 := by
    rw [isEquivPer_res, CubPer.res_comp, DSub.single_shift, CubPer.res_id, ← Tm.dsubst1, hf_r1_eq]
  have hSndBase : (IsEquivPer R_r'.dshift R_line f_j1).rel (DSub.single r')
      (.snd (idEquiv A_r'1)) (.snd (idEquiv A_r'2)) := by
    rw [← CubPer.res_rel_id, hResE_r']
    have hs : (IsEquivPer (R_r'.res DSub.id) (R_r'.res DSub.id) (.fst (idEquiv A_r'1))).rel DSub.id
        (.snd (idEquiv A_r'1)) (.snd (idEquiv A_r'2)) := hIdOk.2
    rw [CubPer.res_id] at hs
    exact fun {_} => hs
  have hCoeE : (IsEquivPer R_r'.dshift R_line f_j1).rel (DSub.single r)
      (Tm.coe E_line1 r' r (.snd (idEquiv A_r'1)))
      (Tm.coe E_line2 r' r (.snd (idEquiv A_r'2))) :=
    hKanE.coe (semTyAt_refl_left hE_line) (semTyAt_refl_right hE_line) r' r hSndBase
  -- Step 6: `f_r1 ~ f_r2` in `PiPer R_r' R_r`
  have hf_r : (PiPer R_r' ⟨fun {_} ν _ u1 u2 => R_r.rel ν u1 u2⟩).rel DSub.id f_r1 f_r2 := by
    rw [← hf_r1_eq, ← hf_r2_eq]
    intro q ν a1 a2 ha
    have hS : DSub.comp (DSub.comp ν (DSub.single r)) DSub.shift = ν := by
      rw [← DSub.comp_assoc, DSub.single_shift, DSub.comp_id]
    have h1 := hf_j (DSub.comp ν (DSub.single r)) a1 a2 (by
      simpa only [CubPer.res_rel, R_r', DSub.comp_id, hS] using ha)
    simpa only [CubPer.res_rel, R_r, DSub.comp_id, Tm.dsubst1, Tm.dsubst_comp] using h1
  -- Helper: `EquivPer` family `.at` simplification
  have hEqAt : ∀ {q : Nat} (ν : DSub q p) (f : Tm q 0),
      (FamPer.mk fun {_} ν fn t1 t2 =>
        (IsEquivPer (R_r'.res ν) (R_r.res ν) fn).rel DSub.id t1 t2).at ν f =
      IsEquivPer (R_r'.res ν) (R_r.res ν) f := by
    intro q ν f; ext m τ u1 u2
    rw [FamPer.at_rel, ← CubPer.res_rel_id, isEquivPer_res]
    rw [CubPer.res_comp (R := R_r'), CubPer.res_comp (R := R_r)]
  have hPiV := perValid_arrow hRv' hRv
  -- Assemble Part 1: `uEquiv r r' t1 ~ uEquiv r r' t2`
  have hPart1 : (EquivPer R_r' R_r).rel DSub.id (uEquiv r r' t1) (uEquiv r r' t2) := by
    refine pair_ok hPiV
      (fun {q ν fn1 fn2} hfn => by
        rw [hEqAt]
        refine perValid_isEquiv (hRv'.res_valid ν) (hRv.res_valid ν) fun σ a1 a2 ha => ?_
        have ha' : R_r'.rel (DSub.comp σ ν) a1 a2 := by
          simpa only [CubPer.res_rel, DSub.comp_id] using ha
        have h1' := hfn σ a1 a1 (hRv'.refl_left ha')
        have h2' := hfn σ a2 a1 (hRv'.sym ha')
        simpa only [CubPer.res_rel, DSub.comp_id] using hRv.trans h1' (hRv.sym h2'))
      (fun {q ν fn1 fn2} hfn => by
        rw [hEqAt, hEqAt]
        exact isEquivPer_eq_fn (hRv'.res_valid ν) (hRv.res_valid ν) fun σ a1 a2 ha => by
          have ha' : R_r'.rel (DSub.comp σ ν) a1 a2 := by
            simpa only [CubPer.res_rel, DSub.comp_id] using ha
          simpa only [CubPer.res_rel, DSub.comp_id] using hfn σ a1 a2 ha')
      hf_r ?_
    rw [hEqAt, CubPer.res_id, CubPer.res_id, ← hResE_r, CubPer.res_rel_id]
    exact hCoeE
  refine ⟨hPart1, ?_⟩
  -- Part 2: When `r = r'`, `uEquiv r' r' t1 ~ idEquiv A_r'1`
  intro hrr
  subst hrr
  have hFst : (PiPer R_r' ⟨fun {_} ν _ u1 u2 => R_r'.rel ν u1 u2⟩).rel DSub.id
      (.fst (uEquiv r r t1)) (.fst (idEquiv A_r'1)) := by
    refine hPiR'v.trans (fst_pair_eq hPiR'v (hPiR'v.refl_left hf_r)) ?_
    rw [← hf_r1_eq]; exact hF_r'_id
  have hSnd : (FamPer.mk fun {_} ν fn t1 t2 =>
        (IsEquivPer (R_r'.res ν) (R_r'.res ν) fn).rel DSub.id t1 t2).rel DSub.id
      (.fst (uEquiv r r t1)) (.snd (uEquiv r r t1)) (.snd (idEquiv A_r'1)) := by
    change (IsEquivPer (R_r'.res DSub.id) (R_r'.res DSub.id) (.fst (uEquiv r r t1))).rel DSub.id _ _
    rw [CubPer.res_id]
    have hEqFn := isEquivPer_eq_fn hRv' hRv' hFst
    rw [hEqFn, ← hResE_r']
    have hEv := semTyAt_valid hE_line
    have hEvR' := hEv.res_valid (DSub.single r)
    have hSndStep : ((IsEquivPer R_r'.dshift R_line f_j1).res (DSub.single r)).rel DSub.id
        (.snd (uEquiv r r t1)) (Tm.coe E_line1 r r (.snd (idEquiv A_r'1))) :=
      snd_pair_eq hEvR' (a := f_r1) (by
        rw [CubPer.res_rel, DSub.id_comp]; exact fun {_} => hEv.refl_left hCoeE)
    have hReflCoe : ((IsEquivPer R_r'.dshift R_line f_j1).res (DSub.single r)).rel DSub.id
        (Tm.coe E_line1 r r (.snd (idEquiv A_r'1))) (.snd (idEquiv A_r'1)) := by
      rw [CubPer.res_rel, DSub.id_comp]
      exact fun {_} => com_refl_eq hEv (A := E_line1) (r := r) (r' := r) (φ := .cbot)
        (t := .abort) (b := .snd (idEquiv A_r'1)) rfl (hEv.refl_left hSndBase)
    exact fun {_} => hEvR'.trans hSndStep hReflCoe
  exact ⟨hFst, hSnd⟩

/-- Semantic soundness of `comUReduct` in `UnivPer S j` (Angiuli et al. §2.12). -/
theorem comUReduct_ok {S : Sig} {l j k : Nat} (hj : j < l)
    (ihBelow : ∀ {j' : Nat}, j' < l → ∀ {d' : Nat} {T1 T2 : Ty d' 0} {R : CubPer d'},
      SemTyAt S j' T1 T2 R → KanTy S j' T1 T2 R)
    {r r' : Dim k} {φ1 φ2 : Cof k} {t1 t2 : Tm (k + 1) 0} {b1 b2 : Tm k 0}
    (hφ : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 ↔ CofSat τ φ2)
    (ht : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
      (UnivPer S j).rel (DSub.lift τ) (t1.dsubst (DSub.lift τ)) (t2.dsubst (DSub.lift τ)))
    (hb : (UnivPer S j).rel (DSub.single r) b1 b2)
    (hbd : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
      (UnivPer S j).rel (DSub.comp τ (DSub.single r)) ((t1.dsubst1 r).dsubst τ) (b1.dsubst τ)) :
    (UnivPer S j).rel DSub.id (comUReduct r r' φ1 t1 b1) (comUReduct r r' φ2 t2 b2) := by
  obtain ⟨RB, hB⟩ := hb
  have hBv := semTyAt_valid hB
  have hKanB : KanTy S j (.el b1) (.el b2) RB := ihBelow hj hB
  have hUv : PerValid S (UnivPer S j (d := k)) := perValid_univ
  let δ1 : Cof k := .cor φ1 (.ceq r r')
  let δ2 : Cof k := .cor φ2 (.ceq r r')
  let T_code1 : Tm k 0 := .split φ1 (t1.dsubst1 r') (.ceq r r') b1
  let T_code2 : Tm k 0 := .split φ2 (t2.dsubst1 r') (.ceq r r') b2
  let E_code1 : Tm k 0 := .split φ1 (uEquiv r r' t1) (.ceq r r') (idEquiv (.el b1))
  let E_code2 : Tm k 0 := .split φ2 (uEquiv r r' t2) (.ceq r r') (idEquiv (.el b2))
  -- Check `comUReduct` equals `.cGlue δ T_code E_code b` definitionally
  change (UnivPer S j).rel DSub.id (.cGlue δ1 T_code1 E_code1 b1) (.cGlue δ2 T_code2 E_code2 b2)
  -- Helper 1: `δ1 ↔ δ2`
  have hδ : ∀ {m : Nat} (τ : DSub m k), CofSat τ δ1 ↔ CofSat τ δ2 := fun τ => by
    simp only [δ1, δ2, CofSat, hφ τ]
  -- Helper 2: `t1[r'][ρ] ~ t2[r'][ρ]` when `CofSat ρ φ1`
  have ht_at : ∀ {p : Nat} (ρ : DSub p k), CofSat ρ φ1 →
      (UnivPer S j).rel ρ ((t1.dsubst1 r').dsubst ρ) ((t2.dsubst1 r').dsubst ρ) := fun ρ hρ => by
    obtain ⟨R_l, hL⟩ := ht ρ hρ
    have hD := semTyAt_dsubst (DSub.single (r'.subst ρ)) hL
    rw [Ty.dsubst, Ty.dsubst, ← Tm.dsubst1, ← Tm.dsubst1, ← Tm.dsubst1_dsubst, ← Tm.dsubst1_dsubst] at hD
    exact ⟨_, hD⟩
  -- Helper 3: `T_code1[τ] ~ T_code2[τ]` when `CofSat τ δ1`
  have hT_code : ∀ {m : Nat} (τ : DSub m k), CofSat τ δ1 →
      (UnivPer S j).rel τ (T_code1.dsubst τ) (T_code2.dsubst τ) := fun {m} τ hτ => by
    simp only [T_code1, T_code2, Tm.dsubst, Cof.dsubst]
    refine split_ok (perValid_univ (S := S) (j := j) (d := m)) (ψ := DSub.id)
      (fun η => by rw [cofSat_dsubst, cofSat_dsubst]; exact hφ _)
      (fun _ => Iff.rfl)
      ((cofSat_dsubst DSub.id τ δ1).mpr (by simpa only [DSub.id_comp] using hτ))
      (fun η hη => by
        rw [cofSat_dsubst] at hη
        obtain ⟨R, hR⟩ := ht_at (DSub.comp η τ) hη
        exact ⟨R, by simpa only [Tm.dsubst_comp, DSub.comp_assoc] using hR⟩)
      (fun η _ => ⟨RB.res (DSub.comp η τ), by
        simpa only [Ty.dsubst, Tm.dsubst_comp] using semTyAt_dsubst (DSub.comp η τ) hB⟩)
      (fun η hη1 hη2 => by
        rw [cofSat_dsubst] at hη1
        simp only [CofSat, Dim.subst_comp] at hη2
        have hrr : r.subst (DSub.comp η τ) = r'.subst (DSub.comp η τ) := hη2
        have heq : (t1.dsubst1 r).dsubst (DSub.comp η τ) = (t1.dsubst1 r').dsubst (DSub.comp η τ) := by
          rw [Tm.dsubst1_dsubst, Tm.dsubst1_dsubst, hrr]
        obtain ⟨R, hR⟩ := hbd (DSub.comp η τ) hη1
        rw [heq] at hR
        exact ⟨R, by simpa only [Tm.dsubst_comp, DSub.comp_assoc] using hR⟩)
  -- Helper 4: `(SplitElPer S j T_code1).res ρ` on face `φ1` and face `r = r'`
  have hSplit_l : ∀ {p : Nat} (ρ : DSub p k), CofSat ρ φ1 →
      ∀ {R_l : CubPer (p + 1)},
        SemTyAt S j (.el (t1.dsubst (DSub.lift ρ))) (.el (t2.dsubst (DSub.lift ρ))) R_l →
        (SplitElPer S j T_code1).res ρ = R_l.res (DSub.single (r'.subst ρ)) := by
    intro p ρ hρ R_l hL
    have hD : SemTyAt S j (.el ((t1.dsubst1 r').dsubst ρ)) (.el ((t2.dsubst1 r').dsubst ρ))
        (R_l.res (DSub.single (r'.subst ρ))) := by
      have h0 := semTyAt_dsubst (DSub.single (r'.subst ρ)) hL
      rw [Ty.dsubst, Ty.dsubst, ← Tm.dsubst1, ← Tm.dsubst1, ← Tm.dsubst1_dsubst, ← Tm.dsubst1_dsubst] at h0
      exact h0
    have hSp : (UnivPer S j).rel DSub.id (T_code1.dsubst ρ) ((t1.dsubst1 r').dsubst ρ) := by
      simp only [T_code1, Tm.dsubst, Cof.dsubst]
      exact split_l_eq (perValid_univ (S := S) (j := j) (d := p))
        ((cofSat_dsubst DSub.id ρ φ1).mpr (by simpa only [DSub.id_comp] using hρ))
        ⟨_, semTyAt_refl_left hD⟩
    obtain ⟨R', hR'⟩ := hSp
    have hEq := semTyAt_unique_right hR' (semTyAt_refl_left hD)
    rw [hEq] at hR'
    exact splitElPer_res_eq hR'
  have hSplit_r : ∀ {p : Nat} (ρ : DSub p k), r.subst ρ = r'.subst ρ →
      (SplitElPer S j T_code1).res ρ = RB.res ρ := by
    intro p ρ hrr
    have hSp : (UnivPer S j).rel DSub.id (T_code1.dsubst ρ) (b1.dsubst ρ) := by
      simp only [T_code1, Tm.dsubst, Cof.dsubst]
      refine split_r_eq (perValid_univ (S := S) (j := j) (d := p))
        (by simp only [CofSat, Dim.subst_id]; exact hrr)
        ⟨RB.res ρ, semTyAt_dsubst ρ (semTyAt_refl_left hB)⟩ fun ν hν => ?_
      rw [cofSat_dsubst] at hν
      have hrrν : r.subst (DSub.comp ν ρ) = r'.subst (DSub.comp ν ρ) := by
        rw [← Dim.subst_comp, ← Dim.subst_comp, hrr]
      have heq : (t1.dsubst1 r).dsubst (DSub.comp ν ρ) = (t1.dsubst1 r').dsubst (DSub.comp ν ρ) := by
        rw [Tm.dsubst1_dsubst, Tm.dsubst1_dsubst, hrrν]
      obtain ⟨R, hR⟩ := hbd (DSub.comp ν ρ) hν
      rw [heq] at hR
      exact ⟨R, by simpa only [Tm.dsubst_comp, DSub.comp_assoc] using hR⟩
    obtain ⟨R', hR'⟩ := hSp
    have hEq := semTyAt_unique_right hR' (semTyAt_dsubst ρ (semTyAt_refl_left hB))
    rw [hEq] at hR'
    exact splitElPer_res_eq hR'
  -- Apply `cGlue_ok`!
  refine cGlue_ok hδ hT_code hB fun {m} τ hτ => ?_
  obtain ⟨R_τ, hT_τ⟩ := hT_code τ hτ
  have hRT_eq : (SplitElPer S j T_code1).res τ = R_τ := splitElPer_res_eq hT_τ
  have hTv_τ : PerValid S ((SplitElPer S j T_code1).res τ) := by rw [hRT_eq]; exact semTyAt_valid hT_τ
  have hEv_τ := perValid_equiv hTv_τ (hBv.res_valid τ)
  simp only [E_code1, E_code2, Tm.dsubst, Cof.dsubst]
  refine split_ok hEv_τ (ψ := DSub.id)
    (fun η => by rw [cofSat_dsubst, cofSat_dsubst]; exact hφ _)
    (fun _ => Iff.rfl)
    ((cofSat_dsubst DSub.id τ δ1).mpr (by simpa only [DSub.id_comp] using hτ))
    ?_ ?_ ?_
  · -- Left branch (`φ1` holds at `ρ = η.comp τ`): use `uEquiv_ok`!
    intro p η hη
    rw [cofSat_dsubst] at hη
    let ρ : DSub p k := DSub.comp η τ
    obtain ⟨R_l, hL⟩ := ht ρ hη
    have hRT_ρ : ((SplitElPer S j T_code1).res τ).res η = R_l.res (DSub.single (r'.subst ρ)) := by
      rw [CubPer.res_comp]; exact hSplit_l ρ hη hL
    have hRB_ρ : (RB.res τ).res η = R_l.res (DSub.single (r.subst ρ)) := by
      rw [CubPer.res_comp]
      obtain ⟨R', hR'⟩ := hbd ρ hη
      have hDr : SemTyAt S j (.el ((t1.dsubst1 r).dsubst ρ)) (.el ((t2.dsubst1 r).dsubst ρ))
          (R_l.res (DSub.single (r.subst ρ))) := by
        have h0 := semTyAt_dsubst (DSub.single (r.subst ρ)) hL
        rw [Ty.dsubst, Ty.dsubst, ← Tm.dsubst1, ← Tm.dsubst1, ← Tm.dsubst1_dsubst, ← Tm.dsubst1_dsubst] at h0
        exact h0
      have h1 := semTyAt_unique_left hR' hDr
      have h2 := semTyAt_unique_right hR' (semTyAt_dsubst ρ (semTyAt_refl_left hB))
      rw [← h2, h1]
    rw [DSub.comp_id, ← CubPer.res_rel_id, equivPer_res, hRT_ρ, hRB_ρ, Tm.dsubst_comp, Tm.dsubst_comp,
      uEquiv_dsubst, uEquiv_dsubst]
    exact (uEquiv_ok hj ihBelow hL (r.subst ρ) (r'.subst ρ)).1
  · -- Right branch (`r = r'` holds at `ρ = η.comp τ`): use `idEquiv_ok`!
    intro p η hη
    simp only [CofSat, Dim.subst_comp] at hη
    let ρ : DSub p k := DSub.comp η τ
    have hRT_ρ : ((SplitElPer S j T_code1).res τ).res η = RB.res ρ := by
      rw [CubPer.res_comp]; exact hSplit_r ρ hη
    rw [DSub.comp_id, ← CubPer.res_rel_id, equivPer_res, hRT_ρ, CubPer.res_comp,
      Tm.dsubst_comp, Tm.dsubst_comp, idEquiv_dsubst, idEquiv_dsubst]
    exact idEquiv_ok (semTyAt_dsubst ρ hB) (kanTy_dsubst ρ hKanB)
  · -- Overlap (`φ1` and `r = r'` both hold at `ρ = η.comp τ`): `uEquiv ~ idEquiv (El t1[r']) ~ idEquiv (El b1)`!
    intro p η hη1 hη2
    rw [cofSat_dsubst] at hη1
    simp only [CofSat, Dim.subst_comp] at hη2
    let ρ : DSub p k := DSub.comp η τ
    have hrr : r.subst ρ = r'.subst ρ := hη2
    obtain ⟨R_l, hL⟩ := ht ρ hη1
    have hRT_ρ : ((SplitElPer S j T_code1).res τ).res η = RB.res ρ := by
      rw [CubPer.res_comp]; exact hSplit_r ρ hrr
    have hRB_eq : R_l.res (DSub.single (r'.subst ρ)) = RB.res ρ := by
      rw [← hSplit_l ρ hη1 hL, hSplit_r ρ hrr]
    rw [DSub.comp_id, ← CubPer.res_rel_id, equivPer_res, hRT_ρ, CubPer.res_comp,
      Tm.dsubst_comp, Tm.dsubst_comp, uEquiv_dsubst, idEquiv_dsubst]
    have hU := (uEquiv_ok hj ihBelow hL (r'.subst ρ) (r'.subst ρ)).2 rfl
    rw [hRB_eq] at hU
    rw [hrr]
    have hEqB : SemTyAt S j (.el ((t1.dsubst (DSub.lift ρ)).dsubst1 (r'.subst ρ)))
        (.el (b1.dsubst ρ)) (RB.res ρ) := by
      obtain ⟨R', hR'⟩ := hbd ρ hη1
      rw [Tm.dsubst1_dsubst, hrr] at hR'
      have hEq := semTyAt_unique_right hR' (semTyAt_dsubst ρ (semTyAt_refl_left hB))
      rwa [hEq] at hR'
    have hIdEq := idEquiv_ok hEqB (ihBelow hj hEqB)
    exact (perValid_equiv (hBv.res_valid ρ) (hBv.res_valid ρ)).trans hU hIdEq

/-- `U j` (`j < l`) is `KanTy` (Angiuli et al. §2.12), parameterized by outer strong IH `ihBelow`. -/
theorem kanTy_u {S : Sig} {l j d : Nat} (hj : j < l) {T1 T2 : Ty d 0}
    (hSteps : ∀ {k : Nat} (ψ : DSub k d),
      (∃ j1 : Lvl, j1.eval0 = j ∧ TySteps S (T1.dsubst ψ) (.u j1)) ∧
      (∃ j2 : Lvl, j2.eval0 = j ∧ TySteps S (T2.dsubst ψ) (.u j2)))
    (ihBelow : ∀ {j' : Nat}, j' < l → ∀ {d' : Nat} {A1 A2 : Ty d' 0} {R : CubPer d'},
      SemTyAt S j' A1 A2 R → KanTy S j' A1 A2 R) :
    KanTy S l T1 T2 (UnivPer S j) := by
  intro k σ A1 A2 hA1 hA2 r r' φ1 φ2 t1 t2 b1 b2 hφ ht hb hbd
  have hUv : PerValid S (UnivPer S j (d := k + 1)) := perValid_univ
  rw [univPer_res] at hA1 hA2
  refine com_from_reduct (RA := UnivPer S j (d := k + 1)) hUv hφ
    (fun τ hτ => ht τ hτ) hb (fun τ hτ => hbd τ hτ) fun _ _ => ?_
  let w1 := comUReduct r r' φ1 t1 b1
  let w2 := comUReduct r r' φ2 t2 b2
  have hw12 : (UnivPer S j).rel (DSub.single r') w1 w2 :=
    comUReduct_ok hj ihBelow hφ ht hb hbd
  -- Derive `hbd2 : (t2.dsubst1 r)[τ] ~ b2[τ]` from `hbd`, `ht`, `hb`
  have hbd2 : ∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 →
      (UnivPer S j).rel (DSub.comp τ (DSub.single r)) ((t2.dsubst1 r).dsubst τ) (b2.dsubst τ) := fun τ hτ => by
    obtain ⟨R_l, hL⟩ := ht τ hτ
    have hDr : SemTyAt S j (.el ((t1.dsubst1 r).dsubst τ)) (.el ((t2.dsubst1 r).dsubst τ))
        (R_l.res (DSub.single (r.subst τ))) := by
      have h0 := semTyAt_dsubst (DSub.single (r.subst τ)) hL
      rw [Ty.dsubst, Ty.dsubst, ← Tm.dsubst1, ← Tm.dsubst1, ← Tm.dsubst1_dsubst, ← Tm.dsubst1_dsubst] at h0
      exact h0
    have h12 : (UnivPer S j).rel (DSub.comp τ (DSub.single r))
        ((t1.dsubst1 r).dsubst τ) ((t2.dsubst1 r).dsubst τ) := ⟨_, hDr⟩
    have hbτ : (UnivPer S j).rel (DSub.comp τ (DSub.single r)) (b1.dsubst τ) (b2.dsubst τ) :=
      hUv.res τ hb
    exact hUv.trans (hUv.sym h12) (hUv.trans (hbd τ hτ) hbτ)
  refine ⟨w1, w2, hw12, ?_, ?_, ?_⟩
  · -- Face `r[τ] = r'[τ]`: `b1[τ] ~ w1[τ]` and `b2[τ] ~ w2[τ]`
    intro m τ hrr
    have hUvm : PerValid S (UnivPer S j (d := m)) := perValid_univ
    have hFace : ∀ (φ : Cof k) (t : Tm (k + 1) 0) (b : Tm k 0),
        (UnivPer S j).rel DSub.id (b.dsubst τ) (b.dsubst τ) →
        (∀ {p : Nat} (ν : DSub p m), CofSat ν (φ.dsubst τ) →
          (UnivPer S j).rel DSub.id (((t.dsubst1 r').dsubst τ).dsubst ν) ((b.dsubst τ).dsubst ν)) →
        (UnivPer S j).rel (DSub.comp τ (DSub.single r')) (b.dsubst τ) ((comUReduct r r' φ t b).dsubst τ) := by
      intro φ t b hbτ hov
      rw [comUReduct_dsubst]
      have hrrId : CofSat DSub.id (.ceq (r.subst τ) (r'.subst τ)) := by
        simp only [CofSat, Dim.subst_id]; exact hrr
      have hCov : CofSat DSub.id (.cor (φ.dsubst τ) (.ceq (r.subst τ) (r'.subst τ))) :=
        Or.inr hrrId
      have hSp : (UnivPer S j).rel DSub.id
          (.split (φ.dsubst τ) ((t.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ)) (.ceq (r.subst τ) (r'.subst τ)) (b.dsubst τ))
          (b.dsubst τ) := by
        refine split_r_eq hUvm hrrId hbτ fun ν hν => ?_
        obtain ⟨R, hR⟩ := hov ν hν
        exact ⟨R, by simpa only [Tm.dsubst1_dsubst] using hR⟩
      exact hUvm.sym (hUvm.trans (cGlue_face_ok hCov (hUvm.refl_left hSp)) hSp)
    obtain ⟨RB, hB⟩ := hb
    refine ⟨hFace φ1 t1 b1 ⟨RB.res τ, semTyAt_dsubst τ (semTyAt_refl_left hB)⟩ (fun ν hν => ?_),
            hFace φ2 t2 b2 ⟨RB.res τ, semTyAt_dsubst τ (semTyAt_refl_right hB)⟩ (fun ν hν => ?_)⟩
    · rw [cofSat_dsubst] at hν
      have hrrν : r.subst (DSub.comp ν τ) = r'.subst (DSub.comp ν τ) := by
        rw [← Dim.subst_comp, ← Dim.subst_comp, hrr]
      have heq : (t1.dsubst1 r).dsubst (DSub.comp ν τ) = (t1.dsubst1 r').dsubst (DSub.comp ν τ) := by
        rw [Tm.dsubst1_dsubst, Tm.dsubst1_dsubst, hrrν]
      obtain ⟨R, hR⟩ := hbd (DSub.comp ν τ) hν
      rw [heq] at hR
      exact ⟨R, by simpa only [Tm.dsubst_comp, DSub.comp_assoc] using hR⟩
    · rw [cofSat_dsubst] at hν
      have hν1 := (hφ _).mpr hν
      have hrrν : r.subst (DSub.comp ν τ) = r'.subst (DSub.comp ν τ) := by
        rw [← Dim.subst_comp, ← Dim.subst_comp, hrr]
      have heq : (t2.dsubst1 r).dsubst (DSub.comp ν τ) = (t2.dsubst1 r').dsubst (DSub.comp ν τ) := by
        rw [Tm.dsubst1_dsubst, Tm.dsubst1_dsubst, hrrν]
      obtain ⟨R, hR⟩ := hbd2 (DSub.comp ν τ) hν1
      rw [heq] at hR
      exact ⟨R, by simpa only [Tm.dsubst_comp, DSub.comp_assoc] using hR⟩
  · -- Face `CofSat τ φ1`: `(t1[r'])[τ] ~ w1[τ]` and `(t2[r'])[τ] ~ w2[τ]`
    intro m τ hτ
    have hUvm : PerValid S (UnivPer S j (d := m)) := perValid_univ
    obtain ⟨R_l, hL⟩ := ht τ hτ
    have hDr' : SemTyAt S j (.el ((t1.dsubst1 r').dsubst τ)) (.el ((t2.dsubst1 r').dsubst τ))
        (R_l.res (DSub.single (r'.subst τ))) := by
      have h0 := semTyAt_dsubst (DSub.single (r'.subst τ)) hL
      rw [Ty.dsubst, Ty.dsubst, ← Tm.dsubst1, ← Tm.dsubst1, ← Tm.dsubst1_dsubst, ← Tm.dsubst1_dsubst] at h0
      exact h0
    have hFace : ∀ (φ : Cof k) (t : Tm (k + 1) 0) (b : Tm k 0),
        CofSat τ φ →
        (UnivPer S j).rel DSub.id ((t.dsubst1 r').dsubst τ) ((t.dsubst1 r').dsubst τ) →
        (UnivPer S j).rel (DSub.comp τ (DSub.single r')) ((t.dsubst1 r').dsubst τ) ((comUReduct r r' φ t b).dsubst τ) := by
      intro φ t b hφτ htτ
      rw [comUReduct_dsubst]
      have hφId : CofSat DSub.id (φ.dsubst τ) :=
        (cofSat_dsubst DSub.id τ φ).mpr (by simpa only [DSub.id_comp] using hφτ)
      have hCov : CofSat DSub.id (.cor (φ.dsubst τ) (.ceq (r.subst τ) (r'.subst τ))) :=
        Or.inl hφId
      have hSp : (UnivPer S j).rel DSub.id
          (.split (φ.dsubst τ) ((t.dsubst (DSub.lift τ)).dsubst1 (r'.subst τ)) (.ceq (r.subst τ) (r'.subst τ)) (b.dsubst τ))
          ((t.dsubst1 r').dsubst τ) := by
        rw [← Tm.dsubst1_dsubst]
        exact split_l_eq hUvm hφId htτ
      exact hUvm.sym (hUvm.trans (cGlue_face_ok hCov (hUvm.refl_left hSp)) hSp)
    exact ⟨hFace φ1 t1 b1 hτ ⟨_, semTyAt_refl_left hDr'⟩,
           hFace φ2 t2 b2 ((hφ τ).mp hτ) ⟨_, semTyAt_refl_right hDr'⟩⟩
  · -- Open face (`r[τ] ≠ r'[τ]` and `¬ CofSat τ φ1`): step via `Step.com_u`!
    intro m τ hrrτ hφτ
    have hφτ2 : ¬ CofSat τ φ2 := fun h => hφτ ((hφ τ).mpr h)
    have hf1 := (cofEvalId_dsubst_false_iff τ φ1).mpr hφτ
    have hf2 := (cofEvalId_dsubst_false_iff τ φ2).mpr hφτ2
    obtain ⟨_, _, hT1⟩ := (hSteps σ).1
    obtain ⟨_, _, hT2⟩ := (hSteps σ).2
    obtain ⟨j1, _, hs1⟩ := semTyAt_head_u hA1 hT1 (DSub.lift τ)
    obtain ⟨j2, _, hs2⟩ := semTyAt_head_u hA2 hT2 (DSub.lift τ)
    refine ⟨w1.dsubst τ, w2.dsubst τ, ?_, ?_,
      hUv.refl_left (hUv.res τ hw12), hUv.refl_right (hUv.res τ hw12)⟩
    · rw [comUReduct_dsubst]
      exact (steps_com_ty hrrτ hf1 hs1).trans (Steps.single (.com_u j1 _ _ _ _ _ hrrτ hf1))
    · rw [comUReduct_dsubst]
      exact (steps_com_ty hrrτ hf2 hs2).trans (Steps.single (.com_u j2 _ _ _ _ _ hrrτ hf2))

/-! ## 7. Main Theorem (`semTyAt_kanTy`) and Corollaries for `Interp.lean` -/

/-- Every semantic type at any finite universe level `l : Nat` supports dependent Kan
    composition (`KanTy`). Proved by outer strong induction on `l` and inner structural
    induction (`SemTyStep.ind`) over all 10 canonical type formers of `F3`. -/
theorem semTyAt_kanTy {S : Sig} :
    ∀ (l : Nat) {d : Nat} {T1 T2 : Ty d 0} {R : CubPer d},
      SemTyAt S l T1 T2 R → KanTy S l T1 T2 R := by
  intro l
  refine Nat.strongRecOn (motive := fun l =>
    ∀ {d : Nat} {T1 T2 : Ty d 0} {R : CubPer d}, SemTyAt S l T1 T2 R → KanTy S l T1 T2 R) l
    fun l ihBelow => ?_
  intro d T1 T2 R h
  have hBelow' : ∀ {j : Nat}, j < l → ∀ {d' : Nat} {A1 A2 : Ty d' 0} {R' : CubPer d'},
      SemTyAt S j A1 A2 R' → KanTy S j A1 A2 R' :=
    fun {_} hj {_ _ _ _} => ihBelow _ hj
  exact fun {_} => SemTyStep.ind (S := S) (l := l) (Below := SemTyBelow S l)
    (P := fun {d} T1 T2 R => KanTy S l T1 T2 R)
    (fun _ => kanTy_empty)
    (fun hs => kanTy_unit hs)
    (fun hs => kanTy_bool hs)
    (fun hs => kanTy_nat hs)
    (fun j hj hs => by
      rw [univPerBelow_eq_univPer hj]
      exact kanTy_u hj hs hBelow')
    (fun _ _ hA0 ihA0 hB0 ihB0 hBr =>
      kanTy_sum hA0 ihA0 hB0 ihB0 fun ψ => by
        obtain ⟨X1, Y1, X2, Y2, hs1, hs2, hX1, _, hY1, _, hX2, _, hY2, _⟩ := hBr ψ
        exact ⟨X1, Y1, X2, Y2, hs1, hs2, hX1, hY1, hX2, hY2⟩)
    (fun _ _ hA0 ihA0 hB0 hBr =>
      kanTy_pi hA0 (fun {_} ψ {_ _} ha => (hB0 ψ ha).1) ihA0 (fun {_} ψ {_ _} ha => (hB0 ψ ha).2) fun ψ => by
        obtain ⟨X1, X2, Y1, Y2, hs1, hs2, hX1, _, hX2, _, hY1, hY2⟩ := hBr ψ
        exact ⟨X1, X2, Y1, Y2, hs1, hs2, hX1, hX2,
          fun {_} τ {_} ha => (hY1 τ ha).1, fun {_} τ {_} ha => (hY2 τ ha).1⟩)
    (fun _ _ hA0 ihA0 hB0 hBr =>
      kanTy_sigma hA0 (fun {_} ψ {_ _} ha => (hB0 ψ ha).1) ihA0 (fun {_} ψ {_ _} ha => (hB0 ψ ha).2) fun ψ => by
        obtain ⟨X1, X2, Y1, Y2, hs1, hs2, hX1, _, hX2, _, hY1, hY2⟩ := hBr ψ
        exact ⟨X1, X2, Y1, Y2, hs1, hs2, hX1, hX2,
          fun {_} τ {_} ha => (hY1 τ ha).1, fun {_} τ {_} ha => (hY2 τ ha).1⟩)
    (fun _ _ hA0 ihA0 _ _ _ _ hBr =>
      kanTy_pathP hA0 ihA0 fun ψ => by
        obtain ⟨X1, X2, u0, u1, v0, v1, hs1, hs2, hX1, _, hX2, _, hu0, hv0, hu1, hv1⟩ := hBr ψ
        exact ⟨X1, X2, u0, u1, v0, v1, hs1, hs2, hX1, hX2, hu0, hv0, hu1, hv1⟩)
    (fun _ _ _ _ _ _ _ hG0 hB0 ihB0 he0 hTface hF1 hF2 hBr =>
      kanTy_glue
        (fun ψ hψ => (hG0 ψ hψ).1) hB0
        (fun ψ hψ => by
          have hEv := perValid_equiv (semTyAt_valid (hG0 ψ hψ).1) ((semTyAt_valid hB0).res_valid ψ)
          exact hEv.refl_right (he0 ψ hψ).1)
        (fun ψ hψ => (hG0 ψ hψ).2) ihB0
        (fun ψ hψ => (hTface ψ hψ).2)
        (fun ψ hψ => (hF1 ψ hψ).1)
        (fun ψ hψ => (hF2 ψ hψ).1)
        (fun ψ hψ => by
          obtain ⟨φ1, G1, e1, B1, φ2, G2, e2, B2, hf1, hf2, hs1, hs2, hφ1, hφ2,
            hG1, hG2, hB1, _, hB2, _, he⟩ := hBr ψ hψ
          exact ⟨φ1, φ2, G1, G2, B1, B2, e1, e2, hf1, hf2, hs1, hs2, hφ1, hφ2,
            fun τ hτ => (hG1 τ hτ).1, fun τ hτ => (hG2 τ hτ).1, hB1, hB2, he⟩))
    (fun _ _ hA0 ihA0 hBr =>
      kanTy_list hA0 ihA0 fun ψ => by
        obtain ⟨X1, X2, hs1, hs2, hX1, _, hX2, _⟩ := hBr ψ
        exact ⟨X1, X2, hs1, hs2, hX1, hX2⟩)
    (fun hs => kanTy_s1 hs)
    (fun _ _ hA0 ihA0 hBr =>
      kanTy_susp hA0 ihA0 fun ψ => by
        obtain ⟨X1, X2, hs1, hs2, hX1, _, hX2, _⟩ := hBr ψ
        exact ⟨X1, X2, hs1, hs2, hX1, hX2⟩)
    (fun _ _ hA0 ihA0 hBr =>
      kanTy_trunc hA0 ihA0 fun ψ => by
        obtain ⟨X1, X2, hs1, hs2, hX1, _, hX2, _⟩ := hBr ψ
        exact ⟨X1, X2, hs1, hs2, hX1, hX2⟩)
    (fun _ _ hA0 ihA0 _ _ _ _ hBr =>
      kanTy_id hA0 ihA0 fun ψ => by
        obtain ⟨X1, X2, u0, u1, v0, v1, hs1, hs2, hX1, _, hX2, _, hu0, hv0, hu1, hv1⟩ := hBr ψ
        exact ⟨X1, X2, u0, u1, v0, v1, hs1, hs2, hX1, hX2, hu0, hv0, hu1, hv1⟩)
    (fun _ _ hA0 ihA0 hR0 hBr =>
      kanTy_quot hA0 ihA0
        (fun {_} ψ {_ _ _ _} ha0 ha1 => (hR0 ψ ha0 ha1).1)
        (fun {_} ψ {_ _ _ _} ha0 ha1 => (hR0 ψ ha0 ha1).2)
        fun ψ => by
          have hAv := semTyAt_valid hA0
          obtain ⟨X1, X2, Y1, Y2, hs1, hs2, hX1, _, hX2, _, hY1, hY2⟩ := hBr ψ
          refine ⟨X1, X2, Y1, Y2, hs1, hs2, hX1, hX2,
            fun {_} τ {_ _ _ _} ha0 ha1 => ?_,
            fun {_} τ {_ _ _ _} ha0 ha1 => ?_⟩
          · have hy1 := (hY1 τ (hAv.refl_left ha0) (hAv.refl_left ha1)).1
            rw [Ty.dsubst_comp, RelPer.res_at] at hy1
            have hr12 := (hR0 (DSub.comp τ ψ) ha0 ha1).1
            have hr22 := (hR0 (DSub.comp τ ψ) (hAv.refl_right ha0) (hAv.refl_right ha1)).1
            have hEqR := semTyAt_unique_right hr12 hr22
            rw [← hEqR] at hr22
            exact semTyAt_trans hy1 (semTyAt_trans hr12 (semTyAt_sym hr22))
          · have hy2 := (hY2 τ (hAv.refl_left ha0) (hAv.refl_left ha1)).1
            rw [Ty.dsubst_comp, RelPer.res_at] at hy2
            have hr11 := (hR0 (DSub.comp τ ψ) (hAv.refl_left ha0) (hAv.refl_left ha1)).1
            have hr12 := (hR0 (DSub.comp τ ψ) ha0 ha1).1
            exact semTyAt_trans hy2 (semTyAt_trans (semTyAt_sym hr11) hr12))
    (fun _ _ hA0 ihA0 hB0 ihB0 hC0 ihC0 _ _ _ _ hBr =>
      kanTy_pushout hA0 ihA0 hB0 ihB0 hC0 ihC0 fun ψ => by
        obtain ⟨A1, A2, B1, B2, C1, C2, f1, g1, f2, g2, hs1, hs2, hA1, _, hA2, _,
          hB1, _, hB2, _, hC1, _, hC2, _, hf1, hf2, hg1, hg2⟩ := hBr ψ
        have hLift : ∀ {X Y : CubPer _} {u v : Tm _ 0} {m : Nat} (τ : DSub m _),
            (ArrowPer (X.res ψ) (Y.res ψ)).rel DSub.id u v →
            ∀ {c1 c2 : Tm m 0}, X.rel (DSub.comp τ ψ) c1 c2 →
            Y.rel (DSub.comp τ ψ) (.app (u.dsubst τ) c1) (.app (v.dsubst τ) c2) := by
          intro _ _ _ _ _ τ h _ _ hc
          have h0 := h τ _ _ (by simpa only [CubPer.res_rel, DSub.comp_id] using hc)
          simpa only [CubPer.res_rel, DSub.comp_id] using h0
        exact ⟨A1, A2, B1, B2, C1, C2, f1, f2, g1, g2, hs1, hs2, hA1, hA2, hB1, hB2, hC1, hC2,
          fun {_} τ _ _ hc => hLift τ hf1 hc, fun {_} τ _ _ hc => hLift τ hf2 hc,
          fun {_} τ _ _ hc => hLift τ hg1 hc, fun {_} τ _ _ hc => hLift τ hg2 hc⟩)
    h

/-- Dependent Kan composition (`com`) soundness at `DSub.id` for any semantic type line. -/
theorem semTyAt_com {S : Sig} {l d : Nat} {A1 A2 : Ty (d + 1) 0} {RA : CubPer (d + 1)}
    (hA : SemTyAt S l A1 A2 RA)
    (r r' : Dim d) (φ1 φ2 : Cof d) (t1 t2 : Tm (d + 1) 0) (b1 b2 : Tm d 0)
    (hφ : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ1 ↔ CofSat τ φ2)
    (ht : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ1 →
      RA.rel (DSub.lift τ) (t1.dsubst (DSub.lift τ)) (t2.dsubst (DSub.lift τ)))
    (hb : RA.rel (DSub.single r) b1 b2)
    (hbd : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ1 →
      RA.rel (DSub.comp τ (DSub.single r)) ((t1.dsubst1 r).dsubst τ) (b1.dsubst τ)) :
    RA.rel (DSub.single r') (.com A1 r r' φ1 t1 b1) (.com A2 r r' φ2 t2 b2) :=
  KanTy.com hA (semTyAt_kanTy l hA) r r' φ1 φ2 t1 t2 b1 b2 hφ ht hb hbd

private theorem not_tyStep_discrete {S : Sig} {d : Nat} {A : Ty d 0}
    (hd : A.isDiscreteHead = true) (W : Ty d 0) : ¬ TyStep S A W := by
  cases A with
  | leaf k =>
    cases k with
    | empty => exact not_tyStep_empty W
    | bool => exact not_tyStep_bool W
    | nat => exact not_tyStep_nat W
    | s1 => exact not_tyStep_s1 W
    | _ => simp [Ty.isDiscreteHead] at hd
  | unOp op _ =>
    cases op with
    | list => exact not_tyStep_list W
    | _ => simp [Ty.isDiscreteHead] at hd
  | sum _ _ => exact not_tyStep_sum W
  | _ => simp [Ty.isDiscreteHead] at hd

private theorem semTyAt_not_discrete_susp {S : Sig} {l d : Nat} {A X : Ty d 0} {R : CubPer d}
    (h : SemTyAt S l A (.susp X) R) (hd : A.isDiscreteHead = true) : False := by
  obtain ⟨_, hX, _⟩ := semTyAt_susp_inj (semTyAt_refl_right h)
  obtain ⟨_, hAs, _⟩ := semTyAt_head_susp h .refl hX
  have hEq := tySteps_nf_eq hAs (not_tyStep_discrete hd)
  subst hEq; simp [Ty.isDiscreteHead] at hd

private theorem semTyAt_not_discrete_trunc {S : Sig} {l d : Nat} {A X : Ty d 0} {R : CubPer d}
    (h : SemTyAt S l A (.trunc X) R) (hd : A.isDiscreteHead = true) : False := by
  obtain ⟨_, hX, _⟩ := semTyAt_trunc_inj (semTyAt_refl_right h)
  obtain ⟨_, hAs, _⟩ := semTyAt_head_trunc h .refl hX
  have hEq := tySteps_nf_eq hAs (not_tyStep_discrete hd)
  subst hEq; simp [Ty.isDiscreteHead] at hd

private theorem semTyAt_not_susp_trunc {S : Sig} {l d : Nat} {X Y : Ty d 0} {R : CubPer d}
    (h : SemTyAt S l (.susp X) (.trunc Y) R) : False := by
  obtain ⟨_, hY, _⟩ := semTyAt_trunc_inj (semTyAt_refl_right h)
  obtain ⟨_, hAs, _⟩ := semTyAt_head_trunc h .refl hY
  cases tySteps_nf_eq hAs not_tyStep_susp

private theorem semTyAt_not_discrete_id {S : Sig} {l d : Nat} {A X : Ty d 0} {x0 x1 : Tm d 0} {R : CubPer d}
    (h : SemTyAt S l A (.id X x0 x1) R) (hd : A.isDiscreteHead = true) : False := by
  obtain ⟨_, hX, _, _, _⟩ := semTyAt_id_inj (semTyAt_refl_right h)
  obtain ⟨_, _, _, hAs, _, _, _⟩ := semTyAt_head_id h .refl hX
  have hEq := tySteps_nf_eq hAs (not_tyStep_discrete hd)
  subst hEq; simp [Ty.isDiscreteHead] at hd

private theorem semTyAt_not_susp_id {S : Sig} {l d : Nat} {X Y : Ty d 0} {y0 y1 : Tm d 0} {R : CubPer d}
    (h : SemTyAt S l (.susp X) (.id Y y0 y1) R) : False := by
  obtain ⟨_, hY, _, _, _⟩ := semTyAt_id_inj (semTyAt_refl_right h)
  obtain ⟨_, _, _, hAs, _, _, _⟩ := semTyAt_head_id h .refl hY
  cases tySteps_nf_eq hAs not_tyStep_susp

private theorem semTyAt_not_trunc_id {S : Sig} {l d : Nat} {X Y : Ty d 0} {y0 y1 : Tm d 0} {R : CubPer d}
    (h : SemTyAt S l (.trunc X) (.id Y y0 y1) R) : False := by
  obtain ⟨_, hY, _, _, _⟩ := semTyAt_id_inj (semTyAt_refl_right h)
  obtain ⟨_, _, _, hAs, _, _, _⟩ := semTyAt_head_id h .refl hY
  cases tySteps_nf_eq hAs not_tyStep_trunc

private theorem semTyAt_not_discrete_quot {S : Sig} {l d : Nat} {A X : Ty d 0} {Y : Ty d 2} {R : CubPer d}
    (h : SemTyAt S l A (.quot X Y) R) (hd : A.isDiscreteHead = true) : False := by
  obtain ⟨_, _, hX, hY, _⟩ := semTyAt_quot_inj (semTyAt_refl_right h)
  obtain ⟨_, _, hAs, _, _⟩ := semTyAt_head_quot h .refl hX (fun {_} ψ {_ _} ha0 ha1 => hY ψ ha0 ha1)
  have hEq := tySteps_nf_eq hAs (not_tyStep_discrete hd)
  subst hEq; simp [Ty.isDiscreteHead] at hd

private theorem semTyAt_not_susp_quot {S : Sig} {l d : Nat} {X Y : Ty d 0} {YR : Ty d 2} {R : CubPer d}
    (h : SemTyAt S l (.susp X) (.quot Y YR) R) : False := by
  obtain ⟨_, _, hY, hYR, _⟩ := semTyAt_quot_inj (semTyAt_refl_right h)
  obtain ⟨_, _, hAs, _, _⟩ := semTyAt_head_quot h .refl hY (fun {_} ψ {_ _} ha0 ha1 => hYR ψ ha0 ha1)
  cases tySteps_nf_eq hAs not_tyStep_susp

private theorem semTyAt_not_trunc_quot {S : Sig} {l d : Nat} {X Y : Ty d 0} {YR : Ty d 2} {R : CubPer d}
    (h : SemTyAt S l (.trunc X) (.quot Y YR) R) : False := by
  obtain ⟨_, _, hY, hYR, _⟩ := semTyAt_quot_inj (semTyAt_refl_right h)
  obtain ⟨_, _, hAs, _, _⟩ := semTyAt_head_quot h .refl hY (fun {_} ψ {_ _} ha0 ha1 => hYR ψ ha0 ha1)
  cases tySteps_nf_eq hAs not_tyStep_trunc

private theorem semTyAt_not_id_quot {S : Sig} {l d : Nat} {X Y : Ty d 0} {x0 x1 : Tm d 0}
    {YR : Ty d 2} {R : CubPer d}
    (h : SemTyAt S l (.id X x0 x1) (.quot Y YR) R) : False := by
  obtain ⟨_, _, hY, hYR, _⟩ := semTyAt_quot_inj (semTyAt_refl_right h)
  obtain ⟨_, _, hAs, _, _⟩ := semTyAt_head_quot h .refl hY (fun {_} ψ {_ _} ha0 ha1 => hYR ψ ha0 ha1)
  cases tySteps_nf_eq hAs not_tyStep_id

private theorem semTyAt_not_discrete_pushout {S : Sig} {l d : Nat} {A XA XB XC : Ty d 0}
    {xf xg : Tm d 0} {R : CubPer d}
    (h : SemTyAt S l A (.pushout XA XB XC xf xg) R) (hd : A.isDiscreteHead = true) : False := by
  obtain ⟨_, _, _, hXA, hXB, hXC, _, _, _⟩ := semTyAt_pushout_inj (semTyAt_refl_right h)
  obtain ⟨_, _, _, _, _, hAs, _, _, _, _, _⟩ := semTyAt_head_pushout h .refl hXA hXB hXC
  have hEq := tySteps_nf_eq hAs (not_tyStep_discrete hd)
  subst hEq; simp [Ty.isDiscreteHead] at hd

private theorem semTyAt_not_susp_pushout {S : Sig} {l d : Nat} {X XA XB XC : Ty d 0}
    {xf xg : Tm d 0} {R : CubPer d}
    (h : SemTyAt S l (.susp X) (.pushout XA XB XC xf xg) R) : False := by
  obtain ⟨_, _, _, hXA, hXB, hXC, _, _, _⟩ := semTyAt_pushout_inj (semTyAt_refl_right h)
  obtain ⟨_, _, _, _, _, hAs, _, _, _, _, _⟩ := semTyAt_head_pushout h .refl hXA hXB hXC
  cases tySteps_nf_eq hAs not_tyStep_susp

private theorem semTyAt_not_trunc_pushout {S : Sig} {l d : Nat} {X XA XB XC : Ty d 0}
    {xf xg : Tm d 0} {R : CubPer d}
    (h : SemTyAt S l (.trunc X) (.pushout XA XB XC xf xg) R) : False := by
  obtain ⟨_, _, _, hXA, hXB, hXC, _, _, _⟩ := semTyAt_pushout_inj (semTyAt_refl_right h)
  obtain ⟨_, _, _, _, _, hAs, _, _, _, _, _⟩ := semTyAt_head_pushout h .refl hXA hXB hXC
  cases tySteps_nf_eq hAs not_tyStep_trunc

private theorem semTyAt_not_id_pushout {S : Sig} {l d : Nat} {X XA XB XC : Ty d 0}
    {x0 x1 xf xg : Tm d 0} {R : CubPer d}
    (h : SemTyAt S l (.id X x0 x1) (.pushout XA XB XC xf xg) R) : False := by
  obtain ⟨_, _, _, hXA, hXB, hXC, _, _, _⟩ := semTyAt_pushout_inj (semTyAt_refl_right h)
  obtain ⟨_, _, _, _, _, hAs, _, _, _, _, _⟩ := semTyAt_head_pushout h .refl hXA hXB hXC
  cases tySteps_nf_eq hAs not_tyStep_id

private theorem semTyAt_not_quot_pushout {S : Sig} {l d : Nat} {X XA XB XC : Ty d 0}
    {XR : Ty d 2} {xf xg : Tm d 0} {R : CubPer d}
    (h : SemTyAt S l (.quot X XR) (.pushout XA XB XC xf xg) R) : False := by
  obtain ⟨_, _, _, hXA, hXB, hXC, _, _, _⟩ := semTyAt_pushout_inj (semTyAt_refl_right h)
  obtain ⟨_, _, _, _, _, hAs, _, _, _, _, _⟩ := semTyAt_head_pushout h .refl hXA hXB hXC
  cases tySteps_nf_eq hAs not_tyStep_quot

theorem hasFhcom_cases {d n : Nat} {A : Ty d n} (h : A.hasFhcom = true) :
    A.isDiscreteHead = true ∨ (∃ X, A = .susp X) ∨ (∃ X, A = .trunc X) ∨
    (∃ X a0 a1, A = .id X a0 a1) ∨ (∃ X R, A = .quot X R) ∨
    (∃ X Y Z f g, A = .pushout X Y Z f g) := by
  cases A with
  | leaf k =>
    cases k with
    | empty | bool | nat | s1 => exact Or.inl rfl
    | _ => simp [Ty.hasFhcom] at h
  | unOp op X =>
    cases op with
    | list => exact Or.inl rfl
    | susp => exact Or.inr (Or.inl ⟨X, rfl⟩)
    | trunc => exact Or.inr (Or.inr (Or.inl ⟨X, rfl⟩))
  | sum _ _ => exact Or.inl rfl
  | id X a0 a1 => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨X, a0, a1, rfl⟩)))
  | quot X R => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨X, R, rfl⟩))))
  | pushout X Y Z f g => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨X, Y, Z, f, g, rfl⟩))))
  | _ => simp [Ty.hasFhcom] at h

/-- Homogeneous composition (`fhcom`) soundness at `DSub.id` for any semantic type with `hasFhcom = true`. -/
theorem semTyAt_fhcom {S : Sig} {l d : Nat} {A1 A2 : Ty d 0} {RA : CubPer d}
    (hA : SemTyAt S l A1 A2 RA)
    (h1 : A1.hasFhcom = true) (h2 : A2.hasFhcom = true)
    (r r' : Dim d) (φ1 φ2 : Cof d) (t1 t2 : Tm (d + 1) 0) (b1 b2 : Tm d 0)
    (hφ : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ1 ↔ CofSat τ φ2)
    (ht : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ1 →
      RA.rel (DSub.comp DSub.shift τ) (t1.dsubst (DSub.lift τ)) (t2.dsubst (DSub.lift τ)))
    (hb : RA.rel DSub.id b1 b2)
    (hbd : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ1 →
      RA.rel τ ((t1.dsubst1 r).dsubst τ) (b1.dsubst τ)) :
    RA.rel DSub.id (.fhcom A1 r r' φ1 t1 b1) (.fhcom A2 r r' φ2 t2 b2) := by
  rcases hasFhcom_cases h1 with hd1 | ⟨X1, rfl⟩ | ⟨X1, rfl⟩ | ⟨X1, x01, x11, rfl⟩ | ⟨X1, R1, rfl⟩ | ⟨XA1, XB1, XC1, xf1, xg1, rfl⟩
  · have hd2 : A2.isDiscreteHead = true := by
      rcases hasFhcom_cases h2 with hd2 | ⟨X2, rfl⟩ | ⟨X2, rfl⟩ | ⟨X2, x02, x12, rfl⟩ | ⟨X2, R2, rfl⟩ | ⟨XA2, XB2, XC2, xf2, xg2, rfl⟩
      · exact hd2
      · exact False.elim (semTyAt_not_discrete_susp hA hd1)
      · exact False.elim (semTyAt_not_discrete_trunc hA hd1)
      · exact False.elim (semTyAt_not_discrete_id hA hd1)
      · exact False.elim (semTyAt_not_discrete_quot hA hd1)
      · exact False.elim (semTyAt_not_discrete_pushout hA hd1)
    have hHcom := KanTy.hcom (semTyAt_kanTy l hA) (semTyAt_refl_left hA) (semTyAt_refl_right hA)
      r r' φ1 φ2 t1 t2 b1 b2 hφ ht hb hbd
    refine (semTyAt_valid hA).coh_exp_step_both (ψ := DSub.id) hHcom
      (fun τ => by
        simp only [Tm.dsubst, Tm.hcom]
        rw [← Ty.dshift_dsubst]
        exact Steps.single (.fhcom_to_com _ _ _ _ _ _ (by simpa only [Ty.isDiscreteHead_dsubst] using hd1)))
      (fun τ => by
        simp only [Tm.dsubst, Tm.hcom]
        rw [← Ty.dshift_dsubst]
        exact Steps.single (.fhcom_to_com _ _ _ _ _ _ (by simpa only [Ty.isDiscreteHead_dsubst] using hd2)))
  · rcases hasFhcom_cases h2 with hd2 | ⟨X2, rfl⟩ | ⟨X2, rfl⟩ | ⟨X2, x02, x12, rfl⟩ | ⟨X2, R2, rfl⟩ | ⟨XA2, XB2, XC2, xf2, xg2, rfl⟩
    · exact False.elim (semTyAt_not_discrete_susp (semTyAt_sym hA) hd2)
    · obtain ⟨RX, hX, rfl⟩ := semTyAt_susp_inj hA
      have hXv := semTyAt_valid hX
      refine fhcom_susp_ok hXv hφ ?_ hb ?_
      · intro m τ s hτ
        have h0 := (ht τ hτ).res hXv (DSub.single s)
        have hEq1 : DSub.comp (DSub.single s) (DSub.lift τ) = dsubExt τ s := by
          rw [← dsubExt_id, dsubExt_comp_lift, DSub.id_comp]
        have hEq2 : DSub.comp (DSub.single s) (DSub.comp DSub.shift τ) = DSub.comp τ DSub.id := by
          rw [dsub_single_comp_shift_comp, DSub.comp_id]
        rw [Tm.dsubst_comp, Tm.dsubst_comp, hEq1, hEq2] at h0
        exact h0
      · intro m τ hτ
        rw [DSub.comp_id]; exact hbd τ hτ
    · exact False.elim (semTyAt_not_susp_trunc hA)
    · exact False.elim (semTyAt_not_susp_id hA)
    · exact False.elim (semTyAt_not_susp_quot hA)
    · exact False.elim (semTyAt_not_susp_pushout hA)
  · rcases hasFhcom_cases h2 with hd2 | ⟨X2, rfl⟩ | ⟨X2, rfl⟩ | ⟨X2, x02, x12, rfl⟩ | ⟨X2, R2, rfl⟩ | ⟨XA2, XB2, XC2, xf2, xg2, rfl⟩
    · exact False.elim (semTyAt_not_discrete_trunc (semTyAt_sym hA) hd2)
    · exact False.elim (semTyAt_not_susp_trunc (semTyAt_sym hA))
    · obtain ⟨RX, hX, rfl⟩ := semTyAt_trunc_inj hA
      have hXv := semTyAt_valid hX
      refine fhcom_trunc_ok hXv hφ ?_ hb ?_
      · intro m τ s hτ
        have h0 := (ht τ hτ).res hXv (DSub.single s)
        have hEq1 : DSub.comp (DSub.single s) (DSub.lift τ) = dsubExt τ s := by
          rw [← dsubExt_id, dsubExt_comp_lift, DSub.id_comp]
        have hEq2 : DSub.comp (DSub.single s) (DSub.comp DSub.shift τ) = DSub.comp τ DSub.id := by
          rw [dsub_single_comp_shift_comp, DSub.comp_id]
        rw [Tm.dsubst_comp, Tm.dsubst_comp, hEq1, hEq2] at h0
        exact h0
      · intro m τ hτ
        rw [DSub.comp_id]; exact hbd τ hτ
    · exact False.elim (semTyAt_not_trunc_id hA)
    · exact False.elim (semTyAt_not_trunc_quot hA)
    · exact False.elim (semTyAt_not_trunc_pushout hA)
  · rcases hasFhcom_cases h2 with hd2 | ⟨X2, rfl⟩ | ⟨X2, rfl⟩ | ⟨X2, x02, x12, rfl⟩ | ⟨X2, R2, rfl⟩ | ⟨XA2, XB2, XC2, xf2, xg2, rfl⟩
    · exact False.elim (semTyAt_not_discrete_id (semTyAt_sym hA) hd2)
    · exact False.elim (semTyAt_not_susp_id (semTyAt_sym hA))
    · exact False.elim (semTyAt_not_trunc_id (semTyAt_sym hA))
    · obtain ⟨RX, hX, _, hx1, rfl⟩ := semTyAt_id_inj hA
      have hXv := semTyAt_valid hX
      refine fhcom_id_ok hXv
        (by rw [Tm.dsubst_id]; exact hXv.refl_left hx1)
        (by rw [Tm.dsubst_id]; exact hXv.sym hx1)
        hφ ?_ hb ?_
      · intro m τ s hτ
        have h0 := (ht τ hτ).res hXv (DSub.single s)
        have hEq1 : DSub.comp (DSub.single s) (DSub.lift τ) = dsubExt τ s := by
          rw [← dsubExt_id, dsubExt_comp_lift, DSub.id_comp]
        have hEq2 : DSub.comp (DSub.single s) (DSub.comp DSub.shift τ) = DSub.comp τ DSub.id := by
          rw [dsub_single_comp_shift_comp, DSub.comp_id]
        rw [Tm.dsubst_comp, Tm.dsubst_comp, hEq1, hEq2] at h0
        exact h0
      · intro m τ hτ
        rw [DSub.comp_id]; exact hbd τ hτ
    · exact False.elim (semTyAt_not_id_quot hA)
    · exact False.elim (semTyAt_not_id_pushout hA)
  · rcases hasFhcom_cases h2 with hd2 | ⟨X2, rfl⟩ | ⟨X2, rfl⟩ | ⟨X2, x02, x12, rfl⟩ | ⟨X2, R2, rfl⟩ | ⟨XA2, XB2, XC2, xf2, xg2, rfl⟩
    · exact False.elim (semTyAt_not_discrete_quot (semTyAt_sym hA) hd2)
    · exact False.elim (semTyAt_not_susp_quot (semTyAt_sym hA))
    · exact False.elim (semTyAt_not_trunc_quot (semTyAt_sym hA))
    · exact False.elim (semTyAt_not_id_quot (semTyAt_sym hA))
    · obtain ⟨RX, RR, hX, hR, rfl⟩ := semTyAt_quot_inj hA
      have hXv := semTyAt_valid hX
      have hRv : ∀ {m : Nat} {ψ : DSub m d} {a0 a1 : Tm m 0},
          RX.rel ψ a0 a0 → RX.rel ψ a1 a1 → PerValid S (RR.at ψ a0 a1) :=
        fun ha0 ha1 => semTyAt_valid (hR _ ha0 ha1)
      refine fhcom_quot_ok hXv hRv hφ ?_ hb ?_
      · intro m τ s hτ
        have h0 := (ht τ hτ).res hXv hRv (DSub.single s)
        have hEq1 : DSub.comp (DSub.single s) (DSub.lift τ) = dsubExt τ s := by
          rw [← dsubExt_id, dsubExt_comp_lift, DSub.id_comp]
        have hEq2 : DSub.comp (DSub.single s) (DSub.comp DSub.shift τ) = DSub.comp τ DSub.id := by
          rw [dsub_single_comp_shift_comp, DSub.comp_id]
        rw [Tm.dsubst_comp, Tm.dsubst_comp, hEq1, hEq2] at h0
        exact h0
      · intro m τ hτ
        rw [DSub.comp_id]; exact hbd τ hτ
    · exact False.elim (semTyAt_not_quot_pushout hA)
  · rcases hasFhcom_cases h2 with hd2 | ⟨X2, rfl⟩ | ⟨X2, rfl⟩ | ⟨X2, x02, x12, rfl⟩ | ⟨X2, R2, rfl⟩ | ⟨XA2, XB2, XC2, xf2, xg2, rfl⟩
    · exact False.elim (semTyAt_not_discrete_pushout (semTyAt_sym hA) hd2)
    · exact False.elim (semTyAt_not_susp_pushout (semTyAt_sym hA))
    · exact False.elim (semTyAt_not_trunc_pushout (semTyAt_sym hA))
    · exact False.elim (semTyAt_not_id_pushout (semTyAt_sym hA))
    · exact False.elim (semTyAt_not_quot_pushout (semTyAt_sym hA))
    · obtain ⟨RXA, RXB, RXC, hXA, hXB, hXC, _, _, rfl⟩ := semTyAt_pushout_inj hA
      have hAv := semTyAt_valid hXA
      have hBv := semTyAt_valid hXB
      have hCv := semTyAt_valid hXC
      refine fhcom_pushout_ok hAv hBv hCv hφ ?_ hb ?_
      · intro m τ s hτ
        have h0 := (ht τ hτ).res hAv hBv hCv (DSub.single s)
        have hEq1 : DSub.comp (DSub.single s) (DSub.lift τ) = dsubExt τ s := by
          rw [← dsubExt_id, dsubExt_comp_lift, DSub.id_comp]
        have hEq2 : DSub.comp (DSub.single s) (DSub.comp DSub.shift τ) = DSub.comp τ DSub.id := by
          rw [dsub_single_comp_shift_comp, DSub.comp_id]
        rw [Tm.dsubst_comp, Tm.dsubst_comp, hEq1, hEq2] at h0
        exact h0
      · intro m τ hτ
        rw [DSub.comp_id]; exact hbd τ hτ

/-- `com A↑ r r' φ t b ~ fhcom A r r' φ t b` in any discrete-head semantic type `A`. -/
theorem semTyAt_com_fhcom_eq {S : Sig} {l d : Nat} {A : Ty d 0} {RA : CubPer d}
    (hA : SemTyAt S l A A RA) (hd : A.isDiscreteHead = true)
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) 0) (b : Tm d 0)
    (ht : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      RA.rel (DSub.comp DSub.shift τ) (t.dsubst (DSub.lift τ)) (t.dsubst (DSub.lift τ)))
    (hb : RA.rel DSub.id b b)
    (hbd : ∀ {m : Nat} (τ : DSub m d), CofSat τ φ →
      RA.rel τ ((t.dsubst1 r).dsubst τ) (b.dsubst τ)) :
    RA.rel DSub.id (.com A.dshift r r' φ t b) (.fhcom A r r' φ t b) := by
  have hHcom := KanTy.hcom (semTyAt_kanTy l hA) hA hA r r' φ φ t t b b (fun _ => Iff.rfl) ht hb hbd
  refine (semTyAt_valid hA).sym ((semTyAt_valid hA).coh_exp_step_left (ψ := DSub.id) hHcom fun τ => ?_)
  simp only [Tm.dsubst, Tm.hcom]
  rw [← Ty.dshift_dsubst]
  exact Steps.single (.fhcom_to_com _ _ _ _ _ _ (by simpa only [Ty.isDiscreteHead_dsubst] using hd))

/-- `idEquiv A` soundness for any semantic type `A1 ~ A2`. -/
theorem semTyAt_idEquiv {S : Sig} {l d : Nat} {A1 A2 : Ty d 0} {RA : CubPer d}
    (hA : SemTyAt S l A1 A2 RA) :
    (EquivPer RA RA).rel DSub.id (idEquiv A1) (idEquiv A2) :=
  idEquiv_ok hA (semTyAt_kanTy l hA)

end Feijoa.Model
