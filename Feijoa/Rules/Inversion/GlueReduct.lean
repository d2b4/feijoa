module

public import Feijoa.Rules.Inversion.KanReduct

@[expose] public section

namespace Feijoa.Rules

open Feijoa.Syntax

/-! ### `comGlueReduct` (§2.11) and `comUReduct` (§2.12) Typing -/

private theorem glueToFiber_hasType {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {α : Cof d} {T B : Ty d n} {f g : Tm d n}
    (hT : TyWf S (α :: Φ) Γ T) (hB : TyWf S Φ Γ B)
    (hf : HasType S (α :: Φ) Γ f (equivTy T B)) (hg : HasType S Φ Γ g (.glue α T f B)) :
    HasType S (α :: Φ) Γ (glueToFiber α f B g) (hfiber T B (.fst f) (.unglue α f B g)) := by
  have hΦα : CofEntails (α :: Φ) α := .head Φ α
  have hT' := hT.faceCons α
  have hB' := hB.faceCons α
  have hf' := hf.faceCons α
  have hg' := hg.faceCons α
  have hGlueFace : TyEq S (α :: Φ) Γ (.glue α T f B) T := .glue_face hΦα hT' hB' hf'
  have hgT : HasType S (α :: Φ) Γ g T := .conv hg' hGlueFace
  have hung : HasType S (α :: Φ) Γ (.unglue α f B g) B := .unglue hT' hB' hf' hg'
  have hungFace : TmEq S (α :: Φ) Γ (.unglue α f B g) (.app (.fst f) g) B :=
    .unglue_face hΦα hT' hB' hf' hg'
  have hPath : HasType S (α :: Φ) Γ (.plam (Tm.unglue α f B g).dshift)
      (.pathP B.dshift (.app (.fst f) g) (.unglue α f B g)) :=
    .plam hB'.dshift hung.dshift
      (by rw [Tm.dsubst1_dshift, Ty.dsubst1_dshift]; exact hungFace)
      (by rw [Tm.dsubst1_dshift, Ty.dsubst1_dshift]; exact .refl hung)
  have hFib : TyWf S (α :: Φ) Γ (hfiber T B (.fst f) (.unglue α f B g)) :=
    hfiber_tyWf hT hB' (.fst hf) hung
  exact .pair hT hFib.inv_sigma.2 hgT (by rw [hfiber_cod_tsubst1]; exact hPath)

private theorem contrExtend_hasType_and_face {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A : Ty d n} {c x : Tm d n} {β : Cof d}
    (hA : TyWf S Φ Γ A) (hc : HasType S Φ Γ c (isContr A)) (hx : HasType S (β :: Φ) Γ x A) :
    HasType S Φ Γ (contrExtend A c β x) A ∧
    TmEq S (β :: Φ) Γ (contrExtend A c β x) x A := by
  have hApp : HasType S (β :: Φ) Γ (.app (.snd c) x) (.pathP A.dshift (.fst c) x) :=
    isContr_app_snd (hc.faceCons β) hx
  have hTube : HasType S (β.dshift :: Φ.dshift) Γ.dshift
      (.papp (.app (Tm.snd c).dshift x.dshift) (.var 0)) A.dshift := by
    have h := HasType.papp hApp.dshift (.var 0)
    rw [ty_dshift_lift_dsubst1_var0] at h; exact h
  have hCap : TmEq S (β :: Φ) Γ
      ((Tm.papp (.app (Tm.snd c).dshift x.dshift) (.var 0)).dsubst1 .zero)
      (.fst c) (A.dshift.dsubst1 .zero) := by
    have h := TmEq.papp_zero hApp
    have heq : (Tm.papp (.app (Tm.snd c).dshift x.dshift) (.var 0)).dsubst1 .zero =
        .papp (.app (.snd c) x) .zero := by
      change Tm.papp (.app ((Tm.snd c).dshift.dsubst1 .zero) (x.dshift.dsubst1 .zero)) .zero = _
      rw [Tm.dsubst1_dshift, Tm.dsubst1_dshift]
    rw [heq]; exact h
  have hTy : HasType S Φ Γ (contrExtend A c β x) A := by
    have h := HasType.com (r := .zero) (r' := .one) hA.dshift hTube
      (by rw [Ty.dsubst1_dshift]; exact .fst hc) hCap
    rw [Ty.dsubst1_dshift] at h; exact h
  have hFace : TmEq S (β :: Φ) Γ (contrExtend A c β x) x A := by
    have h1 := TmEq.com_face (r' := .one) (.head Φ β)
      (hA.dshift.faceCut (FaceEntails.tail _ _).lift)
      (hTube.faceCut (FaceEntails.tail _ _).lift.cons)
      (by rw [Ty.dsubst1_dshift]; exact (HasType.fst hc).faceCons β)
      (hCap.faceCut (FaceEntails.tail _ _).cons)
    rw [Ty.dsubst1_dshift] at h1
    have heq : (Tm.papp (.app (Tm.snd c).dshift x.dshift) (.var 0)).dsubst1 .one =
        .papp (.app (.snd c) x) .one := by
      change Tm.papp (.app ((Tm.snd c).dshift.dsubst1 .one) (x.dshift.dsubst1 .one)) .one = _
      rw [Tm.dsubst1_dshift, Tm.dsubst1_dshift]
    rw [heq] at h1
    have h2 := TmEq.papp_one hApp
    rw [Ty.dsubst1_dshift] at h2
    exact h1.trans h2
  exact ⟨hTy, hFace⟩

private theorem wglue_hasType {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {α β : Cof d} {T B : Ty d n} {f h b g : Tm d n}
    (hT : TyWf S (α :: Φ) Γ T) (hB : TyWf S Φ Γ B)
    (hf : HasType S (α :: Φ) Γ f (equivTy T B))
    (hb : HasType S Φ Γ b B)
    (hh : HasType S (α :: Φ) Γ h (hfiber T B (.fst f) b))
    (hg : HasType S (β :: Φ) Γ g (.glue α T f B))
    (hh_eq : TmEq S (α :: β :: Φ) Γ h (glueToFiber α f B g) (hfiber T B (.fst f) b))
    (hb_eq : TmEq S (β :: Φ) Γ b (.unglue α f B g) B) :
    HasType S Φ Γ (wglue α T f B h b β g) (.glue α T f B) := by
  have hFstH : HasType S (α :: Φ) Γ (.fst h) T := .fst hh
  have hSndH : HasType S (α :: Φ) Γ (.snd h) (.pathP B.dshift (.app (.fst f) (.fst h)) b) :=
    hfiber_snd hh
  have hung : HasType S (β :: Φ) Γ (.unglue α f B g) B :=
    .unglue (hT.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
      (hB.faceCons β)
      (hf.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
      hg
  have hPappH : HasType S (α.dshift :: Φ.dshift) Γ.dshift (.papp (Tm.snd h).dshift (.var 0)) B.dshift := by
    have hp := HasType.papp hSndH.dshift (.var 0)
    rw [ty_dshift_lift_dsubst1_var0] at hp; exact hp
  -- Overlap on `α.dshift :: β.dshift :: Φ.dshift`: `papp (snd h) i ≡ (unglue α f B g).dshift`
  have hOvBase : TmEq S (α.dshift :: β.dshift :: Φ.dshift) Γ.dshift
      (.papp (Tm.snd h).dshift (.var 0)) (Tm.unglue α f B g).dshift B.dshift := by
    have hFibAB := hfiber_tyWf (hT.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
      (hB.faceCons β |>.faceCons α)
      (.fst (hf.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht)))
      (hb.faceCons β |>.faceCons α)
    have hSndEq : TmEq S (α :: β :: Φ) Γ (.snd h) (.snd (glueToFiber α f B g))
        (.pathP B.dshift (.app (.fst f) (.fst h)) b) := by
      have hs := TmEq.snd_cong hh_eq
      rw [hfiber_cod_tsubst1] at hs; exact hs
    have hSndBeta : TmEq S (α :: β :: Φ) Γ (.snd (glueToFiber α f B g))
        (.plam (Tm.unglue α f B g).dshift)
        (.pathP B.dshift (.app (.fst f) g) (.unglue α f B g)) := by
      have hΦα : CofEntails (α :: β :: Φ) α := .head _ _
      have hT_ab := hT.faceWeaken (Ψ := α :: β :: Φ) fun _ hm => by cases hm with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht)
      have hB_ab := (hB.faceCons β).faceCons α
      have hf_ab := hf.faceWeaken (Ψ := α :: β :: Φ) fun _ hm => by cases hm with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht)
      have hg_ab := hg.faceCons α
      have hT_ab' := hT_ab.faceCons α; have hf_ab' := hf_ab.faceCons α
      have hgT : HasType S (α :: β :: Φ) Γ g T := .conv hg_ab (.glue_face hΦα hT_ab' hB_ab hf_ab')
      have hung_ab : HasType S (α :: β :: Φ) Γ (.unglue α f B g) B := hung.faceCons α
      have hungFace : TmEq S (α :: β :: Φ) Γ (.unglue α f B g) (.app (.fst f) g) B :=
        .unglue_face hΦα hT_ab' hB_ab hf_ab' hg_ab
      have hPath : HasType S (α :: β :: Φ) Γ (.plam (Tm.unglue α f B g).dshift)
          (.pathP B.dshift (.app (.fst f) g) (.unglue α f B g)) :=
        .plam hB_ab.dshift hung_ab.dshift
          (by rw [Tm.dsubst1_dshift, Ty.dsubst1_dshift]; exact hungFace)
          (by rw [Tm.dsubst1_dshift, Ty.dsubst1_dshift]; exact .refl hung_ab)
      have hFibU := hfiber_tyWf hT_ab hB_ab (.fst hf_ab) hung_ab
      have hs := TmEq.sigma_snd_beta hT_ab hFibU.inv_sigma.2 hgT (by rw [hfiber_cod_tsubst1]; exact hPath)
      rw [hfiber_cod_tsubst1] at hs; exact hs
    have hP1 : TmEq S (α.dshift :: β.dshift :: Φ.dshift) Γ.dshift
        (.papp (Tm.snd h).dshift (.var 0)) (.papp (Tm.snd (glueToFiber α f B g)).dshift (.var 0)) B.dshift := by
      have hp := TmEq.papp_cong hSndEq.dshift (.refl (.var 0))
      rw [ty_dshift_lift_dsubst1_var0] at hp; exact hp
    have hP2 : TmEq S (α.dshift :: β.dshift :: Φ.dshift) Γ.dshift
        (.papp (Tm.snd (glueToFiber α f B g)).dshift (.var 0))
        (.papp (Tm.plam (Tm.unglue α f B g).dshift).dshift (.var 0)) B.dshift := by
      have hp := TmEq.papp_cong hSndBeta.dshift (.refl (.var 0))
      rw [ty_dshift_lift_dsubst1_var0] at hp; exact hp
    have hP3 : TmEq S (α.dshift :: β.dshift :: Φ.dshift) Γ.dshift
        (.papp (Tm.plam (Tm.unglue α f B g).dshift).dshift (.var 0))
        (Tm.unglue α f B g).dshift B.dshift := by
      have hΦα : CofEntails (α :: β :: Φ) α := .head _ _
      have hT_ab := hT.faceWeaken (Ψ := α :: β :: Φ) fun _ hm => by cases hm with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht)
      have hB_ab := (hB.faceCons β).faceCons α
      have hf_ab := hf.faceWeaken (Ψ := α :: β :: Φ) fun _ hm => by cases hm with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht)
      have hung_ab : HasType S (α :: β :: Φ) Γ (.unglue α f B g) B := hung.faceCons α
      have hungFace : TmEq S (α :: β :: Φ) Γ (.unglue α f B g) (.app (.fst f) g) B :=
        .unglue_face hΦα (hT_ab.faceCons α) hB_ab (hf_ab.faceCons α) (hg.faceCons α)
      have hp := TmEq.papp_plam (.var 0) hB_ab.dshift.dshift hung_ab.dshift.dshift
        (by rw [Tm.dsubst1_dshift, Ty.dsubst1_dshift]; exact hungFace.dshift)
        (by rw [Tm.dsubst1_dshift, Ty.dsubst1_dshift]; exact .refl hung_ab.dshift)
      have h2 : (Tm.unglue α f B g).dshift.dshift = (Tm.unglue α f B g).dshift.dsubst (DSub.lift DSub.shift) := by
        simp only [Tm.dshift, Tm.dsubst_comp]; congr 1
      rw [Tm.dsubst1_dshift, Ty.dsubst1_dshift] at hp
      have hplam : (Tm.plam (Tm.unglue α f B g).dshift).dshift = .plam (Tm.unglue α f B g).dshift.dshift := by
        change Tm.plam ((Tm.unglue α f B g).dshift.dsubst (DSub.lift DSub.shift)) = _
        rw [← h2]
      rw [hplam]; exact hp
    exact hP1.trans (hP2.trans hP3)
  let tube : Tm (d + 1) n :=
    .split α.dshift (.papp (Tm.snd h).dshift (.var 0)) β.dshift (Tm.unglue α f B g).dshift
  have hTube : HasType S ((Cof.cor α β).dshift :: Φ.dshift) Γ.dshift tube B.dshift :=
    .split (.head _ _) (hB.dshift.faceCons _)
      (hPappH.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
      (hung.dshift.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
      (hOvBase.faceWeaken fun _ hm => by
        cases hm with | head => exact .head _ | tail _ h2 => cases h2 with | head => exact .tail _ (.head _) | tail _ ht => exact .tail _ (.tail _ (.tail _ ht)))
  have hCap : TmEq S (.cor α β :: Φ) Γ (tube.dsubst1 .one) b (B.dshift.dsubst1 .one) := by
    rw [Ty.dsubst1_dshift]
    refine .split (.head Φ (.cor α β))
      (by have ht := hTube.dsubst1_face .one; rw [Ty.dsubst1_dshift] at ht; exact ht)
      (hb.faceCons _) ?_ ?_
    · have hs := (TmEq.split_l (.head _ _) (hB.dshift.faceCons _)
        (hPappH.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
        (hung.dshift.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
        (hOvBase.faceWeaken fun _ hm => by
          cases hm with | head => exact .head _ | tail _ h2 => cases h2 with | head => exact .tail _ (.head _) | tail _ ht => exact .tail _ (.tail _ (.tail _ ht)))).dsubst1_face .one
      rw [Ty.dsubst1_dshift] at hs
      have hp1 : (Tm.papp (Tm.snd h).dshift (.var 0)).dsubst1 .one = .papp (.snd h) .one := by
        change Tm.papp ((Tm.snd h).dshift.dsubst1 .one) .one = _
        rw [Tm.dsubst1_dshift]
      rw [hp1] at hs
      have hOne := TmEq.papp_one hSndH; rw [Ty.dsubst1_dshift] at hOne
      exact (hs.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht)).trans
        (hOne.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
    · have hs := (TmEq.split_r (.head _ _) (hB.dshift.faceCons _)
        (hPappH.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
        (hung.dshift.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
        (hOvBase.faceWeaken fun _ hm => by
          cases hm with | head => exact .head _ | tail _ h2 => cases h2 with | head => exact .tail _ (.head _) | tail _ ht => exact .tail _ (.tail _ (.tail _ ht)))).dsubst1_face .one
      rw [Ty.dsubst1_dshift, Tm.dsubst1_dshift] at hs
      exact (hs.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht)).trans
        (hb_eq.sym.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
  have hBase : HasType S Φ Γ (.com B.dshift .one .zero (.cor α β) tube b) B := by
    have h := HasType.com (r := .one) (r' := .zero) hB.dshift hTube
      (by rw [Ty.dsubst1_dshift]; exact hb) hCap
    rw [Ty.dsubst1_dshift] at h; exact h
  have hBdry : TmEq S (α :: Φ) Γ (.app (.fst f) (.fst h))
      (.com B.dshift .one .zero (.cor α β) tube b) B := by
    have hCom := TmEq.com_face (r' := .zero) (.or_l (.head Φ α))
      (hB.dshift.faceCut (FaceEntails.tail _ _).lift)
      (hTube.faceCut (FaceEntails.tail _ _).lift.cons)
      (by rw [Ty.dsubst1_dshift]; exact hb.faceCons α)
      (hCap.faceCut (FaceEntails.tail _ _).cons)
    rw [Ty.dsubst1_dshift] at hCom
    have hSpl := (TmEq.split_l (.head _ _) (hB.dshift.faceCons _)
      (hPappH.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
      (hung.dshift.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ ht => exact .tail _ (.tail _ ht))
      (hOvBase.faceWeaken fun _ hm => by
        cases hm with | head => exact .head _ | tail _ h2 => cases h2 with | head => exact .tail _ (.head _) | tail _ ht => exact .tail _ (.tail _ (.tail _ ht)))).dsubst1_face .zero
    rw [Ty.dsubst1_dshift] at hSpl
    have hp0 : (Tm.papp (Tm.snd h).dshift (.var 0)).dsubst1 .zero = .papp (.snd h) .zero := by
      change Tm.papp ((Tm.snd h).dshift.dsubst1 .zero) .zero = _
      rw [Tm.dsubst1_dshift]
    rw [hp0] at hSpl
    have hZero := TmEq.papp_zero hSndH; rw [Ty.dsubst1_dshift] at hZero
    exact (hCom.trans ((hSpl.faceCut (fun _ hm => by cases hm with | head => exact .head _ _ | tail _ ht => exact .hyp (.tail _ ht))).trans hZero)).sym
  exact .glueTm hT hB hf hFstH hBase hBdry

private theorem icomGlue_hasType {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {α : Cof (d + 1)} {T B : Ty (d + 1) n} {f : Tm (d + 1) n}
    {r r' : Dim d} {c : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hT : TyWf S (α :: Φ.dshift) Γ.dshift T)
    (hB : TyWf S Φ.dshift Γ.dshift B)
    (hf : HasType S (α :: Φ.dshift) Γ.dshift f (equivTy T B))
    (ht : HasType S (c.dshift :: Φ.dshift) Γ.dshift t (.glue α T f B))
    (hb : HasType S Φ Γ b ((Ty.glue α T f B).dsubst1 r))
    (hcap : TmEq S (c :: Φ) Γ (t.dsubst1 r) b ((Ty.glue α T f B).dsubst1 r)) :
    HasType S Φ Γ (icomGlue α T f B r r' c t b) ((Ty.glue α T f B).dsubst1 r') := by
  let α' := α.dsubst1 r'
  let T' := T.dsubst1 r'
  let f' := f.dsubst1 r'
  let B' := B.dsubst1 r'
  let αr := α.dsubst1 r
  let Tr := T.dsubst1 r
  let fr := f.dsubst1 r
  let Br := B.dsubst1 r
  have hSubFace : ∀ (r0 : Dim d), FaceCtx.dsubst (DSub.single r0) (α :: Φ.dshift) = (α.dsubst1 r0) :: Φ := fun r0 => by
    change (α.dsubst1 r0) :: (Φ.dshift.dsubst (DSub.single r0)) = _
    rw [faceCtx_dsubst1_dshift]
  have hSubCtx : ∀ (r0 : Dim d), Γ.dshift.dsubst (DSub.single r0) = Γ := fun r0 => by
    simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id]
  have hT_at : ∀ r0 : Dim d, TyWf S (α.dsubst1 r0 :: Φ) Γ (T.dsubst1 r0) := fun r0 => by
    have h := hT.dsubst (DSub.single r0); rw [hSubFace, hSubCtx] at h; exact h
  have hf_at : ∀ r0 : Dim d, HasType S (α.dsubst1 r0 :: Φ) Γ (f.dsubst1 r0) (equivTy (T.dsubst1 r0) (B.dsubst1 r0)) := fun r0 => by
    have h := hf.dsubst (DSub.single r0); rw [hSubFace, hSubCtx, equivTy_dsubst] at h; exact h
  have hT' : TyWf S (α' :: Φ) Γ T' := hT_at r'
  have hB' : TyWf S Φ Γ B' := hB.dsubst1 r'
  have hf' : HasType S (α' :: Φ) Γ f' (equivTy T' B') := hf_at r'
  have hTr : TyWf S (αr :: Φ) Γ Tr := hT_at r
  have hBr : TyWf S Φ Γ Br := hB.dsubst1 r
  have hfr : HasType S (αr :: Φ) Γ fr (equivTy Tr Br) := hf_at r
  -- `b' : B'`
  have hungT : HasType S (c.dshift :: Φ.dshift) Γ.dshift (.unglue α f B t) B :=
    .unglue
      (hT.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h))
      (hB.faceCons c.dshift)
      (hf.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h))
      ht
  have hungB : HasType S Φ Γ (.unglue αr fr Br b) Br := .unglue hTr hBr hfr hb
  have hungCap : TmEq S (c :: Φ) Γ ((Tm.unglue α f B t).dsubst1 r) (.unglue αr fr Br b) Br := by
    change TmEq S (c :: Φ) Γ (.unglue αr fr Br (t.dsubst1 r)) (.unglue αr fr Br b) Br
    exact .unglue_cong (CofEq.refl _ _)
      (hTr.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h))
      (.refl (hBr.faceCons c))
      (.refl (hfr.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h)))
      hcap
  let b' := Tm.com B r r' c (.unglue α f B t) (.unglue αr fr Br b)
  have hb' : HasType S Φ Γ b' B' := .com hB hungT hungB hungCap
  -- `g : Glue α' T' f' B'` under `δ := c ∨ (r = r')`
  let δ : Cof d := .cor c (.ceq r r')
  let g : Tm d n := .split c (t.dsubst1 r') (.ceq r r') b
  have hGlue_rr' : TyEq S (.ceq r r' :: Φ) Γ (.glue αr Tr fr Br) (.glue α' T' f' B') :=
    ((TyWf.glue hT hB hf).faceCut (FaceEntails.tail Φ (.ceq r r')).lift).dsubst1_cong (.head Φ (.ceq r r'))
  have htr' : HasType S (c :: Φ) Γ (t.dsubst1 r') (.glue α' T' f' B') := ht.dsubst1_face r'
  have hbr' : HasType S (.ceq r r' :: Φ) Γ b (.glue α' T' f' B') := .conv (hb.faceCons _) hGlue_rr'
  have hGov : TmEq S (c :: .ceq r r' :: Φ) Γ (t.dsubst1 r') b (.glue α' T' f' B') := by
    have htr_r' : TmEq S (c :: .ceq r r' :: Φ) Γ (t.dsubst1 r) (t.dsubst1 r') (.glue αr Tr fr Br) :=
      (ht.faceCut (FaceEntails.tail Φ (.ceq r r')).lift.cons).dsubst1_face_cong (.hyp (.tail _ (.head _)))
    have htr_r'_conv : TmEq S (c :: .ceq r r' :: Φ) Γ (t.dsubst1 r) (t.dsubst1 r') (.glue α' T' f' B') :=
      .conv htr_r' (hGlue_rr'.faceWeaken fun _ hm => by cases hm with | head => exact .tail _ (.head _) | tail _ h => exact .tail _ (.tail _ h))
    have hcap_conv : TmEq S (c :: .ceq r r' :: Φ) Γ (t.dsubst1 r) b (.glue α' T' f' B') :=
      .conv (hcap.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h))
        (hGlue_rr'.faceWeaken fun _ hm => by cases hm with | head => exact .tail _ (.head _) | tail _ h => exact .tail _ (.tail _ h))
    exact htr_r'_conv.sym.trans hcap_conv
  have hg : HasType S (δ :: Φ) Γ g (.glue α' T' f' B') :=
    .split (.head Φ δ) (.glue (hT'.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h))
      (hB'.faceCons δ) (hf'.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h)))
      (htr'.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h))
      (hbr'.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h))
      (hGov.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h2 => cases h2 with | head => exact .tail _ (.head _) | tail _ h => exact .tail _ (.tail _ (.tail _ h)))
  -- `hb_eq : TmEq (δ :: Φ) Γ b' (.unglue α' f' B' g) B'`
  have hT'_δ := hT'.faceWeaken (Ψ := α' :: δ :: Φ) fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h)
  have hf'_δ := hf'.faceWeaken (Ψ := α' :: δ :: Φ) fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h)
  have hungG : HasType S (δ :: Φ) Γ (.unglue α' f' B' g) B' := .unglue hT'_δ (hB'.faceCons δ) hf'_δ hg
  have hb_eq : TmEq S (δ :: Φ) Γ b' (.unglue α' f' B' g) B' := by
    refine .split (.head Φ δ) (hb'.faceCons δ) hungG ?_ ?_
    · have h1 : TmEq S (c :: δ :: Φ) Γ b' (.unglue α' f' B' (t.dsubst1 r')) B' :=
        TmEq.com_face (.head _ c)
          (hB.faceCut (FaceEntails.tail _ _).lift |>.faceCut (FaceEntails.tail _ _).lift)
          (hungT.faceCut (FaceEntails.tail _ _).lift.cons |>.faceCut (FaceEntails.tail _ _).lift.cons)
          (hungB.faceCons δ |>.faceCons c)
          (hungCap.faceCut (FaceEntails.tail _ _).cons |>.faceCut (FaceEntails.tail _ _).cons)
      have h2 : TmEq S (c :: δ :: Φ) Γ g (t.dsubst1 r') (.glue α' T' f' B') :=
        TmEq.split_l (.head _ c)
          (.glue (hT'_δ.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h))
            (hB'.faceCons δ |>.faceCons c)
            (hf'_δ.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h)))
          (htr'.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ (.tail _ h)))
          (hbr'.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ (.tail _ h)))
          (hGov.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h2 => cases h2 with | head => exact .tail _ (.head _) | tail _ h => exact .tail _ (.tail _ (.tail _ (.tail _ h))))
      have h3 : TmEq S (c :: δ :: Φ) Γ (.unglue α' f' B' g) (.unglue α' f' B' (t.dsubst1 r')) B' :=
        .unglue_cong (CofEq.refl _ _)
          (hT'_δ.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h))
          (.refl (hB'.faceCons δ |>.faceCons c))
          (.refl (hf'_δ.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h)))
          h2
      exact h1.trans h3.sym
    · have h1 : TmEq S (.ceq r r' :: δ :: Φ) Γ b' (.unglue αr fr Br b) B' :=
        TmEq.com_refl (.head _ _)
          (hB.faceCut (FaceEntails.tail _ _).lift |>.faceCut (FaceEntails.tail _ _).lift)
          (hungT.faceCut (FaceEntails.tail _ _).lift.cons |>.faceCut (FaceEntails.tail _ _).lift.cons)
          (hungB.faceCons δ |>.faceCons _)
          (hungCap.faceCut (FaceEntails.tail _ _).cons |>.faceCut (FaceEntails.tail _ _).cons)
      have h2 : TmEq S (.ceq r r' :: δ :: Φ) Γ g b (.glue α' T' f' B') :=
        TmEq.split_r (.head _ _)
          (.glue (hT'_δ.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h))
            (hB'.faceCons δ |>.faceCons _)
            (hf'_δ.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h)))
          (htr'.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ (.tail _ h)))
          (hbr'.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ (.tail _ h)))
          (hGov.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h2 => cases h2 with | head => exact .tail _ (.head _) | tail _ h => exact .tail _ (.tail _ (.tail _ (.tail _ h))))
      have hα_eq : CofEq (.ceq r r' :: δ :: Φ) αr α' := Cof.dsubst_cong (DSubEq.single (.head _ _)) α
      have hB_eq : TyEq S (.ceq r r' :: δ :: Φ) Γ Br B' :=
        ((hB.faceCut (FaceEntails.tail Φ δ).lift).faceCut (FaceEntails.tail (δ :: Φ) (.ceq r r')).lift).dsubst1_cong (.head _ _)
      have hf_eq : TmEq S (αr :: .ceq r r' :: δ :: Φ) Γ fr f' (equivTy Tr Br) := by
        have h := hf.dsubst_cong (Ψ := αr :: .ceq r r' :: δ :: Φ) (σ₁ := DSub.single r) (σ₂ := DSub.single r')
          (by rw [hSubFace]; intro χ hm; cases hm with | head => exact .head _ _ | tail _ h' => exact .hyp (.tail _ (.tail _ (.tail _ h'))))
          (DSubEq.single (.hyp (.tail _ (.head _))))
        rw [hSubCtx, equivTy_dsubst] at h; exact h
      have hUngEq : TmEq S (.ceq r r' :: δ :: Φ) Γ (.unglue αr fr Br b) (.unglue α' f' B' b) Br :=
        .unglue_cong hα_eq
          (hTr.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ (.tail _ h)))
          hB_eq hf_eq (.refl (hb.faceCons δ |>.faceCons _))
      have hUngG : TmEq S (.ceq r r' :: δ :: Φ) Γ (.unglue α' f' B' g) (.unglue α' f' B' b) B' :=
        .unglue_cong (CofEq.refl _ _)
          (hT'_δ.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h))
          (.refl (hB'.faceCons δ |>.faceCons _))
          (.refl (hf'_δ.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h)))
          h2
      exact h1.trans ((TmEq.conv hUngEq hB_eq).trans hUngG.sym)
  -- `contrExtend` under `α' :: Φ`
  let Afib := hfiber T' B' (.fst f') b'
  have hAfib : TyWf S (α' :: Φ) Γ Afib := hfiber_tyWf hT' (hB'.faceCons α') (.fst hf') (hb'.faceCons α')
  have hContr : HasType S (α' :: Φ) Γ (.app (.snd f') b') (isContr Afib) :=
    isEquivTy_app (equivTy_snd hf') (hb'.faceCons α')
  have hG2F : HasType S (δ :: α' :: Φ) Γ (glueToFiber α' f' B' g) Afib := by
    have h1 := glueToFiber_hasType hT'_δ (hB'.faceCons δ) hf'_δ hg
    have hFibEq : TyEq S (α' :: δ :: Φ) Γ (hfiber T' B' (.fst f') (.unglue α' f' B' g)) Afib :=
      hfiber_cong hT'_δ (.refl hT'_δ) (.refl (hB'.faceCons δ |>.faceCons α'))
        (.refl (.fst hf'_δ)) (hb_eq.sym.faceCons α')
    exact (HasType.conv h1 hFibEq).faceWeaken fun _ hm => by
      cases hm with | head => exact .tail _ (.head _) | tail _ h2 => cases h2 with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h)
  have ⟨hH, hH_face⟩ := contrExtend_hasType_and_face hAfib hContr hG2F
  have hH_eq : TmEq S (α' :: δ :: Φ) Γ (contrExtend Afib (.app (.snd f') b') δ (glueToFiber α' f' B' g))
      (glueToFiber α' f' B' g) Afib :=
    hH_face.faceWeaken fun _ hm => by
      cases hm with | head => exact .tail _ (.head _) | tail _ h2 => cases h2 with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h)
  exact wglue_hasType hT' hB' hf' hb' hH hg hH_eq hb_eq

theorem comGlueReduct_hasType {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {α : Cof (d + 1)} {T B : Ty (d + 1) n} {f : Tm (d + 1) n}
    {r r' : Dim d} {c : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hT : TyWf S (α :: Φ.dshift) Γ.dshift T)
    (hB : TyWf S Φ.dshift Γ.dshift B)
    (hf : HasType S (α :: Φ.dshift) Γ.dshift f (equivTy T B))
    (ht : HasType S (c.dshift :: Φ.dshift) Γ.dshift t (.glue α T f B))
    (hb : HasType S Φ Γ b ((Ty.glue α T f B).dsubst1 r))
    (hcap : TmEq S (c :: Φ) Γ (t.dsubst1 r) b ((Ty.glue α T f B).dsubst1 r)) :
    HasType S Φ Γ (comGlueReduct α T f B r r' c t b) ((Ty.glue α T f B).dsubst1 r') := by
  have hSubFace : ∀ (r0 : Dim d), FaceCtx.dsubst (DSub.single r0) (α :: Φ.dshift) = (α.dsubst1 r0) :: Φ := fun r0 => by
    change (α.dsubst1 r0) :: (Φ.dshift.dsubst (DSub.single r0)) = _
    rw [faceCtx_dsubst1_dshift]
  have hSubCtx : ∀ (r0 : Dim d), Γ.dshift.dsubst (DSub.single r0) = Γ := fun r0 => by
    simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id]
  have hWk1_ctx : Γ.dshift.dsubst DSub.wk1 = Γ.dshift.dshift := by
    simp only [Ctx.dshift, Ctx.dsubst_comp, dsub_wk1_shift]
  have hWk1_face : FaceCtx.dsubst DSub.wk1 Φ.dshift = Φ.dshift.dshift :=
    faceCtx_wk1_dshift Φ
  have hCall_dshift : (Cof.call α).dshift = .call (α.dsubst DSub.wk1) := rfl
  -- Entailment of `α` under `(Cof.call α).dshift :: Φ.dshift`
  have hCall_ent_α : CofEntails ((Cof.call α).dshift :: Φ.dshift) α := by
    have h := CofEntails.all_elim (.var 0) (.head Φ.dshift (Cof.call α).dshift)
    have heq : (α.dsubst DSub.wk1).dsubst1 (.var 0) = α := by
      rw [Cof.dsubst1, Cof.dsubst_comp]
      have hi : DSub.comp (DSub.single (d := d + 1) (.var 0)) DSub.wk1 = DSub.id := by
        funext i; refine Fin.cases rfl (fun _ => rfl) i
      rw [hi, Cof.dsubst_id]
    change CofEntails ((Cof.call α).dshift :: Φ.dshift) ((α.dsubst DSub.wk1).dsubst1 (.var 0)) at h
    rw [heq] at h; exact h
  have hCall_ent_αwk : CofEntails ((Cof.call α).dshift.dshift :: Φ.dshift.dshift) (α.dsubst DSub.wk1) := by
    have h := CofEntails.all_elim (.var 0) (.head Φ.dshift.dshift (Cof.call α).dshift.dshift)
    have h2 : ((α.dsubst DSub.wk1).dsubst DSub.wk1).dsubst1 (.var 0) = α.dsubst DSub.wk1 := by
      rw [Cof.dsubst1, Cof.dsubst_comp]
      have hi : DSub.comp (DSub.single (d := d + 2) (.var 0)) DSub.wk1 = DSub.id := by
        funext i; refine Fin.cases rfl (fun _ => rfl) i
      rw [hi, Cof.dsubst_id]
    change CofEntails ((Cof.call α).dshift.dshift :: Φ.dshift.dshift) (((α.dsubst DSub.wk1).dsubst DSub.wk1).dsubst1 (.var 0)) at h
    rw [h2] at h; exact h
  have hCall_ent_αr : CofEntails (Cof.call α :: Φ) (α.dsubst1 r) :=
    .all_elim r (.head Φ (.call α))
  -- Build `fillT` under `(Cof.call α).dshift :: Φ.dshift`
  have hTwk : TyWf S ((Cof.call α).dshift.dshift :: Φ.dshift.dshift) Γ.dshift.dshift (T.dsubst DSub.wk1) := by
    have h := hT.dsubst DSub.wk1
    change TyWf S ((α.dsubst DSub.wk1) :: (Φ.dshift.dsubst DSub.wk1)) _ _ at h
    rw [hWk1_face, hWk1_ctx] at h
    exact h.faceCut (fun _ hm => by cases hm with | head => exact hCall_ent_αwk | tail _ h' => exact .hyp (.tail _ h'))
  have hBwk : TyWf S ((Cof.call α).dshift.dshift :: Φ.dshift.dshift) Γ.dshift.dshift (B.dsubst DSub.wk1) := by
    have h := hB.dsubst DSub.wk1; rw [hWk1_face, hWk1_ctx] at h; exact h.faceCons _
  have hfwk : HasType S ((Cof.call α).dshift.dshift :: Φ.dshift.dshift) Γ.dshift.dshift
      (f.dsubst DSub.wk1) (equivTy (T.dsubst DSub.wk1) (B.dsubst DSub.wk1)) := by
    have h := hf.dsubst DSub.wk1
    change HasType S ((α.dsubst DSub.wk1) :: (Φ.dshift.dsubst DSub.wk1)) _ _ _ at h
    rw [hWk1_face, hWk1_ctx, equivTy_dsubst] at h
    exact h.faceCut (fun _ hm => by cases hm with | head => exact hCall_ent_αwk | tail _ h' => exact .hyp (.tail _ h'))
  have hGlueFaceWk : TyEq S ((Cof.call α).dshift.dshift :: Φ.dshift.dshift) Γ.dshift.dshift
      (.glue (α.dsubst DSub.wk1) (T.dsubst DSub.wk1) (f.dsubst DSub.wk1) (B.dsubst DSub.wk1))
      (T.dsubst DSub.wk1) :=
    .glue_face hCall_ent_αwk (hTwk.faceCons _) hBwk (hfwk.faceCons _)
  have htwk : HasType S (c.dshift.dshift :: (Cof.call α).dshift.dshift :: Φ.dshift.dshift) Γ.dshift.dshift
      (t.dsubst DSub.wk1) (T.dsubst DSub.wk1) := by
    have h := ht.dsubst DSub.wk1
    change HasType S ((c.dshift.dsubst DSub.wk1) :: (Φ.dshift.dsubst DSub.wk1)) _ _ _ at h
    have hcEq : c.dshift.dsubst DSub.wk1 = c.dshift.dshift := by
      simp only [Cof.dshift, Cof.dsubst_comp]; congr 1
    rw [hcEq, hWk1_face, hWk1_ctx] at h
    exact .conv (h.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h' => exact .tail _ (.tail _ h'))
      (hGlueFaceWk.faceCons _)
  have hTr : TyWf S (α.dsubst1 r :: Φ) Γ (T.dsubst1 r) := by
    have h := hT.dsubst (DSub.single r); rw [hSubFace, hSubCtx] at h; exact h
  have hBr : TyWf S Φ Γ (B.dsubst1 r) := hB.dsubst1 r
  have hfr : HasType S (α.dsubst1 r :: Φ) Γ (f.dsubst1 r) (equivTy (T.dsubst1 r) (B.dsubst1 r)) := by
    have h := hf.dsubst (DSub.single r); rw [hSubFace, hSubCtx, equivTy_dsubst] at h; exact h
  have hGlueFaceR : TyEq S (Cof.call α :: Φ) Γ ((Ty.glue α T f B).dsubst1 r) (T.dsubst1 r) :=
    .glue_face hCall_ent_αr
      (hTr.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h))
      (hBr.faceCons _)
      (hfr.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h))
  have hbT : HasType S (Cof.call α :: Φ) Γ b (T.dsubst1 r) := .conv (hb.faceCons _) hGlueFaceR
  have hT_rsh : (T.dsubst DSub.wk1).dsubst1 r.dshift = (T.dsubst1 r).dshift := by
    rw [Ty.dsubst1, Ty.dsubst1, Ty.dshift, Ty.dsubst_comp, Ty.dsubst_comp]
    congr 1; funext i; refine Fin.cases rfl (fun _ => rfl) i
  have hT_var0 : (T.dsubst DSub.wk1).dsubst1 (.var 0) = T := by
    rw [Ty.dsubst1, Ty.dsubst_comp]
    have hi : DSub.comp (DSub.single (d := d + 1) (.var 0)) DSub.wk1 = DSub.id := by
      funext i; refine Fin.cases rfl (fun _ => rfl) i
    rw [hi, Ty.dsubst_id]
  have ht_rsh : (t.dsubst DSub.wk1).dsubst1 r.dshift = (t.dsubst1 r).dshift := by
    rw [Tm.dsubst1, Tm.dsubst1, Tm.dshift, Tm.dsubst_comp, Tm.dsubst_comp]
    congr 1; funext i; refine Fin.cases rfl (fun _ => rfl) i
  have hCapFill : TmEq S (c.dshift :: (Cof.call α).dshift :: Φ.dshift) Γ.dshift
      ((t.dsubst DSub.wk1).dsubst1 r.dshift) b.dshift ((T.dsubst DSub.wk1).dsubst1 r.dshift) := by
    rw [hT_rsh, ht_rsh]
    have hc1 := hcap.faceWeaken (Ψ := c :: Cof.call α :: Φ) fun _ hm => by
      cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h)
    exact (TmEq.conv hc1 (hGlueFaceR.faceCons c)).dshift
  let fillT : Tm (d + 1) n :=
    .com (T.dsubst DSub.wk1) r.dshift (.var 0) c.dshift (t.dsubst DSub.wk1) b.dshift
  have hFillT_T : HasType S ((Cof.call α).dshift :: Φ.dshift) Γ.dshift fillT T := by
    have h := HasType.com (r := r.dshift) (r' := .var 0) hTwk htwk (by rw [hT_rsh]; exact hbT.dshift) hCapFill
    rw [hT_var0] at h; exact h
  have hGlueFaceI : TyEq S ((Cof.call α).dshift :: Φ.dshift) Γ.dshift (.glue α T f B) T :=
    .glue_face hCall_ent_α
      (hT.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h))
      (hB.faceCons _)
      (hf.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h))
  have hFillT : HasType S ((Cof.call α).dshift :: Φ.dshift) Γ.dshift fillT (.glue α T f B) :=
    .conv hFillT_T hGlueFaceI.sym
  -- Overlap `c.dshift :: (Cof.call α).dshift :: Φ.dshift`: `t ≡ fillT : Glue α T f B`
  have hOv : TmEq S (c.dshift :: (Cof.call α).dshift :: Φ.dshift) Γ.dshift t fillT (.glue α T f B) := by
    have hFace := TmEq.com_face (r' := .var 0) (.head _ c.dshift)
      (hTwk.faceCut (FaceEntails.tail _ _).lift)
      (htwk.faceCut (FaceEntails.tail _ _).lift.cons)
      (by rw [hT_rsh]; exact hbT.dshift.faceCons _)
      (hCapFill.faceCut (FaceEntails.tail _ _).cons)
    have ht_v0 : (t.dsubst DSub.wk1).dsubst1 (.var 0) = t := by
      rw [Tm.dsubst1, Tm.dsubst_comp]
      have hi : DSub.comp (DSub.single (d := d + 1) (.var 0)) DSub.wk1 = DSub.id := by
        funext i; refine Fin.cases rfl (fun _ => rfl) i
      rw [hi, Tm.dsubst_id]
    rw [hT_var0, ht_v0] at hFace
    exact .conv hFace.sym (hGlueFaceI.sym.faceCons _)
  let tExt : Tm (d + 1) n := .split c.dshift t (Cof.call α).dshift fillT
  have hGlueWf : TyWf S Φ.dshift Γ.dshift (.glue α T f B) := .glue hT hB hf
  have htExt : HasType S ((Cof.cor c (.call α)).dshift :: Φ.dshift) Γ.dshift tExt (.glue α T f B) :=
    .split (.head _ _) (hGlueWf.faceCons _)
      (ht.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h))
      (hFillT.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h))
      (hOv.faceWeaken fun _ hm => by
        cases hm with | head => exact .head _ | tail _ h2 => cases h2 with | head => exact .tail _ (.head _) | tail _ h => exact .tail _ (.tail _ (.tail _ h)))
  -- Cap compatibility at `r` under `(c ∨ ∀i. α) :: Φ`
  have hCapExt : TmEq S (.cor c (.call α) :: Φ) Γ (tExt.dsubst1 r) b ((Ty.glue α T f B).dsubst1 r) := by
    refine .split (.head Φ (.cor c (.call α))) (htExt.dsubst1_face r) (hb.faceCons _) ?_ ?_
    · have hs := (TmEq.split_l (.head _ c.dshift) (hGlueWf.faceCons _)
        (ht.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h))
        (hFillT.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h))
        (hOv.faceWeaken fun _ hm => by
          cases hm with | head => exact .head _ | tail _ h2 => cases h2 with | head => exact .tail _ (.head _) | tail _ h => exact .tail _ (.tail _ (.tail _ h)))).dsubst1_face r
      exact (hs.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h)).trans
        (hcap.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h))
    · have hs := (TmEq.split_r (.head _ (Cof.call α).dshift) (hGlueWf.faceCons _)
        (ht.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h))
        (hFillT.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h))
        (hOv.faceWeaken fun _ hm => by
          cases hm with | head => exact .head _ | tail _ h2 => cases h2 with | head => exact .tail _ (.head _) | tail _ h => exact .tail _ (.tail _ (.tail _ h)))).dsubst1_face r
      have hRefl : TmEq S (Cof.call α :: Φ) Γ (fillT.dsubst1 r) b (T.dsubst1 r) := by
        have hT_r : TyWf S ((Cof.call α).dshift :: Φ.dshift) Γ.dshift T :=
          hT.faceCut (fun _ hm => by cases hm with | head => exact hCall_ent_α | tail _ h => exact .hyp (.tail _ h))
        have ht_r : HasType S (c.dshift :: (Cof.call α).dshift :: Φ.dshift) Γ.dshift t T :=
          .conv (ht.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h))
            (hGlueFaceI.faceCons _)
        have hcap_r : TmEq S (c :: Cof.call α :: Φ) Γ (t.dsubst1 r) b (T.dsubst1 r) :=
          .conv (hcap.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h))
            (hGlueFaceR.faceCons c)
        have hEqFill : fillT.dsubst1 r = .com T r r c t b := by
          change Tm.com ((T.dsubst DSub.wk1).dsubst (DSub.lift (DSub.single r)))
            (r.dshift.dsubst1 r) ((Dim.var 0).dsubst1 r) (c.dshift.dsubst1 r)
            ((t.dsubst DSub.wk1).dsubst (DSub.lift (DSub.single r))) (b.dshift.dsubst1 r) = _
          rw [Dim.dsubst1_dshift, Cof.dsubst1_dshift, Tm.dsubst1_dshift,
              Ty.dsubst_comp, Tm.dsubst_comp]
          have h1 : DSub.comp (DSub.lift (DSub.single r)) DSub.wk1 = DSub.id := by
            funext i; refine Fin.cases rfl (fun _ => rfl) i
          rw [h1, Ty.dsubst_id, Tm.dsubst_id]; rfl
        rw [hEqFill]
        exact TmEq.com_refl (.refl r) hT_r ht_r hbT hcap_r
      exact (hs.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h)).trans
        ((TmEq.conv hRefl hGlueFaceR.sym).faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h))
  exact icomGlue_hasType hT hB hf htExt hb hCapExt

theorem comUReduct_hasType {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l : Lvl}
    {r r' : Dim d} {α : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hΓ : CtxWf S Φ Γ)
    (ht : HasType S (α.dshift :: Φ.dshift) Γ.dshift t (.u l))
    (hb : HasType S Φ Γ b (.u l))
    (hcap : TmEq S (α :: Φ) Γ (t.dsubst1 r) b (.u l)) :
    HasType S Φ Γ (comUReduct r r' α t b) (.u l) := by
  let A_line : Ty (d + 1) n := .el t
  let A_r' : Ty d n := .el (t.dsubst1 r')
  let f_j : Tm (d + 1) n :=
    .lam A_r'.dshift (Tm.coe (A_line.tshift.dsubst DSub.wk1) r'.dshift (.var 0) (.var 0))
  let f_r : Tm d n := .lam A_r' (Tm.coe A_line.tshift r' r (.var 0))
  let E_line : Ty (d + 1) n := isEquivTy A_r'.dshift A_line f_j
  let e_α : Tm d n := .pair f_r (Tm.coe E_line r' r (.snd (idEquiv A_r')))
  have hA_line : TyWf S (α.dshift :: Φ.dshift) Γ.dshift A_line := .el ht
  have ht_r' : HasType S (α :: Φ) Γ (t.dsubst1 r') (.u l) := ht.dsubst1_face r'
  have hA_r' : TyWf S (α :: Φ) Γ A_r' := .el ht_r'
  have hB_el : TyWf S Φ Γ (.el b) := .el hb
  have hAr_eq_B : TyEq S (α :: Φ) Γ (.el (t.dsubst1 r)) (.el b) := .el_cong hcap
  -- Type `f_j : A_r'.dshift → A_line.tshift` under `α.dshift :: Φ.dshift`
  have hΓα := hA_r'.ctxWf
  have hΓα1 : CtxWf S (α :: Φ) (.snoc Γ A_r') := .snoc hΓα hA_r'
  have hA_line_sh : TyWf S (α.dshift :: Φ.dshift) (.snoc Γ.dshift A_r'.dshift) A_line.tshift :=
    TyWf.tshift hΓα.dshift hA_r'.dshift hA_line
  have hA_wk : TyWf S (α.dshift.dshift :: Φ.dshift.dshift) (Ctx.snoc Γ.dshift A_r'.dshift).dshift
      (A_line.tshift.dsubst DSub.wk1) := by
    have h := hA_line_sh.dsubst DSub.wk1
    have h1 : FaceCtx.dsubst DSub.wk1 (α.dshift :: Φ.dshift) = α.dshift.dshift :: Φ.dshift.dshift := by
      change (α.dshift.dsubst DSub.wk1) :: (FaceCtx.dsubst DSub.wk1 Φ.dshift) = _
      rw [faceCtx_wk1_dshift]; simp only [Cof.dshift, Cof.dsubst_comp, dsub_wk1_shift]
    have h2 : (Ctx.snoc Γ.dshift A_r'.dshift).dsubst DSub.wk1 = (Ctx.snoc Γ.dshift A_r'.dshift).dshift := by
      simp only [Ctx.dshift, Ctx.dsubst, Ctx.dsubst_comp, Ty.dshift, Ty.dsubst_comp, dsub_wk1_shift]
    rw [h1, h2] at h; exact h
  have hA_wk_r' : (A_line.tshift.dsubst DSub.wk1).dsubst1 r'.dshift = A_r'.dshift.tshift := by
    rw [Ty.dsubst1, Ty.dsubst_comp]
    have hi : DSub.comp (DSub.single r'.dshift) DSub.wk1 = DSub.comp DSub.shift (DSub.single r') := by
      funext i; refine Fin.cases rfl (fun _ => rfl) i
    rw [hi, ← Ty.dsubst_comp]
    change (A_line.tshift.dsubst1 r').dshift = _
    rw [Ty.tshift, ← Ty.dsubst1_tren, ty_dshift_tshift]; rfl
  have hA_wk_v0 : (A_line.tshift.dsubst DSub.wk1).dsubst1 (.var 0) = A_line.tshift := by
    rw [Ty.dsubst1, Ty.dsubst_comp]
    have hi : DSub.comp (DSub.single (d := d + 1) (.var 0)) DSub.wk1 = DSub.id := by
      funext i; refine Fin.cases rfl (fun _ => rfl) i
    rw [hi, Ty.dsubst_id]
  have hcoe_j : HasType S (α.dshift :: Φ.dshift) (.snoc Γ.dshift A_r'.dshift)
      (Tm.coe (A_line.tshift.dsubst DSub.wk1) r'.dshift (.var 0) (.var 0)) A_line.tshift := by
    have hBase_j : HasType S (α.dshift :: Φ.dshift) (.snoc Γ.dshift A_r'.dshift)
        (.var 0) ((A_line.tshift.dsubst DSub.wk1).dsubst1 r'.dshift) := by
      rw [hA_wk_r']; exact HasType.var (.snoc hΓα.dshift hA_r'.dshift) 0
    have hCap_j : TmEq S (.cbot :: α.dshift :: Φ.dshift) (.snoc Γ.dshift A_r'.dshift)
        (Tm.abort.dsubst1 r'.dshift) (.var 0) ((A_line.tshift.dsubst DSub.wk1).dsubst1 r'.dshift) :=
      .absurd (.head _ _)
        (.abort (.head _ _) (by rw [hA_wk_r']; exact (TyWf.tshift hΓα.dshift hA_r'.dshift hA_r'.dshift).faceCons _))
        (hBase_j.faceCons _)
    have h := HasType.com (r := r'.dshift) (r' := .var 0) (φ := .cbot) hA_wk
      (.abort (.head _ _) (hA_wk.faceCons _)) hBase_j hCap_j
    rw [hA_wk_v0] at h; exact h
  have hf_j : HasType S (α.dshift :: Φ.dshift) Γ.dshift f_j (.pi A_r'.dshift A_line.tshift) :=
    .lam hA_r'.dshift hcoe_j
  have hE_line : TyWf S (α.dshift :: Φ.dshift) Γ.dshift E_line :=
    isEquivTy_tyWf hA_r'.dshift hA_line hf_j
  -- Instantiate `f_j` at `r` (`f_r`) and at `r'` (agrees with `fst (idEquiv A_r')`)
  have hf_j_at : ∀ r0 : Dim d, f_j.dsubst1 r0 = .lam A_r' (Tm.coe A_line.tshift r' r0 (.var 0)) := fun r0 => by
    change Tm.lam (A_r'.dshift.dsubst1 r0)
      (Tm.com ((A_line.tshift.dsubst DSub.wk1).dsubst (DSub.lift (DSub.single r0)))
        (r'.dshift.dsubst1 r0) ((Dim.var 0).dsubst1 r0) (Cof.cbot.dsubst1 r0)
        Tm.abort (.var 0)) = _
    rw [Ty.dsubst1_dshift, Dim.dsubst1_dshift, Ty.dsubst_comp]
    have hi : DSub.comp (DSub.lift (DSub.single r0)) DSub.wk1 = DSub.id := by
      funext i; refine Fin.cases rfl (fun _ => rfl) i
    rw [hi, Ty.dsubst_id]; rfl
  have hA_line_sh_at : ∀ r0 : Dim d, A_line.tshift.dsubst1 r0 = (Ty.el (t.dsubst1 r0)).tshift := fun r0 => by
    rw [Ty.tshift, ← Ty.dsubst1_tren]; rfl
  have hf_r_ty : HasType S (α :: Φ) Γ f_r (.pi A_r' (Ty.el (t.dsubst1 r)).tshift) := by
    have h := hf_j.dsubst1_face r
    rw [hf_j_at r] at h
    have hty : (Ty.pi A_r'.dshift A_line.tshift).dsubst1 r = .pi A_r' (Ty.el (t.dsubst1 r)).tshift := by
      change Ty.pi (A_r'.dshift.dsubst1 r) (A_line.tshift.dsubst1 r) = _
      rw [Ty.dsubst1_dshift, hA_line_sh_at r]
    rw [hty] at h; exact h
  have hf_r_B : HasType S (α :: Φ) Γ f_r (.pi A_r' (Ty.el b).tshift) :=
    .conv hf_r_ty (.pi hA_r' (.refl hA_r') (hAr_eq_B.tshift hΓα hA_r'))
  have hf_r'_eq : TmEq S (α :: Φ) Γ (f_j.dsubst1 r') (.fst (idEquiv A_r')) (.pi A_r' A_r'.tshift) := by
    rw [hf_j_at r']
    have hRefl : TmEq S (α :: Φ) (.snoc Γ A_r') (Tm.coe A_line.tshift r' r' (.var 0)) (.var 0) A_r'.tshift := by
      have hBase_r' : HasType S (α :: Φ) (.snoc Γ A_r') (.var 0) (A_line.tshift.dsubst1 r') := by
        rw [hA_line_sh_at r']; exact HasType.var hΓα1 0
      have hCap_r' : TmEq S (.cbot :: α :: Φ) (.snoc Γ A_r')
          (Tm.abort.dsubst1 r') (.var 0) (A_line.tshift.dsubst1 r') :=
        .absurd (.head _ _)
          (.abort (.head _ _) (by rw [hA_line_sh_at r']; exact (TyWf.tshift hΓα hA_r' hA_r').faceCons _))
          (hBase_r'.faceCons _)
      have h := TmEq.com_refl (.refl r') hA_line_sh
        (.abort (.head _ _) (hA_line_sh.faceCons _)) hBase_r' hCap_r'
      rw [hA_line_sh_at r'] at h; exact h
    have hLam : TmEq S (α :: Φ) Γ (.lam A_r' (Tm.coe A_line.tshift r' r' (.var 0))) (.lam A_r' (.var 0)) (.pi A_r' A_r'.tshift) :=
      .lam_cong hA_r' (.refl hA_r') hRefl
    exact hLam.trans (idEquiv_fst_beta hA_r').sym
  -- Transport `snd (idEquiv A_r')` along `E_line` from `r'` to `r`
  have hE_r' : TyEq S (α :: Φ) Γ (isEquivTy A_r' A_r' (.fst (idEquiv A_r'))) (E_line.dsubst1 r') := by
    have heq : E_line.dsubst1 r' = isEquivTy A_r' A_r' (f_j.dsubst1 r') := by
      simp only [E_line, isEquivTy_dsubst, Ty.dsubst1_dshift]; rfl
    rw [heq]
    have hfj_r' : HasType S (α :: Φ) Γ (f_j.dsubst1 r') (.pi A_r' A_r'.tshift) := by
      have h := hf_j.dsubst1_face r'
      change HasType S _ _ _ (.pi (A_r'.dshift.dsubst1 r') (A_line.tshift.dsubst1 r')) at h
      rw [Ty.dsubst1_dshift, hA_line_sh_at r'] at h; exact h
    exact (isEquivTy_cong hA_r' hA_r' (.refl hA_r') (.refl hA_r') hfj_r' hf_r'_eq).sym
  have hSndId_r' : HasType S (α :: Φ) Γ (.snd (idEquiv A_r')) (E_line.dsubst1 r') :=
    .conv (equivTy_snd (idEquiv_hasType hA_r')) hE_r'
  have hE_r'_wf : TyWf S (α :: Φ) Γ (E_line.dsubst1 r') := by
    have h := hE_line.dsubst (DSub.single r')
    change TyWf S ((α.dshift.dsubst1 r') :: (Φ.dshift.dsubst (DSub.single r'))) (Γ.dshift.dsubst (DSub.single r')) _ at h
    rw [Cof.dsubst1_dshift, faceCtx_dsubst1_dshift] at h
    simp only [Ctx.dshift, Ctx.dsubst_comp, DSub.single_shift, Ctx.dsubst_id] at h
    exact h
  have hCoeE : HasType S (α :: Φ) Γ (Tm.coe E_line r' r (.snd (idEquiv A_r'))) (E_line.dsubst1 r) :=
    .com hE_line (.abort (.head _ _) (hE_line.faceCons _)) hSndId_r'
      (.absurd (.head _ _) (.abort (.head _ _) (hE_r'_wf.faceCons _)) (hSndId_r'.faceCons _))
  have hE_r_eq : TyEq S (α :: Φ) Γ (E_line.dsubst1 r) (isEquivTy A_r' (.el b) f_r) := by
    have heq : E_line.dsubst1 r = isEquivTy A_r' (.el (t.dsubst1 r)) f_r := by
      rw [Ty.dsubst1, isEquivTy_dsubst]
      change isEquivTy (A_r'.dshift.dsubst1 r) (A_line.dsubst1 r) (f_j.dsubst1 r) = _
      rw [Ty.dsubst1_dshift, hf_j_at r]; rfl
    rw [heq]
    exact isEquivTy_cong hA_r' (.el (ht.dsubst1_face r)) (.refl hA_r') hAr_eq_B hf_r_ty (.refl hf_r_ty)
  have he_α : HasType S (α :: Φ) Γ e_α (equivTy A_r' (.el b)) := by
    have hEqWf := equivTy_tyWf hA_r' (hB_el.faceCons α)
    refine .pair hEqWf.inv_sigma.1 hEqWf.inv_sigma.2 hf_r_B ?_
    rw [Ty.tsubst1, isEquivTy_tsubst, ty_tshift_tsubst_single, ty_tshift_tsubst_single]
    exact .conv hCoeE hE_r_eq
  -- Assemble `split α (t[r']) (r = r') b : U l`
  let φ_u : Cof d := .cor α (.ceq r r')
  let t_split : Tm d n := .split α (t.dsubst1 r') (.ceq r r') b
  have ht_ov : TmEq S (α :: .ceq r r' :: Φ) Γ (t.dsubst1 r') b (.u l) := by
    have h1 : TmEq S (α :: .ceq r r' :: Φ) Γ (t.dsubst1 r) (t.dsubst1 r') (.u l) :=
      (ht.faceCut (FaceEntails.tail Φ (.ceq r r')).lift.cons).dsubst1_face_cong (.hyp (.tail _ (.head _)))
    exact h1.sym.trans (hcap.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h))
  have ht_split : HasType S (φ_u :: Φ) Γ t_split (.u l) :=
    .split (.head Φ φ_u) (.u l (hΓ.faceCons _))
      (ht_r'.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h))
      (hb.faceCons _ |>.faceCons _)
      (ht_ov.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h2 => cases h2 with | head => exact .tail _ (.head _) | tail _ h => exact .tail _ (.tail _ (.tail _ h)))
  -- Assemble `split α e_α (r = r') (idEquiv (El b)) : equivTy (El t_split) (El b)`
  have ht_split_l : TmEq S (α :: φ_u :: Φ) Γ t_split (t.dsubst1 r') (.u l) :=
    TmEq.split_l (.head _ α) (.u l (hΓ.faceCons _ |>.faceCons _))
      (ht_r'.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ (.tail _ h)))
      (hb.faceCons _ |>.faceCons _ |>.faceCons _)
      (ht_ov.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h2 => cases h2 with | head => exact .tail _ (.head _) | tail _ h => exact .tail _ (.tail _ (.tail _ (.tail _ h))))
  have ht_split_r : TmEq S (.ceq r r' :: φ_u :: Φ) Γ t_split b (.u l) :=
    TmEq.split_r (.head _ _) (.u l (hΓ.faceCons _ |>.faceCons _))
      (ht_r'.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ (.tail _ h)))
      (hb.faceCons _ |>.faceCons _ |>.faceCons _)
      (ht_ov.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h2 => cases h2 with | head => exact .tail _ (.head _) | tail _ h => exact .tail _ (.tail _ (.tail _ (.tail _ h))))
  have he_α' : HasType S (α :: φ_u :: Φ) Γ e_α (equivTy (.el t_split) (.el b)) :=
    .conv (he_α.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h))
      (equivTy_cong (hA_r'.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h))
        (hB_el.faceCons _ |>.faceCons _) (.el_cong ht_split_l.sym) (.refl (hB_el.faceCons _ |>.faceCons _)))
  have hidB' : HasType S (.ceq r r' :: φ_u :: Φ) Γ (idEquiv (.el b)) (equivTy (.el t_split) (.el b)) :=
    .conv ((idEquiv_hasType hB_el).faceCons _ |>.faceCons _)
      (equivTy_cong (hB_el.faceCons _ |>.faceCons _) (hB_el.faceCons _ |>.faceCons _)
        (.el_cong ht_split_r.sym) (.refl (hB_el.faceCons _ |>.faceCons _)))
  -- Overlap `α :: (r = r') :: φ_u :: Φ`: `e_α ≡ idEquiv (.el b)`
  have he_ov : TmEq S (α :: .ceq r r' :: φ_u :: Φ) Γ e_α (idEquiv (.el b)) (equivTy (.el t_split) (.el b)) := by
    have hW : FaceEntails (α :: .ceq r r' :: φ_u :: Φ) (α :: Φ) := fun _ hm => by
      cases hm with | head => exact .head _ _ | tail _ h => exact .hyp (.tail _ (.tail _ (.tail _ h)))
    have hW2 : FaceEntails (α :: .ceq r r' :: φ_u :: Φ) (α :: .ceq r r' :: Φ) := fun _ hm => by
      cases hm with | head => exact .head _ _ | tail _ h2 => cases h2 with | head => exact .hyp (.tail _ (.head _)) | tail _ h => exact .hyp (.tail _ (.tail _ (.tail _ h)))
    have hrr' : CofEntails (α :: .ceq r r' :: φ_u :: Φ) (.ceq r' r) :=
      CofEntails.symm (.hyp (.tail _ (.head _)))
    have hA_r'_ov : TyWf S (α :: .ceq r r' :: φ_u :: Φ) Γ A_r' := hA_r'.faceCut hW
    have hB_ov : TyWf S (α :: .ceq r r' :: φ_u :: Φ) Γ (.el b) := hB_el.faceCons _ |>.faceCons _ |>.faceCons _
    have hAr'_eq_B : TyEq S (α :: .ceq r r' :: φ_u :: Φ) Γ A_r' (.el b) := .el_cong (ht_ov.faceCut hW2)
    -- `f_r ≡ fst (idEquiv A_r')` under `r' = r` via `com_refl`!
    have hfr_eq_id : TmEq S (α :: .ceq r r' :: φ_u :: Φ) Γ f_r (.fst (idEquiv A_r')) (.pi A_r' A_r'.tshift) := by
      have h1 : TmEq S (α :: .ceq r r' :: φ_u :: Φ) Γ (f_j.dsubst1 r') (f_j.dsubst1 r) (.pi A_r' A_r'.tshift) := by
        have hf_j_w := hf_j.faceCut hW.lift
        have h' := hf_j_w.dsubst1_cong hrr'
        have hty : (Ty.pi A_r'.dshift A_line.tshift).dsubst1 r' = .pi A_r' A_r'.tshift := by
          change Ty.pi (A_r'.dshift.dsubst1 r') (A_line.tshift.dsubst1 r') = _
          rw [Ty.dsubst1_dshift, hA_line_sh_at r']
        rw [hty] at h'; exact h'
      rw [hf_j_at r] at h1
      exact h1.sym.trans (hf_r'_eq.faceCut hW)
    -- `coe E_line r' r (snd (idEquiv A_r')) ≡ snd (idEquiv A_r')` via `com_refl`!
    have hCoe_eq_id : TmEq S (α :: .ceq r r' :: φ_u :: Φ) Γ
        (Tm.coe E_line r' r (.snd (idEquiv A_r'))) (.snd (idEquiv A_r')) (E_line.dsubst1 r) := by
      have hE_w := hE_line.faceCut hW.lift
      have hSnd_w := hSndId_r'.faceCut hW
      exact TmEq.com_refl hrr' hE_w (.abort (.head _ _) (hE_w.faceCons _)) hSnd_w
        (.absurd (.head _ _) (.abort (.head _ _) ((hE_w.dsubst1 r').faceCons _)) (hSnd_w.faceCons _))
    -- Combine `e_α ≡ idEquiv A_r' : equivTy A_r' A_r'` via `sigma_eta`!
    have hEqTy_r' : TyEq S (α :: .ceq r r' :: φ_u :: Φ) Γ (equivTy A_r' (.el b)) (equivTy A_r' A_r') :=
      equivTy_cong hA_r'_ov hB_ov (.refl hA_r'_ov) hAr'_eq_B.sym
    have he_α_Ar' : HasType S (α :: .ceq r r' :: φ_u :: Φ) Γ e_α (equivTy A_r' A_r') :=
      .conv (he_α.faceCut hW) hEqTy_r'
    have hid_Ar' : HasType S (α :: .ceq r r' :: φ_u :: Φ) Γ (idEquiv A_r') (equivTy A_r' A_r') :=
      idEquiv_hasType hA_r'_ov
    have hFun_ov := (equivTy_tyWf hA_r'_ov hA_r'_ov).inv_sigma
    have hfr_Ar' : HasType S (α :: .ceq r r' :: φ_u :: Φ) Γ f_r (.pi A_r' A_r'.tshift) :=
      .conv (hf_r_B.faceCut hW) (.pi hA_r'_ov (.refl hA_r'_ov) (hAr'_eq_B.sym.tshift hA_r'_ov.ctxWf hA_r'_ov))
    have hCoe_Ar' : HasType S (α :: .ceq r r' :: φ_u :: Φ) Γ (Tm.coe E_line r' r (.snd (idEquiv A_r')))
        ((isEquivTy A_r'.tshift A_r'.tshift (.var 0)).tsubst1 f_r) := by
      rw [Ty.tsubst1, isEquivTy_tsubst, ty_tshift_tsubst_single]
      exact .conv (hCoeE.faceCut hW) ((hE_r_eq.faceCut hW).trans
        (isEquivTy_cong hA_r'_ov hB_ov (.refl hA_r'_ov) hAr'_eq_B.sym (hf_r_B.faceCut hW) (.refl (hf_r_B.faceCut hW))))
    have hFstEq : TmEq S (α :: .ceq r r' :: φ_u :: Φ) Γ (.fst e_α) (.fst (idEquiv A_r')) (.pi A_r' A_r'.tshift) :=
      (TmEq.sigma_fst_beta hFun_ov.1 hFun_ov.2 hfr_Ar' hCoe_Ar').trans hfr_eq_id
    have hSndBeta := TmEq.sigma_snd_beta hFun_ov.1 hFun_ov.2 hfr_Ar' hCoe_Ar'
    have hSndTyEq : TyEq S (α :: .ceq r r' :: φ_u :: Φ) Γ
        ((isEquivTy A_r'.tshift A_r'.tshift (.var 0)).tsubst1 f_r)
        ((isEquivTy A_r'.tshift A_r'.tshift (.var 0)).tsubst1 (.fst e_α)) :=
      TyEq.tsubst1_cong hA_r'_ov.ctxWf hFun_ov.2 hfr_Ar'
        (TmEq.sigma_fst_beta hFun_ov.1 hFun_ov.2 hfr_Ar' hCoe_Ar').sym
    have hE_r_to_f : TyEq S (α :: .ceq r r' :: φ_u :: Φ) Γ (E_line.dsubst1 r)
        ((isEquivTy A_r'.tshift A_r'.tshift (.var 0)).tsubst1 f_r) := by
      rw [Ty.tsubst1, isEquivTy_tsubst, ty_tshift_tsubst_single]
      exact (hE_r_eq.faceCut hW).trans
        (isEquivTy_cong hA_r'_ov hB_ov (.refl hA_r'_ov) hAr'_eq_B.sym (hf_r_B.faceCut hW) (.refl (hf_r_B.faceCut hW)))
    have hSndEq : TmEq S (α :: .ceq r r' :: φ_u :: Φ) Γ (.snd e_α) (.snd (idEquiv A_r'))
        ((isEquivTy A_r'.tshift A_r'.tshift (.var 0)).tsubst1 (.fst e_α)) :=
      .conv (hSndBeta.trans (.conv hCoe_eq_id hE_r_to_f)) hSndTyEq
    have he_eq_idAr' : TmEq S (α :: .ceq r r' :: φ_u :: Φ) Γ e_α (idEquiv A_r') (equivTy A_r' A_r') :=
      .sigma_eta he_α_Ar' hid_Ar' hFstEq hSndEq
    have hid_eq : TmEq S (α :: .ceq r r' :: φ_u :: Φ) Γ (idEquiv A_r') (idEquiv (.el b)) (equivTy A_r' A_r') :=
      idEquiv_cong hA_r'_ov hAr'_eq_B
    have hFinalTy : TyEq S (α :: .ceq r r' :: φ_u :: Φ) Γ (equivTy A_r' A_r') (equivTy (.el t_split) (.el b)) :=
      equivTy_cong hA_r'_ov hA_r'_ov
        (.el_cong (ht_split_l.sym.faceWeaken fun _ hm => by cases hm with | head => exact .head _ | tail _ h => exact .tail _ (.tail _ h)))
        hAr'_eq_B
    exact .conv (he_eq_idAr'.trans hid_eq) hFinalTy
  have he_split : HasType S (φ_u :: Φ) Γ (.split α e_α (.ceq r r') (idEquiv (.el b)))
      (equivTy (.el t_split) (.el b)) :=
    .split (.head Φ φ_u) (equivTy_tyWf (.el ht_split) (hB_el.faceCons _)) he_α' hidB' he_ov
  exact .cGlue ht_split hb he_split

end Feijoa.Rules
