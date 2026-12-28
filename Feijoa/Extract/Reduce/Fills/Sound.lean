import Feijoa.Rules.Inversion
import Feijoa.Extract.Reduce.Fills.Basic

namespace Feijoa.Extract

open Feijoa.Syntax
open Feijoa.Rules

/-! ## A term equals its version with dropped tubes

If `t` has type `T` and `TmFills D t t'`, then `t ≡ t' : T`, because the two differ only under faces
that cannot hold. So `t'` has type `T` as well. -/

/-- Under the face context `Φ`, a term may differ everywhere if `D` holds. -/
def Drops (D : Prop) {d : Nat} (Φ : FaceCtx d) : Prop := D → CofEntails Φ .cbot

theorem Drops.dshift {D : Prop} {d : Nat} {Φ : FaceCtx d} (h : Drops D Φ) : Drops D Φ.dshift :=
  fun hd => (h hd).dshift

theorem Drops.faceCons {D : Prop} {d : Nat} {Φ : FaceCtx d} {φ : Cof d} (h : Drops D Φ) :
    Drops D (φ :: Φ) := fun hd => (h hd).weaken fun _ hm => .tail _ hm

theorem Drops.branch {D : Prop} {d : Nat} {Φ : FaceCtx d} {φ : Cof d} (h : Drops D Φ) :
    Drops (D ∨ DeadFace φ) (φ :: Φ)
  | .inl hd => h.faceCons hd
  | .inr hφ => hφ.weaken fun _ hm => by cases hm with | head => exact .head _ | tail _ hm => cases hm

theorem Drops.tube {D : Prop} {d : Nat} {Φ : FaceCtx d} {φ : Cof d} (h : Drops D Φ) :
    Drops (D ∨ DeadFace φ) (φ.dshift :: Φ.dshift) := h.branch.dshift

theorem _root_.Feijoa.Rules.HasType.tmEq_dropped {S : Sig} (hSig : SigWf S) {d n : Nat}
    {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {T : Ty d n} (h : HasType S Φ Γ t T)
    (hbot : CofEntails Φ .cbot) : TmEq S Φ Γ t droppedTube T :=
  have hT := h.tyWf hSig
  have ha : HasType S (.cbot :: Φ) Γ .abort T := .abort (.head _ _) (hT.faceCons _)
  .absurd hbot h (.split (.absurd hbot) hT ha ha (.refl (ha.faceCons _)))

theorem TyFills.hasFhcom {D : Prop} {d n : Nat} {A A' : Ty d n} (h : TyFills D A A')
    (hA : A.hasFhcom = true) : A'.hasFhcom = true := by
  cases h with
  | leaf => exact hA
  | unOp | binder => rename_i op _ _ _; cases op <;> first | rfl | cases hA
  | _ => first | rfl | cases hA

set_option maxHeartbeats 800000 in
mutual
  theorem _root_.Feijoa.Rules.TyWf.fills {S : Sig} (hSig : SigWf S) {D : Prop} {d n : Nat}
      {Φ : FaceCtx d} {Γ : Ctx d n} {A A' : Ty d n} (h : TyWf S Φ Γ A) (hD : Drops D Φ)
      (hfill : TyFills D A A') : TyEq S Φ Γ A A' := by
    match h with
    | .empty h => cases hfill; exact .refl (.empty h)
    | .unit h => cases hfill; exact .refl (.unit h)
    | .bool h => cases hfill; exact .refl (.bool h)
    | .nat h => cases hfill; exact .refl (.nat h)
    | .u l h => cases hfill; exact .refl (.u l h)
    | .s1 h => cases hfill; exact .refl (.s1 h)
    | .sum hA hB =>
        cases hfill with
        | sum fA fB =>
            exact .sum (hA.fills hSig hD fA) (hB.fills hSig hD fB)
    | .pi hA hB =>
        cases hfill with
        | binder fA fB =>
            exact .pi hA (hA.fills hSig hD fA) (hB.fills hSig hD fB)
    | .sigma hA hB =>
        cases hfill with
        | binder fA fB =>
            exact .sigma hA (hA.fills hSig hD fA) (hB.fills hSig hD fB)
    | .pathP hA h0 h1 =>
        cases hfill with
        | pathP fA f0 f1 =>
            exact .pathP (hA.fills hSig hD.dshift fA) (h0.fills hSig hD f0) (h1.fills hSig hD f1)
    | .el ha =>
        cases hfill with
        | el fa =>
            exact .el_cong (ha.fills hSig hD fa)
    | .glue hT hB he =>
        cases hfill with
        | glue fT fe fB =>
            exact .glue_cong (.refl _ _) (hT.fills hSig hD.faceCons fT) (hB.fills hSig hD fB)
              (he.fills hSig hD.faceCons fe)
    | .list hA =>
        cases hfill with
        | unOp fA =>
            exact .list (hA.fills hSig hD fA)
    | .susp hA =>
        cases hfill with
        | unOp fA =>
            exact .susp (hA.fills hSig hD fA)
    | .trunc hA =>
        cases hfill with
        | unOp fA =>
            exact .trunc (hA.fills hSig hD fA)
    | .id hA h0 h1 =>
        cases hfill with
        | id fA f0 f1 =>
            exact .id (hA.fills hSig hD fA) (h0.fills hSig hD f0) (h1.fills hSig hD f1)
    | .quot hA hR =>
        cases hfill with
        | quot fA fR =>
            exact .quot hA (hA.fills hSig hD fA) (hR.fills hSig hD fR)
    | .pushout hA hB hC hf hg =>
        cases hfill with
        | pushout fA fB fC ff fg =>
            exact .pushout (hA.fills hSig hD fA) (hB.fills hSig hD fB) (hC.fills hSig hD fC)
              (hf.fills hSig hD ff) (hg.fills hSig hD fg)

  theorem _root_.Feijoa.Rules.HasType.fills {S : Sig} (hSig : SigWf S) {D : Prop} {d n : Nat}
      {Φ : FaceCtx d} {Γ : Ctx d n} {t t' : Tm d n} {T : Ty d n} (h : HasType S Φ Γ t T)
      (hD : Drops D Φ) (hfill : TmFills D t t') : TmEq S Φ Γ t t' T := by
    match h with
    | .conv h hE => exact (h.fills hSig hD hfill).conv hE
    | .var h x =>
        cases hfill with
        | dropped hdrop => exact (HasType.var h x).tmEq_dropped hSig (hD hdrop)
        | _ => exact .refl (.var h x)
    | .const h hc hl =>
        cases hfill with
        | dropped hdrop => exact (HasType.const h hc hl).tmEq_dropped hSig (hD hdrop)
        | _ => exact .refl (.const h hc hl)
    | .tt h =>
        cases hfill with
        | dropped hdrop => exact (HasType.tt h).tmEq_dropped hSig (hD hdrop)
        | _ => exact .refl (.tt h)
    | .true h =>
        cases hfill with
        | dropped hdrop => exact (HasType.true h).tmEq_dropped hSig (hD hdrop)
        | _ => exact .refl (.true h)
    | .false h =>
        cases hfill with
        | dropped hdrop => exact (HasType.false h).tmEq_dropped hSig (hD hdrop)
        | _ => exact .refl (.false h)
    | .zero h =>
        cases hfill with
        | dropped hdrop => exact (HasType.zero h).tmEq_dropped hSig (hD hdrop)
        | _ => exact .refl (.zero h)
    | .natLit k h =>
        cases hfill with
        | dropped hdrop => exact (HasType.natLit k h).tmEq_dropped hSig (hD hdrop)
        | _ => exact .refl (.natLit k h)
    | .abort hbot hA =>
        cases hfill with
        | dropped hdrop => exact (HasType.abort hbot hA).tmEq_dropped hSig (hD hdrop)
        | _ => exact .refl (.abort hbot hA)
    | .cEmpty l h =>
        cases hfill with
        | dropped hdrop => exact (HasType.cEmpty l h).tmEq_dropped hSig (hD hdrop)
        | _ => exact .refl (.cEmpty l h)
    | .cUnit l h =>
        cases hfill with
        | dropped hdrop => exact (HasType.cUnit l h).tmEq_dropped hSig (hD hdrop)
        | _ => exact .refl (.cUnit l h)
    | .cBool l h =>
        cases hfill with
        | dropped hdrop => exact (HasType.cBool l h).tmEq_dropped hSig (hD hdrop)
        | _ => exact .refl (.cBool l h)
    | .cNat l h =>
        cases hfill with
        | dropped hdrop => exact (HasType.cNat l h).tmEq_dropped hSig (hD hdrop)
        | _ => exact .refl (.cNat l h)
    | .cU hl h =>
        cases hfill with
        | dropped hdrop => exact (HasType.cU hl h).tmEq_dropped hSig (hD hdrop)
        | _ => exact .refl (.cU hl h)
    | .nil hA =>
        cases hfill with
        | dropped hdrop => exact (HasType.nil hA).tmEq_dropped hSig (hD hdrop)
        | _ => exact .refl (.nil hA)
    | .base h =>
        cases hfill with
        | dropped hdrop => exact (HasType.base h).tmEq_dropped hSig (hD hdrop)
        | _ => exact .refl (.base h)
    | .loop r h =>
        cases hfill with
        | dropped hdrop => exact (HasType.loop r h).tmEq_dropped hSig (hD hdrop)
        | _ => exact .refl (.loop r h)
    | .cS1 l h =>
        cases hfill with
        | dropped hdrop => exact (HasType.cS1 l h).tmEq_dropped hSig (hD hdrop)
        | _ => exact .refl (.cS1 l h)
    | .north hA =>
        cases hfill with
        | dropped hdrop => exact (HasType.north hA).tmEq_dropped hSig (hD hdrop)
        | _ => exact .refl (.north hA)
    | .south hA =>
        cases hfill with
        | dropped hdrop => exact (HasType.south hA).tmEq_dropped hSig (hD hdrop)
        | _ => exact .refl (.south hA)
    | .emptyRec hC ht =>
        cases hfill with
        | dropped hdrop => exact (HasType.emptyRec hC ht).tmEq_dropped hSig (hD hdrop)
        | emptyRec fC ft =>
            exact .emptyRec_cong (hC.fills hSig hD fC) (ht.fills hSig hD ft)
    | .boolRec hC ht h0 h1 =>
        cases hfill with
        | dropped hdrop => exact (HasType.boolRec hC ht h0 h1).tmEq_dropped hSig (hD hdrop)
        | boolRec fC ft f0 f1 =>
            exact .boolRec_cong (hC.fills hSig hD fC) (ht.fills hSig hD ft) (h0.fills hSig hD f0)
              (h1.fills hSig hD f1)
    | .succ ht =>
        cases hfill with
        | dropped hdrop => exact (HasType.succ ht).tmEq_dropped hSig (hD hdrop)
        | unOp ft =>
            exact .succ_cong (ht.fills hSig hD ft)
    | .natRec hC hz hs ht =>
        cases hfill with
        | dropped hdrop => exact (HasType.natRec hC hz hs ht).tmEq_dropped hSig (hD hdrop)
        | natRec fC fz fs ft =>
            exact .natRec_cong hC (hC.fills hSig hD fC) (hz.fills hSig hD fz) (hs.fills hSig hD fs)
              (ht.fills hSig hD ft)
    | .inl hA hB ht =>
        cases hfill with
        | dropped hdrop => exact (HasType.inl hA hB ht).tmEq_dropped hSig (hD hdrop)
        | unOp ft =>
            exact .inl_cong hA hB (ht.fills hSig hD ft)
    | .inr hA hB ht =>
        cases hfill with
        | dropped hdrop => exact (HasType.inr hA hB ht).tmEq_dropped hSig (hD hdrop)
        | unOp ft =>
            exact .inr_cong hA hB (ht.fills hSig hD ft)
    | .sumRec hA hB hC hu hv ht =>
        cases hfill with
        | dropped hdrop => exact (HasType.sumRec hA hB hC hu hv ht).tmEq_dropped hSig (hD hdrop)
        | sumRec fC fu fv ft =>
            exact .sumRec_cong hA hB (hC.fills hSig hD fC) (hu.fills hSig hD fu)
              (hv.fills hSig hD fv) (ht.fills hSig hD ft)
    | .lam hA ht =>
        cases hfill with
        | dropped hdrop => exact (HasType.lam hA ht).tmEq_dropped hSig (hD hdrop)
        | lam fA ft =>
            exact .lam_cong hA (hA.fills hSig hD fA) (ht.fills hSig hD ft)
    | .app hg hu =>
        cases hfill with
        | dropped hdrop => exact (HasType.app hg hu).tmEq_dropped hSig (hD hdrop)
        | binOp fg fu =>
            exact .app_cong (hg.fills hSig hD fg) (hu.fills hSig hD fu)
    | .pair hA hB ht hu =>
        cases hfill with
        | dropped hdrop => exact (HasType.pair hA hB ht hu).tmEq_dropped hSig (hD hdrop)
        | binOp ft fu =>
            exact .pair_cong hA hB (ht.fills hSig hD ft) (hu.fills hSig hD fu)
    | .fst hp =>
        cases hfill with
        | dropped hdrop => exact (HasType.fst hp).tmEq_dropped hSig (hD hdrop)
        | unOp fp =>
            exact .fst_cong (hp.fills hSig hD fp)
    | .snd hp =>
        cases hfill with
        | dropped hdrop => exact (HasType.snd hp).tmEq_dropped hSig (hD hdrop)
        | unOp fp =>
            exact .snd_cong (hp.fills hSig hD fp)
    | .plam hA ht h0 h1 =>
        cases hfill with
        | dropped hdrop => exact (HasType.plam hA ht h0 h1).tmEq_dropped hSig (hD hdrop)
        | plam ft =>
            exact .plam_cong hA (ht.fills hSig hD.dshift ft) h0 h1
    | .papp hp r =>
        cases hfill with
        | dropped hdrop => exact (HasType.papp hp r).tmEq_dropped hSig (hD hdrop)
        | dim1 fp =>
            exact .papp_cong (hp.fills hSig hD fp) (.refl _)
    | .split hφ hA ht hu htu =>
        cases hfill with
        | dropped hdrop => exact (HasType.split hφ hA ht hu htu).tmEq_dropped hSig (hD hdrop)
        | split ft fu =>
            exact .split_cong hφ hA (.refl _ _) (.refl _ _) (ht.fills hSig hD.branch ft)
              (hu.fills hSig hD.branch fu) htu
    | .com hA ht hb htb =>
        cases hfill with
        | dropped hdrop => exact (HasType.com hA ht hb htb).tmEq_dropped hSig (hD hdrop)
        | com fA ft fb =>
            exact .com_cong (hA.fills hSig hD.dshift fA) (.refl _) (.refl _) (.refl _ _)
              (ht.fills hSig hD.tube ft) (hb.fills hSig hD fb) htb
    | .fhcom hF hA ht hb htb =>
        cases hfill with
        | dropped hdrop => exact (HasType.fhcom hF hA ht hb htb).tmEq_dropped hSig (hD hdrop)
        | fhcom fA ft fb =>
            exact .fhcom_cong hF (fA.hasFhcom hF) (hA.fills hSig hD fA) (.refl _) (.refl _)
              (.refl _ _) (ht.fills hSig hD.tube ft) (hb.fills hSig hD fb) htb
    | .ann hA ht =>
        cases hfill with
        | dropped hdrop => exact (HasType.ann hA ht).tmEq_dropped hSig (hD hdrop)
        | ann ft fA =>
            exact .ann_cong (hA.fills hSig hD fA) (ht.fills hSig hD ft)
    | .cSum ha hb =>
        cases hfill with
        | dropped hdrop => exact (HasType.cSum ha hb).tmEq_dropped hSig (hD hdrop)
        | binOp fa fb =>
            exact .cSum_cong (ha.fills hSig hD fa) (hb.fills hSig hD fb)
    | .cPi ha hb =>
        cases hfill with
        | dropped hdrop => exact (HasType.cPi ha hb).tmEq_dropped hSig (hD hdrop)
        | cBinder fa fb =>
            exact .cPi_cong ha (ha.fills hSig hD fa) (hb.fills hSig hD fb)
    | .cSigma ha hb =>
        cases hfill with
        | dropped hdrop => exact (HasType.cSigma ha hb).tmEq_dropped hSig (hD hdrop)
        | cBinder fa fb =>
            exact .cSigma_cong ha (ha.fills hSig hD fa) (hb.fills hSig hD fb)
    | .cPathP ha h0 h1 =>
        cases hfill with
        | dropped hdrop => exact (HasType.cPathP ha h0 h1).tmEq_dropped hSig (hD hdrop)
        | cPathP fa f0 f1 =>
            exact .cPathP_cong (ha.fills hSig hD.dshift fa) (h0.fills hSig hD f0)
              (h1.fills hSig hD f1)
    | .cGlue ht hb he =>
        cases hfill with
        | dropped hdrop => exact (HasType.cGlue ht hb he).tmEq_dropped hSig (hD hdrop)
        | cGlue ft fe fb =>
            exact .cGlue_cong (.refl _ _) (ht.fills hSig hD.faceCons ft) (hb.fills hSig hD fb)
              (he.fills hSig hD.faceCons fe)
    | .lift ha =>
        cases hfill with
        | dropped hdrop => exact (HasType.lift ha).tmEq_dropped hSig (hD hdrop)
        | unOp fa =>
            exact .lift_cong (ha.fills hSig hD fa)
    | .glueTm hT hB he ht ha hta =>
        cases hfill with
        | dropped hdrop => exact (HasType.glueTm hT hB he ht ha hta).tmEq_dropped hSig (hD hdrop)
        | glueTm fT fe fB ft fa =>
            exact .glueTm_cong (.refl _ _) (hT.fills hSig hD.faceCons fT) (hB.fills hSig hD fB)
              (he.fills hSig hD.faceCons fe) (ht.fills hSig hD.faceCons ft) (ha.fills hSig hD fa)
              hta
    | .unglue hT hB he hg =>
        cases hfill with
        | dropped hdrop => exact (HasType.unglue hT hB he hg).tmEq_dropped hSig (hD hdrop)
        | unglue fe fB fg =>
            exact .unglue_cong (.refl _ _) hT (hB.fills hSig hD fB) (he.fills hSig hD.faceCons fe)
              (hg.fills hSig hD fg)
    | .cons hh ht =>
        cases hfill with
        | dropped hdrop => exact (HasType.cons hh ht).tmEq_dropped hSig (hD hdrop)
        | binOp fh ft =>
            exact .cons_cong (hh.fills hSig hD fh) (ht.fills hSig hD ft)
    | .listRec hA hC hz hc hx =>
        cases hfill with
        | dropped hdrop => exact (HasType.listRec hA hC hz hc hx).tmEq_dropped hSig (hD hdrop)
        | listRec fC fz fc fx =>
            exact .listRec_cong hA hC (hC.fills hSig hD fC) (hz.fills hSig hD fz)
              (hc.fills hSig hD fc) (hx.fills hSig hD fx)
    | .cList ha =>
        cases hfill with
        | dropped hdrop => exact (HasType.cList ha).tmEq_dropped hSig (hD hdrop)
        | unOp fa =>
            exact .cList_cong (ha.fills hSig hD fa)
    | .s1Rec hC hb hl h0 h1 hx =>
        cases hfill with
        | dropped hdrop => exact (HasType.s1Rec hC hb hl h0 h1 hx).tmEq_dropped hSig (hD hdrop)
        | s1Rec fC fb fl fx =>
            exact .s1Rec_cong hC (hC.fills hSig hD fC) (hb.fills hSig hD fb)
              (hl.fills hSig hD.dshift fl) h0 h1 (hx.fills hSig hD fx)
    | .merid r ha =>
        cases hfill with
        | dropped hdrop => exact (HasType.merid r ha).tmEq_dropped hSig (hD hdrop)
        | dim1 fa =>
            exact .merid_cong (ha.fills hSig hD fa) (.refl _)
    | .suspRec hA hC hn hs hm h0 h1 hx =>
        cases hfill with
        | dropped hdrop => exact (HasType.suspRec hA hC hn hs hm h0 h1 hx).tmEq_dropped hSig (hD hdrop)
        | suspRec fC fn fs fm fx =>
            exact .suspRec_cong hA hC (hC.fills hSig hD fC) (hn.fills hSig hD fn)
              (hs.fills hSig hD fs) (hm.fills hSig hD.dshift fm) h0 h1 (hx.fills hSig hD fx)
    | .coeSusp hA hb =>
        cases hfill with
        | dropped hdrop => exact (HasType.coeSusp hA hb).tmEq_dropped hSig (hD hdrop)
        | coeHit fL fb =>
            cases fL with
            | unOp fA =>
                exact .coeSusp_cong (hA.fills hSig hD.dshift fA) (.refl _) (.refl _)
                  (hb.fills hSig hD fb)
    | .cSusp ha =>
        cases hfill with
        | dropped hdrop => exact (HasType.cSusp ha).tmEq_dropped hSig (hD hdrop)
        | unOp fa =>
            exact .cSusp_cong (ha.fills hSig hD fa)
    | .inTrunc ha =>
        cases hfill with
        | dropped hdrop => exact (HasType.inTrunc ha).tmEq_dropped hSig (hD hdrop)
        | unOp fa =>
            exact .inTrunc_cong (ha.fills hSig hD fa)
    | .squash r hx hy =>
        cases hfill with
        | dropped hdrop => exact (HasType.squash r hx hy).tmEq_dropped hSig (hD hdrop)
        | squash fx fy =>
            exact .squash_cong (hx.fills hSig hD fx) (hy.fills hSig hD fy) (.refl _)
    | .truncRec hA hC hf' hsq hx =>
        cases hfill with
        | dropped hdrop => exact (HasType.truncRec hA hC hf' hsq hx).tmEq_dropped hSig (hD hdrop)
        | truncRec fC ff fsq fx =>
            exact .truncRec_cong hA hC (hC.fills hSig hD fC) (hf'.fills hSig hD ff)
              (hsq.fills hSig hD fsq) (hx.fills hSig hD fx)
    | .coeTrunc hA hb =>
        cases hfill with
        | dropped hdrop => exact (HasType.coeTrunc hA hb).tmEq_dropped hSig (hD hdrop)
        | coeHit fL fb =>
            cases fL with
            | unOp fA =>
                exact .coeTrunc_cong (hA.fills hSig hD.dshift fA) (.refl _) (.refl _)
                  (hb.fills hSig hD fb)
    | .cTrunc ha =>
        cases hfill with
        | dropped hdrop => exact (HasType.cTrunc ha).tmEq_dropped hSig (hD hdrop)
        | unOp fa =>
            exact .cTrunc_cong (ha.fills hSig hD fa)
    | .idIn hA h0 h1 hp hpa =>
        cases hfill with
        | dropped hdrop => exact (HasType.idIn hA h0 h1 hp hpa).tmEq_dropped hSig (hD hdrop)
        | idIn fp =>
            exact .idIn_cong hA h0 h1 (.refl _ _) (hp.fills hSig hD fp) hpa
    | .idRec hA h0 hC hd he =>
        cases hfill with
        | dropped hdrop => exact (HasType.idRec hA h0 hC hd he).tmEq_dropped hSig (hD hdrop)
        | idRec fA f0 fC fd fe =>
            exact .idRec_cong hA (hA.fills hSig hD fA) h0 (h0.fills hSig hD f0) hC
              (hC.fills hSig hD fC) (hd.fills hSig hD fd) (he.fills hSig hD fe)
    | .coeId hA h0 h1 hb =>
        cases hfill with
        | dropped hdrop => exact (HasType.coeId hA h0 h1 hb).tmEq_dropped hSig (hD hdrop)
        | coeHit fL fb =>
            cases fL with
            | id fA f0 f1 =>
                exact .coeId_cong (hA.fills hSig hD.dshift fA) (h0.fills hSig hD.dshift f0)
                  (h1.fills hSig hD.dshift f1) (.refl _) (.refl _) (hb.fills hSig hD fb)
    | .cId ha h0 h1 =>
        cases hfill with
        | dropped hdrop => exact (HasType.cId ha h0 h1).tmEq_dropped hSig (hD hdrop)
        | cId fa f0 f1 =>
            exact .cId_cong (ha.fills hSig hD fa) (h0.fills hSig hD f0) (h1.fills hSig hD f1)
    | .quotIn hA hR ha =>
        cases hfill with
        | dropped hdrop => exact (HasType.quotIn hA hR ha).tmEq_dropped hSig (hD hdrop)
        | unOp fa =>
            exact .quotIn_cong hA hR (ha.fills hSig hD fa)
    | .quotEq r hA hR h0 h1 hr =>
        cases hfill with
        | dropped hdrop => exact (HasType.quotEq r hA hR h0 h1 hr).tmEq_dropped hSig (hD hdrop)
        | triDim1 f0 f1 fr =>
            exact .quotEq_cong hA hR (h0.fills hSig hD f0) (h1.fills hSig hD f1)
              (hr.fills hSig hD fr) (.refl _)
    | .quotTrunc r s hx hy hp hq =>
        cases hfill with
        | dropped hdrop => exact (HasType.quotTrunc r s hx hy hp hq).tmEq_dropped hSig (hD hdrop)
        | quotTrunc fx fy fp fq =>
            exact .quotTrunc_cong (hx.fills hSig hD fx) (hy.fills hSig hD fy) (hp.fills hSig hD fp)
              (hq.fills hSig hD fq) (.refl _) (.refl _)
    | .quotRec hA hR hC hf' he ht hx =>
        cases hfill with
        | dropped hdrop => exact (HasType.quotRec hA hR hC hf' he ht hx).tmEq_dropped hSig (hD hdrop)
        | quotRec fC ff fe ft fx =>
            exact .quotRec_cong hA hR hC (hC.fills hSig hD fC) (hf'.fills hSig hD ff)
              (he.fills hSig hD fe) (ht.fills hSig hD ft) (hx.fills hSig hD fx)
    | .coeQuot hA hR hb =>
        cases hfill with
        | dropped hdrop => exact (HasType.coeQuot hA hR hb).tmEq_dropped hSig (hD hdrop)
        | coeHit fL fb =>
            cases fL with
            | quot fA fR =>
                exact .coeQuot_cong hA (hA.fills hSig hD.dshift fA) (hR.fills hSig hD.dshift fR)
                  (.refl _) (.refl _) (hb.fills hSig hD fb)
    | .cQuot ha hr =>
        cases hfill with
        | dropped hdrop => exact (HasType.cQuot ha hr).tmEq_dropped hSig (hD hdrop)
        | cQuot fa fr =>
            exact .cQuot_cong ha (ha.fills hSig hD fa) (hr.fills hSig hD fr)
    | .inlP hA hB hC hf' hg ha =>
        cases hfill with
        | dropped hdrop => exact (HasType.inlP hA hB hC hf' hg ha).tmEq_dropped hSig (hD hdrop)
        | unOp fa =>
            exact .inlP_cong hA hB hC hf' hg (ha.fills hSig hD fa)
    | .inrP hA hB hC hf' hg ha =>
        cases hfill with
        | dropped hdrop => exact (HasType.inrP hA hB hC hf' hg ha).tmEq_dropped hSig (hD hdrop)
        | unOp fa =>
            exact .inrP_cong hA hB hC hf' hg (ha.fills hSig hD fa)
    | .glueP r hA hB hC hf' hg hc =>
        cases hfill with
        | dropped hdrop => exact (HasType.glueP r hA hB hC hf' hg hc).tmEq_dropped hSig (hD hdrop)
        | triDim1 ff fg fc =>
            exact .glueP_cong hA hB hC (hf'.fills hSig hD ff) (hg.fills hSig hD fg)
              (hc.fills hSig hD fc) (.refl _)
    | .pushoutRec hA hB hC hf' hg hM hl hr hm h0 h1 hx =>
        cases hfill with
        | dropped hdrop => exact (HasType.pushoutRec hA hB hC hf' hg hM hl hr hm h0 h1 hx).tmEq_dropped hSig (hD hdrop)
        | pushoutRec fM fl fr fm fx =>
            exact .pushoutRec_cong hA hB hC hf' hg hM (hM.fills hSig hD fM) (hl.fills hSig hD fl)
              (hr.fills hSig hD fr) (hm.fills hSig hD.dshift fm) h0 h1 (hx.fills hSig hD fx)
    | .coePushout hA hB hC hf' hg hb =>
        cases hfill with
        | dropped hdrop => exact (HasType.coePushout hA hB hC hf' hg hb).tmEq_dropped hSig (hD hdrop)
        | coeHit fL fb =>
            cases fL with
            | pushout fA fB fC ff fg =>
                exact .coePushout_cong (hA.fills hSig hD.dshift fA) (hB.fills hSig hD.dshift fB)
                  (hC.fills hSig hD.dshift fC) (hf'.fills hSig hD.dshift ff)
                  (hg.fills hSig hD.dshift fg) (.refl _) (.refl _) (hb.fills hSig hD fb)
    | .cPushout ha hb hc hf' hg =>
        cases hfill with
        | dropped hdrop => exact (HasType.cPushout ha hb hc hf' hg).tmEq_dropped hSig (hD hdrop)
        | cPushout fa fb fc ff fg =>
            exact .cPushout_cong (ha.fills hSig hD fa) (hb.fills hSig hD fb) (hc.fills hSig hD fc)
              (hf'.fills hSig hD ff) (hg.fills hSig hD fg)
end

/-- `TyWf.fills` for terms whose tubes are dropped only on faces that cannot hold. -/
theorem _root_.Feijoa.Rules.TyWf.fills_closed {S : Sig} (hSig : SigWf S) {d n : Nat}
    {Φ : FaceCtx d} {Γ : Ctx d n} {A A' : Ty d n} (h : TyWf S Φ Γ A) (hfill : TyFills False A A') :
    TyEq S Φ Γ A A' := h.fills hSig (fun h => h.elim) hfill

/-- `HasType.fills` for terms whose tubes are dropped only on faces that cannot hold. -/
theorem _root_.Feijoa.Rules.HasType.fills_closed {S : Sig} (hSig : SigWf S) {d n : Nat}
    {Φ : FaceCtx d} {Γ : Ctx d n} {t t' : Tm d n} {T : Ty d n} (h : HasType S Φ Γ t T)
    (hfill : TmFills False t t') : TmEq S Φ Γ t t' T := h.fills hSig (fun h => h.elim) hfill

end Feijoa.Extract
