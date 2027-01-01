import Feijoa.Kernel.Conv.RenameLevels
import Feijoa.Kernel.Conv.RenameNeut

/-!
# Renaming in the comparison of terms (`Feijoa.Kernel.Conv.RenameTm`)

The steps of the comparison of two terms at a type, and the three theorems for the whole comparison.
-/

namespace Feijoa.Kernel

open Feijoa.Syntax

variable [cmp : GlueCmp] {cty : ConvTyFn} {ctm : ConvTmFn} {cneut : ConvNeutFn}
variable {d m n : Nat} {ρ : TRen m n} {Δ : Ctx d m} {Γ : Ctx d n}

/-- Read a level on both sides. Without one, the terms are compared as neutral terms (`hn`). -/
local macro "level" hc:ident h:term:max hn:ident : tactic => `(tactic| (
  refine then_same (inferCodeLvl_tren $hc $h _ _ _ rfl) fun l => ?_
  cases l
  · exact $hn
  dsimp only))

/-- The comparisons under a condition. -/
local macro "under_if" hC:ident h:ident : tactic => `(tactic| (split <;> first | rfl | (same_calls $hC $h; done)))

/-- One of: the terms are compared as neutral terms, the answer is known, or parts are compared. -/
local macro "canon" hn:ident hC:ident h:ident : tactic => `(tactic| first | exact $hn | rfl | (same_calls $hC $h; done) | under_if $hC $h)

private theorem canonU_tren (hc : cmp.head = .terms) (hC : CallsOk cty ctm cneut) (h : Renames ρ Δ Γ) (fuel : Nat) (S : Sig)
    (Φ : FaceCtx d) (t u : Tm d n) (l : Lvl) :
    convTmCanonCore fuel S ctm cneut Φ Δ (t.tren ρ) (u.tren ρ) (.u l) = convTmCanonCore fuel S ctm cneut Φ Γ t u (.u l) := by
  have hn := neutBool_tren hC h Φ t u
  cases t with
  | leaf a => cases u with
    | leaf b => cases a <;> cases b <;> canon hn hC h
    | _ => cases a <;> exact hn
  | unOp op a => cases u with
    | unOp op' b =>
        cases op with
        | lift => cases op' with
          | lift =>
              cases l with
              | succ l => same_calls hC h
              | _ =>
                  level hc h hn
                  level hc h hn
                  under_if hC h
          | _ => exact hn
        | cList | cTrunc => cases op' <;> canon hn hC h
        | _ => exact hn
    | _ => cases op <;> exact hn
  | binOp op a a' => cases u with
    | binOp op' b b' =>
        cases op with
        | cSum => cases op' with
          | cSum =>
              level hc h hn
              level hc h hn
              level hc h hn
              level hc h hn
              under_if hC h
          | _ => exact hn
        | _ => exact hn
    | _ => cases op <;> exact hn
  | cBinder op a a' => cases u with
    | cBinder op' b b' =>
        cases op <;> cases op' <;> first
          | exact hn
          | (level hc h hn
             level hc h hn
             level hc (h.snoc (.el a)) hn
             level hc (h.snoc (.el b)) hn
             under_if hC h)
    | _ => cases op <;> exact hn
  | cPathP a a0 a1 => cases u with
    | cPathP b b0 b1 => simp only [Tm.tren, convTmCanonCore]; same_calls hC h
    | _ => exact hn
  | cGlue φ1 t1 e1 b1 => cases u with
    | cGlue φ2 t2 e2 b2 => show (if _ then _ else _ : CheckOutcome Bool) = (if _ then _ else _); under_if hC h
    | _ => exact hn
  | cId a a0 a1 => cases u with
    | cId b b0 b1 => simp only [Tm.tren, convTmCanonCore]; same_calls hC h
    | _ => exact hn
  | cQuot a r => cases u with
    | cQuot b s =>
        level hc h hn
        level hc h hn
        level hc ((h.snoc (.el a)).snoc_eq (A := (Ty.el a).tshiftFast) (by rename_in)) hn
        level hc ((h.snoc (.el b)).snoc_eq (A := (Ty.el b).tshiftFast) (by rename_in)) hn
        under_if hC h
    | _ => exact hn
  | cPushout a b c f g => cases u with
    | cPushout _ _ _ _ _ =>
        level hc h hn
        level hc h hn
        level hc h hn
        level hc h hn
        level hc h hn
        level hc h hn
        under_if hC h
    | _ => exact hn
  | _ => exact hn

private theorem canonNat_tren (hC : CallsOk cty ctm cneut) (h : Renames ρ Δ Γ) (fuel : Nat) (S : Sig) (Φ : FaceCtx d) (t u : Tm d n) :
    convTmCanonCore fuel S ctm cneut Φ Δ (t.tren ρ) (u.tren ρ) .nat = convTmCanonCore fuel S ctm cneut Φ Γ t u .nat := by
  have hn := neutBool_tren hC h Φ t u
  simp only [convTmCanonCore, natCanon_tren]
  cases natCanon t with
  | leaf a => cases natCanon u with
    | leaf b => cases a <;> cases b <;> first | exact hn | rfl
    | _ => cases a <;> exact hn
  | unOp op a => cases natCanon u with
    | unOp op' b => cases op <;> cases op' <;> first | exact hn | (same_calls hC h; done)
    | _ => cases op <;> exact hn
  | _ => exact hn

private theorem canonList_tren (hC : CallsOk cty ctm cneut) (h : Renames ρ Δ Γ) (fuel : Nat) (S : Sig) (Φ : FaceCtx d) (t u : Tm d n)
    (A : Ty d n) :
    convTmCanonCore fuel S ctm cneut Φ Δ (t.tren ρ) (u.tren ρ) (Ty.tren ρ (.list A)) = convTmCanonCore fuel S ctm cneut Φ Γ t u (.list A) := by
  have hn := neutBool_tren hC h Φ t u
  cases t with
    | leaf a => cases u with
      | leaf b => cases a <;> cases b <;> first | exact hn | rfl
      | _ => cases a <;> exact hn
    | binOp op a a' => cases u with
      | binOp op' b b' => cases op <;> cases op' <;> first | exact hn | (simp only [Tm.tren, Ty.tren, convTmCanonCore]; same_calls hC h; done)
      | _ => cases op <;> exact hn
    | _ => exact hn

private theorem canonTrunc_tren (hC : CallsOk cty ctm cneut) (h : Renames ρ Δ Γ) (fuel : Nat) (S : Sig) (Φ : FaceCtx d) (t u : Tm d n)
    (A : Ty d n) :
    convTmCanonCore fuel S ctm cneut Φ Δ (t.tren ρ) (u.tren ρ) (Ty.tren ρ (.trunc A)) = convTmCanonCore fuel S ctm cneut Φ Γ t u (.trunc A) := by
  have hn := neutBool_tren hC h Φ t u
  cases t with
    | unOp op a => cases u with
      | unOp op' b => cases op <;> cases op' <;> first | exact hn | (same_calls hC h; done)
      | _ => cases op <;> exact hn
    | squash _ _ _ => cases u with
      | squash _ _ _ => show (if _ then _ else _ : CheckOutcome Bool) = (if _ then _ else _); under_if hC h
      | _ => exact hn
    | _ => exact hn

private theorem canonSum_tren (hC : CallsOk cty ctm cneut) (h : Renames ρ Δ Γ) (fuel : Nat) (S : Sig) (Φ : FaceCtx d) (t u : Tm d n)
    (A B : Ty d n) :
    convTmCanonCore fuel S ctm cneut Φ Δ (t.tren ρ) (u.tren ρ) (Ty.tren ρ (.sum A B)) = convTmCanonCore fuel S ctm cneut Φ Γ t u (.sum A B) := by
  have hn := neutBool_tren hC h Φ t u
  cases t with
    | unOp op a => cases u with
      | unOp op' b => cases op <;> cases op' <;> first | exact hn | (same_calls hC h; done)
      | _ => cases op <;> exact hn
    | _ => exact hn

private theorem canonId_tren (hC : CallsOk cty ctm cneut) (h : Renames ρ Δ Γ) (fuel : Nat) (S : Sig) (Φ : FaceCtx d) (t u : Tm d n)
    (A : Ty d n) (a b : Tm d n) :
    convTmCanonCore fuel S ctm cneut Φ Δ (t.tren ρ) (u.tren ρ) (Ty.tren ρ (.id A a b)) = convTmCanonCore fuel S ctm cneut Φ Γ t u (.id A a b) := by
  have hn := neutBool_tren hC h Φ t u
  cases t with
    | idIn φ p => cases u with
      | idIn φ' p' => show (if _ then _ else _ : CheckOutcome Bool) = (if _ then _ else _); under_if hC h
      | _ => exact hn
    | _ => exact hn

private theorem canonQuot_tren (hC : CallsOk cty ctm cneut) (h : Renames ρ Δ Γ) (fuel : Nat) (S : Sig) (Φ : FaceCtx d) (t u : Tm d n)
    (A : Ty d n) (R : Ty d (n + 2)) :
    convTmCanonCore fuel S ctm cneut Φ Δ (t.tren ρ) (u.tren ρ) (Ty.tren ρ (.quot A R)) = convTmCanonCore fuel S ctm cneut Φ Γ t u (.quot A R) := by
  have hn := neutBool_tren hC h Φ t u
  cases t with
    | unOp op a => cases u with
      | unOp op' b => cases op <;> cases op' <;> first | exact hn | (same_calls hC h; done)
      | _ => cases op <;> exact hn
    | triDim1 op _ _ _ _ => cases u with
      | triDim1 op' _ _ _ _ => cases op <;> cases op' <;> first
        | exact hn
        | (show (if _ then _ else _ : CheckOutcome Bool) = (if _ then _ else _); under_if hC h; done)
      | _ => cases op <;> exact hn
    | quotTrunc _ _ _ _ _ _ => cases u with
      | quotTrunc _ _ _ _ _ _ => show (if _ then _ else _ : CheckOutcome Bool) = (if _ then _ else _); under_if hC h
      | _ => exact hn
    | _ => exact hn

private theorem canonPushout_tren (hC : CallsOk cty ctm cneut) (h : Renames ρ Δ Γ) (fuel : Nat) (S : Sig) (Φ : FaceCtx d) (t u : Tm d n)
    (A B C : Ty d n) (f g : Tm d n) :
    convTmCanonCore fuel S ctm cneut Φ Δ (t.tren ρ) (u.tren ρ) (Ty.tren ρ (.pushout A B C f g)) = convTmCanonCore fuel S ctm cneut Φ Γ t u (.pushout A B C f g) := by
  have hn := neutBool_tren hC h Φ t u
  cases t with
    | unOp op a => cases u with
      | unOp op' b => cases op <;> cases op' <;> first | exact hn | (same_calls hC h; done)
      | _ => cases op <;> exact hn
    | triDim1 op _ _ _ _ => cases u with
      | triDim1 op' _ _ _ _ => cases op <;> cases op' <;> first
        | exact hn
        | (show (if _ then _ else _ : CheckOutcome Bool) = (if _ then _ else _); under_if hC h; done)
      | _ => cases op <;> exact hn
    | _ => exact hn

private theorem canon_tren (hc : cmp.head = .terms) (hC : CallsOk cty ctm cneut) (h : Renames ρ Δ Γ) (fuel : Nat) (S : Sig)
    (Φ : FaceCtx d) (t u : Tm d n) (A : Ty d n) :
    convTmCanonCore fuel S ctm cneut Φ Δ (t.tren ρ) (u.tren ρ) (A.tren ρ) = convTmCanonCore fuel S ctm cneut Φ Γ t u A := by
  have hn := neutBool_tren hC h Φ t u
  cases A with
  | leaf k => cases k with
    | u l => exact canonU_tren hc hC h fuel S Φ t u l
    | nat => exact canonNat_tren hC h fuel S Φ t u
    | bool => cases t with
      | leaf a => cases u with
        | leaf b => cases a <;> cases b <;> first | exact hn | rfl
        | _ => cases a <;> exact hn
      | _ => exact hn
    | s1 => cases t with
      | leaf a => cases u with
        | leaf b => cases a <;> cases b <;> first | exact hn | rfl
        | _ => cases a <;> exact hn
      | loop r => cases u with
        | loop r' => rfl
        | _ => exact hn
      | _ => exact hn
    | _ => exact hn
  | unOp op A => cases op with
    | list => exact canonList_tren hC h fuel S Φ t u A
    | trunc => exact canonTrunc_tren hC h fuel S Φ t u A
  | sum A B => exact canonSum_tren hC h fuel S Φ t u A B
  | id A a b => exact canonId_tren hC h fuel S Φ t u A a b
  | quot A R => exact canonQuot_tren hC h fuel S Φ t u A R
  | pushout A B C f g => exact canonPushout_tren hC h fuel S Φ t u A B C f g
  | binder op _ _ => cases op <;> exact hn
  | _ => exact hn

private theorem convTmCanon_tren (hc : cmp.head = .terms) (hC : CallsOk cty ctm cneut) (h : Renames ρ Δ Γ) (fuel : Nat) (S : Sig)
    (Φ : FaceCtx d) (t u : Tm d n) (A : Ty d n) :
    convTmCanon fuel S ctm cneut Φ Δ (t.tren ρ) (u.tren ρ) (A.tren ρ) = convTmCanon fuel S ctm cneut Φ Γ t u A := by
  have core := canon_tren hc hC h fuel S Φ t u A
  simp only [convTmCanon, h.tm_inj]
  split
  · rfl
  · cases t with
    | split _ _ _ _ => show (convAnd _ _ : CheckOutcome Bool) = convAnd _ _; same_calls hC h
    | _ => cases u with
      | split _ _ _ _ => show (convAnd _ _ : CheckOutcome Bool) = convAnd _ _; same_calls hC h
      | _ => exact core

private theorem convTmLazy_tren (hc : cmp.head = .terms) (hC : CallsOk cty ctm cneut) (h : Renames ρ Δ Γ) (fuel : Nat) (S : Sig)
    (Φ : FaceCtx d) (t u : Tm d n) (A : Ty d n) :
    convTmLazy fuel S ctm cneut Φ Δ (t.tren ρ) (u.tren ρ) (A.tren ρ) = convTmLazy fuel S ctm cneut Φ Γ t u A := by
  refine CheckOutcome.bind_same (headTm_tren hc h fuel false S Φ t) fun t1 =>
    CheckOutcome.bind_same (headTm_tren hc h fuel false S Φ u) fun u1 => ?_
  simp only [h.tm_inj]
  split
  · rfl
  · exact CheckOutcome.bind_same (headTm_tren hc h fuel true S Φ t1) fun t2 =>
      CheckOutcome.bind_same (headTm_tren hc h fuel true S Φ u1) fun u2 => convTmCanon_tren hc hC h fuel S Φ t2 u2 A

omit cmp in
private theorem hasLitArg_tren (ρ : TRen m n) : ∀ t : Tm d n, hasLitArg (t.tren ρ) = hasLitArg t
  | .natLit _ => rfl
  | .succ t => hasLitArg_tren ρ t
  | .ann t _ => hasLitArg_tren ρ t
  | .app f a => congr (congrArg or (hasLitArg_tren ρ f)) (hasLitArg_tren ρ a)
  | .natRec _ z _ m => congr (congrArg or (hasLitArg_tren ρ z)) (hasLitArg_tren ρ m)
  | .var _ | .const _ _ | .tt | .true | .false | .zero | .nil | .base | .abort | .cEmpty _ | .cUnit _ | .cBool _
  | .cNat _ | .cS1 _ | .cU _ _ | .fst _ | .snd _ | .inl _ | .inr _ | .inTrunc _ | .cTrunc _ | .cList _ | .lift _
  | .quotIn _ | .inlP _ | .inrP _ | .pair _ _ | .cons _ _ | .cSum _ _ | .cPi _ _ | .cSigma _ _ | .papp _ _
  | .quotEq _ _ _ _ | .glueP _ _ _ _ | .coeHit _ _ _ _ | .emptyRec _ _ | .boolRec _ _ _ _ | .sumRec _ _ _ _
  | .lam _ _ | .plam _ | .split _ _ _ _ | .com _ _ _ _ _ _ | .fhcom _ _ _ _ _ _ | .cPathP _ _ _ | .cGlue _ _ _ _
  | .glueTm _ _ _ _ _ _ | .unglue _ _ _ _ | .listRec _ _ _ _ | .loop _ | .s1Rec _ _ _ _ | .squash _ _ _
  | .truncRec _ _ _ _ | .idIn _ _ | .idRec _ _ _ _ _ | .cId _ _ _ | .quotTrunc _ _ _ _ _ _ | .quotRec _ _ _ _ _
  | .cQuot _ _ | .pushoutRec _ _ _ _ _ | .cPushout _ _ _ _ _ => rfl

private theorem convNatLit_tren (hc : cmp.head = .terms) (h : Renames ρ Δ Γ) (fuel : Nat) (S : Sig) (Φ : FaceCtx d) (t u : Tm d n)
    {k k' : Unit → CheckOutcome Bool} (hk : k' () = k ()) :
    convNatLit fuel S Φ Δ (t.tren ρ) (u.tren ρ) k' = convNatLit fuel S Φ Γ t u k := by
  simp only [convNatLit, hasLitArg_tren]
  split
  · refine then_same (evalNatLit_tren hc h fuel S Φ t) fun a => ?_
    cases a with
    | none => exact hk
    | some a =>
        refine then_same (evalNatLit_tren hc h fuel S Φ u) fun b => ?_
        cases b with
        | none => exact hk
        | some b => rfl
  · exact hk

private theorem convTmDirectCore_tren (hc : cmp.head = .terms) (hC : CallsOk cty ctm cneut) (h : Renames ρ Δ Γ) (fuel : Nat) (S : Sig)
    (Φ : FaceCtx d) (t u : Tm d n) (A : Ty d n) :
    convTmDirectCore fuel S ctm cneut Φ Δ (t.tren ρ) (u.tren ρ) (A.tren ρ) = convTmDirectCore fuel S ctm cneut Φ Γ t u A := by
  refine CheckOutcome.bind_same (headTy_tren hc h fuel S Φ A) fun A => ?_
  have lazy := convTmLazy_tren hc hC h fuel S Φ t u A
  cases A with
  | leaf k => cases k with
    | unit => rfl
    | nat => exact convNatLit_tren hc h fuel S Φ t u lazy
    | _ => exact lazy
  | unOp op _ => cases op <;> exact lazy
  | binder op _ _ => cases op <;> same_calls hC h
  | pathP _ _ _ => same_calls hC h
  | glue _ _ _ _ => same_calls hC h
  | _ => exact lazy

private theorem convTmDirect_tren (hc : cmp.head = .terms) (hC : CallsOk cty ctm cneut) {cty' : ConvTyFn} {ctm' : ConvTmFn}
    {cneut' : ConvNeutFn} (hC' : CallsOk cty' ctm' cneut') (h : Renames ρ Δ Γ) (fast : Bool) (fuel : Nat) (S : Sig)
    (Φ : FaceCtx d) (t u : Tm d n) (A : Ty d n) :
    convTmDirect fast fuel S ctm ctm' cneut cneut' Φ Δ (t.tren ρ) (u.tren ρ) (A.tren ρ) =
      convTmDirect fast fuel S ctm ctm' cneut cneut' Φ Γ t u A := by
  have core := convTmDirectCore_tren hc hC h fuel S Φ (stripLazyHead Φ t) (stripLazyHead Φ u) A
  simp only [convTmDirect, stripLazyHead_tren, h.tm_inj, sameFastHead_tren h.back, neutBool_tren hC h,
    convTmDirectCore_tren hc hC' h, unfoldConstHeadOnce_tren]
  split
  · rfl
  · split
    · rfl
    · cases unfoldConstHeadOnce S (stripLazyHead Φ t) with
      | none => exact core
      | some p => cases unfoldConstHeadOnce S (stripLazyHead Φ u) with
        | none => exact core
        | some q =>
            simp only [Option.map]
            split
            · exact hC.tm h Φ rfl rfl rfl
            · split
              · exact hC.tm h Φ rfl rfl rfl
              · exact core

private theorem convTmStep_tren (hc : cmp.head = .terms) (hC : CallsOk cty ctm cneut) {cty' : ConvTyFn} {ctm' : ConvTmFn}
    {cneut' : ConvNeutFn} (hC' : CallsOk cty' ctm' cneut') (h : Renames ρ Δ Γ) (fast : Bool) (fuel : Nat) (S : Sig)
    (Φ : FaceCtx d) (t u : Tm d n) (A : Ty d n) :
    convTmStep fast fuel S ctm ctm' cneut cneut' Φ Δ (t.tren ρ) (u.tren ρ) (A.tren ρ) =
      convTmStep fast fuel S ctm ctm' cneut cneut' Φ Γ t u A := by
  simp only [convTmStep, h.tm_inj, convTmDirect_tren hc hC hC' h]
  split
  · rfl
  · split
    · rfl
    · refine branches_same (fun θ => ?_) _
      refine hC.tm (ρ := ρ) ?_ _ (by rename_in) (by rename_in) (by rename_in)
      rw [Ctx.dsubstFast_eq, Ctx.dsubstFast_eq]
      exact h.dsubst _

/-! ## The whole comparison -/

/-- Renaming the variables of a question one to one, with their types, doesn't change the answer. For neutral
    terms the answer is a type, which is renamed. -/
theorem conv_tren (hc : cmp.head = .terms) (S : Sig) : ∀ (fuel : Nat) (fast : Bool),
    CallsOk (fun Φ Γ A B => convTyWith fast fuel S Φ Γ A B) (fun Φ Γ t u A => convTmWith fast fuel S Φ Γ t u A)
      (fun Φ Γ t u => convNeutWith fast fuel S Φ Γ t u)
  | 0, _ => ⟨fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl⟩
  | fuel + 1, fast => by
      have ih := conv_tren hc S fuel fast
      have ih' := conv_tren hc S fuel false
      refine ⟨fun h Φ A B A' B' hA hB => ?_, fun h Φ t u A t' u' A' ht hu hA => ?_, fun h Φ t u t' u' ht hu => ?_⟩
      · subst hA hB; exact convTyStep_tren hc ih ih' h fast fuel S Φ A B
      · subst ht hu hA; exact convTmStep_tren hc ih ih' h fast fuel S Φ t u A
      · subst ht hu; exact convNeutStep_tren hc ih h fuel S Φ t u

end Feijoa.Kernel
