import Feijoa.Kernel.Conv.Rename

/-!
# Renaming in the comparison of neutral terms (`Feijoa.Kernel.Conv.RenameNeut`)

One step of the comparison of two neutral terms gives the renamed type for the renamed terms.
-/

namespace Feijoa.Kernel

open Feijoa.Syntax

variable {cty : ConvTyFn} {ctm : ConvTmFn} {cneut : ConvNeutFn}
variable {d m n : Nat} {ρ : TRen m n} {Δ : Ctx d m} {Γ : Ctx d n}

/-- What a step answers after its checks. -/
private theorem answer_tren {c c' : CheckOutcome Bool} {T : Ty d n} {T' : Ty d m} (hc : c' = c) (hT : T' = T.tren ρ) :
    (Steps.bind c' fun ok => if ok then Steps.done (some T') else Steps.done none : CheckOutcome (Option (Ty d m))) =
      (Steps.bind c fun ok => if ok then Steps.done (some T) else Steps.done none : CheckOutcome (Option (Ty d n))).map
        (Option.map (Ty.tren ρ)) := by
  subst hc hT
  cases c' with
  | ok b => cases b <;> rfl
  | _ => rfl

private theorem then_tren {α β β' : Type} {o o' : CheckOutcome α} {g : β → β'} {f : α → CheckOutcome β} {f' : α → CheckOutcome β'}
    (h : o' = o) (hf : ∀ a, f' a = (f a).map g) : o'.bind f' = (o.bind f).map g := by
  subst h
  cases o' with
  | ok a => exact hf a
  | _ => rfl

private theorem coeHitStep_tren (hC : CallsOk cty ctm cneut) (h : Renames ρ Δ Γ) (Φ : FaceCtx d) (H1 H2 : Ty (d + 1) n)
    (r1 r1' : Dim d) (b1 : Tm d n) (r2 r2' : Dim d) (b2 : Tm d n) :
    convNeutCoeHitStep cty ctm Φ Δ (H1.tren ρ) (H2.tren ρ) r1 r1' (b1.tren ρ) r2 r2' (b2.tren ρ) =
      (convNeutCoeHitStep cty ctm Φ Γ H1 H2 r1 r1' b1 r2 r2' b2).map (Option.map (Ty.tren ρ)) := by
  unfold convNeutCoeHitStep
  split
  · cases H1 with
    | unOp op _ => cases H2 with
      | unOp op' _ => cases op <;> cases op' <;> first | rfl | exact answer_tren (by same_calls hC h) (by rename_in)
      | _ => cases op <;> rfl
    | id _ _ _ => cases H2 with
      | id _ _ _ => exact answer_tren (by same_calls hC h) (by rename_in)
      | _ => rfl
    | quot _ _ => cases H2 with
      | quot _ _ => exact answer_tren (by same_calls hC h) (by rename_in)
      | _ => rfl
    | pushout _ _ _ _ _ => cases H2 with
      | pushout _ _ _ _ _ => exact answer_tren (by same_calls hC h) (by rename_in)
      | _ => rfl
    | _ => rfl
  · rfl

variable [cmp : GlueCmp]

/-- Compare two neutral terms first, and go on with the weak-head normal form of their type. -/
local macro "neut_first" hc:ident hC:ident h:ident t:ident : tactic => `(tactic| (
  refine CheckOutcome.bind_tren (CallsOk.neut $hC $h _ rfl rfl) fun T => ?_
  cases T
  · rfl
  rename_i T
  refine CheckOutcome.bind_tren (headTy_tren $hc $h _ _ _ T) fun $t => ?_))

theorem convNeutStep_tren (hc : cmp.head = .terms) (hC : CallsOk cty ctm cneut) (h : Renames ρ Δ Γ) (fuel : Nat) (S : Sig)
    (Φ : FaceCtx d) (t u : Tm d n) :
    convNeutStep fuel S cty ctm cneut Φ Δ (t.tren ρ) (u.tren ρ) =
      (convNeutStep fuel S cty ctm cneut Φ Γ t u).map (Option.map (Ty.tren ρ)) := by
  cases t with
  | var x => cases u with
    | var y =>
        show (if ρ x = ρ y then _ else _) = CheckOutcome.map _ (if x = y then _ else _)
        simp only [h.back.inj]
        split
        · show CheckOutcome.ok (some (Δ.lookupFast (ρ x))) = .ok (some ((Γ.lookupFast x).tren ρ))
          rw [Ctx.lookupFast_eq, Ctx.lookupFast_eq, h.types]
        · rfl
    | _ => rfl
  | const c ls => cases u with
    | const c' ls' =>
        simp only [Tm.tren, convNeutStep]
        split
        · split
          · split
            · exact congrArg (fun T => CheckOutcome.ok (some T)) (by rename_in)
            · rfl
          · rfl
        · rfl
    | _ => rfl
  | binOp op f1 u1 => cases op with
    | app => cases u with
      | binOp op f2 u2 => cases op with
        | app =>
            neut_first hc hC h T
            cases T with
            | binder op A B => cases op with
              | pi => exact answer_tren (by same_calls hC h) (by rename_in)
              | sigma => rfl
            | _ => rfl
        | _ => rfl
      | _ => rfl
    | _ => rfl
  | unOp op p => cases op with
    | fst => cases u with
      | unOp op' q => cases op' with
        | fst =>
            neut_first hc hC h T
            cases T with
            | binder op A B => cases op <;> rfl
            | _ => rfl
        | _ => rfl
      | _ => rfl
    | snd => cases u with
      | unOp op' q => cases op' with
        | snd =>
            neut_first hc hC h T
            cases T with
            | binder op A B => cases op with
              | pi => rfl
              | sigma => exact congrArg (fun T => CheckOutcome.ok (some T)) (by rename_in)
            | _ => rfl
        | _ => rfl
      | _ => rfl
    | _ => rfl
  | dim1 op p r => cases op with
    | papp => cases u with
      | dim1 op' q s => cases op' with
        | papp =>
            simp only [Tm.tren, convNeutStep]
            split
            · neut_first hc hC h T
              cases T with
              | pathP A a b => exact congrArg (fun T => CheckOutcome.ok (some T)) (by rename_in)
              | _ => rfl
            · rfl
      | _ => rfl
  | emptyRec _ _ => cases u with
    | emptyRec _ _ => exact answer_tren (by same_calls hC h) (by rename_in)
    | _ => rfl
  | boolRec _ _ _ _ => cases u with
    | boolRec _ _ _ _ => exact answer_tren (by same_calls hC h) (by rename_in)
    | _ => rfl
  | natRec _ _ _ _ => cases u with
    | natRec _ _ _ _ => exact answer_tren (by same_calls hC h) (by rename_in)
    | _ => rfl
  | s1Rec _ _ _ _ => cases u with
    | s1Rec _ _ _ _ => exact answer_tren (by same_calls hC h) (by rename_in)
    | _ => rfl
  | sumRec _ _ _ _ => cases u with
    | sumRec _ _ _ _ =>
        neut_first hc hC h T
        cases T with
        | sum _ _ => exact answer_tren (by same_calls hC h) (by rename_in)
        | _ => rfl
    | _ => rfl
  | listRec _ _ _ _ => cases u with
    | listRec _ _ _ _ =>
        neut_first hc hC h T
        cases T with
        | unOp op _ => cases op with
          | list => exact answer_tren (by same_calls hC h) (by rename_in)
          | trunc => rfl
        | _ => rfl
    | _ => rfl
  | truncRec _ _ _ _ => cases u with
    | truncRec _ _ _ _ =>
        neut_first hc hC h T
        cases T with
        | unOp op _ => cases op with
          | list => rfl
          | trunc => exact answer_tren (by same_calls hC h) (by rename_in)
        | _ => rfl
    | _ => rfl
  | idRec _ _ _ _ _ => cases u with
    | idRec _ _ _ _ _ =>
        neut_first hc hC h T
        cases T with
        | id _ _ _ => exact answer_tren (by same_calls hC h) (by rename_in)
        | _ => rfl
    | _ => rfl
  | quotRec _ _ _ _ _ => cases u with
    | quotRec _ _ _ _ _ =>
        neut_first hc hC h T
        cases T with
        | quot _ _ => exact answer_tren (by same_calls hC h) (by rename_in)
        | _ => rfl
    | _ => rfl
  | pushoutRec _ _ _ _ _ => cases u with
    | pushoutRec _ _ _ _ _ =>
        neut_first hc hC h T
        cases T with
        | pushout _ _ _ _ _ => exact answer_tren (by same_calls hC h) (by rename_in)
        | _ => rfl
    | _ => rfl
  | coeHit H1 r1 r1' b1 => cases u with
    | coeHit H2 r2 r2' b2 => exact coeHitStep_tren hC h Φ H1 H2 r1 r1' b1 r2 r2' b2
    | _ => rfl
  | com _ _ _ _ _ _ => cases u with
    | com _ _ _ _ _ _ =>
        simp only [Tm.tren, convNeutStep]
        split
        · exact answer_tren (by same_calls hC h) (by rename_in)
        · rfl
    | _ => rfl
  | fhcom _ _ _ _ _ _ => cases u with
    | fhcom _ _ _ _ _ _ =>
        simp only [Tm.tren, convNeutStep]
        split
        · exact answer_tren (by same_calls hC h) (by rename_in)
        · rfl
    | _ => rfl
  | unglue φ1 e1 B1 g1 => cases u with
    | unglue φ2 e2 B2 g2 =>
        have last : (Steps.bind (cneut Φ Δ (g1.tren ρ) (g2.tren ρ)) fun
              | some _ => Steps.done (some (B1.tren ρ))
              | none => Steps.done none : CheckOutcome (Option (Ty d m))) =
            (Steps.bind (cneut Φ Γ g1 g2) fun
              | some _ => Steps.done (some B1)
              | none => Steps.done none : CheckOutcome (Option (Ty d n))).map (Option.map (Ty.tren ρ)) :=
          CheckOutcome.bind_tren (hC.neut h Φ rfl rfl) fun T => by cases T <;> rfl
        have checks : (convAnd (Steps.give (sameEquivWith (fun Φ' t => headTm fuel true S Φ' Δ t) Φ φ1 (e1.tren ρ) φ2 (e2.tren ρ))) fun _ =>
              if B1.tren ρ = B2.tren ρ then Steps.done true else cty Φ Δ (B1.tren ρ) (B2.tren ρ) : CheckOutcome Bool) =
            convAnd (Steps.give (sameEquivWith (fun Φ' t => headTm fuel true S Φ' Γ t) Φ φ1 e1 φ2 e2)) fun _ =>
              if B1 = B2 then Steps.done true else cty Φ Γ B1 B2 := by
          refine and_same (sameEquivWith_tren (wTm := fun u {_ _} => headTm fuel u S) (headTm_tren_ok hc fuel S true) h Φ φ1 φ2 e1 e2) ?_
          simp only [h.ty_inj, hC.ty h Φ (rfl : B1.tren ρ = _) (rfl : B2.tren ρ = _)]
        have rest : ∀ b : Bool,
            ((if b then (Steps.bind (cneut Φ Δ (g1.tren ρ) (g2.tren ρ)) fun
              | some _ => Steps.done (some (B1.tren ρ))
              | none => Steps.done none) else Steps.done none : CheckOutcome (Option (Ty d m)))) =
            ((if b then (Steps.bind (cneut Φ Γ g1 g2) fun
              | some _ => Steps.done (some B1)
              | none => Steps.done none) else Steps.done none : CheckOutcome (Option (Ty d n)))).map (Option.map (Ty.tren ρ)) := by
          intro b; cases b
          · rfl
          · exact last
        simp only [Tm.tren, convNeutStep]
        cases cmp.glue with
        | asWritten =>
            simp only [h.tm_inj, h.ty_inj]
            split
            · exact last
            · rfl
        | evaluated => exact then_tren checks rest
        | bodyLevels | everyFace => exact then_tren checks rest
    | _ => rfl
  | _ => rfl

end Feijoa.Kernel
