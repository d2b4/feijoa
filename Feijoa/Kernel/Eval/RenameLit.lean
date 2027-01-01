import Feijoa.Kernel.Eval.Lit
import Feijoa.Kernel.Eval.Rename

/-!
# Evaluation of numerals and the names of variables

`evalNatLit_tren`: renaming the variables of a term one to one doesn't change the number that it stands for.
-/

namespace Feijoa.Kernel

open Feijoa.Syntax

variable {d m n : Nat} {ρ : TRen m n}

private theorem peelSucc_tren (ρ : TRen m n) : ∀ (j : Nat) (t : Tm d n),
    peelSucc j (t.tren ρ) = ((peelSucc j t).1, (peelSucc j t).2.tren ρ) := by
  intro j t
  induction j, t using peelSucc.induct with
  | case1 _ _ j t ih => exact ih ρ
  | case2 _ _ j t h =>
      cases t <;> first | rfl | (rename_i op _; cases op <;> first | rfl | exact absurd rfl (h _))

private theorem lift2_zero {s : Tm d (n + 2)} : s.tren (TRen.lift2 ρ) = .var 0 ↔ s = .var 0 := by
  constructor
  · intro e
    cases s with
    | var x =>
        refine congrArg Tm.var ?_
        have e : TRen.lift2 ρ x = 0 := Tm.var.inj e
        revert e
        refine Fin.cases (fun _ => rfl) (fun x e => absurd (congrArg Fin.val e) (Nat.succ_ne_zero _)) x
    | _ => cases e
  · intro e; rw [e]; rfl

private theorem tsubst2Fast_tren (ρ : TRen m n) (s : Tm d (n + 2)) (a b : Tm d n) :
    (s.tren (TRen.lift2 ρ)).tsubst2Fast (a.tren ρ) (b.tren ρ) = (s.tsubst2Fast a b).tren ρ := by
  rw [Tm.tsubst2Fast_eq, Tm.tsubst2Fast_eq, Tm.tsubst2_tren]

private theorem unshift2?_tren (h : Undoable ρ) (s : Tm d (n + 2)) :
    unshift2? (s.tren (TRen.lift2 ρ)) = (unshift2? s).map (Tm.tren ρ) := by
  have e : (s.tren (TRen.lift2 ρ)).tsubst2Fast .zero .zero = (s.tsubst2Fast .zero .zero).tren ρ := tsubst2Fast_tren ρ s .zero .zero
  have h2 : Undoable (TRen.lift2 ρ) := h.lift.lift
  have e2 (t : Tm d n) : (t.tren ρ).tshift.tshift = t.tshift.tshift.tren (TRen.lift2 ρ) :=
    (congrArg Tm.tshift (Tm.tshift_tren ρ t)).trans (Tm.tshift_tren (TRen.lift ρ) t.tshift)
  simp only [unshift2?, e, e2, Tm.beqFast_eq, Tm.tshiftFast_eq, decide_eq_true_eq]
  by_cases hs : (s.tsubst2Fast .zero .zero).tshift.tshift = s
  · rw [ite_eq_left hs, ite_eq_left (by rw [hs])]; rfl
  · rw [ite_eq_right hs, ite_eq_right (fun e => hs ((h2.tm_inj _ _).mp e))]; rfl

private theorem litStepOp?_tren (h : Undoable ρ) (S : Sig) (s : Tm d (n + 2)) :
    litStepOp? S (s.tren (TRen.lift2 ρ)) = (litStepOp? S s).map fun p => (p.1, p.2.tren ρ) := by
  cases s with
  | binOp op f x =>
      cases op with
      | app =>
          cases f with
          | binOp op g a =>
              cases op with
              | app =>
                  cases g with
                  | const c ls =>
                      cases x with
                      | var x =>
                          refine Fin.cases ?_ (fun x => rfl) x
                          show (match litOp? S c ls with
                            | some op => (unshift2? (a.tren (TRen.lift2 ρ))).map (op, ·)
                            | none => none) = Option.map _ (match litOp? S c ls with
                            | some op => (unshift2? a).map (op, ·)
                            | none => none)
                          rw [unshift2?_tren h]
                          cases litOp? S c ls <;> cases unshift2? a <;> rfl
                      | _ => rfl
                  | _ => rfl
              | _ => rfl
          | _ => rfl
      | _ => rfl
  | _ => rfl

section
variable {ev : Nat → Tm d n → LitResult} {ev' : Nat → Tm d m → LitResult} (hev : ∀ b t, ev' b (t.tren ρ) = ev b t)
include hev

private theorem litIter_tren (s : Tm d (n + 2)) : ∀ k i r b,
    litIter ev' (s.tren (TRen.lift2 ρ)) k i r b = litIter ev s k i r b
  | 0, _, _, _ => rfl
  | _ + 1, _, _, 0 => rfl
  | k + 1, i, r, b + 1 => by
      have e : ev' b ((s.tren (TRen.lift2 ρ)).tsubst2Fast (.natLit i) (.natLit r)) = ev b (s.tsubst2Fast (.natLit i) (.natLit r)) := by
        rw [← hev]; exact congrArg _ (tsubst2Fast_tren ρ s (.natLit i) (.natLit r))
      simp only [litIter, e, litIter_tren s k]

private theorem litRec_tren [cmp : GlueCmp] (h : Undoable ρ) (S : Sig) (z : Tm d n) (s : Tm d (n + 2)) (cnt b : Nat) :
    litRec S ev' (z.tren ρ) (s.tren (TRen.lift2 ρ)) cnt b = litRec S ev z s cnt b := by
  have hv (t : Tm d (n + 2)) : t.tren (TRen.lift2 ρ) = .var 0 ↔ t = .var 0 := lift2_zero
  simp only [litRec, peelSucc_tren, hv, hev]
  split
  · rfl
  · cases cnt with
    | zero => rfl
    | succ k =>
        have e1 : (s.tren (TRen.lift2 ρ)).tsubst2Fast (.natLit k) (.natLit 0) = (s.tsubst2Fast (.natLit k) (.natLit 0)).tren ρ :=
          tsubst2Fast_tren ρ s (.natLit k) (.natLit 0)
        have e2 : (s.tren (TRen.lift2 ρ)).tsubst2Fast (.natLit k) (.natRec .nat (z.tren ρ) (s.tren (TRen.lift2 ρ)) (.natLit k)) =
            (s.tsubst2Fast (.natLit k) (.natRec .nat z s (.natLit k))).tren ρ :=
          tsubst2Fast_tren ρ s (.natLit k) (.natRec .nat z s (.natLit k))
        simp only [e1, e2, hev, h.tm_inj, litStepOp?_tren h]
        split
        · rfl
        · have hrec : litRecIter ev' (z.tren ρ) (s.tren (TRen.lift2 ρ)) (k + 1) b = litRecIter ev z s (k + 1) b := by
            simp only [litRecIter, hev, litIter_tren hev]
          cases cmp.lit with
          | unrolled => exact hrec
          | closed =>
              cases litStepOp? S s with
              | none => exact hrec
              | some p => simp only [Option.map, litOpIter, hev]

end

/-! ## Calls of subtraction and division -/

private theorem subArg?_tren (ρ : TRen m n) (S : Sig) (t : Tm d n) : subArg? S (t.tren ρ) = (subArg? S t).map (Tm.tren ρ) := by
  cases t with
  | binOp op f x =>
      cases op with
      | app =>
          cases f with
          | const c ls =>
              simp only [Tm.tren, subArg?]
              cases constBody? S c ls with
              | none => rfl
              | some b => dsimp only; split <;> rfl
          | _ => rfl
      | _ => rfl
  | _ => rfl

private theorem divModArgs?_tren (ρ : TRen m n) (S : Sig) (t : Tm d n) :
    divModArgs? S (t.tren ρ) = (divModArgs? S t).map fun p => (p.1.tren ρ, p.2.1.tren ρ, p.2.2.1.tren ρ, p.2.2.2.tren ρ) := by
  cases t with
  | binOp op f u => cases op with
    | app => cases f with
      | binOp op f q => cases op with
        | app => cases f with
          | binOp op f y => cases op with
            | app => cases f with
              | binOp op f x => cases op with
                | app => cases f with
                  | const c ls =>
                      simp only [Tm.tren, divModArgs?]
                      cases constBody? S c ls with
                      | none => rfl
                      | some b => dsimp only; split <;> rfl
                  | _ => rfl
                | _ => rfl
              | _ => rfl
            | _ => rfl
          | _ => rfl
        | _ => rfl
      | _ => rfl
    | _ => rfl
  | _ => rfl

private theorem isArithCall_tren (ρ : TRen m n) (S : Sig) (t : Tm d n) : isArithCall S (t.tren ρ) = isArithCall S t := by
  cases t with
  | binOp op f x => cases op <;> first | rfl | (simp only [Tm.tren, isArithCall, subArg?_tren, Option.isSome_map])
  | unOp op p => cases op <;> first | rfl | (simp only [Tm.tren, isArithCall, divModArgs?_tren, Option.isSome_map])
  | _ => rfl

section
variable {ev : Nat → Nat → Tm d n → Option (Nat × Nat)} {ev' : Nat → Nat → Tm d m → Option (Nat × Nat)}
  (hev : ∀ w b t, ev' w b (t.tren ρ) = ev w b t)
include hev

private theorem litArithDivMod_tren (S : Sig) (p : Tm d n) (fst : Bool) (w b : Nat) :
    litArithDivMod S ev' (p.tren ρ) fst w b = litArithDivMod S ev p fst w b := by
  simp only [litArithDivMod, divModArgs?_tren]
  cases divModArgs? S p with
  | none => rfl
  | some p => simp only [Option.map, arithIf, hev]

private theorem litArithRec_tren (h : Undoable ρ) (S : Sig) (z : Tm d n) (s : Tm d (n + 2)) (t : Tm d n) (w cnt b : Nat) :
    litArithRec S (ev' w) (z.tren ρ) (s.tren (TRen.lift2 ρ)) (t.tren ρ) w cnt b = litArithRec S (ev w) z s t w cnt b := by
  cases cnt with
  | zero => exact hev _ _ _
  | succ k =>
      have h2 : Undoable (TRen.lift2 ρ) := h.lift.lift
      have hs : s.tren (TRen.lift2 ρ) = .succ (.var 0) ↔ s = .succ (.var 0) := h2.tm_inj s (.succ (.var 0))
      have ht : t.tren ρ = .natLit (k + 1) ↔ t = .natLit (k + 1) := by
        rw [← h.tm_inj t (.natLit (k + 1))]; rfl
      have e1 : (s.tren (TRen.lift2 ρ)).tsubst2Fast (.natLit k) (.natLit 0) = (s.tsubst2Fast (.natLit k) (.natLit 0)).tren ρ :=
        tsubst2Fast_tren ρ s (.natLit k) (.natLit 0)
      have e2 : (s.tren (TRen.lift2 ρ)).tsubst2Fast (.natLit k) (.natRec .nat (z.tren ρ) (s.tren (TRen.lift2 ρ)) (.natLit k)) =
          (s.tsubst2Fast (.natLit k) (.natRec .nat z s (.natLit k))).tren ρ :=
        tsubst2Fast_tren ρ s (.natLit k) (.natRec .nat z s (.natLit k))
      simp only [litArithRec, hs, ht, e1, e2, hev, h.tm_inj, litStepOp?_tren h]
      cases litStepOp? S s <;> simp only [Option.map, hev]

private theorem litArithStep_tren (h : Undoable ρ) (S : Sig) (w b : Nat) (t : Tm d n) :
    litArithStep S ev' w b (t.tren ρ) = litArithStep S ev w b t := by
  have hc (body : Tm 0 0) : ev' w b body.closedShiftFast = ev w b body.closedShiftFast := by
    rw [Tm.closedShiftFast_eq, Tm.closedShiftFast_eq, ← hev, Tm.closedShift_tren]
  cases t with
  | leaf a => cases a <;> rfl
  | unOp op t =>
      cases op <;> first
        | rfl
        | exact litArithDivMod_tren hev S t true w b
        | exact litArithDivMod_tren hev S t false w b
        | exact congrArg (fun o => arithThen o fun v b => some (v + 1, b)) (hev w b t)
  | ann e _ => exact hev w b e
  | const c ls => simp only [Tm.tren, litArithStep]; cases constBody? S c ls <;> first | rfl | exact hc _
  | natRec C z s t =>
      cases C with
      | leaf a =>
          cases a <;> first
            | rfl
            | (simp only [Tm.tren, Ty.tren, litArithStep, hev]
               congr 1; funext cnt b
               exact litArithRec_tren hev h S z s t w cnt b)
      | _ => rfl
  | binOp op f y =>
      cases op with
      | app =>
          simp only [Tm.tren, litArithStep, subArg?_tren]
          cases subArg? S f with
          | some x => simp only [Option.map, hev]
          | none =>
              cases f with
              | binOp op g x => cases op with
                | app => cases g with
                  | const c ls =>
                      simp only [Tm.tren, Option.map]
                      cases constBody? S c ls with
                      | none => rfl
                      | some body =>
                          have e : (body.closedShiftFast : Tm d m) = (body.closedShiftFast : Tm d n).tren ρ := by
                            rw [Tm.closedShiftFast_eq, Tm.closedShiftFast_eq, Tm.closedShift_tren]
                          simp only [e]
                          cases (body.closedShiftFast : Tm d n) with
                          | lam A t => cases A with
                            | leaf a => cases a with
                              | nat => cases t with
                                | lam A t => cases A with
                                  | leaf a => cases a with
                                    | nat =>
                                        exact (congrArg (ev' w b) (tsubst2Fast_tren ρ t x y)).trans (hev w b _)
                                    | _ => rfl
                                  | _ => rfl
                                | _ => rfl
                              | _ => rfl
                            | _ => rfl
                          | _ => rfl
                  | _ => rfl
                | _ => rfl
              | _ => rfl
      | _ => rfl
  | _ => rfl

end

private theorem litArith_tren (h : Undoable ρ) (S : Sig) : ∀ (g w b : Nat) (t : Tm d n),
    litArith S g w b (t.tren ρ) = litArith S g w b t
  | 0, _, _, _ => rfl
  | _ + 1, _, 0, _ => rfl
  | g + 1, w, b + 1, t => litArithStep_tren (litArith_tren h S g) h S w b t

private theorem litCall?_tren [cmp : GlueCmp] (h : Undoable ρ) (S : Sig) (t : Tm d n) : litCall? S (t.tren ρ) = litCall? S t := by
  simp only [litCall?, isArithCall_tren, litArith_tren h]

/-! ## The evaluator -/

section
variable [cmp : GlueCmp] {Δ : Ctx d m} {Γ : Ctx d n}

private theorem litHead_tren (hc : cmp.head = .terms) (h : Renames ρ Δ Γ) (fuel : Nat) (S : Sig) (Φ : FaceCtx d)
    {ev : Nat → Tm d n → LitResult} {ev' : Nat → Tm d m → LitResult} (hev : ∀ b t, ev' b (t.tren ρ) = ev b t) (b : Nat)
    (t : Tm d n) : litHead fuel S Φ Δ ev' b (t.tren ρ) = litHead fuel S Φ Γ ev b t := by
  have hd (t : Tm d n) : headTm fuel true S Φ Δ (t.tren ρ) = (headTm fuel true S Φ Γ t).map (Tm.tren ρ) := by
    simp only [headTm, hc]; exact (whnfTm_tren S fuel true).map h Φ rfl
  have other (t : Tm d n) :
      ((headTm fuel true S Φ Δ (t.tren ρ)).bind fun
        | .natLit k => .ok (some (k, b))
        | .zero => .ok (some (0, b))
        | .succ u => litAdd 1 (ev' b u)
        | _ => .ok none) =
      (headTm fuel true S Φ Γ t).bind fun
        | .natLit k => .ok (some (k, b))
        | .zero => .ok (some (0, b))
        | .succ u => litAdd 1 (ev b u)
        | _ => .ok none := by
    refine CheckOutcome.bind_same (hd t) fun t => ?_
    cases t with
    | leaf a => cases a <;> rfl
    | unOp op t => cases op <;> first | rfl | exact congrArg (litAdd 1) (hev b t)
    | _ => rfl
  have ho := other t
  cases t with
  | leaf a => cases a <;> first | rfl | exact ho
  | natRec C z s t =>
      cases C with
      | leaf a =>
          cases a <;> first
            | exact ho
            | (simp only [Tm.tren, Ty.tren, litHead, hev, litRec_tren hev h.back])
      | _ => exact ho
  | const c ls =>
      simp only [Tm.tren, litHead]
      split
      · split
        · rw [Tm.closedShiftFast_eq, Tm.closedShiftFast_eq, ← hev, Tm.closedShift_tren]
        · rfl
      · rfl
  | ann e _ => exact hev b e
  | binOp op f a =>
      cases op with
      | app =>
          refine CheckOutcome.bind_same (hd f) fun f => ?_
          cases f with
          | lam A t =>
              refine (congrArg (ev' b) ?_).trans (hev b _)
              rw [Tm.tsubst1Fast_eq, Tm.tsubst1Fast_eq, Tm.tsubst1_tren]
          | _ => rfl
      | _ => exact ho
  | _ => exact ho

private theorem litAll_tren (hc : cmp.head = .terms) (h : Renames ρ Δ Γ) (S : Sig) (Φ : FaceCtx d) : ∀ fuel b (t : Tm d n),
    litAll S Φ Δ fuel b (t.tren ρ) = litAll S Φ Γ fuel b t
  | 0, _, _ => rfl
  | fuel + 1, b, t => by
      simp only [litAll, litStep, peelSucc_tren, litCall?_tren h.back, litHead_tren hc h fuel S Φ (litAll_tren hc h S Φ fuel)]

/-- Renaming the variables of a term doesn't change the number that it stands for. -/
theorem evalNatLit_tren (hc : cmp.head = .terms) (h : Renames ρ Δ Γ) (fuel : Nat) (S : Sig) (Φ : FaceCtx d) (t : Tm d n) :
    evalNatLit fuel S Φ Δ (t.tren ρ) = evalNatLit fuel S Φ Γ t := by
  simp only [evalNatLit, litAll_tren hc h]

end
end Feijoa.Kernel
