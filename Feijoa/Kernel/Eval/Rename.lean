import Feijoa.Kernel.Eval.Spine
import Feijoa.Syntax.FastSubst.ReductsSound
import Feijoa.Syntax.LvlSubst.Sound

/-!
# Evaluation and the names of variables (`Feijoa.Kernel.Eval.Rename`)

Renaming the variables of a term one to one, together with their types, renames its head normal form and
changes nothing else (`whnfTm_tren`, `whnfTy_tren`). So what a variable is called, and which other
variables are in scope, does not matter to the evaluator. The comparison of terms uses this to answer a
question once for all contexts that differ only in variables that it does not read (ADR-44).
-/

namespace Feijoa.Kernel

open Feijoa.Syntax

/-- `β` takes back what `ρ` does. -/
def Undoes {m n : Nat} (β : Fin m → Option (Fin n)) (ρ : TRen m n) : Prop := ∀ x, β (ρ x) = some x

/-- `ρ` can be undone: it takes different variables to different variables. -/
def Undoable {m n : Nat} (ρ : TRen m n) : Prop := ∃ β, Undoes β ρ

theorem Undoable.inj {m n : Nat} {ρ : TRen m n} (h : Undoable ρ) (x y : Fin n) : ρ x = ρ y ↔ x = y := by
  have ⟨β, hβ⟩ := h
  exact ⟨fun e => Option.some.inj ((hβ x).symm.trans (e ▸ hβ y)), congrArg _⟩

theorem Undoable.lift {m n : Nat} {ρ : TRen m n} (h : Undoable ρ) : Undoable (TRen.lift ρ) := by
  have ⟨β, hβ⟩ := h
  refine ⟨Fin.cases (some 0) fun y => (β y).map Fin.succ, Fin.cases rfl fun x => ?_⟩
  show (β (ρ x)).map Fin.succ = _
  rw [hβ]; rfl

/-- `ρ` takes the variables of `Γ` one to one to variables of `Δ` with the same types. -/
structure Renames {d m n : Nat} (ρ : TRen m n) (Δ : Ctx d m) (Γ : Ctx d n) : Prop where
  back : Undoable ρ
  types : ∀ x, Δ.lookup (ρ x) = (Γ.lookup x).tren ρ

section
variable {d m n : Nat} {ρ : TRen m n} {Δ : Ctx d m} {Γ : Ctx d n}

theorem Renames.snoc (h : Renames ρ Δ Γ) (A : Ty d n) : Renames (TRen.lift ρ) (Δ.snoc (A.tren ρ)) (Γ.snoc A) where
  back := h.back.lift
  types := Fin.cases (Ty.tshift_tren ρ A) fun x => by
    show (Δ.lookup (ρ x)).tshift = (Γ.lookup x).tshift.tren (TRen.lift ρ)
    rw [h.types, Ty.tshift_tren]

theorem Renames.dsubst {k : Nat} (h : Renames ρ Δ Γ) (σ : DSub k d) : Renames ρ (Δ.dsubst σ) (Γ.dsubst σ) where
  back := h.back
  types x := by rw [Ctx.lookup_dsubst, Ctx.lookup_dsubst, h.types, Ty.dsubst_tren_comm]

theorem Renames.dshift (h : Renames ρ Δ Γ) : Renames ρ Δ.dshift Γ.dshift := h.dsubst _

/-! ## Equal terms -/

private def undo (β : Fin m → Option (Fin n)) : TSub d n m := fun y =>
  match β y with
  | some x => .var x
  | none => .tt

private theorem undo_ren {β : Fin m → Option (Fin n)} (h : Undoes β ρ) (x : Fin n) :
    (undo β (ρ x) : Tm d n) = .var x := by rw [undo, h]

/-- Terms are equal if and only if their renamings are. -/
theorem Undoable.tm_inj (h : Undoable ρ) (t u : Tm d n) : t.tren ρ = u.tren ρ ↔ t = u := by
  have ⟨β, hβ⟩ := h
  have back (t : Tm d n) : (t.tren ρ).tsubst (undo β) = t := by
    rw [Tm.tsubst_tren, funext (undo_ren hβ)]; exact t.tsubst_id
  exact ⟨fun e => (back t).symm.trans (e ▸ back u), congrArg _⟩

/-- Types are equal if and only if their renamings are. -/
theorem Undoable.ty_inj (h : Undoable ρ) (A B : Ty d n) : A.tren ρ = B.tren ρ ↔ A = B := by
  have ⟨β, hβ⟩ := h
  have back (A : Ty d n) : (A.tren ρ).tsubst (undo β) = A := by
    rw [Ty.tsubst_tren, funext (undo_ren hβ)]; exact A.tsubst_id
  exact ⟨fun e => (back A).symm.trans (e ▸ back B), congrArg _⟩

theorem Renames.tm_inj (h : Renames ρ Δ Γ) {k : Nat} (t u : Tm k n) : t.tren ρ = u.tren ρ ↔ t = u := h.back.tm_inj t u

theorem Renames.ty_inj (h : Renames ρ Δ Γ) {k : Nat} (A B : Ty k n) : A.tren ρ = B.tren ρ ↔ A = B := h.back.ty_inj A B

/-! ## Applications -/

theorem mkApps_tren (ρ : TRen m n) : ∀ (t : Tm d n) (us : List (Tm d n)),
    (mkApps t us).tren ρ = mkApps (t.tren ρ) (us.map (Tm.tren ρ))
  | _, [] => rfl
  | t, u :: us => mkApps_tren ρ (.app t u) us

theorem isLam_tren (ρ : TRen m n) (t : Tm d n) : isLam (t.tren ρ) = isLam t := by cases t <;> rfl

theorem isApp_tren (ρ : TRen m n) (t : Tm d n) : isApp (t.tren ρ) = isApp t := by
  cases t <;> first | rfl | (rename_i op _ _; cases op <;> rfl)

theorem peelApps_tren (ρ : TRen m n) (t : Tm d n) (us : List (Tm d n)) :
    peelApps (t.tren ρ) (us.map (Tm.tren ρ)) = ((peelApps t us).1.tren ρ, (peelApps t us).2.map (Tm.tren ρ)) := by
  induction t, us using peelApps.induct with
  | case1 _ _ f u us ih => exact ih ρ
  | case2 _ _ t us h =>
      have h : isApp t = false := by
        cases t <;> first | rfl | (rename_i op _ _; cases op <;> first | rfl | exact absurd rfl (h _ _))
      rw [peelApps_of_not_app h, peelApps_of_not_app (by rw [isApp_tren, h])]

/-- `ρ` below `k` more binders. -/
def liftBy (ρ : TRen m n) : (k : Nat) → TRen (m + k) (n + k)
  | 0 => ρ
  | k + 1 => TRen.lift (liftBy ρ k)

private theorem betaSpine_tren (ρ : TRen m n) : ∀ (us : List (Tm d n)) {k : Nat} (t : Tm d (n + k))
    (σ : TSub d n (n + k)) (σ' : TSub d m (m + k)), (∀ x, σ' (liftBy ρ k x) = (σ x).tren ρ) →
    betaSpine (t.tren (liftBy ρ k)) σ' (us.map (Tm.tren ρ)) =
      ((betaSpine t σ us).1.tren ρ, (betaSpine t σ us).2.map (Tm.tren ρ)) := by
  intro us
  induction us with
  | nil =>
      intro k t σ σ' h
      have e (t : Tm d (n + k)) (σ : TSub d n (n + k)) : betaSpine t σ [] = (t.tsubst σ, []) := by cases t <;> rfl
      have e' (t : Tm d (m + k)) (σ : TSub d m (m + k)) : betaSpine t σ [] = (t.tsubst σ, []) := by cases t <;> rfl
      rw [List.map_nil, e, e', Tm.tsubst_tren, funext h, ← Tm.tren_tsubst, List.map_nil]
  | cons u us ih =>
      intro k t σ σ' h
      cases e : isLam t with
      | false =>
          rw [betaSpine_not_lam e, betaSpine_not_lam (by rw [isLam_tren, e]), Tm.tsubst_tren, funext h,
            ← Tm.tren_tsubst]
      | true =>
          cases t with
          | lam A b =>
              refine ih (k := k + 1) b _ _ (Fin.cases rfl fun x => ?_)
              show (σ' (liftBy ρ k x)).tshift.tsubst (TSub.single (u.tren ρ)) =
                ((σ x).tshift.tsubst (TSub.single u)).tren ρ
              have back {m : Nat} (t u : Tm d m) : t.tshift.tsubst (TSub.single u) = t := Tm.tsubst1_tshift t u
              rw [back, back, h]
          | _ => cases e

theorem betaSpineStep_tren (ρ : TRen m n) (t : Tm d n) (us : List (Tm d n)) :
    betaSpineStep (k := 0) (t.tren ρ) #[] rfl (us.map (Tm.tren ρ)) =
      (betaSpineStep (k := 0) t #[] rfl us).map fun p => (p.1.tren ρ, p.2.map (Tm.tren ρ)) := by
  have hc : (0 = 0 ∧ (isLam (t.tren ρ) = false ∨ us.map (Tm.tren ρ) = [])) ↔ (0 = 0 ∧ (isLam t = false ∨ us = [])) := by
    rw [isLam_tren, List.map_eq_nil_iff]
  rw [betaSpineStep_eq (k := 0), betaSpineStep_eq (k := 0)]
  split <;> rename_i h1 <;> split <;> rename_i h2
  · rfl
  · exact absurd (hc.mp h1) h2
  · exact absurd (hc.mpr h2) h1
  · refine congrArg some (betaSpine_tren ρ us (k := 0) t _ _ fun x => ?_)
    rw [TSub.spine_empty, TSub.spine_empty]; rfl

/-! ## The type of a neutral term -/

/-- `o'` is `o` renamed, or the same failure. -/
theorem CheckOutcome.bind_tren {α β α' β' : Type} {o : CheckOutcome α} {o' : CheckOutcome α'} {g : α → α'} {g' : β → β'}
    {f : α → CheckOutcome β} {f' : α' → CheckOutcome β'} (h : o' = o.map g) (hf : ∀ a, f' (g a) = (f a).map g') :
    o'.bind f' = (o.bind f).map g' := by
  subst h; cases o with
  | ok a => exact hf a
  | _ => rfl

private theorem decodeIfF3Ty_tren {w : Ty d n → CheckOutcome (Ty d n)} {w' : Ty d m → CheckOutcome (Ty d m)}
    (hw : ∀ A, w' (A.tren ρ) = (w A).map (Ty.tren ρ)) (A : Ty d n) :
    decodeIfF3Ty w' (A.tren ρ) = (decodeIfF3Ty w A).map (Ty.tren ρ) := by
  cases A with
  | el a => exact hw (.el a)
  | glue φ T e B => exact hw (.glue φ T e B)
  | _ => rfl

/-- Move a renaming out of everything that the rules build. -/
local macro "ren" : tactic => `(tactic| (try simp only [Tm.tren, Ty.tren, CheckOutcome.map, Option.map, Ty.tsubst1Fast_eq, Tm.tsubst1Fast_eq, Ty.tsubst2Fast_eq, Tm.tsubst2Fast_eq,
  Tm.tsubst3Fast_eq, Ty.dsubst1Fast_eq, Tm.dsubst1Fast_eq, Ty.dshiftFast_eq, Tm.dshiftFast_eq, Ty.tshiftFast_eq, Tm.tshiftFast_eq,
  Ty.closedShiftFast_eq, Tm.closedShiftFast_eq, Ctx.lookupFast_eq,
  Ty.tsubst1_tren, Tm.tsubst1_tren, Ty.tsubst2_tren, Tm.tsubst2_tren, Tm.tsubst3_tren, Ty.dsubst1_tren, Tm.dsubst1_tren,
  Ty.tshift_tren, Tm.tshift_tren, Ty.closedShift_tren, Tm.closedShift_tren, TRen.lift2]))

theorem synthNeutralTyWith_tren {w : Ty d n → CheckOutcome (Ty d n)} {w' : Ty d m → CheckOutcome (Ty d m)}
    (hw : ∀ A, w' (A.tren ρ) = (w A).map (Ty.tren ρ)) (h : Renames ρ Δ Γ) (S : Sig) : ∀ t : Tm d n,
    synthNeutralTyWith w' S Δ (t.tren ρ) = (synthNeutralTyWith w S Γ t).map (Option.map (Ty.tren ρ))
  | .var x => by
      show CheckOutcome.ok (some (Δ.lookupFast (ρ x))) = .ok (some ((Γ.lookupFast x).tren ρ))
      rw [Ctx.lookupFast_eq, Ctx.lookupFast_eq, h.types]
  | .const c ls => by
      simp only [Tm.tren, synthNeutralTyWith, CheckOutcome.map]
      cases S.lookup c with
      | none => rfl
      | some decl => dsimp only [Option.bind]; split <;> ren
  | .app f u => by
      simp only [Tm.tren, synthNeutralTyWith]
      refine CheckOutcome.bind_tren (synthNeutralTyWith_tren hw h S f) fun T => ?_
      cases T with
      | none => rfl
      | some T =>
          refine CheckOutcome.bind_tren (decodeIfF3Ty_tren hw T) fun T => ?_
          cases T with
          | binder op A B => cases op <;> ren
          | _ => rfl
  | .fst p => by
      simp only [Tm.tren, synthNeutralTyWith]
      refine CheckOutcome.bind_tren (synthNeutralTyWith_tren hw h S p) fun T => ?_
      cases T with
      | none => rfl
      | some T =>
          refine CheckOutcome.bind_tren (decodeIfF3Ty_tren hw T) fun T => ?_
          cases T with
          | binder op A B => cases op <;> rfl
          | _ => rfl
  | .snd p => by
      simp only [Tm.tren, synthNeutralTyWith]
      refine CheckOutcome.bind_tren (synthNeutralTyWith_tren hw h S p) fun T => ?_
      cases T with
      | none => rfl
      | some T =>
          refine CheckOutcome.bind_tren (decodeIfF3Ty_tren hw T) fun T => ?_
          cases T with
          | binder op A B => cases op <;> ren
          | _ => rfl
  | .papp p r => by
      simp only [Tm.tren, synthNeutralTyWith]
      refine CheckOutcome.bind_tren (synthNeutralTyWith_tren hw h S p) fun T => ?_
      cases T with
      | none => rfl
      | some T =>
          refine CheckOutcome.bind_tren (decodeIfF3Ty_tren hw T) fun T => ?_
          cases T <;> ren
  | .idRec _ _ C _ e => by
      simp only [Tm.tren, synthNeutralTyWith]
      refine CheckOutcome.bind_tren (synthNeutralTyWith_tren hw h S e) fun T => ?_
      cases T with
      | none => rfl
      | some T =>
          refine CheckOutcome.bind_tren (decodeIfF3Ty_tren hw T) fun T => ?_
          cases T <;> ren
  | .coeHit A r r' b => by
      cases A with
      | unOp op A => cases op <;> (simp only [Tm.tren, Ty.tren, synthNeutralTyWith]; ren)
      | _ => simp only [Tm.tren, Ty.tren, synthNeutralTyWith]; ren
  | .emptyRec _ _ | .boolRec _ _ _ _ | .natRec _ _ _ _
  | .sumRec _ _ _ _ | .listRec _ _ _ _ | .s1Rec _ _ _ _ | .truncRec _ _ _ _
  | .quotRec _ _ _ _ _ | .pushoutRec _ _ _ _ _
  | .com _ _ _ _ _ _ | .fhcom _ _ _ _ _ _ | .ann _ _
  | .cEmpty _ | .cUnit _ | .cBool _ | .cNat _ | .cS1 _ | .cU _ _
  | .glueTm _ _ _ _ _ _ | .unglue _ _ _ _ => by simp only [Tm.tren, synthNeutralTyWith]; ren
  | .tt | .true | .false | .zero | .natLit _ | .succ _ | .inl _ | .inr _
  | .lam _ _ | .pair _ _ | .plam _ | .abort | .split _ _ _ _
  | .cSum _ _ | .cPi _ _ | .cSigma _ _ | .cPathP _ _ _ | .cGlue _ _ _ _ | .lift _
  | .nil | .cons _ _ | .cList _ | .base | .loop _
  | .inTrunc _ | .squash _ _ _ | .cTrunc _ | .idIn _ _ | .cId _ _ _
  | .quotIn _ | .quotEq _ _ _ _ | .quotTrunc _ _ _ _ _ _ | .cQuot _ _
  | .inlP _ | .inrP _ | .glueP _ _ _ _ | .cPushout _ _ _ _ _ => rfl

/-! ## The sides of a composition -/

theorem natCanon_tren (ρ : TRen m n) (t : Tm d n) : natCanon (t.tren ρ) = (natCanon t).tren ρ := by
  cases t with
  | leaf a => cases a <;> first | rfl | (rename_i k; cases k <;> rfl)
  | _ => rfl

theorem isNatLit_tren (ρ : TRen m n) (t : Tm d n) : isNatLit (t.tren ρ) = isNatLit t := by
  cases t with
  | leaf a => cases a <;> rfl
  | _ => rfl

private theorem isDataIntro_tren (ρ : TRen m n) (t : Tm d n) : isDataIntro (t.tren ρ) = isDataIntro t := by
  cases t with
  | leaf a => cases a <;> rfl
  | unOp op _ => cases op <;> rfl
  | binOp op _ _ => cases op <;> rfl
  | _ => rfl

private theorem sameNatLit_tren (ρ : TRen m n) (t u : Tm d n) : sameNatLit (t.tren ρ) (u.tren ρ) = sameNatLit t u := by
  cases t with
  | leaf a => cases a <;> first | rfl | (cases u with | leaf b => cases b <;> rfl | _ => rfl)
  | _ => rfl

private theorem joinData_tren (ρ : TRen m n) (φ1 φ2 : Cof d) (t u : Tm d n) (k : DataKind) :
    joinData φ1 (t.tren ρ) φ2 (u.tren ρ) k = (joinData φ1 t φ2 u k).map (Tm.tren ρ) := by
  cases k with
  | bool =>
      cases t with
      | leaf a => cases a <;> first | rfl | (cases u with | leaf b => cases b <;> rfl | _ => rfl)
      | _ => rfl
  | nat =>
      simp only [joinData, sameNatLit_tren, natCanon_tren]
      split
      · rfl
      · cases natCanon t with
        | leaf a => cases a <;> first | rfl | (cases natCanon u with | leaf b => cases b <;> rfl | _ => rfl)
        | unOp op a => cases op <;> first | rfl | (cases natCanon u with | unOp op b => cases op <;> rfl | _ => rfl)
        | _ => rfl
  | sum =>
      cases t with
      | unOp op a => cases op <;> first | rfl | (cases u with | unOp op b => cases op <;> rfl | _ => rfl)
      | _ => rfl
  | list =>
      cases t with
      | leaf a => cases a <;> first | rfl | (cases u with | leaf b => cases b <;> rfl | _ => rfl)
      | binOp op a b => cases op <;> first | rfl | (cases u with | binOp op _ _ => cases op <;> rfl | _ => rfl)
      | _ => rfl

private theorem faceUnsticks_tren (ρ : TRen m n) : ∀ {d : Nat} (Φ Ψ : FaceCtx d) (t : Tm d n),
    faceUnsticks Φ Ψ (t.tren ρ) = faceUnsticks Φ Ψ t
  | _, Φ, Ψ, .split φ t ψ u => by
      simp only [Tm.tren, faceUnsticks, faceUnsticks_tren ρ Φ Ψ t, faceUnsticks_tren ρ Φ Ψ u]
  | _, Φ, Ψ, .papp p _ => by simp only [Tm.tren, faceUnsticks, faceUnsticks_tren ρ Φ Ψ p]
  | _, Φ, Ψ, .fhcom _ _ _ _ u b | _, Φ, Ψ, .com _ _ _ _ u b => by
      simp only [Tm.tren, faceUnsticks, faceUnsticks_tren ρ Φ Ψ b, faceUnsticks_tren ρ Φ.dshiftFast Ψ.dshiftFast u]
  | _, Φ, Ψ, .app t _ | _, Φ, Ψ, .fst t | _, Φ, Ψ, .snd t
  | _, Φ, Ψ, .emptyRec _ t | _, Φ, Ψ, .boolRec _ t _ _ | _, Φ, Ψ, .natRec _ _ _ t | _, Φ, Ψ, .sumRec _ _ _ t
  | _, Φ, Ψ, .listRec _ _ _ t | _, Φ, Ψ, .s1Rec _ _ _ t | _, Φ, Ψ, .truncRec _ _ _ t | _, Φ, Ψ, .idRec _ _ _ _ t
  | _, Φ, Ψ, .quotRec _ _ _ _ t | _, Φ, Ψ, .pushoutRec _ _ _ _ t | _, Φ, Ψ, .unglue _ _ _ t => by
      simp only [Tm.tren, faceUnsticks, faceUnsticks_tren ρ Φ Ψ t]
  | _, _, _, .var _ | _, _, _, .const _ _ | _, _, _, .coeHit _ _ _ _ | _, _, _, .ann _ _
  | _, _, _, .cEmpty _ | _, _, _, .cUnit _ | _, _, _, .cBool _ | _, _, _, .cNat _ | _, _, _, .cS1 _ | _, _, _, .cU _ _
  | _, _, _, .glueTm _ _ _ _ _ _
  | _, _, _, .tt | _, _, _, .true | _, _, _, .false | _, _, _, .zero | _, _, _, .natLit _ | _, _, _, .succ _
  | _, _, _, .inl _ | _, _, _, .inr _ | _, _, _, .lam _ _ | _, _, _, .pair _ _ | _, _, _, .plam _ | _, _, _, .abort
  | _, _, _, .cSum _ _ | _, _, _, .cPi _ _ | _, _, _, .cSigma _ _ | _, _, _, .cPathP _ _ _ | _, _, _, .cGlue _ _ _ _
  | _, _, _, .lift _ | _, _, _, .nil | _, _, _, .cons _ _ | _, _, _, .cList _ | _, _, _, .base | _, _, _, .loop _
  | _, _, _, .inTrunc _ | _, _, _, .squash _ _ _ | _, _, _, .cTrunc _ | _, _, _, .idIn _ _ | _, _, _, .cId _ _ _
  | _, _, _, .quotIn _ | _, _, _, .quotEq _ _ _ _ | _, _, _, .quotTrunc _ _ _ _ _ _ | _, _, _, .cQuot _ _
  | _, _, _, .inlP _ | _, _, _, .inrP _ | _, _, _, .glueP _ _ _ _ | _, _, _, .cPushout _ _ _ _ _ => rfl

private theorem whnfFacesWith_tren {w : FaceCtx d → Tm d n → CheckOutcome (Tm d n)}
    {w' : FaceCtx d → Tm d m → CheckOutcome (Tm d m)} (hw : ∀ Φ t, w' Φ (t.tren ρ) = (w Φ t).map (Tm.tren ρ))
    (k : DataKind) (Φ₀ Φ : FaceCtx d) (u u' : Tm d n) : ∀ φ : Cof d,
    whnfFacesWith w' k Φ₀ Φ (u.tren ρ) (u'.tren ρ) φ = (whnfFacesWith w k Φ₀ Φ u u' φ).map (Option.map (Tm.tren ρ))
  | .cor φ1 φ2 => by
      have h1 := whnfFacesWith_tren hw k Φ₀ Φ u u' φ1
      have h2 := whnfFacesWith_tren hw k Φ₀ Φ u u' φ2
      simp only [whnfFacesWith]
      split
      · exact h2
      · split
        · exact h1
        · refine CheckOutcome.bind_tren h1 fun
            | none => rfl
            | some u1 => CheckOutcome.bind_tren h2 fun
                | none => rfl
                | some u2 => congrArg CheckOutcome.ok (joinData_tren ρ φ1 φ2 u1 u2 k)
  | .ceq _ _ | .cand _ _ | .call _ => by
      simp only [whnfFacesWith, faceUnsticks_tren]
      split
      · refine CheckOutcome.bind_tren (hw _ _) fun v => ?_
        rw [isDataIntro_tren]; split <;> rfl
      · rfl

private theorem whnfSideWith_tren {w : FaceCtx d → Tm d n → CheckOutcome (Tm d n)}
    {w' : FaceCtx d → Tm d m → CheckOutcome (Tm d m)} (hw : ∀ Φ t, w' Φ (t.tren ρ) = (w Φ t).map (Tm.tren ρ))
    (k : DataKind) (Φ : FaceCtx d) (u : Tm d n) (φ : Cof d) :
    whnfSideWith w' k Φ (u.tren ρ) φ = (whnfSideWith w k Φ u φ).map (Tm.tren ρ) := by
  refine CheckOutcome.bind_tren (hw _ _) fun u' => ?_
  cases φ with
  | cor φ1 φ2 =>
      simp only [isDataIntro_tren]
      split
      · rfl
      · refine CheckOutcome.bind_tren (whnfFacesWith_tren hw k _ Φ u u' _) fun v => ?_
        cases v <;> rfl
  | _ => rfl

private theorem liveTube_tren (ρ : TRen m n) (Φ : FaceCtx d) (φ : Cof d) (u : Tm (d + 1) n) :
    liveTube Φ φ (u.tren ρ) = (liveTube Φ φ u).tren ρ := by
  unfold liveTube; split <;> rfl

private theorem tyDown0_tren (h : Renames ρ Δ Γ) (A : Ty (d + 1) n) :
    tyDown0 (A.tren ρ) = (tyDown0 A).map (Ty.tren ρ) := by
  simp only [tyDown0, Ty.dsubst1Fast_eq, Ty.dshiftFast_eq, Ty.beqFast_eq, ← Ty.dsubst1_tren, decide_eq_true_eq]
  have e : ((A.dsubst1 .zero).tren ρ).dshift = (A.dsubst1 .zero).dshift.tren ρ := Ty.dsubst_tren_comm _ _ _
  by_cases hA : (A.dsubst1 .zero).dshift = A
  · rw [ite_eq_left hA, ite_eq_left (by rw [e, hA])]; rfl
  · rw [ite_eq_right hA, ite_eq_right (by rw [e, h.ty_inj]; exact hA)]; rfl

end

/-! ## The rules -/

section
variable {wTy : {d n : Nat} → FaceCtx d → Ctx d n → Ty d n → CheckOutcome (Ty d n)}
  {wTm : Bool → {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → CheckOutcome (Tm d n)}

/-- An evaluator of types commutes with renaming. -/
structure TyOk (wTy : {d n : Nat} → FaceCtx d → Ctx d n → Ty d n → CheckOutcome (Ty d n)) : Prop where
  map : ∀ {d m n : Nat} {ρ : TRen m n} {Δ : Ctx d m} {Γ : Ctx d n}, Renames ρ Δ Γ → ∀ (Φ : FaceCtx d) {A : Ty d n} {A' : Ty d m},
    A' = A.tren ρ → wTy Φ Δ A' = (wTy Φ Γ A).map (Ty.tren ρ)

/-- An evaluator of terms commutes with renaming. -/
structure TmOk (wTm : {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → CheckOutcome (Tm d n)) : Prop where
  map : ∀ {d m n : Nat} {ρ : TRen m n} {Δ : Ctx d m} {Γ : Ctx d n}, Renames ρ Δ Γ → ∀ (Φ : FaceCtx d) {t : Tm d n} {t' : Tm d m},
    t' = t.tren ρ → wTm Φ Δ t' = (wTm Φ Γ t).map (Tm.tren ρ)

private theorem normTyWith_tren (hTy : TyOk wTy) (hTm : TmOk (wTm true)) : ∀ fuel, TyOk (normTyWith wTy (wTm true) fuel)
  | 0 => ⟨fun _ _ _ _ _ => rfl⟩
  | fuel + 1 => by
      refine ⟨fun {_ _ _ ρ Δ Γ} h Φ A _ e => ?_⟩
      subst e
      have ih := normTyWith_tren hTy hTm fuel
      have h' : Renames ρ Δ.dshiftFast Γ.dshiftFast := by rw [Ctx.dshiftFast_eq, Ctx.dshiftFast_eq]; exact h.dshift
      simp only [normTyWith]
      refine CheckOutcome.bind_tren (hTy.map h Φ rfl) fun A => ?_
      cases A with
      | leaf _ => rfl
      | el _ => rfl
      | unOp op A => exact CheckOutcome.bind_tren (ih.map h Φ rfl) fun _ => rfl
      | sum A B => exact CheckOutcome.bind_tren (ih.map h Φ rfl) fun _ => CheckOutcome.bind_tren (ih.map h Φ rfl) fun _ => rfl
      | binder op A B =>
          exact CheckOutcome.bind_tren (ih.map h Φ rfl) fun _ => CheckOutcome.bind_tren (ih.map (h.snoc A) Φ rfl) fun _ => rfl
      | pathP A a b =>
          exact CheckOutcome.bind_tren (ih.map h' _ rfl) fun _ => CheckOutcome.bind_tren (hTm.map h Φ rfl) fun _ =>
            CheckOutcome.bind_tren (hTm.map h Φ rfl) fun _ => rfl
      | id A a b =>
          exact CheckOutcome.bind_tren (ih.map h Φ rfl) fun _ => CheckOutcome.bind_tren (hTm.map h Φ rfl) fun _ =>
            CheckOutcome.bind_tren (hTm.map h Φ rfl) fun _ => rfl
      | glue φ T e B =>
          exact CheckOutcome.bind_tren (ih.map h _ rfl) fun _ => CheckOutcome.bind_tren (hTm.map h _ rfl) fun _ =>
            CheckOutcome.bind_tren (ih.map h Φ rfl) fun _ => rfl
      | quot A R =>
          have h2 := (h.snoc A).snoc A.tshift
          rw [← Ty.tshift_tren] at h2
          simp only [Ty.tshiftFast_eq]
          exact CheckOutcome.bind_tren (ih.map h Φ rfl) fun _ => CheckOutcome.bind_tren (ih.map h2 Φ rfl) fun _ => rfl
      | pushout A B C f g =>
          exact CheckOutcome.bind_tren (ih.map h Φ rfl) fun _ => CheckOutcome.bind_tren (ih.map h Φ rfl) fun _ =>
            CheckOutcome.bind_tren (ih.map h Φ rfl) fun _ => CheckOutcome.bind_tren (hTm.map h Φ rfl) fun _ =>
              CheckOutcome.bind_tren (hTm.map h Φ rfl) fun _ => rfl

section
variable {d m n : Nat} {ρ : TRen m n} {Δ : Ctx d m} {Γ : Ctx d n}

/-- The same for an answer that has no variables. -/
theorem CheckOutcome.bind_same {α α' β : Type} {o : CheckOutcome α} {o' : CheckOutcome α'} {g : α → α'}
    {f : α → CheckOutcome β} {f' : α' → CheckOutcome β} (h : o' = o.map g) (hf : ∀ a, f' (g a) = f a) :
    o'.bind f' = o.bind f := by
  subst h; cases o with
  | ok a => exact hf a
  | _ => rfl

private theorem sameOnFace_tren (hTm : TmOk (wTm true)) (h : Renames ρ Δ Γ) (Φ : FaceCtx d) (e e' : Tm d n) : ∀ φ : Cof d,
    sameOnFace (fun Φ' t => wTm true Φ' Δ t) Φ (e.tren ρ) (e'.tren ρ) φ = sameOnFace (fun Φ' t => wTm true Φ' Γ t) Φ e e' φ
  | .cor φ1 φ2 => by
      simp only [sameOnFace, sameOnFace_tren hTm h Φ e e' φ1, sameOnFace_tren hTm h Φ e e' φ2]
  | .ceq _ _ | .cand _ _ | .call _ => by
      simp only [sameOnFace]
      split
      · rfl
      · refine CheckOutcome.bind_same (hTm.map h _ rfl) fun v => CheckOutcome.bind_same (hTm.map h _ rfl) fun v' => ?_
        rw [Tm.beqFast_eq, Tm.beqFast_eq]
        exact congrArg CheckOutcome.ok (decide_eq_decide.mpr (h.tm_inj v v'))

theorem sameEquivWith_tren (hTm : TmOk (wTm true)) (h : Renames ρ Δ Γ) (Φ : FaceCtx d) (φ φ' : Cof d) (e e' : Tm d n) :
    sameEquivWith (fun Φ' t => wTm true Φ' Δ t) Φ φ (e.tren ρ) φ' (e'.tren ρ) =
      sameEquivWith (fun Φ' t => wTm true Φ' Γ t) Φ φ e φ' e' := by
  simp only [sameEquivWith, sameOnFace_tren hTm h, h.tm_inj]

private theorem sameGlueWith_tren (hTy : TyOk wTy) (hTm : TmOk (wTm true)) (fuel : Nat) (h : Renames ρ Δ Γ) (Φ : FaceCtx d)
    (φ φ' : Cof d) (e e' : Tm d n) (B B' : Ty d n) :
    sameGlueWith wTy (wTm true) fuel Φ Δ φ (e.tren ρ) (B.tren ρ) φ' (e'.tren ρ) (B'.tren ρ) =
      sameGlueWith wTy (wTm true) fuel Φ Γ φ e B φ' e' B' := by
  simp only [sameGlueWith, h.tm_inj, h.ty_inj, sameEquivWith_tren hTm h]
  split
  · rfl
  · congr 1; funext ok
    split
    · split
      · rfl
      · refine CheckOutcome.bind_same ((normTyWith_tren hTy hTm fuel).map h Φ rfl) fun N =>
          CheckOutcome.bind_same ((normTyWith_tren hTy hTm fuel).map h Φ rfl) fun N' => ?_
        rw [Ty.beqFast_eq, Ty.beqFast_eq]
        exact congrArg CheckOutcome.ok (decide_eq_decide.mpr (h.ty_inj N N'))
    · rfl

private theorem ifSameGlue_tren [cmp : GlueCmp] (hTy : TyOk wTy) (hTm : TmOk (wTm true)) (fuel : Nat) (h : Renames ρ Δ Γ)
    (Φ : FaceCtx d) (φ φ' : Cof d) (e e' : Tm d n) (B B' : Ty d n) {yes no : Unit → CheckOutcome (Tm d n)}
    {yes' no' : Unit → CheckOutcome (Tm d m)} (hy : yes' () = (yes ()).map (Tm.tren ρ)) (hn : no' () = (no ()).map (Tm.tren ρ)) :
    ifSameGlue wTy (wTm true) fuel Φ Δ φ (e.tren ρ) (B.tren ρ) φ' (e'.tren ρ) (B'.tren ρ) yes' no' =
      (ifSameGlue wTy (wTm true) fuel Φ Γ φ e B φ' e' B' yes no).map (Tm.tren ρ) := by
  simp only [ifSameGlue, h.tm_inj, h.ty_inj, sameGlueWith_tren hTy hTm fuel h]
  split
  · split
    · exact hy
    · exact hn
  all_goals
    cases sameGlueWith wTy (wTm true) fuel Φ Γ φ e B φ' e' B' with
    | ok b => cases b with
      | true => exact hy
      | false => exact hn
    | _ => rfl

theorem stepTy_tren (hTy : TyOk wTy) (hTm : ∀ u, TmOk (wTm u)) (h : Renames ρ Δ Γ) (Φ : FaceCtx d) (A : Ty d n) :
    stepTy wTy wTm Φ Δ (A.tren ρ) = (stepTy wTy wTm Φ Γ A).map (Ty.tren ρ) := by
  cases A with
  | el a =>
      refine CheckOutcome.bind_tren ((hTm true).map h Φ rfl) fun a => ?_
      cases a with
      | leaf a => cases a <;> rfl
      | unOp op a => cases op <;> first | rfl | exact hTy.map h Φ rfl
      | binOp op a b => cases op <;> rfl
      | cBinder op a b => cases op <;> rfl
      | cGlue φ t e b => exact hTy.map h Φ rfl
      | _ => rfl
  | glue φ T e B =>
      simp only [Ty.tren, stepTy]
      split
      · exact hTy.map h Φ rfl
      · rfl
  | leaf a => cases a <;> rfl
  | unOp op a => cases op <;> rfl
  | binder op a b => cases op <;> rfl
  | _ => rfl

end

/-- `ren`, for the rules that build a new term. -/
local macro "ren_rule" : tactic => `(tactic| (simp only [Tm.tren, Ty.tren, Tm.coe, Ty.tsubst1Fast_eq, Tm.tsubst1Fast_eq, Ty.tsubst2Fast_eq,
  Tm.tsubst2Fast_eq, Tm.tsubst3Fast_eq, Ty.dsubst1Fast_eq, Tm.dsubst1Fast_eq, Ty.dshiftFast_eq, Tm.dshiftFast_eq, Ty.tshiftFast_eq,
  Tm.tshiftFast_eq, Ty.closedShiftFast_eq, Tm.closedShiftFast_eq,
  Ty.tsubst1_tren, Tm.tsubst1_tren, Ty.tsubst2_tren, Tm.tsubst2_tren, Tm.tsubst3_tren, Ty.dsubst1_tren, Tm.dsubst1_tren,
  Ty.tshift_tren, Tm.tshift_tren, Ty.closedShift_tren, Tm.closedShift_tren, TRen.lift2, TRen.lift3,
  comPiReductFast_eq, comSigmaReductFast_eq, comPathPReductFast_eq, s1RecFhcomReductFast_eq, truncRecFhcomReductFast_eq,
  comTruncReductFast_eq, coeTruncFhcomReductFast_eq, comIdReductFast_eq, coeIdIdInReductFast_eq, coeIdFhcomReductFast_eq,
  idRecIdInReductFast_eq, idRecFhcomReductFast_eq, comGlueReductFast_eq, comUReductFast_eq, quotRecTruncReductFast_eq,
  quotRecFhcomReductFast_eq, coeQuotEqReductFast_eq, coeQuotTruncReductFast_eq, comQuotReductFast_eq, coeQuotFhcomReductFast_eq,
  pushoutRecFhcomReductFast_eq, coePushoutGlueReductFast_eq, comPushoutReductFast_eq, coePushoutFhcomReductFast_eq,
  comPiReduct_tren, comSigmaReduct_tren, comPathPReduct_tren, s1RecFhcomReduct_tren, truncRecSquashReduct_tren, truncRecFhcomReduct_tren,
  comTruncReduct_tren, coeTruncFhcomReduct_tren, comIdReduct_tren, coeIdIdInReduct_tren, coeIdFhcomReduct_tren, idRecIdInReduct_tren,
  idRecFhcomReduct_tren, comGlueReduct_tren, comUReduct_tren, quotRecEqReduct_tren, quotRecTruncReduct_tren, quotRecFhcomReduct_tren,
  coeQuotEqReduct_tren, coeQuotTruncReduct_tren, comQuotReduct_tren, coeQuotFhcomReduct_tren, pushoutRecFhcomReduct_tren,
  coePushoutGlueReduct_tren, comPushoutReduct_tren, coePushoutFhcomReduct_tren, liveTube_tren]))

section
variable {d m n : Nat} {ρ : TRen m n} {Δ : Ctx d m} {Γ : Ctx d n}

private theorem elimTm_tren (hTy : TyOk wTy) (hTm : ∀ u, TmOk (wTm u)) (h : Renames ρ Δ Γ) (S : Sig) (Φ : FaceCtx d) (u : Bool)
    (t x : Tm d n) : elimTm wTy wTm u S Φ Δ (t.tren ρ) (x.tren ρ) = (elimTm wTy wTm u S Φ Γ t x).map (Tm.tren ρ) := by
  have go {t t'} (e : t' = Tm.tren ρ t) : wTm u Φ Δ t' = (wTm u Φ Γ t).map (Tm.tren ρ) := (hTm u).map h Φ e
  have hw (A : Ty d n) : wTy Φ Δ (A.tren ρ) = (wTy Φ Γ A).map (Ty.tren ρ) := hTy.map h Φ rfl
  cases t with
  | unOp op t =>
      cases op <;> first
        | rfl
        | (cases x with | binOp op _ _ => (cases op <;> first | rfl | exact go rfl) | _ => rfl)
  | dim1 op t r =>
      cases op with
      | papp =>
          have ends (pick : Tm d n → Tm d n → Tm d n) (pick' : Tm d m → Tm d m → Tm d m)
              (hp : ∀ a b, pick' (a.tren ρ) (b.tren ρ) = (pick a b).tren ρ) :
              ((synthNeutralTyWith (fun A => wTy Φ Δ A) S Δ (x.tren ρ)).bind fun
                | some T => (decodeIfF3Ty (fun A => wTy Φ Δ A) T).bind fun
                    | .pathP _ a b => wTm u Φ Δ (pick' a b)
                    | _ => .ok (.papp (x.tren ρ) r)
                | none => .ok (.papp (x.tren ρ) r)) =
              ((synthNeutralTyWith (fun A => wTy Φ Γ A) S Γ x).bind fun
                | some T => (decodeIfF3Ty (fun A => wTy Φ Γ A) T).bind fun
                    | .pathP _ a b => wTm u Φ Γ (pick a b)
                    | _ => .ok (.papp x r)
                | none => .ok (.papp x r)).map (Tm.tren ρ) := by
            refine CheckOutcome.bind_tren (synthNeutralTyWith_tren hw h S x) fun T => ?_
            cases T with
            | none => rfl
            | some T =>
                refine CheckOutcome.bind_tren (decodeIfF3Ty_tren hw T) fun T => ?_
                cases T <;> first | rfl | exact go (hp _ _)
          have h0 := ends (fun a _ => a) (fun a _ => a) fun _ _ => rfl
          have h1 := ends (fun _ b => b) (fun _ b => b) fun _ _ => rfl
          cases x with
          | plam b => exact go (by ren_rule)
          | _ =>
              simp only [Tm.tren, elimTm]
              split
              · exact h0
              · split
                · exact h1
                · rfl
  | boolRec C t u0 u1 =>
      cases x with
      | leaf a => cases a <;> first | rfl | exact go rfl
      | _ => rfl
  | natRec C z s t =>
      simp only [Tm.tren, elimTm, natCanon_tren]
      cases natCanon x with
      | leaf a => cases a <;> first | rfl | exact go rfl
      | unOp op a => cases op <;> first | rfl | exact go (by ren_rule)
      | _ => rfl
  | sumRec C a b t =>
      cases x with
      | unOp op a => cases op <;> first | rfl | exact go (by ren_rule)
      | _ => rfl
  | listRec C z c t =>
      cases x with
      | leaf a => cases a <;> first | rfl | exact go rfl
      | binOp op a b => cases op <;> first | rfl | exact go (by ren_rule)
      | _ => rfl
  | truncRec C f sq t =>
      cases x with
      | unOp op a => cases op <;> first | rfl | exact go (by ren_rule)
      | squash a b r => exact go (by ren_rule)
      | fhcom A r r' φ a b =>
          cases A with
          | unOp op A => cases op <;> first | rfl | exact go (by ren_rule)
          | _ => rfl
      | _ => rfl
  | quotRec C f eq tr t =>
      cases x with
      | unOp op a => cases op <;> first | rfl | exact go (by ren_rule)
      | triDim1 op _ _ _ _ => cases op <;> first | rfl | exact go (by ren_rule)
      | quotTrunc _ _ _ _ _ _ => exact go (by ren_rule)
      | fhcom A r r' φ a b => cases A <;> first | rfl | exact go (by ren_rule)
      | _ => rfl
  | pushoutRec M fl fr fg t =>
      cases x with
      | unOp op a => cases op <;> first | rfl | exact go (by ren_rule)
      | triDim1 op _ _ _ _ => cases op <;> first | rfl | exact go (by ren_rule)
      | fhcom A r r' φ a b => cases A <;> first | rfl | exact go (by ren_rule)
      | _ => rfl
  | leaf a => cases a <;> rfl
  | binOp op _ _ => cases op <;> rfl
  | cBinder op _ _ => cases op <;> rfl
  | triDim1 op _ _ _ _ => cases op <;> rfl
  | _ => rfl

/-- A composition at `List` in a line of types, where `F` says what happens if there is no constructor to go on with. -/
private theorem comList_tren (hTm : ∀ u, TmOk (wTm u)) (h : Renames ρ Δ Γ) (Φ : FaceCtx d) (u : Bool)
    (A : Ty (d + 1) n) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n)
    {F : Tm (d + 1) n → Tm d n → CheckOutcome (Tm d n)} {F' : Tm (d + 1) m → Tm d m → CheckOutcome (Tm d m)}
    (hF : ∀ v c, F' (v.tren ρ) (c.tren ρ) = (F v c).map (Tm.tren ρ)) :
    ((wTm true Φ Δ (b.tren ρ)).bind fun b' =>
      match b' with
      | .nil =>
          if entailsDec (d + 1) (φ.dshiftFast :: Φ.dshiftFast) .cbot then .ok .nil
          else
            (whnfSideWith (fun Φ' t => wTm true Φ' Δ.dshiftFast t) .list Φ.dshiftFast (t.tren ρ) φ.dshiftFast).bind fun u' =>
              match u' with
              | .nil => .ok .nil
              | _ => F' u' b'
      | .cons bh bt =>
          if entailsDec (d + 1) (φ.dshiftFast :: Φ.dshiftFast) .cbot then
            wTm u Φ Δ (.cons (.com (A.tren ρ) r r' φ .abort bh) (.com (.list (A.tren ρ)) r r' φ .abort bt))
          else
            (whnfSideWith (fun Φ' t => wTm true Φ' Δ.dshiftFast t) .list Φ.dshiftFast (t.tren ρ) φ.dshiftFast).bind fun u' =>
              match u' with
              | .cons uh ut => wTm u Φ Δ (.cons (.com (A.tren ρ) r r' φ uh bh) (.com (.list (A.tren ρ)) r r' φ ut bt))
              | _ => F' u' b'
      | _ => F' (t.tren ρ) b') =
    ((wTm true Φ Γ b).bind fun b' =>
      match b' with
      | .nil =>
          if entailsDec (d + 1) (φ.dshiftFast :: Φ.dshiftFast) .cbot then .ok .nil
          else
            (whnfSideWith (fun Φ' t => wTm true Φ' Γ.dshiftFast t) .list Φ.dshiftFast t φ.dshiftFast).bind fun u' =>
              match u' with
              | .nil => .ok .nil
              | _ => F u' b'
      | .cons bh bt =>
          if entailsDec (d + 1) (φ.dshiftFast :: Φ.dshiftFast) .cbot then
            wTm u Φ Γ (.cons (.com A r r' φ .abort bh) (.com (.list A) r r' φ .abort bt))
          else
            (whnfSideWith (fun Φ' t => wTm true Φ' Γ.dshiftFast t) .list Φ.dshiftFast t φ.dshiftFast).bind fun u' =>
              match u' with
              | .cons uh ut => wTm u Φ Γ (.cons (.com A r r' φ uh bh) (.com (.list A) r r' φ ut bt))
              | _ => F u' b'
      | _ => F t b').map (Tm.tren ρ) := by
  have h' : Renames ρ Δ.dshiftFast Γ.dshiftFast := by rw [Ctx.dshiftFast_eq, Ctx.dshiftFast_eq]; exact h.dshift
  have side := whnfSideWith_tren (ρ := ρ)
    (w := fun Φ' t => wTm true Φ' Γ.dshiftFast t) (w' := fun Φ' t => wTm true Φ' Δ.dshiftFast t)
    (fun Φ t => (hTm true).map h' Φ rfl) .list Φ.dshiftFast t φ.dshiftFast
  refine CheckOutcome.bind_tren ((hTm true).map h Φ rfl) fun b => ?_
  have h0 := hF t b
  cases b with
  | leaf b =>
      cases b <;> first
        | exact h0
        | (simp only [Tm.tren]
           split
           · rfl
           · refine CheckOutcome.bind_tren side fun v => ?_
             have h1 := hF v .nil
             cases v with
             | leaf v => cases v <;> first | rfl | exact h1
             | _ => exact h1)
  | binOp op b1 b2 =>
      cases op <;> first
        | exact h0
        | (simp only [Tm.tren]
           split
           · exact (hTm u).map h Φ rfl
           · refine CheckOutcome.bind_tren side fun v => ?_
             have h1 := hF v (.cons b1 b2)
             cases v with
             | binOp op _ _ => cases op <;> first | exact h1 | exact (hTm u).map h Φ rfl
             | _ => exact h1)
  | _ => exact h0

/-- The same at `Sum`. -/
private theorem comSum_tren (hTm : ∀ u, TmOk (wTm u)) (h : Renames ρ Δ Γ) (Φ : FaceCtx d) (u : Bool)
    (A B : Ty (d + 1) n) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n)
    {F : Tm (d + 1) n → Tm d n → CheckOutcome (Tm d n)} {F' : Tm (d + 1) m → Tm d m → CheckOutcome (Tm d m)}
    (hF : ∀ v c, F' (v.tren ρ) (c.tren ρ) = (F v c).map (Tm.tren ρ)) :
    ((wTm true Φ Δ (b.tren ρ)).bind fun b' =>
      match b' with
      | .inl b0 =>
          if entailsDec (d + 1) (φ.dshiftFast :: Φ.dshiftFast) .cbot then wTm u Φ Δ (.inl (.com (A.tren ρ) r r' φ .abort b0))
          else
            (whnfSideWith (fun Φ' t => wTm true Φ' Δ.dshiftFast t) .sum Φ.dshiftFast (t.tren ρ) φ.dshiftFast).bind fun u' =>
              match u' with
              | .inl u0 => wTm u Φ Δ (.inl (.com (A.tren ρ) r r' φ u0 b0))
              | _ => F' u' b'
      | .inr b0 =>
          if entailsDec (d + 1) (φ.dshiftFast :: Φ.dshiftFast) .cbot then wTm u Φ Δ (.inr (.com (B.tren ρ) r r' φ .abort b0))
          else
            (whnfSideWith (fun Φ' t => wTm true Φ' Δ.dshiftFast t) .sum Φ.dshiftFast (t.tren ρ) φ.dshiftFast).bind fun u' =>
              match u' with
              | .inr u0 => wTm u Φ Δ (.inr (.com (B.tren ρ) r r' φ u0 b0))
              | _ => F' u' b'
      | _ => F' (t.tren ρ) b') =
    ((wTm true Φ Γ b).bind fun b' =>
      match b' with
      | .inl b0 =>
          if entailsDec (d + 1) (φ.dshiftFast :: Φ.dshiftFast) .cbot then wTm u Φ Γ (.inl (.com A r r' φ .abort b0))
          else
            (whnfSideWith (fun Φ' t => wTm true Φ' Γ.dshiftFast t) .sum Φ.dshiftFast t φ.dshiftFast).bind fun u' =>
              match u' with
              | .inl u0 => wTm u Φ Γ (.inl (.com A r r' φ u0 b0))
              | _ => F u' b'
      | .inr b0 =>
          if entailsDec (d + 1) (φ.dshiftFast :: Φ.dshiftFast) .cbot then wTm u Φ Γ (.inr (.com B r r' φ .abort b0))
          else
            (whnfSideWith (fun Φ' t => wTm true Φ' Γ.dshiftFast t) .sum Φ.dshiftFast t φ.dshiftFast).bind fun u' =>
              match u' with
              | .inr u0 => wTm u Φ Γ (.inr (.com B r r' φ u0 b0))
              | _ => F u' b'
      | _ => F t b').map (Tm.tren ρ) := by
  have h' : Renames ρ Δ.dshiftFast Γ.dshiftFast := by rw [Ctx.dshiftFast_eq, Ctx.dshiftFast_eq]; exact h.dshift
  have side := whnfSideWith_tren (ρ := ρ)
    (w := fun Φ' t => wTm true Φ' Γ.dshiftFast t) (w' := fun Φ' t => wTm true Φ' Δ.dshiftFast t)
    (fun Φ t => (hTm true).map h' Φ rfl) .sum Φ.dshiftFast t φ.dshiftFast
  refine CheckOutcome.bind_tren ((hTm true).map h Φ rfl) fun b => ?_
  have h0 := hF t b
  cases b with
  | unOp op b =>
      cases op with
      | inl =>
          simp only [Tm.tren]
          split
          · exact (hTm u).map h Φ rfl
          · refine CheckOutcome.bind_tren side fun v => ?_
            have h1 := hF v (.inl b)
            cases v with
            | unOp op _ => cases op <;> first | exact h1 | exact (hTm u).map h Φ rfl
            | _ => exact h1
      | inr =>
          simp only [Tm.tren]
          split
          · exact (hTm u).map h Φ rfl
          · refine CheckOutcome.bind_tren side fun v => ?_
            have h1 := hF v (.inr b)
            cases v with
            | unOp op _ => cases op <;> first | exact h1 | exact (hTm u).map h Φ rfl
            | _ => exact h1
      | _ => exact h0
  | _ => exact h0

theorem stepTm_tren [GlueCmp] (hTy : TyOk wTy) (hTm : ∀ u, TmOk (wTm u)) (h : Renames ρ Δ Γ) (fuel : Nat) (S : Sig)
    (Φ : FaceCtx d) (u : Bool) (t : Tm d n) :
    stepTm fuel wTy wTm u S Φ Δ (t.tren ρ) = (stepTm fuel wTy wTm u S Φ Γ t).map (Tm.tren ρ) := by
  have go {t t'} (e : t' = Tm.tren ρ t) : wTm u Φ Δ t' = (wTm u Φ Γ t).map (Tm.tren ρ) := (hTm u).map h Φ e
  have hd (t) : wTm true Φ Δ (t.tren ρ) = (wTm true Φ Γ t).map (Tm.tren ρ) := (hTm true).map h Φ rfl
  have h' : Renames ρ Δ.dshiftFast Γ.dshiftFast := by rw [Ctx.dshiftFast_eq, Ctx.dshiftFast_eq]; exact h.dshift
  have side (k : DataKind) (t : Tm (d + 1) n) (φ) := whnfSideWith_tren (ρ := ρ)
    (w := fun Φ' t => wTm true Φ' Γ.dshiftFast t) (w' := fun Φ' t => wTm true Φ' Δ.dshiftFast t)
    (fun Φ t => (hTm true).map h' Φ rfl) k Φ.dshiftFast t φ
  have el (t x) := elimTm_tren hTy hTm h S Φ u t x
  cases t with
  | var x => rfl
  | const c ls =>
      simp only [Tm.tren, stepTm]
      split
      · split
        · split
          · exact (hTm true).map h Φ (by ren_rule)
          · rfl
        · rfl
      · rfl
  | leaf a => cases a <;> rfl
  | unOp op t =>
      cases op <;> first
        | rfl
        | exact CheckOutcome.bind_tren (hd t) (el (.fst t))
        | exact CheckOutcome.bind_tren (hd t) (el (.snd t))
        | (refine CheckOutcome.bind_tren (hd t) fun t => ?_
           cases t with
           | leaf a => cases a <;> rfl
           | unOp op _ => cases op <;> rfl
           | binOp op _ _ => cases op <;> rfl
           | cBinder op _ _ => cases op <;> rfl
           | cGlue _ _ _ _ => exact go rfl
           | _ => rfl)
  | binOp op a b =>
      cases op with
      | app =>
          simp only [Tm.tren, stepTm]
          have e := peelApps_tren ρ a [b]
          simp only [List.map] at e
          rw [e]
          refine CheckOutcome.bind_tren (hd _) fun t => ?_
          rw [betaSpineStep_tren]
          cases betaSpineStep (k := 0) t #[] rfl (peelApps a [b]).2 with
          | none => exact congrArg CheckOutcome.ok (mkApps_tren ρ _ _).symm
          | some p => exact go (mkApps_tren ρ _ _).symm
      | _ => rfl
  | cBinder op _ _ => cases op <;> rfl
  | dim1 op t r => cases op; exact CheckOutcome.bind_tren (hd t) (el (.papp t r))
  | triDim1 op a b c r =>
      cases op <;> (simp only [Tm.tren, stepTm]; repeat' split) <;> rfl
  | coeHit A r r' b =>
      have start (A : Ty (d + 1) n) {f : Tm d m → CheckOutcome (Tm d m)} {g : Tm d n → CheckOutcome (Tm d n)}
          (hf : ∀ t, f (t.tren ρ) = (g t).map (Tm.tren ρ)) :
          (if entailsDec d Φ (.ceq r r') then wTm u Φ Δ (b.tren ρ) else (wTm true Φ Δ (b.tren ρ)).bind f) =
            (if entailsDec d Φ (.ceq r r') then wTm u Φ Γ b else (wTm true Φ Γ b).bind g).map (Tm.tren ρ) := by
        split
        · exact go rfl
        · exact CheckOutcome.bind_tren (hd b) hf
      cases A with
      | unOp op A =>
          cases op with
          | list => rfl
          | trunc =>
              refine start (.trunc A) fun t => ?_
              cases t with
              | unOp op _ => cases op <;> rfl
              | squash _ _ _ => exact go rfl
              | fhcom B _ _ _ _ _ =>
                  cases B with
                  | unOp op _ => cases op <;> first | rfl | exact go (by ren_rule)
                  | _ => rfl
              | _ => rfl
      | id A a0 a1 =>
          refine start (.id A a0 a1) fun t => ?_
          cases t with
          | idIn _ _ => exact go (by ren_rule)
          | fhcom B _ _ _ _ _ => cases B <;> first | rfl | exact go (by ren_rule)
          | _ => rfl
      | quot A R =>
          refine start (.quot A R) fun t => ?_
          cases t with
          | unOp op _ => cases op <;> rfl
          | triDim1 op _ _ _ _ => cases op <;> first | rfl | exact go (by ren_rule)
          | quotTrunc _ _ _ _ _ _ => exact go (by ren_rule)
          | fhcom B _ _ _ _ _ => cases B <;> first | rfl | exact go (by ren_rule)
          | _ => rfl
      | pushout A B C f g =>
          refine start (.pushout A B C f g) fun t => ?_
          cases t with
          | unOp op _ => cases op <;> rfl
          | triDim1 op _ _ _ _ => cases op <;> first | rfl | exact go (by ren_rule)
          | fhcom B _ _ _ _ _ => cases B <;> first | rfl | exact go (by ren_rule)
          | _ => rfl
      | _ => rfl
  | emptyRec C t => exact CheckOutcome.bind_tren (hd t) fun _ => rfl
  | boolRec C t x y => exact CheckOutcome.bind_tren (hd t) (el (.boolRec C t x y))
  | natRec C x y t => exact CheckOutcome.bind_tren (hd t) (el (.natRec C x y t))
  | sumRec C x y t => exact CheckOutcome.bind_tren (hd t) (el (.sumRec C x y t))
  | listRec C x y t => exact CheckOutcome.bind_tren (hd t) (el (.listRec C x y t))
  | truncRec C x y t => exact CheckOutcome.bind_tren (hd t) (el (.truncRec C x y t))
  | quotRec C x y z t => exact CheckOutcome.bind_tren (hd t) (el (.quotRec C x y z t))
  | pushoutRec C x y z t => exact CheckOutcome.bind_tren (hd t) (el (.pushoutRec C x y z t))
  | ann t A => exact go rfl
  | loop r => simp only [Tm.tren, stepTm]; (repeat' split) <;> rfl
  | s1Rec C b l t =>
      refine CheckOutcome.bind_tren (hd t) fun t => ?_
      cases t with
      | leaf a => cases a <;> first | rfl | exact go rfl
      | loop r => exact go (by ren_rule)
      | fhcom A r r' φ a b =>
          cases A with
          | leaf a => cases a <;> first | rfl | exact go (by ren_rule)
          | _ => rfl
      | _ => rfl
  | squash x y r => simp only [Tm.tren, stepTm]; (repeat' split) <;> first | rfl | exact go rfl
  | idRec A a C t e =>
      refine CheckOutcome.bind_tren (hd e) fun e => ?_
      cases e with
      | idIn φ p =>
          simp only [Tm.tren]
          split
          · exact go rfl
          · exact go (by ren_rule)
      | fhcom A r r' φ a b => cases A <;> first | rfl | exact go (by ren_rule)
      | _ => rfl
  | quotTrunc x y p q r s => simp only [Tm.tren, stepTm]; (repeat' split) <;> first | rfl | exact go rfl
  | split φ a ψ b => simp only [Tm.tren, stepTm]; (repeat' split) <;> first | rfl | exact go rfl
  | cGlue φ a e b => simp only [Tm.tren, stepTm]; (repeat' split) <;> first | rfl | exact go rfl
  | glueTm φ U e B a b => simp only [Tm.tren, stepTm]; (repeat' split) <;> first | rfl | exact go rfl
  | unglue φ e B g =>
      simp only [Tm.tren, stepTm]
      split
      · exact go rfl
      · refine CheckOutcome.bind_tren (hd g) fun g => ?_
        cases g with
        | glueTm φ' _ e' B' _ a => exact ifSameGlue_tren hTy (hTm true) fuel h Φ φ φ' e e' B B' (go rfl) rfl
        | _ => rfl
  | com A r r' φ t b =>
      simp only [Tm.tren, stepTm]
      split
      · exact go rfl
      · split
        · exact go (by ren_rule)
        · refine CheckOutcome.bind_tren (hTy.map h' _ rfl) fun A => ?_
          cases A with
          | leaf A => cases A <;> first | rfl | exact go rfl | exact go (by ren_rule)
          | unOp op A =>
              cases op with
              | trunc => exact go (by ren_rule)
              | list =>
                  refine comList_tren hTm h Φ u A r r' φ t b fun v c => ?_
                  have e : tyDown0 (.list (A.tren ρ)) = _ := tyDown0_tren h (.list A)
                  simp only [e]
                  cases tyDown0 (.list A) with
                  | none => rfl
                  | some B => cases B with
                    | unOp op _ => cases op <;> first | rfl | exact go rfl
                    | _ => rfl
          | sum A B =>
              refine comSum_tren hTm h Φ u A B r r' φ t b fun v c => ?_
              have e : tyDown0 (.sum (A.tren ρ) (B.tren ρ)) = _ := tyDown0_tren h (.sum A B)
              simp only [e]
              cases tyDown0 (.sum A B) with
              | none => rfl
              | some C => cases C <;> first | rfl | exact go rfl
          | binder op A B => cases op <;> exact go (by ren_rule)
          | el a => rfl
          | glue α T e B => exact go (by ren_rule)
          | _ => exact go (by ren_rule)
  | fhcom A r r' φ t b =>
      simp only [Tm.tren, stepTm]
      split
      · exact go rfl
      · split
        · exact go (by ren_rule)
        · cases A with
          | leaf A =>
              cases A with
              | bool =>
                  refine CheckOutcome.bind_tren (hd b) fun b => ?_
                  cases b with
                  | leaf b =>
                      cases b <;> first
                        | rfl
                        | (simp only [Tm.tren]
                           split
                           · rfl
                           · refine CheckOutcome.bind_tren (side .bool t _) fun v => ?_
                             cases v with
                             | leaf v => cases v <;> rfl
                             | _ => rfl)
                  | _ => rfl
              | nat =>
                  refine CheckOutcome.bind_tren (hd b) fun b => ?_
                  simp only [isNatLit_tren, natCanon_tren]
                  split
                  · rfl
                  · cases natCanon b with
                    | leaf c =>
                        cases c <;> first
                          | rfl
                          | (simp only [Tm.tren]
                             split
                             · rfl
                             · refine CheckOutcome.bind_tren (side .nat t _) fun v => ?_
                               simp only [natCanon_tren]
                               cases natCanon v with
                               | leaf v => cases v <;> rfl
                               | _ => rfl)
                    | unOp op c =>
                        cases op <;> first
                          | rfl
                          | (simp only [Tm.tren]
                             split
                             · exact go rfl
                             · refine CheckOutcome.bind_tren (side .nat t _) fun v => ?_
                               simp only [natCanon_tren]
                               cases natCanon v with
                               | unOp op _ => cases op <;> first | rfl | exact go rfl
                               | _ => rfl)
                    | _ => rfl
              | _ => rfl
          | sum A B =>
              refine CheckOutcome.bind_tren (hd b) fun b => ?_
              cases b with
              | unOp op b =>
                  cases op <;> first
                    | rfl
                    | (simp only [Tm.tren]
                       split
                       · exact go (by simp only [Tm.tren, Ty.dshiftFast_eq, Ty.dshift, Ty.dsubst_tren_comm])
                       · refine CheckOutcome.bind_tren (side .sum t _) fun v => ?_
                         cases v with
                         | unOp op _ =>
                             cases op <;> first
                               | rfl
                               | exact go (by simp only [Tm.tren, Ty.dshiftFast_eq, Ty.dshift, Ty.dsubst_tren_comm])
                         | _ => rfl)
              | _ => rfl
          | unOp op A =>
              cases op with
              | trunc => rfl
              | list =>
                  refine CheckOutcome.bind_tren (hd b) fun b => ?_
                  cases b with
                  | leaf b =>
                      cases b <;> first
                        | rfl
                        | (simp only [Tm.tren]
                           split
                           · rfl
                           · refine CheckOutcome.bind_tren (side .list t _) fun v => ?_
                             cases v with
                             | leaf v => cases v <;> rfl
                             | _ => rfl)
                  | binOp op _ _ =>
                      cases op <;> first
                        | rfl
                        | (simp only [Tm.tren]
                           split
                           · exact go (by simp only [Tm.tren, Ty.tren, Ty.dshiftFast_eq, Ty.dshift, Ty.dsubst_tren_comm])
                           · refine CheckOutcome.bind_tren (side .list t _) fun v => ?_
                             cases v with
                             | binOp op _ _ =>
                                 cases op <;> first
                                   | rfl
                                   | exact go (by simp only [Tm.tren, Ty.tren, Ty.dshiftFast_eq, Ty.dshift, Ty.dsubst_tren_comm])
                             | _ => rfl)
                  | _ => rfl
          | binder op _ _ => cases op <;> rfl
          | _ => rfl
  | _ => rfl

end
end

/-! ## The evaluator -/

variable [GlueCmp]

mutual
  /-- Renaming a type renames its head normal form. -/
  theorem whnfTy_tren (S : Sig) : ∀ fuel, TyOk (fun Φ Γ A => whnfTy fuel S Φ Γ A)
    | 0 => ⟨fun _ _ _ _ _ => rfl⟩
    | fuel + 1 => ⟨fun h Φ A _ e => e ▸ stepTy_tren (whnfTy_tren S fuel) (fun u => whnfTm_tren S fuel u) h Φ A⟩

  /-- Renaming a term renames its head normal form. -/
  theorem whnfTm_tren (S : Sig) : ∀ fuel (u : Bool), TmOk (fun Φ Γ t => whnfTm fuel u S Φ Γ t)
    | 0, _ => ⟨fun _ _ _ _ _ => rfl⟩
    | fuel + 1, u =>
        ⟨fun h Φ t _ e => e ▸ stepTm_tren (whnfTy_tren S fuel) (fun u => whnfTm_tren S fuel u) h fuel S Φ u t⟩
end

end Feijoa.Kernel
