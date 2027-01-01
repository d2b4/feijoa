import Feijoa.Kernel.Conv.Core
import Feijoa.Kernel.Conv.Mono
import Feijoa.Kernel.Eval.HeadSound
import Feijoa.Kernel.Eval.MoreFuel

/-!
# For each rule of the comparison: if the parts are never told apart, neither is the whole

TRIAL. No build runs this file, and none of its theorems is pinned. `docs/design/comparison-completeness.md` proposes
to use them, and the log entry `docs/research-log/2027-01-01-comparison-gaps.md` says how to check the file.

`Feijoa.Kernel.checkDecl_complete` is given the answers of the comparison, so it holds for a comparison that refuses
anything it likes. The theorems here speak about the comparison itself. Two types, terms or stuck terms are *never told
apart* if no run, with any fuel, answers no. Running out of fuel is allowed, so nothing here needs evaluation to end.
Each theorem that speaks of a rule fails if that rule is taken out of `Feijoa/Kernel/Conv/Core.lean`.

The comparison here is the one without a table of answers. `TyNeverApart.convTy_ne` and `TmNeverApart.convTm_ne` carry
the result to the one that the checker calls.
-/

set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

namespace Feijoa.Kernel

open Feijoa.Syntax
variable [cmp : GlueCmp]

attribute [local simp] Steps.give_outcome Steps.bind_outcome Steps.after_outcome Steps.done_outcome

/-! ### What is claimed -/

/-- No run of the comparison says that the two types differ, whatever fuel it gets. -/
def TyNeverApart (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n) : Prop :=
  ∀ w fuel, convTyWith w fuel S Φ Γ A B ≠ .ok false

/-- The same for two terms at a type. -/
def TmNeverApart (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) : Prop :=
  ∀ w fuel, convTmWith w fuel S Φ Γ t u A ≠ .ok false

/-- What holds of the comparison without a table holds of `convTy`, which the checker calls. -/
theorem TyNeverApart.convTy_ne {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n}
    (h : TyNeverApart S Φ Γ A B) (fuel : Nat) : convTy fuel S Φ Γ A B ≠ .ok false := by
  obtain ⟨F, hF⟩ := convTy_ev_convTyWith fuel S Φ Γ A B
  intro e
  have hle := hF F (Nat.le_refl F)
  rw [e] at hle
  exact h true F hle

/-- `TyNeverApart.convTy_ne` for terms. -/
theorem TmNeverApart.convTm_ne {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t u : Tm d n} {A : Ty d n}
    (h : TmNeverApart S Φ Γ t u A) (fuel : Nat) : convTm fuel S Φ Γ t u A ≠ .ok false := by
  obtain ⟨F, hF⟩ := convTm_ev_convTmWith fuel S Φ Γ t u A
  intro e
  have hle := hF F (Nat.le_refl F)
  rw [e] at hle
  exact h true F hle

/-- `A` is its own head normal form. -/
def IsHead (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A : Ty d n) : Prop :=
  ∀ fuel X, headTy fuel S Φ Γ A = .ok X → X = A

/-! ### Types -/

theorem convAnd_ne {a : CheckOutcome Bool} {b : Unit → CheckOutcome Bool}
    (ha : a ≠ .ok false) (hb : b () ≠ .ok false) : convAnd a b ≠ .ok false := by
  unfold convAnd
  cases a with
  | ok v => cases v <;> simp_all [CheckOutcome.bind]
  | error e => nofun
  | outOfFuel s => nofun

theorem convBranches_ne {α : Type} {f : α → CheckOutcome Bool} :
    ∀ l : List α, (∀ x ∈ l, f x ≠ .ok false) → convBranches l f ≠ .ok false
  | [], _ => nofun
  | x :: xs, h => convAnd_ne (h x (.head _)) (convBranches_ne xs fun y hy => h y (.tail _ hy))

variable {S : Sig} {d n : Nat} {Γ : Ctx d n}

theorem TyNeverApart.refl {Φ : FaceCtx d} (A : Ty d n) : TyNeverApart S Φ Γ A A := by
  intro w fuel; cases fuel <;> simp [convTyWith, convTyStep]

/-- Two types that no face tells apart. -/
theorem TyNeverApart.faces {Φ : FaceCtx d} (hΦ : Φ.isEmpty = false) {A B : Ty d n}
    (h : ∀ θ ∈ faceSubsts d Φ, TyNeverApart S [] (Γ.dsubstFast (.fn θ)) (A.dsubstFast (.fn θ)) (B.dsubstFast (.fn θ))) :
    TyNeverApart S Φ Γ A B := by
  intro w fuel
  cases fuel with
  | zero => nofun
  | succ f =>
    simp only [convTyWith, convTyStep, hΦ]
    split
    · nofun
    · exact convBranches_ne _ fun θ hθ => h θ hθ w f

/-- What is left to show once both types are in head normal form. -/
theorem TyNeverApart.ofCore {A B : Ty d n} (hA : ∀ a, A ≠ .el a) (hA' : IsHead S [] Γ A) (hB' : IsHead S [] Γ B)
    (h : ∀ w f, headTy f S [] Γ A = .ok A → headTy f S [] Γ B = .ok B → A ≠ B →
      convTyDirectCore f S (convTyWith w f S) (convTmWith w f S) (convNeutWith w f S) [] Γ A B ≠ .ok false) :
    TyNeverApart S [] Γ A B := by
  intro w fuel
  cases fuel with
  | zero => nofun
  | succ f =>
    simp only [convTyWith, convTyStep, List.isEmpty, ite_true]
    split
    · nofun
    · rename_i hne
      have hd : convTyDirect w f S (convTyWith w f S) (convTyWith false f S) (convTmWith w f S) (convTmWith false f S)
          (convNeutWith w f S) (convNeutWith false f S) [] Γ A B =
          convTyDirectCore f S (convTyWith w f S) (convTmWith w f S) (convNeutWith w f S) [] Γ A B := by
        cases A <;> first | rfl | exact absurd rfl (hA _)
      rw [hd]
      cases ha : headTy f S [] Γ A with
      | error e => simp [convTyDirectCore, ha, CheckOutcome.bind]
      | outOfFuel s => simp [convTyDirectCore, ha, CheckOutcome.bind]
      | ok X =>
        cases hb : headTy f S [] Γ B with
        | error e => simp [convTyDirectCore, ha, hb, CheckOutcome.bind]
        | outOfFuel s => simp [convTyDirectCore, ha, hb, CheckOutcome.bind]
        | ok Y =>
          obtain rfl := hA' f X ha
          obtain rfl := hB' f Y hb
          exact h w f ha hb hne

/-- The formers that the evaluator returns as they are. -/
def Ty.isValue {d n : Nat} : Ty d n → Bool
  | .el _ | .glue .. => false
  | _ => true

theorem isHead_value {Φ : FaceCtx d} {A : Ty d n} (h : Ty.isValue A = true) : IsHead S Φ Γ A := by
  intro fuel X hX
  have hv : headTy (fuel + 1) S Φ Γ A = .ok A := headTy_of_ok (by
    cases A with
    | leaf k => cases k <;> rfl
    | unOp k => cases k <;> rfl
    | binder k => cases k <;> rfl
    | _ => first | rfl | simp [Ty.isValue] at h)
  have := headTy_mono_ok (Nat.le_succ fuel) hX
  rw [hv] at this; cases this; rfl

/-- Closes a case: both sides are in head normal form, and every part is never told apart. -/
macro "never_apart" : tactic => `(tactic| (
  refine TyNeverApart.ofCore (fun _ => nofun) (isHead_value rfl) (isHead_value rfl) fun w f ha hb hne => ?_
  simp only [convTyDirectCore, ha, hb, CheckOutcome.bind, Steps.after_outcome, Steps.done_outcome, hne, ite_false]
  try unfold TyNeverApart at *
  try unfold TmNeverApart at *
  repeat' first | refine convAnd_ne ?_ ?_ | solve_by_elim))

theorem TyNeverApart.sum {A1 B1 A2 B2 : Ty d n} (hA : TyNeverApart S [] Γ A1 A2) (hB : TyNeverApart S [] Γ B1 B2) :
    TyNeverApart S [] Γ (.sum A1 B1) (.sum A2 B2) := by never_apart

theorem TyNeverApart.list {A1 A2 : Ty d n} (hA : TyNeverApart S [] Γ A1 A2) :
    TyNeverApart S [] Γ (.list A1) (.list A2) := by never_apart

theorem TyNeverApart.trunc {A1 A2 : Ty d n} (hA : TyNeverApart S [] Γ A1 A2) :
    TyNeverApart S [] Γ (.trunc A1) (.trunc A2) := by never_apart

theorem TyNeverApart.pi {A1 A2 : Ty d n} {B1 B2 : Ty d (n + 1)} (hA : TyNeverApart S [] Γ A1 A2)
    (hB : TyNeverApart S [] (.snoc Γ A1) B1 B2) : TyNeverApart S [] Γ (.pi A1 B1) (.pi A2 B2) := by never_apart

theorem TyNeverApart.sigma {A1 A2 : Ty d n} {B1 B2 : Ty d (n + 1)} (hA : TyNeverApart S [] Γ A1 A2)
    (hB : TyNeverApart S [] (.snoc Γ A1) B1 B2) : TyNeverApart S [] Γ (.sigma A1 B1) (.sigma A2 B2) := by never_apart

theorem TyNeverApart.id {A1 A2 : Ty d n} {a0 b0 a1 b1 : Tm d n} (hA : TyNeverApart S [] Γ A1 A2)
    (ha : TmNeverApart S [] Γ a0 a1 A1) (hb : TmNeverApart S [] Γ b0 b1 A1) :
    TyNeverApart S [] Γ (.id A1 a0 b0) (.id A2 a1 b1) := by never_apart

theorem TyNeverApart.quot {A1 A2 : Ty d n} {R1 R2 : Ty d (n + 2)} (hA : TyNeverApart S [] Γ A1 A2)
    (hR : TyNeverApart S [] (.snoc (.snoc Γ A1) A1.tshiftFast) R1 R2) :
    TyNeverApart S [] Γ (.quot A1 R1) (.quot A2 R2) := by never_apart

theorem TyNeverApart.pushout {A1 A2 B1 B2 C1 C2 : Ty d n} {f1 f2 g1 g2 : Tm d n} (hA : TyNeverApart S [] Γ A1 A2)
    (hB : TyNeverApart S [] Γ B1 B2) (hC : TyNeverApart S [] Γ C1 C2)
    (hf : TmNeverApart S [] Γ f1 f2 (.pi C1 A1.tshiftFast)) (hg : TmNeverApart S [] Γ g1 g2 (.pi C1 B1.tshiftFast)) :
    TyNeverApart S [] Γ (.pushout A1 B1 C1 f1 g1) (.pushout A2 B2 C2 f2 g2) := by never_apart

theorem TyNeverApart.pathP {A1 A2 : Ty (d + 1) n} {a0 b0 a1 b1 : Tm d n}
    (hA : TyNeverApart S (FaceCtx.dshiftFast []) Γ.dshiftFast A1 A2)
    (ha : TmNeverApart S [] Γ a0 a1 (A1.dsubst1Fast .zero)) (hb : TmNeverApart S [] Γ b0 b1 (A1.dsubst1Fast .one)) :
    TyNeverApart S [] Γ (.pathP A1 a0 b0) (.pathP A2 a1 b1) := by never_apart

theorem TyNeverApart.glue {φ1 φ2 : Cof d} {T1 T2 B1 B2 : Ty d n} {e1 e2 : Tm d n}
    (h1 : IsHead S [] Γ (.glue φ1 T1 e1 B1)) (h2 : IsHead S [] Γ (.glue φ2 T2 e2 B2))
    (hφ : cofEqDec d [] φ1 φ2 = true) (hT : TyNeverApart S [φ1] Γ T1 T2) (hB : TyNeverApart S [] Γ B1 B2)
    (he : TmNeverApart S [φ1] Γ e1 e2 (equivTyFast T1 B1)) :
    TyNeverApart S [] Γ (.glue φ1 T1 e1 B1) (.glue φ2 T2 e2 B2) := by
  refine TyNeverApart.ofCore (fun _ => nofun) h1 h2 fun w f ha hb hne => ?_
  simp only [convTyDirectCore, ha, hb, CheckOutcome.bind, Steps.after_outcome, Steps.done_outcome, hne, ite_false, hφ,
    ite_true]
  exact convAnd_ne (hT w f) (convAnd_ne (hB w f) (he w f))

/-! ### Terms -/

/-- `t` is its own head normal form, with constants unfolded or not. -/
def IsHeadTm (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n) : Prop :=
  ∀ fuel b X, headTm fuel b S Φ Γ t = .ok X → X = t

theorem TmNeverApart.faces {Φ : FaceCtx d} (hΦ : Φ.isEmpty = false) {t u : Tm d n} {A : Ty d n}
    (h : ∀ θ ∈ faceSubsts d Φ, TmNeverApart S [] (Γ.dsubstFast (.fn θ)) (t.dsubstFast (.fn θ)) (u.dsubstFast (.fn θ))
      (A.dsubstFast (.fn θ))) : TmNeverApart S Φ Γ t u A := by
  intro w fuel
  cases fuel with
  | zero => nofun
  | succ f =>
    simp only [convTmWith, convTmStep, hΦ]
    split
    · nofun
    · exact convBranches_ne _ fun θ hθ => h θ hθ w f

/-- A constructor of a value: nothing to strip, nothing to unfold, and no elimination at the head. -/
def Tm.isPlain {d n : Nat} (t : Tm d n) : Prop :=
  stripLazyHead [] t = t ∧ (∀ u, sameFastHead t u = false) ∧ (∀ S, unfoldConstHeadOnce S t = none)

/-- Types whose terms are compared by an η rule, and `Nat`, where literals are compared by value. -/
def Ty.hasEta {d n : Nat} : Ty d n → Bool
  | .unit | .pi .. | .sigma .. | .pathP .. | .glue .. | .nat => true
  | _ => false

/-- The constructors that the evaluator returns as they are. -/
def Tm.isIntro {d n : Nat} : Tm d n → Bool
  | .inl _ | .inr _ | .nil | .cons .. | .inTrunc _ | .quotIn _ | .inlP _ | .inrP _ | .base
  | .cList _ | .cTrunc _ | .cId .. | .cPathP .. | .cSum .. | .cPi .. | .cSigma .. | .cQuot .. | .cPushout .. => true
  | _ => false

theorem isHead_intro {Φ : FaceCtx d} {t : Tm d n} (h : Tm.isIntro t = true) : IsHeadTm S Φ Γ t := by
  intro fuel b X hX
  have hv : headTm (fuel + 1) b S Φ Γ t = .ok t := headTm_of_ok (by
    cases t with
    | leaf k => cases k <;> first | rfl | simp [Tm.isIntro] at h
    | unOp k => cases k <;> first | rfl | simp [Tm.isIntro] at h
    | binOp k => cases k <;> first | rfl | simp [Tm.isIntro] at h
    | cBinder k => cases k <;> first | rfl | simp [Tm.isIntro] at h
    | _ => first | rfl | simp [Tm.isIntro] at h)
  have := headTm_mono_ok (Nat.le_succ fuel) hX
  rw [hv] at this; cases this; rfl

/-- What is left once the type and both terms are in head normal form, at a type without an η rule. -/
theorem TmNeverApart.ofCanon {t u : Tm d n} {A : Ty d n} (ht : Tm.isPlain t) (hu : stripLazyHead [] u = u)
    (hA : IsHead S [] Γ A) (hη : Ty.hasEta A = false) (ht' : IsHeadTm S [] Γ t) (hu' : IsHeadTm S [] Γ u)
    (h : ∀ w f, t ≠ u → convTmCanon f S (convTmWith w f S) (convNeutWith w f S) [] Γ t u A ≠ .ok false) :
    TmNeverApart S [] Γ t u A := by
  intro w fuel
  cases fuel with
  | zero => nofun
  | succ f =>
    simp only [convTmWith, convTmStep, List.isEmpty, ite_true]
    split
    · nofun
    rename_i hne
    simp only [convTmDirect, ht.1, hu, hne, ite_false, ht.2.1, ht.2.2, Bool.and_false, Bool.false_eq_true]
    unfold convTmDirectCore
    dsimp only [Steps.bind_outcome, Steps.after_outcome, Steps.done_outcome]
    cases ha : headTy f S [] Γ A with
    | error e => simp [CheckOutcome.bind]
    | outOfFuel s => simp [CheckOutcome.bind]
    | ok X =>
      obtain rfl := hA f X ha
      have hl : convTmDirectCore f S (convTmWith w f S) (convNeutWith w f S) [] Γ t u X =
          convTmLazy f S (convTmWith w f S) (convNeutWith w f S) [] Γ t u X := by
        simp only [convTmDirectCore, ha, CheckOutcome.bind, Steps.after_outcome, Steps.done_outcome]
        cases X with
        | leaf k => cases k <;> first | rfl | (simp [Ty.hasEta] at hη; done)
        | unOp k => cases k <;> first | rfl | (simp [Ty.hasEta] at hη; done)
        | binder k => cases k <;> first | rfl | (simp [Ty.hasEta] at hη; done)
        | _ => first | rfl | (simp [Ty.hasEta] at hη; done)
      have hl' := hl
      simp only [convTmDirectCore, ha, CheckOutcome.bind, Steps.after_outcome, Steps.done_outcome] at hl'
      simp only [CheckOutcome.bind]
      rw [hl']
      unfold convTmLazy
      dsimp only [Steps.bind_outcome, Steps.after_outcome, Steps.done_outcome]
      cases h1 : headTm f false S [] Γ t with
      | error e => simp [CheckOutcome.bind]
      | outOfFuel s => simp [CheckOutcome.bind]
      | ok t1 =>
      cases h2 : headTm f false S [] Γ u with
      | error e => simp [CheckOutcome.bind]
      | outOfFuel s => simp [CheckOutcome.bind]
      | ok u1 =>
      obtain rfl := ht' _ _ _ h1
      obtain rfl := hu' _ _ _ h2
      simp only [CheckOutcome.bind, hne, ite_false]
      cases h3 : headTm f true S [] Γ t1 with
      | error e => simp
      | outOfFuel s => simp
      | ok t2 =>
      cases h4 : headTm f true S [] Γ u1 with
      | error e => simp
      | outOfFuel s => simp
      | ok u2 =>
      obtain rfl := ht' _ _ _ h3
      obtain rfl := hu' _ _ _ h4
      exact h w f hne

theorem plain (t : Tm d n) (h : stripLazyHead [] t = t := by rfl)
    (h1 : ∀ u, sameFastHead t u = false := by intro u; cases u <;> rfl)
    (h2 : ∀ S, unfoldConstHeadOnce S t = none := by intro S; rfl) : Tm.isPlain t := ⟨h, h1, h2⟩

macro "never_apart_tm" : tactic => `(tactic| (
  refine TmNeverApart.ofCanon (plain _) rfl (isHead_value rfl) rfl (isHead_intro rfl) (isHead_intro rfl) fun w f hne => ?_
  simp only [convTmCanon, hne, ite_false, convTmCanonCore]
  try unfold TyNeverApart at *
  try unfold TmNeverApart at *
  repeat' first | refine convAnd_ne ?_ ?_ | solve_by_elim))

theorem TmNeverApart.inl {A B : Ty d n} {a1 a2 : Tm d n} (h : TmNeverApart S [] Γ a1 a2 A) :
    TmNeverApart S [] Γ (.inl a1) (.inl a2) (.sum A B) := by never_apart_tm

theorem TmNeverApart.inr {A B : Ty d n} {a1 a2 : Tm d n} (h : TmNeverApart S [] Γ a1 a2 B) :
    TmNeverApart S [] Γ (.inr a1) (.inr a2) (.sum A B) := by never_apart_tm

theorem TmNeverApart.cons {A : Ty d n} {a1 a2 l1 l2 : Tm d n} (h : TmNeverApart S [] Γ a1 a2 A)
    (hl : TmNeverApart S [] Γ l1 l2 (.list A)) :
    TmNeverApart S [] Γ (.cons a1 l1) (.cons a2 l2) (.list A) := by never_apart_tm

theorem TmNeverApart.inTrunc {A : Ty d n} {a1 a2 : Tm d n} (h : TmNeverApart S [] Γ a1 a2 A) :
    TmNeverApart S [] Γ (.inTrunc a1) (.inTrunc a2) (.trunc A) := by never_apart_tm

theorem TmNeverApart.quotIn {A : Ty d n} {R : Ty d (n + 2)} {a1 a2 : Tm d n} (h : TmNeverApart S [] Γ a1 a2 A) :
    TmNeverApart S [] Γ (.quotIn a1) (.quotIn a2) (.quot A R) := by never_apart_tm

theorem TmNeverApart.inlP {A B C : Ty d n} {f g a1 a2 : Tm d n} (h : TmNeverApart S [] Γ a1 a2 A) :
    TmNeverApart S [] Γ (.inlP a1) (.inlP a2) (.pushout A B C f g) := by never_apart_tm

theorem TmNeverApart.inrP {A B C : Ty d n} {f g a1 a2 : Tm d n} (h : TmNeverApart S [] Γ a1 a2 B) :
    TmNeverApart S [] Γ (.inrP a1) (.inrP a2) (.pushout A B C f g) := by never_apart_tm

theorem TmNeverApart.cList {l : Lvl} {a1 a2 : Tm d n} (h : TmNeverApart S [] Γ a1 a2 (.u l)) :
    TmNeverApart S [] Γ (.cList a1) (.cList a2) (.u l) := by never_apart_tm

theorem TmNeverApart.cTrunc {l : Lvl} {a1 a2 : Tm d n} (h : TmNeverApart S [] Γ a1 a2 (.u l)) :
    TmNeverApart S [] Γ (.cTrunc a1) (.cTrunc a2) (.u l) := by never_apart_tm

theorem TmNeverApart.cId {l : Lvl} {a1 a2 x1 x2 y1 y2 : Tm d n} (h : TmNeverApart S [] Γ a1 a2 (.u l))
    (hx : TmNeverApart S [] Γ x1 x2 (.el a1)) (hy : TmNeverApart S [] Γ y1 y2 (.el a1)) :
    TmNeverApart S [] Γ (.cId a1 x1 y1) (.cId a2 x2 y2) (.u l) := by never_apart_tm

theorem TmNeverApart.cPathP {l : Lvl} {a1 a2 : Tm (d + 1) n} {x1 x2 y1 y2 : Tm d n}
    (h : TmNeverApart S (FaceCtx.dshiftFast []) Γ.dshiftFast a1 a2 (.u l))
    (hx : TmNeverApart S [] Γ x1 x2 (.el (a1.dsubst1Fast .zero))) (hy : TmNeverApart S [] Γ y1 y2 (.el (a1.dsubst1Fast .one))) :
    TmNeverApart S [] Γ (.cPathP a1 x1 y1) (.cPathP a2 x2 y2) (.u l) := by never_apart_tm

/-- No run of the comparison says that the stuck terms differ, and one that says they agree gives them type `T`. -/
def NeNeverApart (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (T : Ty d n) : Prop :=
  ∀ w fuel r, convNeutWith w fuel S Φ Γ t u = .ok r → r = some T

/-- Every head normal form of `A` is `B`. -/
def HeadsTo (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n) : Prop :=
  ∀ fuel X, headTy fuel S Φ Γ A = .ok X → X = B

/-- Nothing to do before the type is looked at. -/
def Tm.isStripped {d n : Nat} (S : Sig) (t : Tm d n) : Prop :=
  stripLazyHead [] t = t ∧ unfoldConstHeadOnce S t = none

/-! ### η rules: all that is left is to compare at the type's head normal form -/

theorem TmNeverApart.ofDirect {t u : Tm d n} {A A' : Ty d n} (ht : Tm.isStripped S t) (hu : Tm.isStripped S u)
    (hA : HeadsTo S [] Γ A A')
    (h : ∀ w f, headTy f S [] Γ A = .ok A' →
      convTmDirectCore f S (convTmWith w f S) (convNeutWith w f S) [] Γ t u A ≠ .ok false) :
    TmNeverApart S [] Γ t u A := by
  intro w fuel
  cases fuel with
  | zero => nofun
  | succ f =>
    have key : ∀ w, convTmDirectCore f S (convTmWith w f S) (convNeutWith w f S) [] Γ t u A ≠ .ok false := by
      intro w
      cases ha : headTy f S [] Γ A with
      | error e => simp [convTmDirectCore, ha, CheckOutcome.bind]
      | outOfFuel s => simp [convTmDirectCore, ha, CheckOutcome.bind]
      | ok X => obtain rfl := hA f X ha; exact h w f ha
    simp only [convTmWith, convTmStep, List.isEmpty, ite_true, convTmDirect, ht.1, hu.1, ht.2, hu.2]
    split
    · nofun
    split
    · cases hc : convNeutBool (convNeutWith w f S) [] Γ t u with
      | error e => simp [CheckOutcome.bind]
      | outOfFuel s => simp [CheckOutcome.bind]
      | ok b => cases b <;> simp only [CheckOutcome.bind, Steps.bind_outcome, Steps.done_outcome, ite_true,
                  Bool.false_eq_true, ite_false]
                · exact key false
                · nofun
    · exact key w

theorem TmNeverApart.unit {t u : Tm d n} {A : Ty d n} (ht : Tm.isStripped S t) (hu : Tm.isStripped S u)
    (hA : HeadsTo S [] Γ A .unit) : TmNeverApart S [] Γ t u A :=
  .ofDirect ht hu hA fun w f ha => by simp [convTmDirectCore, ha, CheckOutcome.bind]

theorem TmNeverApart.pi {t u : Tm d n} {A D : Ty d n} {C : Ty d (n + 1)} (ht : Tm.isStripped S t) (hu : Tm.isStripped S u)
    (hA : HeadsTo S [] Γ A (.pi D C))
    (h : TmNeverApart S [] (.snoc Γ D) (.app t.tshiftFast (.var 0)) (.app u.tshiftFast (.var 0)) C) :
    TmNeverApart S [] Γ t u A :=
  .ofDirect ht hu hA fun w f ha => by
    simpa only [convTmDirectCore, ha, CheckOutcome.bind, Steps.after_outcome] using h w f

theorem TmNeverApart.sigma {t u : Tm d n} {A D : Ty d n} {C : Ty d (n + 1)} (ht : Tm.isStripped S t) (hu : Tm.isStripped S u)
    (hA : HeadsTo S [] Γ A (.sigma D C)) (h1 : TmNeverApart S [] Γ (.fst t) (.fst u) D)
    (h2 : TmNeverApart S [] Γ (.snd t) (.snd u) (C.tsubst1Fast (.fst t))) : TmNeverApart S [] Γ t u A :=
  .ofDirect ht hu hA fun w f ha => by
    simpa only [convTmDirectCore, ha, CheckOutcome.bind, Steps.after_outcome] using convAnd_ne (h1 w f) (h2 w f)

theorem TmNeverApart.pathP {t u a b : Tm d n} {A : Ty d n} {B : Ty (d + 1) n} (ht : Tm.isStripped S t) (hu : Tm.isStripped S u)
    (hA : HeadsTo S [] Γ A (.pathP B a b))
    (h : TmNeverApart S (FaceCtx.dshiftFast []) Γ.dshiftFast (.papp t.dshiftFast (.var 0)) (.papp u.dshiftFast (.var 0)) B) :
    TmNeverApart S [] Γ t u A :=
  .ofDirect ht hu hA fun w f ha => by
    simpa only [convTmDirectCore, ha, CheckOutcome.bind, Steps.after_outcome] using h w f

theorem TmNeverApart.glue {φ : Cof d} {t u e : Tm d n} {A T B : Ty d n} (ht : Tm.isStripped S t) (hu : Tm.isStripped S u)
    (hA : HeadsTo S [] Γ A (.glue φ T e B)) (h1 : TmNeverApart S [φ] Γ t u T)
    (h2 : TmNeverApart S [] Γ (.unglue φ e B t) (.unglue φ e B u) B) : TmNeverApart S [] Γ t u A :=
  .ofDirect ht hu hA fun w f ha => by
    simpa only [convTmDirectCore, ha, CheckOutcome.bind, Steps.after_outcome] using convAnd_ne (h1 w f) (h2 w f)

/-! ### Stuck terms -/

theorem ite_some {c : CheckOutcome Bool} {T : Ty d n} {r : Option (Ty d n)} (hc : c ≠ .ok false)
    (h : (c.bind fun ok => if ok then .ok (some T) else .ok none) = .ok r) : r = some T := by
  obtain ⟨b, hb, h⟩ := CheckOutcome.bind_ok h
  cases b
  · exact absurd hb hc
  · cases h; rfl

theorem NeNeverApart.var {Φ : FaceCtx d} (x : Fin n) : NeNeverApart S Φ Γ (.var x) (.var x) (Γ.lookupFast x) := by
  intro w fuel r h
  cases fuel with
  | zero => cases h
  | succ f => simp only [convNeutWith, convNeutStep, ite_true] at h; cases h; rfl

theorem NeNeverApart.app {Φ : FaceCtx d} {f1 f2 u1 u2 : Tm d n} {T D : Ty d n} {C : Ty d (n + 1)}
    (hf : NeNeverApart S Φ Γ f1 f2 T) (hT : HeadsTo S Φ Γ T (.pi D C)) (hu : TmNeverApart S Φ Γ u1 u2 D) :
    NeNeverApart S Φ Γ (.app f1 u1) (.app f2 u2) (C.tsubst1Fast u1) := by
  intro w fuel r h
  cases fuel with
  | zero => cases h
  | succ f =>
    simp only [convNeutWith, convNeutStep] at h
    obtain ⟨a, ha, h⟩ := CheckOutcome.bind_ok h
    obtain rfl := hf _ _ _ ha
    obtain ⟨X, hX, h⟩ := CheckOutcome.bind_ok h
    obtain rfl := hT _ _ hX
    exact ite_some (hu w f) h

theorem NeNeverApart.natRec {Φ : FaceCtx d} {C1 C2 : Ty d (n + 1)} {z1 z2 t1 t2 : Tm d n} {s1 s2 : Tm d (n + 2)}
    (hC : TyNeverApart S Φ (.snoc Γ .nat) C1 C2) (hz : TmNeverApart S Φ Γ z1 z2 (C1.tsubst1Fast .zero))
    (hs : TmNeverApart S Φ (.snoc (.snoc Γ .nat) C1) s1 s2 (C1.tsubstFast .natStep)) (ht : TmNeverApart S Φ Γ t1 t2 .nat) :
    NeNeverApart S Φ Γ (.natRec C1 z1 s1 t1) (.natRec C2 z2 s2 t2) (C1.tsubst1Fast t1) := by
  intro w fuel r h
  cases fuel with
  | zero => cases h
  | succ f =>
    simp only [convNeutWith, convNeutStep] at h
    exact ite_some (convAnd_ne (hC w f) (convAnd_ne (hz w f) (convAnd_ne (hs w f) (ht w f)))) h

/-! ### Codes whose level has to be found (where the faults #4 and #588 were) -/

/-- The checker finds the level `k` for the code `a` whenever its fuel lasts. -/
def LvlFound (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (a : Tm d n) (k : Lvl) : Prop :=
  ∀ fuel r, inferCodeLvl fuel S Φ Γ a = .ok r → r = some k

theorem TmNeverApart.cPi {a1 a2 : Tm d n} {b1 b2 : Tm d (n + 1)} {k1 k1' k2 k2' l : Lvl}
    (h1 : LvlFound S [] Γ a1 k1) (h1' : LvlFound S [] Γ a2 k1')
    (h2 : LvlFound S [] (.snoc Γ (.el a1)) b1 k2) (h2' : LvlFound S [] (.snoc Γ (.el a2)) b2 k2')
    (e1 : Lvl.eqDec k1 k1' = true) (e2 : Lvl.eqDec k2 k2' = true) (hl : Lvl.eqDec (.lmax k1 k2) l = true) (ha : TmNeverApart S [] Γ a1 a2 (.u k1))
    (hb : TmNeverApart S [] (.snoc Γ (.el a1)) b1 b2 (.u k2)) :
    TmNeverApart S [] Γ (.cPi a1 b1) (.cPi a2 b2) (.u l) := by
  refine TmNeverApart.ofCanon (plain _) rfl (isHead_value rfl) rfl (isHead_intro rfl) (isHead_intro rfl) fun w f hne => ?_
  simp only [convTmCanon, hne, ite_false, convTmCanonCore]
  intro h
  obtain ⟨x, hx, h⟩ := CheckOutcome.bind_ok h; obtain rfl := h1 _ _ hx
  obtain ⟨x, hx, h⟩ := CheckOutcome.bind_ok h; obtain rfl := h1' _ _ hx
  obtain ⟨x, hx, h⟩ := CheckOutcome.bind_ok h; obtain rfl := h2 _ _ hx
  obtain ⟨x, hx, h⟩ := CheckOutcome.bind_ok h; obtain rfl := h2' _ _ hx
  simp only [e1, e2, hl, Bool.and_self, ite_true] at h
  exact convAnd_ne (ha w f) (hb w f) h

/-! ### A type and its head normal form -/

theorem headTy_value {Φ : FaceCtx d} {A : Ty d n} (g : Nat) (h : Ty.isValue A = true) :
    headTy (g + 1) S Φ Γ A = .ok A := headTy_of_ok (by
  cases A with
  | leaf k => cases k <;> rfl
  | unOp k => cases k <;> rfl
  | binder k => cases k <;> rfl
  | _ => first | rfl | simp [Ty.isValue] at h)

theorem headTy_zero_ne (Φ : FaceCtx d) (Γ : Ctx d n) (A X : Ty d n) (S : Sig) : headTy 0 S Φ Γ A ≠ .ok X := by
  unfold headTy
  split <;> nofun

/-- The codes without parameters are in head normal form. -/
def TmLeaf.isCode : TmLeaf → Bool
  | .cEmpty _ | .cUnit _ | .cBool _ | .cNat _ | .cS1 _ | .cU _ _ => true
  | _ => false

theorem isHead_leaf {Φ : FaceCtx d} (k : TmLeaf) (h : TmLeaf.isCode k = true) : IsHeadTm S Φ Γ (.leaf k) := by
  intro fuel b X hX
  have hv : headTm (fuel + 1) b S Φ Γ (.leaf k) = .ok (.leaf k) := headTm_of_ok (by
    cases k <;> first | rfl | simp [TmLeaf.isCode] at h)
  have := headTm_mono_ok (Nat.le_succ fuel) hX
  rw [hv] at this; cases this; rfl

/-- Two types are never told apart if their head normal forms are not. This is what lets the rules for `Pi`,
`Sum` and so on speak about a type that computes to one. -/
theorem TyNeverApart.step {A B A' B' : Ty d n} (hA : HeadsTo S [] Γ A A') (hB : HeadsTo S [] Γ B B')
    (vA : Ty.isValue A' = true) (vB : Ty.isValue B' = true) (h : TyNeverApart S [] Γ A' B') :
    TyNeverApart S [] Γ A B := by
  have core : ∀ w f, convTyDirectCore f S (convTyWith w f S) (convTmWith w f S) (convNeutWith w f S) [] Γ A B ≠ .ok false := by
    intro w f
    cases ha : headTy f S [] Γ A with
    | error e => simp [convTyDirectCore, ha, CheckOutcome.bind]
    | outOfFuel s => simp [convTyDirectCore, ha, CheckOutcome.bind]
    | ok X =>
    cases hb : headTy f S [] Γ B with
    | error e => simp [convTyDirectCore, ha, hb, CheckOutcome.bind]
    | outOfFuel s => simp [convTyDirectCore, ha, hb, CheckOutcome.bind]
    | ok Y =>
    obtain rfl := hA f X ha
    obtain rfl := hB f Y hb
    by_cases e : X = Y
    · simp [convTyDirectCore, ha, hb, CheckOutcome.bind, e]
    have hf : ∃ g, f = g + 1 := by
      cases f with
      | zero => exact absurd ha (headTy_zero_ne _ _ _ _ _)
      | succ g => exact ⟨g, rfl⟩
    obtain ⟨g, rfl⟩ := hf
    have a' := headTy_value (S := S) (Γ := Γ) (Φ := []) g vA
    have b' := headTy_value (S := S) (Γ := Γ) (Φ := []) g vB
    have := h w (g + 1 + 1)
    simp only [convTyWith, convTyStep, e, ite_false, List.isEmpty, ite_true] at this
    have hd : convTyDirect w (g + 1) S (convTyWith w (g + 1) S) (convTyWith false (g + 1) S) (convTmWith w (g + 1) S)
        (convTmWith false (g + 1) S) (convNeutWith w (g + 1) S) (convNeutWith false (g + 1) S) [] Γ X Y =
        convTyDirectCore (g + 1) S (convTyWith w (g + 1) S) (convTmWith w (g + 1) S) (convNeutWith w (g + 1) S) [] Γ X Y := by
      cases X <;> first | rfl | simp [Ty.isValue] at vA
    have hd' := hd
    simp only [convTyDirectCore, a', b', CheckOutcome.bind, Steps.after_outcome, Steps.done_outcome, e, ite_false] at hd'
    simp only [convTyDirectCore, ha, hb, CheckOutcome.bind, Steps.after_outcome, Steps.done_outcome, e, ite_false]
    rw [← hd']; exact this
  intro w fuel
  cases fuel with
  | zero => nofun
  | succ f =>
    simp only [convTyWith, convTyStep, List.isEmpty, ite_true]
    split
    · nofun
    unfold convTyDirect
    dsimp only [Steps.bind_outcome, Steps.after_outcome, Steps.done_outcome]
    split
    · split
      · nofun
      split
      · rename_i a1 a2 _ _ _
        cases hc : convNeutBool (convNeutWith w f S) [] Γ (stripLazyHead [] a1) (stripLazyHead [] a2) with
        | error e => simp [CheckOutcome.bind]
        | outOfFuel s => simp [CheckOutcome.bind]
        | ok b => cases b <;> simp only [CheckOutcome.bind, ite_true, Bool.false_eq_true, ite_false]
                  · exact core false f
                  · nofun
      · exact core w f
    · exact core w f

/-! ### The thirteen rules that no theorem, test, example or file of the library covers -/

theorem NeNeverApart.s1Rec {Φ : FaceCtx d} {C1 C2 : Ty d (n + 1)} {b1 b2 x1 x2 : Tm d n} {l1 l2 : Tm (d + 1) n}
    (hC : TyNeverApart S Φ (.snoc Γ .s1) C1 C2) (hb : TmNeverApart S Φ Γ b1 b2 (C1.tsubst1Fast .base))
    (hl : TmNeverApart S Φ.dshiftFast Γ.dshiftFast l1 l2 (C1.dshiftFast.tsubst1Fast (.loop (.var 0))))
    (hx : TmNeverApart S Φ Γ x1 x2 .s1) :
    NeNeverApart S Φ Γ (.s1Rec C1 b1 l1 x1) (.s1Rec C2 b2 l2 x2) (C1.tsubst1Fast x1) := by
  intro w fuel r h
  cases fuel with
  | zero => cases h
  | succ f =>
    simp only [convNeutWith, convNeutStep] at h
    exact ite_some (convAnd_ne (hC w f) (convAnd_ne (hb w f) (convAnd_ne (hl w f) (hx w f)))) h

theorem NeNeverApart.idRec {Φ : FaceCtx d} {A1 A2 T B : Ty d n} {a1 a2 d1 d2 e1 e2 b0 b1 : Tm d n} {C1 C2 : Ty d (n + 2)}
    (he : NeNeverApart S Φ Γ e1 e2 T) (hT : HeadsTo S Φ Γ T (.id B b0 b1)) (hA : TyNeverApart S Φ Γ A1 A2)
    (ha : TmNeverApart S Φ Γ a1 a2 A1)
    (hC : TyNeverApart S Φ (.snoc (.snoc Γ A1) (.id A1.tshiftFast a1.tshiftFast (.var 0))) C1 C2)
    (hd : TmNeverApart S Φ Γ d1 d2 (C1.tsubst2Fast a1 (Tm.reflIdFast a1))) :
    NeNeverApart S Φ Γ (.idRec A1 a1 C1 d1 e1) (.idRec A2 a2 C2 d2 e2) (C1.tsubst2Fast b1 e1) := by
  intro w fuel r h
  cases fuel with
  | zero => cases h
  | succ f =>
    simp only [convNeutWith, convNeutStep] at h
    obtain ⟨a, hx, h⟩ := CheckOutcome.bind_ok h
    obtain rfl := he _ _ _ hx
    obtain ⟨X, hX, h⟩ := CheckOutcome.bind_ok h
    obtain rfl := hT _ _ hX
    exact ite_some (convAnd_ne (hA w f) (convAnd_ne (ha w f) (convAnd_ne (hC w f) (hd w f)))) h

theorem NeNeverApart.pushoutRec {Φ : FaceCtx d} {M1 M2 : Ty d (n + 1)} {fl1 fl2 fr1 fr2 : Tm d (n + 1)}
    {fg1 fg2 : Tm (d + 1) (n + 1)} {x1 x2 f0 g0 : Tm d n} {T A B C : Ty d n}
    (hx : NeNeverApart S Φ Γ x1 x2 T) (hT : HeadsTo S Φ Γ T (.pushout A B C f0 g0))
    (hM : TyNeverApart S Φ (.snoc Γ (.pushout A B C f0 g0)) M1 M2)
    (hl : TmNeverApart S Φ (.snoc Γ A) fl1 fl2 (M1.tsubstFast .inlPSub))
    (hr : TmNeverApart S Φ (.snoc Γ B) fr1 fr2 (M1.tsubstFast .inrPSub))
    (hg : TmNeverApart S Φ.dshiftFast (.snoc Γ.dshiftFast C.dshiftFast) fg1 fg2 (M1.dshiftFast.tsubstFast (.gluePSub f0 g0))) :
    NeNeverApart S Φ Γ (.pushoutRec M1 fl1 fr1 fg1 x1) (.pushoutRec M2 fl2 fr2 fg2 x2) (M1.tsubst1Fast x1) := by
  intro w fuel r h
  cases fuel with
  | zero => cases h
  | succ f =>
    simp only [convNeutWith, convNeutStep] at h
    obtain ⟨a, ha, h⟩ := CheckOutcome.bind_ok h
    obtain rfl := hx _ _ _ ha
    obtain ⟨X, hX, h⟩ := CheckOutcome.bind_ok h
    obtain rfl := hT _ _ hX
    exact ite_some (convAnd_ne (hM w f) (convAnd_ne (hl w f) (convAnd_ne (hr w f) (hg w f)))) h

theorem NeNeverApart.coeTrunc {Φ : FaceCtx d} {A1 A2 : Ty (d + 1) n} {r1 r1' r2 r2' : Dim d} {b1 b2 : Tm d n}
    (hr : entailsDec d Φ (.ceq r1 r2) = true) (hr' : entailsDec d Φ (.ceq r1' r2') = true)
    (hA : TyNeverApart S Φ.dshiftFast Γ.dshiftFast A1 A2) (hb : TmNeverApart S Φ Γ b1 b2 (.trunc (A1.dsubst1Fast r1))) :
    NeNeverApart S Φ Γ (.coeTrunc A1 r1 r1' b1) (.coeTrunc A2 r2 r2' b2) (.trunc (A1.dsubst1Fast r1')) := by
  intro w fuel r h
  cases fuel with
  | zero => cases h
  | succ f =>
    simp only [convNeutWith, convNeutStep, convNeutCoeHitStep, hr, hr', Bool.and_self, ite_true] at h
    exact ite_some (convAnd_ne (hA w f) (hb w f)) h

theorem NeNeverApart.coeId {Φ : FaceCtx d} {A1 A2 : Ty (d + 1) n} {x1 x2 y1 y2 : Tm (d + 1) n} {r1 r1' r2 r2' : Dim d}
    {b1 b2 : Tm d n} (hr : entailsDec d Φ (.ceq r1 r2) = true) (hr' : entailsDec d Φ (.ceq r1' r2') = true)
    (hA : TyNeverApart S Φ.dshiftFast Γ.dshiftFast A1 A2) (hx : TmNeverApart S Φ.dshiftFast Γ.dshiftFast x1 x2 A1)
    (hy : TmNeverApart S Φ.dshiftFast Γ.dshiftFast y1 y2 A1)
    (hb : TmNeverApart S Φ Γ b1 b2 (.id (A1.dsubst1Fast r1) (x1.dsubst1Fast r1) (y1.dsubst1Fast r1))) :
    NeNeverApart S Φ Γ (.coeId A1 x1 y1 r1 r1' b1) (.coeId A2 x2 y2 r2 r2' b2)
      (.id (A1.dsubst1Fast r1') (x1.dsubst1Fast r1') (y1.dsubst1Fast r1')) := by
  intro w fuel r h
  cases fuel with
  | zero => cases h
  | succ f =>
    simp only [convNeutWith, convNeutStep, convNeutCoeHitStep, hr, hr', Bool.and_self, ite_true] at h
    exact ite_some (convAnd_ne (hA w f) (convAnd_ne (hx w f) (convAnd_ne (hy w f) (hb w f)))) h

theorem NeNeverApart.coeQuot {Φ : FaceCtx d} {A1 A2 : Ty (d + 1) n} {R1 R2 : Ty (d + 1) (n + 2)} {r1 r1' r2 r2' : Dim d}
    {b1 b2 : Tm d n} (hr : entailsDec d Φ (.ceq r1 r2) = true) (hr' : entailsDec d Φ (.ceq r1' r2') = true)
    (hA : TyNeverApart S Φ.dshiftFast Γ.dshiftFast A1 A2)
    (hR : TyNeverApart S Φ.dshiftFast (.snoc (.snoc Γ.dshiftFast A1) A1.tshiftFast) R1 R2)
    (hb : TmNeverApart S Φ Γ b1 b2 (.quot (A1.dsubst1Fast r1) (R1.dsubst1Fast r1))) :
    NeNeverApart S Φ Γ (.coeQuot A1 R1 r1 r1' b1) (.coeQuot A2 R2 r2 r2' b2)
      (.quot (A1.dsubst1Fast r1') (R1.dsubst1Fast r1')) := by
  intro w fuel r h
  cases fuel with
  | zero => cases h
  | succ f =>
    simp only [convNeutWith, convNeutStep, convNeutCoeHitStep, hr, hr', Bool.and_self, ite_true] at h
    exact ite_some (convAnd_ne (hA w f) (convAnd_ne (hR w f) (hb w f))) h

/-- The codes of the types without parameters. `mk` is the code for a level. -/
theorem TmNeverApart.leafCode (mk : Lvl → TmLeaf)
    (hmk : mk = TmLeaf.cEmpty ∨ mk = TmLeaf.cUnit ∨ mk = TmLeaf.cBool ∨ mk = TmLeaf.cNat ∨ mk = TmLeaf.cS1)
    {l l1 l2 : Lvl} (h : Lvl.eqDec l1 l2 = true) :
    TmNeverApart S [] Γ (.leaf (mk l1)) (.leaf (mk l2)) (.u l) := by
  rcases hmk with rfl | rfl | rfl | rfl | rfl <;>
  · refine TmNeverApart.ofCanon (plain _) rfl (isHead_value rfl) rfl (isHead_leaf _ rfl) (isHead_leaf _ rfl) fun w f hne => ?_
    simp only [convTmCanon, hne, ite_false, convTmCanonCore, h]; nofun

theorem TmNeverApart.cU {l l1 l2 j1 j2 : Lvl} (h : Lvl.eqDec l1 l2 = true) (h' : Lvl.eqDec j1 j2 = true) :
    TmNeverApart S [] Γ (.cU l1 j1) (.cU l2 j2) (.u l) := by
  refine TmNeverApart.ofCanon (plain _) rfl (isHead_value rfl) rfl (isHead_leaf _ rfl) (isHead_leaf _ rfl) fun w f hne => ?_
  simp only [convTmCanon, hne, ite_false, convTmCanonCore, h, h']; nofun

/-- The evaluator can move a `lift` inwards, so the two lifts have to be in head normal form. -/
theorem TmNeverApart.lift {l : Lvl} {a1 a2 : Tm d n} (h1 : IsHeadTm S [] Γ (.lift a1)) (h2 : IsHeadTm S [] Γ (.lift a2))
    (h : TmNeverApart S [] Γ a1 a2 (.u l)) : TmNeverApart S [] Γ (.lift a1) (.lift a2) (.u (.succ l)) := by
  refine TmNeverApart.ofCanon (plain _) rfl (isHead_value rfl) rfl h1 h2 fun w f hne => ?_
  simp only [convTmCanon, hne, ite_false, convTmCanonCore]
  exact h w f
/-! ### From stuck terms back to terms -/

/-- The eliminations and variables, which the comparison hands to its rules for stuck terms. -/
def Tm.isElim {d n : Nat} : Tm d n → Bool
  | .var _ | .app .. | .fst _ | .snd _ | .papp .. | .emptyRec .. | .boolRec .. | .natRec .. | .sumRec .. | .listRec ..
  | .s1Rec .. | .truncRec .. | .idRec .. | .quotRec .. | .pushoutRec .. | .coeTrunc .. | .coeId .. | .coeQuot ..
  | .unglue .. => true
  | _ => false

theorem canonCore_elim {Φ : FaceCtx d} (f : Nat) (ctm : ConvTmFn) (cneut : ConvNeutFn) {t u : Tm d n} (A : Ty d n)
    (hA : Ty.hasEta A = false) (ht : Tm.isElim t = true) :
    convTmCanonCore f S ctm cneut Φ Γ t u A = convNeutBool cneut Φ Γ t u := by
  unfold convTmCanonCore
  dsimp only [Steps.bind_outcome, Steps.after_outcome, Steps.done_outcome]
  split
  case h_2 => simp [Ty.hasEta] at hA
  all_goals first | rfl | (split <;> first | rfl | (simp [Tm.isElim] at ht; done))

/-- Stuck terms at a type without an η rule are never told apart if the rules for stuck terms say so. -/
theorem TmNeverApart.ofNe {t u : Tm d n} {A A' T : Ty d n} (ht : Tm.isStripped S t) (hu : Tm.isStripped S u)
    (hA : HeadsTo S [] Γ A A') (hη : Ty.hasEta A' = false) (ht' : IsHeadTm S [] Γ t) (hu' : IsHeadTm S [] Γ u)
    (et : Tm.isElim t = true) (eu : Tm.isElim u = true) (h : NeNeverApart S [] Γ t u T) : TmNeverApart S [] Γ t u A :=
  .ofDirect ht hu hA fun w f ha => by
    have hl : convTmDirectCore f S (convTmWith w f S) (convNeutWith w f S) [] Γ t u A =
        convTmLazy f S (convTmWith w f S) (convNeutWith w f S) [] Γ t u A' := by
      simp only [convTmDirectCore, ha, CheckOutcome.bind, Steps.after_outcome, Steps.done_outcome]
      split <;> first | rfl | (simp [Ty.hasEta] at hη; done)
    rw [hl]
    unfold convTmLazy
    dsimp only [Steps.bind_outcome, Steps.after_outcome, Steps.done_outcome]
    cases h1 : headTm f false S [] Γ t with
    | error e => simp [CheckOutcome.bind]
    | outOfFuel s => simp [CheckOutcome.bind]
    | ok t1 =>
    cases h2 : headTm f false S [] Γ u with
    | error e => simp [CheckOutcome.bind]
    | outOfFuel s => simp [CheckOutcome.bind]
    | ok u1 =>
    obtain rfl := ht' _ _ _ h1
    obtain rfl := hu' _ _ _ h2
    simp only [CheckOutcome.bind]
    split
    · nofun
    rename_i hne
    cases h3 : headTm f true S [] Γ t1 with
    | error e => simp
    | outOfFuel s => simp
    | ok t2 =>
    cases h4 : headTm f true S [] Γ u1 with
    | error e => simp
    | outOfFuel s => simp
    | ok u2 =>
    obtain rfl := ht' _ _ _ h3
    obtain rfl := hu' _ _ _ h4
    have hc : convTmCanon f S (convTmWith w f S) (convNeutWith w f S) [] Γ t2 u2 A' =
        convNeutBool (convNeutWith w f S) [] Γ t2 u2 := by
      unfold convTmCanon
      dsimp only [Steps.bind_outcome, Steps.after_outcome, Steps.done_outcome]
      simp only [hne, ite_false]
      split
      · simp [Tm.isElim] at et
      split
      · simp [Tm.isElim] at eu
      exact canonCore_elim f _ _ A' hη et
    simp only [hc, convNeutBool]
    cases hn : convNeutWith w f S [] Γ t2 u2 with
    | error e => simp [CheckOutcome.bind]
    | outOfFuel s => simp [CheckOutcome.bind]
    | ok r => obtain rfl := h w f r hn; simp [CheckOutcome.bind]

/-! ### Six more rules, one of which needs an assumption of its own -/

/-- Universes at two ways of writing one level. -/
theorem TyNeverApart.u {l1 l2 : Lvl} (h : Lvl.eqDec l1 l2 = true) : TyNeverApart S [] Γ (.u l1) (.u l2) := by
  refine TyNeverApart.ofCore (fun _ => nofun) (isHead_value rfl) (isHead_value rfl) fun w f ha hb hne => ?_
  simp only [convTyDirectCore, ha, hb, CheckOutcome.bind, Steps.after_outcome, Steps.done_outcome, hne, ite_false, h]
  nofun

/-- A name at two ways of writing its levels. -/
theorem NeNeverApart.const {Φ : FaceCtx d} {c : DeclId} {ls1 ls2 : List Lvl} {D : Decl} (hc : S.lookup c = some D)
    (hn : Nat.beq ls1.length D.levelParams = true) (hl : Lvl.listEqDec ls1 ls2 = true) :
    NeNeverApart S Φ Γ (.const c ls1) (.const c ls2) (D.ty.lsubst ls1).closedShiftFast := by
  intro w fuel r h
  cases fuel with
  | zero => cases h
  | succ f =>
    simp only [convNeutWith, convNeutStep, hc, hn, hl, ite_true, Bool.and_self] at h
    cases h; rfl

/-- A stuck composition or coercion. -/
theorem NeNeverApart.com {Φ : FaceCtx d} {A1 A2 : Ty (d + 1) n} {r1 r1' r2 r2' : Dim d} {φ1 φ2 : Cof d}
    {t1 t2 : Tm (d + 1) n} {b1 b2 : Tm d n}
    (hr : entailsDec d Φ (.ceq r1 r2) = true) (hr' : entailsDec d Φ (.ceq r1' r2') = true) (hφ : cofEqDec d Φ φ1 φ2 = true)
    (hA : TyNeverApart S Φ.dshiftFast Γ.dshiftFast A1 A2)
    (ht : TmNeverApart S (φ1.dshiftFast :: Φ.dshiftFast) Γ.dshiftFast t1 t2 A1)
    (hb : TmNeverApart S Φ Γ b1 b2 (A1.dsubst1Fast r1)) :
    NeNeverApart S Φ Γ (.com A1 r1 r1' φ1 t1 b1) (.com A2 r2 r2' φ2 t2 b2) (A1.dsubst1Fast r1') := by
  intro w fuel r h
  cases fuel with
  | zero => cases h
  | succ f =>
    simp only [convNeutWith, convNeutStep, hr, hr', hφ, Bool.and_self, ite_true] at h
    exact ite_some (convAnd_ne (hA w f) (convAnd_ne (ht w f) (hb w f))) h

/-- A recursion that is stuck on a list. -/
theorem NeNeverApart.listRec {Φ : FaceCtx d} {C1 C2 : Ty d (n + 1)} {z1 z2 x1 x2 : Tm d n} {c1 c2 : Tm d (n + 3)}
    {T A : Ty d n} (hx : NeNeverApart S Φ Γ x1 x2 T) (hT : HeadsTo S Φ Γ T (.list A))
    (hC : TyNeverApart S Φ (.snoc Γ (.list A)) C1 C2) (hz : TmNeverApart S Φ Γ z1 z2 (C1.tsubst1Fast .nil))
    (hc : TmNeverApart S Φ (.snoc (.snoc (.snoc Γ A) (.list A.tshiftFast)) C1.listMotiveFast) c1 c2
      (C1.tsubstFast .listStep)) :
    NeNeverApart S Φ Γ (.listRec C1 z1 c1 x1) (.listRec C2 z2 c2 x2) (C1.tsubst1Fast x1) := by
  intro w fuel r h
  cases fuel with
  | zero => cases h
  | succ f =>
    simp only [convNeutWith, convNeutStep] at h
    obtain ⟨a, ha, h⟩ := CheckOutcome.bind_ok h
    obtain rfl := hx _ _ _ ha
    obtain ⟨X, hX, h⟩ := CheckOutcome.bind_ok h
    obtain rfl := hT _ _ hX
    exact ite_some (convAnd_ne (hC w f) (convAnd_ne (hz w f) (hc w f))) h

/-- The evaluator computes `squash` at the ends of its path, so, as for `lift`, both
have to be in head normal form. -/
theorem TmNeverApart.squash {A : Ty d n} {x1 x2 y1 y2 : Tm d n} {r1 r2 : Dim d}
    (h1 : IsHeadTm S [] Γ (.squash x1 y1 r1)) (h2 : IsHeadTm S [] Γ (.squash x2 y2 r2))
    (hr : entailsDec d [] (.ceq r1 r2) = true)
    (hx : TmNeverApart S [] Γ x1 x2 (.trunc A)) (hy : TmNeverApart S [] Γ y1 y2 (.trunc A)) :
    TmNeverApart S [] Γ (.squash x1 y1 r1) (.squash x2 y2 r2) (.trunc A) := by
  refine TmNeverApart.ofCanon (plain _) rfl (isHead_value rfl) rfl h1 h2 fun w f hne => ?_
  simp only [convTmCanon, hne, ite_false, convTmCanonCore, hr, ite_true]
  exact convAnd_ne (hx w f) (hy w f)

/-- Literal evaluation never gives the two terms different values. -/
def LitNeverApart (S : Sig) (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) : Prop :=
  ∀ f a b, evalNatLit f S Φ Γ t = .ok (some a) → evalNatLit f S Φ Γ u = .ok (some b) → a = b

theorem isHead_succ (k : Tm d n) : IsHeadTm S [] Γ (.succ k) := by
  intro fuel b X hX
  have hv : headTm (fuel + 1) b S [] Γ (.succ k) = .ok (.succ k) := headTm_of_ok rfl
  have := headTm_mono_ok (Nat.le_succ fuel) hX
  rw [hv] at this; cases this; rfl

/-- `succ` at `Nat`, if literal evaluation agrees. -/
theorem TmNeverApart.succ {k1 k2 : Tm d n}
    (hl : (hasLitArg k1 || hasLitArg k2) = true → LitNeverApart S [] Γ (.succ k1) (.succ k2))
    (h : TmNeverApart S [] Γ k1 k2 .nat) : TmNeverApart S [] Γ (.succ k1) (.succ k2) .nat := by
  refine .ofDirect ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (isHead_value rfl) fun w f ha => ?_
  have lazy : convTmLazy f S (convTmWith w f S) (convNeutWith w f S) [] Γ (.succ k1) (.succ k2) .nat ≠ .ok false := by
    unfold convTmLazy
    dsimp only [Steps.bind_outcome, Steps.after_outcome, Steps.done_outcome]
    cases h1 : headTm f false S [] Γ (.succ k1) with
    | error e => simp [CheckOutcome.bind]
    | outOfFuel s => simp [CheckOutcome.bind]
    | ok t1 =>
    cases h2 : headTm f false S [] Γ (.succ k2) with
    | error e => simp [CheckOutcome.bind]
    | outOfFuel s => simp [CheckOutcome.bind]
    | ok u1 =>
    obtain rfl := isHead_succ _ _ _ _ h1
    obtain rfl := isHead_succ _ _ _ _ h2
    simp only [CheckOutcome.bind]
    split
    · nofun
    rename_i hne
    cases h3 : headTm f true S [] Γ (.succ k1) with
    | error e => simp
    | outOfFuel s => simp
    | ok t2 =>
    cases h4 : headTm f true S [] Γ (.succ k2) with
    | error e => simp
    | outOfFuel s => simp
    | ok u2 =>
    obtain rfl := isHead_succ _ _ _ _ h3
    obtain rfl := isHead_succ _ _ _ _ h4
    simp only [convTmCanon, hne, ite_false, convTmCanonCore, natCanon]
    exact h w f
  simp only [convTmDirectCore, ha, CheckOutcome.bind, Steps.after_outcome, Steps.done_outcome, convNatLit]
  split
  · rename_i hc
    cases e1 : evalNatLit f S [] Γ (.succ k1) with
    | error e => simp
    | outOfFuel s => simp
    | ok o1 =>
    cases o1 with
    | none => exact lazy
    | some a =>
    cases e2 : evalNatLit f S [] Γ (.succ k2) with
    | error e => simp
    | outOfFuel s => simp
    | ok o2 =>
    cases o2 with
    | none => exact lazy
    | some b => obtain rfl := hl hc _ _ _ e1 e2; simp
  · exact lazy

/-- Without a literal in either term, nothing more is needed. -/
theorem TmNeverApart.succ_noLit {k1 k2 : Tm d n} (h1 : hasLitArg k1 = false) (h2 : hasLitArg k2 = false)
    (h : TmNeverApart S [] Γ k1 k2 .nat) : TmNeverApart S [] Γ (.succ k1) (.succ k2) .nat :=
  .succ (by simp [h1, h2]) h

/-! ### The form that an induction on fuel can use

The theorems above suppose something about the parts at every fuel. To prove by induction on fuel that equal types are
never told apart, one needs each theorem at one fuel: parts at `f`, whole at `f + 1`. The proofs above give that. This
is the one for function types, and the theorem above follows from it. -/

def TyNotApartAt (f : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n) : Prop :=
  ∀ w, convTyWith w f S Φ Γ A B ≠ .ok false

theorem TyNotApartAt.pi {f : Nat} {A1 A2 : Ty d n} {B1 B2 : Ty d (n + 1)}
    (hA : TyNotApartAt f S [] Γ A1 A2) (hB : TyNotApartAt f S [] (.snoc Γ A1) B1 B2) :
    TyNotApartAt (f + 1) S [] Γ (.pi A1 B1) (.pi A2 B2) := by
  intro w
  simp only [convTyWith, convTyStep, List.isEmpty, ite_true]
  split
  · nofun
  rename_i hne
  simp only [convTyDirect, convTyDirectCore]
  cases ha : headTy f S [] Γ (.pi A1 B1) with
  | error e => simp [CheckOutcome.bind]
  | outOfFuel s => simp [CheckOutcome.bind]
  | ok X =>
    cases hb : headTy f S [] Γ (.pi A2 B2) with
    | error e => simp [CheckOutcome.bind]
    | outOfFuel s => simp [CheckOutcome.bind]
    | ok Y =>
      obtain rfl := isHead_value (S := S) (Γ := Γ) rfl f X ha
      obtain rfl := isHead_value (S := S) (Γ := Γ) rfl f Y hb
      simp only [CheckOutcome.bind, Steps.after_outcome, Steps.done_outcome, hne, ite_false]
      exact convAnd_ne (hA w) (hB w)

example {A1 A2 : Ty d n} {B1 B2 : Ty d (n + 1)}
    (hA : TyNeverApart S [] Γ A1 A2) (hB : TyNeverApart S [] (.snoc Γ A1) B1 B2) :
    TyNeverApart S [] Γ (.pi A1 B1) (.pi A2 B2) := by
  intro w fuel
  cases fuel with
  | zero => nofun
  | succ f => exact TyNotApartAt.pi (fun w => hA w f) (fun w => hB w f) w
end Feijoa.Kernel
