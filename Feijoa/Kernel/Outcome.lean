import Feijoa.Syntax.Term
import Feijoa.Rules.CofDec.Defs

/-!
# Kernel Outcomes and Structured Diagnostics (`Feijoa.Kernel.Outcome`)

Defines `CheckOutcome` separating success (`.ok`), logical/typing rejection
(`.error`), and explicit fuel exhaustion (`.outOfFuel`), using a structured
`KernelError` enum (zero `String` inside the core kernel, keeping all kernel
theorems strictly within `[propext, Quot.sound]` per ADR-05).
-/

namespace Feijoa.Kernel

open Feijoa.Syntax

/-- How deep the elaborator, the kernel and the extractor recurse if `--fuel` is not given. More fuel
    never changes an answer (`checkSig_mono`), so this only says how much memory a run may take before
    it ends with `OUT_OF_FUEL` (`docs/design/kernel.md`, "The default fuel"). -/
def defaultFuel : Nat := 16384

/-- Kernel stage where a caller-supplied fuel budget was exhausted. -/
inductive FuelStage where
  | whnf
  | conv
  | check
  deriving DecidableEq, Repr

/-- Structured kernel rejection reasons (rendered to human/JSON diagnostics in `Feijoa.CLI`). -/
inductive KernelError where
  | unknownConst (c : DeclId)
  | notPi
  | notSigma
  | notPathP
  | notSum
  | notList
  | notTrunc
  | notId
  | badIdConstant
  | notQuot
  | notPushout
  | notBool
  | notNat
  | notEmpty
  | cannotInfer
  | typeMismatch
  | termMismatch
  | leftBoundaryMismatch
  | rightBoundaryMismatch
  | notInconsistent
  | coverNotEntailed
  | badOverlap
  | badCap
  | notDiscreteType
  | cofMismatch
  | notUniverse
  | invalidUniverseLevel
  | levelMismatch
  | levelArityMismatch
  | unboundLevelVar
  | notGlue
  | badGlueBoundary
  | glueEquivMismatch
  deriving DecidableEq, Repr

/-- Total outcome of any fuel-bounded kernel operation (ADR-04). -/
inductive CheckOutcome (α : Type) where
  | ok (val : α)
  | error (err : KernelError)
  | outOfFuel (stage : FuelStage)
  deriving DecidableEq, Repr

namespace CheckOutcome

def bind {α β : Type} (o : CheckOutcome α) (f : α → CheckOutcome β) : CheckOutcome β :=
  match o with
  | .ok a => f a
  | .error e => .error e
  | .outOfFuel s => .outOfFuel s

def map {α β : Type} (f : α → β) (o : CheckOutcome α) : CheckOutcome β :=
  match o with
  | .ok a => .ok (f a)
  | .error e => .error e
  | .outOfFuel s => .outOfFuel s

theorem bind_ok {α β : Type} {o : CheckOutcome α} {f : α → CheckOutcome β} {b : β}
    (h : o.bind f = .ok b) : ∃ a, o = .ok a ∧ f a = .ok b := by
  cases o with
  | ok a => exact ⟨a, rfl, h⟩
  | error e => cases h
  | outOfFuel s => cases h

theorem map_ok {α β : Type} {f : α → β} {o : CheckOutcome α} {b : β}
    (h : o.map f = .ok b) : ∃ a, o = .ok a ∧ f a = b := by
  cases o with
  | ok a => cases h; exact ⟨a, rfl, rfl⟩
  | error e => cases h
  | outOfFuel s => cases h

end CheckOutcome

/-- Fuel-refinement preorder on `CheckOutcome`: increasing fuel preserves any
    already-decided `.ok` value or `.error` diagnostic, while `.outOfFuel` may
    refine to any outcome. -/
def OutcomeLe {α : Type} (o₁ o₂ : CheckOutcome α) : Prop :=
  match o₁ with
  | .outOfFuel _ => True
  | .ok a => o₂ = .ok a
  | .error e => o₂ = .error e

namespace OutcomeLe

theorem refl {α : Type} (o : CheckOutcome α) : OutcomeLe o o := by
  cases o <;> simp [OutcomeLe]

theorem outOfFuel {α : Type} (s : FuelStage) (o₂ : CheckOutcome α) :
    OutcomeLe (.outOfFuel s) o₂ := trivial

theorem trans {α : Type} {o₁ o₂ o₃ : CheckOutcome α}
    (h₁ : OutcomeLe o₁ o₂) (h₂ : OutcomeLe o₂ o₃) : OutcomeLe o₁ o₃ := by
  cases o₁ with
  | outOfFuel _ => trivial
  | ok a => simp only [OutcomeLe] at h₁; rw [h₁] at h₂; exact h₂
  | error e => simp only [OutcomeLe] at h₁; rw [h₁] at h₂; exact h₂

theorem ok_eq {α : Type} {o₁ o₂ : CheckOutcome α} {a : α}
    (hle : OutcomeLe o₁ o₂) (h : o₁ = .ok a) : o₂ = .ok a := by
  rw [h] at hle; exact hle

theorem error_eq {α : Type} {o₁ o₂ : CheckOutcome α} {e : KernelError}
    (hle : OutcomeLe o₁ o₂) (h : o₁ = .error e) : o₂ = .error e := by
  rw [h] at hle; exact hle

theorem bind {α β : Type} {o₁ o₂ : CheckOutcome α} {f₁ f₂ : α → CheckOutcome β}
    (ho : OutcomeLe o₁ o₂) (hf : ∀ a, OutcomeLe (f₁ a) (f₂ a)) :
    OutcomeLe (o₁.bind f₁) (o₂.bind f₂) := by
  cases o₁ with
  | outOfFuel _ => trivial
  | ok a =>
      simp only [OutcomeLe] at ho
      rw [ho]
      exact hf a
  | error e =>
      simp only [OutcomeLe] at ho
      rw [ho]
      rfl

theorem map {α β : Type} (f : α → β) {o₁ o₂ : CheckOutcome α}
    (ho : OutcomeLe o₁ o₂) : OutcomeLe (o₁.map f) (o₂.map f) := by
  cases o₁ with
  | outOfFuel _ => trivial
  | ok a => simp only [OutcomeLe] at ho; rw [ho]; rfl
  | error e => simp only [OutcomeLe] at ho; rw [ho]; rfl

theorem ite {α : Type} {p : Prop} [h : Decidable p] {a₁ a₂ b₁ b₂ : CheckOutcome α}
    (ha : OutcomeLe a₁ a₂) (hb : OutcomeLe b₁ b₂) :
    OutcomeLe (if p then a₁ else b₁) (if p then a₂ else b₂) := by
  cases h with
  | isTrue hp => simp only [hp, ite_true]; exact ha
  | isFalse hp => simp only [hp, ite_false]; exact hb

end OutcomeLe

/-- `OutcomeLe` in the limit: what `o₁` decides, `o₂` decides in the same way with enough fuel. The
    second evaluator needs this form (ADR-36): it keeps values that were computed elsewhere, so no
    amount of fuel is fixed in advance. `OutcomeLe` is the case in which `o₂` does not depend on its
    argument. -/
def OutcomeEv {α : Type} (o₁ : CheckOutcome α) (o₂ : Nat → CheckOutcome α) : Prop :=
  ∃ F, ∀ F', F ≤ F' → OutcomeLe o₁ (o₂ F')

theorem OutcomeLe.ev {α : Type} {o₁ o₂ : CheckOutcome α} (h : OutcomeLe o₁ o₂) :
    OutcomeEv o₁ fun _ => o₂ := ⟨0, fun _ _ => h⟩

namespace OutcomeEv

theorem le {α : Type} {o₁ o₂ : CheckOutcome α} (h : OutcomeEv o₁ fun _ => o₂) : OutcomeLe o₁ o₂ :=
  let ⟨F, h⟩ := h; h F (Nat.le_refl F)

theorem refl {α : Type} (o : CheckOutcome α) : OutcomeEv o fun _ => o := (OutcomeLe.refl o).ev

theorem outOfFuel {α : Type} (s : FuelStage) (o₂ : Nat → CheckOutcome α) :
    OutcomeEv (.outOfFuel s) o₂ := ⟨0, fun _ _ => trivial⟩

theorem bind {α β : Type} {o₁ : CheckOutcome α} {o₂ : Nat → CheckOutcome α}
    {f₁ : α → CheckOutcome β} {f₂ : Nat → α → CheckOutcome β}
    (ho : OutcomeEv o₁ o₂) (hf : ∀ a, OutcomeEv (f₁ a) fun F => f₂ F a) :
    OutcomeEv (o₁.bind f₁) fun F => (o₂ F).bind (f₂ F) := by
  obtain ⟨F, ho⟩ := ho
  cases o₁ with
  | outOfFuel _ => exact ⟨0, fun _ _ => trivial⟩
  | ok a =>
      obtain ⟨G, hf⟩ := hf a
      refine ⟨F + G, fun F' h => ?_⟩
      show OutcomeLe (f₁ a) ((o₂ F').bind (f₂ F'))
      rw [show o₂ F' = .ok a from ho F' (Nat.le_trans (Nat.le_add_right F G) h)]
      exact hf F' (Nat.le_trans (Nat.le_add_left G F) h)
  | error e =>
      refine ⟨F, fun F' h => ?_⟩
      show OutcomeLe _ ((o₂ F').bind (f₂ F'))
      rw [show o₂ F' = .error e from ho F' h]
      exact .refl _

theorem ite {α : Type} {p : Prop} [h : Decidable p] {a₁ b₁ : CheckOutcome α}
    {a₂ b₂ : Nat → CheckOutcome α} (ha : OutcomeEv a₁ a₂) (hb : OutcomeEv b₁ b₂) :
    OutcomeEv (if p then a₁ else b₁) fun F => if p then a₂ F else b₂ F := by
  cases h with
  | isTrue hp => simp only [hp, ite_true]; exact ha
  | isFalse hp => simp only [hp, ite_false]; exact hb

theorem congr {α : Type} {o : CheckOutcome α} {o₂ o₂' : Nat → CheckOutcome α} (e : ∀ F, o₂ F = o₂' F)
    (h : OutcomeEv o o₂') : OutcomeEv o o₂ :=
  let ⟨F, h⟩ := h; ⟨F, fun F' hF => (h F' hF).trans (e F' ▸ .refl _)⟩

/-- Spend one unit of the fuel. -/
theorem pred {α : Type} {o : CheckOutcome α} {g : Nat → CheckOutcome α}
    (h : OutcomeEv o fun F => g (F + 1)) : OutcomeEv o g :=
  have ⟨F, h⟩ := h
  ⟨F + 1, fun F' hF => by
    obtain ⟨F', rfl⟩ := Nat.exists_eq_add_of_le hF
    have := h (F + F') (Nat.le_add_right _ _)
    rw [show F + 1 + F' = F + F' + 1 from Nat.succ_add F F']
    exact this⟩

theorem map {α β : Type} (f : α → β) {o₁ : CheckOutcome α} {o₂ : Nat → CheckOutcome α}
    (h : OutcomeEv o₁ o₂) : OutcomeEv (o₁.map f) fun F => (o₂ F).map f :=
  let ⟨F, h⟩ := h; ⟨F, fun F' hF => (h F' hF).map f⟩

end OutcomeEv

end Feijoa.Kernel
