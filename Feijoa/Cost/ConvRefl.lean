import Feijoa.Cost.TermEq
import Feijoa.Kernel.Conv.Source

/-!
# Conversion on equal inputs (`Feijoa.Cost.ConvRefl`, issue #342)

`convTyStepM` and `convTmStepM` (`Feijoa/Kernel/Conv/Source.lean`) first compare their two inputs
with the counted `{Ty,Tm}.beqM`, so on equal inputs conversion stops there: one step for the call
and the comparison's count, which `{Ty,Tm}.beqM_cost_le` bounds by the size of the input. The
bounds below do not mention the fuel, the signature, the face and variable contexts, or the type
of the terms: checking `t ≡ t` never unfolds a definition and never calls the reducer.

This module belongs to the `FeijoaCost` library. Only `Feijoa/Audit.lean` imports it.
-/

namespace Feijoa.Kernel

open Feijoa.Syntax

/-- Conversion of a term with itself, at any fuel above `0`, answers `.ok true` in at most one step
    plus the bound of `Tm.beqM_cost_le` for `t`, whatever the signature, the contexts and the type
    `A`. It says nothing about inputs that are convertible but not syntactically equal, such as
    `t` and its unfolding, and nothing at fuel `0`, where the answer is `.outOfFuel`. -/
theorem convTmWithM_refl_cost (tryFast : Bool) (fuel : Nat) (S : Sig) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n) (A : Ty d n) :
    (convTmWithM (m := Cost) tryFast (fuel + 1) S Φ Γ t t A).val = .ok true ∧
      (convTmWithM (m := Cost) tryFast (fuel + 1) S Φ Γ t t A).cost ≤
        1 + (t.size + t.cofSize + t.lvlSize) := by
  have h := Tm.beqM_cost_le t t
  simp only [convTmWithM, convTmStepM, Cost.bind_val, Cost.bind_cost, Cost.tick_cost,
    Tm.beqM_val, decide_true, Cost.pure_val, Cost.pure_cost]
  exact ⟨trivial, by omega⟩

/-- Conversion of a type with itself, at any fuel above `0`, answers `.ok true` in at most one step
    plus the bound of `Ty.beqM_cost_le` for `A`, whatever the signature and the contexts. It says
    nothing about types that are convertible but not syntactically equal, such as `El` of a code
    and the type it decodes to, and nothing at fuel `0`, where the answer is `.outOfFuel`. -/
theorem convTyWithM_refl_cost (tryFast : Bool) (fuel : Nat) (S : Sig) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (A : Ty d n) :
    (convTyWithM (m := Cost) tryFast (fuel + 1) S Φ Γ A A).val = .ok true ∧
      (convTyWithM (m := Cost) tryFast (fuel + 1) S Φ Γ A A).cost ≤
        1 + (A.size + A.cofSize + A.lvlSize) := by
  have h := Ty.beqM_cost_le A A
  simp only [convTyWithM, convTyStepM, Cost.bind_val, Cost.bind_cost, Cost.tick_cost,
    Ty.beqM_val, decide_true, Cost.pure_val, Cost.pure_cost]
  exact ⟨trivial, by omega⟩

end Feijoa.Kernel
