import Feijoa.Syntax.Term
import Feijoa.Syntax.Cof

/-!
# Questions of the comparison (`Feijoa.Kernel.Question`)
-/

namespace Feijoa.Kernel
open Feijoa.Syntax

/-- What the comparison of two types or terms asks. `fast` is the `tryFast` of `convTmWith`. -/
inductive Question where
  | ty (fast : Bool) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n)
  | tm (fast : Bool) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n)
  | neut (fast : Bool) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n)
  deriving DecidableEq

/-- What an answer to the question is: whether the two are equal, and for neutral terms also their type. -/
@[reducible] def Question.Answer : Question → Type
  | .ty .. => Bool
  | .tm .. => Bool
  | .neut (d := d) (n := n) .. => Option (Ty d n)

end Feijoa.Kernel
