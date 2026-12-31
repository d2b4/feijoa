import Feijoa.Kernel.Eval.Shared.Eval

/-!
# Head normal forms (`Feijoa.Kernel.Eval.Head`)

`headTm` and `headTy` are what the literal evaluator, conversion, the checker and the extractor call. They
run the evaluator that computes each argument once (`Shared.whnfTm`), or its specification
`Kernel.whnfTm`, by `GlueCmp.head` (ADR-36). `HeadSound.lean` proves what the callers need of them.
-/

namespace Feijoa.Kernel

open Feijoa.Syntax

variable [cmp : GlueCmp]

/-- The head normal form of a term. With `unfoldConst = false`, a constant at the head stays. -/
@[inline] def headTm (fuel : Nat) (unfoldConst : Bool) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (t : Tm d n) : CheckOutcome (Tm d n) :=
  match cmp.head with
  | .shared => Shared.whnfTm fuel unfoldConst S Φ Γ t
  | .terms => whnfTm fuel unfoldConst S Φ Γ t

/-- The head normal form of a type. -/
@[inline] def headTy (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A : Ty d n) :
    CheckOutcome (Ty d n) :=
  match cmp.head with
  | .shared => Shared.whnfTy fuel S Φ Γ A
  | .terms => whnfTy fuel S Φ Γ A

end Feijoa.Kernel
