import Feijoa.Kernel.Conv.Source
import Feijoa.Extract.Reduce.Defs

/-!
# Planted calls to proof-only twins for `feijoa-audit` (issue #349)

The kernel reducer, conversion and the extraction reducer each keep a definition that the proofs
reason about (`whnfTm`, `convTmWith`, `extWhnfTm`) beside the counted source whose `Id` run
production calls (`whnfTmFast`, `convTm`, `extWhnfTmFast`). `scripts/test-verify-gates.sh` runs
`feijoa-audit --cost-only --production-root …` on these definitions and checks that each call to a
twin is rejected for its stated reason, and that the calls to the runs pass. They live apart from
`FeijoaTests/AuditFixtures.lean` so that the other fixture runs do not load the kernel.
`FeijoaTests.lean` imports this module only so that `lake test` builds it; no test uses these
definitions.
-/

namespace FeijoaTests.AuditTwinFixtures

open Feijoa.Syntax Feijoa.Kernel Feijoa.Extract

/-- Runs the kernel reducer's proof-only definition `whnfTm` in place of `whnfTmFast`. -/
def whnfTmHit (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n) :
    CheckOutcome (Tm d n) :=
  whnfTm 1000 true S Φ Γ t

/-- Calls `whnfTmHit`, so it is clean itself but its compiled closure is not. -/
def viaWhnfTmHit (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n) : Bool :=
  match whnfTmHit S Φ Γ t with
  | .ok _ => true
  | _ => false

/-- Runs conversion's proof-only definition `convTmWith` in place of `convTm`. -/
def convTmWithHit (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n)
    (A : Ty d n) : CheckOutcome Bool :=
  convTmWith true 1000 S Φ Γ t u A

/-- Runs the extraction reducer's proof-only definition `extWhnfTm` in place of `extWhnfTmFast`. -/
def extWhnfTmHit (S : Sig) {d n : Nat} (t : Tm d n) : Option (Tm d n) :=
  extWhnfTm 1000 S t

/-- Runs the literal evaluator's proof-only definition `evalNatLit` in place of the `Id` run of
    `evalNatLitM` (a `Conv/Helpers.lean` source). -/
def evalNatLitHit (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n) :
    CheckOutcome (Option Nat) :=
  evalNatLit 1000 S Φ Γ t

/-- Calls only what production runs: the `Id` runs of the counted sources. -/
def runsClean (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) :
    Bool :=
  match whnfTmFast 1000 true S Φ Γ t, convTm 1000 S Φ Γ t u A, extWhnfTmFast 1000 S t with
  | .ok _, .ok true, some _ => true
  | _, _, _ => false

end FeijoaTests.AuditTwinFixtures
