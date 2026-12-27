import Lean

/-!
# Kernel-only reflexivity for `--verify` certificates (`Feijoa/Extract/KernelRfl.lean`)

`feijoa extract --verify` emits `theorem exported_matches_ir : exported = IRExpr.eval exportedIR ()`.
Proving it with term-mode `rfl` makes the elaborator's `isDefEq` unfold both sides before the kernel
sees the proof. For entries that compute through the `Q` quotient of `lib/Numbers` that unfolding
exceeded the default `maxHeartbeats` (issue #261), while the kernel checks the same `Eq.refl` in
about a second.

`kernel_rfl` skips the elaborator's check and hands `Eq.refl lhs : lhs = rhs` straight to the kernel,
as `decide +kernel` does for decidable propositions. It is outside the trusted base: the kernel checks
the auxiliary lemma when it is added, the goal is closed by that lemma at the goal's own type, and the
kernel checks the enclosing theorem against its stated type. A false equation fails with a kernel
error, never a proof (negative control in `tests/extraction.sh`, section on
`examples/surface/ExtractNumbers.fj`).
-/

namespace Feijoa.Extract

open Lean Elab Tactic Meta

/-- Close a goal `lhs = rhs` by `Eq.refl lhs`, checked by the kernel alone (issue #261). -/
elab "kernel_rfl" : tactic => closeMainGoalUsing `kernel_rfl fun goalTy _ => do
  let goalTy ← instantiateMVars goalTy
  if goalTy.hasMVar || goalTy.hasFVar then
    throwError "kernel_rfl: the goal must be closed, without metavariables or local hypotheses"
  -- A total match, not `Expr.eq?`, whose inlined `appFn!`/`appArg!` the env audit rejects.
  let lhs ← match goalTy with
    | .app (.app (.app (.const ``Eq _) _) lhs) _ => pure lhs
    | _ => throwError "kernel_rfl: the goal is not an equality"
  let pf ← mkEqRefl lhs
  let levelsInType := (collectLevelParams {} goalTy).params
  let lemmaLevels := (← Term.getLevelNames).reverse.filter levelsInType.contains
  let lemmaName ← withOptions (Elab.async.set · false) <| mkAuxLemma lemmaLevels goalTy pf
  return mkConst lemmaName (lemmaLevels.map .param)

end Feijoa.Extract
