import Feijoa.Kernel.Eval.Base

/-!
# Literal Evaluator Definitions (`Feijoa.Kernel.Eval.LitBase`, `M10.0n`)

Executable definitions for `evalNatLit` (`docs/design/numerals.md` §6.2), separated from
`Feijoa.Kernel.Eval.Lit`'s soundness and fuel-monotonicity proofs so `Feijoa.Kernel.Conv.Core`
does not wait on `Feijoa.Kernel.Eval.Sound` or `Feijoa.Kernel.Eval.Mono`.

All definitions stay strictly total and within `[propext, Quot.sound]`.
-/

namespace Feijoa.Kernel

open Feijoa.Syntax
open Feijoa.Rules

variable [cmp : GlueCmp]

/-! ## 1. The evaluator -/

/-- `succ` applied `j` times. -/
def succIter {d n : Nat} : Nat → Tm d n → Tm d n
  | 0, t => t
  | j + 1, t => .succ (succIter j t)

/-- Count leading syntactic `succ`s onto `j`: `peelSucc j (succ^i t) = (j + i, t)` with `t` not
    a `succ`. Structural, so a hand-written unary numeral costs no fuel. -/
def peelSucc {d n : Nat} (j : Nat) : Tm d n → Nat × Tm d n
  | .succ t => peelSucc (j + 1) t
  | t => (j, t)

/-- Result of the evaluator: `some (value, budget left)`, or `none` when the term is not computed
    by the evaluator (a neutral, or a recursion whose motive is not `Nat`). -/
abbrev LitResult := CheckOutcome (Option (Nat × Nat))

/-- Iterate `r ↦ ev (s[natLit i, natLit r])` `k` times from index `i`, one budget unit a step.
    Tail-recursive, so a long iteration uses constant stack. -/
def litIter {d n : Nat} (ev : Nat → Tm d n → LitResult) (s : Tm d (n + 2)) :
    Nat → Nat → Nat → Nat → LitResult
  | 0, _, r, b => .ok (some (r, b))
  | _ + 1, _, _, 0 => .outOfFuel .whnf
  | k + 1, i, r, b + 1 =>
      match ev b (s.tsubst2Fast (.natLit i) (.natLit r)) with
      | .ok (some (r', b')) => litIter ev s k (i + 1) r' b'
      | .ok none => .ok none
      | .error e => .error e
      | .outOfFuel st => .outOfFuel st

/-- `natRec Nat z s` over the value `cnt`: evaluate `z`, then iterate the step `cnt` times. -/
def litRecIter {d n : Nat} (ev : Nat → Tm d n → LitResult) (z : Tm d n) (s : Tm d (n + 2))
    (cnt b : Nat) : LitResult :=
  (ev b z).bind fun
    | none => .ok none
    | some (r0, b1) => litIter ev s cnt 0 r0 b1

/-- Add `j` to a reported value. -/
def litAdd (j : Nat) (o : LitResult) : LitResult :=
  o.map (Option.map fun p => (p.1 + j, p.2))

/-- `natRec Nat z s` over the value `cnt` (design note §6.2). A step `succ^c ih` adds `c` per unit,
    so the value is `z + c * cnt` with no iteration (`add` is such a recursion). A step that
    ignores its recursive result (`match` without recursion) is evaluated once: substituting the
    recursive call or `0` for it gives the same term. Any other step is iterated. -/
def litRec {d n : Nat} (ev : Nat → Tm d n → LitResult) (z : Tm d n) (s : Tm d (n + 2))
    (cnt b : Nat) : LitResult :=
  if (peelSucc 0 s).2 = .var 0 then litAdd ((peelSucc 0 s).1 * cnt) (ev b z)
  else
    match cnt with
    | 0 => ev b z
    | k + 1 =>
        let body0 := s.tsubst2Fast (.natLit k) (.natLit 0)
        if s.tsubst2Fast (.natLit k) (.natRec .nat z s (.natLit k)) = body0 then ev b body0
        else litRecIter ev z s (k + 1) b

/-- The evaluator on a term with no leading `succ`, given the evaluator `ev` one fuel level down.
    A constant, an annotation, or an application whose head reduces to a λ takes one head step and
    is evaluated again by `ev`. A `natRec` with motive `Nat` that a definition unfolds to therefore
    reaches `litRec`, where `whnfTm` would unroll it lazily, one fuel level per step. -/
def litHead (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (ev : Nat → Tm d n → LitResult) (b : Nat) : Tm d n → LitResult
  | .natLit k => .ok (some (k, b))
  | .zero => .ok (some (0, b))
  | .natRec .nat z s m =>
      (ev b m).bind fun
        | none => .ok none
        | some (cnt, b1) => litRec ev z s cnt b1
  | .const c ls =>
      match S.lookup c with
      | some ⟨_, .defDecl body, u⟩ =>
          if ls.length = u then ev b (body.lsubst ls).closedShiftFast else .ok none
      | _ => .ok none
  | .ann e _ => ev b e
  | .app f a =>
      (whnfTm fuel true S Φ Γ f).bind fun
        | .lam _ body => ev b (body.tsubst1Fast a)
        | _ => .ok none
  | t =>
      (whnfTm fuel true S Φ Γ t).bind fun
        | .natLit k => .ok (some (k, b))
        | .zero => .ok (some (0, b))
        | .succ u => litAdd 1 (ev b u)
        | _ => .ok none

/-- One fuel level of the evaluator: count the leading `succ`s, then evaluate the rest. -/
def litStep (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (ev : Nat → Tm d n → LitResult) (b : Nat) (t : Tm d n) : LitResult :=
  let p := peelSucc 0 t
  if p.1 = 0 then litHead fuel S Φ Γ ev b p.2 else litAdd p.1 (litHead fuel S Φ Γ ev b p.2)

/-- The evaluator with `fuel` levels and step budget `b`. -/
def litAll (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) : Nat → Nat → Tm d n → LitResult
  | 0 => fun _ _ => .outOfFuel .whnf
  | fuel + 1 => litStep fuel S Φ Γ (litAll S Φ Γ fuel)

/-- Step budget of one literal evaluation at fuel `fuel` (design note §6.2). -/
def litBudget (fuel : Nat) : Nat := fuel * 1024

/-- Fuel-bounded literal evaluation: `some r` when `t` computes to the numeral `r`. -/
def evalNatLit (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n) :
    CheckOutcome (Option Nat) :=
  (litAll S Φ Γ fuel (litBudget fuel) t).map (Option.map Prod.fst)

end Feijoa.Kernel
