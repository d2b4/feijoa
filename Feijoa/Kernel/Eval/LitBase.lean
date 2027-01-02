import Feijoa.Kernel.Eval.Head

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

/-! ### Arithmetic recognized by its definition

A recursion whose step adds or multiplies by a fixed number, truncated subtraction and division
with remainder take one unit of time per unit of a number when they are unrolled. The evaluator
recognizes them by the core of their definitions, whatever the names, and computes them with the
host's arithmetic. `Feijoa.Kernel.Eval.LitPrim` proves each value from the typing and equality
rules, so nothing here is trusted. -/

/-- Addition by recursion on its first argument (`add` in `lib/Foundations/Naturals.fj`). -/
def addBody {d n : Nat} : Tm d n :=
  .lam .nat (.lam .nat (.natRec .nat (.var 0) (.succ (.var 0)) (.var 1)))

/-- Multiplication by recursion on its first argument, over the addition `c ls`. -/
def mulBody {d n : Nat} (c : DeclId) (ls : List Lvl) : Tm d n :=
  .lam .nat (.lam .nat
    (.natRec .nat .zero (.app (.app (.const c ls) (.var 2)) (.var 0)) (.var 1)))

/-- Step of truncated subtraction, by recursion on the first argument. -/
def subStep {d n : Nat} : Tm d (n + 2) :=
  .lam .nat (.natRec .nat (.succ (.var 2)) (.app (.var 3) (.var 1)) (.var 0))

/-- Truncated subtraction (`sub`). -/
def subBody {d n : Nat} : Tm d n :=
  .lam .nat (.natRec (.pi .nat .nat) (.lam .nat .zero) subStep (.var 0))

/-- The type of a quotient with its remainder. -/
abbrev natPairTy {d n : Nat} : Ty d n := .sigma .nat .nat

/-- The type of division with remainder after its first argument. -/
abbrev divModTy {d n : Nat} : Ty d n := .pi .nat (.pi .nat (.pi .nat natPairTy))

/-- Base case of division with remainder. -/
def divModBase {d n : Nat} : Tm d n :=
  .lam .nat (.lam .nat (.lam .nat (.pair (.var 1) (.var 0))))

/-- Step of division with remainder. -/
def divModStep {d n : Nat} : Tm d (n + 2) :=
  .lam .nat (.lam .nat (.lam .nat
    (.natRec natPairTy
      (.app (.app (.app (.var 3) (.var 2)) (.succ (.var 1))) (.var 2))
      (.app (.app (.app (.var 5) (.var 4)) (.var 3)) (.var 1))
      (.var 0))))

/-- Division with remainder in accumulating form (`nat_div_mod`, Coq-HoTT's and Rocq's `divmod`). -/
def divModBody {d n : Nat} : Tm d n :=
  .lam .nat (.natRec divModTy divModBase divModStep (.var 0))

/-- The body that the constant `c` unfolds to at the levels `ls`. -/
def constBody? (S : Sig) (c : DeclId) (ls : List Lvl) : Option (Tm 0 0) :=
  match S.lookup c with
  | some ⟨_, .defDecl body, u⟩ => if ls.length = u then some (body.lsubst ls) else none
  | _ => none

/-- `c` is addition. -/
def isAddConst (S : Sig) (c : DeclId) (ls : List Lvl) : Bool :=
  match constBody? S c ls with
  | some b => b.beqFast addBody
  | none => false

/-- `c` is multiplication over an addition. -/
def isMulConst (S : Sig) (c : DeclId) (ls : List Lvl) : Bool :=
  match constBody? S c ls with
  | some b =>
      match b with
      | .lam _ (.lam _ (.natRec _ _ (.app (.app (.const c' ls') _) _) _)) =>
          b.beqFast (mulBody c' ls') && isAddConst S c' ls'
      | _ => false
  | none => false

/-- A binary operation with a closed form as the step of a recursion. -/
inductive LitOp where
  | add
  | mul
  deriving DecidableEq

/-- The operation that the constant `c` is. -/
def litOp? (S : Sig) (c : DeclId) (ls : List Lvl) : Option LitOp :=
  if isAddConst S c ls then some .add else if isMulConst S c ls then some .mul else none

/-- `t` when `s` is `t` under two more variables that it does not use. -/
def unshift2? {d n : Nat} (s : Tm d (n + 2)) : Option (Tm d n) :=
  let t := s.tsubst2Fast .zero .zero
  if t.tshiftFast.tshiftFast.beqFast s then some t else none

/-- A recursion step that applies an operation to a fixed number and the recursive result, in this
    order: the operation and the number. -/
def litStepOp? (S : Sig) {d n : Nat} : Tm d (n + 2) → Option (LitOp × Tm d n)
  | .app (.app (.const c ls) a) (.var 0) =>
      match litOp? S c ls with
      | some op => (unshift2? a).map (op, ·)
      | none => none
  | _ => none

/-- Where `natPow` splits an exponent. -/
def powSplit : Nat := 2147483648

/-- `a ^ n`. Lean stops the program on an exponent of 2³² or more, which a large `--fuel` allows,
    so such an exponent is split. -/
def natPow (a n : Nat) : Nat :=
  if n < powSplit then a ^ n else (a ^ powSplit) ^ (n / powSplit) * a ^ (n % powSplit)

/-- `cnt` steps with the operation `op` and the number `a`, from `r`. -/
def LitOp.iter : LitOp → Nat → Nat → Nat → Nat
  | .add, a, cnt, r => r + a * cnt
  | .mul, a, cnt, r => r * natPow a cnt

/-- What one step with the operation and the number `a` takes from the budget when it is unrolled. -/
def LitOp.weight : LitOp → Nat → Nat
  | .add, _ => 1
  | .mul, a => a + 1

/-- About how many binary digits `op.iter a cnt r` has. -/
def LitOp.digits : LitOp → Nat → Nat → Nat → Nat
  | .add, a, cnt, r => max r.log2 (a.log2 + cnt.log2)
  | .mul, a, cnt, r => r.log2 + a.log2 * cnt

/-- About how many binary digits a number may have that a closed form computes, 512 KiB of them. When
    the evaluator goes on with such a number unit by unit, it holds one number for each level of fuel. -/
def litDigits : Nat := 4194304

/-- What `cnt` steps from `r` cost: one budget unit, and one more per 1,024 binary digits of the
    result, but no more than unrolled steps. A result of more than `litDigits` digits costs what
    unrolled steps cost. So the budget also bounds the size of the numbers computed. -/
def LitOp.cost (op : LitOp) (a cnt r : Nat) : Nat :=
  if op.digits a cnt r ≤ litDigits then min (cnt * op.weight a - 1) (op.digits a cnt r / 1024 + 1)
  else cnt * op.weight a - 1

/-- The first argument of truncated subtraction, when `f` is subtraction applied to one. -/
def subArg? (S : Sig) {d n : Nat} : Tm d n → Option (Tm d n)
  | .app (.const c ls) a =>
      match constBody? S c ls with
      | some b => if b.beqFast subBody then some a else none
      | none => none
  | _ => none

/-- The arguments of division with remainder, when `p` is a call of it. -/
def divModArgs? (S : Sig) {d n : Nat} : Tm d n → Option (Tm d n × Tm d n × Tm d n × Tm d n)
  | .app (.app (.app (.app (.const c ls) x) y) q) u =>
      match constBody? S c ls with
      | some b => if b.beqFast divModBody then some (x, y, q, u) else none
      | none => none
  | _ => none

/-- The quotient that division with remainder reports for `x` steps from `q` and `u`. -/
def divModQuot (x y q u : Nat) : Nat := if x ≤ u then q else q + (x - u - 1) / (y + 1) + 1

/-- What is left to the next multiple of `y + 1` after `x` steps from `u`. -/
def divModRest (x y u : Nat) : Nat := if x ≤ u then u - x else y - (x - u - 1) % (y + 1)

/-- Evaluate a number, and go on with its value and the budget left. -/
def litThen (o : LitResult) (k : Nat → Nat → LitResult) : LitResult :=
  o.bind fun
    | none => .ok none
    | some (v, b) => k v b

/-- `cnt` steps with the operation `op` and the number `a`, from `z`, in closed form. -/
def litOpIter {d n : Nat} (ev : Nat → Tm d n → LitResult) (op : LitOp) (z a : Tm d n)
    (cnt b : Nat) : LitResult :=
  litThen (ev b z) fun r0 b1 => litThen (ev b1 a) fun av b2 =>
    if op.cost av cnt r0 ≤ b2 then .ok (some (op.iter av cnt r0, b2 - op.cost av cnt r0))
    else .outOfFuel .whnf

/-- `natRec Nat z s` over the value `cnt` (design note §6.2). A step `succ^c ih` adds `c` per unit,
    so the value is `z + c * cnt` with no iteration (`add` is such a recursion). A step that
    ignores its recursive result (`match` without recursion) is evaluated once: substituting the
    recursive call or `0` for it gives the same term. A step that adds a fixed number to the
    recursive result, or multiplies it by one, has a closed form too (`mul` and `nat_pow` are such
    recursions). Any other step is iterated. -/
def litRec (S : Sig) {d n : Nat} (ev : Nat → Tm d n → LitResult) (z : Tm d n) (s : Tm d (n + 2))
    (cnt b : Nat) : LitResult :=
  if (peelSucc 0 s).2 = .var 0 then litAdd ((peelSucc 0 s).1 * cnt) (ev b z)
  else
    match cnt with
    | 0 => ev b z
    | k + 1 =>
        let body0 := s.tsubst2Fast (.natLit k) (.natLit 0)
        if s.tsubst2Fast (.natLit k) (.natRec .nat z s (.natLit k)) = body0 then ev b body0
        else
          match cmp.lit, litStepOp? S s with
          | .unrolled, _ | _, none => litRecIter ev z s (k + 1) b
          | _, some (op, a) => litOpIter ev op z a (k + 1) b

/-! ### Calls of subtraction and division

A definition computes `sub x y` by looking at the head of `x` and then at the head of `y`, so it needs
neither argument as a whole: `sub x y` is `0` as soon as the head of `x` is `0`, whatever it would
take to compute `x` in another way. The closed form needs numbers. So it is used only when `litArith`
finds them by arithmetic alone, in a bounded number of steps, and the definition computes any other
call. `Feijoa.Kernel.Eval.LitArith` proves that both ways give the same number, so nothing that the
definition computes is lost.

`litArith` asks for the arguments in the order of the definition, and not for one that the definition
drops: the divisor when no round is completed, for example. For a quotient the definition only counts
the divisor and the rest down, as far as the dividend goes. So `litArith` gives up on those two when
they are much longer than the dividend. Otherwise a recursion that passes a huge number along without
using it would compute that number at each step. -/

/-- What `op.iter a cnt r` costs `litArith`: one step, and one more per 65,536 binary digits. -/
def LitOp.arithCost (op : LitOp) (a cnt r : Nat) : Nat := op.digits a cnt r / 65536 + 1

/-- Go on with a number and the steps left. -/
def arithThen (o : Option (Nat × Nat)) (k : Nat → Nat → Option (Nat × Nat)) : Option (Nat × Nat) :=
  match o with
  | some (r, b) => k r b
  | none => none

/-- `v`, if its cost `c` is at most the steps left. -/
def arithPay (v c b : Nat) : Option (Nat × Nat) := if c ≤ b then some (v, b - c) else none

/-- The numbers that variables stand for, where they are known. -/
abbrev NatEnv (n : Nat) := Fin n → Option Nat

/-- No variable has a known value. -/
def NatEnv.unknown {n : Nat} : NatEnv n := fun _ => none

/-- One more variable, with the value `k`. -/
def NatEnv.push {n : Nat} (ρ : NatEnv n) (k : Nat) : NatEnv (n + 1)
  | ⟨0, _⟩ => some k
  | ⟨i + 1, h⟩ => ρ ⟨i, Nat.lt_of_succ_lt_succ h⟩

/-- An evaluator for the terms of any context: the largest size of a number, the steps left, the values
    of the variables, and the term. -/
abbrev ArithEval (d : Nat) := Nat → Nat → {n : Nat} → NatEnv n → Tm d n → Option (Nat × Nat)

/-- `t` when `s` is `t` under one more variable that it does not use. -/
def unshift1? {d n : Nat} (s : Tm d (n + 1)) : Option (Tm d n) :=
  let t := s.tsubst1Fast .zero
  if t.tshiftFast.beqFast s then some t else none

/-- `cnt` steps of a recursion from the value `r` at `i`. -/
def arithIter (step : Nat → Nat → Nat → Option (Nat × Nat)) : Nat → Nat → Nat → Nat → Option (Nat × Nat)
  | 0, _, r, b => some (r, b)
  | k + 1, i, r, b => arithThen (step i r b) fun r b => arithIter step k (i + 1) r b

/-- A recursion into `Nat` over the value `cnt` of its scrutinee. No product or power in it may
    have more than about `w` binary digits. A step that needs the recursive result is evaluated for each
    number below `cnt`, with that number and the result so far as the values of its two variables. -/
def litArithRec (S : Sig) {d n : Nat} (ev : ArithEval d) (ρ : NatEnv n) (z : Tm d n)
    (s : Tm d (n + 2)) (w cnt b : Nat) : Option (Nat × Nat) :=
  match cnt with
  | 0 => ev w b ρ z
  | k + 1 =>
      if s = .succ (.var 0) then
        arithThen (ev w b ρ z) fun r b => arithPay (r + (k + 1)) (LitOp.arithCost .add 1 (k + 1) r) b
      else
        match litStepOp? S s with
        | some (op, a) =>
            arithThen (ev w b ρ z) fun r b => arithThen (ev w b ρ a) fun av b =>
              if op.digits av (k + 1) r ≤ w ∧ op.arithCost av (k + 1) r ≤ b then
                some (op.iter av (k + 1) r, b - op.arithCost av (k + 1) r)
              else none
        | none =>
            match unshift1? s with
            -- A case distinction, such as the one on the divisor in `nat_div`.
            | some t => ev w b (ρ.push k) t
            | none =>
                arithThen (ev w b ρ z) fun r b =>
                  arithIter (fun i r b => ev w b ((ρ.push i).push r) s) (k + 1) 0 r b

/-- How many more binary digits than the dividend a number may have that a quotient only counts down. -/
def arithSlack : Nat := 4096

/-- Go on with the number `t`, if `c` holds, and with `0` otherwise. -/
def arithIf {d n : Nat} (c : Prop) [Decidable c] (ev : Nat → Tm d n → Option (Nat × Nat)) (t : Tm d n)
    (b : Nat) (k : Nat → Nat → Option (Nat × Nat)) : Option (Nat × Nat) :=
  if c then arithThen (ev b t) k else k 0 b

/-- The quotient (`fst`) or the rest of a division with remainder. For a quotient the definition drops
    the rest `u` if the dividend is `0`. It uses the divisor `y` only after the first round, and for a
    quotient only if there is a step left then. The accumulator `q` is not used for the rest. -/
def litArithDivMod (S : Sig) {d n : Nat} (ev : ArithEval d) (ρ : NatEnv n) (p : Tm d n)
    (fst : Bool) (w b : Nat) : Option (Nat × Nat) :=
  match divModArgs? S p with
  | some (x, y, q, u) =>
      arithThen (ev w b ρ x) fun xv b =>
        let w' := if fst then min w (xv.log2 + arithSlack) else w
        arithIf (xv ≠ 0 ∨ fst = false) (ev w' · ρ) u b fun uv b =>
          arithIf (uv < xv ∧ (uv + 1 < xv ∨ fst = false)) (ev w' · ρ) y b fun yv b =>
            arithIf (fst = true) (ev w · ρ) q b fun qv b =>
              some (if fst then divModQuot xv yv qv uv else divModRest xv yv uv, b)
  | none => none

/-- One level of `litArith`, given the level below. -/
def litArithStep (S : Sig) {d n : Nat} (ev : ArithEval d) (w b : Nat) (ρ : NatEnv n) :
    Tm d n → Option (Nat × Nat)
  | .var x => (ρ x).bind fun k => arithPay k (k.log2 / 65536) b
  | .natLit k => arithPay k (k.log2 / 65536) b
  | .zero => some (0, b)
  | .succ t => arithThen (ev w b ρ t) fun v b => some (v + 1, b)
  | .ann e _ => ev w b ρ e
  | .const c ls =>
      match constBody? S c ls with
      | some body => ev w b ρ body.closedShiftFast
      | none => none
  | .natRec .nat z s m => arithThen (ev w b ρ m) fun cnt b => litArithRec S ev ρ z s w cnt b
  | .app f y =>
      match subArg? S f with
      | some x =>
          arithThen (ev w b ρ x) fun xv b =>
            if xv = 0 then some (0, b) else arithThen (ev w b ρ y) fun yv b => some (xv - yv, b)
      | none =>
          match f with
          | .const c ls =>
              match constBody? S c ls with
              | some body =>
                  match (body.closedShiftFast : Tm d n) with
                  | .lam .nat t => ev w b ρ (t.tsubst1Fast y)
                  | _ => none
              | none => none
          | .app (.const c ls) x =>
              match constBody? S c ls with
              | some body =>
                  match (body.closedShiftFast : Tm d n) with
                  | .lam .nat (.lam .nat t) => ev w b ρ (t.tsubst2Fast x y)
                  | _ => none
              | none => none
          | _ => none
  | .fst p => litArithDivMod S ev ρ p true w b
  | .snd p => litArithDivMod S ev ρ p false w b
  | _ => none

/-- The value of a term built from numerals, `succ`, sums, products, powers, truncated differences,
    quotients, remainders and other recursions into `Nat`, with the steps left: at most `g` calls deep, in
    at most `b` steps, and with no product or power of more than about `w` binary digits. Definitions with
    one or two numbers as arguments are unfolded. `ρ` holds the values of variables. `none` says nothing
    about the term. -/
def litArith (S : Sig) {d : Nat} : Nat → ArithEval d
  | 0 => fun _ _ {_} _ _ => none
  | g + 1 => fun w b {_} ρ t => match b with
      | 0 => none
      | b + 1 => litArithStep S (litArith S g) w b ρ t

/-- How deep `litArith` looks into the arguments of one call. -/
def arithDepth : Nat := 1024

/-- How many steps `litArith` takes for one call. They do not depend on `--fuel`, so that more fuel
    never changes which way computes a call. -/
def arithSteps : Nat := 16384

/-! ### The closed forms of `LitWay.noLoops`

What the checker used until 2027-01. It knows no values of variables, so a recursion whose step has no closed form
gives no number, and the call around it is unrolled. The program does not run it. It is kept to prove that what was
accepted with it is accepted (`litCall?_noLoops`, `convTm_le`, `checkDecl_of_with`). -/

namespace NoLoops

/-- A recursion into `Nat` over the value `cnt` of its scrutinee `m`. No product or power in it may
    have more than about `w` binary digits. -/
def litArithRec (S : Sig) {d n : Nat} (ev : Nat → Tm d n → Option (Nat × Nat)) (z : Tm d n)
    (s : Tm d (n + 2)) (m : Tm d n) (w cnt b : Nat) : Option (Nat × Nat) :=
  match cnt with
  | 0 => ev b z
  | k + 1 =>
      if s = .succ (.var 0) then
        arithThen (ev b z) fun r b => arithPay (r + (k + 1)) (LitOp.arithCost .add 1 (k + 1) r) b
      else
        match litStepOp? S s with
        | some (op, a) =>
            arithThen (ev b z) fun r b => arithThen (ev b a) fun av b =>
              if op.digits av (k + 1) r ≤ w ∧ op.arithCost av (k + 1) r ≤ b then
                some (op.iter av (k + 1) r, b - op.arithCost av (k + 1) r)
              else none
        | none =>
            -- A case distinction on a numeral, such as the one on the divisor in `nat_div`.
            let body0 := s.tsubst2Fast (.natLit k) (.natLit 0)
            if m = .natLit (k + 1) ∧ s.tsubst2Fast (.natLit k) (.natRec .nat z s (.natLit k)) = body0
            then ev b body0 else none

/-- The quotient (`fst`) or the rest of a division with remainder. For a quotient the definition drops
    the rest `u` if the dividend is `0`. It uses the divisor `y` only after the first round, and for a
    quotient only if there is a step left then. The accumulator `q` is not used for the rest. -/
def litArithDivMod (S : Sig) {d n : Nat} (ev : Nat → Nat → Tm d n → Option (Nat × Nat)) (p : Tm d n)
    (fst : Bool) (w b : Nat) : Option (Nat × Nat) :=
  match divModArgs? S p with
  | some (x, y, q, u) =>
      arithThen (ev w b x) fun xv b =>
        let w' := if fst then min w (xv.log2 + arithSlack) else w
        arithIf (xv ≠ 0 ∨ fst = false) (ev w') u b fun uv b =>
          arithIf (uv < xv ∧ (uv + 1 < xv ∨ fst = false)) (ev w') y b fun yv b =>
            arithIf (fst = true) (ev w) q b fun qv b =>
              some (if fst then divModQuot xv yv qv uv else divModRest xv yv uv, b)
  | none => none

/-- One level of `litArith`, given the level below. -/
def litArithStep (S : Sig) {d n : Nat} (ev : Nat → Nat → Tm d n → Option (Nat × Nat)) (w b : Nat) :
    Tm d n → Option (Nat × Nat)
  | .natLit k => arithPay k (k.log2 / 65536) b
  | .zero => some (0, b)
  | .succ t => arithThen (ev w b t) fun v b => some (v + 1, b)
  | .ann e _ => ev w b e
  | .const c ls =>
      match constBody? S c ls with
      | some body => ev w b body.closedShiftFast
      | none => none
  | .natRec .nat z s m => arithThen (ev w b m) fun cnt b => litArithRec S (ev w) z s m w cnt b
  | .app f y =>
      match subArg? S f with
      | some x =>
          arithThen (ev w b x) fun xv b =>
            if xv = 0 then some (0, b) else arithThen (ev w b y) fun yv b => some (xv - yv, b)
      | none =>
          match f with
          | .app (.const c ls) x =>
              match constBody? S c ls with
              | some body =>
                  match (body.closedShiftFast : Tm d n) with
                  | .lam .nat (.lam .nat t) => ev w b (t.tsubst2Fast x y)
                  | _ => none
              | none => none
          | _ => none
  | .fst p => litArithDivMod S ev p true w b
  | .snd p => litArithDivMod S ev p false w b
  | _ => none

/-- The value of a term built from numerals, `succ`, sums, products, powers, truncated differences,
    quotients and remainders, with the steps left: at most `g` calls deep, in at most `b` steps, and
    with no product or power of more than about `w` binary digits. Definitions with two numbers as
    arguments are unfolded. `none` says nothing about the term. -/
def litArith (S : Sig) {d n : Nat} : Nat → Nat → Nat → Tm d n → Option (Nat × Nat)
  | 0 => fun _ _ _ => none
  | g + 1 => fun w b t => match b with
      | 0 => none
      | b + 1 => litArithStep S (litArith S g) w b t

/-- How many steps `litArith` takes for one call. They do not depend on `--fuel`, so that more fuel
    never changes which way computes a call. -/
def arithSteps : Nat := 4096

end NoLoops

/-- Whether `t` is a call of truncated subtraction, or a component of a division with remainder. -/
def isArithCall (S : Sig) {d n : Nat} : Tm d n → Bool
  | .app f _ => (subArg? S f).isSome
  | .fst p | .snd p => (divModArgs? S p).isSome
  | _ => false

/-- The value of a call of truncated subtraction, or of a component of a division with remainder,
    when closed forms are used and `litArith` finds the arguments. -/
def litCall? (S : Sig) {d n : Nat} (t : Tm d n) : Option Nat :=
  match cmp.lit with
  | .unrolled => none
  | .noLoops => if isArithCall S t then (NoLoops.litArith S arithDepth litDigits NoLoops.arithSteps t).map Prod.fst else none
  | .closed => if isArithCall S t then (litArith S arithDepth litDigits arithSteps .unknown t).map Prod.fst else none

/-- The evaluator on a term with no leading `succ`, given the evaluator `ev` one fuel level down.
    A constant, an annotation, or an application whose head reduces to a λ takes one head step and
    is evaluated again by `ev`. A `natRec` with motive `Nat` that a definition unfolds to therefore
    reaches `litRec`, where `headTm` would unroll it lazily, one fuel level per step. -/
def litHead (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (ev : Nat → Tm d n → LitResult) (b : Nat) : Tm d n → LitResult
  | .natLit k => .ok (some (k, b))
  | .zero => .ok (some (0, b))
  | .natRec .nat z s m =>
      (ev b m).bind fun
        | none => .ok none
        | some (cnt, b1) => litRec S ev z s cnt b1
  | .const c ls =>
      match S.lookup c with
      | some ⟨_, .defDecl body, u⟩ =>
          if ls.length = u then ev b (body.lsubst ls).closedShiftFast else .ok none
      | _ => .ok none
  | .ann e _ => ev b e
  | .app f a =>
      (headTm fuel true S Φ Γ f).bind fun
        | .lam _ body => ev b (body.tsubst1Fast a)
        | _ => .ok none
  | t =>
      (headTm fuel true S Φ Γ t).bind fun
        | .natLit k => .ok (some (k, b))
        | .zero => .ok (some (0, b))
        | .succ u => litAdd 1 (ev b u)
        | _ => .ok none

/-- One fuel level of the evaluator: count the leading `succ`s, then evaluate the rest. -/
def litStep (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (ev : Nat → Tm d n → LitResult) (b : Nat) (t : Tm d n) : LitResult :=
  let p := peelSucc 0 t
  let o := match litCall? S p.2 with
    | some v => .ok (some (v, b))
    | none => litHead fuel S Φ Γ ev b p.2
  if p.1 = 0 then o else litAdd p.1 o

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
