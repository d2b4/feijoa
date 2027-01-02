# Numeric Literals (`Tm.natLit`, milestone `M10.0n`, issue #9)

This note specifies decimal numeric literals for `Nat`: a compact core representation, the
rules and model semantics that make it sound, the kernel algorithm that makes arithmetic on
literals cheap, extraction, and the surface syntax of both front ends. It closes the numerals
half of defect `D10` ([capability map](../capability-map.md#4-open-defects)). The step budget
that `D10` also asks for stays open.

## 1. Problem

`Nat` has only `zero` and `succ`, so `1024` is written as 1024 nested `succ`s (14.5 kB of
source for one equation). Kernel conversion compares two `succ` chains one level per
recursive call, and every call costs one unit of fuel (`convTmCanonCore`,
`Feijoa/Kernel/Conv/Core.lean`). Fuel bounds depth, so the default `--fuel 1024` cannot
compare numbers above about a thousand, however simple the computation.

Measured on `main` at the start of `M10.0n` (one run each, the development container):

| File | `--fuel 1024` (default) | `--fuel 4096` |
| --- | --- | --- |
| `nat_pow 2 10 = 1024`, unary numerals, `lib/Foundations/Naturals` | `OUT_OF_FUEL` (whnf), 1.6 s | accepted, 6.0 s |
| `nat_pow 2 9 = 512`, unary | accepted, 1.7 s | — |

With literals (`M10.0n`), `nat_pow 2 10 = 1024` checks at the default fuel in 1.37 s, about the
cost of importing `Foundations.Naturals` (1.34 s); the [research log](../research-log.md) has the
other measurements.

Before `M10.0n`, the `M12.1` port of `Combinatorics/NatPow.v` stated Quince's
`nat_pow_example : (nat_pow 3 4, nat_pow 2 10) = (81, 1024)` for its first component only, and
`Combinatorics/NatDivides` wrote its numerals in unary.

## 2. Requirements

From issue #9:

1. Decimal literals in source, in both front ends and in `--emit-core` output.
2. A compact core representation: a literal is one node whatever its value, so terms, the
   printed core and diagnostics do not grow with the value.
3. Arithmetic on literals bounded by something other than the size of the result:
   `nat_pow 2 10 = 1024` and the full `nat_pow_example` check at the default fuel.
4. Kernel soundness and extraction adequacy are not weakened. Every theorem pinned in
   `Feijoa/Audit.lean` keeps its statement, and the assumption audit stays
   `[propext, Quot.sound]`.
5. Boundary and extraction tests for the new behaviour.

## 3. Alternatives

| | Approach | Why not chosen |
| --- | --- | --- |
| A | **Surface sugar only.** `1024` lowers to 1024 `succ`s; conversion peels `succ` chains in a loop that costs no fuel. | Fails requirement 2: the core term, the cache and every diagnostic still hold `k` nodes, and `10^6` is out of reach. Peeling a chain whose tail must be reduced at each step still needs fuel per step. |
| B | **Binary naturals in the library** (a list of bits with its own arithmetic). | Not literals for `Nat`: every statement about `Nat` would convert, and the conversions are unary again. Feijoa has no user inductive types to make it pleasant. |
| C | **Kernel primitive arithmetic** (as Lean 4 and Agda do: the kernel recognizes `Nat.add`, `Nat.mul`, … and computes them with host arithmetic). | Ties chosen library names to kernel behaviour. That needs a new trusted mechanism for binding a declaration to a primitive and a proof that each primitive agrees with its definition. Larger than issue #9 needs; kept as a possible later stage (§10). Since #594 the evaluator of option D computes these operations too, by the shape of their definitions and not by name. |
| D | **Kernel literal plus a verified literal evaluator** *(chosen)*. A literal is a core value; two rules say what it means; the kernel computes recursion with a `Nat` motive over literals by iteration. | — |

Option D needs no primitive operations. Any definition by structural recursion on `Nat`
(`add`, `mul`, `nat_pow` in `lib/Foundations/Naturals.fj`, or a user's own) computes on
literals. The kernel recognizes the shape of an eliminator, not a library name.

## 4. Core calculus (`Feijoa/Syntax`, `Feijoa/Rules`)

**Syntax.** One new term former, closed in every scope:

```
Tm.natLit (k : Nat) : Tm d n
```

Term and dimension renaming, substitution, level substitution and `closedShift` leave it
unchanged. It has no subterms, so every structural recursion gains one leaf case.

**Typing and equality** (rule sheet §1.5):

```
              Φ ⊢ Γ ctx                                  Φ ⊢ Γ ctx
  natLit  ─────────────────────     natLit_zero  ───────────────────────────────
           Φ ∣ Γ ⊢ natLit k : Nat                  Φ ∣ Γ ⊢ natLit 0 ≡ zero : Nat

                                  Φ ⊢ Γ ctx
              natLit_succ ──────────────────────────────────────────────
                           Φ ∣ Γ ⊢ natLit (k+1) ≡ succ (natLit k) : Nat
```

These three rules are the whole extension of the declarative system. Everything else is
derived: by induction on `k`, `natLit k ≡ succ^k zero`; with `natRec_cong` and the existing β
rules, `natRec C z s (natLit 0) ≡ z` and
`natRec C z s (natLit (k+1)) ≡ s[natLit k, natRec C z s (natLit k)]`; and with `com`/`fhcom`
congruence, the Kan operations on `Nat` reduce on literal caps.

The decision to add two equality rules rather than one (`natLit k ≡ succ^k zero`) keeps
every rule finite and local: the kernel and the model each use one step at a time.

**Metatheory.** Each rule gains its case in every induction over derivations: stability under
term renaming and substitution, dimension and level substitution, signature and face weakening
(`Feijoa/Rules/Stability`), presupposition and inversion (`Feijoa/Rules/Inversion`, including
`HasType.tsubst_cong`), and context congruence. All cases are leaves, since the rules have only
`CtxWf` premises.

## 5. Model (`Feijoa/Model`)

The operational relation gains two steps, mirroring the equality rules:

```
Step.natLit_zero : Step S (natLit 0) zero
Step.natLit_succ : Step S (natLit (k+1)) (succ (natLit k))
```

A literal is therefore a redex, not a value, and determinism (`Step` is deterministic) gains
two cases with no overlap. By induction on `k`, `natLit k` is related to itself in
`NatPerN S k` (`Feijoa/Model/Universe/Per.lean`), which makes the typing rule sound. Each
equality rule is sound by one head-expansion step (`coh_exp_step_left`), as `natRec_zero` is.
`consistency`, `adequacy_obs`, `adequacy_obs_eq` and the separation theorems are re-proved
over the extended rules with unchanged statements.

## 6. Kernel (`Feijoa/Kernel`)

### 6.1 Reduction, inference and canonical comparison

- **`whnfTm`.** A literal is a weak-head value. `natRec` whose scrutinee reduces to `natLit 0`
  continues with `z`; to `natLit (k+1)`, with `s[natLit k, natRec C z s (natLit k)]`. That is
  one lazy step, exactly as for `succ`. `fhcom` at `Nat`, which `com` at `Nat` reduces to, reads
  a literal cap or tube through `natCanon` (`natLit 0` as `zero`, `natLit (k+1)` as
  `succ (natLit k)`). The soundness of each case is the derived equation of §4.
- **`fhcom` at `Nat` under an empty face.** When `φ, Φ` entails `⊥` and the cap reduces to a
  literal, `fhcom Nat r r' φ u (natLit k)` is `natLit k` at once. The equation follows by
  induction on `k` from the `fhcom` rules for `zero` and `succ` (`fhcom_nat_natLit_bot`).
  `coe` at a constant `Nat` family reduces to this form, so transporting a literal costs no fuel
  per unit of its value. Under a satisfiable face the cap is still read one `succ` at a time.
- **Inference.** `natLit k` infers `Nat`.
- **`convTmCanonCore` at `Nat`.** Both sides are read through `natCanon`, as in `whnfTm`'s
  `natRec` case: `natLit 0` equals `zero`, `natLit (k+1)` against `succ u` compares `natLit k`
  with `u`, in either order, and `natLit (k+1)` against `zero` is unequal. Two literals reach
  this comparison only from the lazy path, when constants unfold to them; their predecessors
  are compared one level down, where the literal hook decides.

### 6.2 The literal evaluator

Lazy reduction alone leaves the depth problem of §1: `nat_pow 2 10` reduces to
`succ (natRec …)`, and comparing it with `1024` peels one `succ` per recursive call. The
evaluator computes instead:

```
litAll S Φ Γ fuel budget t : CheckOutcome (Option (Nat × Nat))   -- value, budget left
evalNatLit fuel S Φ Γ t    : CheckOutcome (Option Nat)           -- litAll at litBudget fuel
```

- `natLit k` is `k`. `zero` is `0`. A syntactic chain `succ^j u` is `j + (value of u)`; the chain
  is counted by a structural loop, so hand-written unary numerals cost no fuel.
- `natRec C z s m`, where the motive `C` is the constant type `Nat`: evaluate `m` to `n` first,
  so that a neutral scrutinee stops the evaluation before `z` is computed. Then, by the shape
  of the step `s` (`litRec`):
  - **A step `succ^c ih`** adds `c` per unit, so the value is `value of z + c · n`, with no
    iteration. `add` is such a recursion. The closed form is proved by induction on `n`
    (`natRec_succIter_sound`). `c = 0`, a step that returns its recursive result, gives `z`.
  - **A step that ignores its recursive result** is evaluated once. When `n = k + 1` and
    `s[natLit k, natRec C z s (natLit k)]` is the same term as `s[natLit k, natLit 0]`, the
    value is that of `s[natLit k, natLit 0]`, and `z` is not evaluated. This covers a
    predecessor and a `match` on a literal whose branches do not recurse. The test compares
    two substitution results, so it needs no occurrence check and does not depend on fuel;
    soundness is `natRec_succ` followed by that equality. It runs once per `natRec`, before
    any iteration.
  - **A step `op a ih`**, where `a` does not mention the index or the recursive result and `op` is
    a constant defined as addition or multiplication (#594): evaluate `z` and `a`, and the value
    is `z + a · n` or `z · a ^ n`. `mul` and `nat_pow` are such recursions. See
    [below](#arithmetic-recognized-by-its-definition-594).
  - **Any other step** is iterated: `r₀ = value of z`, `r_{i+1} = value of s[natLit i, natLit r_i]`
    for `i < n`. The iteration is a tail-recursive loop over `n` that costs one unit of
    `budget` per step and no fuel. Each body is evaluated with `fuel − 1`.
- **A constant, an annotation, or an application** whose head reduces to a λ takes one head
  step (δ, the annotation rule, or β after `whnfTm` of the head) and is evaluated again. A
  definition such as `mul` therefore unfolds to its `natRec`, which the cases above compute;
  `whnfTm` would instead unroll that `natRec` lazily, one fuel level per recursive call. An
  application whose head is not a λ after `whnfTm`, and a constant that does not unfold, give
  `.ok none`.
- **A call of truncated subtraction, or a part of a call of division with remainder** (#594), is
  computed at once when its arguments are arithmetic (`litCall?`), and otherwise as an application.
- Anything else is put in weak-head normal form with `whnfTm fuel` and examined once more.
  A neutral, a `natRec` whose motive is not `Nat`, or any non-numeral head gives `.ok none`.
- Exhausting `fuel` or `budget` gives `.outOfFuel .whnf`.

Because the iteration substitutes the numeral `natLit r_i` for the recursive call, nesting
depth is the nesting of definitions (three for `nat_pow` over `mul` over `add`), not the size
of a number. A recursion with none of the shapes above is unary in time, though not in depth or
space: a factorial takes one iteration for each unit of its argument, as an ordinary loop does.

#### Arithmetic recognized by its definition (#594)

The evaluator compares the body of a constant with the core of five definitions in
`lib/Foundations/Naturals.fj`: `add`, `mul`, `sub` and `nat_div_mod`, and the step of `nat_pow`.
The name plays no part, and a definition that differs in any place is unrolled
(`addBody`, `mulBody`, `subBody` and `divModBody` in `Feijoa/Kernel/Eval/LitBase.lean`).
`nat_div`, `nat_mod` and `nat_gcd` reach these through their own definitions.

| Definition | Before #594 | Value now |
| --- | --- | --- |
| `mul a b` | one iteration per unit of `a` | `0 + b * a` |
| `nat_pow a n` | one iteration per unit of `n`, each a `mul` | `1 * a ^ n` |
| `sub a b` | unrolled lazily, one level of fuel per unit | `a - b` |
| `nat_div_mod x y q u` | the same | with `x ≤ u`, `(q, u - x)`; else, for `k = x - u - 1`, `(q + k / (y + 1) + 1, y - k % (y + 1))` |

- **Nothing new is trusted.** `Feijoa/Kernel/Eval/LitPrim.lean` proves each value from the typing
  and equality rules (`natRec_litOp_sound`, `subArg_sound`, `divModArgs_sound`), by induction on the
  numeral. `evalNatLit_sound` keeps its statement.
- **The budget also bounds the size of a number.** The closed form of a recursion with a `succ`, a
  sum or a product in its step costs at most one unit, and one more for each 1,024 binary digits
  that the evaluator expects of the result. It never costs more than the steps that it replaces. A
  result that is expected to have more than 4,194,304 of them (`litDigits`, 512 KiB) costs as much
  as the steps that it replaces. So `nat_pow 2 1000000000000` stops with `OUT_OF_FUEL` before
  anything is computed. The estimate rounds the logarithm of the base down, so it is too low for
  some powers: `nat_pow 3 3000000` has 4.75 million digits, counts as 3 million and is computed.
  Without this limit the checker could use gigabytes: where a definition counts down from a number,
  one number is held for each level of fuel. A difference or a quotient costs nothing against the
  budget, because `litArith` computes it, which has limits of its own (below).
- **An argument that the definition skips is not computed.** `sub x y` is `0` as soon as the head of
  `x` is `0`, however long it would take to find `x` in another way. So the closed form of a
  difference or a quotient is used only when `litArith` finds the arguments from numerals, `succ`,
  sums, products, powers, differences, quotients and [other recursions into
  `Nat`](#an-argument-that-a-recursion-computes-635), with definitions of one or two numbers unfolded, in
  at most 16,384 steps and 1,024 calls deep. These limits do not depend on `--fuel`. Any other call goes
  on by its definition. `litArith` asks for an argument only where the definition uses it: `y` in
  `sub x y` if `x` is not `0`, and in `nat_div_mod x y q u`

  | Argument | Used for the quotient | Used for the remainder |
  | --- | --- | --- |
  | `x` | always | always |
  | `u` | if `x` is not `0` | always |
  | `y` | if `u + 1 < x` | if `u < x` |
  | `q` | always | never |

  For the quotient the definition counts `u` and `y` down, but no further than `x` goes. So
  `litArith` gives up on them when they have over 4,096 binary digits more than `x`, and the
  definition decides. Without these rules one call would take a few milliseconds more, and a recursion
  that passes such a number along would take them at each step. One cost remains. When `litArith`
  gives up, it may have computed a part of the arguments already, and the definition computes that
  part again.
- **The budget does not count the work of `litArith`,** whether it finds a value or gives up. Its
  limits on steps, on depth and on the size of a number bound the work of one call, but a recursion
  can make many calls. With `big` for `nat_pow 3 1000000`, which has 1.6 million binary digits, a
  recursion with `sub (sub big big) k` in its step is accepted after 1.8 s for 300 steps, and after
  59 s for 10,000 steps at the default fuel. If the evaluator computes the power itself, as in
  `nz (add big k)` where `nz` is a `match`, the budget stops such a recursion with `OUT_OF_FUEL`
  before 2,000 steps. `--fuel` promises no bound on time: it bounds the depth of recursion.
- **Nothing is lost.** The evaluator can also run without closed forms (`LitWay.unrolled`), and
  whatever it finds then, it finds with them and the same fuel (`evalNatLit_closed`). The same holds
  for the comparison of terms and types (`convTm_closed`, `convTy_closed`). It can run with the closed
  forms that the checker had before #635 as well (`LitWay.noLoops`, whose functions are kept in the namespace
  `NoLoops`), and again loses nothing with the same fuel (`litCall?_noLoops`, `evalNatLit_noLoops`,
  `convTm_noLoops`, `convTy_noLoops`). `checkDecl` accepts what any of the three ways accepts
  (`checkDecl_of_with`, pinned as the others). The proof for `LitWay.unrolled` shows that the definitions, unfolded by the
  normalizer, go to the value of the closed form or run out of fuel (`Arith.whnf` in
  `Feijoa/Kernel/Eval/LitArith.lean`, `Feijoa/Kernel/Eval/LitWay.lean`). A closed form never costs more
  budget than the iterations that it replaces (`litIter_litOp`). The relation `LitEval` and the
  completeness theorems about it did not change.
- **What stays slow.** A step with the arguments in the other order (`add ih a`, `mul ih a`) is
  iterated, at one cheap step for each unit. A difference or a quotient of a number that is over the size
  limit above, or that `litArith` cannot find in its 16,384 steps, is unrolled, a level of fuel for each
  unit. A factorial takes about 14 steps for each unit, so `sub (fact 1000) 5` is computed and
  `sub (fact 1200) 5` is not. `nat_gcd` counts its first argument down, so
  `nat_gcd (nat_pow 2 300) 12` runs out of the default fuel ([#775](https://github.com/d2b4/feijoa/issues/775)),
  while `nat_gcd 12 (nat_pow 2 10000)` is computed. A comparison (`leq`, `nat_leq_dec`, `nat_min`) recurses
  into a type, a sum or a function and still takes up to two levels of fuel for each unit
  ([#595](https://github.com/d2b4/feijoa/issues/595)). So does the elaborator, which has its own
  evaluator. A proof of a large inequality goes through a difference, which is computed at once:
  `leq_of_sub_zero 998244353 1000000007 (<i> 0)`, or `lt_of_sub_zero` for the strict order.

#### An argument that a recursion computes (#635)

In `nat_mod (fact 6) 7` the dividend comes from a recursion of the user. `litArith` evaluates it with an
environment `ρ` that holds the values of variables (`NatEnv`):

- **A step that uses the result so far** is evaluated for `0`, `1`, … up to the number, with the index and
  the result as the values of its two variables. The terms are not substituted, so a step costs what its
  term is long.
- **A step that does not use it** (`unshift1?`), as in a case distinction, is evaluated once, for the last
  index.
- **The proof** adds these two rules to the relation `ArithE S ρ t v`, "`t` has the value `v` if its variables
  have the values in `ρ`". `ArithE.tsubst` says that a term keeps its value if each variable is replaced by
  a term with the value of that variable. The normalizer replaces the recursive result by the recursive
  call, and the evaluator without closed forms replaces it by a numeral, so this one theorem gives both
  `Arith.whnf` and `litAll_arith`.
- **The closed forms of before** put a numeral into the term where `litArith` now keeps a value beside it.
  `litCall?_noLoops` follows both on one term and shows that `litArith` finds the same number, within its limits.
  The evaluators meet such a call at different places, and one may then go on by the definition where the other
  has a number. So the proof also needs that a term has only one value (`ArithE.unique`).
- **What it costs.** The loop takes at most `(w + 2) * cnt + 1` steps for `cnt` rounds that take `w` each
  (`arithIter_steps_le`), and `litArith` stops after 16,384 steps in all. It can now take all its steps
  before it gives up, where it gave up at once before. In a recursion whose step has a difference of a
  number that needs more steps than that, the checker took 1.3 to 1.4 times as long as before.
- **Alternative.** To keep numerals in place of the environment, one needs that a term keeps its value if a
  numeral in it is replaced. A term does not show which of its numerals came from the recursion, so that
  statement needs a relation between terms with a case for each of about 60 constructors.

**What others do.** [Lean's kernel](../bibliography.md#lean-4-natural-numbers) computes these
operations with GMP, and finds them by name. [Agda](../bibliography.md#agda-built-in-naturals) binds
a user's function to a primitive with a pragma, after it has checked the equations of the operation.
It has one for this very division (`NATDIVSUCAUX`). Both trust that the primitive agrees with the
definition. Here a theorem says so. Rocq leaves its unary `nat` alone: `divmod` is an
[ordinary recursion](../bibliography.md#rocq-division-of-naturals), and it offers
[63-bit machine integers](../bibliography.md#rocq-primitive-integers) as a separate type whose
operations are axioms.

**Alternatives.** The first version found the arguments of a difference or a quotient with the
evaluator itself. It refused `sub (lazy 2000000) 3 = 0`, where `lazy n` has the head `0` after one step
and takes `n` steps to compute, and the definition accepts it. To go back to the definition whenever
the arguments run out of fuel needs a proof that both ways give the same number for every term, or
more fuel could change an answer. `litArith` keeps that proof to arithmetic. A pragma as in Agda would also reach definitions of another shape. But it adds
syntax and a declaration form to the trusted part, for definitions that `lib/` does not have.
Unrolling a recursion into a function by iteration instead of lazily would remove the limit on depth
and still take a step for each unit, so 10⁹ / 9 would stay out of reach.

**Where it is used.** In `convTmDirectCore`, when the type reduces to `Nat` and a literal
occurs along the application spine of either side (`hasLitArg`: the term itself, under `succ`
or an annotation, an argument of an application, or the base case or scrutinee of a
`natRec`). Both sides are evaluated as given, with `budget = litBudget fuel := fuel × 1024`.
They are not put in weak-head normal form first, since `whnfTm` would unroll a `natRec` over
a literal lazily before the evaluator could compute it. Here `fuel` is the conversion fuel
left at that comparison: about `1024 × --fuel` for a top-level equation (`1023 × 1024` at a
path endpoint under the default `--fuel 1024`), and less when the comparison sits inside
conversion at other types (η for `Σ` and `Π`, path endpoints, the canonical `succ` case). Two
values decide the comparison (equal numbers give `true`, different numbers `false`); `.ok none`
on either side falls back to the existing lazy path, which the hook receives as a thunk so that
it runs only then; `.outOfFuel` is returned. The fallback reduces the terms again, from the
start: the evaluator does not hand back what it reduced. The canonical case `natLit (k+1)`
against `succ u` reaches this hook again through its recursive call, so a literal produced by
reduction is also handled.

Two consequences follow from that guard:

1. **No change for files without literals.** A term with no `natLit` never reaches the
   evaluator, and every other new case needs a literal to fire. A file with no literal gets
   the same answers from the same computation as before, plus the syntactic scan of the guard.
2. **Deterministic work on literals.** The evaluator's loop is bounded by `litBudget fuel`, so
   arithmetic on literals is the first part of the kernel bounded in work as well as depth.
   The general step budget of `D10` stays open.

**Soundness** (`evalNatLit_sound`). If `Φ ∣ Γ ⊢ t : Nat` and the evaluator returns
`some (r, _)`, then `Φ ∣ Γ ⊢ t ≡ natLit r : Nat`. The proof is by induction on fuel with an
inner induction on the loop, keeping
`natRec Nat z s (natLit i) ≡ natLit r_i`. The step case chains `natLit_succ` under
`natRec_cong`, then `natRec_succ`, then `HasType.tsubst_cong` with `SubEq.pair2`, which replaces
the recursive call by its numeral inside `s`, then the induction hypothesis. The conversion
hook is sound because `natLit a ≡ t` and `natLit a ≡ u` give `t ≡ u`. `false` is always sound.

**Fuel monotonicity** (`convTm_mono`, pinned). The evaluator returns `.ok` only when its
answer cannot change with more fuel: `.ok none` comes from a `whnfTm` result, which is itself
monotone; budget exhaustion is `.outOfFuel`, never a fallback; and `litBudget` grows with
fuel. Falling back to the lazy path when the budget runs out would break monotonicity, since
the lazy path may answer `false` where more budget would answer `true`.

**Completeness.** The annotated-completeness theorems (`checkDecl_complete`,
`checkSig_complete`, `canonSig_complete`) keep their statements. Their fuel-free relations
(`BidirSynth`, `CanonSynth`) gain a case for a literal, which infers `Nat` at once. Conversion
enters them only through `ConvTmOk`, which is defined by the algorithm, so it needs no new
case. The literal evaluator itself was later proved complete on the `LitEval` fragment
(#14, PR #47: `litAll_complete`, `evalNatLit_complete`, `convNatLit_complete`,
`convTmDirectCore_nat_lit_complete`).

## 7. Extraction (`Feijoa/Extract`)

`CoreIR` already has `IRExpr.nLit : Nat → IRExpr Γ .nat`, run with host `Nat` arithmetic in
emitted code. Residualization maps `natLit k` to `nLit k`. `ExtRel` at `Nat`, stated
with the unary `reifyNat`, is met by `natLit k` because the two are equal
(`natLit_tmEq_reifyNat`). Residualization evaluates types, function heads and projection scrutinees
with `whnfTm`, which treats a literal as a value and computes `natRec` on it. A type family over a literal therefore reduces to a
skeleton: `Tup 2` erases to `Nat × (Nat × Unit)`, as `Tup (succ (succ zero))` does. A `natRec`
over a literal in data position is residualized to a host-`Nat` fold over `nLit k`.
`extract_sound` and the `Codec` round-trip keep their statements, and `Codec` and `EmitLean`
need no change.

## 8. Surface syntax

### 8.1 Core

The lexer already reads maximal decimal digit strings as `natLit n` tokens (`007` is `7`). A
numeral now ends at a token boundary: a digit run followed by a letter or `_` is a lexical
error (`UNEXPECTED_CHAR`), so `f 2n` is not read as `f 2 n`. No file in the repository wrote a
numeral against an identifier. Both lexers apply the rule. The grammar gains one atom:

```
Atom ::= … | NatLit
```

and `isAtomStart` accepts a `NatLit` token, so `f 3 4` is an application.

**Disambiguation.** The old grammar accepted a `NatLit` token only in a dimension slot (`0`,
`1`) or a level slot (`U 0`, `cNat 0`, `.{0}`, `cU 0 1`). Each such slot asks for `Dim` or
`Lvl`, never `Atom`, and none follows an application spine directly: dimensions follow `@`, a
keyword, a closing parenthesis or a single atom (`glueP a 0`, `squash x y 1`), and levels follow
a keyword or sit inside `.{…}`. So every previously accepted program parses to the same tree,
and `0`/`1` keep their meaning in those slots. A digit after an application spine was a parse
error before; now it is an argument. Cofibrations hold dimensions too (`[i = 0 -> …]`), inside
their own brackets. The verified parser's soundness theorem (`ParsesTokens`
against the independent grammar of the core parser, removed 2026-12-27) gains the case.

Core's `natLit n` resolves to `Tm.natLit n`. The printers (`--emit-core`, diagnostics, goals)
print a literal in decimal and leave `succ` chains as written.

### 8.2 Surface

- **Parser.** A `NatLit` atom gives a `SurfaceLeaf.natLit n` leaf. `isSurfaceAtomStart` derives from
  `isAtomStart`, so it follows.
- **Elaboration.** A literal infers `Nat`.
- **Elaborator reduction (`eWhnf`).** `natRec` on a literal takes one step, as in the kernel, so
  a dependent `match` on a literal (`leq 3 5`) reduces during elaboration.
- **Unification.** Two literals unify iff their numbers are equal. `natLit 0` unifies with
  `zero`. `natLit (k+1)` against `succ u` unifies `natLit k` with `u` when `u` contains a
  metavariable. Otherwise the problem is meta-free and is postponed to the kernel, as every
  meta-free mismatch already is.
- **Lowering and validation.** A literal in core is the leaf `ELeaf.natLit n`. The matcher (`leafOk` in
  `Validate/Numbered.lean`) relates `SurfaceLeaf.natLit n` to that leaf and nothing else, so the validator still rejects a
  core statement whose numerals differ from the source (`3` against `succ 2` included).
  `checkSurfaceModsMatches_sound` keeps its statement.
- **Not in this milestone:** literal patterns (`| 3 => …`), literals for other types, and
  numeric notation for levels beyond what core has.

## 9. Library and tests

- `lib/Combinatorics/NatPow.fj` states Quince's `nat_pow_example` in full:
  `(nat_pow 3 4, nat_pow 2 10) = (81, 1024)`. The unary numerals of `lib/` become literals
  (`Foundations.Naturals` and the ports `NatArithmetic`, `NatPow`, `NatDivides` and `Cantor`),
  and their ledger rows are re-reviewed.
- `tests/boundaries.sh`, block `[M10.0n]`: the full example at the default fuel; the false
  `nat_pow 2 10 = 1023` rejected with the code a false path endpoint gets; a literal against a
  unary chain and against `succ` of a literal; a value above `2^64`; a step that ignores its
  recursive result over `2000000`; `coe` at `Nat` on `2000`; defined functions over literals
  (`mul 500 0`, `nat_pow 1 300`, `mul 32 32 = nat_pow 2 10`, `add 1500000 1`,
  `nat_pow 2 64`), and a literal argument against an expensive one under a function that
  ignores it; `p @ 0`, `p @ 1`, `U 0` and `.{0}` unchanged, by default and in the (since removed) `--v1-strict`
  recheck; `2n` rejected as `UNEXPECTED_CHAR`; and a recursion that inspects its recursive
  result past `litBudget`, reported as `OUT_OF_FUEL` at the default fuel and accepted with more
  fuel.
- `tests/boundaries.sh`, block `[#594]`: products, powers, differences, quotients, remainders and a
  greatest common divisor of large literals at the default fuel, arguments that the definitions skip,
  also in recursions of 10,000 steps, a number too long to compute, in 4 GB of address space,
  a false value for each kind, and repeated powers past the budget.
- `tests/boundaries.sh`, block `[#635]`: factorials and other recursions as arguments of a difference or a
  quotient, a recursion inside a step, one that skips an argument that is unknown, and two false values.
- `tests/extraction.sh`: certified entries computing `nat_pow 2 n` natively (`1024` at `n = 10`,
  `1` at the boundary `n = 0`), adding a literal above `2^64` (`2^64 + 1`), and returning a
  value of the type family `Tup 2`.
- `FeijoaTests`: evaluator and conversion results by `#guard`, the budget boundary on both sides,
  the closed form of an additive step, a step that ignores its recursive result, both sides
  computed over literals, and `fhcom` under an empty face (`Core.lean`); the
  core lexer's token boundary (`Negative.lean`); acceptance, rejection, the dimension and level
  slots, a validator pair whose core statement writes `succ 2` for the source's `3`, and the surface
  lexer's token boundary (`Surface.lean` §48). The core parser's slots are exercised by the
  check of the printed literals in `tests/boundaries.sh`.
- `Feijoa/Audit.lean`: `evalNatLit_sound` and `evalNatLit_mono` join the pins, and every
  existing pin keeps its statement. `evalNatLit_closed`, `convTm_closed`, `convTy_closed` and
  `checkDecl_of_with` joined with #594, and `litCall?_noLoops`, `evalNatLit_noLoops`, `convTm_noLoops` and
  `convTy_noLoops` with #635.

## 10. Open questions and later stages

- **Primitive arithmetic (Option C).** #594 made products, powers, differences and quotients cheap
  without it. A binding from a declaration to a primitive would be needed only for definitions of
  another shape.
- **Motive recognition.** The evaluator accelerates only the motive written `Nat`. A motive
  `El (cNat l)` or one that reduces to `Nat` takes the lazy path, which is depth-bounded like
  unary numerals: past about `--fuel` units it stops with `OUT_OF_FUEL`.
- **Kan operations under a satisfiable face.** `fhcom` at `Nat` returns a literal cap whole only
  under an empty face (§6.1), which is what `coe` and `transport` at a constant family produce.
  When the tube also reduces to the same literal, the same induction on `k` would justify the
  shortcut. It is not implemented, so such an `hcom` still reads the cap one `succ` per level
  and stops with `OUT_OF_FUEL` past about `--fuel`.
- **The step that ignores its recursive result** is recognized by comparing two substitution
  results (§6.2). A step that uses the result only in a branch it does not take (for example
  under a `boolRec` on a constant) is still iterated.
- **Literal patterns** and a `Nat` literal notation for levels are left for a later change.
