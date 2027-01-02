# First-Order Approximation in Unification: Problem, Literature, and a Proposed Design

Status: **adopted for issue [#12](https://github.com/d2b4/feijoa/issues/12)**: on 2026-12-12 the sponsor chose the on-demand design (§7), and parts (a) and (b) of §4 are now the rule that [elaborator.md](elaborator.md) states (rule 6). §1–§5 were written before any change to the rule and describe `M10.0u` as it then stood. The prototypes and measurements of §6 are on the branch `investigate/same-head-12`, rebased onto `main` at `72e7cb6` on 2026-12-12 and re-measured there. The branch as it stood on 2026-11-27 is kept as the tag `archive/same-head-12-2026-11-27`.

## 1. The problem

`M10.0u` closed defect `D12` with a rule in `Feijoa/Frontend/Surface/Unify.lean` that makes the *first-order approximation*, the standard name. This note was written before that name was adopted and calls it the *same-head rule*. When two terms apply the same transparent definition, `f a₁ … aₙ =?= f b₁ … bₙ`, the unifier first compares the unfoldings. If that postpones a new constraint or fails, it unifies the arguments pairwise and keeps the result when it postpones nothing new.

`D12` is the case that needs it:

```
def IsU (op : Nat -> Nat -> Nat) : U 0 := Pi (x : Nat) -> Path Nat (op zero x) x
def opOf {op : Nat -> Nat -> Nat} (h : IsU op) : Nat -> Nat -> Nat := op
def natU : IsU add := fun x => <i> x
def two : Nat := opOf natU (succ zero) (succ zero)
```

`IsU ?op =?= IsU add` unfolds to `?op zero x =?= x`. That is not a pattern (`?op` is applied to `zero`, not to distinct bound variables), so it is postponed, and nothing else mentions `?op`. The rule solves `?op := add`.

The rule is the **first-order approximation**: from `f a ≡ f b` it concludes `a ≡ b`. That conclusion keeps every solution only when `f a ≡ f b` forces `a ≡ b`, and the rule runs exactly when that is in doubt. Three consequences, all pinned in §47 (`FeijoaTests/Surface/Hygiene.lean`; `FeijoaTests/Surface.lean` when this note was written):

- **It loses solutions.** In `ShG1` (§47g), `P n := Path Nat (pred n) zero`, so `P zero ≡ P (succ zero)`. `P ?m =?= P zero` gets stuck on `pred ?m`, and the rule commits `?m := zero`. A later argument `q : Path Nat (succ zero) (succ zero)` needs `?m := succ zero`, and the kernel rejects the declaration (`TYPE_MISMATCH`). The unifier before `M10.0u` accepted it.
- **It depends on order.** With the deciding argument first (`useP q h0`, probe `N3` below), `q` solves `?m` before the rule runs, and the file is accepted.
- **It chooses silently among solutions.** `IsU op` holds for `add` and for `fun a b => b` alike; the rule picks the one written in the hypothesis. Both type-check, so the kernel recheck cannot tell which was meant, and §47a needs a witness theorem to pin the choice. Soundness is not at stake (every accepted term is rechecked by the verified kernel), but the elaborated *meaning* of a program depends on the heuristic.

`M10.0u` settled the order of "unfold first, arguments after" by measurement (research log, 2026-11-26), without placing the rule in the literature. That is what this note does.

## 2. What the literature does

- **Higher-order unification is undecidable.** [Huet](../bibliography.md#huet-1973) showed this for third order and [Goldfarb](../bibliography.md#goldfarb-1981) for second order. Every practical system therefore solves a decidable fragment and postpones or guesses outside it.
- **Miller's pattern fragment** ([Miller](../bibliography.md#miller-1991)): a metavariable applied to distinct bound variables has a most general solution, found by inversion. Feijoa's unifier is a pattern unifier, made face-monotonic for cubical contexts.
- **Dynamic pattern unification** ([Abel and Pientka](../bibliography.md#abel-and-pientka-2011); see also [Gundry's thesis](../bibliography.md#gundry-2013) and the twin-types approach of [Gundry and McBride](../bibliography.md#gundry-and-mcbride-2012)) extends this to dependent types with postponement. A constraint that is not yet a pattern waits until other constraints instantiate enough metavariables to make it one. The guiding principle, as this note understands these works (see §8), is that the unifier takes only steps that preserve the problem's solutions, so its answer never depends on a guess. Even so, getting those steps right is subtle: Abel's errata for the TLCA paper report that the pruning described there is overzealous and loses solutions.
- **Coq** ([Rocq](../bibliography.md#rocq)) uses the first-order approximation as a deliberate heuristic. Ziliani and Sozeau ([2015](../bibliography.md#ziliani-and-sozeau-2015); [2017](../bibliography.md#ziliani-and-sozeau-2017)) document Coq's unifier, which tries first-order unification to favour syntactic solutions, and note that a unification problem may have several incomparable solutions.
- **[Lean](../bibliography.md#lean-4)**'s kernel uses lazy delta reduction ([Type Checking in Lean 4](../bibliography.md#type-checking-in-lean-4)): it unfolds definitions guided by their heights, and when both sides apply the same declaration it first compares the arguments. In the kernel, without metavariables, this is only a shortcut before unfolding. How the elaborator's `isDefEq` treats the same step when the arguments contain metavariables was not checked for this note (see §8).
- **Agda** inverts definitions only where a syntactic analysis shows it is safe. Its *constructor-headedness* analysis ([`Agda.TypeChecking.Injectivity`](../bibliography.md#agda-injectivity-analysis)) applies to a function defined by pattern matching whose clauses' right-hand sides start with distinct constructors. A constraint such as `isZero ?X = false` then determines the clause, giving `?X := suc ?Y`. This inverts `f ?x = c …` against a constructor; it is not a same-head rule for `f a = f b`.
- **Postponement is standard practice.** Elaborators commonly postpone problems they cannot yet solve and resume them when more is known. This note did not verify how Coq or Lean do it (§8). The design in §4 has that shape.

## 3. Where Feijoa stands

The unifier's core (pattern inversion, occurs check, face-monotonic freezing, postponement, `drainPostponed` to a fixed point) is the principled design of §2. The same-head rule is the one step that guesses, and it guesses inside the core, at the moment the unfoldings get stuck. Three facts narrow the options.

1. **"Only for injective definitions" covers nothing the rule does.** If a parameter of `f` occurs in the body only at rigid positions (under type formers and constructors), comparing the unfoldings reaches that position and solves the metavariable there, so the rule adds nothing for it. The rule runs only when the parameter sits under a stuck computation (`pred ?m`, `?op zero x`). Those are exactly the positions where `f` may be non-injective (`ShG1`, `D12`), or injective only for reasons that depend on the context.
2. **The library depends on the rule.** `lib/Combinatorics/NatDivides.fj` needs it in `nat_divides_mul_l` and `nat_divides_mul_r`. There `NatDivides n m := Sigma (k : Nat) * Path Nat (mul k n) m`, so the implicit `n` of `nat_divides_trans` occurs only under `mul k _`, with `k` bound. The solution there appears to be unique, from how `mul` and `add` compute on bound variables. That is not a property of `NatDivides` itself, and it is not proved. Without the rule the module, and so `lib/Lib.fj`, fails with `UNSOLVED_META`. With the implicits written out (`@nat_divides_trans n m (mul m l) …`) it passes.
3. **Elaboration sometimes needs the guess early.** When an application's head has a type stuck on an unsolved implicit, elaboration needs a function type at once. Postponing the guess to the end then fails with `NOT_PI` (probes `N1`, `N2` below).

## 4. Proposed design

**(a) Keep unification principled.** Unification proper takes only solution-preserving steps (as now), and the same-head step is removed from it. When the unfoldings get stuck and the pair has the same head, the pair is *recorded*, not solved.

**(b) Guess explicitly and late.** A recorded pair is tried with the first-order approximation only:
- when `drainPostponed` reaches a fixed point with constraints left (the end of a declaration, or any other drain); or
- when elaboration is blocked on a type that is stuck: an application whose head's type must be a function, or a lambda checked against an expected type that must be one. The elaborator drains first, which tries the recorded pairs, and looks again.

Pairs are tried oldest first, and a pair whose sides no longer contain a metavariable is dropped. A guess still has to postpone nothing new, as now. This keeps `D12`, `N1` and `N2` (the guess is made when it is needed), and accepts `ShG1` and `N4` (the deciding argument is seen before any guess).

**(c) Report guesses.** When a declaration that used a guess is rejected later (by the unifier or the kernel), the diagnostic names the guess (`?m := zero` from `P ?m =?= P zero`) and the workaround (`@useP (succ zero)`). Today the kernel's `TYPE_MISMATCH` gives no hint of where the wrong value came from.

**(d) Document the residue.** The design still guesses when elaboration is blocked before the deciding argument is seen. Probe `N5` is such a program: `useP3 {m} (h : P m) : Ret2 m` is applied to `h0 : P zero` and then to `q`, where `Ret2 zero := Nat` and `Ret2 (succ k)` is a function type. All four variants measured here, including the unifier before `M10.0u`, reject it with `NOT_PI`, and all four accept `@useP3 (succ zero) h0 q`.

## 5. What to prove in Lean, and what stays empirical

Soundness does not depend on any of this. The elaborator, `Unify.lean` included, is untrusted, and `checkSurfaceCharModules_sound` covers everything it produces. The properties at stake are completeness and predictability. Some of them can be stated and proved.

- **Isolation (cheap).** The solving core never applies the first-order approximation: every assignment it makes comes from pattern inversion or a rigid decomposition, and only the guess step of (b) assigns from a same-head pair. This is a property of the code's structure, provable once the step is separated as in (a).
- **Solution preservation of the core (milestone-sized).** Each solving step preserves the set of solutions, where a solution is a substitution under which the kernel's conversion accepts both sides. This needs a completeness statement for conversion on the relevant fragment, and is a project of its own. Whether the kernel's existing `L5` completeness theorems, which are about annotated checking, give one has not been checked. It would show that every non-unique choice is made in the guess step.
- **Pinned counterexamples (cheap).** The rejection of `ShG1` is already pinned by a `#guard`. The equality behind it, `P zero ≡ P (succ zero)` in the kernel, can be stated as a theorem, which shows that the first-order approximation does not preserve solutions.
- **Uniqueness criteria (open).** A criterion that marks some guesses as *forced* would turn them into solving steps with a proof. Agda-style constructor-headedness is one candidate; the `NatDivides` case, a neutral spine stuck on a bound variable, would need another. Neither is designed yet.

What cannot be proved is whether a heuristic accepts the programs people write. That stays empirical, measured with the probes and the corpus below, but confined to step (b).

## 6. Evidence so far (prototypes on `investigate/same-head-12`)

The first measurements (2026-11-27) used four binaries built from `445cffa`, PR #1's code at the time; the commits named here are in the tag `archive/same-head-12-2026-11-27`:
- *current*: the `M10.0u` rule;
- *no rule*: `sameHeadRetries := 0`, the unifier before `M10.0u`;
- *last resort*: (b) at the fixed point only, commit `e16e7e8`;
- *on demand*: (b) in full, commit `ef1d3c3`.

The probe table and the first corpus result below are from those binaries; the re-measurement on `main` follows them.

**Probes.** These are the 16 cases of §47, written out as files, and five new ones:
- `N1`: a Bool implicit fixed only by the rule decides a result type that must be a function (`Ret b := match b with | true => Nat -> Nat | false => Nat end`), and the result is applied to an argument.
- `N2`: the same, with a lambda checked against `Ret ?b`.
- `N3`: `ShG1` with the deciding argument first.
- `N4`: `ShG1` and a `D12` case in one module.
- `N5`: the implicit is needed early *and* a later argument decides it (§4 (d)).

| Probe | No rule | Current | Last resort | On demand |
| --- | --- | --- | --- | --- |
| `D12` cases `ShA`, `ShB`, `ShC`, `ShH` | `UNSOLVED_META` / `UNSOLVED_LEVEL_META` | ok | ok | ok |
| `ShG1` (non-injective, later argument decides) | ok | `TYPE_MISMATCH` | ok | ok |
| `N4` (`ShG1` and `D12` in one module) | `UNSOLVED_META` | `TYPE_MISMATCH` | ok | ok |
| `N1`, `N2` (implicit needed early) | `NOT_PI` | ok | `NOT_PI` | ok |
| `N3`, `ShD`, `ShE1`, `ShE2`, `ShF`, `ShG2`, `ShI2`, `ShI3` | ok | ok | ok | ok |
| `N5` (needed early, decided later) | `NOT_PI` | `NOT_PI` | `NOT_PI` | `NOT_PI` |
| `ShAf`, `ShDf` (false witnesses) | `UNSOLVED_META` / `PATH_BOUNDARY_MISMATCH` | `PATH_BOUNDARY_MISMATCH` | `PATH_BOUNDARY_MISMATCH` | `PATH_BOUNDARY_MISMATCH` |
| `ShG3` (ambiguous), `ShI1` (depth 30) | `UNSOLVED_META` | `UNSOLVED_META` | `UNSOLVED_META` | `UNSOLVED_META` |

On demand accepts every probe that any variant accepts. It rejects every probe that the current rule rejects on purpose (the false witnesses, the ambiguous implicit, the depth-30 stuck implicit). `N4` also rules out a whole-file fallback, "the current rule, else no rule": it fails under both.

**Corpus.** Every file in `examples/`, `examples/surface/` and `lib/` (30 files) was checked with `check --json --root lib` and `check --emit-core --root lib`; `EckmannHiltonSquares`, about 15 minutes per check, was left out.
- Last resort and on demand give the same verdict as the current rule on every file, and byte-identical emitted core.
- No rule fails `lib/Combinatorics/NatDivides.fj` and `lib/Lib.fj`.

**Re-measured on `main` at `72e7cb6` (2026-12-12).** On today's library, neither prototype is a drop-in successor: both reject a module that the current rule accepts. The prototypes were ported onto the current unifier, which now threads fuel through `BudgetRes`. The record step, the fixed-point guess and the on-demand drain keep their 2026-11-27 logic; the on-demand drain now passes `.outOfFuel` on instead of dropping it. The structure-head path that `M10.3` added (`hasSameStructHead`) tries the arguments *before* the unfoldings, so it is a second place where the unifier guesses; the port leaves it unchanged.
- **Probes:** all 21 verdicts, for all four variants, match the table above.
- **Corpus:** 69 files: `examples/`, `examples/surface/` and `lib/`, now including `EckmannHiltonSquares` and leaving out the generated `lib/statements/`, which the library gate rechecks separately. Each file was checked as above, and the current rule accepts all 69.
  - Both prototypes reject `lib/SyntheticHomotopy/EckmannHiltonNatural.fj` at `wlrnat_V` (`UNSOLVED_META`), and with it `Syllepsis.fj` and `lib/Lib.fj`, which import it. `wlrnat_V` is built from nested `idRec`, so it reaches the drains that the first measurements left out. The next paragraph gives the cause.
  - They accept the other 66 files. Four emit core that differs only in how the solved implicit is written: `Algebra`, `Identity`, `Equiv` and `MonotoneMaps` take it from the other side of the pair (`0` for `zero`, or a qualified name for the same global). In `EckmannHiltonSquares` the prototypes solve an implicit to a different term (`whiskerL …` where the current rule gives `idpath …`), which the kernel also accepts.
  - No rule now rejects 36 of the 69 files, against 2 of 30 on 2026-11-27: the library has come to depend on the rule.

**Why `wlrnat_V` failed (2026-12-12).** The late guess failed because the unifier did not recognize two spellings of one global as the same term, not because the guess came too late. A trace (`trace.patch` in [`docs/experiments/same-head-12/`](../experiments/same-head-12/)) shows it:
- The current rule guesses `concat …` pairs eagerly while `?_121` is unsolved, so the argument attempt assigns `?_121` directly.
- Under late guessing another constraint solves `?_121` first, as `concat … x u` with `idpath` spelled short. The guess then compares it with the same term spelled `Foundations.Identity.idpath`, because stored definition bodies are qualified (Issue #50).
- `a == b` fails on the spelling. Both sides unfold to an `idRec` stuck on `x`, which the structural comparison postpones. Both sides are meta-free, so the same-head rule does not run, and the guess path uses `checkMetaFree = true`, so the kernel is not asked. The guess postpones a constraint and is refused, leaving `?_124` unsolved.

**Two fixes on `investigate/same-head-12`.** Each is its own commit there:
- *Spelling:* `unifyWith` treats two terms as equal when they agree after `qualifyGlobalRefs`. Under the current rule this changes no verdict and no emitted core on the 69 files.
- *Drain:* a postponed constraint whose sides zonk to the stored terms is kept without being unified again. Unification is deterministic in its zonked inputs and the local context's `let` values, with one exception: unifying `El ?m …` against a type reads the universe of `?m`'s type, which a later solution can change while the pair zonks to itself. So a pair with `El ?m …` on top is always unified again (`isElMeta`; §47m), and otherwise the result is the same. Before this fix, late guessing re-unified every waiting constraint after each successful guess: on `Syllepsis.fj`, 345 drain rounds and 6,797 re-unifications, against one round under the current rule (counted with a temporary trace).

**Results with both fixes**, on 2026-12-12:

| Build | Probes | Corpus (69 files) | Corpus time | Library gate |
| --- | --- | --- | --- | --- |
| Current rule (`main`) | `ShG1`, `N4` rejected | 69 accepted | 9.7 s | 3.3 s |
| Current rule with both fixes | same as `main` | same verdicts, byte-identical core | 10.8 s | — |
| On demand with both fixes | accepts `ShG1` and `N4` as well; rejects `ShAf`, `ShDf`, `ShG3`, `ShI1`, `N5` as `main` does | 69 accepted | 13.0 s | 4.9 s, `lib/statements` unchanged |

Method: corpus time is the wall time of `check --json --root lib`, the median of five runs per file, summed over the 69 files, at `nice -n 19` on a shared 20-core WSL host; gate time is `scripts/verify_lib.py`'s own total. The slowdown sits in the Eckmann-Hilton files: `Syllepsis.fj` 0.75 s to 1.64 s, `EckmannHiltonNatural.fj` 0.37 s to 0.84 s; the 11 other files that take over 0.2 s slow down by 7–15 % (median 10 %), about what the spelling fix costs by qualifying both sides on every mismatch. On demand emits different core in 7 files: `Algebra`, `Identity`, `Equiv` and `MonotoneMaps` only in spelling; `EckmannHiltonSquares`, `EckmannHiltonNatural` and `Syllepsis` in a solved implicit, with a term the kernel also accepts. `FeijoaTests.Surface.*`, `FeijoaTests.Negative` and `FeijoaTests.LSP` pass with on demand except the §47g guard as it then stood, which pinned the rejection this design removes.

**Landed on `main` (2026-12-12).** The port keeps the branch head's logic and drops its `sameHeadLastResort` switch. One change: the drain skip also unifies again a pair with `El ?m …` on top, because unifying `El ?m` against a type reads the universe of `?m`'s type (`reifyCode`), which a later solution can change while the pair zonks to itself. A first version, which unified again any pair whose metavariables have types that mention a metavariable, cost 15.3 s on the corpus against the branch head's 12.4 s (`Syllepsis.fj` 1.57 s to 2.83 s). With the narrower check the port gives the branch head's verdicts and byte-identical core on all 69 files and all 21 probes, in 12.39 s against 12.34 s (`compare.py`, median of three runs per file, summed). §47g now pins the acceptance of `ShG1`; §47j–§47l add `N4`, `N1`–`N2` and `N5` as tests, and each fails on the variant its comment names.

*The `El ?m` exception* is tested by §47m: `g.{u} {A : U (succ u)} (x : A) (B : U u)` applied to `h k : U 1`. `El ?A` against `U 1` needs `1 < succ ?u`, which only `k` decides, so the pair waits with nothing in it to change. The branch head, whose skip has no exception, rejects the file with `UNSOLVED_META`; `main` and the port accept it.

*Tactics.* Probes written as tactic blocks showed that the deferral did not reach them: `apply useP h0; exact q`, `refine useP h0 _; exact q` and `apply useP; exact h0; exact q` (the `ShG1` case) were still rejected with `TYPE_MISMATCH`, as under the eager rule, because the drain inside `apply`, `refine` and `exact` made the guess before the next tactic supplied `q`. The drains inside those steps now leave the deferred pairs alone; the drain at the end of the block guesses, as does the drain in `ap`, which builds its subgoal from the solutions. A tactic that inspects the goal's shape (`intro`, `rfl`, `cases`, …) drains on demand while the goal mentions a metavariable, as elaboration does; without that, `apply mk2 hT; intro x; exact x` (`N2` as tactics) fails with `TACTIC_FAILED`. §47n pins all five cases. With the tactic change the corpus gives the same verdicts and byte-identical core, in 12.41 s against 12.52 s before it (`compare.py`, as above).

*Review of PR #277 (2026-12-12).* The review reproduced three regressions against `main`, each now fixed and pinned:
- **Other shape checks.** Only the function-type checks drained on demand, so a path lambda, a pair, `inl`, `nil` or `fst` against `Ret ?b` failed with `NOT_PATH`, `NOT_SIGMA`, `NOT_SUM` or `NOT_LIST` where `main`, guessing at once, accepted them. Every shape check that ends in such an error (40 sites in `Elab.lean`) now normalizes through `whnfNeed`. When the type is stuck on a metavariable (`needsOnDemand`: not a former, not headed by a variable or an opaque global, not an unsolved type metavariable), it drains on demand and normalizes again (§47o).
- **`apply` on a stuck function type.** `apply mk hT` decided from `Ret ?b` against `Nat` to peel no argument. `applyPeel` now resolves both shapes the same way first (§47n, `ShN6`).
- **Goal order.** After `apply foo` with `foo (n : Nat) (h : P n)` against `P zero`, `n` stayed a goal, so `exact h` met it, while `--goals` reported only `h` (the final drain had guessed `n`). Before a tactic is aimed at a goal, `settleGoals` now tries the deferred pairs that mention the goal's own metavariable (§47n, `ShN7`; `tests/extraction.sh` checks the report).

The second round found five more, each fixed and pinned:
- **Tactics that test a shape with plain `whnf`.** These were `intro x y` after its first binder, the function in `ap`, the scrutinee of `cases` and `induction`, and the proof in `rewrite`. Each now resolves the shape first (§47q).
- **A bare type metavariable.** Unlike elaboration, a tactic cannot solve one by unification, so `TacticCtx.whnfShape` drains on demand for `?A` and `El ?A` as well. `apply` keeps `whnfNeed`, because it solves the goal by unification.
- **One pair solving two goals.** `settleGoals` now drops a goal that is already solved before it checks whether any pairs remain (§47q).
- **An unannotated lambda against `El ?A`.** Here the check cannot solve `?A`, though a deferred pair can. Where elaboration can solve a bare type metavariable itself, it still does so without guessing. When a term's check fails on shape against one, `ElabEnv.shapeRetry` tries the pairs that mention it and elaborates the term again (§47r).

The probes, every test case and all 69 files give the same verdicts and byte-identical core as before this round, in 11.34 s against 11.57 s (`compare.py`, median of three).

The third round found three more, of the same kind. In each, deferral took away a solution that some later step needed and could not make itself:
- a lambda's parameter type that an operand has to show (`f zero` with `f : El ?A`, `fst p`);
- a lambda inside a list or a pair;
- a universe.

So the PR stops repairing these one at a time and adds a fallback. **A declaration that fails with the guess deferred is elaborated again with the guess made at once** (`elabSurfaceDecl`, `ElabState.eagerSameHead`); when both fail, the first error is reported. In eager mode nothing is recorded, so on-demand drains, `settleGoals` and `shapeRetry` do nothing, and unification follows the `M10.0u` rule.

A build that always takes the eager path matches `main` on every probe and on all 69 files, with byte-identical core (`compare.py`). So the deferral never fails to elaborate a declaration that `main` elaborates. It still gains the declarations that only the deferred guess accepts, such as `ShG1`.

The claim has two exceptions. First, the fallback sees only elaboration errors, because the kernel checks the emitted core after the whole module graph is elaborated, so a deferred guess that elaborates but that the kernel rejects is not retried. Second, a deferred attempt that runs out of fuel reports `OUT_OF_FUEL` instead of retrying, as `--fuel` requires. The pre-`touching` form of `Mix` (§47p, `ShP`) shows the first can happen: draining every pair committed `?m := zero`, and the kernel rejected `t`. No corpus file does it, and no reviewer example does where the eager rule would pass. The fallback never triggers on the corpus: a build without it accepts all 69 files with the same core.

With the fallback, a case that `main` also accepts no longer tests the deferred machinery, because the fallback rescues it. So every §47 case from 47a to `ShS1` is also checked with the fallback off (`shAcceptedBoth`, through `elabSurfaceDeclCore` with `eager := false`), and the kernel checks the result. Turning off `needsOnDemand` and `settleGoals`'s solved-goal check makes 18 of those guards fail.

Inside a guess (`checkMetaFree`), a nested same-head pair is now tried at once, as the reviewer suggested, so `neg (neg ?b)` against `neg (neg true)` is solved by the deferred guess itself. §47s pins all eight examples. The corpus takes 11.45 s against 12.10 s on the previous head (`compare.py`, median of three).

The review also found that an on-demand drain guessed every deferred pair, including one a later argument would decide: `pass h0 (mk hT zero) q` committed `?m := zero` while exposing `Ret ?b`. `main` rejects this file too. On-demand drains now guess only the pairs that mention a metavariable of the stuck type (`GuessMode.touching`), and the file is accepted (§47p).

*Where the time goes* (`time_files.py`, median of five runs per file, summed): the `M10.0u` rule 9.68 s; with the spelling check 10.73 s; with the drain skip as well 10.75 s; with the deferred guess 12.92 s, almost all of the last step in `Syllepsis.fj`, `EckmannHiltonNatural.fj` and `Lib.fj`, which imports them. The spelling check qualified both sides on every mismatch. It now runs only in an argument attempt (`checkMetaFree`), the one place a pair with no term or level metavariable, and no metavariable in a local definition's value, is not left to the kernel. Verdicts and core stay the same, and the corpus takes 11.22 s against 12.22 s (`compare.py`, median of three). A build without on-demand drains takes the same time on the corpus (11.68 s against 11.79 s) and fails only the needed-early probes. So the remaining cost is the guesses at the drains' fixed points.

*The drain skip, tested.* With the skip disabled, the probes, every new test case and all 69 files give the same verdicts and byte-identical core, in 14.06 s against 11.79 s. The skip rests on reading `unifyWith`. Beyond the zonked sides and the local context's `let` values, it reads the state in four places. A metavariable's face context is fixed when the metavariable is created. Its type is read when it is solved, which is progress, not a postponement. The pattern check reads the zonked spine. Only `El ?m` against a type postpones on something else, the universe of `?m`'s type (`isElMeta`, §47m).

**Reproducing.** The probes, the script that writes them, the runners and the trace patch are in [`docs/experiments/same-head-12/`](../experiments/same-head-12/). Build `feijoa` at these points and copy each binary into one directory as `feijoa.<variant>`:
- `main` at `72e7cb6` (the merge base of `investigate/same-head-12`) for *current*;
- `investigate/same-head-12` with `sameHeadRetries := 0` and `sameHeadLastResort := false` in `Unify.lean` for *no rule*;
- its commit "same-head rule as a last resort in drainPostponed" for *last resort*;
- its commit "drain on demand when elaboration is blocked" for *on demand*;
- its head for *on demand with both fixes*, and the head with `sameHeadLastResort := false` for *current with both fixes*.

Then run `python3 docs/experiments/same-head-12/run_probes.py <dir>` and, from the repository root, `python3 docs/experiments/same-head-12/run_corpus.py <dir>`. `compare.py` and `time_files.py` take any list of variants, the first as the baseline, and gave the table above. They are kept as the record of this measurement; for a new comparison use [`scripts/compare-builds.py`](../../scripts/compare-builds.py), which merges them (`--probes docs/experiments/same-head-12/probes` checks the probes too).

**Not measured yet:** whether giving each global one spelling when terms are built would let the spelling check go entirely.

**Guesses that remain.** On 2026-12-16 (#282) a same-head pair whose unfoldings fail outright is deferred like one whose unfoldings postpone: it is recorded for `trySameHeadCands` and postponed, so it is checked again. Only an occurs check (`metaScopeEscape`) or a missing metavariable makes the unfoldings fail; the change gives the same verdicts and byte-identical core on the probes and all 69 files, in 18.2 s against 17.9 s ([research log](../research-log.md)). The `M10.3` structure-head path (`hasSameStructHead`) still tries the arguments before the unfoldings, on purpose: deferring it gives the same verdicts, but solves implicits from the unfoldings, so 6 library files emit `fst X` where their statements said `DCPO_dcpo_carrier X`, and the corpus takes 28.0 s against 17.8 s. So isolation holds with one named exception: outside a guess (`checkMetaFree`) and the eager fallback, every same-head guess goes through `trySameHeadCands` except one whose head is a declared `structure`.

**Two different names (2026-12-31, #670).** The rule asked for the same name on both sides at once. For `def Named := Unital second zero`, the problem `Unital ?op ?e =?= Named` has two different ones. Both sides were unfolded all the way, `?op` was left applied to a variable and a constant, and the program was refused. Now `alignHeads` first unfolds the side whose definition comes later, one step at a time, until both sides apply the same definition. A definition can only use earlier ones, so this order meets the common one if there is one that both sides reach. [Lean's kernel](../bibliography.md#type-checking-in-lean-4) also chooses the side to unfold, by the height of the definitions. `alignHeads_left` proves that a name on the left is seen through, however many names there are on the way. An argument that takes the place of a variable keeps its type if the kernel can't infer it, as `eWhnf` does: for `def T x := P (snd x)`, the problem `P ?n =?= T (a, b)` would otherwise be solved by `snd (a, b)`, which the kernel refuses. The guess is still made only where comparing the unfoldings gets stuck. On the library, 24 of 4,306 declarations whose type was given by a name were refused for this reason, and none is now. [The log](../research-log/2026-12-31-rewrites.md) has the measurements.

**Nothing left to solve (2026-12-31, #670).** The search for an instance also asks whether two types without metavariables are the same, and there the arguments were not compared. `IsCommutativeMonoid add 0` and `IsCommutativeMonoid plus_nat zero_nat` agree argument by argument, but not after unfolding the structure, where `add` stands applied to variables. So the instance was found while a level was open, and not when it was known. In a guess, types of the same structure are now compared by their arguments first in both cases.

## 7. Open questions for the sponsor

1. Adopt (a)–(c) as the successor of the `M10.0u` rule, pending the measurements above? It changes when the rule commits, not whether it can.
   **Answered (sponsor, 2026-12-12):** adopt on demand, (a) and (b), with §47g flipped to accepted and new tests, accepting the extra checking time in the Eckmann-Hilton files. The sponsor first planned three PRs (the spelling fix, the drain fix, the rule switch), then asked for a single one instead.
2. Is (c), naming the guess in diagnostics, wanted independently, even if the rule stays as it is?
   **Decided (session, 2026-12-12): not now.** No file in the corpus is rejected after a guess, and the one known way left to reach a wrong guess, an implicit needed before its deciding argument (§47l), already fails at the application with `NOT_PI`. Naming the guess needs the elaboration state on the error path (`SurfaceElabErr` carries none), and for a kernel rejection a record of the guesses in the check report. Revisit when a library port or a user reports a rejection traced to a guess.
3. Is the solution-preservation proof of §5 worth a milestone of its own now, or later, once the guess step is separated?
   **Decided (session, 2026-12-12): later.** Soundness does not depend on it, and the guess step is not yet fully separated (§6, "Guesses that remain"). The proof also needs a completeness statement for conversion that `L5` may not give. The cheap first step is the isolation property, which since #282 holds except for structure heads (§6, "Guesses that remain"); a proof would have to treat that path as a second guess step or show it forced.
4. Which further corpora should the measurements cover (the remaining Quince files, `M12.2` probes)?
   **Decided (session, 2026-12-12): none beyond the repository.** Neither set exists as files here. The measurements cover every `.fj` file in the repository (the 69 of §6 and `Feijoa/Experiments/RingPaths/RingPathsHand.fj`, which both builds accept), and `scripts/verify-lib.sh` checks each new library module as it lands.

The sponsor may overrule questions 2–4. [AGENTS.md](../../AGENTS.md) and [PLAN.md](../../PLAN.md) say #12 names no reserving rule, so the session decided them.

## 8. References and what was checked

Checked through search results only when this note was written (bibliographic details and the passages quoted above, not the full texts):
- Abel and Pientka, *Higher-Order Dynamic Pattern Unification for Dependent Types and Records*, TLCA 2011, LNCS 6690, pp. 10–26, and Abel's errata for it (pruning "overzealous and loses solutions").
- Ziliani and Sozeau, *A Unification Algorithm for Coq Featuring Universe Polymorphism and Overloading*, ICFP 2015, and *A comprehensible guide to a new unifier for CIC including universe polymorphism and overloading*, JFP 27 (2017) e10.
- Agda's `Agda.TypeChecking.Injectivity` API documentation (constructor-headedness).
- *Type Checking in Lean 4* (lazy delta reduction and the same-declaration argument check in the kernel).
- Gundry, *Type Inference, Haskell and Dependent Types*, PhD thesis, Strathclyde, 2013.

Standard results cited from the literature without rereading them: Huet 1973 and Goldfarb 1981 (undecidability), Miller 1991 (patterns).

Not verified, because the hosts were outside this environment's network allowlist: the full texts of the papers above, beyond their abstracts and the passages quoted in search results. In particular:
- the exact rules of Abel and Pientka's algorithm and their theorems about it;
- the details of Coq's first-order approximation;
- how Lean's elaborator (`Lean.Meta.ExprDefEq`) treats a same-head pair whose arguments contain metavariables.

These should be checked against the sources before §2 is relied on in a decision.

On 2026-12-12 the bibliographic details of every work above were checked against the publisher's record (Crossref, the Springer volume, the University of Strathclyde's thesis record, the authors' pages, Hackage), and entered in the [bibliography](../bibliography.md). The same check confirmed four passages against their texts: Abel's errata ("pruning as described in the paper is overzealous and loses solutions"), Gundry's thesis errata ("pruning is not most general"), the Agda documentation's definition of constructor headedness, and *Type Checking in Lean 4*'s account of lazy delta reduction and the congruence check on two applications of one constant. The full texts of the papers were still not read.
