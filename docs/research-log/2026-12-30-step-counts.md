# 2026-12-30 — `extract --run --steps`, and Ladders on the Steps of Extracted Programs (ADR-33)

- **Change:** The first step of [what to build](../design/program-cost.md#what-to-build). `IRExpr.evalSteps` evaluates a `CoreIR` program and counts its steps, `feijoa extract --run --steps` prints the count beside the result, and `tests/steps.py` gates how the steps of fourteen programs grow.
- **Proofs:** `IRExpr.runSteps_eq`: the result beside the count is the one that `IRExpr.eval` gives (`propext`, `Quot.sound`). It rests on `IRExpr.evalSteps_same` (`propext`). `CLI.runExtractedSteps_eq`, pinned: `--steps` changes nothing but the count, on success and on failure (`propext`, `Quot.sound`). That the count is the one which ADR-33 describes is a definition, so `FeijoaTests/Steps.lean` compares it with counts made by hand for each kind of expression.
- **Cost of the counter itself** (ADR-40): `Feijoa/Cost/CountedRun.lean` bounds the steps of seven of its recursive functions, among them reading a variable, powers, the two simple loops, and passing the arguments in and the result out (each `propext`, `Quot.sound`). Ten more are in `cost_gaps.txt`. `evalSteps` and `evalArgsC` run the user's program, `EnvC` is a type, and the other loops keep functions in a pair or a list, whose calls `count_steps` can't see.
- **Differences from the trial's function,** `CountSteps.lean`:
  - It covers what #606 added: folds that stop, `listFoldFun`, and powers, which cost one step for each multiplication.
  - The count so far is an argument. In the trial each part returned its steps, and they were added up after a call. A loop then keeps a stack frame for each turn, because no call is the last thing that a turn does.
- **An argument for the count was not enough for long loops.** Three more things kept a frame for each turn, and `Robin.robin` still ran out of stack at 10 million turns:
  1. The number of turns left was only read, so Lean's compiler passed it as borrowed, and a wrapper freed it after the recursive call.
  2. A function made inside the evaluator took nine arguments. The machine passes at most six in registers, and a call that needs stack for the others cannot give its own back.
  3. A function that takes its argument first and the count in a second call goes through `lean_apply`, which keeps a frame for that.

  `natFoldFunHostC`, `listFoldFunHostC` and `closure` in `Steps.lean` avoid all three. `IRExpr.eval` has the first, so `--run` alone stops between 3.5 and 4 million turns: [#627](https://github.com/d2b4/feijoa/issues/627).

| `Surface.StepCounts.alternate` | `--run` | `--run --steps` | Compiled, `-O3` |
| --- | ---: | ---: | ---: |
| 3 million turns | 1.1 s, 843 MB | 0.7 s, 20 MB | |
| 10 million turns | out of stack | 2.3 s, 20 MB | 0.014 s |

A turn that changes an argument and has work left after the call keeps a frame in all three. For `nt n a := match n with | zero => a | succ k => succ (nt k (sub 7 a)) end`, which the review of #628 found, the limits are about 2.5 million turns with `--run`, 7 million with `--steps` and more than 30 million compiled.

On the programs below at `N` = 100,000 and on two searches of a million turns, counting takes 1.1 to 1.6 times as long as `--run` alone.

- **Steps,** at `N` = 50, 100 and 200, with the repairs of #592 and #593:

| Program | Steps | For each unit |
| --- | --- | ---: |
| `StepCounts.alternate` | 757; 1,507; 3,007 | 15.0 for `N` |
| `StepCounts.merged` | 2,844; 5,694; 11,394 | 57.0 for `N` |
| `StepCounts.answers` | 3,124; 6,224; 12,424 | 62.1 for `N` |
| `StepCounts.schedule` | 2,083; 4,183; 8,383 | 41.9 for `N` |
| `StepCounts.reverse_slowly` | 5,405; 20,805; 81,605 | 2.0 for `N^2` |
| `ListRecursion.merged` | 2,842; 5,692; 11,392 | 57.0 for `N` |
| `ListRecursion.merged_picked` | 3,233; 6,483; 12,983 | 64.9 for `N` |
| `ListRecursion.union` | 3,516; 7,066; 14,166 | 70.8 for `N` |
| `ListRecursion.last_multiple` | 3,365; 6,715; 13,415 | 67.1 for `N` |
| `ListRecursion.passed_multiple` | 3,512; 7,012; 14,012 | 70.1 for `N` |
| `Primes.gcd` | 3,525; 7,025; 14,025 | 70.1 for `N` |
| `LetSharing.halve_often` | 4,347; 8,547; 16,947 | 84.7 for `N` |
| `LetSharing.count_from_zero` | 612; 1,212; 2,412 | 12.1 for `N` |
| `LetSharing.add_half` | 820; 1,620; 3,220 | 16.1 for `N` |

- **The rule would have caught #592.** The trial counted 6,043, 17,093, 54,193 and 188,393 steps for `Sort.mergeDNat`, which is `merged` of `StepCounts.fj`, on lists of 50 to 400. From 100 to 200 they grow 3.2 times, and the bound for a linear program is 2.5.
- **The count shows #593.** Before that repair, `halve_often` took 5,798,523 steps at 100, and `answers` took 78.2 for each item in place of 62.1. The other programs above that are not in `LetSharing.fj` took the same.
- **Run time:** `tests/steps.py` takes about 4 s on four cores.
- **Replay:** `python3 tests/steps.py .bazel/bin/bin/feijoa` prints the table.
