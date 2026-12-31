# 2026-12-31 — The Evaluator That Computes Each Argument Once, in the Product and Proved (#623)

- **Question:** Does the evaluator of [ADR-36](../decisions/adr-36-shared-evaluation.md) give the same answers as the present one for the full language? Until now that was proved for a small language only ([log](2026-12-30-shared-evaluation.md)).
- **Change:** `Kernel.Shared.whnfTy` and `Kernel.Shared.whnfTm` in [`Feijoa/Kernel/Eval/Shared/`](../../Feijoa/Kernel/Eval/Shared/Eval.lean). They are total Lean functions, with no `implemented_by`. Nothing calls them yet. The present evaluator is now split into one step of its rules (`stepTy`, `stepTm`, `elimTm`) and the recursion around it, so that both evaluators apply the same rules. [`SplitEvaluator.lean`](../experiments/shared-evaluation/SplitEvaluator.lean) has the version from before the split (`16c9a69`) and a proof that both are equal for every input, on the same two axioms.
- **Proofs:** for every signature, context, term and amount of fuel. Everything is about the outcome of the whole evaluation, with collections and with runs that start again:
  - `whnfTm_ok`: an answer of the new evaluator is an answer of `Kernel.whnfTm` with some fuel.
  - `whnfTm_of_ok`: an answer of `Kernel.whnfTm` is an answer of the new one with the same fuel.
  - `whnfTm_mono`: more fuel changes no answer.

  The same three hold for types. `Feijoa/Audit.lean` pins the six statements. Each prints:

  ```text
  depends on axioms: [propext, Quot.sound]
  ```

- **How the proof goes:** a function outside the table says which term each cell stands for. The table is *right* if each cell's source stands for that term, and its value, if it has one, stands for what `Kernel.whnfTm` gives. Each part of the evaluator keeps the table right, keeps the cells that waiting steps need, and gives a value that stands for the right answer. The cubical rules need one argument for all of them: they get terms that were read back, and `stepTm_ev` says that a rule only passes on what the evaluators given to it decide.
- **Size:** about 5,200 lines of proofs for 900 lines of evaluator. The proposal guessed one to three thousand. 1,150 of them are about which variables a term reads, which the collection uses, and 650 about folded definitions and calls with several arguments.
- **One change to the evaluator that the proof asked for:** a function applied to several arguments binds them all at once, as the present evaluator does. The trial stopped when the body was a variable that stands for a function, as in `(fun x => x) (fun y => y) a`, and spent one more unit of fuel there than today. `bindArgs` now follows such a variable.
- **Time and memory:** the program was built with the new evaluator in the place of the present one, for this measurement only.

  | Program | Size | Now | Trial | New evaluator |
  | --- | ---: | ---: | ---: | ---: |
  | `twice`: recursive result used twice | 4,000 | over 5 s | 0.01 s, 25 MB | 0.01 s, 26 MB |
  | `pair` | 4,000 | over 5 s | 0.01 s, 25 MB | 0.02 s, 28 MB |
  | `append` | 2,000 | 0.17 s, 17 MB | 0.88 s, 21 MB | 1.02 s, 22 MB |
  | `loop` | 2,000 | 2.03 s, 18 MB | 6.58 s, 21 MB | 5.69 s, 22 MB |
  | `reverse` | 2,000 | 1.42 s, 18 MB | 3.45 s, 44 MB | 3.40 s, 52 MB |
  | `sort` | 2,000 | 1.42 s, 19 MB | 4.99 s, 55 MB | 5.85 s, 82 MB |
  | `read twice` | 2,000 | 1.35 s, 18 MB | 5.85 s, 44 MB | 5.77 s, 62 MB |
  | The library's search for a repeated value, imports included | 15 | 3.87 s, 1,351 MB | not run | 1.73 s, 45 MB |
  | | 40 | over 20 s | not run | 2.56 s, 79 MB |

  One run each with [`measure.py`](../experiments/shared-evaluation/measure.py) and `--fuel 2000000`, the search at the default fuel, on a 4-core cloud worker with a test running beside it, so differences of a tenth say nothing. Three more runs of `append` on the idle machine gave 0.17 s, 0.82 to 0.88 s, and 1.01 s. So the new evaluator is up to a fifth slower than the trial, and takes up to half as much memory again for lists. Like the trial, it is much slower than now on `append`, which uses nothing twice. The review measured 6.6 times at 1,000, 2,000 and 4,000. Another run of the whole table, with the script under "Replay", gave 6.5 to 7.1 times there, and every other row within a seventh of the figure above.

  All 204 library modules of `1508890`, each elaborated and checked alone: the 816 output files are the same, byte for byte. Elaborating took 83.0 s of processor time in place of 83.2 s, and checking 25.7 s in place of 23.9 s. The largest increase in checking is `Numbers.CutsConstructiveReals`, 1.35 s in place of 0.79 s. The peak memory of one module is 102 MB with both.
- **Replay:** `bash scripts/bazel.sh build //:Feijoa.Kernel.Eval`, then `bash scripts/bazel.sh run //:lean_env -- lean "$PWD/docs/experiments/shared-evaluation/SplitEvaluator.lean"`, which takes about a minute. The tests are in `//:unit_tests`, and the pinned statements in `//:axioms_test`. For the table, [`replace_evaluator.py`](../experiments/shared-evaluation/replace_evaluator.py) puts the new evaluator in the place of the present one in a second worktree, and its first lines say how to build that program. Then `measure.py NOW=PROGRAM NEW=PROGRAM --fuel 2000000 --jobs 1 --limit 20 --only twice,pair --sizes 4000`, the other programs with `--sizes 2000`, and the search with `--search lib --sizes 15,40` and without `--fuel`.
- **Not proved:** any bound on time or memory. `FeijoaTests/SharedEval.lean` runs three programs that would take two to the power of 300 steps by substitution, and two that outgrow the first table.
- **Next:** the comparison, the checker and the extractor call it, with tests that keep the gain ([plan](../design/shared-evaluation.md#how-to-build-it)). Issue 623 stays open until then.
