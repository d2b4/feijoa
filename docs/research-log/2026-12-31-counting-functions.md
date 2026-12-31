# 2026-12-31 — Counting Functions for Extracted Programs (ADR-33, step 2)

- **Change:** `feijoa extract --steps-module` writes a Feijoa function that returns the steps of an extracted program beside its result, and `--counted-by` checks that a function of the project is that one. The first program with a proved cost is a queue made of two lists, in [`examples/program_cost/`](../../examples/program_cost/README.md): `n` requests take at most `56n + 30` steps.
- **Proofs:** `CLI.countedByFromFiles_sound`, pinned, is about the call that the command makes: an accepted function equals, for all inputs, the pair of the steps and the result of `runSteps`. It rests on `ExtractedProg.stepFun_sound` (the pass), `ExtractedProg.stepTerm_eval` (the definitions) and `ExtractedProg.checkSteps_sound` (the check), also pinned, which use `propext` and `Quot.sound` only. The first uses `Classical.choice` too, as every theorem about our commands does, because of Lean's `String` ([ADR-05](../decisions.md#adr-05-lean-axiom-policy)).
- **Cost of the way itself** (ADR-40): four pinned bounds, `flat_steps_le`, `stepTerm_steps_le`, `checkSteps_work` and `showSteps_steps_le` ([what they say](../design/program-cost.md#the-cost-of-counting)). No new function is in `cost_gaps.txt`, and `IRMem.idx` and `DataTy.toIR` left it.
- **What the proofs of cost found,** in drafts that gave right results:
  - A power inside a power was written out twice at each level, so the text doubled with each. `pow_run` in `Programs.Steps` returns the steps and the power together.
  - The pass renamed the whole rest of the program at each call, which made it cubic. It renames once now, on the way down.
  - Printing a definition counted the variables in scope again at each part. It gets their number as an argument.
  - Lean's derived test for equal types looks at the first part of a pair twice when it is a pair itself, by the count of `count_steps`, and so doubles with depth. `IRTy.same` has a linear bound.
- **What running every program found:** two kinds of program were refused by `--counted-by` right after Feijoa had written their modules.
  - The elaborator writes an omitted type by the name that the type of a function gives it (since #701). `Programs.Steps` had an abbreviation for the answers of a loop that stops early, and the generated modules have the type written out. The abbreviation is gone.
  - In the first argument of `bnd` the type is not known yet, and there the elaborator writes types into functions that stand in pairs. This met every program with a hash map. Such a value is now applied to a function whose type is written.

  No theorem says that the elaborator turns the printed text into the terms that the check expects, so only such a run shows this. Issue [#670](https://github.com/d2b4/feijoa/issues/670) has the general question.
- **The run:** all definitions of `examples/surface/`, `finite_maps/`, `ordered_maps/`, `matrices/`, `program_cost/`, of `lib/Programs/`, `lib/Combinatorics/` and `Foundations.Naturals`: 850 definitions, of which the extractor takes 209 as programs. `--counted-by` accepts the generated module of all 209. The longest has 14,799 lines (`OrderedExamples.Runs.tree_drop`), and programs with a B-tree take 7 to 12 s to write and as long to check, of which about 4.5 s is checking what they import.
- **How tight the queue's bound is:** 1,000 requests take 54,030 steps when all of them find the queue empty, 43,030 when they put and take in turn, and 34,547 when 500 puts come before 500 takes. The bound gives 56,030.
- **Limits found:**
  - The generated module for a chain of 400 nested calls runs out of the elaborator's fuel. One for 200 passes.
  - `QueueCost.fj` takes 5 s to check with its imports, nearly all of it in the elaborator.
- **Replay:** `python3 tests/counted.py .bazel/bin/bin/feijoa` repeats the round trip for eleven of the programs, with each kind of loop.
