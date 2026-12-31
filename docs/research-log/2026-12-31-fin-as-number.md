# 2026-12-31 — An Element of `Fin n` Runs as Its Number (ADR-35, Step 3, #589)

- **Question:** can a program over `Fin n` take `n` as an input, and does its text stop growing with `n`?
- **Change:** the extractor recognizes `Fin i` by its recursive definition, and a program holds an element as a number below `i` ([design](../design/extraction.md#an-element-of-fin-n-is-a-number-adr-35)).

**Extraction**, of the programs in [Fin.fj](../experiments/fin-extraction/Fin.fj). "Before" is step 2. The text is that of the program, without the run-time functions around it.

| Program | Before | Now |
| --- | --- | --- |
| A sum of ones over `Fin 10` | 0.01 s, 3,554 characters | 0.01 s, 277 characters |
| over `Fin 100` | 0.04 s, 234,043 characters | 0.01 s, 278 characters |
| over `Fin 1000` | 2.6 s, 22,145,442 characters | 0.01 s, 279 characters |
| over `Fin n`, with `n` an input | refused | 0.01 s, 299 characters |
| A sum of squares, `n` an input | refused | 0.01 s, 817 characters |
| A search for a repeated value, `n` an input | refused | 0.01 s, 1,384 characters |

**Running** these programs is still slow, because each step of the recursion wraps the function on `Fin k` once more. Compiled with `leanc -O3`:

| Program | Size | An ordinary loop | Now |
| --- | ---: | ---: | ---: |
| Sum of squares over `Fin n` | 10,000 | 0.004 s | 0.23 s |
| | 100,000 | 0.005 s | over 6 s |
| Search for a repeated value | 1,000 | 0.008 s | 3.6 s |

The time grows with the square of `n`, as [#615](https://github.com/d2b4/feijoa/issues/615) says. The [passes](../design/finite-types-in-programs.md#three-passes-over-the-extracted-program) of the next step remove that.

- **What the theorems say:** the relation `ExtRelSh`, which the proofs use, has a new case: a term of type `Fin n` is related to a number `v` below `n` when it equals the element with `v` elements before it. `ExtRel`, the relation in the theorems about a finished program, leaves the new case out. An entry whose own type mentions `Fin n` is extracted in the old way, so callers read and write the same JSON as before.
- **Why `ExtRel` leaves it out:** otherwise the theorems would allow a program of type `Fin 3` that returns a number, which is not what a caller reads.
- **What it costs other programs:** `ServiceExamples.Runs.ticks_tree`, a service on bytes, takes 7.3 s to extract, where the version before takes 7.0 s, and the program is the same. The first version took 1.5 s more than the one before. To find `Fin`, it evaluated the argument type of every function into types. Now it does so only if that type is written as `Nat` or as a name (`canBeNat`).
- **Replay:** build this version and the one before it, copy each program, and run about four minutes of measurements from the root of the repository. The script compares three programs, so this version is given twice:

```sh
bash scripts/bazel.sh build //:feijoa-unproved   # gives .bazel/bin/bin/feijoa-unproved
bash scripts/bazel.sh run //:lean_env -- \
  python3 $PWD/docs/experiments/fin-extraction/measure.py $PWD/lib STEP-2 STEP-3 STEP-3
```
