# 2026-12-31 — Would the Rules for Speed Have Ruled Out #697? (ADR-41)

- **Question,** from the sponsor: [#655](https://github.com/d2b4/feijoa/pull/655) made some programs slower to extract ([#697](https://github.com/d2b4/feijoa/issues/697)). Can the work on proofs of cost rule this kind of defect out?
- **Answer:** not as [ADR-41](../decisions/adr-41-checker-cost.md) first stood. #655 had proved bounds on steps, and they are true. With one more rule, yes: what is read beside a step of an evaluation has a bound without the size of the term. That theorem is false for the lookup of #655. The [proposal](../design/checker-cost.md#work-beside-an-evaluation) has the rule now.

## Is #655 the cause?

#697 compares e9f2ba9 with aa4f3c3, and #687 landed between them too. We built 6eb899a, the commit just before #655, and aa4f3c3, which is #655, without their proofs. Processor seconds of `feijoa extract`, once each on one cloud worker, both with the library of 6eb899a:

| `repeated_in n` of [Library.fj](../experiments/fin-extraction/Library.fj) | 9 | 13 | 15 | 17 | 19 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Before #655 | 1.7 | 2.2 | 2.5 | 3.2 | 4.3 |
| With it | 1.8 | 2.7 | 5.0 | 12.9 | 44.2 |

| A search over all pairs of `Fin n` ([Search.fj](../experiments/checker-cost/Search.fj)) | 50 | 100 | 200 |
| --- | ---: | ---: | ---: |
| Before #655 | 0.16 | 0.44 | 2.4 |
| With it | 0.21 | 0.73 | 4.6 |

The extracted programs are the same, byte for byte. In the first table the difference is 0.6, 2.5, 9.7 and 39.9 s from 13 on (before rounding), so it grows fourfold when `n` grows by 2. In the second it is at most about twofold, at all three sizes.

## What each part of the design says about it

| Part | Would it have ruled #697 out? |
| --- | --- |
| A bound on the steps of each function | No. The bounds were there and hold |
| A bound on the size of what a pass builds | No. It is asked of passes from a source to its result, and the extractor also evaluates the user's program |
| No question asked twice | No. #655 is such a table, and the cost of a lookup was not in the theorem |
| One step of an evaluation costs little | No. It counted the nodes that a step makes, not those that it reads |
| Tests of growth | Only with terms that share their parts, which the proposal did not ask for |
| **New:** work beside an evaluation has a bound without the size of the term | Yes for `repeated_in`, since the theorem is false there. For the search over pairs, only as far as the limit also covers the types of the variables |

## The trials

- **[`Lookup.lean`](../experiments/checker-cost/Lookup.lean)** has a program of `k` steps that each build one node with the same term on both sides. With a lookup before each step that reads the whole term, and has a linear bound, the program takes at least `2 ^ k` steps, less a linear part (`lookEach_ge`). With a lookup that stops after `n` nodes it takes at most `k * (2 * n + 3) + 1` (`lookSome_le`). Both print `[propext, Quot.sound]`.
- **[`Real.lean`](../experiments/checker-cost/Real.lean)** runs the generated count of the real `Tm.fold`, which hashes a term, on such terms: 123 steps at 4 levels, 2,043 at 8, 32,763 at 12 and 524,283 at 16.
- **Not tried:** a lookup with a limit in the extractor (#698), and a search for other functions that read a computed term at each step.
- **Replay:**

  ```bash
  E=docs/experiments/checker-cost
  bash scripts/bazel.sh build //:lean_env
  T=$(mktemp -d); cp tools/CountSteps.lean $E/Chain.lean $E/Lookup.lean $E/Real.lean $T
  bash scripts/bazel.sh run //:lean_env -- sh -c 'cd '$T'; LEAN_PATH=.:$LEAN_PATH; export LEAN_PATH
    for m in CountSteps Chain Lookup Real; do lean -o $m.olean -i $m.ilean $m.lean; done'
  ```

  For the times, build `//:feijoa-unproved` at both commits, and extract `def rep : Nat := repeated_in 19` with `--root lib --fuel 100000000`. For the other table extract `s_50`, `s_100` and `s_200` of `Search.fj`, with `--fuel 1000000000`.
