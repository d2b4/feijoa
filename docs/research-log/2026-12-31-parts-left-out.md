# 2026-12-31 — Types, Elements of `Empty` and Proofs by Recursion Are Left Out (ADR-35, Step 2)

- **Question:** can the extractor leave out the values that no program looks at, as [ADR-35](../decisions/adr-35-finite-types-as-numbers.md) decided, and does any program that extracted before change?
- **Change:** it leaves out a type passed to a recursion, a value taken from an element of `Empty`, and a proof whose type is computed by recursion, where every case is `Empty`, `Unit` or a path ([design](../design/extraction.md#types-and-proofs-by-recursion-are-left-out-adr-35)).

The programs of the test "Types, elements of Empty and proofs by recursion are left out" in `tests/extraction.sh`, with `extract --run`. All were refused before. The time includes the start of Feijoa and the extraction, about 0.01 s.

| Program | Input | Time |
| --- | --- | --- |
| `left`: the number in a `Sum Nat Empty` | `inl 4` | 0.01 s |
| `pred_self`: a function that needs `m ≤ n`, at `m = n`, with the proof computed by recursion | 10,000 | 0.01 s |
| `walk_top`: a recursion that carries a pair of a number and a proof | 10,000 steps | 0.02 s |
| the same | 100,000 steps | 0.04 s |
| `twice_top`: a recursive function that gets the type of its argument as an argument | 10,000 steps | 0.02 s |

## The type has to be known first

The first version of this step translated every function on types, such as `Pi (A : U 0) -> A -> A`, once for an unknown `A`. The run-time type of an element of `A` is not known there, so the result fits only an `A` whose elements are left out too. For any other it unfolded the function after all. Two things went wrong, and the tests of the finite maps, which had landed in the meantime, found them:

- **Working programs were refused.** `distinct_words` in `examples/finite_maps/Distinct.fj` uses a structure that holds a type. The function on the structure was translated, its argument then did not fit, and the extractor stopped with `EXTRACT_IR_TYPE_MISMATCH`.
- **Other programs took much longer.** Each translation for an unknown type was thrown away. A look-up in the library's hash map took 9.2 s to extract, and 0.7 s before.

Two repairs were too much. To try again after each misfit repaired both, but needed changes in twelve places. To never translate for an unknown type was the shortest, and refused the library's search `finite_enumeration_repeats` with `n` as an input, which this work is for. Its recursion gets another family of types at each step, so there is nothing to unfold.

Now a function on types is unfolded first, except a recursion on an unknown number or list. The programs with the hash map take 0.7 s again, and the search runs. The test has a small program for each case, `Structures.words` and `ChangingFamily.first_from`.

My comparison of the library's programs had not shown this, because it left out definitions whose files take over 0.6 s to check. The comparison below includes them.

## The library

- **All programs:** I gave 2,232 definitions of `lib/` and `examples/` to the extractor before and after the change. 175 more were left out, because their files take over 5 s to check, and so were 62 files that take over 20 s, most of them about the reals.
  - 306 give exactly the same program, and 1,910 are refused by both.
  - Seven in `Surface.ExtractNumbers`, which add fractions, give another and mostly smaller program, with equal values on the inputs that fit.
  - No definition takes over twice as long to extract as before, plus 0.5 s.
  - Eight are accepted now: `factorial_three_divides_six`, `nat_divides_factorial_mul_factorial_add` and `nat_divides_factorial_sum` in `Combinatorics.Factorial`, `nat_bezout` and `nat_divides_l_lcm` in `Combinatorics.NatBezoutLcm`, and `divides_l_nat_gcd_r`, `nat_divides_l_gcd` and `nat_divides_l_gcd_l` in `Combinatorics.NatGcd`.
  - One is refused now: `Surface.Hedberg.decEmpty`, whose two inputs have type `Empty`. Nobody can call it.
- **A proof that is now a useful program:** `nat_bezout n m` gives coefficients of Bézout's identity. The time without the 0.33 s that it takes to check the files:

| `nat_bezout` | Result | Time |
| --- | --- | --- |
| 60,000 and 40,000 | `a = 95998399960001`, `b = 143997599940001` | 0.04 s |
| 100,000 and 1 | `a = 1`, `b = 99999` | 0.1 s |
| 1,000,000 and 1 | `a = 1`, `b = 999999` | 1.3 s |

  The last two rows show that the time grows with the sum of the inputs, because the library's function recurses on a bound for that sum.
- **What the theorems say:** the same as before. `Lower.lean` and `Sound.lean` prove the extraction theorems for the new cases. The relation `ExtRel` between a term and its run-time value has not changed, and of the 486 theorems in `Feijoa/Audit.lean` none reaches a relation that means something else. Ten rest on a changed function of the extractor ([how to list them](../testing.md#the-pinned-lean-theorems)).
- **New import:** the proof that a value taken from `Empty` is never reached uses that `Empty` has no closed element, which the [model](../../Feijoa/Model/) proves. So `Residualize/Sound.lean` imports `Feijoa.Model.Soundness`. `scripts/gates/source_scan.py` allows this one import and no other. In a file with an axiom the extractor refuses such a value as before.
- **Replay:** build this version and the one before it, copy each program, and run, from the root of this version:

```sh
bash scripts/bazel.sh build //:feijoa-unproved   # gives .bazel/bin/bin/feijoa-unproved
python3 docs/experiments/fin-extraction/compare.py . OLD NEW   # about 20 minutes on four cores
.bazel/bin/bin/feijoa-unproved extract --root lib lib/Combinatorics/NatBezoutLcm.fj \
  --entry Combinatorics.NatBezoutLcm.nat_bezout --run '[60000,40000]'
```
