# 2026-12-31 — Types, Elements of `Empty` and Proofs by Recursion Are Left Out (ADR-35, Step 2)

- **Question:** can the extractor leave out the values that no program looks at, as [ADR-35](../decisions/adr-35-finite-types-as-numbers.md) decided, and does any program that extracted before change?
- **Change:** it leaves out a type passed to a recursion, a value taken from an element of `Empty`, and a proof whose type is computed by recursion, where every case is `Empty` or a path. Where every case is `Empty` or `Unit`, the program holds the unit value and does not compute the proof ([design](../design/extraction.md#types-and-proofs-by-recursion-are-left-out-adr-35)).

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

Now a function on types is unfolded first, except a recursion or a case split on an unknown value. The programs with the hash map take 0.7 s again, and the search runs. The test has a small program for each case, `Structures.words` and `ChangingFamily.first_from`.

My comparison of the library's programs had not shown this, because it left out definitions whose files take over 0.6 s to check. The comparison below includes them.

## One value in two forms

The review of [#696](https://github.com/d2b4/feijoa/pull/696) found working programs that this step refused. The example here is `Tagged n := Nat * P n`, where `P n` is `Empty` for 0 and `Unit` otherwise:

- **A type that is evaluated holds more.** For an unknown `n` a program kept the number of a `Tagged n` and left the proof out. `Tagged 2` evaluates to `Nat * Unit`, whose elements are pairs.
- **The type of an entry was no longer evaluated,** because the new rules can read `Tagged 2` as it stands. `x : Tagged 2 := (3, tt)` stopped with `LIVE_CUBICAL_OP`. Now the type of an entry is evaluated until every part is plain data, as before this step (`extEntryTy`).
- **A value transported along such a type was refused,** as in `coe (i. Sum Nat (P 2)) 0 1 x`. The program of a transport is the program of its value, and the extractor knew this only for types without a recursion in them. The proof does not need that limit, so it is gone, and a type line with a proof about an unknown number works too.
- **The two forms met inside a program,** which I found by trying more programs of this kind. In `ident 1 (k, tt)`, with `ident n` a function on `Tagged (succ n)`, the function takes a number and the argument is a pair. That stopped with `EXTRACT_IR_TYPE_MISMATCH`. The same happened to lists and sums of such pairs.

The next version converted one form to the other wherever they met, and that was too slow.

### A conversion inside a loop

A second review gave loops in which the forms meet at each turn. The time of `extract --run`, with a list of 100,000 numbers or 100,000 calls, and 1,000 turns:

| Loop | Before this step | With conversions | Now |
| --- | --- | --- | --- |
| Read the first item of a list of numbers with a proof | 0.10 s | 24.0 s | 0.15 s |
| Pass the list through a function that returns it | 0.07 s | 52.5 s | 0.07 s |
| Pass a function through a function that returns it, then call it | 0.08 s | 35.4 s | 0.14 s |
| Pass the list to a loop that gets it for an unknown number | refused | 0.10 s | 0.13 s |
| The same with two lists that change places | refused | 24.3 s | 0.18 s |

Each turn converted the whole list, or wrapped the function once more. I had written in the design that a list is converted "once for each place where the two forms meet", and had not asked how often a program comes to such a place.

The cause was that a proof of `leq n m` had two forms: nothing for an unknown `n`, and the unit value for a known one. Now it has one, the unit value, because every case of `leq` is `Empty` or `Unit`. So there is nothing to convert in these programs. A conversion is left only for a pair or a sum from a function that was translated for an unknown type argument, as the library's search is. `EShape.recast_loopFree` proves that it has no loop and no call.

The test has 11 programs with such types (`TwoForms`) and the first three loops at the size of the table, with a limit of 8 s (`FormsInLoops`).

`nat_leq_dec`, the library's decision of `leq`, is also a value with such a proof, so programs can branch on it now ([#648](https://github.com/d2b4/feijoa/issues/648)). It compares 100,000 with 100,001 in 0.1 s, imports included.

## The library

- **All programs:** I gave 2,285 definitions of `lib/` and `examples/` to the extractor before and after the change. 313 more were left out, because their files take over 5 s to check, and so were 68 files that take over 20 s, most of them about the reals. After the last change, which only concerns inputs of type `Empty`, I ran the two definitions that have one again and not the whole comparison.
  - 307 give exactly the same program, and 1,960 are refused by both.
  - Seven in `Surface.ExtractNumbers`, which compute with fractions, give another program, with equal values on the inputs that fit. All seven are larger: five by 4 to 6 %, `q_mult_cmp_e` by 40 % and `q_plus_cmp_e` by 57 %. In `frac_plus_e`, which I compared by eye, the new program computes each fraction once and holds it, with the unit value for its proof, where the old one put the parts of the fraction in place. An earlier version of this log said that most are smaller, which was wrong.
  - `distinct_words` of `examples/finite_maps` gives another program too, 0.2 % shorter, with equal values. It holds two `let`s for unit values less.
  - No definition takes over twice as long to extract as before, plus 0.5 s. The comparison ran next to other work and reported two, which take the same time as before when they run alone.
  - Ten are accepted now. Eight are about divisors: `factorial_three_divides_six`, `nat_divides_factorial_mul_factorial_add` and `nat_divides_factorial_sum` in `Combinatorics.Factorial`, `nat_bezout` and `nat_divides_l_lcm` in `Combinatorics.NatBezoutLcm`, and `divides_l_nat_gcd_r`, `nat_divides_l_gcd` and `nat_divides_l_gcd_l` in `Combinatorics.NatGcd`. The ninth is `openTruncUnit` in `examples/surface/Truncation.fj`, which takes a value of `Unit` from a truncation. A program returns the unit value there without a look at it. `tests/extraction.sh` used it as an example of a refused program, and has `openTruncBit` for that now, which returns a `Bool`. The tenth is `exfalso` in `examples/NatClient.fj`, whose input has type `Empty`.
  - None is refused that was accepted before. An earlier version refused every definition with an input of type `Empty`, because nobody can call it, and so `Surface.Hedberg.decEmpty`. The review found that this takes something away for no gain. Now such an input is a precondition, like any other proof. `decEmpty` gives the program that it gave before.
- **A proof that is now a useful program:** `nat_bezout n m` gives coefficients of Bézout's identity. The time without the 0.33 s that it takes to check the files:

| `nat_bezout` | Result | Time |
| --- | --- | --- |
| 60,000 and 40,000 | `a = 95998399960001`, `b = 143997599940001` | 0.04 s |
| 100,000 and 1 | `a = 1`, `b = 99999` | 0.1 s |
| 1,000,000 and 1 | `a = 1`, `b = 999999` | 1.3 s |

  The last two rows show that the time grows with the sum of the inputs, because the library's function recurses on a bound for that sum.
- **What the theorems say:** the same as before. `Lower.lean` and `Sound.lean` prove the extraction theorems for the new cases. The relation between a term and its run-time value has a new case for a proof inside a program, which says only that the term is well typed. `ExtRel`, which the theorems use, excludes that case, so it holds for the same terms and values as before. [`SameRelation.lean`](../experiments/fin-extraction/SameRelation.lean) proves this in Lean against the old definitions. Five of the 486 theorems that `Feijoa/Audit.lean` listed before are stated with `ExtRel` or `ExtRelSh`. Ten others rest only on a changed function or type of the extractor ([how to list them](../testing.md#the-pinned-lean-theorems)).
- **New import:** the proof that a value taken from `Empty` is never reached uses that `Empty` has no closed element, which the [model](../../Feijoa/Model/) proves. So `Residualize/Sound.lean` imports `Feijoa.Model.Soundness`. `scripts/gates/source_scan.py` allows this one import and no other. In a file with an axiom the extractor refuses such a value as before.
- **Replay:** build this version and the one before it, copy each program, and run, from the root of this version:

```sh
bash scripts/bazel.sh build //:feijoa-unproved   # gives .bazel/bin/bin/feijoa-unproved
python3 docs/experiments/fin-extraction/compare.py . OLD NEW   # about 20 minutes on four cores
.bazel/bin/bin/feijoa-unproved extract --root lib lib/Combinatorics/NatBezoutLcm.fj \
  --entry Combinatorics.NatBezoutLcm.nat_bezout --run '[60000,40000]'
LEAN_PATH=.bazel/bin lean docs/experiments/fin-extraction/SameRelation.lean   # `lean` of the repository's toolchain
```
