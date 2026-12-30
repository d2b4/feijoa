# 2026-12-30 — Products, Differences and Quotients in the Checker (#594)

- **Question:** which operations on numbers of an ordinary size stop the checker, or make it slow, and can it compute them directly without new trust?
- **Method:** `theorem t : lhs = rhs := <i> rhs` over `Foundations.Naturals`, one file for each equation. Before the change on `main` at `1322fb8`, after it on this change.
- **Cause:** the literal evaluator had a closed form for `add` only. It took a step for each unit of the first argument of `mul`, and left `sub` and `nat_div_mod`, which recurse into a function, to lazy unrolling.
- **Change:** the evaluator recognizes the definitions by their core and computes them with host arithmetic ([numerals.md](../design/numerals.md#arithmetic-recognized-by-its-definition-594)).
- **Proofs:** `Feijoa/Kernel/Eval/LitPrim.lean` proves every value from the rules. `#print axioms` gives `[propext, Quot.sound]` for `evalNatLit_sound`, `evalNatLit_mono` and `convTmDirectCore_nat_lit_complete`, whose statements are unchanged.

| Equation | `--fuel` | Before | After |
| --- | --- | --- | --- |
| `mul 1000000 3` | 1,024 (default) | 1.1 s | 0.05 s |
| `mul 2000000 3` | default | `OUT_OF_FUEL` | 0.05 s |
| `nat_pow 10000000 2` | default | `OUT_OF_FUEL` | 0.05 s |
| `sub 2000 1500` | default | `OUT_OF_FUEL` | 0.05 s |
| `nat_div 1000 7` | default | `OUT_OF_FUEL` | 0.05 s |
| `nat_div 100000 7` | 2,000,000 before, default after | 31 s | 0.05 s |
| `nat_div 1000000007 9` | default | `OUT_OF_FUEL` | 0.05 s |
| `nat_gcd 1000 750` | default | `OUT_OF_FUEL` | 0.05 s |
| `nat_gcd` of numbers of 30 and 20 digits | default | `OUT_OF_FUEL` | 0.06 s |

- **What 0.05 s is:** the time to check `Foundations.Naturals` itself. An equation `0 = 0` over it takes the same.
- **Repeated squaring** (`sq (k + 1) = sq k * sq k`) doubles the length of a number at each step. The size of a number counts against the budget, so it stops with `OUT_OF_FUEL` after 4.5 s at the default fuel.
- **Not covered:** comparisons ([#595](https://github.com/d2b4/feijoa/issues/595)). `IsPrime 499` by its decision takes 11 s before and after. Reading a numeral of 200,000 digits takes 4.9 s, four times as long for each doubling of its length.
- **Run time:** measured once each on a 4-core cloud worker.
- **Replay:** `tests/boundaries.sh`, block `[#594]`.
