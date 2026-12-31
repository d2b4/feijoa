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
- **Repeated squaring** (`sq (k + 1) = sq k * sq k`) doubles the length of a number at each step. The size of a number counts against the budget, so it stops with `OUT_OF_FUEL` after 0.07 s at the default fuel.
- **Not covered:** comparisons ([#595](https://github.com/d2b4/feijoa/issues/595)). `IsPrime 499` by its decision takes 11 s before and after. Reading a numeral of 200,000 digits takes 4.9 s, four times as long for each doubling of its length ([#629](https://github.com/d2b4/feijoa/issues/629)).
- **A first version refused correct input.** It computed the arguments of `sub` and `nat_div_mod` with the evaluator, also those that the definitions skip. The review found `sub (lazy 2000000) 3 = 0`, which `main` accepts and that version stopped with `OUT_OF_FUEL`. Closed forms are now used only for arguments that are arithmetic, and `evalNatLit_closed`, `convTm_closed` and `convTy_closed` prove that no answer is lost. The price is that `nat_mod (fact 6) 7` is unrolled again, as on `main` ([#635](https://github.com/d2b4/feijoa/issues/635)). The lesson: a change of evaluation order needs a proof against the old order, and tests with an argument that the old order skips.
- **A second version was slow where it computed too much.** It computed the arguments of `nat_div_mod` also where the definition drops them, if they were arithmetic. The second review found `fst (nat_div_mod 0 (nat_pow 3 50000000) q 0)`: 0.3 s instead of 0.04 s, and 12.3 s for a recursion of 40 such steps. `litArith` now asks for an argument only where the definition uses it. All 73 files of that review take under 0.12 s now, except two that run out of fuel after 0.3 s and 0.7 s, as on `main`. The review also saw 6 GB of memory before an `OUT_OF_FUEL`, with a divisor of 95 million binary digits. Results are now limited to about 4 million digits, and the same equation stops after 0.04 s with 20 MB. The lesson: "computed at once" is not free, so ask of each argument whether the old way needed it, and how large a result may get.
- **Run time:** measured once each on a 4-core cloud worker.
- **Replay:** `tests/boundaries.sh`, block `[#594]`.
