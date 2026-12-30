# 2026-12-29 — Folds over Nat in Extracted Programs (#568)

- **Question:** why does the program for the [digits of √2](2026-12-29-digits-of-sqrt-two.md) run out of memory at the fourth decimal, and can the extractor avoid it?
- **Cause:** `pos_sub`, which compares integers, recurses on one number and returns a function of the other. `natFoldHost` ran that recursion from 0 up, so it built one closure for each unit: 2 · 10⁸ of them, at about 43 bytes each, for the fourth decimal.
- **Change:** the pass `IRExpr.optNat` ([how it works](../design/extraction.md#folds-over-nat-568)). Sums, products and counting two numbers down together become `Nat.add`, `Nat.mul` and `Nat.sub`. Any other fold to functions whose step is a `fun` runs from the top down, with `natFoldFunHost`.
- **Proofs:** `IRExpr.eval_optNat` says that the pass keeps the value of every expression. `#print axioms` gives `[propext, Quot.sound]`. The statements of the extraction theorems are unchanged.
- **Digits of √2:** all are correct, compared with the integer square root of 2 · 10²ⁿ.

| Decimals | Before | After |
| --- | --- | --- |
| 3 | 0.5 s, 135 MB | under 0.01 s, 9 MB |
| 4 | stack overflow after 12 s, 8.9 GB | under 0.01 s, 9 MB |
| 100 | not possible | 0.01 s, 9 MB |
| 1,000 | not possible | 1.2 s, 10 MB |

- **Other library functions:**

| Program | Input | Before | After |
| --- | --- | --- | --- |
| `nat_dec_paths` | 10⁷ and 10⁷ | 0.6 s, 1.0 GB | under 0.01 s, 9 MB |
| `nat_min` | 10⁹ and 3 | killed, over 12 GB | under 0.01 s, 9 MB |
| `nat_min` | 10⁷ and 10⁷ | 0.7 s, 1.0 GB | under 0.01 s, 9 MB |
| `nat_div` | 10⁹ by 3 | killed, over 12 GB | 1.8 s, 9 MB |

- **What got worse:** a recursion that does work after its call, run inside `feijoa`. A review of #569 found it with `nat_min`, whose step `succ (ih b')` is now one of the recognized shapes. A minimum that adds two at each step still shows it, on two equal numbers. "Before" is `main` at `9fb4007`. The program recurses on `a` and `b` together, with `zero` when either is `zero` and `succ (succ (f a' b'))` otherwise.

| Equal inputs | `--run`, before | `--run`, after | Compiled, before | Compiled, after |
| --- | --- | --- | --- | --- |
| 2,000,000 | 644 MB | 893 MB | | |
| 3,000,000 | 957 MB | stack overflow | 314 MB | 103 MB |
| 10,000,000 | stack overflow | not run | 1.0 GB | 322 MB |

- **Also fixed (#562):** Lean refused a program with an `if` on a boolean computed by a case split, because it read the condition as a proposition. The new case splits on `Nat.sub` made that happen in `Surface.Hedberg.certDecEqListNat`. The printer now writes the condition's type, and `ratio_digits` compiles.
- **Each half alone:** running folds from the top, without the arithmetic, prints the fourth decimal in 14 s and 9 MB. The arithmetic alone leaves `nat_div` as it was.
- **`@[specialize]` matters:** without it on `natFoldFunHost`, Lean calls the step through a closure, and `nat_div` on 10⁷ and 10⁷ overflows the stack. With it, Lean compiles the recursion to a loop, also without `-O3`.
- **Run time:** measured once each on a 4-core cloud worker with 15 GB, with programs compiled by `leanc -O3`.
- **Replay:** `feijoa extract --root lib examples/surface/SqrtTwo.fj --entry Surface.SqrtTwo.sqrt2_digits --run '[100]'`, and the entries of [BigNumbers.fj](../../examples/surface/BigNumbers.fj). `tests/extraction.sh` compiles both.
