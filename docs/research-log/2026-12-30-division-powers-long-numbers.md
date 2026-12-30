# 2026-12-30 — Division, Powers and Long Numbers in Extracted Programs (#586)

- **Question:** which programs extracted from `lib/` are still far slower than an ordinary program for the same task, after [#568](2026-12-29-folds-over-nat.md)?
- **Method:** `feijoa extract` on all 999 `def`s and instances of `lib/`, 6 s each. 106 extract, and reading their output shows which recursions over `Nat` are left. Programs that use the polymorphic list functions at `Nat` were added by hand. Each was compiled with `leanc -O3` and run at growing sizes.
- **Left over `Nat`:** the division `nat_div_mod` and everything that runs it, `nat_pow`, `ringtac_cmul`, and recursions that an ordinary program would have too: sums, factorials and lists of numbers. `ringtac_cmul` serves only the proofs of the `ring` tactic, and was left as it is.
- **Also found:** programs read and printed numbers one digit at a time. That was most of the time of `2 ^ 100000`, and it hid the time of everything else that has a long result.
- **Change:** `IRExpr.optNat` recognizes the steps of `nat_pow` and `nat_div_mod` ([folds over `Nat`](../design/extraction.md#folds-over-nat-568)), and `Runtime.lean` splits and joins long numbers by halves ([design](../design/extraction.md#reading-and-printing-long-numbers-586)). `Digits.fj` computes `10^n - 1` as a power, where it multiplied n times for each test of a digit.
- **Proofs:** `#print axioms` gives `[propext, Quot.sound]` for `IRExpr.eval_optNat`, `encodeNatChars_eq`, `decodeNatBlocks_eq` and `decodeArgsChars_encodeArgsChars`. The statements of the extraction and round-trip theorems are unchanged.

| Program | Input | Before | After |
| --- | --- | --- | --- |
| divisibility, by `nat_mod` | 7 and 10⁹ | 1.4 s | 0.01 s |
| the same | 7 and 10²⁰ | stopped after 20 s | 0.01 s |
| `nat_gcd` | 1000000007 and 998244353 | 2.9 s | 0.01 s |
| `factorial`, then `nat_mod` by 1000007 | 1,000 | stopped after 20 s | 0.01 s |
| `nat_pow` | 3 and 100,000 | 0.9 s | 0.01 s |
| `nat_pow` | 3 and 1,000,000 | stopped after 20 s | 0.09 s |
| `factorial` | 50,000 | 13.5 s | 0.4 s |
| `list_filter` for even numbers | 0 to 99,999 | 6.0 s | 0.02 s |
| read and print | one number of 211,275 digits | 15.3 s | 0.06 s |
| read and print | a million numbers below 10⁶ | 0.63 s | 0.67 s |
| read and print | 100,000 numbers below 10⁴⁰ | 1.9 s | 0.6 s |
| digits of √2 | 1,000 decimals | 1.2 s | 0.03 s |
| digits of √2 | 10,000 decimals | not run | 3.1 s |

- **Compared with Python:** `3 ** 1000000` takes 0.05 s there. The factorial of 50,000 by a loop takes 0.5 s, without printing. Digits of √2 found one at a time, by comparing squares as the extracted program does, take 0.03 s for 1,000 and 0.56 s for 3,000, where the extracted program takes 0.21 s.
- **What stays:** a parity computed by `negb` takes 0.3 s for 10⁸, a step for each unit. Lists take about 120 bytes for each element while they are built and reversed.
- **Not covered:** the checker. It checks `nat_div 100000 7 = 14285` in 31 s, and only with `--fuel` raised, because the kernel runs the same recursion one step at a time.
- **Run time:** measured once each on a 4-core cloud worker, "before" on `main` at `1322fb8`.
- **Replay:** the entries of [BigNumbers.fj](../../examples/surface/BigNumbers.fj), compiled as [testing.md §3](../testing.md#3-standalone-compilation--native-verification-recipe) says. `tests/extraction.sh` runs them.
