# 2026-12-17 — Three-Point Allocation Ladders and `extract --stats` (#365)

- **Change:** the `[#125]` block of `tests/boundaries.sh` now runs each workload at `N`, `2N` and `4N` instead of `N` and `2N`. A case fails if either doubling ratio exceeds `1.25 · 2^p`, or if `log₂ r₂ − log₂ r₁ > 0.5` (a rising exponent). `feijoa extract` gained `--stats` (with `--json` and `--output`), which counts allocations the way `check --stats` does, and two extraction ladders use it. No Lean code outside `Main.lean` changed, and no theorem or audit pin changed.
- **Why three points:** a ratio bound at one `N` passes a workload whose ratio is still climbing. The planted quadratic below, declared linear, has ratio `2.17` from `N = 32` to `64`, under the bound `2.5`, and `2.79` from `64` to `128`, over it.
- **Measured** (allocations, `check --json --stats` or `extract --json --stats`, binary built from `ba14875` plus this change, 2026-12-17):

| Case (`p`) | `N` | `a(N)` | `a(2N)` | `a(4N)` | `r₁` | `r₂` | rise |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| #97 (2) | 16 | 89,962 | 324,386 | 1,400,210 | 3.61 | 4.32 | 0.26 |
| #98 (2) | 16 | 105,311 | 382,671 | 1,626,543 | 3.63 | 4.25 | 0.23 |
| #249 (1) | 20 | 25,013 | 54,773 | 135,893 | 2.19 | 2.48 | 0.18 |
| D17 (0, size is `--fuel`) | 4096 | 119,746 | 119,746 | 119,746 | 1.00 | 1.00 | 0.00 |
| D18 (2) | 15 | 19,473 | 48,318 | 138,408 | 2.48 | 2.86 | 0.21 |
| #301 nested `hcom` (2) | 8 | 6,410 | 18,545 | 70,593 | 2.89 | 3.81 | 0.40 |
| #301 nested `split` / #152 (2) | 16 | 7,946 | 19,146 | 53,834 | 2.41 | 2.81 | 0.22 |
| #258 (1) | 10 | 2,157 | 3,397 | 5,877 | 1.57 | 1.73 | 0.14 |
| `extract`, #18 arity (2) | 16 | 16,058 | 47,242 | 157,226 | 2.94 | 3.33 | 0.18 |
| `extract`, sum of `n` rationals, above `n = 0` (2) | 8 | 1,138,049 | 3,492,357 | 11,849,733 | 3.07 | 3.39 | 0.14 |
| Control: planted quadratic (1) | 32 | 8,017 | 17,425 | 48,532 | 2.17 | **2.79** | 0.36 |
| Control: D10 `blow` (5) | 3 | 2,323 | 4,262 | 133,583 | 1.83 | 31.34 | **4.09** |

- **Reading:** every real case passes both tests at `4N`. #97 and #98 sit at `4.32` and `4.25` against the bound `5`, the cubic tail the [#125 entry](../research-log.md#2026-12-16--issue-125-item-2-allocation-counts-under---stats-and-n-vs-2n-ratios) recorded; a further rise would now fail at the pinned `N`. The rational entry's imports cost `19,446,935` allocations at `n = 0`, which would hide its growth (raw ratios `1.11` and `1.36`), so its ladder subtracts that count. Its growth above the base is about quadratic in the depth of the nested `plus_Q` term; where that cost lies (elaboration, the check, or the extractor) was not measured.
- **The rise threshold is a working hypothesis.** `0.5` sits above the largest rise of a real case (`0.40`, #301 nested `hcom`, whose ratio is still approaching `4`) and far below an exponential's (`4.09`). A case whose lower-order terms fade more slowly could cross it without a regression; if that happens, raise `N` for that case before raising the threshold.
- **Run time:** the block takes about 3 s, up from 0.5 s, on this machine while a build ran beside it; the four rational extractions (about 1.5–2.3 s each) run in parallel.
- **Replay:** `lake build feijoa:exe`, then `FEIJOA_SKIP_BUILD=1 bash tests/boundaries.sh --filter '#125'`; the generators that produced the table are those in that block.
