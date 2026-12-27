# 2026-12-25 — Audit of the Quality Goals

- **Question:** which qualities does Feijoa try to guarantee, and how consistently has it kept them? The owner asked for this, naming runtime performance and checker efficiency as examples. [Quality goals](../design/quality-goals.md) holds the lasting conclusions. This entry holds the evidence.
- **Finding:** correctness is proved or gated nearly everywhere, and its known gaps are tracked. Checker efficiency is guarded only on workloads that were once slow. The speed of extracted programs has no target and no gate.
- **Setting:** `main` at `e1bfae0`, a 4-core cloud container (Intel Xeon at 2.10 GHz), Lean 4.36.0, `feijoa` linked from the published saved build. Times are wall-clock. Unless a line says otherwise, each is one run. Allocation counts come from `--json --stats` and repeat exactly.
- **Changed:** documentation only.

## Whole library

| Check of `lib/Lib.fj` (85 modules, 1,801 declarations, no assumptions) | Time | Allocations |
| --- | ---: | ---: |
| V2 | 61.2, 62.5, 63.6 s | 1,744,441,103 |
| Emitted V1 of the same library, `--v1-strict` | 14.3, 14.6 s | 181,132,945 |

- V2 therefore costs about 4.3 times the time and 9.6 times the allocations of V1. Risk R10 in `PLAN.md` said 1.1–1.6 times and rated the risk resolved. That was true of a 13-module library.
- Five modules make about 47 % of the allocations: `CutsBoxDecide` 11.3 %, `CutsAdd` 10.2 %, `CutsMultLaws` 10.1 %, `QIntervals` 7.8 % and `CutsMinMax` 7.0 %.
- The 47 modules that mention `ring` or `linarith` make 79 %. This is an association: those modules also hold the largest proofs.
- The library gate passed, with 85.2 s of checking against its budget of 600 s.

## Growth with input size

Generated files were checked at increasing sizes. The exponent `p` between two sizes is the one for which allocations grow as `n^p`.

**Steep, with no ladder:**

| Workload | Sizes | Allocations | Exponent | Time at the largest |
| --- | --- | --- | --- | ---: |
| Structure with `n` fields | 10, 20, 40, 80, 160 | 65 k, 263 k, 1.66 M, 14.8 M, 167 M | 2.0 rising to 3.5 | 3.8 s |
| `ring`, reversing a sum of `n` rational variables (above imports) | 4, 8, 12, 16, 24 | 1.6 M, 17.2 M, 69.7 M, 194 M, 856 M | about 3.5 | 38.4 s |
| `ring`, power `(x+y)^n` | | | 3.6–4.0 | |
| `ring`, product of `n` two-term sums | | | 5–7, rising | |
| `linarith`, chain of `n` hypotheses | up to 24 | | 1.8–2.2 | 5.6 s |

- The product case expands to `2^n` terms, so any normalizer that expands must grow this way.
- For wide structures the emitted V1 costs 10.1 M allocations and 0.24 s at 160 fields, so most of the cost is in the V2 stage. The widest structure in `lib/` has 9 fields.
- **About linear to quadratic:** number of declarations (4,000 in 0.33 s), parameters, implicit arguments, nested matches and pairs, universe levels, `extends` chains, sections, composition chains, transport, recursors, `rewrite`, `intro`, and `linarith` with unused hypotheses.
- Chains of the `trans` tactic had exponents of 1.9–2.4. Nested path dimensions reached 3.3 but took 0.01 s at 24.
- **No result** on growth with the number of declared instances: the probe's instances were ambiguous, so its files were rejected.

## Extracted programs

Library functions compiled as `tests/extraction.sh` does it, without an optimization flag, and with `leanc -O3`:

| Program and input | No flag | `-O3` |
| --- | ---: | ---: |
| `add 1000000 1` | 82 ms | 9 ms |
| `add 100000000 1` | 8,028 ms | 509 ms |
| `mul 4000 4000` | 1,290 ms | 85 ms |
| `pow 4 11` | 490 ms | 32 ms |
| Reverse and append lists of 200,000 elements | 817 ms | 120 ms |
| Integer product, 2000 by 2000 | 297 ms | 22 ms |
| Rational comparison at 800 | 228 ms | 38 ms |

- Arithmetic time follows the value of the number, because addition is a loop of successors.
- The list folds are linear and did not exhaust the stack at 200,000 elements.
- `scripts/bench.sh` (`RUNS=3`) passed. It measured `negByUA` at 0.95 times the cost of a direct `notBool`, so that transport adds no measurable cost.

## Server and cache

| File | First open | Edit at the end | Edit at the top | Peak memory |
| --- | ---: | ---: | ---: | ---: |
| `Rationals` | 0.7 s | 30 ms | 87 ms | 32 MB |
| `CutsBoxDecide` | 20.7 s | 82 ms | 7.3 s | 122 MB |
| `CutsModel` | 57.6 s | 103 ms | 153 ms | 167 MB |

- Each edit at the end rechecked one declaration. `scripts/bench.sh` measured 7.7 and 6.5 ms on its two small files.
- On `CutsModel`, a plain check took 57.4 s. With `--cache-dir` it took 61.1 s cold and 71.4 s warm. With `--trust-cache`, which skips checking, it took 10.0 s. A warm `--cache-dir` run is no faster because it has rechecked the sources since 2026-12-04.

## Other goals

- **Compiled-code audit:** `lake exe feijoa-audit` found 0 violations in 43,027 constants. `--cbv-probe` found only its two pinned cases.
- **Error codes:** 37 of the 114 codes in `Feijoa/CLI` and `Main.lean` never appear by name in the tests or scripts. For 22 of these, a test names the error constructor behind the code. The other 15 have neither: `COF_MISMATCH`, `EMIT_V1_FAILED`, `ENTRY_NOT_DEF`, `EXPECTED_FAT_ARROW`, `EXPECTED_NAT_LIT`, `EXTRACT_EXPECTED_LIST`, `EXTRACT_EXPECTED_SIGMA`, `EXTRACT_IR_TYPE_MISMATCH`, `INVALID_ENTRY`, `NOT_EMPTY`, `NOT_NAT`, `TRAILING_TOKENS`, `UNEXPECTED_DASH`, `V2_MODULE_COUNT_MISMATCH` and `V2_MODULE_HEADER_MISMATCH`. The search was textual, so 15 is a lower bound.
- **Module size:** 36 of 213 files in `Feijoa/`, not counting the audit, exceed 1,800 lines. The largest is `Frontend/V2/Elab.lean`, with 3,782.
- **Merges:** `verify.yml` has 72 runs, 71 of them green. Up to 60 recent merged pull requests were compared with those runs. All had a green run on their last commit except #361 and #345, whose last commits changed only documentation. The ruleset for `main` requires a pull request and linear history, but no status check.

## Limits

- The full `verify.sh` was not run here. The audit relies on its green runs on GitHub for the test suites.
- One machine, mostly single runs. Small differences in time mean nothing; the exponents rest on allocation counts.
- Allocation counts miss work that does not allocate. The slowdown of #412 was of that kind.

## Documents corrected

`PLAN.md` R10 (overhead and cache claims), `AGENTS.md` and `docs/guide.md` (times that hold only for small files), and `docs/testing.md` (server requests that ADR-26 removed, and the missing optimization flag).

## Replay

```sh
lake build feijoa:exe && F=.lake/build/bin/feijoa
$F check --json --stats --root lib lib/Lib.fj
$F check --emit-v1-dir /tmp/v1 --root lib lib/Lib.fj
$F check --v1-strict --json --stats --root /tmp/v1 /tmp/v1/Lib.fj
RUNS=3 bash scripts/bench.sh
python3 scripts/verify_lib.py
lake exe feijoa-audit
```

The two steepest probes, at `n = 3`; each larger size adds fields or variables in the same pattern. Each file starts with a `module` line and is checked with `--fuel 65536`:

```text
structure S (A : U 0) (f : A -> A) : U 0 where
  a0 : Pi (x : A) -> f x = f x;
  a1 : Pi (x : A) -> f x = f x;
  a2 : Pi (x : A) -> f x = f x
end
def use {A : U 0} {f : A -> A} (s : S A f) (x : A) : f x = f x := s.a2 x
```

```text
theorem t (x0 : Q) (x1 : Q) (x2 : Q) :
  plus_Q (plus_Q x0 x1) x2 = plus_Q (plus_Q x2 x1) x0 := by { ring iscommutativering_Q }
```

The second imports `Foundations.Prelude`, `Hierarchy.RingTactic`, `Hierarchy.LinarithTactic`, the `Hierarchy` modules from `Operations` to `OrderedField`, and `Numbers.Rationals` with its `Ring`, `Field`, `Order` and `OrderedField` modules. Its import cost of 29.3 M allocations is subtracted in the table.
