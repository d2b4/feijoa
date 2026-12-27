# Testing & Fast-Feedback Guide (`docs/testing.md`)

Use this guide to route any change in Feijoa to the **narrowest discriminating check** during iteration, and to the full integration gates before committing to `main`.

## 1. Layer-to-Check Routing Matrix

| Changed layer / task | Fastest discriminating check | Regression fixture to extend | Evidence to inspect |
| --- | --- | --- | --- |
| **`Feijoa/Syntax/` or `Feijoa/Rules/`** | `lake build Feijoa.Rules Feijoa.Kernel FeijoaTests.Core` | `FeijoaTests/Core.lean`, `FeijoaTests/Negative.lean` | Zero dependent syntax casts, stability laws intact, rule sheet (`docs/design/rule-sheet.md`) matches `Judgments.lean` |
| **`Feijoa/Kernel/`** | `lake build Feijoa.Kernel FeijoaTests.Core FeijoaTests.Kan FeijoaTests.F3 FeijoaTests.F4 FeijoaTests.Negative` | `FeijoaTests/{Core,Kan,F3,F4,Negative}.lean` | Derivable case + nearby ill-typed rejection; fuel exhaustion stays distinct (`Outcome.outOfFuel`); `checkSig_sound`/`checkSig_complete` strictly `[propext, Quot.sound]` |
| **`Feijoa/Model/`** | `lake build Feijoa.Model FeijoaAudit` | `FeijoaTests/{Core,Kan,F3,F4}.lean` | Exact theorem statements & `#print axioms` in `Feijoa/Audit.lean` strictly `[propext, Quot.sound]` (zero `Classical.choice`, zero Mathlib) |
| **`Feijoa/Cost/` (`FeijoaCost`: size measure and size proofs, issue #100)** | `lake build FeijoaCost FeijoaAudit` | `Feijoa/Audit.lean` pins `{Ty,Tm}.shiftDT_size_eq`, `{Ty,Tm}.tsubstFast_size_le`, `zonk_ok_zonked`, `finishLetIn_{body,retTy}_zonked`, `finishLetIn_size_le`, and `{scanVarUsage_count_eq_countVar,finishLetIn_zonked_all,finishLetIn_shares_size_eq}` | Statements pinned and strictly `[propext, Quot.sound]`; never imported by `Feijoa.lean` or `Main.lean` (Gate `[5/7]`) |
| **`Feijoa/Frontend/` (`V1`)** | `lake build Feijoa.Frontend FeijoaTests.Frontend.<Shard> FeijoaAudit` (shards: `Basic`, `Multi`, `F2`, `F5b`, `F6`, about `1 s` each; [§6](#6-kernel-checked-tests-and-guard)) | `FeijoaTests/Frontend/{Basic,Multi,F2,F5b,F6}.lean`, `FeijoaTests/Negative.lean` | `checkCharModules_sound` strictly `[propext, Quot.sound]`; `--v1-strict` accepts all `examples/*.fj` and rejects `V2`-only syntax |
| **`Feijoa/Frontend/V2/` (`V2` parser, elab, tactics, validator)** | `lake build feijoa:exe FeijoaTests.V2.<Shard> FeijoaAudit` (shards: `Core`, `Cache`, `Hygiene`, `Features`, `Recent`; or `FeijoaTests.V2` for all 5) then `.lake/build/bin/feijoa check --root lib examples/v2/LoopSpace.fj` | `FeijoaTests/V2/{Core,Cache,Hygiene,Features,Recent}.lean`, `tests/extraction.sh` | `loadV2ModuleGraph_sound` & `checkV2CharModules_sound` strictly `[propext, Quot.sound]`; `checkV2ModMatches_sound` strictly `[propext]`; adversarial bypasses pass `checkSModules` alone yet fail `checkV2ValidatedModules`; `--emit-v1` round-trips under `--v1-strict`; **any new binder form** adds a row to the binder-hygiene table in `docs/design/v2-elaborator.md`, a pair in `FeijoaTests/V2/Hygiene.lean` §46 and a template in `tests/alpha_invariance.py` (iterate with `python3 tests/alpha_invariance.py .lake/build/bin/feijoa --filter <label>`, then run full `python3 tests/alpha_invariance.py .lake/build/bin/feijoa`); **a change to unification, elaboration or tactics** builds `main` as the baseline, runs `python3 -I scripts/compare-builds.py main=<main feijoa> pr=.lake/build/bin/feijoa` (exit `1` when a corpus verdict or emitted `V1` differs) and reports its verdict differences and checking times in the PR |
| **`Feijoa/Extract/` (`Runtime`, `CoreIR`, `Reduce`, `Residualize`, `Codec`, `EmitLean`)** | `lake build Feijoa.Extract FeijoaTests.Extract feijoa:exe FeijoaAudit` then `FEIJOA_SKIP_BUILD=1 bash tests/extraction.sh --filter <label>` (`--list` shows labels) while editing, followed by full `bash tests/extraction.sh` | `FeijoaTests/Extract.lean`, `tests/extraction.sh` | `--verify` passes `lake env lean` (`exported_matches_ir` by `kernel_rfl`; a mutated `exported` fails in the kernel); `PreludeParity` matches `standaloneRuntimePrelude` vs. `CoreIR`/`Codec`; standalone binary compiles with `LEAN_PATH` unset, handles JSON args/stdin/invalid UTF-8 cleanly |
| **`Feijoa/CLI/` (`Diagnostics`, `Json`, `Check`, `Sha256`, `Import`, `Cache`, `Trust`, `Extract`) or `Main.lean`** | `lake build feijoa:exe FeijoaAudit` then `FEIJOA_SKIP_BUILD=1 bash tests/boundaries.sh --filter <label>` / `FEIJOA_SKIP_BUILD=1 bash tests/extraction.sh --filter <label>` (`--list` shows labels) while editing, followed by full `bash tests/boundaries.sh` and `bash tests/extraction.sh` | `FeijoaTests/V2.lean`, `FeijoaTests/Sha256.lean`, `tests/extraction.sh`, `tests/boundaries.sh` | Exit codes (`0`/`1`/`2`/`3`), stdout vs. stderr channel separation, RFC 8259 `--json` validity on success & errors (incl. usage errors and conflicting flags), `--cache-dir` hit/invalidation & `--strict-cache` `CACHE_TAMPERED` rejection, SHA-256 keys and payload hashes recomputed independently with `hashlib`, `feijoa cache gc`, `--trust-cache` (report equal to a verified run apart from the label, fallback on failure, the forged-object gap, and Gate `[5/7]` keeping the flag out of the verdict scripts) |
| **`Feijoa/LSP/` (`Protocol`, `Goals`, `Server`, `IO`, `BeqSound`, `Sound`, `CheckpointElab`, `Complete`, `DeclSpan`, `CompleteWarm`)** | `lake build Feijoa.LSP FeijoaTests.LSP feijoa:exe FeijoaAudit` then `FEIJOA_SKIP_BUILD=1 bash tests/boundaries.sh --filter <label>` (`--list` shows labels) while editing | `FeijoaTests/LSP.lean`, `tests/extraction.sh`, `tests/boundaries.sh` | Total zero-`partial` build, DAG isolation (`CLI`/`Frontend` cannot import `LSP`), JSON-RPC 2.0 / LSP 3.17 framing & error codes (`-32700`, `-32601`, `-32002`, `-32600`), incremental prefix parity & `feijoa/stats` reuse counts, last-known-good preservation, and `feijoa/goals`; the text-editor requests removed by ADR-26 answer method-not-found |
| **`tools/` (`feijoa_lsp_client.py`, `feijoa-lsp-ctl.py`, `feijoa-mcp.py`)** | `python3 tools/feijoa-lsp-ctl.py check examples/v2/LoopSpace.fj` then `bash tests/boundaries.sh` and `bash tests/extraction.sh` | `tests/extraction.sh`, `tests/boundaries.sh` (verdict parity with batch check, socket-directory ownership) | Persistent warm daemon reuse (`reusedDecls >= 50`), live disk sync on edited imports, speculative `try` isolation, clean `stop` socket cleanup, MCP `initialize`/`tools/list`/`tools/call` + error handling |
| **`lib/` (library port, Phase 12)** | `python3 scripts/verify_lib.py` (`bash scripts/verify-lib.sh`) | `lib/LEDGER.md` row + `lib/statements/<relpath>` (`--update-statements`); `python3 scripts/verify_lib.py --self-test` when the gate itself changes | Provenance header, one reviewed ledger row per module, `assumptions: []`, `--emit-v1` rechecked under `--v1-strict` with the same declarations, kernel-checked `V1` statement snapshots under `lib/statements/` (catching semantic statement drift in `--v1-strict`), `Lib.fj` imports every module that is not deferred, per-module lines and ms/decl; `--include-deferred` also checks the deferred ones; while a change is reviewed, a commit to `lib/` touches no file under `Feijoa/` or `Main.lean`, and a pull request may be squashed when it lands ([lib/README.md](../lib/README.md#commits)) |
| **`Feijoa/Audit.lean`, `tools/EnvAudit.lean`, `scripts/verify.sh`, or `docs/*.md`** | `lake build feijoa-audit && lake exe feijoa-audit` (when `EnvAudit.lean` changes), `bash scripts/test-verify-gates.sh`, then `lake env lean Feijoa/Audit.lean` | `scripts/test-verify-gates.sh` | Positive baseline passes AND planted negative controls (dropped theorem, dropped pin, `Classical.choice`, `sorryAx`, `implemented_by`/`extern`/`csimp`/`opaque`, cost/WF ratchets, `lakefile.toml` target coverage, DAG violations, dead Markdown links/broken anchors, Python and shell syntax errors) all fail for their stated reasons |
| **Performance / refactor / milestone closeout** | `bash scripts/bench.sh` (or `FEIJOA_BIN_OVERRIDE=/path/to/feijoa bash scripts/bench.sh` against a saved baseline binary) + `bash scripts/verify.sh` | a new `docs/research-log/YYYY-MM-DD-<slug>.md` entry (dated measurement) | All 7 gates of `scripts/verify.sh` green, `0` warnings, `git status --short` clean of scratch files |

## 2. CLI Exit Codes & Output Channels

- **Warnings** (for example `CACHE_WRITE_FAILED`) go to stderr and never change the exit status.
- **Where the status comes from:** each error diagnostic carries a `DiagKind` (rejected, usage, I/O, resource), set where it is built. `feijoa check` ends every run with a `CheckOutcome` and exits with `CheckOutcome.exitCode` (`Feijoa/CLI/Diagnostics.lean`, issue #204), also on a timeout, an exception the run did not handle, or output that could not be flushed; the last two are host I/O errors and exit `2`. The pinned theorems `CheckOutcome.exitCode_eq_{zero,one,two,three}_iff` fix which outcome gets which code, and `CheckOutcome.ofDiag_exitCode` says a run ending on an error diagnostic exits as every other command reports it. Which diagnostic a failure produces is set where the diagnostic is built and is tested, not proved. `feijoa extract` keeps its own policy: an exception it did not handle exits `1`.
- **`0` (success):**
  - `feijoa check`: human summary or JSON report on stdout.
  - `feijoa check --emit-v1`: canonical `V1` `.fj` source for the root module on stdout (incompatible with `--json` and `--goals`).
  - `feijoa extract`: emitted `.lean` source on stdout (without `--output`), or human/JSON metadata on stdout (with `--output <path>`).
  - `feijoa extract --run <json-args|->`: the entry's encoded result on stdout, as the native program prints it ([compatibility.md §4.10](design/compatibility.md#410-feijoa-extract---run-json-args--issue-216)); an argument that does not decode exits `1` (`INVALID_RUN_INPUT`).
- **`1` (object-level or goal failure):** lex, parse, import (`MISSING_MODULE`, `AMBIGUOUS_MODULE` when two `--root` directories offer one module, cycles), resolution, elaboration, validation (`V2_STMT_MISMATCH`, `V2_BODY_MISMATCH`, and `UNSOLVED_HOLE` for a named hole, #155), kernel, open holes/goals (`--goals` prints goals to stdout with `status: "goals"` and exits `1`), or extraction rejection (`ENTRY_HAS_ASSUMPTIONS`, `LIVE_CUBICAL_OP`, etc.). Diagnostics write to stderr.
- **`2` (CLI usage or OS I/O error):** unknown command/option, conflicting flags (`--emit-v1` + `--json`, `--emit-v1` + `--goals`, `--v1-strict` + `--goals`), missing required arguments, unreadable root/imported/output file, or `--emit-v1` text that does not parse back to the checked module (`USAGE_ERROR` / `IO_ERROR` / `EMIT_V1_FAILED` on stderr; formatted as JSON whenever `--json` is present).
- **`3` (resource budget exhaustion):** kernel `--fuel` exhaustion (`OUT_OF_FUEL`), import-loader `--max-imports` exhaustion (`IMPORT_LIMIT_EXCEEDED`), or wall-clock `--timeout-ms` expiry (`TIMEOUT`). Never silently truncated or conflated with exit `1`.

## 3. Standalone Compilation & Native Verification Recipe

`lake lean` checks a `--verify` certificate after building the modules it imports. `lake env lean` assumes those modules are already built, and a CLI-only build (`lake exe feijoa`) leaves some of them missing. To check a certificate you have already extracted, run `lake lean` on its path. A certificate whose printed function differs from its IR fails at `exported_matches_ir`.

The native steps leave the checkout, where a bare `lean` resolves to Elan's default toolchain, which may be unset or a different version. The recipe therefore records the pinned toolchain first, as `tests/extraction.sh` does. Always run `lean -c` from inside the directory containing the emitted `.lean` file (Lean derives the module name from the relative file path, so passing an absolute path outside the current directory fails):

```sh
toolchain=$(lean --print-prefix)   # the toolchain pinned by lean-toolchain
scratch=$(mktemp -d)
lake exe feijoa extract --root lib --verify examples/v2/NatList.fj --entry V2.NatList.certAppend --output "$scratch/VerifyCertAppend.lean"
lake lean "$scratch/VerifyCertAppend.lean"

lake exe feijoa extract --root lib examples/v2/LoopSpace.fj --entry V2.LoopSpace.windDecodePos3 --output "$scratch/WindPos3.lean"
(cd "$scratch" && unset LEAN_PATH LEAN_SRC_PATH && "$toolchain/bin/lean" -c WindPos3.c WindPos3.lean && "$toolchain/bin/leanc" -o wind_pos3 WindPos3.c && ./wind_pos3 '[]')
rm -rf "$scratch"
```

`leanc` does not optimize by default. For a program that runs for a noticeable time, add `-O3`: it made the longer programs of the [2026-12-25 audit](research-log/2026-12-25-quality-audit.md) 6 to 16 times faster.

## 4. Full Integration Gate & Benchmarks

Before committing to `main`, run the full 7-gate suite from the repository root:

```sh
bash scripts/verify.sh             # all 7 gates (incl. scripts/test-verify-gates.sh, tests/extraction.sh and tests/boundaries.sh)
bash scripts/bench.sh              # reproducible V1/V2 CLI check, native C, and hot-loop univalence timings
```

### Allocation ladders (issue #365)

`feijoa check --json --stats` and `feijoa extract --json --stats --output <path.lean>` report `allocations`, a count of the runtime's small-object allocations that repeats exactly for one binary on the same input (the field contract is in [compatibility.md §4.9](design/compatibility.md#49-feijoa-check---json---stats-issue-125)). With most tick theorems retired, the `[#125]` block of `tests/boundaries.sh` is the main guard against complexity regressions in the checker and the extractor. It runs each workload at `N`, `2N` and `4N` and fails, with the case's name and counts, when:

- either doubling ratio exceeds `1.25 · 2^p`, where `p` is the case's stated exponent; or
- the exponent rises: `log₂(a(4N)/a(2N)) − log₂(a(2N)/a(N)) > 0.5`. A polynomial's ratio climbs towards `2^degree` from below as lower-order terms fade, by at most `0.40` on the current cases (#301h). A `2^n` term doubles the log₂ of its ratio at every doubling.

The cases are the check workloads of #97, #98, #152, #249, #258, #301, D17, D18 and #409, and two extraction workloads: #18's type family of arity `n` and an entry that compares a sum of `n` rationals. Checking the arity file is about 98% of its extraction count, so that ladder counts `extract` minus `check` on the same file; a planted quadratic extractor cost on top of it must fail. The rational entry's imports cost about 19.5 million allocations at any `n`, so its ladder counts the allocations above `n = 0`. Three negative controls make sure the rule fails for its stated reason: D10's `blow n` must grow more than fiftyfold from `n = 8` to `16`; a planted quadratic declared linear (`p = 1`) passes the old `N`-vs-`2N` check at `N = 32` and must fail on its `2N`-to-`4N` ratio; and `blow` at `n = 3, 6, 12` declared with `p = 5` stays under that bound and must fail for its rising exponent. #409's workload, one declaration with `n` instance slots, grows linearly before and after its fix, so besides its ladder it has a ceiling on the allocations a slot costs, which the search before the fix exceeds about threefold ([research log](research-log/2026-12-20-instance-search-profile.md)).

To add a case, write a generator `n -> (source, flags, exit code)` beside the others, measure it at `N`, `2N` and `4N`, and pick `p` so that both ratios sit under `1.25 · 2^p` with room left. Choose `N` large enough that a fixed cost such as library imports does not hide the growth, or subtract the count at size `0` as the rational case does. Run the block alone while editing:

```sh
FEIJOA_SKIP_BUILD=1 bash tests/boundaries.sh --filter '#125'
FEIJOA_SKIP_BUILD=1 bash tests/extraction.sh --filter 'extract --stats'   # the extract --stats schema test
```

On 2026-12-17 the block took about 3 s, up from 0.5 s with two points per case. Most of the difference is the four rational extractions, which run in parallel. Measurements: [research log](research-log/2026-12-17-allocation-ladders.md).

### On GitHub Actions

[`verify.yml`](../.github/workflows/verify.yml) runs the same `verify.sh` on a GitHub machine, then the library gate `scripts/verify-lib.sh`, which `verify.sh` runs only as `--self-test`. It starts only when asked, because each run spends the account's Actions minutes:

```sh
gh workflow run verify.yml --ref <branch>
```

It starts from the build that [`save-build.yml`](../.github/workflows/save-build.yml) keeps for `main`, so it rebuilds only what the branch changes. `save-build.yml` runs after a merge that changes Lean or build files, the build setup or itself, and only builds. A branch can read `main`'s saved build but not write it. Saved builds are trusted as a local `.lake` is: Lake rebuilds whatever differs in content, and `scripts/prune-build.py` drops the outputs of deleted modules.

**Handing the verified build over (issue #333).** Without it, each merge compiled the same tree twice, once in `verify.yml` and again in `save-build.yml`. Once both gates pass, `verify.yml` packs its whole `.lake`, linked programs included, as the artifact `lake-verified`, kept for one day, but only when `save-build.yml` can use it: the commit is up to date with `main` and changes a path that `save-build.yml` watches (or the comparison with `main` fails). In the 17 merges from `dadb7f4` to `6440cf7`, 4 changed no such path and would otherwise each have left 553 MB unused for a day. `save-build.yml` starts from it only when it finds a successful `verify.yml` run started by hand whose commit has `main`'s exact tree, on a branch that owns no `lake-*` cache, the condition that `feijoa-runner`, the owner's local supervisor outside this repository, also enforces. It still runs every build, so Lake rebuilds anything missing or out of date. Otherwise it starts from `main`'s newest saved build, as before. A failure to pack or upload does not fail `verify.yml`; the merge then builds as before.

A second job of `save-build.yml` publishes the same build in the prerelease `saved-build`, where a cloud worker downloads it instead of building for about 25 minutes, then deletes the `lake-verified` artifact, so that each artifact is stored for minutes rather than its full day. A worker's `verify.sh` pass that began from that file does not count as the check before a merge, because any session that acts as the owner's account could replace the file.

**Weekly check from scratch.** Every run above starts from an earlier build, so an output that Lake keeps reusing although it is wrong would go unseen. [`verify-cold.yml`](../.github/workflows/verify-cold.yml) runs `verify.sh` and `verify-lib.sh` on `main` every Monday without restoring any saved build, in about 41 minutes; `gh workflow run verify-cold.yml` starts it by hand.

**Weekly Bazel build.** [`bazel.yml`](../.github/workflows/bazel.yml) runs `bazel test //...` ([bazel/README.md](../bazel/README.md)) on `main` every Monday from scratch, so that a change made only for Lake does not leave the Bazel build broken unseen. No merge waits for it.

**Trial: `verify.sh` on a Bazel build.** [`verify-bazel.yml`](../.github/workflows/verify-bazel.yml) runs [`scripts/verify-bazel.sh`](../scripts/verify-bazel.sh) and the library gate on `main` after a merge, then compares the compiled files with Lake's. It stops after about 10 runs. No merge waits for it: a failure there means that the two builds disagree, so look into it before the move to Bazel goes on.

**Write access, owner's decision (2026-12-16).** That job has `contents: write`, the only job here that does, and `actions: write`, only to delete the artifact (issue #333). The owner approved it because the workflow runs only for `main`, the `Protect main` ruleset has no exceptions, and the job checks nothing out and runs nothing from the repository or the build. Keep it so: work that needs the repository's code belongs in the `save` job. Reconsider if its minutes or storage become a problem, or if cloud workers stop acting as the owner's account. It should add about 1.5 minutes after each saved build: on 2026-12-17 on 2 cores, reading the build back took 20 s and `xz -1` took 53 s for a 375 MB file. `zstd -3` took 5 s for 468 MB, if those minutes matter later.

Measured on 2026-12-16 at `e7034b4` (2 cores, 7.6 GB, GitHub's job times): 41 min from scratch, and 4 min 42 s from a saved build with nothing to rebuild. A change to a low-level module rebuilds much of the tree and falls in between.

## 5. Test design lessons from the 2026-11-26 review

The review found eight defects in code that passed all seven gates, 635 Lean-checked assertions and a 2,100-line CLI suite. Each one traces to a kind of test the suite did not have. The table records the gap and the test that now covers it, so that the next feature starts from the property and not only from examples.

| What was missed (defect) | Why the existing tests passed | Property now tested | Where |
| --- | --- | --- | --- |
| An author's variable captured by a generated binder or under a later binder (`D4`, `D5`) | The validator had 36 adversarial tests, each written for one rule by the author of that rule's guard. A rule without a guard had no test, and nothing tested the pipeline's behaviour as a whole. | **Renaming invariance:** renaming a bound variable consistently never changes a verdict. Each template has a witness theorem pinning the as-written meaning and a twin with a false witness; candidate names include every generated-name pattern at several depths and the names of other binders in scope. `NAME_CAPTURE` is required on declared intentional inner-binder collisions (`expected_capture`) and rejected everywhere else (#156); an accepted false witness is never allowed. | `tests/alpha_invariance.py` (run on the pre-fix binary it reports both defects, including capture of a global) |
| Same | Same | **One-sided binders are enumerated.** Every form in which only one side of the validator has a binder is listed with its guard, and each has a kernel-valid adversarial pair. | Table in `docs/design/v2-elaborator.md`; `FeijoaTests/V2.lean` §46 |
| A quote character literal blinded the escape-hatch scan; `+native` was not banned (`D6`) | The self-test planted each banned keyword in a clean one-line file, so the scanner's lexer was never exercised, and each control asserted only a non-zero exit. | **A control fails for its stated reason,** and the scanner is tested on lexical forms (character literals, primes in identifiers, comments). A second net matches attribute syntax in raw text, independent of the lexer. | `scripts/test-verify-gates.sh` (`expect_fail(result, reason, …)`) |
| The audit pinned a sibling of the function the CLI runs (`D6`) | The audit was keyed to a hand-kept list of theorems, with no link to what `Main.lean` calls. | **Every accepting entry point has a pinned theorem about itself.** | Gate `[4/7]` `PRODUCTION_ENTRY_THEOREMS`, with controls for an unmapped call and a removed pin |
| The agent tools said `ok` on a file with an open goal (`D7`) | Tests compared the tool's output with expected output for accepted files and for errors, never with the batch command on the same file. | **Verdict parity:** every entry point that reports acceptance agrees with batch `feijoa check` on accepted, rejected, open-goal and unfinished-tactic files. | `tests/boundaries.sh`; for the LSP server's `analyzeDocument` on a cold document, also `analyzeDocument_checkedOk_complete_cold` (#205, pinned), and when it reuses checkpoints, moved declarations included, `checkDeclsIncremental_warm_complete` (#416, #439, pinned core) |
| Result depended on the working directory; an unwritable cache failed a valid check; a bad frame desynchronized the server (`D8`) | Tests ran from the repository root with writable scratch directories and well-formed frames followed by nothing. | **Independence from the environment:** the same command gives the same verdict from another directory and with an unusable cache; after a bad frame the server says so and stops. | `tests/boundaries.sh` |
| Predictable socket directory accepted without an ownership check (`D9`) | No test supplied a hostile environment. | **Refusal:** a symlinked or foreign directory is rejected; an owned one is tightened to `0700`. | `tests/boundaries.sh` |
| Time not bounded by `--fuel` (`D10`) | Benchmarks measured the shipped examples; no input was chosen to be expensive. | **A budget that bounds time exists and is honoured;** the two expensive workloads are recorded. | `tests/boundaries.sh`; `scripts/bench.sh` |
| Stale counts and unreplayable evidence (`D11`) | Documents were checked for dead links only. | **Stated counts equal computed counts, or are not stated;** each PoC report says whether it can be replayed. | Gates `[4/7]` and `[7/7]` |

Three habits follow for new work:

1. **Write the property before the examples.** Ask what must stay invariant (under renaming, under a different working directory, between two entry points) and test that over generated inputs. Keep the rule-by-rule adversarial tests as well: they localize a failure that a property test only detects.
2. **Check the reason for a rejection, not only the exit status.** A negative test that passes because of an unrelated failure protects nothing.
3. **Tie every audit list to what the product runs.** A list kept by hand drifts; derive it, or add a gate that compares it with the code.

## 6. Kernel-checked tests and `#guard`

A test that proves a checker's result by `rfl` or `by decide` makes the kernel evaluate the checker, which cost about 324 s of every test build from scratch before #54 (measurements in the #54 pull request). Write a new evaluation test as `#guard`, which runs in Lean's interpreter and so trusts the compiler (owner decision on #54, 2026-12-16). The checkers' soundness theorems stay kernel-checked; only the worked examples moved.

Each checking pipeline keeps kernel-checked witnesses, marked `Kernel-checked witness (#54)` in the source; keep at least one accepted and one rejected case per pipeline when editing them:

| Pipeline | Accepts | Rejects |
| --- | --- | --- |
| `V1` front end, `checkCharModules` | three-module import graph, `FeijoaTests/Frontend/Basic.lean` | lexer error, kernel type error, false path boundary, `FeijoaTests/Negative.lean` |
| Kernel, `checkType` / `inferType` | universe code, `FeijoaTests/F3.lean` | `U 0 : U 0`, `FeijoaTests/F3.lean` |
| Kernel, `checkSig` with `checkSig_sound` | `listSig_wf`, with the model corollaries applied to it, `FeijoaTests/F4.lean` | — (rejection is covered by the rows above) |
| Extraction, `extractToIR` | `FeijoaTests/Extract.lean` (untouched by #54, all `rfl`) | live cubical operation, `FeijoaTests/Negative.lean`; non-data export type, `FeijoaTests/F5.lean` |

Comparisons whose types have no `DecidableEq` (codec results, `F0` boundary errors, some extraction errors) cannot be `#guard`ed and stay `rfl`; they are cheap. A `#guard` fails the build when its expression is not `true`.

## 7. Compare statements with an earlier version

This lists what a branch changes in the statements of the library and the examples: declarations removed, statements and definitions changed, and the theorems and definitions whose own statement is the same but rests on something that changed. [Reviewing changed statements](design/statement-changes.md) says why that matters and [AGENTS.md](../AGENTS.md#changed-statements) when to run it. From the repository root:

```sh
work=$(mktemp -d)
git worktree add --detach "$work/base" "$(git merge-base origin/main HEAD)"
feijoa=.lake/build/bin/feijoa
lake build feijoa && (cd "$work/base" && lake build feijoa)
core() (   # core <checkout> <directory for its core>; fails if a file is not accepted
  cd "$1" || exit 1
  status=0
  for f in lib/Lib.fj $(find lib examples -name '*.fj' -not -path 'lib/statements/*' | sort); do
    [ -e "$2/${f#lib/}" ] || "$feijoa" check --root lib --emit-v1-dir "$2" "$f" > /dev/null || status=1
  done
  exit $status
)
core "$work/base" "$work/core-base" & base=$!
core "$PWD" "$work/core-head"; head=$?
wait $base && [ $head = 0 ] &&
  python3 docs/experiments/statement-changes/compare_core.py "$work/core-base" "$work/core-head"
diff -r "$work/core-base" "$work/core-head"   # the old and new text, proofs included
git worktree remove --force "$work/base" && rm -r "$work"
```

With Bazel, build with `bash scripts/bazel.sh build //:feijoa` in both places, and set `feijoa=.bazel/bin/bin/feijoa`.

If the branch changes nothing that `feijoa` is built from, skip the second build and copy the program into the same place in the base. Printing the core takes about a minute for each version, and both run at once. If a file is not accepted, its error is shown and there is no comparison, so fix it first. The list can name a declaration too many, because the script matches names as text.
