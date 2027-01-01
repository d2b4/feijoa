# Testing & Fast-Feedback Guide (`docs/testing.md`)

Use this guide to route any change in Feijoa to the **narrowest discriminating check** during iteration, and to the full integration gates before committing to `main`.

## 1. Layer-to-Check Routing Matrix

`bazel` stands for `bash scripts/bazel.sh` here ([bazel/README.md](../bazel/README.md#use)).

| Changed layer / task | Fastest discriminating check | Regression fixture to extend | Evidence to inspect |
| --- | --- | --- | --- |
| **`Feijoa/Syntax/` or `Feijoa/Rules/`** | `bazel build //:Feijoa.Rules //:Feijoa.Kernel //:FeijoaTests.Core` | `FeijoaTests/Core.lean`, `FeijoaTests/Negative.lean` | Zero dependent syntax casts, stability laws intact, rule sheet (`docs/design/rule-sheet.md`) matches `Judgments.lean` |
| **`Feijoa/Kernel/`** | `bazel build //:Feijoa.Kernel //:FeijoaTests.Core //:FeijoaTests.Kan //:FeijoaTests.F3 //:FeijoaTests.F4 //:FeijoaTests.Negative` | `FeijoaTests/{Core,Kan,F3,F4,Negative}.lean` | Derivable case + nearby ill-typed rejection; fuel exhaustion stays distinct (`Outcome.outOfFuel`); `checkSig_sound`/`checkSig_complete` strictly `[propext, Quot.sound]` |
| **`Feijoa/Model/`** | `bazel build //:Feijoa.Model //:FeijoaAudit` | `FeijoaTests/{Core,Kan,F3,F4}.lean` | Exact theorem statements & `#print axioms` in `Feijoa/Audit.lean` strictly `[propext, Quot.sound]` (zero `Classical.choice`, zero Mathlib) |
| **`Feijoa/Cost/` (`FeijoaCost`: size measure and size proofs, issue #100)** | `bazel build //:FeijoaCost //:FeijoaAudit` | `Feijoa/Audit.lean` pins `{Ty,Tm}.shiftDT_size_eq`, `{Ty,Tm}.tsubstFast_size_le`, `zonk_ok_zonked`, `finishLetIn_{body,retTy}_zonked`, `finishLetIn_size_le`, and `{scanVarUsage_count_eq_countVar,finishLetIn_zonked_all,finishLetIn_shares_size_eq,finishLetIn_shares_closed,finishLetIn_open_size_eq}`, and the bounds on steps in `Feijoa/Cost/Steps.lean` and `Feijoa/Cost/Evaluator.lean`. `bazel test //:cost_coverage_test` says whether a new bound takes its function off the list ([how to prove one](design/proof-coverage.md#how-a-cost-is-proved)) | Statements pinned and strictly `[propext, Quot.sound]`; never imported by `Feijoa.lean` or `Main.lean` (Gate `[5/7]`) |
| **`Feijoa/Frontend/` (core language)** | `bazel build //:Feijoa.Frontend //:FeijoaTests.Frontend.<Shard> //:FeijoaAudit` (shards: `Basic`, `Multi`, `Link`, `LinkSeparate`, `LinkMatcher`, `F2`, `F5b`, `F6`, about `1 s` each; [§6](#6-kernel-checked-tests-and-guard)) | `FeijoaTests/Frontend/{Basic,Multi,Link,LinkSeparate,LinkMatcher,F2,F5b,F6}.lean`, `FeijoaTests/Negative.lean` | `checkCoreModules_sound` strictly `[propext, Quot.sound]`; the tests write core modules as text, read by the test-only `FeijoaTests/CoreText.lean` |
| **`Feijoa/Frontend/Surface/` (surface parser, elab, tactics, validator)** | `bazel build //:feijoa //:FeijoaTests.Surface.<Shard> //:FeijoaAudit` (shards: `Core`, `Hints`, `Hygiene`, `Features`, `Recent`; or `FeijoaTests.Surface` for all 5) then `.bazel/bin/bin/feijoa check --root lib examples/surface/LoopSpace.fj` | `FeijoaTests/Surface/{Core,Hints,Hygiene,Features,Recent}.lean`, `tests/extraction.sh` | `loadSurfaceModuleGraph_sound` & `checkSurfaceCharModules_sound` strictly `[propext, Quot.sound]`; `checkSurfaceModMatches_sound` strictly `[propext]`; adversarial bypasses pass `checkCoreModules` alone yet fail `checkSurfaceValidatedModules`; printed core text reads back as the same module for one expression of every form (`FeijoaTests/Surface/Recent.lean` §64); **any new binder form** adds a row to the binder-hygiene table in `docs/design/elaborator.md`, a pair in `FeijoaTests/Surface/Hygiene.lean` §46 and a template in `tests/alpha_invariance.py` (iterate with `python3 tests/alpha_invariance.py .bazel/bin/bin/feijoa --filter <label>`, then run full `python3 tests/alpha_invariance.py .bazel/bin/bin/feijoa`); **a change to unification, elaboration or tactics** builds `main` as the baseline, runs `python3 -I scripts/compare-builds.py main=<main feijoa> pr=.bazel/bin/bin/feijoa` (exit `1` when a corpus verdict or emitted core differs) and reports its verdict differences and checking times in the PR |
| **`Feijoa/Frontend/ObjectFile/` (object files)** | `bazel build //:feijoa //:FeijoaTests.Surface.ObjectFile //:FeijoaTests.Surface.CheckedFile //:FeijoaTests.Surface.Join` then `bash tests/boundaries.sh --filter "Object files"` | `FeijoaTests/Surface/{ObjectFile,CheckedFile,Join}.lean`, `tests/boundaries.sh` | Every constructor reads back; a damaged or out-of-date file is refused; a module is checked over the files of its imports; a join of such checks reports what a full check does, and is refused if they were about different modules; separate elaboration gives the core of a run from source (whole library: `docs/experiments/object-files/compare_library.py`) |
| **`Feijoa/Extract/` (`Runtime`, `CoreIR`, `Reduce`, `Residualize`, `Codec`, `EmitLean`)** | `bazel build //:Feijoa.Extract //:FeijoaTests.Extract //:feijoa //:FeijoaAudit` then `bash tests/extraction.sh --filter <label>` (`--list` shows labels) while editing, followed by full `bash tests/extraction.sh` | `FeijoaTests/Extract.lean`, `tests/extraction.sh` | a `--verify` certificate passes `bazel run //:lean_env -- lean <path>` (`exported_matches_ir` by `kernel_rfl`; a mutated `exported` fails in the kernel); `PreludeParity` matches `standaloneRuntimePrelude` vs. `CoreIR`/`Codec`; standalone binary compiles with `LEAN_PATH` unset, handles JSON args/stdin/invalid UTF-8 cleanly |
| **`Feijoa/CLI/` (`Diagnostics`, `Json`, `Sha256`, `Check`, `ObjectFiles`, `CheckModule`, `Join`, `Import`, `Extract`) or `Main.lean`** | `bazel build //:feijoa //:FeijoaAudit` then `bash tests/boundaries.sh --filter <label>` / `bash tests/extraction.sh --filter <label>` (`--list` shows labels) while editing, followed by full `bash tests/boundaries.sh` and `bash tests/extraction.sh` | `FeijoaTests/Surface.lean`, `FeijoaTests/Surface/ObjectFile.lean`, `FeijoaTests/Sha256.lean`, `tests/extraction.sh`, `tests/boundaries.sh` | Exit codes (`0`/`1`/`2`/`3`), stdout vs. stderr channel separation, RFC 8259 `--json` validity on success & errors (incl. usage errors and conflicting flags) |
| **`Feijoa/LSP/` (`Protocol`, `Goals`, `Server`, `IO`, `ElabMemo`, `Objects`, `ObjectsSound`, `BeqSound`, `ElabMemoSound`, `Sound`, `CheckpointElab`, `Complete`, `DeclSpan`, `CompleteWarm`)** | `bazel build //:Feijoa.LSP //:FeijoaTests.LSP //:feijoa //:FeijoaAudit` then `bash tests/boundaries.sh --filter <label>` (`--list` shows labels) while editing | `FeijoaTests/LSP.lean`, `tests/extraction.sh`, `tests/boundaries.sh` | Total zero-`partial` build, DAG isolation (`CLI`/`Frontend` cannot import `LSP`), JSON-RPC 2.0 / LSP 3.17 framing & error codes (`-32700`, `-32601`, `-32002`, `-32600`), incremental prefix parity & `feijoa/stats` reuse counts, last-known-good preservation, and `feijoa/goals`; the text-editor requests removed by ADR-26 answer method-not-found |
| **`tools/` (`feijoa_lsp_client.py`, `feijoa-lsp-ctl.py`, `feijoa-mcp.py`)** | `python3 tools/feijoa-lsp-ctl.py check examples/surface/LoopSpace.fj` then `bash tests/boundaries.sh` and `bash tests/extraction.sh` | `tests/extraction.sh`, `tests/boundaries.sh` (verdict parity with batch check, socket-directory ownership) | Persistent warm daemon reuse (`reusedDecls >= 50`), live disk sync on edited imports, speculative `try` isolation, clean `stop` socket cleanup, MCP `initialize`/`tools/list`/`tools/call` + error handling |
| **`lib/` (library port, Phase 12)** | `bash scripts/verify-lib.sh` | `lib/LEDGER.md` row; `bash scripts/verify-lib.sh --self-test` when the gate itself changes | Provenance header, one reviewed ledger row per module, `assumptions: []`, the same declarations in the `--emit-core` text as in the check's report, `Lib.fj` imports every module that is not deferred, per-module lines and ms/decl; `--include-deferred` also checks the deferred ones; while a change is reviewed, a commit to `lib/` touches no file under `Feijoa/` or `Main.lean`, and a pull request may be squashed when it lands ([lib/README.md](../lib/README.md#commits)) |
| **`Feijoa/Audit.lean`, `tools/EnvAudit.lean`, `scripts/gates/`, or `docs/*.md`** | the gate's own test ([list](organization.md#verification-gates-scriptsverifysh)), such as `bazel test //:axioms_test` or `//:documents_test`, then `bash scripts/test-verify-gates.sh` when a gate changes. For the axioms: `bazel build --output_groups=log //:Feijoa.Audit`, which writes `.bazel/bin/Feijoa/Audit.log`. `bazel test //:kernel_replay_test` also sends every compiled declaration to Lean's kernel again (#28), in 4 to 5 min and 6.3 GB on a 4-core cloud worker; the weekly run asks for it | `scripts/test-verify-gates.sh` | Positive baseline passes AND planted negative controls (dropped theorem, dropped pin, `Classical.choice`, `sorryAx`, `implemented_by`/`extern`/`csimp`/`opaque`, cost/WF ratchets, a module or program that the audit misses, DAG violations, dead Markdown links/broken anchors, reserved words that the grammar document misses, Python and shell syntax errors) all fail for their stated reasons |
| **Performance / refactor / milestone closeout** | `bash scripts/bench.sh` (or `FEIJOA_BIN_OVERRIDE=/path/to/feijoa bash scripts/bench.sh` against a saved baseline binary) + `bash scripts/verify.sh` | a new `docs/research-log/YYYY-MM-DD-<slug>.md` entry (dated measurement) | All 7 gates of `scripts/verify.sh` green, `0` warnings, `git status --short` clean of scratch files |

## 2. CLI Exit Codes & Output Channels

- **Warnings** (for example `ERASED_ASSUMPTIONS`) go to stderr and never change the exit status.
- **Where the status comes from:** each error diagnostic carries a `DiagKind` (rejected, usage, I/O, resource), set where it is built. `feijoa check` ends every run with a `CheckOutcome` and exits with `CheckOutcome.exitCode` (`Feijoa/CLI/Diagnostics.lean`, issue #204), also on a timeout, an exception the run did not handle, or output that could not be flushed; the last two are host I/O errors and exit `2`. The pinned theorems `CheckOutcome.exitCode_eq_{zero,one,two,three}_iff` fix which outcome gets which code, and `CheckOutcome.ofDiag_exitCode` says a run ending on an error diagnostic exits as every other command reports it. Which diagnostic a failure produces is set where the diagnostic is built and is tested, not proved. `feijoa extract` keeps its own policy: an exception it did not handle exits `1`.
- **`0` (success):**
  - `feijoa check`: human summary or JSON report on stdout.
  - `feijoa check --emit-core`: the root module in the core language, for reading, on stdout (incompatible with `--json` and `--goals`).
  - `feijoa extract`: emitted `.lean` source on stdout (without `--output`), or human/JSON metadata on stdout (with `--output <path>`).
  - `feijoa extract --run <json-args|->`: the entry's encoded result on stdout, as the native program prints it ([compatibility.md §4.10](design/compatibility.md#410-feijoa-extract---run-json-args--issue-216)); an argument that does not decode exits `1` (`INVALID_RUN_INPUT`).
- **`1` (object-level or goal failure):** lex, parse, import (`MISSING_MODULE`, `AMBIGUOUS_MODULE` when two `--root` directories offer one module, cycles), resolution, elaboration, validation (`SURFACE_STMT_MISMATCH`, `SURFACE_BODY_MISMATCH`, and `UNSOLVED_HOLE` for a named hole, #155), kernel, open holes/goals (`--goals` prints goals to stdout with `status: "goals"` and exits `1`), or extraction rejection (`ENTRY_HAS_ASSUMPTIONS`, `LIVE_CUBICAL_OP`, etc.). Diagnostics write to stderr.
- **`2` (CLI usage or OS I/O error):** unknown command/option, conflicting flags (`--emit-core` + `--json`, `--emit-core` + `--goals`), missing required arguments, unreadable root/imported/output file, or a module that `--emit-core` cannot print faithfully (`USAGE_ERROR` / `IO_ERROR` / `EMIT_CORE_FAILED` on stderr; formatted as JSON whenever `--json` is present).
- **`3` (resource budget exhaustion):** kernel `--fuel` exhaustion (`OUT_OF_FUEL`), import-loader `--max-imports` exhaustion (`IMPORT_LIMIT_EXCEEDED`), wall-clock `--timeout-ms` expiry (`TIMEOUT`), or an extraction that gave up (`EXTRACT_GAVE_UP`, [why](design/extraction-search.md#the-design)). Never silently truncated or conflated with exit `1`.

## 3. Standalone Compilation & Native Verification Recipe

`bazel run //:lean_env -- lean <path>` checks a `--verify` certificate, after building every module that it can import. A certificate whose printed function differs from its IR fails at `exported_matches_ir`.

The native steps leave the checkout, where a bare `lean` resolves to Elan's default toolchain, which may be unset or a different version. The recipe therefore records the pinned toolchain first, as `tests/extraction.sh` does. Always run `lean -c` from inside the directory containing the emitted `.lean` file (Lean derives the module name from the relative file path, so passing an absolute path outside the current directory fails):

```sh
bazel() { bash scripts/bazel.sh "$@"; }
bazel build //:feijoa
toolchain=$(bazel run //:lean_env -- lean --print-prefix)   # the toolchain pinned by lean-toolchain
scratch=$(mktemp -d)
.bazel/bin/bin/feijoa extract --root lib --verify examples/surface/NatList.fj --entry Surface.NatList.certAppend --output "$scratch/VerifyCertAppend.lean"
bazel run //:lean_env -- lean "$scratch/VerifyCertAppend.lean"

.bazel/bin/bin/feijoa extract --root lib examples/surface/LoopSpace.fj --entry Surface.LoopSpace.windDecodePos3 --output "$scratch/WindPos3.lean"
(cd "$scratch" && unset LEAN_PATH LEAN_SRC_PATH && "$toolchain/bin/lean" -c WindPos3.c WindPos3.lean && "$toolchain/bin/leanc" -o wind_pos3 WindPos3.c && ./wind_pos3 '[]')
rm -rf "$scratch"
```

`leanc` does not optimize by default. For a program that runs for a noticeable time, add `-O3`: it made the longer programs of the [2026-12-25 audit](research-log/2026-12-25-quality-audit.md) 6 to 16 times faster.

## 4. Full Integration Gate & Benchmarks

Before committing to `main`, run every check from the repository root. Only what your change can affect runs again:

```sh
bash scripts/verify.sh             # every check: git diff --check, cost_list.py, then bazel test //...
bash scripts/bench.sh              # reproducible CLI check, native C, and hot-loop univalence timings
```

### Allocation ladders (issue #365)

`feijoa check --json --stats` and `feijoa extract --json --stats --output <path.lean>` report `allocations`, a count of the runtime's small-object allocations that repeats exactly for one binary on the same input (the field contract is in [compatibility.md §4.9](design/compatibility.md#49-feijoa-check---json---stats-issue-125)). With most tick theorems retired, the `[#125]` block of `tests/boundaries.sh` is the main guard against complexity regressions in the checker and the extractor. It runs each workload at `N`, `2N` and `4N` and fails, with the case's name and counts, when:

- either doubling ratio exceeds `1.25 · 2^p`, where `p` is the case's stated exponent; or
- the exponent rises: `log₂(a(4N)/a(2N)) − log₂(a(2N)/a(N)) > 0.5`. A polynomial's ratio climbs towards `2^degree` from below as lower-order terms fade, by at most `0.40` on the current cases (#301h). A `2^n` term doubles the log₂ of its ratio at every doubling.

The cases are the check workloads of #97, #98, #152, #249, #258, #301, #412, #493, #623, D17, D18 and #409, and three extraction workloads: #18's type family of arity `n`, an entry that compares a sum of `n` rationals, and the winding number of `n` loops (#503). Checking the arity file is about 98% of its extraction count, so that ladder counts `extract` minus `check` on the same file; a planted quadratic extractor cost on top of it must fail. The rational entry's imports cost about 19.5 million allocations at any `n`, so its ladder counts the allocations above `n = 0`. The ladder for the winding number does the same, and so does the one for #623's search in a finite type. Section `[#623]` holds the memory of a loop and of three programs that take a list of 1,000 elements apart below 120 MB, because the evaluator keeps each argument until no step needs it. Three negative controls make sure the rule fails for its stated reason: `blow n`, which calls itself on two different arguments, must grow more than fiftyfold from `n = 8` to `16`; a planted quadratic declared linear (`p = 1`) passes the old `N`-vs-`2N` check at `N = 16` and must fail on its `2N`-to-`4N` ratio; and `blow` at `n = 3, 6, 12` declared with `p = 6` stays under that bound and must fail for its rising exponent. #409's workload, one declaration with `n` instance slots, grows linearly before and after its fix, so besides its ladder it has a ceiling on the allocations a slot costs, which the search before the fix exceeds about threefold ([research log](research-log/2026-12-20-instance-search-profile.md)).

The `[#697]` block beside it guards the lookup of terms that could not be translated. One of its programs has a ceiling on allocations. The programs whose levels each need a second attempt (#703) are measured in allocations at four depths, which may grow at most with the square of the depth. The other three compare the processor time of `feijoa extract` with that of `feijoa check` on the same file, because visiting a term again allocates nothing. Those times vary from run to run, so the limits are 2 to 5 times what the programs take.

To add a case, write a generator `n -> (source, flags, exit code)` beside the others, measure it at `N`, `2N` and `4N`, and pick `p` so that both ratios sit under `1.25 · 2^p` with room left. Choose `N` large enough that a fixed cost such as library imports does not hide the growth, or subtract the count at size `0` as the rational case does. Run the block alone while editing:

```sh
bash tests/boundaries.sh --filter '#125'
bash tests/boundaries.sh --filter '[#697]'            # what a lookup of failed terms costs
bash tests/extraction.sh --filter 'extract --stats'   # the extract --stats schema test
```

These run under Bazel, which exits with `3` for any failed test, also for a `--filter` that matches no section.

On 2026-12-17 the block took about 3 s, up from 0.5 s with two points per case. Most of the difference is the four rational extractions, which run in parallel. Measurements: [research log](research-log/2026-12-17-allocation-ladders.md).

### Step ladders (ADR-33)

`//:steps_test` runs [`tests/steps.py`](../tests/steps.py), which counts the steps of the extracted programs in its list `CASES` with `feijoa extract --run --steps`, each at `N`, `2N` and `4N`. A program fails by the rule for the allocation ladders above, or when it takes more steps for each unit of `N^p` than its ceiling, about a quarter above the count when the ceiling was set. The ceiling is there because twice the steps at every size passes the first rule. Negative controls: a list reversed in quadratic time and declared linear, and a program with twice its steps.

When a change to the extractor breaks a ceiling, find out why the program takes more steps before you raise it. When a change makes a program take much less, lower its ceiling. To add a program, put it in `examples/surface/StepCounts.fj` or use one from another example, and add a line to `CASES`. It takes about half a minute:

```sh
python3 tests/steps.py .bazel/bin/bin/feijoa
```

### Checkers of answers (#767)

`//:checkers_test` runs [`tests/checkers.py`](../tests/checkers.py) on the programs of `examples/checkers/`. The SAT solver CaDiCaL, which comes with Lean, answers 75 formulas and questions about the colours of two graphs, and Dijkstra's algorithm finds shortest paths. Every answer must pass. Then one thing in an answer is changed, and the checker must say what a checker in Python says, with the same place for the error. Where a formula is small enough, all its assignments are tried as well. It takes about 25 s, and up to 45 s beside other work:

```sh
python3 tests/checkers.py .bazel/bin/bin/feijoa
```

### Counting functions (ADR-33)

`//:counted_test` runs [`tests/counted.py`](../tests/counted.py) on the functions that `feijoa extract --steps-module` writes. That an accepted function counts right is a theorem, so the test is about the rest: for a program with each kind of loop, the module is accepted, and its function, extracted and run, gives the numbers of `--run --steps`. Seven functions that are wrong are refused, among them one that uses a changed `tick`. The text grows in proportion to the program for long chains of calls and for powers inside powers. It takes about 10 s:

```sh
python3 tests/counted.py .bazel/bin/bin/feijoa
```

`//:queue_counted_test`, `//:limiter_counted_test` and `//:refutation_counted_test` are `fj_counted_test`s ([`bazel/feijoa.bzl`](../bazel/feijoa.bzl)). They check that the functions with a proved bound in `examples/program_cost/`, `examples/services/` and `examples/checkers/` count the steps of their programs. Add one for each program whose cost is proved.

`FeijoaTests/Steps.lean` compares the count of each kind of expression with one made by hand. A new kind of `CoreIR` expression or loop in `Runtime.lean` needs a case in `Feijoa/Extract/CoreIR/Steps.lean` and a line there.

[`FeijoaTests/RandomPrograms.lean`](../FeijoaTests/RandomPrograms.lean) makes random programs and compares their steps before and after the passes that turn recursions into loops. It fails if one takes over one and a half times the steps and 50 more, or gives another value. Two rules that are wrong have to fail. It takes 3 s, and its header says how to run more programs.

### On GitHub Actions

[`verify.yml`](../.github/workflows/verify.yml) runs the same script on a GitHub machine. It starts only when asked, because each run spends the account's Actions minutes:

```sh
gh workflow run verify.yml --ref <branch>
```

`verify.yml` takes from the shared cache what CI on `main` has already built, so it builds and tests only what the branch changes. It can't write to that cache and can't read what a worker wrote ([bazel/README.md](../bazel/README.md#shared-cache)). [`bazel.yml`](../.github/workflows/bazel.yml) fills the cache after each merge. The quick gates run every time ([which](../bazel/README.md#the-checks-as-bazel-tests)). Every other check runs again only when something it declares in [BUILD.bazel](../BUILD.bazel) changes. A branch that changes only documents outside `tests/` runs none of these others, except the library gate if it changes `lib/LEDGER.md` or `docs/capability-map.md`, and the gates' self-tests if it changes the latter. A change to a `.fj` file in `lib/` runs the library gate, and the sections of the two scripts that read `lib/` if they use the changed module. A changed Lean proof runs the gates' self-tests again, and also the extraction script if the proof is in `Feijoa.Extract` or a module it imports. A check that starts before `bazel.yml` has built the merged change builds that change itself. It takes about as long as waiting would, but spends the Actions minutes twice.

**Weekly check from scratch.** `verify.yml` reuses finished steps, so a wrong result that stays in the cache would go unseen. Every Monday [`verify-cold.yml`](../.github/workflows/verify-cold.yml) runs `bazel test //...` on `main` with no cache. It also runs `//:weekly_tests`: the library gate and `check` against `check --goals`, which elaborate the library from source in one load, and the replay of every compiled declaration in Lean's kernel. `gh workflow run verify-cold.yml` starts it by hand.

**Bazel tests on `main`.** [`bazel.yml`](../.github/workflows/bazel.yml) runs `bazel test //...` after each merge that changes more than documents, which also fills the shared cache. Its Monday run builds everything again. No merge waits for it.

**Write access.** No workflow has write access to the repository: all three have `contents: read`. `verify.yml` and `bazel.yml` also have `id-token: write`, which they need to take their AWS roles. The sponsor's exception of 2026-12-16 was for the job that published Lake's build of `main`, and it ended with that job.

Measured on 2026-12-27 (2 cores, 7.6 GB, GitHub's job times), before `[#414]` in `tests/boundaries.sh` got 18 min shorter: 66 min from scratch ([run 52045318096](https://github.com/d2b4/feijoa/actions/runs/52045318096)), and 28 min with the shared cache and no Lean change ([run 52050018063](https://github.com/d2b4/feijoa/actions/runs/52050018063)), of which the build took 83 s. A change to a low-level module rebuilds much of the tree and falls in between.

### When to run `verify.yml` on a pull request

**Run `verify.yml` last, once every review that the pull request needs covers its latest commit.** Except under the [temporary rule below](#merging-while-github-cant-run-checks), a merge needs a pass on the exact commit, so a later commit makes an earlier run useless. On 2026-12-27, 24 of the 48 runs that started were overtaken that way: 15 were cancelled, and 9 passed on a commit that was then replaced. They took 237 of the 564 minutes spent on `verify.yml` that day, counted from GitHub's job times with each job rounded up to a whole minute.

1. **Before the reviews,** test on your own machine with the commands above.
2. **Reviewers approve without waiting for the run.** A review says what the reviewer checked. If a reviewer holds the approval until `verify.yml` passes, the author has to start the run too early. The merge still needs both the approvals and the pass, except under the temporary rule below.
3. **Merge `main` into the branch only after the reviews have approved,** and only if there is a conflict or the change needs something newer from `main`. The merge is a new commit. The run starts once the reviews have approved it too, or their approvals [carry over](#when-an-approval-carries-over).
4. **If the run fails,** push the fix, get the reviews that the new commit needs, and run it again.

**The exception:** run it earlier when GitHub's machine is what you need to test, as for a change to a workflow or to how CI reads the cache. Say so in the pull request.

**The cost of this order** is that a failure which only `verify.yml` finds shows up after the reviews, and its fix may need another review. None of those 48 runs failed. Change the order if failures become so frequent that the repeated reviews cost more than the runs it saves.

### When an approval carries over

Each merge can put every other open pull request in conflict. If each of those conflicts needed new reviews, ten pull requests could cost about a hundred. So an approval covers the commit that the review names, and it also covers a later commit that only merges `main`, if both of these hold:

- A script finds that the author wrote nothing in the merge. It is `approval_carries.py`, which comes with the merge instructions of the sponsor's agents and is not public, and it has to answer `clean` or `kept`.
- Nothing that landed on `main` since the approval could change the reviewer's decision. The author judges this and gives the reason in a comment on the pull request. A reviewer who disagrees says so there, and then the pull request needs a new review.

Otherwise the new commit needs a new review. The merge instructions give the steps and the comment's text. The sponsor agreed to this exception on 2026-12-28. Where the rules below speak of the approved commit, they mean the latest one that both approvals cover.

**For [changed statements](../AGENTS.md#changed-statements),** a separate agent's answer carries over with the approval that rests on it. But the approvals do not carry over, and the author asks for new reviews, in each of these cases:

- **The pull request has an entry under "Changed statements",** and the merge brings in a new version of the [guidelines for reviewing them](statement-review-guidelines.md) or a change to a definition that a listed theorem rests on. The theorem may now say something else.
- **The pull request changes those guidelines.** Both reviewers must have [approved the same final wording](design/statement-changes.md#who-may-change-the-guidelines), and a merge that changes the file gives it a version that neither has named. If the merge leaves the file's version as it was, this case does not apply.
- **Both the pull request and the merged commits change what [the comparison](#7-compare-statements-with-an-earlier-version) reads:** a `.fj` file, `Feijoa/Frontend/` or code that it imports. The reviewers saw a comparison without the new files or the new front end. The approvals still carry over if the author runs the comparison again on the merge, it lists the same changes as before, and the comment gives its summary.

A review that lists no entry may name an older version of the guidelines than the one on `main`, because it approved no changed statement. This holds only if the newer version changes neither what counts as an entry nor how the list is made. If it does, ask for a new review.

### Merging while GitHub can't run checks

**For now, a pull request merges once both reviewers, Fable and Antigravity, have approved its latest commit, or their approvals [carry over](#when-an-approval-carries-over) to it, without a pass of `verify.yml`.** Dan decided this on 2026-12-27 because of budget restrictions. GitHub had stopped starting the account's jobs that morning.

**What this sets aside.** The specification says that [`verify.yml` decides merges, and that a check which decides a merge must not use a result that a worker wrote](design/specification.md#what-a-passing-merge-check-rests-on). Under this rule a run on an agent's machine takes its place, and only the setting `FEIJOA_CACHE=read` keeps a worker's result out of it. The check from scratch in step 3 is the remedy.

The steps below are this repository's safeguards while the rule holds. Dan did not ask for them:

1. **Check before the merge.** On your own machine, merge the latest `main` into the approved commit without pushing the result, and run `FEIJOA_CACHE=read bash scripts/verify.sh`. If the change touches `lib/` or `Feijoa/`, also run `FEIJOA_CACHE=read bash scripts/bazel.sh test //:library_gate_source_test`, which checks the library from source and takes about a minute. The session that wrote the change may do this, because the reviewers are separate agents and the check from scratch covers it later. If only Markdown files changed, none of them in `tests/` and neither `lib/LEDGER.md` nor `docs/capability-map.md`, which the gates read, `git diff --check origin/main` and `bash scripts/bazel.sh test //:documents_test` are enough.

2. **Post what you ran.** Name the approved commit, the commit of `main` and the result on the pull request. If a check fails, don't merge. If `main` moves afterwards, the run still counts, unless one of the new commits changes a file that the pull request changes too. Then run it again.
3. **End the rule when `verify.yml` can start again.** Whoever first sees a job start runs `gh workflow run verify-cold.yml`, which checks `main` from scratch, and nothing merges until it passes. If it fails, repair `main` first. After the pass, every merge needs `verify.yml` again, and a pull request deletes this section.

## 5. Test design lessons from the 2026-11-26 review

The review found eight defects in code that passed all seven gates, 635 Lean-checked assertions and a 2,100-line CLI suite. Each one traces to a kind of test the suite did not have. The table records the gap and the test that now covers it, so that the next feature starts from the property and not only from examples.

| What was missed (defect) | Why the existing tests passed | Property now tested | Where |
| --- | --- | --- | --- |
| An author's variable captured by a generated binder or under a later binder (`D4`, `D5`) | The validator had 36 adversarial tests, each written for one rule by the author of that rule's guard. A rule without a guard had no test, and nothing tested the pipeline's behaviour as a whole. | **Renaming invariance:** renaming a bound variable consistently never changes a verdict. Each template has a witness theorem pinning the as-written meaning and a twin with a false witness; candidate names include every generated-name pattern at several depths and the names of other binders in scope. `NAME_CAPTURE` is required where a template declares it (`expected_capture`: recursion and instance arguments) and rejected everywhere else (#156); an accepted false witness is never allowed. | `tests/alpha_invariance.py` (run on the pre-fix binary it reports both defects, including capture of a global) |
| Same | Same | **One-sided binders are enumerated.** Every form in which only one side of the validator has a binder is listed with its guard, and each has a kernel-valid adversarial pair. | Table in `docs/design/elaborator.md`; `FeijoaTests/Surface.lean` §46 |
| A quote character literal blinded the escape-hatch scan; `+native` was not banned (`D6`) | The self-test planted each banned keyword in a clean one-line file, so the scanner's lexer was never exercised, and each control asserted only a non-zero exit. | **A control fails for its stated reason,** and the scanner is tested on lexical forms (character literals, primes in identifiers, comments). A second net matches attribute syntax in raw text, independent of the lexer. | `scripts/test-verify-gates.sh` (`expect_fail(result, reason, …)`) |
| The audit pinned a sibling of the function the CLI runs (`D6`) | The audit was keyed to a hand-kept list of theorems, with no link to what `Main.lean` calls. | **Every accepting entry point has a pinned theorem about itself.** | Gate `[4/7]` `PRODUCTION_ENTRY_THEOREMS`, with controls for an unmapped call and a removed pin |
| The agent tools said `ok` on a file with an open goal (`D7`) | Tests compared the tool's output with expected output for accepted files and for errors, never with the batch command on the same file. | **Verdict parity:** every entry point that reports acceptance agrees with batch `feijoa check` on accepted, rejected, open-goal and unfinished-tactic files. | `tests/boundaries.sh`; for the LSP server's `analyzeDocument` on a cold document, also `analyzeDocument_checkedOk_complete_cold` (#205, pinned), and when it reuses checkpoints, moved declarations included, `checkDeclsIncremental_warm_complete` (#416, #439, pinned core) |
| Result depended on the working directory; an unwritable cache failed a valid check (the cache was removed on 2026-12-27); a bad frame desynchronized the server (`D8`) | Tests ran from the repository root with writable scratch directories and well-formed frames followed by nothing. | **Independence from the environment:** the same command gives the same verdict from another directory; after a bad frame the server says so and stops. | `tests/boundaries.sh` |
| Predictable socket directory accepted without an ownership check (`D9`) | No test supplied a hostile environment. | **Refusal:** a symlinked or foreign directory is rejected; an owned one is tightened to `0700`. | `tests/boundaries.sh` |
| Time not bounded by `--fuel` (`D10`) | Benchmarks measured the shipped examples; no input was chosen to be expensive. | **A budget that bounds time exists and is honoured;** the two expensive workloads are recorded. | `tests/boundaries.sh`; `scripts/bench.sh` |
| Stale counts and unreplayable evidence (`D11`) | Documents were checked for dead links only. | **Stated counts equal computed counts, or are not stated;** each PoC report says whether it can be replayed. | Gate `[7/7]`, which also rejects a current document that states the number of headline theorems |

Three habits follow for new work:

1. **Write the property before the examples.** Ask what must stay invariant (under renaming, under a different working directory, between two entry points) and test that over generated inputs. Keep the rule-by-rule adversarial tests as well: they localize a failure that a property test only detects.
2. **Check the reason for a rejection, not only the exit status.** A negative test that passes because of an unrelated failure protects nothing.
3. **Tie every audit list to what the product runs.** A list kept by hand drifts; derive it, or add a gate that compares it with the code.

## 6. Kernel-checked tests and `#guard`

A test that proves a checker's result by `rfl` or `by decide` makes the kernel evaluate the checker, which cost about 324 s of every test build from scratch before #54 (measurements in the #54 pull request). Write a new evaluation test as `#guard`, which runs in Lean's interpreter and so trusts the compiler (sponsor's decision on #54, 2026-12-16). The checkers' soundness theorems stay kernel-checked; only the worked examples moved.

Each checking pipeline keeps kernel-checked witnesses, marked `Kernel-checked witness (#54)` in the source; keep at least one accepted and one rejected case per pipeline when editing them:

| Pipeline | Accepts | Rejects |
| --- | --- | --- |
| Core modules, `checkCoreModules` | three-module import graph, `FeijoaTests/Frontend/Basic.lean` | kernel type error, false path boundary, `FeijoaTests/Negative.lean` |
| Kernel, `checkType` / `inferType` | universe code, `FeijoaTests/F3.lean` | `U 0 : U 0`, `FeijoaTests/F3.lean` |
| Kernel, `checkSig` with `checkSig_sound` | `listSig_wf`, with the model corollaries applied to it, `FeijoaTests/F4.lean` | — (rejection is covered by the rows above) |
| Extraction, `extractToIR` | `FeijoaTests/Extract.lean` (untouched by #54, all `rfl`) | live cubical operation, `FeijoaTests/Negative.lean`; non-data export type, `FeijoaTests/F5.lean` |

Comparisons whose types have no `DecidableEq` (codec results, some extraction errors) cannot be `#guard`ed and stay `rfl`; they are cheap. A `#guard` fails the build when its expression is not `true`.

## 7. Compare statements with an earlier version

This lists what a branch changes in the statements of the library and the examples: declarations removed or added, statements and definitions changed, and the theorems and definitions whose own statement is the same but rests on something that changed. [Reviewing changed statements](design/statement-changes.md) says why that matters and [AGENTS.md](../AGENTS.md#changed-statements) when to run it. From the repository root:

```sh
work=$(mktemp -d)
git worktree add --detach "$work/base" "$(git merge-base origin/main HEAD)"
feijoa=.bazel/bin/bin/feijoa
bash scripts/bazel.sh build //:feijoa && (cd "$work/base" && bash scripts/bazel.sh build //:feijoa)
core() (   # core <checkout> <directory for its core>; fails if a file is not accepted
  cd "$1" || exit 1
  status=0
  for f in lib/Lib.fj $(find lib examples -name '*.fj' | sort); do
    [ -e "$2/${f#lib/}" ] || "$feijoa" check --root lib --emit-core-dir "$2" "$f" >> "$2.report" || status=1
  done
  exit $status
)
core "$work/base" "$work/core-base" & base=$!
core "$PWD" "$work/core-head"; head=$?
wait $base && [ $head = 0 ] &&
  python3 docs/experiments/statement-changes/compare_core.py "$work/core-base" "$work/core-head"
diff -r "$work/core-base" "$work/core-head"   # the old and new text, proofs included
for v in base head; do grep 'assumptions: \[[^]]' "$work/core-$v.report" | sort -u > "$work/$v.assumptions"; done
diff "$work/base.assumptions" "$work/head.assumptions"   # results that now rest on an axiom, or no longer do
(cd "$work/base" && bash scripts/bazel.sh clean --expunge)   # Bazel keeps a build of its own for each checkout
git worktree remove --force "$work/base" && rm -r "$work"
```

If the base is older than [ADR-29](decisions/adr-29-core-and-surface-names.md), which renamed the flag that `core` passes, merge `main` into the branch first. If the branch changes nothing that `feijoa` is built from, skip the second build and the `clean`, and copy the program to the same path in the base. Printing the core takes about a minute for each version, and both run at once. If a file is not accepted, its error is shown and there is no comparison, so fix it first. The list can name a declaration too many, because the script matches names as text. The last command prints nothing if no result gained or lost an assumption. None of this covers Lean, which has its own command.

If a change to the elaborator gives many statements another text with the same meaning, have the kernel compare them. An example is a change that fills in `Fin 3` where the elaborator filled in `Sum (Fin 2) Unit`. For each declaration of `lib/` and `examples/` whose type has another text, `old-types` checks a theorem over the new build that has the old type and whose proof is the new declaration, so the kernel accepts it only if the two types are equal by computation. It compares the bodies of `def`s in the same way, with a constant path. Run this in the same shell, before the last two lines of the block above, which remove the base's worktree. The builds take as long as a build of the library, and the comparison a few seconds:

```sh
for d in "$work/base" "$PWD"; do
  (cd "$d" && bash scripts/bazel.sh build --remote_download_outputs=all //lib:all //examples:all)
done
bash scripts/bazel.sh run //:old-types -- "$work/base/.bazel/bin" "$PWD/.bazel/bin"
```

It prints each statement and body that the kernel refuses, each module and declaration that is gone, and each declaration of another kind, such as an axiom that was a theorem. Each of those needs an entry. It also names the modules that are new, and does not look into them. The others need one entry together, with the counts that it prints.

### The pinned Lean theorems

A theorem in `Feijoa/Audit.lean` can keep its text while a definition that it rests on changes. This lists the pins that mean something else on a branch than on its base. Run it when a pull request changes a Lean definition under `Feijoa/`, before you write or read the list under "Changed statements". It needs the base's worktree, so run it from the repository root before the last two lines of the block above, which remove that worktree:

```sh
pins=docs/experiments/statement-changes/pinned_statements.py
lean=$(bash scripts/bazel.sh run //:lean_env -- which lean | grep '/lean$')
bash scripts/bazel.sh build --remote_download_outputs=all //:FeijoaAudit && python3 -I $pins print "$lean" > "$work/head.txt"
(cd "$work/base" && bash scripts/bazel.sh build --remote_download_outputs=all //:FeijoaAudit &&
  python3 -I "$OLDPWD/$pins" print "$lean" > "$work/base.txt")
python3 -I $pins compare "$work/base.txt" "$work/head.txt"
```

`print` takes about half a minute and 2.5 GB of memory for each version, after the build. `compare` gives each pin a fingerprint of its statement and of everything that the statement is built from, and prints:

- **Pins that reach a relation that means something else.** A relation is a definition or an inductive type whose result is a `Prop`, such as `SurfaceModsMatch`. After the pins comes the list of those relations, each with the lines of its pins. Each relation in that list needs an entry, or the changed definition under it does, and the entry names the pins that reach it, also those whose own text is the same. A pin's line says when its text changed too.
- **Pins that reach only functions and types that changed.** Most are theorems about the program, which Lean proved again, and need no entry. Look at each one whose text changed, and at each changed type that says what a theorem promises, such as the grammar.
- **Pins that were removed or added,** and the relations whose own text changed that no pin reaches. A definition's own text is the term that Lean made of its source, with the constants in it taken by name. So it can change while the source stays the same, when Lean makes another term of that source. The known case is a type that gained a constructor: Lean compiles each `match` over it anew, and derives its instances anew. A type that only holds a changed type keeps its text.

On the change of [#552](https://github.com/d2b4/feijoa/pull/552) it prints 66 changed pins, 23 of them in the first group, which reach 19 relations. Six of the 23 are the statements about the language server that three lists made by hand had missed ([the trial](research-log/2026-12-30-pinned-statements.md)). The script is an experiment and not a gate. A fingerprint is a 64-bit hash, it follows a theorem by its statement and not by its proof, and it cannot tell a relation that is part of the specification from one that describes the program. So the list is where the review starts, and the reviewer still judges each entry.
