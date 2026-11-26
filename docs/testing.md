# Testing & Fast-Feedback Guide (`docs/testing.md`)

Use this guide to route any change in Feijoa to the **narrowest discriminating check** during iteration, and to the full integration gates before committing to `main`.

## 1. Layer-to-Check Routing Matrix

| Changed layer / task | Fastest discriminating check | Regression fixture to extend | Evidence to inspect |
| --- | --- | --- | --- |
| **`Feijoa/Syntax/` or `Feijoa/Rules/`** | `lake build Feijoa.Rules Feijoa.Kernel FeijoaTests.Core` | `FeijoaTests/Core.lean`, `FeijoaTests/Negative.lean` | Zero dependent syntax casts, stability laws intact, rule sheet (`docs/design/rule-sheet.md`) matches `Judgments.lean` |
| **`Feijoa/Kernel/`** | `lake build Feijoa.Kernel FeijoaTests.Core FeijoaTests.Kan FeijoaTests.F3 FeijoaTests.F4 FeijoaTests.Negative` | `FeijoaTests/{Core,Kan,F3,F4,Negative}.lean` | Derivable case + nearby ill-typed rejection; fuel exhaustion stays distinct (`Outcome.outOfFuel`); `checkSig_sound`/`checkSig_complete` strictly `[propext, Quot.sound]` |
| **`Feijoa/Model/`** | `lake build Feijoa.Model FeijoaAudit` | `FeijoaTests/{Core,Kan,F3,F4}.lean` | Exact theorem statements & `#print axioms` in `Feijoa/Audit.lean` strictly `[propext, Quot.sound]` (zero `Classical.choice`, zero Mathlib) |
| **`Feijoa/Frontend/` (`V1`)** | `lake build Feijoa.Frontend FeijoaTests.Frontend FeijoaAudit` | `FeijoaTests/Frontend.lean`, `FeijoaTests/Negative.lean` | `checkCharModules_sound` strictly `[propext, Quot.sound]`; `--v1-strict` accepts all `examples/*.fj` and rejects `V2`-only syntax |
| **`Feijoa/Frontend/V2/` (`V2` parser, elab, tactics, validator)** | `lake build Feijoa.Frontend.V2 FeijoaTests.V2 FeijoaAudit` then `.lake/build/bin/feijoa check examples/v2/LoopSpace.fj` | `FeijoaTests/V2.lean`, `tests/extraction.sh` | `loadV2ModuleGraph_sound` & `checkV2CharModules_sound` strictly `[propext, Quot.sound]`; `checkV2ModMatches_sound` strictly `[propext]`; adversarial bypasses pass `checkSModules` alone yet fail `checkV2ValidatedModules`; `--emit-v1` round-trips under `--v1-strict`; **any new binder form** adds a row to the binder-hygiene table in `docs/design/v2-elaborator.md`, a pair in `FeijoaTests/V2.lean` §46 and a template in `tests/alpha_invariance.py`, then `python3 tests/alpha_invariance.py .lake/build/bin/feijoa` |
| **`Feijoa/Extract/` (`CoreIR`, `Reduce`, `Residualize`, `Codec`, `EmitLean`)** | `lake build Feijoa.Extract FeijoaTests.Extract FeijoaAudit` then `bash tests/extraction.sh` | `FeijoaTests/Extract.lean`, `tests/extraction.sh` | `--verify` passes `lake env lean` (`exported_matches_ir := rfl`); `PreludeParity` matches `standaloneRuntimePrelude` vs. `CoreIR`/`Codec`; standalone binary compiles with `LEAN_PATH` unset, handles JSON args/stdin/invalid UTF-8 cleanly |
| **`Feijoa/CLI/` (`Diagnostics`, `Json`, `Check`, `Cache`, `Extract`) or `Main.lean`** | `lake build feijoa FeijoaAudit` then `bash tests/boundaries.sh` and targeted `.lake/build/bin/feijoa` invocations | `FeijoaTests/V2.lean`, `tests/extraction.sh`, `tests/boundaries.sh` | Exit codes (`0`/`1`/`2`/`3`), stdout vs. stderr channel separation, RFC 8259 `--json` validity on success & errors (incl. usage errors and conflicting flags), `--cache-dir` hit/invalidation & `--strict-cache` `CACHE_TAMPERED` rejection |
| **`Feijoa/LSP/` (`Protocol`, `Index`, `Server`, `IO`)** | `lake build Feijoa.LSP FeijoaTests.LSP feijoa` | `FeijoaTests/LSP.lean`, `tests/extraction.sh` | Total zero-`partial` build, DAG isolation (`CLI`/`Frontend` cannot import `LSP`), JSON-RPC 2.0 / LSP 3.17 framing & error codes (`-32700`, `-32601`, `-32002`, `-32600`), incremental prefix parity & `feijoa/stats` reuse counts, last-known-good preservation, and `feijoa/goals` / `hover` / `definition` / `documentSymbol` / `completion` |
| **`tools/` (`feijoa_lsp_client.py`, `feijoa-lsp-ctl.py`, `feijoa-mcp.py`)** | `python3 tools/feijoa-lsp-ctl.py check examples/v2/LoopSpace.fj` then `bash tests/boundaries.sh` and `bash tests/extraction.sh` | `tests/extraction.sh`, `tests/boundaries.sh` (verdict parity with batch check, socket-directory ownership) | Persistent warm daemon reuse (`reusedDecls >= 50`), live disk sync on edited imports, speculative `try` isolation, clean `stop` socket cleanup, MCP `initialize`/`tools/list`/`tools/call` + error handling |
| **`Feijoa/Audit.lean`, `scripts/verify.sh`, or `docs/*.md`** | `bash scripts/test-verify-gates.sh` then `lake env lean Feijoa/Audit.lean` | `scripts/test-verify-gates.sh` | Positive baseline passes AND planted negative controls (dropped theorem, dropped pin, `Classical.choice`, `sorryAx`, `implemented_by`/`extern`/`csimp`/`opaque`, DAG violations, dead Markdown links/broken anchors, Python syntax error) all fail non-zero |
| **Performance / refactor / milestone closeout** | `bash scripts/bench.sh` (warm compiled binary) + `bash scripts/verify.sh` | `docs/research-log.md` (dated measurement) | All 7 gates of `scripts/verify.sh` green, `0` warnings, `git status --short` clean of scratch files |

## 2. CLI Exit Codes & Output Channels

- **Warnings** (for example `CACHE_WRITE_FAILED`) go to stderr and never change the exit status.
- **`0` (success):**
  - `feijoa check`: human summary or JSON report on stdout.
  - `feijoa check --emit-v1`: canonical `V1` `.fj` source for the root module on stdout (incompatible with `--json` and `--goals`).
  - `feijoa extract`: emitted `.lean` source on stdout (without `--output`), or human/JSON metadata on stdout (with `--output <path>`).
- **`1` (object-level or goal failure):** lex, parse, import (`MISSING_MODULE`, cycles), resolution, elaboration, validation (`V2_STMT_MISMATCH`, `V2_BODY_MISMATCH`), kernel, open holes/goals (`--goals` prints goals to stdout with `status: "goals"` and exits `1`), or extraction rejection (`ENTRY_HAS_ASSUMPTIONS`, `LIVE_CUBICAL_OP`, etc.). Diagnostics write to stderr.
- **`2` (CLI usage or OS I/O error):** unknown command/option, conflicting flags (`--emit-v1` + `--json`, `--emit-v1` + `--goals`, `--v1-strict` + `--goals`), missing required arguments, or unreadable root/imported/output file (`USAGE_ERROR` / `IO_ERROR` on stderr; formatted as JSON whenever `--json` is present).
- **`3` (resource budget exhaustion):** kernel `--fuel` exhaustion (`OUT_OF_FUEL`), import-loader `--max-imports` exhaustion (`IMPORT_LIMIT_EXCEEDED`), or wall-clock `--timeout-ms` expiry (`TIMEOUT`). Never silently truncated or conflated with exit `1`.

## 3. Standalone Compilation & Native Verification Recipe

Always run `lean -c` from inside the directory containing the emitted `.lean` file (Lean derives the module name from the relative file path, so passing an absolute path outside the current directory fails):

```sh
scratch=$(mktemp -d)
lake exe feijoa extract --verify examples/v2/NatList.fj --entry V2.NatList.certAppend --output "$scratch/VerifyCertAppend.lean"
lake env lean "$scratch/VerifyCertAppend.lean"

lake exe feijoa extract examples/v2/LoopSpace.fj --entry V2.LoopSpace.windDecodePos3 --output "$scratch/WindPos3.lean"
(cd "$scratch" && unset LEAN_PATH LEAN_SRC_PATH && lean -c WindPos3.c WindPos3.lean && leanc -o wind_pos3 WindPos3.c && ./wind_pos3 '[]')
rm -rf "$scratch"
```

## 4. Full Integration Gate & Benchmarks

Before committing to `main`, run the full 7-gate suite from the repository root:

```sh
bash scripts/verify.sh             # all 7 gates (incl. scripts/test-verify-gates.sh, tests/extraction.sh and tests/boundaries.sh)
bash scripts/bench.sh              # reproducible V1/V2 CLI check, native C, and hot-loop univalence timings
```
