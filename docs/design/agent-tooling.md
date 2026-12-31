# Agent Tooling, Incremental Checking & LSP (`Feijoa/LSP/`)

> **Status:** implemented and verified. Phase 7b (`M7.1`–`M7.6`) concluded on 2026-11-24, and warm completeness (#416, #439) followed on 2026-12-20. Phase 7b was built over the frozen `F1`–`F5c` core calculus (dependent paths, Cartesian cofibrations & Kan `com`, Tarski universes & `Glue`, `List`, `S¹`, `Trunc A`, a suspension type removed since ([ADR-32](../decisions/adr-32-suspensions-from-pushouts.md)), declaration-level universe polymorphism `Lvl`, and Swan's `Id` with strict `J`) with **zero modifications to `Feijoa/Syntax/`, `Feijoa/Rules/`, `Feijoa/Kernel/`, `Feijoa/Model/`, or `Feijoa/Extract/`**.

This document specifies Feijoa's **agent tooling**, built in Phase 7b ([ADR-16](../decisions.md#adr-16-v3-revalidated-checked-module-cache-and-incremental-lsp-architecture)):

1. **Verified incremental prefix resumption** (`checkCoreModules_resume_sound` and `checkDeclPrefix_resume_sound` in `Feijoa/Frontend/Resolve/Check/Sound.lean`) and **hint-assisted checking** (`checkSurfaceCharModulesWithHints_sound` in `Feijoa/Frontend/Surface/Lower/Sound.lean`, which only the tests use, §2.1), all strictly within **`[propext, Quot.sound]`** and pinned in `Feijoa/Audit.lean`.
2. **Shared total RFC 8259 JSON codec** (`Feijoa/CLI/Json.lean`).
3. **Total, zero-`partial` Language Server Protocol (`LSP 3.17`) server** (`Feijoa/LSP/{Protocol,Goals,Server,IO}.lean`, with proofs in `BeqSound`, `Sound` and `Complete`, `Feijoa/LSP.lean`, `feijoa lsp`) delivering immutable document snapshots, in-memory verified prefix reuse (`8.70 ms` / `37.8×` speedup on `LoopSpace.fj`, `7.16 ms` / `162.6×` speedup on `Identity.fj`), last-known-good downstream preservation, live diagnostics, and the custom `feijoa/goals` and `feijoa/stats` queries. It serves agents, not text editors: it has no hover, go-to-definition, completion or document symbols ([ADR-26](../decisions/adr-26-no-editor-features.md)).

---

## 1. Design Principles & Non-Negotiable Trust Invariants

1. **Only `feijoa check` decides:**
   Every batch run elaborates, validates and kernel-checks the sources it loads. It reads no stored result.
2. **Verified in-memory incremental prefix reuse (`feijoa lsp`):**
   Inside a long-lived `feijoa lsp` process, the server retains the actual in-memory Lean `CheckState` (`sig`, `syms`, `ledger`, `revDecls`), `SurfaceMetaEnv`, and `List GlobalInfo` produced by prior runs of `checkModList` / `checkModDecls` in the same process. Resuming from a verified prefix (`checkCoreModules_resume_sound` / `checkDeclPrefix_resume_sound`) avoids re-checking unchanged imported modules (`Prelude.fj`, `UniversePoly.fj`) and unchanged leading declarations of the edited buffer—cutting tail-edit latency on 80–100-declaration files (`LoopSpace.fj`, `Identity.fj`) to interactive speeds while remaining backed by Lean soundness theorems.
3. **Total code across all mainline layers (ADR-04, Gate `[5/7]`):**
   Every module under `Feijoa/CLI/` and `Feijoa/LSP/` obeys `scripts/verify.sh` Gate `[5/7]`: zero `partial`, `unsafe`, `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `csimp`, or `opaque`. Pure JSON parsing uses explicit fuel; the stdio server loop in `Feijoa/LSP/IO.lean` uses Lean's total `IO` `repeat` loop (`forIn Lean.Loop.mk`).
4. **Strict DAG placement (Gate `[5/7]`):**
   `LSP` sits strictly above `CLI`:
   ```text
   LSP -> { Syntax, Rules, Kernel, Frontend, Extract, CLI, LSP }
   ```
   No lower layer (`Syntax`, `Rules`, `Kernel`, `Model`, `Extract`, `Frontend`, `CLI`) may import `Feijoa.LSP`. Enforced mechanically by `scripts/verify.sh` Gate `[5/7]` and negative-control self-tests in `scripts/test-verify-gates.sh`.
5. **Non-goals for Phase 7b:**
   Hosted CI workflows, release packaging binaries, repository licensing, general typeclass search, and disk-cached kernel proofs that skip re-checking remain explicitly out of scope for Phase 7b.

---

## 2. Verified Incremental Core (`Resolve.lean` & `Surface/Lower.lean`)

### 2.1 Hint-Assisted Verified Checking (`Feijoa/Frontend/Surface/Lower/Defs.lean`)

```lean
/-- Per-module elaboration hint map supplying optional canonical core `CoreModule`s. -/
abbrev CoreModuleHints := ModName → Option CoreModule

def elabSurfaceModulesWithHints (fuel : Nat) (hints : CoreModuleHints) (mods : List SurfaceModule) :
    Except SurfaceElabErr (List CoreModule)

def checkSurfaceCharModulesWithHints (files : ModName → Option (List Char)) (hints : CoreModuleHints)
    (root : ModName) (fuel : Nat) : Except SurfaceFrontErr CheckSurfaceReport
```

No command calls these. The tests use them to put a chosen core module in front of the validator.

- When `hints m.name = some cachedCore`, `elabSurfaceModulesWithHints` skips `elabSurfaceModule` for `m` (updating `GlobalInfo` from the validated signature or falling back to `elabSurfaceModule` on any structural mismatch) and passes the resulting `List CoreModule` straight through `checkSurfaceValidatedModules` (`checkSurfaceModsMatches` + verified `checkCoreModules`).
- **`checkSurfaceCharModulesWithHints_sound` (`[propext, Quot.sound]`, pinned in `Feijoa/Audit.lean`):** Proves the same 7 clauses as `checkSurfaceCharModules_sound` for any `hints : ModName → Option CoreModule`. A hint cannot bring in an ill-typed declaration or a statement whose skeleton differs from the source. It can choose any kernel-accepted core term where `SurfaceModsMatch` leaves one free: a projection's structure (#154), an implicit argument or a wildcard (#225). So this theorem does not say that a hinted check accepts only what batch accepts.

### 2.2 Verified Prefix Resumption (`Feijoa/Frontend/Resolve/Check.lean`)

`Feijoa/Frontend/Resolve/Check/Defs.lean` checks declarations sequentially via `checkModDecls` / `checkModList` threading `CheckState` (`sig`, `syms`, `ledger`, `revDecls`) with invariant `StateInv mods st`. Exposing:

- Public `initCheckState`, `reportOfCheckState`, `checkModDeclsTrace` (`checkModDeclsTrace_end_eq`), `checkCoreModulesFrom`, and `checkDeclPrefixFrom`,
- **`checkCoreModules_resume_sound` (`[propext, Quot.sound]`, pinned in `Feijoa/Audit.lean`):** If checking a prefix `pref : List CoreModule` succeeds yielding `st₁`, and resuming `checkCoreModulesFrom pref suffix st₁ fuel` succeeds yielding `report`, then `checkCoreModules (pref ++ suffix) fuel = .ok report` with `SigWf report.sig`, exact 1-to-1 declaration coverage of `allSourceDecls (pref ++ suffix)`, `ElaboratesDecl`, and `AssumptionsSound`!
- **`checkDeclPrefix_resume_sound` (`[propext, Quot.sound]`, pinned in `Feijoa/Audit.lean`):** For a module `m` whose declarations split as `m.decls = prefDecls ++ tailDecls`, checking `deps` into `stDeps`, checking `prefDecls` into `stDecls`, and resuming `checkDeclPrefixFrom deps m prefDecls tailDecls stDecls fuel` yields the exact same `CheckCharReport` (`SigWf`, `ElaboratesDecl`, `AssumptionsSound`, exact `allSourceDecls` coverage) as checking `deps ++ [m]` from scratch!

---

## 3. Disk Module Cache (removed)

Feijoa has no disk cache. Until 2026-12-27, `feijoa check --cache-dir` stored each checked module on disk; [ADR-27](../decisions/adr-27-no-core-text-format-no-disk-cache.md) records why it was removed and what would bring one back. Section numbers below are unchanged.

---

## 4. Language Server Protocol (`Feijoa/LSP/`, `feijoa lsp`)

### 4.1 CLI Entry Point

```sh
feijoa lsp [--root DIR]... [--objects DIR]... [--program-digest HEX] [--fuel N] [--max-imports N]
```

Communicates over `stdin`/`stdout` using standard **LSP 3.17 JSON-RPC 2.0** (`Content-Length: N\r\n\r\n<body>`). All protocol diagnostics and internal errors stay strictly off `stdout` (using `stderr` only for CLI usage errors).

`--objects DIR` reads the interface files and core files in `DIR` at the start, so that the first check need not elaborate the imports. It still checks them. The server uses only files that the program with the digest `--program-digest` made, and it needs that digest because it does not compute its own ([design](object-files.md#step-2-read-the-files-that-bazel-made)).

Import ambiguity across `--root` directories is resolved **per document**, matching batch `feijoa check` (Option 1 of `#221`): `feijoa lsp` starts without scanning unimported `--root` files and resolves each opened or edited document's transitive imports through the shared pure `Feijoa.CLI.loadTransitiveImportsFrom` + `resolveImport` engine (`loadTransitiveImportsFrom_{unreached_congr,ambiguous_head,batch_lsp_agrees}`, `[propext, Quot.sound]`, pinned in `Feijoa/Audit.lean`). If two roots offer different files for a module that an open document's import graph reaches, `recordPreCheckDiagnostic` publishes `AMBIGUOUS_MODULE` on that document while leaving documents that do not reach the module unaffected.

### 4.2 Module Decomposition (`Feijoa/CLI/Json.lean` & `Feijoa/LSP/`)

| Module | Responsibility |
| --- | --- |
| `Feijoa/CLI/Json.lean` | Shared total fuel-bounded RFC 8259 JSON AST (`JsonVal`), parser (`parseJson`), object lookup helpers, and renderer (used by `--json` reports and LSP JSON-RPC) |
| `Feijoa/LSP/Protocol.lean` | `Content-Length` frame encoder/decoder, LSP 3.17 data types (`LspPos`, `LspRange`, `LspDiagnostic`), `file://` URI codecs, JSON-RPC 2.0 request/response/error builders |
| `Feijoa/LSP/Goals.lean` | The `feijoa/goals` response: every open goal of a document, in the JSON shape of `feijoa check --goals --json` |
| `Feijoa/LSP/Server.lean` | Pure stateful LSP state machine (`ServerState` → `handleMessage : WorkspaceDiskMap → ServerState → JsonVal → ServerState × List JsonVal`); immutable document snapshots; in-memory verified prefix cache (`modPrefixCache`, `declPrefixCache` keyed on exact `depSources`); the elaborations kept for when an import changes (`elabMemo`, `checkDeclsKnown`); last-known-good downstream snapshot preservation (`lastGood`) |
| `Feijoa/LSP/ElabMemo.lean` | The store of elaborated imports: `elabDepModulesMemo` uses an elaboration again when the fuel, the module and the entries of its imports are the same. It looks first among those of the session, then among those of the object files (`ServerState.objects`) |
| `Feijoa/LSP/Objects.lean` | `elabOfObject`: the elaboration that a module's core file and interface file hold, or nothing if their digests do not fit the source |
| `Feijoa/LSP/ObjectsSound.lean` | `ObjectsWritten.faithful`: files that `feijoa elaborate` wrote hold what the elaborator gives (`[propext, Quot.sound]`, pinned) |
| `Feijoa/LSP/IO.lean` | Thin total stdio transport loop (`runLspServer` via `repeat do`), `file://` URI ↔ filesystem path resolution, bounded workspace `.fj` disk scanner for unopened imported modules |
| `Feijoa/LSP/BeqSound.lean` | Constructive (`[propext, Quot.sound]` max) structural-equality soundness for `SurfaceTactic.beq`, `SurfaceExpr.beq`, `SurfaceDecl.beqNoSpan_eq`, and `SurfaceImportSpecs.beqNoSpan_eq` (Issue #138) |
| `Feijoa/LSP/ElabMemoSound.lean` | `elabDepModulesMemo_eq`: the session's store changes neither an answer nor an error. `elabDepModulesWithGlobals_faithful`: nor do object files that hold what the elaborator gives (`[propext, Quot.sound]`, the first is pinned) |
| `Feijoa/LSP/Sound.lean` | Soundness of `checkSurfaceDeclMatches_congr`, `checkDepsPrefix_sound`, `checkDepsPrefix_faithful`, `startServerState_inv`, `checkDeclsIncremental_allOk_sound`, `ServerStateInv`, `recordPreCheckDiagnostic_preserves_inv`, `analyzeDocument_checkedOk_sound`, `handleMessage_checkedOk_sound`, `handleRawMessage_checkedOk_sound` (Issue #138), and `Session.inv` for every state of the running server |
| `Feijoa/LSP/CheckpointElab.lean` | `CheckpointsElab` (what elaboration gave each stored checkpoint, part of `DeclPrefixEntryInv`), `checkDeclsIncremental_elab`, and `elabSurfaceDecl_specs_congr` (a successful elaboration depends on import specs only up to spans) (Issue #416). `elabSurfaceDecl_respan` (Issue #439) and `checkDeclsKnown_eq`: using the elaborations of the last check changes no outcome (`[propext, Quot.sound]`, pinned) |
| `Feijoa/LSP/Complete.lean` | Cold completeness of the checked verdict: `checkDeclsIncremental_complete` and `checkSurfaceCharModules_coldPath` (`[propext, Quot.sound]`, pinned) and `analyzeDocument_checkedOk_complete_cold` (`Classical.choice` boundary allowlist, pinned) (Issue #205) |
| `Feijoa/LSP/DeclSpan.lean` | Checking ignores declaration spans: `elabDecl_respan`, `checkModDecls_eraseSpans`, `checkSurfaceDeclsMatches_eraseSpans` and `elabSurfaceDecls_eraseSpans` (`[propext, Quot.sound]`, pinned) (Issue #439) |
| `Feijoa/LSP/CompleteWarm.lean` | Warm completeness: `checkDeclsIncremental_warm_complete` (`[propext, Quot.sound]`, pinned) and `analyzeDocument_checkedOk_complete` (`Classical.choice`, not pinned) (Issues #416, #439) |
| `Feijoa/LSP.lean` | Thin re-export barrel |

### 4.3 Supported LSP Methods & Capabilities

| Method | Kind | Behavior |
| --- | --- | --- |
| `initialize` | Request | Negotiates server capabilities (`textDocumentSync: Full (1)`, `feijoaGoalsProvider: true`) and server info (`name: "feijoa"`, `version: "0.7-F5c"`). It advertises no text-editor capability ([ADR-26](../decisions/adr-26-no-editor-features.md)). |
| `initialized` | Notification | Transitions lifecycle to ready. |
| `shutdown` / `exit` | Request / Notif | Marks server shut down (`shutdown` returns `null`); `exit` terminates cleanly with code `0` (if shut down) or `1` (otherwise), per [LSP 3.17](../bibliography.md#lsp-317) Base Protocol (`exit` notification). |
| `textDocument/didOpen`, `didChange`, `didSave`, `didClose` | Notification | Updates immutable document snapshot (`uri ↦ (version, text)`), runs incremental verification + goal inspection, updates `lastGood` on clean check (preserving prior `lastGood` on broken edits for downstream dependents!), and emits `textDocument/publishDiagnostics`. |
| `textDocument/hover`, `definition`, `completion`, `documentSymbol` | Request | Not served: method-not-found (`-32601`), as for any unknown request; the notification forms get no reply. Removed with every text-editor feature, 2026-12-20 ([ADR-26](../decisions/adr-26-no-editor-features.md)). |
| `feijoa/goals` | Custom Request | Accepts `{ textDocument: { uri } }` and returns `{ status, goals: [{ module, declaration, span, hole, dims, faces, locals, target }] }`, every open goal of the document. It takes no position; one sent is ignored. |
| `feijoa/stats` | Custom Request | Returns `{ reusedDepMods, reusedDepElabs, reusedDecls, reusedDeclElabs, checkedDecls, totalDecls }` for the most recent incremental document analysis. The two `…Elabs` counts say how many imports, and how many of the module's own declarations, were not elaborated again. They include those that were not checked again either (used by integration tests and `scripts/bench.sh` Section 4b). |

### 4.4 Incremental Prefix Reuse & Snapshot Isolation in `Server.lean`

When a document `M` changes (`didChange`):
1. Parse `M` via `parseSurfaceChars` (fast, `< 2 ms`). If parsing fails, publish the exact lex/parse diagnostic immediately and keep `M`'s previous `lastGood` snapshot untouched so downstream modules importing `M` continue working against the last valid checked interface.
2. Resolve `M`'s transitive imports from open buffers (falling back to workspace disk files, or `lastGood` when an imported module currently has an incomplete edit!). Errors raised while loading or checking an imported module are placed on that module's `import` line in `M` (or line 1 when imported indirectly) and name the failing module and its span (#103, #132).
3. **Module-prefix hit (`resolveDepsPrefix` / `checkDepsPrefix`):** If all imported dependencies `M₁, …, Mₖ` match a cached entry's exact `(depSources, fuel)` in `ServerState.modPrefixCache`, reuse their verified `(coreDeps, metaEnv, globals, checkState)` directly without re-elaborating, re-hashing, or re-checking any dependency (`checkDepsPrefix_sound`, validating at `fuel + 512` to match batch `checkSurfaceValidatedModules`). Otherwise every import is validated and kernel-checked again, but elaborated only if it changed or the entries that it sees did (`elabDepModulesMemo`). In the first check, that is every import for which no [object file](object-files.md#the-agent-server) fits.
4. **Declaration-prefix hit (`lookupDeclPrefix` / `checkDeclsIncremental`):** Compare `M.decls` against the cached `DeclCheckpoint`s checked under the same `(mod, depSources, fuel, impMods)` and span-equivalent `impSpecs` (`SurfaceImportSpecs.beqNoSpan`). Find the longest matching leading prefix `0..p-1` via total span-insensitive `SurfaceDecl.beqNoSpan` (#137, `SurfaceDecl.beqNoSpan_eq` + `checkSurfaceDeclMatches_congr`), reuse the verified `(checkState, metaEnv, globals)` at declaration `p`, and elaborate, validate (at `fuel + 512`), and kernel-check only declarations `p..end` one-by-one (`checkDeclsIncremental_allOk_sound`, preserving verified checkpoints up to the first error/hole). When the imports changed but show the same entries, no checkpoint can be reused, and the elaborations that the checkpoints hold are (`checkDeclsKnown`).
5. Run goal inspection (`inspectSurfaceDeclsGoals`) when open `?h` holes or incomplete `by { ... }` blocks are present, publishing `Information`-severity diagnostics for open holes alongside exact `Error`-severity diagnostics for type/kernel errors. A named hole that later tactics close leaves no goal: it is reported as the `Error` `UNSOLVED_HOLE` that `feijoa check` gives, unless later declarations still have open goals (#155).

### 4.5 Agent-Usable Bridges (`tools/`, Milestone `M7.6`)

Raw stdio LSP (`Content-Length` framing + interleaved `publishDiagnostics` notifications) is awkward for shell-oriented coding agents because each shell tool call exits and discards the warm in-memory `modPrefixCache`/`declPrefixCache` (`~1.2 s` cold open vs. `~7 ms` incremental tail edit). Feijoa therefore provides **zero-dependency Python 3 stdlib** agent interfaces under `tools/` wrapping a persistent `.bazel/bin/bin/feijoa lsp` worker:

| File | Role |
| --- | --- |
| `tools/feijoa_lsp_client.py` | Shared pure-stdlib `FeijoaLspSession` managing a persistent `feijoa lsp` child process: exact UTF-8 `Content-Length` framing, thread-safe request/response correlation, unsolicited `publishDiagnostics` capture, automatic mtime-based workspace disk sync (pushing `didOpen`/`didChange` for edited imported modules so cross-file edits stay live), 1-based ↔ 0-based coordinate conversion, and in-memory speculative `try_edit` without touching disk (auto-reconciling real disk state before checking other files). If the program lies in Bazel's output folder, the client passes the object files of `lib/` and `examples/` beside it with `--objects`. |
| `tools/feijoa-lsp-ctl.py` | Persistent Unix-domain-socket daemon CLI (`0o700` per-user runtime dir, idle auto-exit timeout, automatic stale-socket recovery) giving any shell-capable agent `< 10 ms` warm one-liners: `check`, `goals`, `try` (`--append` / `--replace` / `--stdin`), `status`, and `stop` (all supporting `--json`). |
| `tools/feijoa-mcp.py` | Zero-dependency **Model Context Protocol (MCP)** stdio JSON-RPC 2.0 server (auto-detecting newline-delimited JSON and `Content-Length` framing) backed by `FeijoaLspSession`, exposing 3 typed native tools to MCP-capable agents (`feijoa_check`, `feijoa_goals`, `feijoa_try_edit`) with clean EOF/SIGTERM child shutdown. |

**Agent coordinate convention:** Every line and column that `tools/feijoa-lsp-ctl.py` and `tools/feijoa-mcp.py` report is **1-based**, matching `feijoa check` diagnostics and standard line-numbered file readers, converted from LSP 0-based coordinates internally.

---

## 5. Trust Boundary Accounting (Agent-Tooling Additions)

| Component | Verified in Lean? | Allowed Lean axioms | Remaining TCB / Unverified assumptions |
| --- | --- | --- | --- |
| Hint-assisted checking (`checkSurfaceCharModulesWithHints_sound`) | **Yes** (exact 7 clauses) | `[propext, Quot.sound]` | Same TCB as the surface front end (`parseSurfaceChars`); a hint can still choose the core term at a projection, implicit argument or wildcard (#154, #225), so no command passes one |
| Incremental prefix resumption (`checkCoreModules_resume_sound`, `checkDeclPrefix_resume_sound`) | **Yes** | `[propext, Quot.sound]` | Pure `CheckState` prefix composition proved equivalent to full-signature checking |
| LSP incremental prefix checker (`Feijoa/LSP/{Server,ElabMemo,Objects,ObjectsSound,BeqSound,ElabMemoSound,Sound,CheckpointElab,Complete,DeclSpan,CompleteWarm}.lean`) | **Yes.** Soundness: `SurfaceDecl.beqNoSpan_eq`, `checkDepsPrefix_sound`, `checkDeclsIncremental_allOk_sound`, `analyzeDocument_checkedOk_sound`, `handleMessage_checkedOk_sound`, `handleRawMessage_checkedOk_sound` (#138), and `Session.inv` for every state of the running server (#612). Cold completeness: `analyzeDocument_checkedOk_complete_cold` over `checkSurfaceCharModules_coldPath` (#205). Warm completeness: `checkDeclsIncremental_warm_complete` (#416), with declaration spans ignored (#439). Kept elaborations give the same outcome as elaborating again: `elabDepModulesMemo_eq`, `checkDeclsKnown_eq`. Soundness holds whatever the object files hold. Completeness assumes that `feijoa elaborate` wrote them (`ObjectsWritten`). Then they hold what the elaborator gives (`ObjectsWritten.faithful`) and change no outcome for the imports (`checkDepsPrefix_faithful`) | `[propext, Quot.sound]` for the AST, prefix, kept-elaboration and warm-core theorems; `Classical.choice` boundary allowlist for the `String` / `JsonVal` server entry points, `Session.inv` and the #205 cold theorem. The server-level warm theorem `analyzeDocument_checkedOk_complete` uses `Classical.choice` and is not pinned | The stdio and disk loop in `Feijoa/LSP/IO.lean`: what it reads and sends, but not the state that it keeps, which is a `Session`; and the JSON formatting of `feijoa/goals` and `feijoa/stats`; Gate `[4/7]` pins the LSP entry points, which it finds by name |
| Agent CLI daemon & MCP server (`tools/feijoa*.py`) | **No** (Python stdlib client shell over `feijoa lsp`) | N/A | Interactive convenience layer only; 100% outside the soundness TCB; batch checking & extraction remain governed by `feijoa check` / `feijoa extract` |

---

## 6. Mandatory Phase 7b Negative & Adversarial Test Corpus

Per [`AGENTS.md`](../../AGENTS.md) #9, Phase 7b requires executable negative & adversarial tests in `FeijoaTests/Surface.lean`, `FeijoaTests/LSP.lean`, `scripts/test-verify-gates.sh`, and `tests/extraction.sh`:

1. **Adversarial hint tampering (Lean unit test):**
   - Supplying a tampered core `CoreModule` hint (altering a `theorem` type or transparent `def` body to a kernel-valid fake!) is **rejected** by `checkSurfaceCharModulesWithHintsStrict` (`SURFACE_STMT_MISMATCH` / `SURFACE_BODY_MISMATCH`).
2. **Transitive dependency invalidation:**
   - Editing an imported transparent `def` (changing its behavior) or an imported `theorem` invalidates the LSP `modPrefixCache` entries that depend on it.
   - Another proof in an import elaborates only that import again. Another `def` body elaborates its importers too, and a theorem that no longer holds is reported.
3. **Incremental prefix parity & soundness:**
   - Editing declaration #1 vs. middle vs. final declaration in `Server.lean` produces identical diagnostics/goals/assumptions to a fresh clean check, and breaking a declaration preserves `lastGood` for downstream modules.
4. **LSP protocol negative controls:**
   - Malformed JSON (`-32700`), unknown request method (`-32601`, also each of `hover`, `definition`, `completion` and `documentSymbol`), request before `initialize` (`-32002`), request after `shutdown` (`-32600`), invalid `Content-Length`, and `exit` before `shutdown` (exit code `1`) all conform to LSP 3.17 / JSON-RPC 2.0.
5. **Layer DAG negative control (`scripts/test-verify-gates.sh`):**
   - Planted `import Feijoa.LSP.Server` inside `Feijoa/CLI/` or `Feijoa/Frontend/` is rejected by Gate `[5/7]`.
6. **Agent bridge negative & lifecycle tests (`tests/extraction.sh`, `M7.6`):**
   - `feijoa-lsp-ctl.py`: cold check, warm `try --append` (`reusedDecls >= 50`), `goals`, the removed editor subcommands refused (exit `2`), live invalidation after editing an imported `.fj` file on disk, invalid file / bad arguments returning non-zero cleanly, and clean daemon `stop` removing the socket.
   - `feijoa-mcp.py`: full MCP JSON-RPC lifecycle (`initialize` → `tools/list` → `feijoa_check`, `feijoa_try_edit` + `feijoa_goals`, unknown tool error handling, including a removed editor tool, clean EOF child exit).

## Review hardening (2026-11-26, defects `D6`–`D9`)

The full-repository review exercised the tooling boundary. Four behaviours changed; `tests/boundaries.sh` holds the regression tests.

- **`ok` means "batch `feijoa check` would accept this file".** The server publishes an open goal (`?h`, or an unfinished `by { ... }`) as an *information* diagnostic from source `feijoa/goals`, so an editor shows it without an error marker. The Python client used to compute `ok` from error diagnostics only, so `feijoa-lsp-ctl.py check` and the MCP `feijoa_check` tool reported `ok` and exited `0` on a file that batch check rejects with `UNSOLVED_HOLE`. `diags_accepted` in `tools/feijoa_lsp_client.py` now counts open goals; the human output tags such a file `goals`, and the exit status is `1`.
- **The pinned theorem is about the checker that runs.** Gate `[4/7]` fails if `Main.lean` calls an accepting entry point that has no pinned theorem.
- **A frame without a usable length ends the session.** After a missing or malformed `Content-Length` the server cannot know where the body ends. It replies once with `-32700` and exits `1`. A body that was read in full but is not valid JSON or UTF-8 still gets an error reply and the session continues, because the stream is still in step.
- **The header reader is a pure scanner (#207).** `readHeaderLines` (`Feijoa/LSP/IO.lean`) is `readHeaderFrom` (`Feijoa/LSP/Protocol.lean`) with a byte source that reads standard input one byte at a time. Over a list of bytes, with fuel enough to reach the 16 KiB limit, `readHeaderFrom` returns exactly what `scanHeader` returns and leaves exactly the bytes `scanHeaderRest` names unread, so it checks the limit before each read (`readHeaderFrom_scanHeader`, pinned). What remains unproved is the byte source, and that the generic code behaves in `IO` as it does over a list. `parseContentLength` reads ASCII header bytes: a name compared without case after trimming the bytes `String.trimAscii` trims, and a value of decimal digits only. The scanner takes the line check as a parameter, so its pinned theorems hold for every check that accepts ASCII lines, the production one included, and use only `propext` and `Quot.sound`: the scanner and parser read a frame back to its body length (`scanHeader_lspFrameOf`, for lengths of at most 16,364 digits), a header list with no `content-length` line is an error (`parseContentLength_missing`), the scan never asks for more input past 16 KiB (`scanHeader_limit`), and one unterminated 16 KiB line is rejected as too long (`scanHeader_long_line`).
- **The daemon's default socket directory must be private.** `feijoa-lsp-ctl.py` creates it with mode `0700`, does not follow a symlink, refuses a directory owned by another user (exit `2`), and tightens the mode of a directory it owns. `--socket PATH` remains available for an explicit location.

`Feijoa/LSP/Sound.lean` (Issue #138) proves accepting-snapshot soundness for `Feijoa/LSP/Server.lean`: `analyzeDocument_checkedOk_sound` against the effective files of one call, and `handleMessage_checkedOk_sound` / `handleRawMessage_checkedOk_sound` against an existentially chosen file map (`AcceptedSnapshotSound`, not tied to the disk or overlay), and Gate `[4/7]` pins every accepting LSP entry point in `Server.lean` and `IO.lean`; batch `feijoa check` remains required before committing (`scripts/verify.sh`), since `tools/` sits outside the Lean TCB.

`Feijoa/LSP/Complete.lean` (Issue #205) proves the converse for a cold document, one whose module has no stored declaration checkpoints: the first check of the module in a server process, or one whose earlier runs all failed at its first declaration. If batch `checkSurfaceCharModules` accepts the files the server would use (`effectiveFilesFor`), with the server's fuel, then `analyzeDocument` marks the document checked (`analyzeDocument_checkedOk_complete_cold`). That theorem names the `String` server state, so it depends on `Classical.choice`; the sponsor added it to the boundary allowlist on 2026-12-18 (ADR-05), and it is pinned. Its `String`-free core is pinned within `[propext, Quot.sound]`: batch acceptance gives every step of the server's cold path (`checkSurfaceCharModules_coldPath`, `checkDeclsIncremental_complete`).

`Feijoa/LSP/CompleteWarm.lean` (Issues #416, #439) covers the warm path. The server reuses a stored checkpoint whose declaration equals the new text's up to its span (`matchDeclPrefix`), and stores reused checkpoints unchanged (`allCks := prevCks ++ newCks` in `analyzeDocument`), so after an edit that moves a reused declaration (a comment or blank line added above it, or a change of its indentation) the server resumes from a check state whose `CheckedDecl.source` spans differ from batch's. [`Feijoa/LSP/DeclSpan.lean`](../../Feijoa/LSP/DeclSpan.lean) (Issue #439) proves that checking ignores declaration spans: elaboration by construction, since `elabSurfaceDecl` elaborates the span-erased declaration and puts the span back into its `CoreDecl` and errors (`elabSurfaceDecl_respan`); core elaboration by induction over `CoreExpr` (`elabDecl_respan`); the validator, which reads spans only in errors (`checkSurfaceDeclsMatches_eraseSpans`); and the kernel, which never reads a checked declaration's source (`checkModDecls_eraseSpans`). `DeclPrefixEntryInv` records what elaboration gave each stored checkpoint (`CheckpointsElab`), so a reused checkpoint holds the state batch reaches after the same declarations, up to those spans. The pinned core `checkDeclsIncremental_warm_complete` (`[propext, Quot.sound]`) shows that `checkDeclsIncremental`, resumed from such checkpoints, accepts what batch accepts and ends in batch's globals and metadata environment, and in its check state up to source spans (`eraseStateSpans`); `analyzeDocument_checkedOk_complete` lifts it to the server with no hypothesis on the stored checkpoints beyond `ServerStateInv`, and depends on `Classical.choice`, so it is not on the boundary allowlist. Import specs that differ only in spans are covered, since the elaborator reads them with spans erased (`elabSurfaceDecl_specs_congr`).
