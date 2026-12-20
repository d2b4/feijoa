# `V3` Interactive Tooling, Revalidated Module Cache & LSP (`Feijoa/LSP/` & `Feijoa/CLI/Cache.lean`)

> **Status (2026-11-24):** **Implemented & verified (Phase 7b `M7.1`–`M7.6` concluded).** Built over the frozen `F1`–`F5c` core calculus (dependent paths, Cartesian cofibrations & Kan `com`, Tarski universes & `Glue`, `List`, `S¹`, `Susp A`, `Trunc A`, declaration-level universe polymorphism `Lvl`, and Swan's `Id` with strict `J`) with **zero modifications to `Feijoa/Syntax/`, `Feijoa/Rules/`, `Feijoa/Kernel/`, `Feijoa/Model/`, or `Feijoa/Extract/`**.

This document specifies Feijoa's **Phase 7b (`V3`)** interactive tooling and caching architecture ([ADR-16](../decisions.md#adr-16-v3-revalidated-checked-module-cache-and-incremental-lsp-architecture)):

1. **Verified incremental prefix resumption** (`checkSModules_resume_sound` and `checkDeclPrefix_resume_sound` in `Feijoa/Frontend/Resolve/Check.lean`) and **hint-assisted checking** (`checkV2CharModulesWithHints_sound` in `Feijoa/Frontend/V2/Lower.lean`, which the trusted cache of §3.3 uses; `feijoa check --cache-dir` without `--trust-cache` reads no hints, §1 item 1), all strictly within **`[propext, Quot.sound]`** and pinned in `Feijoa/Audit.lean` (audited theorems (live count in `Feijoa/Audit.lean`)).
2. **Shared total RFC 8259 JSON codec & content-addressed revalidated disk module cache** (`Feijoa/CLI/Json.lean`, `Feijoa/CLI/Cache.lean`, `.fjc` `feijoa-cache-v2` artifacts keyed by SHA-256, `feijoa check --cache-dir DIR [--strict-cache]`, `feijoa cache gc`, and the opt-in `--trust-cache` of §3.3). Without `--trust-cache` the cache changes no verdict: the check runs on the sources, and the cache only stores objects for later trusted runs.
3. **Total, zero-`partial` Language Server Protocol (`LSP 3.17`) server** (`Feijoa/LSP/{Protocol,Index,Server,IO}.lean`, with proofs in `BeqSound`, `Sound` and `Complete`, `Feijoa/LSP.lean`, `feijoa lsp`) delivering immutable document snapshots, in-memory verified prefix reuse (`8.70 ms` / `37.8×` speedup on `LoopSpace.fj`, `7.16 ms` / `162.6×` speedup on `Identity.fj`), last-known-good downstream preservation, live diagnostics, hover (signatures, assumptions, and cubical goals-at-cursor), go-to-definition, document symbols, completion, and the custom `feijoa/goals` and `feijoa/stats` queries.

---

## 1. Design Principles & Non-Negotiable Trust Invariants

1. **The cache cannot make a verified check accept:**
   `feijoa check --cache-dir DIR` without `--trust-cache` runs `checkV2Files` on the sources and reads no object as a hint. It accepts only what the uncached check accepts, with the same report, covered by `checkV2Files_sound`; its rejections are the uncached ones, except that `--strict-cache` turns a malformed or disagreeing object into `CACHE_TAMPERED`. The comparison runs only when the sources are accepted: an object whose `v1Source` differs from the `V1` the run verified is then rewritten, or reported under `--strict-cache` (§3.1). A rejected check writes and rewrites nothing, so a forged object survives it, and a later `--trust-cache` run may trust it (§3.3). Gate `[4/7]` fails if `Main.lean` names a hinted checker (any function whose name contains `WithHints`).
   Until 2026-12-04 this path passed the objects as hints to `checkV2CharModulesWithHints`, which skips elaboration but re-runs `Validate.lean` and the kernel. Its theorem, `checkV2CharModulesWithHints_sound`, is true, but its conclusion `V2ModsMatch` lets the `V1` side be anything the kernel accepts at a structure projection (#154), an implicit argument or a wildcard (#225). Forged objects used that to make sources check that batch rejects, including a false theorem with `assumptions: []`.
   **The one exception is opt-in:** `feijoa check --cache-dir DIR --trust-cache` counts matching cached modules as checked without either check. No soundness theorem covers such a run, and its output names every module it trusted (§3.3).
2. **Verified in-memory incremental prefix reuse (`feijoa lsp`):**
   Inside a long-lived `feijoa lsp` process, the server retains the actual in-memory Lean `CheckState` (`sig`, `syms`, `ledger`, `revDecls`, `nextId`), `V2MetaEnv`, and `List GlobalInfo` produced by prior runs of `checkModList` / `checkDeclList` in the same process. Resuming from a verified prefix (`checkSModules_resume_sound` / `checkDeclPrefix_resume_sound`) avoids re-checking unchanged imported modules (`Prelude.fj`, `UniversePoly.fj`) and unchanged leading declarations of the edited buffer—cutting tail-edit latency on 80–100-declaration files (`LoopSpace.fj`, `Identity.fj`) to interactive speeds while remaining backed by Lean soundness theorems.
3. **Total code across all mainline layers (ADR-04, Gate `[5/7]`):**
   Every module under `Feijoa/CLI/` and `Feijoa/LSP/` obeys `scripts/verify.sh` Gate `[5/7]`: zero `partial`, `unsafe`, `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `csimp`, or `opaque`. Pure JSON parsing uses explicit fuel; the stdio server loop in `Feijoa/LSP/IO.lean` uses Lean's total `IO` `repeat` loop (`forIn Lean.Loop.mk`).
4. **Strict DAG placement (Gate `[5/7]`):**
   `LSP` sits strictly above `CLI`:
   ```text
   LSP -> { Syntax, Rules, Kernel, Frontend, Extract, CLI, LSP }
   ```
   No lower layer (`Syntax`, `Rules`, `Kernel`, `Model`, `Extract`, `Frontend`, `CLI`) may import `Feijoa.LSP`. Enforced mechanically by `scripts/verify.sh` Gate `[5/7]` and negative-control self-tests in `scripts/test-verify-gates.sh`.
5. **Non-goals for Phase 7b:**
   Hosted CI workflows, release packaging binaries, repository licensing, general typeclass search, and disk-cached kernel proofs that skip re-checking remain explicitly out of scope for Phase 7b. (Skipping re-checking arrived later, opt-in only, as `--trust-cache`: §3.3, issue #57.)

---

## 2. Verified Incremental Core (`Resolve.lean` & `V2/Lower.lean`)

### 2.1 Hint-Assisted Verified `V2` Checking (`Feijoa/Frontend/V2/Lower.lean`)

```lean
/-- Per-module elaboration hint map supplying optional cached canonical `V1` `SModule`s. -/
abbrev V1ModuleHints := ModName → Option SModule

def elabV2ModulesWithHints (fuel : Nat) (hints : V1ModuleHints) (mods : List V2Module) :
    Except V2ElabErr (List SModule)

def checkV2CharModulesWithHints (files : ModName → Option (List Char)) (hints : V1ModuleHints)
    (root : ModName) (fuel : Nat) : Except V2FrontErr CheckV2Report
```

Only the trusted cache (§3.3) calls these today; see §1 item 1 for why the verified cached check does not.

- When `hints m.name = some cachedV1`, `elabV2ModulesWithHints` skips `elabV2Module` for `m` (updating `GlobalInfo` from the validated signature or falling back to `elabV2Module` on any structural mismatch) and passes the resulting `List SModule` straight through `checkV2ValidatedModules` (`checkV2ModsMatches` + verified `checkSModules`).
- **`checkV2CharModulesWithHints_sound` (`[propext, Quot.sound]`, pinned in `Feijoa/Audit.lean`):** Proves the same 7 clauses as `checkV2CharModules_sound` for any `hints : ModName → Option SModule`. A hint cannot bring in an ill-typed declaration or a statement whose skeleton differs from the source. It can choose any kernel-accepted `V1` term where `V2ModsMatch` leaves one free: a projection's structure (#154), an implicit argument or a wildcard (#225). So this theorem does not say that a hinted check accepts only what batch accepts.

### 2.2 Verified Prefix Resumption (`Feijoa/Frontend/Resolve/Check.lean`)

`Resolve.lean` checks declarations sequentially via `checkModDecls` / `checkModList` threading `CheckState` (`sig`, `syms`, `ledger`, `revDecls`, `nextId`) with invariant `StateInv mods st`. Exposing:

- Public `initCheckState`, `reportOfCheckState`, `checkModDeclsTrace` (`checkModDeclsTrace_end_eq`), `checkSModulesFrom`, and `checkDeclPrefixFrom`,
- **`checkSModules_resume_sound` (`[propext, Quot.sound]`, pinned in `Feijoa/Audit.lean`):** If checking a prefix `pref : List SModule` succeeds yielding `st₁`, and resuming `checkSModulesFrom pref suffix st₁ fuel` succeeds yielding `report`, then `checkSModules (pref ++ suffix) fuel = .ok report` with `SigWf report.sig`, exact 1-to-1 declaration coverage of `allSourceDecls (pref ++ suffix)`, `ElaboratesDecl`, and `AssumptionsSound`!
- **`checkDeclPrefix_resume_sound` (`[propext, Quot.sound]`, pinned in `Feijoa/Audit.lean`):** For a module `m` whose declarations split as `m.decls = prefDecls ++ tailDecls`, checking `deps` into `stDeps`, checking `prefDecls` into `stDecls`, and resuming `checkDeclPrefixFrom deps m prefDecls tailDecls stDecls fuel` yields the exact same `CheckCharReport` (`SigWf`, `ElaboratesDecl`, `AssumptionsSound`, exact `allSourceDecls` coverage) as checking `deps ++ [m]` from scratch!

---

## 3. Revalidated Disk Module Cache (`Feijoa/CLI/Cache.lean`)

### 3.1 Content-Addressed Store (`feijoa-cache-v2`, issue #57)

A module's **key** is the SHA-256 of its cache inputs, one line each (`computeModuleKey`):

```text
schema=feijoa-cache-v2
mode=v2
fuel=<--fuel>
checker=<SHA-256 of the feijoa binary>
module=<Mod.Name>
source=<SHA-256 of the module's source bytes>
import=<Imported.Mod>:<its key>        (one line per direct import, in import order)
```

Each line ends with a newline, and no value contains one, so the encoding is unambiguous. Because
an import line carries the imported module's key, the keys form a Merkle tree: a change to any
character of any transitive import changes the key of every module above it. The checker identity
is the SHA-256 of the running binary, so a rebuilt or upgraded checker never reuses another
build's artifacts. Hashing the 11 MB binary takes a few tenths of a second in pure Lean, so the
digest is memoised in `<cache-dir>/checkers/`, under a name derived from the binary's path, size
and modification time.

The artifact of key `k` is stored at `<cache-dir>/objects/<k[0:2]>/<k>.fjc`:

```json
{
  "schemaVersion": "feijoa-cache-v2",
  "mode": "v2",
  "moduleName": "V2.LoopSpace",
  "fuel": 1024,
  "checkerId": "30fd9b25…e33d",
  "sourceHash": "578e72f0…3f52",
  "imports": [
    { "module": "Foundations.Prelude", "key": "9da34593…5ebe9" }
  ],
  "key": "842bfe46…77487",
  "v1Source": "module V2.LoopSpace\n\nimport Foundations.Prelude\n…",
  "declarations": [
    { "name": "cInt", "kind": "def", "levelParams": [], "declId": 56, "line": 10, "col": 1, "assumptions": [] }
  ],
  "payloadHash": "a08e0ee4…2d33"
}
```

(Digests shortened here; each is 64 lowercase hex digits.)

- **Coexisting versions.** Objects are named by content, so the artifacts of several versions of a
  module sit side by side. Switching branches or worktrees and back hits the old objects again;
  nothing is overwritten except an object found to be corrupt.
- **Integrity.** `payloadHash` is the SHA-256 of the artifact's compact JSON rendering without
  `payloadHash` (the renderer in `Feijoa/CLI/Json.lean`; byte-for-byte Python's
  `json.dumps(…, separators=(",", ":"), ensure_ascii=False)` with the fields in the order above).
  An object at key `k` that cannot be read or parsed, whose recorded fields disagree with the
  inputs of `k`, or whose payload hash does not match, is **tampered**: it is never used as a hint.
- **Atomic writes.** Each object is written to `<k>.fjc.tmp-<pid>` in its directory and renamed
  into place, so a concurrent reader sees no object or a whole one.
- **Not read by a verified check.** None of this enters the trust base. The payload hash detects
  corruption. Without `--trust-cache` the check runs on the sources and reads no object as a hint;
  an object whose `v1Source` differs from the `V1` the run verified is rewritten, or reported as
  `CACHE_TAMPERED` under `--strict-cache`, as is a malformed object or one whose payload hash or
  key inputs do not match (§1 item 1). The opt-in `--trust-cache` (§3.3) is the one reader.

`feijoa-cache-v1` files (`<cache-dir>/<Mod.Name>.fjc`, 64-bit FNV-1a fingerprints) are no longer
read; `feijoa cache gc` removes them.

### 3.2 CLI Flags & Behavior

```sh
feijoa check [--cache-dir DIR] [--strict-cache] [--v1-strict] [--emit-v1] [--goals] [--fuel N] [--max-imports N] [--json] [--root DIR]... <file.fj>
feijoa cache gc --cache-dir DIR [--max-age-days N] [--json]
```

- **`--cache-dir DIR` (opt-in):**
  1. Loads the reachable module graph and computes every module's key in topological order.
  2. For each module whose object exists, matches its key and payload hash, and whose `v1Source`
     parses via verified `parseChars`: supplies the cached `V1` module as a hint to
     `checkV2CharModulesWithHintsStrict` (skipping `V2` elaboration while **always** running the
     verified `checkV2ModsMatches` + `checkSModules`).
  3. On a cache miss: falls back to normal `V2` elaboration and verification, and writes the
     missed module's object on success (already-hit objects are not rewritten unless stale). A
     module whose printed `V1` does not parse back gets no object and a `CACHE_WRITE_FAILED`
     warning (#150).
  4. If an object at key `k` is unreadable or malformed JSON, fails the integrity check, or a hint
     fails `Validate.lean` or kernel checking (indicating **on-disk cache corruption or tampering**):
     - Under `--strict-cache`: fails with exit `1` and structured diagnostic stage `cache`, code
       **`CACHE_TAMPERED`**.
     - Otherwise: discards the hint, re-elaborates and re-checks from source, and rewrites the
       object only if the source checks.
  5. Hit objects last written more than a day ago are rewritten unchanged, so an object's age is
     the time since it was last used, to within a day.
- `--strict-cache` without `--cache-dir` fails with exit `2` (`USAGE_ERROR`).
- **`feijoa cache gc`** removes objects, temporary files (`.fjc.tmp-*`, `.clock-*`, `.id.tmp-*`),
  and checker memos last written at least `N` days ago (default `30`; `0` empties the store),
  every `feijoa-cache-v1` file, and emptied shard directories, and reports the counts
  (`removedObjects`, `keptObjects`, `removedTemporary`, `removedLegacy`, `removedCheckerMemos`
  under `--json`). A missing `DIR` is an empty store; a non-directory `DIR` fails with exit `2`
  (`IO_ERROR`). A removed object costs one cold elaboration the next time it is needed.

### 3.3 Trusted Cache (`--trust-cache`, opt-in, issue #57)

```sh
feijoa check --cache-dir DIR --trust-cache [--strict-cache] [--json] [--root DIR]... <file.fj>
```

Under `--trust-cache`, a module whose object matches its key (§3.1), and all of whose imports are
also trusted, counts as checked: neither the validator nor the kernel runs on it
(`trustedModulePaths` in `Feijoa/CLI/Cache.lean`, `checkV2FilesTrusted` in `Feijoa/CLI/Trust.lean`).
Every other module is elaborated from its source, then validated and kernel-checked as usual, in the same order: since 2026-12-04 only trusted modules take their `V1` from the cache (issues #154, #225). For a trusted
module the checker still rebuilds what later modules need: the validator's environment entries
from the module's `V2` declarations (`assumeV2ModEnv`), and the kernel state by resolving each
cached `V1` declaration and recording it without `checkDecl` (`assumeOneDecl`). The module header
(name and imports) and the number of declarations must still agree with the source; if they do
not, the trusted run fails (see below). Nothing else about a trusted object is compared with the
source.

**What is proved.** There is no soundness theorem for a trusted run: a trusted module is not
checked, so whatever its object holds is accepted. Two pinned theorems say that skipping is the
only difference:
- `CLI.checkV2FilesTrusted_agrees`: whenever the hinted checker (`checkV2FilesWithHintsStrict`,
  covered by `checkV2FilesWithHintsStrict_sound`) accepts the input with the same hints, the
  trusted checker returns exactly the same report, whatever is trusted;
- `CLI.checkV2FilesTrusted_untrusted`: with nothing trusted, it *is* the hinted checker.

Neither relates a trusted run to `checkV2Files`, which the verified cached check runs since
2026-12-04 (§1 item 1). The hinted checker can accept what `checkV2Files` rejects when the hints
are forged (#154, #225); within the trust model below, the objects are not forged.

The `Char`-level versions `CLI.checkV2CharModulesTrusted_{agrees,untrusted}` hold within
`[propext, Quot.sound]`. The assumption a trusted run adds is that each trusted object records an earlier full check, by this same binary, of the same source, imports and `--fuel` (the key covers all four), and that the checker would accept the module again in the current import graph, where declaration ids may be numbered differently. This is the trust model of Lean's `.olean` files. Write access to the cache gives nothing that write access to the binary or the sources does not, so what can go wrong is a bug, not an attacker: the agreement theorems cover the trusted path itself, and the library-wide comparison (research log, 2026-11-30) covers the rest.

**Rules.**
- **Opt-in only.** It is never the default. It requires `--cache-dir` and is refused with
  `--emit-v1` or `--emit-v1-dir` (emitted `V1` is evidence to re-check, and a trusted module's
  would not have been checked). `feijoa extract` does not accept it.
- **A rejection never rests on the cache.** If the trusted run fails for any reason, its result
  is discarded and the verified cached check of §3.2 decides. That check reports the same
  diagnostic a run without any cache gives, or heals or reports a tampered object. A rejection
  therefore costs a full verified check.
- **Labelled.** The human report's first line says how many modules were checked and names the
  trusted ones: `ok: checked 1 of 25 module(s), …; trusted from the cache without checking
  (--trust-cache): …`. Each trusted declaration ends in `[trusted]`. `--json` adds
  `"trustedModules"`: `[]` means nothing was trusted, and the field is absent without the flag.
- **Nothing is trusted** for a checker that could not hash its own binary
  (`unidentified-checker`), since its keys would then not tell one build from another.
- **`--strict-cache` still applies first.** A malformed, unreadable or mismatching object is
  `CACHE_TAMPERED` before anything is trusted.
- **Local only (owner decision).** Objects are not shared across machines. Sharing would need
  signed provenance and is a separate decision.
- **Never behind a reported verdict.** Gate `[5/7]` fails if `scripts/verify.sh`,
  `scripts/verify-lib.sh`, `scripts/verify_lib.py` or `tools/*.py` mention the flag;
  `scripts/test-verify-gates.sh` holds the negative controls.

**Measured** (container, median of 5; "edited root" adds one declaration to the root, so that
module is checked and its imports are trusted):

| File (modules) | No cache | Verified cache, all hits | Trusted, all hits | Edited root, verified | Edited root, trusted |
| --- | ---: | ---: | ---: | ---: | ---: |
| `SyntheticHomotopy/Syllepsis.fj` (4) | `4.92 s` | `3.72 s` | `0.23 s` | `4.41 s` | `3.10 s` |
| `Numbers/RationalsOrderedField.fj` (25) | `1.46 s` | `1.03 s` | `0.50 s` | `1.16 s` | `0.66 s` |
| `examples/v2/Identity.fj` (2) | `112 ms` | `59 ms` | `33 ms` | `128 ms` | `118 ms` |

A trusted run still parses every source, hashes it, and loads, verifies the payload hash of, and
parses each object. That is most of the `0.50 s` on the 25-module chain.

These were measured on 2026-11-30, when the verified cache still read hints. Since 2026-12-04 it
checks the sources, so a warm verified check costs more than an uncached one: on
`RationalsOrderedField.fj`, three runs each, `1.26–1.31 s` uncached, `1.52–1.66 s` warm verified and
`0.34–0.42 s` trusted; on `lib/Lib.fj`, `7.0–7.1 s`, `7.4–7.9 s` and `0.83–0.94 s`.

---

## 4. Language Server Protocol (`Feijoa/LSP/`, `feijoa lsp`)

### 4.1 CLI Entry Point

```sh
feijoa lsp [--root DIR]... [--fuel N] [--max-imports N]
```

Communicates over `stdin`/`stdout` using standard **LSP 3.17 JSON-RPC 2.0** (`Content-Length: N\r\n\r\n<body>`). All protocol diagnostics and internal errors stay strictly off `stdout` (using `stderr` only for CLI usage errors).

Import ambiguity across `--root` directories is resolved **per document**, matching batch `feijoa check` (Option 1 of `#221`): `feijoa lsp` starts without scanning unimported `--root` files and resolves each opened or edited document's transitive imports through the shared pure `Feijoa.CLI.loadTransitiveImportsFrom` + `resolveImport` engine (`loadTransitiveImportsFrom_{unreached_congr,ambiguous_head,batch_lsp_agrees}`, `[propext, Quot.sound]`, pinned in `Feijoa/Audit.lean`). If two roots offer different files for a module that an open document's import graph reaches, `recordPreCheckDiagnostic` publishes `AMBIGUOUS_MODULE` on that document while leaving documents that do not reach the module unaffected.

### 4.2 Module Decomposition (`Feijoa/CLI/Json.lean` & `Feijoa/LSP/`)

| Module | Responsibility |
| --- | --- |
| `Feijoa/CLI/Json.lean` | Shared total fuel-bounded RFC 8259 JSON AST (`JsonVal`), parser (`parseJson`), object lookup helpers, and renderer (used by both `.fjc` cache and LSP JSON-RPC) |
| `Feijoa/LSP/Protocol.lean` | `Content-Length` frame encoder/decoder, LSP 3.17 data types (`LspPos`, `LspRange`, `LspLocation`, `LspDiagnostic`, `LspDocSymbol`, `LspCompletionItem`), `file://` URI codecs, JSON-RPC 2.0 request/response/error builders |
| `Feijoa/LSP/Index.lean` | Symbol & hover index over `V2Module` + optional `CheckCharReport` + `List DisplayGoal`; identifier-at-cursor extraction; `hover` (incl. goal-at-cursor), `definition`, `documentSymbol`, `completion`, and `feijoa/goals` |
| `Feijoa/LSP/Server.lean` | Pure stateful LSP state machine (`ServerState` → `handleMessage : WorkspaceDiskMap → ServerState → JsonVal → ServerState × List JsonVal`); immutable document snapshots; in-memory verified prefix cache (`modPrefixCache`, `declPrefixCache` keyed on exact `depSources`); last-known-good downstream snapshot preservation (`lastGood`) |
| `Feijoa/LSP/IO.lean` | Thin total stdio transport loop (`runLspServer` via `repeat do`), `file://` URI ↔ filesystem path resolution, bounded workspace `.fj` disk scanner for unopened imported modules |
| `Feijoa/LSP/BeqSound.lean` | Constructive (`[propext, Quot.sound]` max) structural-equality soundness for `V2Tactic.beq`, `V2Expr.beq`, `V2Decl.beqNoSpan_eq`, and `V2ImportSpecs.beqNoSpan_eq` (Issue #138) |
| `Feijoa/LSP/Sound.lean` | Soundness of `checkV2DeclMatches_congr`, `checkDepsPrefix_sound`, `checkDeclsIncremental_allOk_sound`, `ServerStateInv`, `recordPreCheckDiagnostic_preserves_inv`, `analyzeDocument_checkedOk_sound`, `handleMessage_checkedOk_sound`, and `handleRawMessage_checkedOk_sound` (Issue #138) |
| `Feijoa/LSP/CheckpointElab.lean` | `CheckpointsElab` (what elaboration gave each stored checkpoint, part of `DeclPrefixEntryInv`), `checkDeclsIncremental_elab`, and `elabV2Decl_specs_congr` (a successful elaboration depends on import specs only up to spans) (Issue #416) |
| `Feijoa/LSP/Complete.lean` | Cold completeness of the checked verdict: `checkDeclsIncremental_complete` and `checkV2CharModules_coldPath` (`[propext, Quot.sound]`, pinned) and `analyzeDocument_checkedOk_complete_cold` (`Classical.choice` boundary allowlist, pinned) (Issue #205) |
| `Feijoa/LSP/CompleteWarm.lean` | Warm completeness: `checkDeclsIncremental_warm_complete` (`[propext, Quot.sound]`, pinned) and `analyzeDocument_checkedOk_complete` (`Classical.choice`, not pinned) (Issue #416) |
| `Feijoa/LSP.lean` | Thin re-export barrel |

### 4.3 Supported LSP Methods & Capabilities

| Method | Kind | Behavior |
| --- | --- | --- |
| `initialize` | Request | Negotiates server capabilities (`textDocumentSync: Full (1)`, `hoverProvider`, `definitionProvider`, `documentSymbolProvider`, `completionProvider`, `feijoaGoalsProvider: true`) and server info (`name: "feijoa"`, `version: "0.7-F5c"`). |
| `initialized` | Notification | Transitions lifecycle to ready. |
| `shutdown` / `exit` | Request / Notif | Marks server shut down (`shutdown` returns `null`); `exit` terminates cleanly with code `0` (if shut down) or `1` (otherwise), per [LSP 3.17](../bibliography.md#lsp-317) Base Protocol (`exit` notification). |
| `textDocument/didOpen`, `didChange`, `didSave`, `didClose` | Notification | Updates immutable document snapshot (`uri ↦ (version, text)`), runs incremental verification + goal inspection, updates `lastGood` on clean check (preserving prior `lastGood` on broken edits for downstream dependents!), and emits `textDocument/publishDiagnostics`. |
| `textDocument/hover` | Request | On a declaration name or reference: renders Markdown code block with declaration kind, level parameters, signature type, and `assumptions: [...]`. On a field of a postfix projection, `x.field`, `(e).field` or any segment after the first of a chain `x.a.b` (#119): the projection the checker chose, read from the check report. After `)` and `.`, even across spaces or a line break, the field is never read as a declaration of the same name. Otherwise a name is read from its line, with its segments joined by adjacent `.`, so `x .f` and a `.f` that starts a line are read on their own, as on a binder (`PathP (i . A)`). The enclosing declaration must have checked in the current text and refer to exactly one projection `S_field` of a direct field `field` (own or a parent's `toP`). An inherited field resolves to the parent's projection. No projection when the declaration has not checked (it, or an earlier declaration, has an error, or the text has a parse error), when it uses two projections named `…_field`, when an imported module's index no longer has a projection the check referred to, when a section item (`section`, `universe`, `variable`, `include`) lies between the declaration's start and the cursor (#109), or when `x` is the document's module, an import or an alias (then `x.field` is a qualified name; in `M.x.field`, with `M` the longest such prefix, as the checker reads it, the cursor on `x` gives `M.x`, and on `M` no answer). On a one-segment name, other than a `?hole` and the field after `(e).`, that the enclosing declaration may bind anywhere in its text (`DeclEntry.mayBind`: a parameter, a section variable the declaration takes, a binder in its type or body, or a name `cases` or `induction` may generate from a bound stem): no answer, never the declaration or method of that name (#415, [`resolveNameAt_boundNames_none`](../../Feijoa/LSP/Index/Shadow.lean)). The index has no binder scopes, so the rule is declaration-wide: a name that only an inner `fun` or `let` binds gets no answer even outside that binder, while a qualified name such as `M.x` still answers. On a method `f` (ADR-19 rule 3, #399): the projection `S_f` the checker read it as, only when no declaration named `f` is visible, exactly one structure `S` of the document's module or an import declares the field `f`, and the enclosing declaration checked in the current text, refers to `S_f`, is not named `f` and binds no `f` anywhere, nor a name `cases` or `induction` may generate from the stem of `f` (`a`, `b`, `h`, `ih`, `i`), nor a name starting with `_`. The index has no binder scopes, so a name bound anywhere in the declaration gets no answer rather than a possibly wrong one. On/inside a `?h` hole or `by { ... }` tactic block with open goals: renders the live cubical goal context (`dims`, `faces`, `locals`, `|- target`). |
| `textDocument/definition` | Request | Resolves unqualified and qualified (`Mod.name`) references at cursor to the target declaration's identifier `(uri, range)` within the current document and its own resolved imports (or the `structure` name for `S_mk`), returning `null` on unimported modules, open buffers from other roots, or ambiguous unqualified imports (#142, #158). A field or parent projection (`x.field`, `x.toP`, or direct `S_field`) resolves to the field's name in its `structure`, or the parent structure's identifier in `extends P` (#161). A method `f` resolves, under the conditions of `hover`, to the field `f` in its `structure` (#399). A one-segment name that the enclosing declaration may bind gives `null`, as in `hover` (#415). |
| `textDocument/completion` | Request | Suggests visible local declarations, declarations from the current document's own resolved imports, `V2` cubical keywords, and batch tactics inside `by { ... }` (#158). |
| `textDocument/documentSymbol` | Request | Returns all declarations in the document (`def`, `theorem`, `opaque`, `axiom`) with LSP `SymbolKind`, full declaration `range`, and identifier `selectionRange` (#161). A found selection is always one identifier token at or after the token where the declaration starts (`declSelFind_ident`, pinned in `Feijoa/Audit.lean`, #206); when no token names the declaration, for example in an index built from text that does not lex, `selectionRange` is the whole declaration `range`. |
| `feijoa/goals` | Custom Request | Accepts `{ textDocument: { uri }, position?: { line, character } }` and returns `{ status, goals: [{ module, declaration, span, hole, dims, faces, locals, target }] }` (all document goals, or filtered/ranked to the enclosing declaration & nearest hole when `position` is supplied). |
| `feijoa/stats` | Custom Request | Returns `{ reusedDepMods, reusedDecls, checkedDecls, totalDecls }` for the most recent incremental document analysis (used by integration tests and `scripts/bench.sh` Section 4b). |

### 4.4 Incremental Prefix Reuse & Snapshot Isolation in `Server.lean`

When a document `M` changes (`didChange`):
1. Parse `M` via `parseV2Chars` (fast, `< 2 ms`). If parsing fails, publish the exact lex/parse diagnostic immediately and keep `M`'s previous `lastGood` snapshot untouched so downstream modules importing `M` continue working against the last valid checked interface.
2. Resolve `M`'s transitive imports from open buffers (falling back to workspace disk files, or `lastGood` when an imported module currently has an incomplete edit!). Errors raised while loading or checking an imported module are placed on that module's `import` line in `M` (or line 1 when imported indirectly) and name the failing module and its span (#103, #132).
3. **Module-prefix hit (`resolveDepsPrefix` / `checkDepsPrefix`):** If all imported dependencies `M₁, …, Mₖ` match a cached entry's exact `(depSources, fuel)` in `ServerState.modPrefixCache`, reuse their verified `(v1Deps, metaEnv, globals, checkState)` directly without re-elaborating, re-hashing, or re-checking any dependency (`checkDepsPrefix_sound`, validating at `fuel + 512` to match batch `checkV2ValidatedModules`).
4. **Declaration-prefix hit (`lookupDeclPrefix` / `checkDeclsIncremental`):** Compare `M.decls` against the cached `DeclCheckpoint`s checked under the same `(mod, depSources, fuel, impMods)` and span-equivalent `impSpecs` (`V2ImportSpecs.beqNoSpan`). Find the longest matching leading prefix `0..p-1` via total span-insensitive `V2Decl.beqNoSpan` (#137, `V2Decl.beqNoSpan_eq` + `checkV2DeclMatches_congr`), reuse the verified `(checkState, metaEnv, globals)` at declaration `p`, and elaborate, validate (at `fuel + 512`), and kernel-check only declarations `p..end` one-by-one (`checkDeclsIncremental_allOk_sound`, preserving verified checkpoints up to the first error/hole).
5. Run goal inspection (`inspectV2DeclsGoals`) when open `?h` holes or incomplete `by { ... }` blocks are present, publishing `Information`-severity diagnostics for open holes alongside exact `Error`-severity diagnostics for type/kernel errors. A named hole that later tactics close leaves no goal: it is reported as the `Error` `UNSOLVED_HOLE` that `feijoa check` gives, unless later declarations still have open goals (#155).

### 4.5 Agent-Usable Bridges (`tools/`, Milestone `M7.6`)

Raw stdio LSP (`Content-Length` framing + interleaved `publishDiagnostics` notifications) is awkward for shell-oriented coding agents because each shell tool call exits and discards the warm in-memory `modPrefixCache`/`declPrefixCache` (`~1.2 s` cold open vs. `~7 ms` incremental tail edit). Feijoa therefore provides **zero-dependency Python 3 stdlib** agent interfaces under `tools/` wrapping a persistent `.lake/build/bin/feijoa lsp` worker:

| File | Role |
| --- | --- |
| `tools/feijoa_lsp_client.py` | Shared pure-stdlib `FeijoaLspSession` managing a persistent `feijoa lsp` child process: exact UTF-8 `Content-Length` framing, thread-safe request/response correlation, unsolicited `publishDiagnostics` capture, automatic mtime-based workspace disk sync (pushing `didOpen`/`didChange` for edited imported modules so cross-file edits stay live), 1-based ↔ 0-based coordinate conversion, and in-memory speculative `try_edit` without touching disk (auto-reconciling real disk state before checking other files). |
| `tools/feijoa-lsp-ctl.py` | Persistent Unix-domain-socket daemon CLI (`0o700` per-user runtime dir, idle auto-exit timeout, automatic stale-socket recovery) giving any shell-capable agent `< 10 ms` warm one-liners: `check`, `goals`, `hover`, `def`, `symbols`, `complete`, `try` (`--append` / `--replace` / `--stdin`), `status`, and `stop` (all supporting `--json`, 1-based line/column arguments). |
| `tools/feijoa-mcp.py` | Zero-dependency **Model Context Protocol (MCP)** stdio JSON-RPC 2.0 server (auto-detecting newline-delimited JSON and `Content-Length` framing) backed by `FeijoaLspSession`, exposing 7 typed native tools to MCP-capable agents (`feijoa_check`, `feijoa_goals`, `feijoa_hover`, `feijoa_definition`, `feijoa_symbols`, `feijoa_complete`, `feijoa_try_edit`) with clean EOF/SIGTERM child shutdown. |

**Agent coordinate convention:** Every command in `tools/feijoa-lsp-ctl.py` and every tool parameter/response in `tools/feijoa-mcp.py` uses **1-based `line` and 1-based `column`** matching `feijoa check` diagnostics and standard line-numbered file readers, converting to/from LSP 0-based coordinates internally.

---

## 5. Trust Boundary Accounting (`V3` Additions)

| Component | Verified in Lean? | Allowed Lean axioms | Remaining TCB / Unverified assumptions |
| --- | --- | --- | --- |
| Hint-assisted `V2` checking (`checkV2CharModulesWithHints_sound`) | **Yes** (exact 7 clauses) | `[propext, Quot.sound]` | Same TCB as `V2` (`parseV2Chars`); a hint can still choose the `V1` term at a projection, implicit argument or wildcard (#154, #225), so the verified `--cache-dir` check passes none |
| Incremental prefix resumption (`checkSModules_resume_sound`, `checkDeclPrefix_resume_sound`) | **Yes** | `[propext, Quot.sound]` | Pure `CheckState` prefix composition proved equivalent to full-signature checking |
| Trusted-cache checker (`--trust-cache`, `Feijoa/CLI/Trust.lean`) | **No soundness theorem by design**; agreement with the hinted checker proved (`CLI.checkV2FilesTrusted_{agrees,untrusted}`) | `[propext, Quot.sound]` for the `Char`-level theorems; the `String` wrappers are on the `Classical.choice` boundary allowlist | Opt-in only. The modules in `trustedModules` are assumed to have been checked by an earlier run of the same binary on the same inputs (§3.3) |
| Disk `.fjc` cache codec & SHA-256 keys (`Feijoa/CLI/Cache.lean`, `Feijoa/CLI/Sha256.lean`) | **Yes** (`parseJson_render`, `CacheArtifact.parse?_render`, `artifactMismatch_buildCacheArtifacts`, `trustedModulePaths_spec`, issue #139) | `Classical.choice` boundary allowlist (UTF-8 `String`) | Batch `--cache-dir` always re-runs verified `checkV2ValidatedModules` (`V2ModsMatch` + `SigWf`) |
| LSP incremental prefix checker (`Feijoa/LSP/{Server,BeqSound,Sound,Complete}.lean`) | **Yes** (`V2Decl.beqNoSpan_eq`, `checkDepsPrefix_sound`, `checkDeclsIncremental_allOk_sound`, `analyzeDocument_checkedOk_sound`, `handleMessage_checkedOk_sound`, `handleRawMessage_checkedOk_sound`, issue #138; cold completeness `analyzeDocument_checkedOk_complete_cold` over `checkV2CharModules_coldPath`, issue #205) | `[propext, Quot.sound]` for AST/prefix theorems; `Classical.choice` boundary allowlist for UTF-8 `String` / `JsonVal` server entry points, including the #205 `analyzeDocument` cold completeness theorem | Stdio framing/disk loop in `Feijoa/LSP/IO.lean` and interactive query formatting (`hover`, `definition`, `completion`); Gate `[4/7]` pins all accepting LSP entry points |
| Agent CLI daemon & MCP server (`tools/feijoa*.py`) | **No** (Python stdlib client shell over `feijoa lsp`) | N/A | Interactive convenience layer only; 100% outside the soundness TCB; batch checking & extraction remain governed by `feijoa check` / `feijoa extract` |

---

## 6. Mandatory Phase 7b Negative & Adversarial Test Corpus

Per [`AGENTS.md`](../../AGENTS.md) #9, Phase 7b requires executable negative & adversarial tests in `FeijoaTests/V2.lean`, `FeijoaTests/LSP.lean`, `scripts/test-verify-gates.sh`, and `tests/extraction.sh`:

1. **Adversarial cache hint tampering (Lean unit test + CLI integration test):**
   - Supplying a tampered `V1` `SModule` hint (altering a `theorem` type or transparent `def` body to a kernel-valid fake!) is **rejected** by `checkV2CharModulesWithHints` (`V2_STMT_MISMATCH` / `V2_BODY_MISMATCH`).
   - Mutating `v1Source` inside a `.fjc` file on disk, with or without recomputing `payloadHash`, is rejected with exit `1` (`CACHE_TAMPERED`) under `--strict-cache` and safely re-elaborated/healed under default `--cache-dir`.
2. **Transitive dependency invalidation:**
   - Editing an imported transparent `def` (changing its behavior) or an imported `theorem` invalidates all downstream `.fjc` artifacts and LSP `modPrefixCache` entries cleanly.
3. **Malformed & incompatible cache files:**
   - Truncated JSON, invalid UTF-8, wrong `schemaVersion`, or a recorded field that disagrees with the key in `.fjc` never crash `feijoa check --cache-dir`: by default they are a clean miss and the object is rebuilt; under `--strict-cache` they fail with `CACHE_TAMPERED`, since an object at its content address cannot be a stale version.
4. **Incremental prefix parity & soundness:**
   - Editing declaration #1 vs. middle vs. final declaration in `Server.lean` produces identical diagnostics/goals/assumptions to a fresh clean check, and breaking a declaration preserves `lastGood` for downstream modules.
5. **LSP protocol negative controls:**
   - Malformed JSON (`-32700`), unknown request method (`-32601`), request before `initialize` (`-32002`), request after `shutdown` (`-32600`), invalid `Content-Length`, and `exit` before `shutdown` (exit code `1`) all conform to LSP 3.17 / JSON-RPC 2.0.
6. **Layer DAG negative control (`scripts/test-verify-gates.sh`):**
   - Planted `import Feijoa.LSP.Server` inside `Feijoa/CLI/` or `Feijoa/Frontend/` is rejected by Gate `[5/7]`.
7. **Agent bridge negative & lifecycle tests (`tests/extraction.sh`, `M7.6`):**
   - `feijoa-lsp-ctl.py`: cold check, warm `try --append` (`reusedDecls >= 50`), `goals`/`hover`/`def`/`symbols`/`complete`, live invalidation after editing an imported `.fj` file on disk, invalid file / bad arguments returning non-zero cleanly, and clean daemon `stop` removing the socket.
   - `feijoa-mcp.py`: full MCP JSON-RPC lifecycle (`initialize` → `tools/list` → `feijoa_check`, `feijoa_definition`, `feijoa_hover`, `feijoa_try_edit` + `feijoa_goals`, unknown tool error handling, clean EOF child exit).

8. **Trusted cache (`--trust-cache`, issue #57; `FeijoaTests/V2.lean` §42d, `tests/extraction.sh`, `scripts/test-verify-gates.sh`):**
   - A trusted run with genuine objects returns exactly the verified report, plus the label; an edited root is checked against trusted imports and equals a run without any cache.
   - An edited import, another `--fuel` or another checker binary (a copy with one byte appended) trusts nothing at first.
   - A failing trusted run falls back: its diagnostic equals a run without any cache.
   - Trusted modules really are not re-checked: an object edited to hold an ill-typed proof (with its payload hash recomputed) is accepted under `--trust-cache` and rejected (`CACHE_TAMPERED`) without it, so the `[trusted]` label is truthful and the default path still re-checks. An edited object that breaks the checked root makes the trusted run fail, and the verified check heals it.
   - Usage: refused without `--cache-dir`, with `--emit-v1-dir`, and by `feijoa extract`. Gate `[5/7]` rejects the flag in the verdict scripts and the agent tools.

## Review hardening (2026-11-26, defects `D6`–`D9`)

The full-repository review exercised the tooling boundary. Four behaviours changed; `tests/boundaries.sh` holds the regression tests.

- **`ok` means "batch `feijoa check` would accept this file".** The server publishes an open goal (`?h`, or an unfinished `by { ... }`) as an *information* diagnostic from source `feijoa/goals`, so an editor shows it without an error marker. The Python client used to compute `ok` from error diagnostics only, so `feijoa-lsp-ctl.py check` and the MCP `feijoa_check` tool reported `ok` and exited `0` on a file that batch check rejects with `UNSOLVED_HOLE`. `diags_accepted` in `tools/feijoa_lsp_client.py` now counts open goals; the human output tags such a file `goals`, and the exit status is `1`.
- **The pinned theorem is about the checker that runs.** `feijoa check --cache-dir` calls `checkV2FilesWithHintsStrict`. The audit used to pin only the non-strict sibling. `CLI.checkV2FilesWithHintsStrict_sound` and `Frontend.V2.checkV2CharModulesWithHintsStrict_sound` are now pinned and required, and Gate `[4/7]` fails if `Main.lean` calls an accepting entry point that has no pinned theorem.
- **A cache is an optimisation.** If the cache directory cannot be written, the check result is reported as usual and a `CACHE_WRITE_FAILED` warning goes to stderr (as a JSON object under `--json`). The same warning names a module whose printed `V1` does not parse back to the checked module; that module gets no object (#150, `buildCacheArtifacts_v1Source_roundTrip`). `--strict-cache` still fails on a tampered artifact.
- **A frame without a usable length ends the session.** After a missing or malformed `Content-Length` the server cannot know where the body ends. It replies once with `-32700` and exits `1`. A body that was read in full but is not valid JSON or UTF-8 still gets an error reply and the session continues, because the stream is still in step.
- **The header reader is a pure scanner (#207).** `readHeaderLines` (`Feijoa/LSP/IO.lean`) is `readHeaderFrom` (`Feijoa/LSP/Protocol.lean`) with a byte source that reads standard input one byte at a time. Over a list of bytes, with fuel enough to reach the 16 KiB limit, `readHeaderFrom` returns exactly what `scanHeader` returns and leaves exactly the bytes `scanHeaderRest` names unread, so it checks the limit before each read (`readHeaderFrom_scanHeader`, pinned). What remains unproved is the byte source, and that the generic code behaves in `IO` as it does over a list. `parseContentLength` reads ASCII header bytes: a name compared without case after trimming the bytes `String.trimAscii` trims, and a value of decimal digits only. The scanner takes the line check as a parameter, so its pinned theorems hold for every check that accepts ASCII lines, the production one included, and use only `propext` and `Quot.sound`: the scanner and parser read a frame back to its body length (`scanHeader_lspFrameOf`, for lengths of at most 16,364 digits), a header list with no `content-length` line is an error (`parseContentLength_missing`), the scan never asks for more input past 16 KiB (`scanHeader_limit`), and one unterminated 16 KiB line is rejected as too long (`scanHeader_long_line`).
- **The daemon's default socket directory must be private.** `feijoa-lsp-ctl.py` creates it with mode `0700`, does not follow a symlink, refuses a directory owned by another user (exit `2`), and tightens the mode of a directory it owns. `--socket PATH` remains available for an explicit location.

`Feijoa/LSP/Sound.lean` (Issue #138) proves accepting-snapshot soundness for `Feijoa/LSP/Server.lean`: `analyzeDocument_checkedOk_sound` against the effective files of one call, and `handleMessage_checkedOk_sound` / `handleRawMessage_checkedOk_sound` against an existentially chosen file map (`AcceptedSnapshotSound`, not tied to the disk or overlay), and Gate `[4/7]` pins every accepting LSP entry point in `Server.lean` and `IO.lean`; batch `feijoa check` remains required before committing (`scripts/verify.sh`), since `tools/` sits outside the Lean TCB.

`Feijoa/LSP/Complete.lean` (Issue #205) proves the converse for a cold document, one whose module has no stored declaration checkpoints: the first check of the module in a server process, or one whose earlier runs all failed at its first declaration. If batch `checkV2CharModules` accepts the files the server would use (`effectiveFilesFor`), with the server's fuel, then `analyzeDocument` marks the document checked (`analyzeDocument_checkedOk_complete_cold`). That theorem names the `String` server state, so it depends on `Classical.choice`; the owner added it to the boundary allowlist on 2026-12-18 (ADR-05), and it is pinned. Its `String`-free core is pinned within `[propext, Quot.sound]`: batch acceptance gives every step of the server's cold path (`checkV2CharModules_coldPath`, `checkDeclsIncremental_complete`).

`Feijoa/LSP/CompleteWarm.lean` (Issue #416) covers the warm path when the checkpoints the server reuses hold the new text's declarations exactly, spans included ([`ReusedDeclsExact`](../../Feijoa/LSP/CompleteWarm.lean)): each reused declaration starts at the line and column it had when its checkpoint was created, in particular when the text before the last reused declaration has not changed since those declarations were first checked, and every module with no stored checkpoints. Reuse stores the old checkpoints unchanged (`allCks := prevCks ++ newCks` in `analyzeDocument`), so their spans are not refreshed: after one edit that moves a reused declaration (a comment or blank line added above it, or a change of its indentation), every later check in that server session that reuses it is outside the theorem until the declaration is checked again. `DeclPrefixEntryInv` now also records what elaboration gave each stored checkpoint (`CheckpointsElab`), so a reused checkpoint holds the state batch reaches after the same declarations. The pinned core `checkDeclsIncremental_warm_complete` (`[propext, Quot.sound]`) shows that `checkDeclsIncremental`, resumed from such checkpoints, accepts what batch accepts and ends in batch's globals, metadata environment and check state; `analyzeDocument_checkedOk_complete` lifts it to the server and depends on `Classical.choice`, so it is not on the boundary allowlist. Import specs that differ only in spans are covered, since the elaborator reads them with spans erased (`elabV2Decl_specs_congr`). Not covered: a reused declaration whose own span moved, such as after a comment line added above it, now or in an earlier check of the same session. Both elaborators take the declaration's span, and the `SDecl` and the kernel's `CheckedDecl` store it, so the server's state then differs from batch's in those spans, and nothing proves the elaborators' results ignore them.
