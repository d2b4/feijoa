# ADR-28: Remove the `.fjc` disk cache

- **Status:** Owner decision, 2026-12-26 (recorded in [specification.md](../design/specification.md#generated-files); removal not yet implemented in code). Supersedes the disk-cache portion of [ADR-16](../decisions.md#adr-16-v3-revalidated-checked-module-cache-and-incremental-lsp-architecture).
- **Decision:** Remove the `.fjc` disk cache (`--cache-dir`, `--strict-cache`, `--trust-cache`, `feijoa cache gc`, `Feijoa/CLI/Cache/*`, `Feijoa/CLI/Trust/*`, and `Feijoa/CLI/Sha256.lean` if nothing else uses it). Keep `feijoa lsp`'s verified in-memory prefix reuse.
- **Rationale:**
  - Since 2026-12-04 (#154, #225), `feijoa check --cache-dir` without `--trust-cache` reads no cached object as a hint, so it saves no time and makes checking slower (76 s vs. 64 s on `lib/Lib.fj`; [how-it-works.md](../design/how-it-works.md#costs-little-to-lose)).
  - `--trust-cache` saves time only by skipping validation and kernel checking, with no soundness theorem—falling outside the specification's checking model ([invariant 5](../design/specification.md#invariants)).
  - Build-level reuse belongs in build-managed generated files and separate compilation ([ADR-29](adr-29-separate-compilation-interfaces.md), [bazel/README.md](../../bazel/README.md)), while interactive agent reuse stays in `feijoa lsp`.
- **Consequences:**
  - Removing the cache frees ~1,000 LOC (640 running) plus its CLI flags, JSON schema fields (`trustedModules`), and tests.
  - Until the removal pull request lands, `--cache-dir`, `--trust-cache`, and `feijoa cache gc` remain present in the binary and covered by existing tests, but no new features or documentation investments should build on them.
- **Revisit if:** A build workflow without Bazel or `feijoa lsp` needs local cross-invocation caching and cannot use checked interface files ([ADR-29](adr-29-separate-compilation-interfaces.md)).
