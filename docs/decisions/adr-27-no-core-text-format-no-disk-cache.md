# ADR-27: Feijoa prints the core language but does not read it, and keeps no disk cache

- **Status:** Owner decision, 2026-12-26. Dan decided that the core language need not exist as a target for other languages or tools, since nothing outside the project depends on Feijoa and stability is not a concern; that its text format should be deleted; and, when asked separately, that the disk cache should go with it.
- **Decision:** The core language (`V1` in the code) has no text format that Feijoa reads. `feijoa check --emit-v1` and `--emit-v1-dir` print it for a reader. Feijoa stores no checked module on disk.
- **Rationale:**
  - A second verified parser, its grammar, and the proof that printed text reads back unchanged existed to let a third party write or recheck core files. Nobody does.
  - The cache stored modules as core text, so it needed that parser. A run that used it without `--trust-cache` checked the sources anyway and was slower than a run with no cache, and `--trust-cache` skipped checking with no soundness theorem.
- **What was removed:** `Feijoa/Frontend/{Grammar,Parser}.lean` and the core module loader; the proofs that the printer and parser agree; `checkFiles`, `extractFromFiles` and their theorems; `--v1-strict`; `Feijoa/CLI/{Cache,Trust,Sha256}`; `--cache-dir`, `--strict-cache`, `--trust-cache` and `feijoa cache gc`; and the 18 pinned theorems about them.
- **What stayed:** the core form itself (`SModule`, `SExpr`), its verified name resolution and elaboration, the kernel, the validator, and the printer. `checkV2Files_sound` and `extractV2FromFiles_sound` are unchanged. The checker that takes core modules as hints (`checkV2CharModulesWithHints`) stays because tests use it to try modules the elaborator would not produce.
- **What was lost:**
  - The library gate used to recheck every printed module through the second parser, without the surface front end. It now relies on the one pipeline, whose theorem ties the source text to what the kernel checked.
  - No theorem says that printed text matches the checked module. The printer refuses a module it knows it cannot print faithfully (`PrettyWf`), and `FeijoaTests/V2/Recent.lean` §64 prints one expression of every form and reads it back with a small reader that only the tests have (`FeijoaTests/CoreText.lean`).
  - The library's reviewed statements are compared as text, so a change of spelling that the kernel would call equal now needs a refreshed snapshot ([lib/README.md](../../lib/README.md#gate)).
- **Revisit if:** another tool has to exchange core modules with Feijoa, or checking the library from its sources becomes too slow. Intermediate files, like a C compiler's object files, are being designed separately and would be a new decision, not a return of this cache.
