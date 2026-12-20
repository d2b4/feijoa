# Vision

Feijoa is a standalone theorem prover and verified program extractor for Homotopy Type Theory (HoTT), hosted and verified in Lean 4. An author writes programs and proofs together in a `.fj` file, checks the file with `feijoa check`, and compiles an executable artifact from the exact checked definition with `feijoa extract`.

This document defines Feijoa's long-term goal, narrows what version 1 commits to building, states the commitments every change must keep, and flags the architectural tensions that remain open; [PLAN.md](../PLAN.md) lists the current open questions and the hypotheses being tested. It does not specify typing rules, Lean representations, or implementation schedules; [docs/design/README.md](design/README.md) and [PLAN.md](../PLAN.md) hold those.

## Why Feijoa exists

No existing system combines computational univalent foundations, a machine-verified checker, and verified compilation to native code:

| System | Computational univalence & HITs | Machine-verified checker | Extraction assurance | Primary gap for this goal |
| --- | --- | --- | --- | --- |
| Lean 4 | No (`Eq` in `Prop` and `match` enforce UIP) | Partial ([Lean4Lean](bibliography.md#lean4lean)) | Unverified compiler | Native kernel refutes univalence |
| Rocq + Coq-HoTT (Quince) | No (univalence and funext are axioms) | Partial ([MetaRocq](bibliography.md#metarocq) lacks η) | Unverified extraction | Computation stops at univalence; HITs use unchecked private inductives |
| [Cubical Agda](bibliography.md#cubical-agda) | Yes | No | Unverified compiler | Kernel and compiler are unverified |
| Loquat (Rocq) | Yes (Cartesian cubical `C1`–`C5`) | Yes (`Dec` deciders inside Rocq for `C1`–`C4`) | None (no surface language) | Research metatheory collection, not a standalone prover or extractor |
| **Feijoa (`F1`–`F6b` + `V2` + `V3`)** | **Yes (Cartesian cubical `F1`–`F6b`: `ua`, `Glue`, `List`, `S¹`, `Susp A`, `Trunc A`, universe poly `Lvl`, Swan's `Id` with strict `J`, set quotients `Quot A R`, pushouts; zero-assumption `Ω¹(S¹) ≃ ℤ`, `Susp Bool ≃ S¹`, `Id ≃ PathP`, `ua.{1}` on `U 0`)** | **Yes (verified `V1` kernel + verified `V2` skeleton validator + verified `V3` hint/prefix resumption in Lean 4)** | **Proved to `CoreIR` + `hasErasedInputPreconds = false` + `V2ModsMatch` ([design/extraction.md](design/extraction.md)); native printer, standalone prelude, `leanc`, and OS runtime remain in TCB** | **`F1`–`F6b`, `V2` and `V3` verified (`Feijoa/Audit.lean` owns live theorem count); Phase 9+ scales the HoTT library, `F6` quotients/pushouts, `V2` structures, and Stage 3 TCB toward Quince convergence** |

Feijoa builds on two lessons from its sibling Rocq projects. From Quince, it treats **statement faithfulness** (making sure a checked proof proves the statement the author actually wrote, over audited definitions and assumptions) as a first-class engineering risk, especially when AI coding agents write proofs. From Loquat, it takes **Cartesian cubical type theory** as the computational account of HoTT (following [Angiuli et al.](bibliography.md#angiuli-et-al-2021), MSCS 2021) and requires **bounded experiments** before committing to large metatheory or architecture bets.

## Goal clarity: separating four stacked projects

Feijoa's headline vision combines four distinct engineering and research problems:

1. **A verified cubical checker (`feijoa check`)** that accepts `.fj` files and guarantees every theorem has a derivation of the author's stated claim from reported assumptions.
2. **A mechanized cubical model in Lean** that establishes semantic consistency and adequacy for the object logic (and is under evaluation as a specification for extraction).
3. **A verified program extractor (`feijoa extract`)** that lowers checked definitions—including static cubical transport and univalence—into runnable native executables with a proved agreement and termination theorem.
4. **An ergonomic interactive prover** with implicit arguments, unification, tactics, an LSP server, and a broad mathematics library.

Stacking all four into one undifferentiated goal risks stalling every part. Feijoa therefore separates **v1 (the verified batch prover and extractor)** from **v2+ (interactive proof development and library ergonomics)**.

### Version 1 scope (the concrete target)

Version 1 succeeds when an author—human or coding agent—can:

1. Write multi-module `.fj` source files in an **explicitly annotated Cartesian cubical language** covering dependent functions (`Π`), dependent pairs (`Σ`), booleans, natural numbers, lists or recursive data, dependent paths (`PathP`), Cartesian cofibrations and dependent composition (`com`), predicative Tarski universes with lifts, `Glue` types with computational univalence (`ua`), and the circle (`S¹`).
2. Run `feijoa check` as a **standalone native binary** (without invoking Lean at check time) and get either:
   - a checked signature and transitive assumption report covered by a machine-checked Lean soundness theorem relating the exact source text to the cubical rules; or
   - structured diagnostics (source span, expected vs. inferred type, failing face or boundary) usable by both people and automated agents.
3. Run `feijoa extract` on a checked closed function over unbounded observable data (`Bool`, `Nat`, sums, pairs, `List`)—including a flagship function that uses computational univalence (`transport` along `ua`)—and obtain a standalone native binary whose output agrees with Feijoa's semantics on every valid runtime input supplied after compilation.

### Explicit non-goals for version 1

Version 1 deliberately leaves these out so the core checker, model, and extractor can finish:

- **Tactic scripting language.** Batch checking, typed holes, and structured JSON diagnostics come first; interactive tactics belong to v2+ ([design/language.md](design/language.md)). Text-editor features are not a goal at any version: `feijoa lsp` serves agents ([ADR-26](decisions/adr-26-no-editor-features.md)).
- **General user-defined inductive and higher inductive type schemas.** Version 1 provides built-in `Empty`, `Unit`, `Bool`, `Nat`, sums, `List`, and `S¹`. General strictly positive inductive families and HIT schemas wait until the fixed core checks, extracts, and has a semantic model.
- **Full universe polymorphism and level inference.** Version 1 uses explicit universe levels (`U 0`, `U 1`, …) and explicit lifts. Level variables and constraint solving come after `F3`.
- **Dependent pattern matching without K.** Version 1 compiles surface definitions through explicit dependent eliminators and structural recursion.
- **Dynamic (runtime-input-dependent) universe transport in extraction.** Version 1 residualizes static cubical paths and `Glue` at extract time and diagnoses live runtime transport that has no executable rule ([design/extraction.md](design/extraction.md)).
- **Security against a hostile local environment.** Files on disk, including caches, are trusted like the sources and the binary; defending against forged files is not a goal ([ADR-23](decisions.md#adr-23-local-files-are-trusted-security-is-a-non-goal)). This holds beyond version 1.
- **Cost bounds, imperative memory, and I/O verification.** Extracted code covers pure functions over algebraic data wrapped by a thin CLI codec.
- **A broad mathematics library (v1 scope only).** Version 1 intentionally kept its library small to finish the verified kernel, model, and extractor first. Now that `F1`–`F6b` + `V2` + `V3` are complete, post-v1 phases expand Feijoa's library explicitly (see below).

### Long-term library vision: converging with Quince

Now that Feijoa's core prover, semantic model, `V2` elaborator, and `V3` LSP/agent bridges are verified, Feijoa's long-term mathematical goal is to **grow a comprehensive, modular HoTT mathematics library capable of eventually taking over the formalization effort in Quince**—spanning order theory (posets, lattices, DCPOs), algebra (monoids, groups, rings, fields, `ℤ`, `ℚ`), analysis (Dedekind reals, metric spaces, limits), topology, category theory, measure theory, probability, statistics, and Markov decision processes (MDPs).

Doing this in Feijoa rather than axiomatic Coq-HoTT removes three structural limitations:
1. **Univalence, function extensionality, and HITs compute with zero axioms** (so constructive theorems never carry `Funext`/`Univalence` hypotheses, while classical principles such as excluded middle remain explicit local hypotheses only where mathematically required, e.g., Dedekind real completeness).
2. **Every theorem is backed by a machine-verified kernel and skeleton validator** (`Feijoa/Audit.lean`, `Validate.lean`, explicit transitive `assumptions`), preserving Quince's statement-faithfulness standard mechanically.
3. **Computable mathematics extracts directly to verified native binaries** (e.g., exact arithmetic, discrete probability, and finite MDP solvers compiled via `feijoa extract`).

Reaching Quince-scale library ergonomics without bloating the verified kernel follows the staged roadmap in [PLAN.md](../PLAN.md) (Phases 9–12): foundational HoTT libraries (`Equiv`, `Hedberg`, `Hopf`) + targeted `V2` ergonomics + end-to-end semantic extraction bridge (Phase 9) → PoC-gated `F6` set quotients (`Quot A R`) & pushouts + `V2` named `structure`/record refinement hierarchies compiled to nested `Σ` types (Phase 10) → Stage 3 TCB reduction & cold-batch scaling (Phase 11) → progressive mathematical domain libraries in `lib/` (Phase 12).

## Who builds and uses Feijoa

Feijoa is designed for **two kinds of authors** from day one:

- **Human reviewers and authors**, whose scarce resource is attention. Reading a `.fj` file's statements, definitions, and assumption report should suffice to trust what was proved; reading proof bodies or compiler internals should not be required.
- **Coding and proving agents**, which work in batch loops against a CLI. Deterministic builds, explicit error locations, machine-readable diagnostics, strict assumption audits, and negative tests prevent agents from silently weakening statements, adding hidden axioms, or skipping checks.

## Working principles (rationale over rigid rules)

Feijoa is a long-running scientific project. The principles below record our current commitments and *why* we hold them. Later sessions and contributors may challenge any working assumption with empirical evidence in [research-log.md](research-log.md) and [decisions.md](decisions.md); the only permanent baseline is scientific honesty about what Lean has proved versus what remains assumed.

1. **Audited Lean proofs, zero hidden `sorry`.** Every claimed headline theorem has both its exact type signature (`example : <type> :=`) and its `#print axioms` dependencies checked mechanically in [Feijoa/Audit.lean](../Feijoa/Audit.lean) by [scripts/verify.sh](../scripts/verify.sh) (the authoritative live inventory and inter-layer DAG scan) so statement drift or accidental `sorryAx` cannot pass unnoticed.
2. **Preferred Lean axiom budget (ADR-05).**
   - *Core syntax, rules, checker (`L1`–`L5`), stratified cubical PER model (`F1`–`F5c`), `V1` & `V2` char-level front ends/validator/prefix resumption, and extractor theorems:* Keep total Lean definitions (no `partial`/`unsafe`/`implemented_by`/`extern`/`csimp`/`opaque`, enforced by `scripts/verify.sh` Gate `[5/7]`) depending only on Lean's constructive `Init` axioms (`propext`, `Quot.sound`), avoiding `Classical.choice` and `native_decide` (whose `_native` axioms trust the Lean compiler). Every core, model, frontend (`V1` + `V2`), and extraction theorem in [Feijoa/Audit.lean](../Feijoa/Audit.lean) stays strictly within `[propext, Quot.sound]`; Lean `4.36.0` UTF-8 `String` `Classical.choice` is confined to the `String`-boundary theorems listed in `CLASSICAL_BOUNDARY_ALLOWLIST` (CLI, Bridge and LSP wrappers, and the JSON and `.fjc` codecs; `scripts/verify.sh` holds the live list).
   - *Future higher semantic models:* May use `Classical.choice` only if genuinely required, logged explicitly in `Feijoa/Audit.lean`, and strictly isolated from the executable checker and extractor.
3. **Statement faithfulness.** File checking proves that every checked core declaration corresponds to the statement in the submitted `.fj` file, not merely that some internally elaborated term is well typed ([design/correctness.md](design/correctness.md)).
4. **Honest trust boundaries.** Every layer records what is proved in Lean versus what remains in the Trusted Computing Base (Lean's kernel, compiler and runtime, the OS file driver, the standalone emitter/prelude, and untrusted `V3` disk caches/LSP shells — see [design/extraction.md](design/extraction.md) and [design/v3-tooling.md](design/v3-tooling.md)).
5. **Evidence before large commitments.** Risky architectural choices—cubical model ergonomics, binder representation, verified parsing, cubical NbE speed, `ua`/`Glue` extraction, `V2` elaboration, higher HITs, universe polymorphism, and Swan's `Id`—are tested with time-boxed proofs of concept ([pocs.md](pocs.md)) and logged in [research-log.md](research-log.md) before committing mainline code.
6. **Passing verification on `main`.** All 7 gates of [scripts/verify.sh](../scripts/verify.sh) (toolchain, warning-free `lake build`, `lake test`, `Feijoa/Audit.lean`, hygiene/DAG scan, `tests/extraction.sh`, and `git diff --check`) pass on `main`.

## Current working assumptions (validated through `F1`–`F5c` + `V2`; guiding Phase 10 `F6`)

These five working assumptions guided development through Phases 0–10 and 12 (PoCs 1–11, fragments `F1`–`F6b`, `V2`, `V3` and the library under `lib/`). Each remains a hypothesis: evidence against one reopens it in [decisions.md](decisions.md).

1. **Primary focus:** Prioritize **standalone verified batch checking + unbounded verified `CoreIR` extraction** (`feijoa check` + `feijoa extract`) first, then layer **`V3` revalidated caching and LSP interactivity** strictly on top without weakening batch soundness ([design/v3-tooling.md](design/v3-tooling.md)).
2. **Role of the Lean cubical model (ADR-03):** Treat `feijoa check` as a **standalone native binary** backed by a verified syntactic kernel (`checkFiles_sound` / `checkV2Files_sound`), while using `Feijoa/Model` for semantic consistency, open-level universe/path separation, ground adequacy (`Bool`, `Nat`, `List Nat`), `S¹` failure of UIP (both `PathP` and Martin-Löf `Id`), constructive `π₂(S²) ≠ 0`, and `Trunc` non-splitting (validated Mathlib-free across full `F1`–`F5c`).
3. **Mathlib policy (ADR-12):** Stay Mathlib-free across all layers (confirmed through `F5c`: `Feijoa/Model` builds cleanly on Lean `Init` alone with strictly `[propext, Quot.sound]`).
4. **Judgmental `J` and `PathP` (ADR-13):** Validated through `F5c`: `PathP` remains the primary cubical equality type, and Swan's `Id` (`Id`, `idIn`/`reflId`, strict judgmental `J`/`idRec`, `coeId`, `cId`) now coexists cleanly alongside `PathP` (with `Id A a b ≃ PathP (_. A) a b`, `uaId`, and Martin-Löf `id_s1_not_uip`) ahead of the `V3` cache/LSP schema freeze.
5. **Benchmark workload:** Exercises certified computational HoTT across the `V1` `examples/*.fj` files, the `V2` `examples/v2/*.fj` libraries (such as `LoopSpace` `Ω¹(S¹) ≃ ℤ`, `Suspension`, `Identity`, `Quotient` and `Pushout`) and the ported library under `lib/`, plus `V3` cache-hit and incremental LSP editing workloads in `scripts/bench.sh`.
