# Vision

Feijoa is a standalone theorem prover and verified program extractor for Homotopy Type Theory (HoTT), hosted and verified in Lean 4. An author writes programs and proofs together in a `.fj` file, checks the file with `feijoa check`, and compiles an executable artifact from the exact checked definition with `feijoa extract`.

This document defines Feijoa's long-term goal, narrows what version 1 commits to building, states the commitments every change must keep, and flags the architectural tensions and owner decisions that remain open. It does not specify typing rules, Lean representations, or implementation schedules; [docs/design/README.md](design/README.md) and [PLAN.md](../PLAN.md) hold those.

## Why Feijoa exists

No existing system combines computational univalent foundations, a machine-verified checker, and verified compilation to native code:

| System | Computational univalence & HITs | Machine-verified checker | Extraction assurance | Primary gap for this goal |
| --- | --- | --- | --- | --- |
| Lean 4 | No (`Eq` in `Prop` and `match` enforce UIP) | Partial (Lean4Lean) | Unverified compiler | Native kernel refutes univalence |
| Rocq + Coq-HoTT (Quince) | No (univalence and funext are axioms) | Partial (MetaRocq lacks η) | Unverified extraction | Computation stops at univalence; HITs use unchecked private inductives |
| Cubical Agda | Yes | No | Unverified compiler | Kernel and compiler are unverified |
| Loquat (Rocq) | Yes (Cartesian cubical `C1`–`C5`) | Yes (`Dec` deciders inside Rocq for `C1`–`C4`) | None (no surface language) | Research metatheory collection, not a standalone prover or extractor |
| **Feijoa (`F1`–`F4` + `V2`)** | **Yes (Cartesian cubical `F1`–`F4`: `ua`, `Glue`, `List`, `S¹`; zero-assumption `Ω¹(S¹) ≃ ℤ`)** | **Yes (verified `V1` kernel + verified `V2` skeleton validator in Lean 4)** | **Proved to `CoreIR` + `hasErasedInputPreconds = false` + `V2ModsMatch` ([design/extraction.md](design/extraction.md)); native printer, standalone prelude, `leanc`, and OS runtime remain in TCB** | **`F1`–`F4` & `V2` ergonomics (implicits, Miller metas, `match`, batch cubical tactics, `--goals`) verified; `F5` (universe polymorphism / higher HITs) and `V3` (LSP, caching, CI/releases) remain post-`V2`** |

Feijoa builds on two lessons from its sibling Rocq projects. From Quince, it treats **statement faithfulness** (making sure a checked proof proves the statement the author actually wrote, over audited definitions and assumptions) as a first-class engineering risk, especially when AI coding agents write proofs. From Loquat, it takes **Cartesian cubical type theory** as the computational account of HoTT (following Angiuli et al., MSCS 2021) and requires **bounded experiments** before committing to large metatheory or architecture bets.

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

- **Interactive LSP editor and tactic scripting language.** Batch checking, typed holes, and structured JSON diagnostics come first; interactive tactics and LSP belong to v2+ ([design/language.md](design/language.md)).
- **General user-defined inductive and higher inductive type schemas.** Version 1 provides built-in `Empty`, `Unit`, `Bool`, `Nat`, sums, `List`, and `S¹`. General strictly positive inductive families and HIT schemas wait until the fixed core checks, extracts, and has a semantic model.
- **Full universe polymorphism and level inference.** Version 1 uses explicit universe levels (`U 0`, `U 1`, …) and explicit lifts. Level variables and constraint solving come after `F3`.
- **Dependent pattern matching without K.** Version 1 compiles surface definitions through explicit dependent eliminators and structural recursion.
- **Dynamic (runtime-input-dependent) universe transport in extraction.** Version 1 residualizes static cubical paths and `Glue` at extract time and diagnoses live runtime transport that has no executable rule ([design/extraction.md](design/extraction.md)).
- **Cost bounds, imperative memory, and I/O verification.** Extracted code covers pure functions over algebraic data wrapped by a thin CLI codec.
- **A broad mathematics library.** Standard-library modules in Feijoa exist to exercise and test the prover (`Path`, `Equiv`, `Univalence`, `Nat`, `List`, `BinNat`), not to compete with Mathlib or Quince.

## Who builds and uses Feijoa

Feijoa is designed for **two kinds of authors** from day one:

- **Human reviewers and authors**, whose scarce resource is attention. Reading a `.fj` file's statements, definitions, and assumption report should suffice to trust what was proved; reading proof bodies or compiler internals should not be required.
- **Coding and proving agents**, which work in batch loops against a CLI. Deterministic builds, explicit error locations, machine-readable diagnostics, strict assumption audits, and negative tests prevent agents from silently weakening statements, adding hidden axioms, or skipping checks.

## Working principles (rationale over rigid rules)

Feijoa is a long-running scientific project. The principles below record our current commitments and *why* we hold them. Later sessions and contributors may challenge any working assumption with empirical evidence in [research-log.md](research-log.md) and [decisions.md](decisions.md); the only permanent baseline is scientific honesty about what Lean has proved versus what remains assumed.

1. **Audited Lean proofs, zero hidden `sorry`.** Every claimed headline theorem has both its exact type signature (`example : <type> :=`) and its `#print axioms` dependencies checked mechanically in [Feijoa/Audit.lean](../Feijoa/Audit.lean) by [scripts/verify.sh](../scripts/verify.sh) (the authoritative live inventory and inter-layer DAG scan) so statement drift or accidental `sorryAx` cannot pass unnoticed.
2. **Preferred Lean axiom budget (ADR-05).**
   - *Core syntax, rules, checker (`L1`–`L5`), stratified cubical PER model (`F1`–`F4`), `V1` & `V2` char-level front ends/validator, and extractor theorems:* Keep total Lean definitions (no `partial`/`unsafe`/`implemented_by`/`extern`/`csimp`/`opaque`, enforced by `scripts/verify.sh` Gate `[5/7]`) depending only on Lean's constructive `Init` axioms (`propext`, `Quot.sound`), avoiding `Classical.choice` and `native_decide` (`Lean.ofReduceBool`/`Lean.trustCompiler`). Every core, model, frontend (`V1` + `V2`), and extraction theorem in [Feijoa/Audit.lean](../Feijoa/Audit.lean) stays strictly within `[propext, Quot.sound]`; Lean `4.36.0` UTF-8 `String` `Classical.choice` is isolated solely to the four explicitly allowlisted CLI `String`-boundary wrappers (`checkFiles_sound`, `checkV2Files_sound`, `extractFromFiles_sound`, `extractV2FromFiles_sound` — see `Feijoa/Audit.lean` and `scripts/verify.sh` for the live inventory).
   - *Future higher semantic models (post-v1):* May use `Classical.choice` only if genuinely required, logged explicitly in `Feijoa/Audit.lean`, and strictly isolated from the executable checker and extractor.
3. **Statement faithfulness.** File checking proves that every checked core declaration corresponds to the statement in the submitted `.fj` file, not merely that some internally elaborated term is well typed ([design/correctness.md](design/correctness.md)).
4. **Honest trust boundaries.** Every layer records what is proved in Lean versus what remains in the Trusted Computing Base (Lean's kernel, compiler and runtime, the OS file driver, and the standalone emitter/prelude — see [design/extraction.md](design/extraction.md)).
5. **Evidence before large commitments.** Risky architectural choices—cubical model ergonomics, binder representation, verified parsing, cubical NbE speed, and `ua`/`Glue` extraction—are tested with time-boxed proofs of concept ([pocs.md](pocs.md)) and logged in [research-log.md](research-log.md) before committing mainline code.
6. **Passing verification on `main`.** All 7 gates of [scripts/verify.sh](../scripts/verify.sh) (toolchain, warning-free `lake build`, `lake test`, `Feijoa/Audit.lean`, hygiene/DAG scan, `tests/extraction.sh`, and `git diff --check`) pass on `main`.

## Current working assumptions (validated through v1 `F1`–`F4`; open to revision for `V2`)

These five working assumptions guided v1 development across Phases 0–4 (PoCs 1–6 and Fragments `F1`–`F4`) and remain open to revision in [decisions.md](decisions.md) and [research-log.md](research-log.md) as post-v1 (`V2`) work begins:

1. **Primary v1 focus:** Prioritize **standalone verified batch checking + unbounded verified `CoreIR` extraction** (`feijoa check` + `feijoa extract`) ahead of interactive tactics and LSP, because verified computational extraction is what distinguishes Feijoa from Lean, Quince, and Loquat.
2. **Role of the Lean cubical model (ADR-03):** Treat `feijoa check` as a **standalone native binary** backed by a verified syntactic kernel (`checkFiles_sound`), while using `Feijoa/Model` for semantic consistency, universe/path separation, ground adequacy (`Bool`, `Nat`, `List Nat`), and `S¹` higher-path separation / failure of UIP (`circle_loop_refl_path_empty`, validated Mathlib-free across full `F1`–`F4`).
3. **Mathlib policy (ADR-12):** Stay Mathlib-free across all v1 layers (confirmed through `F4`: `Feijoa/Model` builds cleanly on Lean `Init` alone with strictly `[propext, Quot.sound]`).
4. **Judgmental `J` vs. `PathP` (ADR-13):** Validated through `F4`: `PathP` alone handled `Path.fj`, `NatPaths.fj`, `Univalence.fj`, `BinNat.fj`, `List.fj`, and `Circle.fj` cleanly with zero axioms; Swan's `Id` is deferred post-v1.
5. **Benchmark workload:** Aimed v1 examples at **certified executable programs using computational HoTT** (`Nat` recursion, proof-erased `certAdd`, dependent-`coe` `transportCert` & `certAddComm`, `negByUA`/`negByUARev`, `Nat ≃ ParityNat` `natAddViaParity`, polymorphic `List` `certAppend`/`mapSucc`/`reverseNat`/`flattenNat`, and Circle `S¹` `helix`, `winding`, `winding_{refl,loop,invLoop,loop2,cancel}`, `loop_ne_refl : (loop = refl) -> Empty`, and native `wind*` exports); Phase 5 (`V2`, [`examples/v2/LoopSpace.fj`](../examples/v2/LoopSpace.fj)) subsequently completed the full zero-assumption loop-space equivalence **`Ω¹(S¹) ≃ ℤ`** (`V2.LoopSpace.loopSpaceEquiv`) on the unmodified `V1` kernel.
