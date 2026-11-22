# Vision

Feijoa is a standalone theorem prover and verified program extractor for Homotopy Type Theory (HoTT), hosted and verified in Lean 4. An author writes programs and proofs together in a `.fj` file, checks the file with `feijoa check`, and compiles an executable artifact from the exact checked definition with `feijoa extract`.

This document defines Feijoa's long-term goal, narrows what version 1 commits to building, states the commitments every change must keep, and flags the architectural tensions and owner decisions that remain open. It does not specify typing rules, Lean representations, or implementation schedules; [docs/design/README.md](design/README.md) and [PLAN.md](../PLAN.md) hold those.

## Why Feijoa exists

No existing system combines computational univalent foundations, a machine-verified checker, and verified compilation to native code:

| System | Computational univalence & HITs | Machine-verified checker | Verified native extraction | Primary gap for this goal |
| --- | --- | --- | --- | --- |
| Lean 4 | No (`Eq` in `Prop` and `match` enforce UIP) | Partial (Lean4Lean) | No (Lean compiler is unverified) | Native kernel refutes univalence |
| Rocq + Coq-HoTT (Quince) | No (univalence and funext are axioms) | Partial (MetaRocq lacks η) | No (Coq-HoTT extraction untested; Rocq extraction unverified) | Computation stops at univalence; HITs use unchecked private inductives |
| Cubical Agda | Yes | No | No | Kernel and compiler are unverified |
| Loquat (Rocq) | Yes (Cartesian cubical `C1`–`C5`) | Yes (`Dec` deciders inside Rocq for `C1`–`C4`) | No (not extracted; no surface language) | Research metatheory collection, not a standalone prover or extractor |
| **Feijoa (target)** | **Yes (Cartesian cubical)** | **Yes (file-level soundness in Lean 4)** | **Yes (checked lowering + self-certifying Lean output)** | **Unbuilt beyond Boolean path prototype (`F0`)** |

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

## Commitments

Every change merged to `main` must preserve these six commitments. Weakening any commitment requires an owner decision in [decisions.md](decisions.md).

1. **Audited Lean proofs, zero `sorry`.** Every claimed theorem listed in [capability-map.md](capability-map.md) is checked by a dedicated audit module (`Feijoa/Audit.lean` once created) that verifies its exact type signature and prints its Lean axiom dependencies via `#print axioms`. No claimed theorem may depend on `sorryAx`.
2. **Explicit Lean axiom budget.**
   - *Core checker and extractor theorems* must be total Lean definitions (no `partial` in any verified function) and may depend only on Lean's constructive `Init` axioms (`propext`, and `Quot.sound` only where needed by standard data structures). `Classical.choice` is forbidden in the executable checker and extractor proofs. (Measured on 2026-11-21: the `F0` prototype theorems in [Feijoa/Cubical.lean](../Feijoa/Cubical.lean) depend only on `[propext]`.)
   - *Semantic consistency models* may use `Classical.choice` (and Mathlib, if approved by the owner) provided the audit module records those axioms explicitly and the executable checker never depends on the model's classical axioms.
3. **Statement faithfulness.** File checking must prove that the checked core declaration corresponds to the statement in the submitted `.fj` file, not merely that some internally elaborated term is well typed ([design/correctness.md](design/correctness.md)).
4. **Honest trust boundaries.** Every layer records what is proved in Lean versus what remains in the Trusted Computing Base (Lean's compiler and runtime, the OS file driver, codecs, and any unverified emitter pass). Unverified passes are tested end-to-end and explicitly named.
5. **Evidence before large commitments.** Risky architectural choices—especially Lean's cubical model ergonomics, binder representation, and cubical extraction—are tested with time-boxed proofs of concept ([pocs.md](pocs.md)) before committing the mainline architecture.
6. **Passing verification on `main`.** `lake build`, `lake test`, native extraction tests, and (once added) the audit and negative test suite must pass on every commit to `main`.

## Open owner decisions

These choices shape v1 and cannot be settled silently by an implementation session. Each is tracked in [decisions.md](decisions.md):

1. **Primary v1 priority order:** Confirm whether **standalone verified checking + unbounded verified extraction** (`feijoa check` + `feijoa extract`) takes strict precedence over interactive tactics/LSP. *(Recommended: yes, as reflected in the v1 scope above.)*
2. **Role of the Lean cubical model:** Confirm whether `feijoa check` must run as a **standalone native binary** (requiring no Lean compiler at check time, with the Lean cubical model serving semantic consistency and extraction specification) rather than translating each `.fj` file into Lean and invoking `lean` per check. *(Recommended: standalone binary; PoC 1 tests model ergonomics first.)*
3. **Mathlib dependency policy:** Decide whether the semantic consistency model may import Mathlib (adding a large build dependency and `Classical.choice` to model files only) or should stay self-contained on Lean core (`Init`/`Std`) through `F3`. *(Recommended: stay Mathlib-free through PoC 1 and `F1`/`F2`; revisit before `F3` univalent universe modeling.)*
4. **Judgmental `J` (Swan's identity type) in v1:** Decide whether v1 uses `PathP` alone (where `J` computes up to a path) or adds Swan's identity type with judgmental `J` (which requires cofibration conjunction `∧`, as in Loquat's `C1a-Conj` and `C5`). *(Recommended: include `∧` in `F2` cofibrations so Swan's `Id` stays cheap to add in `F4`, but keep v1 library proofs on `PathP` first.)*
5. **Primary first user target:** Confirm whether v1's benchmark workload is **certified executable programs** (e.g., `Nat`/`BinNat` transfer, verified sorting/lists, transport along `ua`) or **pure HoTT mathematics** (e.g., `π₁(S¹) ≃ ℤ`, equivalences). *(Recommended: certified executable programs using computational HoTT, because extraction is what distinguishes Feijoa from Quince and Loquat.)*
