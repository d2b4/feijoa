# AGENTS.md

Guidance for contributors and coding agents working in `feijoa`.

## What Feijoa is

Feijoa is a long-running scientific and engineering project building a standalone theorem prover and verified program extractor for Cartesian cubical type theory, hosted and verified in Lean 4 (`lean-toolchain` pins `leanprover/lean4:v4.36.0`).

## How to read our docs (rationale over dogma)

Process notes and architectural decisions in this repository record **current preferences, rationale, and working assumptions**, not permanent decrees. Later agents should understand *why* a preference was chosen, test it empirically when doubts arise, and propose evidence-backed alternatives in [docs/research-log.md](docs/research-log.md) and [docs/decisions.md](docs/decisions.md) rather than blindly working around an earlier guess.

The only truly firm principles are **scientific and mathematical honesty**: never present a proof containing `sorry` or an unchecked compiler escape hatch as verified, always report actual `#print axioms` outputs and test runs accurately, and keep what is proved distinct from what remains in the Trusted Computing Base.

## Start here

Read only the documents relevant to your task:

- **Vision, v1 working scope, and rationale:** [`docs/vision.md`](docs/vision.md)
- **Research log and active open questions:** [`docs/research-log.md`](docs/research-log.md)
- **Current status of fragments, subsystems, PoCs, and defects:** [`docs/capability-map.md`](docs/capability-map.md)
- **Phases, critical path, and risks:** [`PLAN.md`](PLAN.md)
- **Proof-of-concept experiments and decision matrices:** [`docs/pocs.md`](docs/pocs.md)
- **Codebase organization, workflow preferences, and verification gates:** [`docs/organization.md`](docs/organization.md)
- **Architectural decisions and working assumptions (ADRs):** [`docs/decisions.md`](docs/decisions.md)
- **Technical specifications:** [`docs/design/README.md`](docs/design/README.md) (routes to `rule-sheet.md`, `kernel.md`, `model.md`, `language.md`, `correctness.md`, `extraction.md`)
- **Initial `F0` prototype record:** [`docs/prototype.md`](docs/prototype.md)

## Current engineering preferences (with rationale)

1. **Keep verified core functions total (avoid `partial`/`unsafe`).** *Why:* Lean treats `partial def` as opaque in its kernel, which blocks proving soundness theorems about it. Use structural recursion, well-founded recursion, or an explicit `fuel : Nat` returning `.outOfFuel`.
2. **Track Lean axioms honestly.** *Why:* Silent `sorryAx`, `native_decide` (`Lean.ofReduceBool`/`Lean.trustCompiler`), or unexpected `Classical.choice` undermine what a theorem claims to guarantee. Check `#print axioms` on claimed theorems; prefer `[propext, Quot.sound]` max in core kernel/token-parser/lowering proofs, and log any `Classical.choice` (e.g., from Lean `4.36.0` UTF-8 `String` operations or `F2`–`F3` semantic models) explicitly per [ADR-05](docs/decisions.md#adr-05-lean-axiom-policy).
3. **Evolve one mainline codebase; isolate experiments.** *Why:* Copying whole language rungs caused ~31% line duplication in Loquat before refactoring. Keep mainline `Feijoa/` as one evolving codebase across `F1`–`F4`, and place trial code under `Feijoa/Experiments/` (not imported by `Feijoa.lean` or `Main.lean`) until it graduates or is retired.
4. **Keep dependency edges acyclic.** *Why:* Reverse imports (e.g., `Kernel` importing `Frontend` or `Model`) break modularity and leak axioms across layers. Follow the DAG in [`docs/organization.md`](docs/organization.md#codebase-layout-and-dependency-direction), or propose a DAG change with rationale if a design genuinely needs it.
5. **Pair positive checks with negative tests.** *Why:* Soundness proofs catch implementation bugs inside verified code; negative tests catch specification omissions and CLI/driver bugs.
6. **Log questions, trials, and alternatives.** *Why:* Future sessions start fresh and need to know what was tried, what numbers came back, and what failed so effort is not repeated. Update [`docs/research-log.md`](docs/research-log.md) and [`docs/capability-map.md`](docs/capability-map.md) as you learn.
7. **Keep Lean modules modular (`~1,000–1,800` LOC) and batch compiler fixes.** *Why:* Re-elaborating monolithic `4,000–8,000`-LOC proof files takes `15–30 s` per tweak and magnifies error loops. Split large developments along dependency seams with thin re-export barrels, grep upstream signatures before authoring a new module, and sweep all errors from a failed `lake build` log in one batch before rebuilding.

## Build and verification commands

Run from the repository root:

```sh
bash scripts/verify.sh                         # full 7-gate build, tests, axiom audit, hygiene, native extraction
lake build                                     # build mainline targets (Feijoa, feijoa)
lake test                                      # run FeijoaTests and FeijoaTests.Negative
lake exe feijoa check examples/Path.fj         # check a V1 .fj module and print its assumption ledger
lake exe feijoa check --json examples/NatPaths.fj
lake exe feijoa extract --verify examples/NatPaths.fj --entry Examples.NatPaths.certAddComm --output /tmp/VerifyCertAddComm.lean
lake env lean /tmp/VerifyCertAddComm.lean      # verify emitted Lean agrees with CoreIR by rfl
bash tests/extraction.sh                       # end-to-end CLI, --verify, and standalone native C tests
git diff --check
```

When building optional trial experiments under `Feijoa/Experiments/`, run `lake build FeijoaExperiments` (or `lake env lean <file>`).
