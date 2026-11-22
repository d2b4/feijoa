# AGENTS.md

Guidance for coding agents working in `feijoa`.

## What Feijoa is

Feijoa is a standalone theorem prover and verified program extractor for Cartesian cubical type theory, hosted and proved correct in Lean 4 (`lean-toolchain` pins `leanprover/lean4:v4.36.0`).

## Start here

Read only the documents relevant to your task:

- **Goal, v1 scope, commitments, and owner decisions:** [`docs/vision.md`](docs/vision.md)
- **Current status of fragments, subsystems, PoCs, and defects:** [`docs/capability-map.md`](docs/capability-map.md)
- **Phases, critical path, and risks:** [`PLAN.md`](PLAN.md)
- **Proof-of-concept experiments and decision matrices:** [`docs/pocs.md`](docs/pocs.md)
- **Module layout, workflow, verification gates, and decision authority:** [`docs/organization.md`](docs/organization.md)
- **Architectural decisions (ADRs):** [`docs/decisions.md`](docs/decisions.md)
- **Technical specifications:** [`docs/design/README.md`](docs/design/README.md) (routes to `rule-sheet.md`, `kernel.md`, `model.md`, `language.md`, `correctness.md`, `extraction.md`)
- **Current `F0` prototype record:** [`docs/prototype.md`](docs/prototype.md)

## Non-negotiable engineering rules

1. **Keep verified core functions total.** Never use `partial` or `unsafe` in any function covered by soundness, adequacy, or extraction theorems (`Feijoa/Syntax`, `Feijoa/Rules`, `Feijoa/Kernel`, verified `Feijoa/Frontend`, verified `Feijoa/Extract`). Use structural recursion, well-founded recursion, or an explicit `fuel : Nat` returning `.outOfFuel`.
2. **Respect the Lean axiom budget.**
   - Never merge `sorry` (`sorryAx`) in any claimed theorem.
   - Never use `native_decide` (`Lean.ofReduceBool` / `Lean.trustCompiler`) in verified theorems.
   - Keep `Classical.choice` out of checker, front-end, and extractor theorems (allow only `[propext, Quot.sound]`). Isolate any classical model proofs strictly inside `Feijoa/Model` and record them in `Feijoa/Audit.lean`.
3. **Never copy-paste mainline modules into parallel rungs.** Feijoa evolves one `Feijoa/` codebase across `F1`–`F4` (ADR-14). Place time-boxed PoC code strictly under `Feijoa/Experiments/<name>/` and never import `Feijoa/Experiments/` from `Feijoa.lean` or `Main.lean`.
4. **Preserve dependency direction.** Follow the namespace DAG in [`docs/organization.md`](docs/organization.md#codebase-layout-and-dependency-direction). Never introduce reverse edges (e.g., `Kernel` importing `Frontend`, `Extract`, or `Model`).
5. **Pair every new check with a negative test.** Any new typing, boundary, cofibration, scope, assumption, or export guard requires a test that must be rejected.
6. **Respect decision authority.** Decide reversible internal choices locally and record them in [`docs/decisions.md`](docs/decisions.md). Escalate changes to vision, v1 scope, commitments, checking architecture (ADR-03), axiom policy (ADR-05), Mathlib (ADR-12), or weakened theorem signatures to the owner.
7. **Keep documents state-only and accurate.** Update [`docs/capability-map.md`](docs/capability-map.md) when a cell changes; do not append narrative history logs to standing docs (`git log` holds history). Never claim tests or builds passed without running them.

## Build and verification commands

Run from the repository root:

```sh
lake build
lake test
lake exe feijoa
lake exe feijoa extract
tests/extraction.sh
git diff --check
```

Once Phase 1 adds `scripts/verify.sh` and `Feijoa/Audit.lean`, run `scripts/verify.sh` before every commit.
