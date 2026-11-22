# Feijoa

Feijoa is a standalone theorem prover and verified program extractor for Homotopy Type Theory (HoTT), hosted and proved correct in Lean 4 (`v4.36.0`). Authors write programs and proofs together in `.fj` text files, check them with `feijoa check`, and compile runnable native executables from the checked definitions with `feijoa extract`.

Feijoa uses **Cartesian cubical type theory** so paths, transport, and univalence have computational meaning. The target v1 architecture pairs a standalone verified syntactic kernel (`feijoa check`) with a Lean cubical presheaf model (for semantic consistency and adequacy) and a verified extraction pipeline that residualizes static cubical operations into executable Lean code ([Vision](docs/vision.md) · [Architecture](docs/design/README.md)).

## Documentation map

| Document | What it covers |
| --- | --- |
| [Vision](docs/vision.md) | Product goal, v1 working scope, rationale, and revisable assumptions |
| [Research log](docs/research-log.md) | Living log of open questions, empirical trials, dead ends, and revised hypotheses |
| [Project plan](PLAN.md) | Phases 0–4, critical path, exit gates, risk register, and immediate next steps |
| [Capability map](docs/capability-map.md) | Current verification state of fragments `F0`–`F4`, subsystems, PoCs, and defects |
| [PoC program](docs/pocs.md) | Six time-boxed experiments (PoCs 1–6) with hypotheses, budgets, and decision matrices |
| [Organization](docs/organization.md) | Lean module DAG, workflow, verification gates (`scripts/verify.sh`), and decision authority |
| [Decisions](docs/decisions.md) | Architectural decision records (ADR-01 through ADR-14) |
| [System design](docs/design/README.md) | Checking architecture comparison, CLI contract, trust boundaries, and links to all 6 technical specs ([rule sheet](docs/design/rule-sheet.md), [kernel](docs/design/kernel.md), [model](docs/design/model.md), [language](docs/design/language.md), [correctness](docs/design/correctness.md), [extraction](docs/design/extraction.md)) |
| [Prototype notes](docs/prototype.md) | Record of the current `F0` Boolean path prototype |

## Where the project stands

The repository currently implements **`F0`**, a working Lean `4.36.0` prototype ([lean-toolchain](lean-toolchain), [Feijoa/Cubical.lean](Feijoa/Cubical.lean)):

- Builds the `Feijoa` library, the `feijoa` CLI ([Main.lean](Main.lean)), unit tests ([FeijoaTests.lean](FeijoaTests.lean)), and a native C compilation integration test ([tests/extraction.sh](tests/extraction.sh)).
- Proves three Lean theorems—`Expr.reduce_correct`, `Checked.endpoints_correct`, and `Checked.extract_correct`—with zero `sorry` and axiom footprint `[propext]` only (audited via `#print axioms`).
- Planning and design for `F1`–`F4` are complete; Phase 0 PoCs 1–4 are queued next ([PLAN.md](PLAN.md)).

## Build and test

Install [Elan](https://lean-lang.org/install/) and run from the repository root (`lean-toolchain` selects Lean `4.36.0` automatically):

```sh
lake build
lake test
lake exe feijoa
lake exe feijoa extract
tests/extraction.sh
```

`lake exe feijoa extract` checks the built-in Boolean negation path example and emits standalone Lean source. `tests/extraction.sh` compiles that output with `lean -c` and `leanc` in an isolated temporary directory and executes the resulting native binary on both Boolean inputs.

## Using the `F0` prototype library

```lean
import Feijoa.Cubical
open Feijoa.Cubical

def identityProgram : Program where
  left := .input
  right := .input
  line := .input
  result := .pathApp 0 .zero

#eval identityProgram.emitLean
```

Changing `right` to `.lit true` causes `emitLean` to return `.error .rightMismatch` even though `result` reads only endpoint `0`. See [FeijoaTests.lean](FeijoaTests.lean) for dimension substitution, shadowing, and boundary-rejection tests.
