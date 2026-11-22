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

Phase 0 (PoCs 1–6) and **Phase 1 (`F1` end-to-end vertical slice)** are complete and verified on Lean `4.36.0` ([lean-toolchain](lean-toolchain)):

- **Verified `F1` core (`Feijoa/Syntax`, `Feijoa/Rules`, `Feijoa/Kernel`, `Feijoa/Model`):** dual-scoped dependent path core (`Empty`, `Unit`, `Bool`, `Nat`, `Sum`, `Π` βη, `Σ` βη, `PathP`, global `Sig`), fuel-bounded bidirectional kernel (`checkDecl_sound`, `checkSig_sound`), and Mathlib-free cubical PER semantic model (`Model.consistency`, `Model.adequacy_nat`, `Model.path_bool_disjoint`).
- **Directly verified `V1` front end & CLI (`Feijoa/Frontend`, `Feijoa/CLI`, [Main.lean](Main.lean)):** multi-file `.fj` lexer, LL(1) parser, acyclic import loader, scope resolver, transitive assumption ledger, human/`--json` diagnostics, and 6-clause `checkCharModules_sound` / `CLI.checkFiles_sound`.
- **Verified `CoreIR` program extraction (`Feijoa/Extract`):** static cubical residualization, proof erasure (`PathP` witnesses stripped from `Σ` returns like `certAdd`), total `List Char` JSON codecs (`decodeArgsChars_encodeArgsChars`), self-certifying `--verify` Lean emission (`theorem exported_matches_ir := rfl`), and standalone zero-import native C compilation (`lean -c` + `leanc`).
- **Automated audit & CI gate (`Feijoa/Audit.lean`, `scripts/verify.sh`):** pins `40` headline theorems (`38` constructive core theorems strictly within `[propext, Quot.sound]`, `0` `sorryAx`, `0` `ofReduceBool`, `0` warnings). Next up: **Phase 2 (`F2` — Cartesian cofibrations & Kan `com`)** ([PLAN.md](PLAN.md)).

## Build, verify, and run

Install [Elan](https://lean-lang.org/install/) and run from the repository root (`lean-toolchain` selects Lean `4.36.0` automatically):

```sh
bash scripts/verify.sh                       # full 7-gate build, tests, axiom audit, hygiene, native extraction
lake exe feijoa check examples/NatAdd.fj     # check a V1 .fj file and print its assumption ledger
lake exe feijoa check --json examples/NatClient.fj
lake exe feijoa extract --verify examples/NatAdd.fj --entry Examples.NatAdd.add --output /tmp/VerifyAdd.lean
lake env lean /tmp/VerifyAdd.lean            # kernel-verify emitted Lean matches CoreIR by rfl
lake exe feijoa extract examples/NatAdd.fj --entry Examples.NatAdd.add --output /tmp/ExtractedAdd.lean
```

`tests/extraction.sh` exercises `feijoa check` across `examples/*.fj`, verifies negative CLI exit codes (`1` error, `2` usage/IO, `3` out-of-fuel), kernel-checks `--verify` emissions, compiles standalone zero-import Lean files via `lean -c` and `leanc`, and runs the native binaries on unbounded JSON inputs (including `[500000, 1] -> 500001`).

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
