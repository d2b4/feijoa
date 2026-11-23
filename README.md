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

Phase 0 (PoCs 1–6), Phase 1 (`F1` end-to-end vertical slice), and **Phase 2 (`F2` — Cartesian cofibrations & dependent Kan composition)** are complete and verified on Lean `4.36.0` ([lean-toolchain](lean-toolchain)):

- **Verified `F1`–`F2` cubical core (`Feijoa/Syntax`, `Feijoa/Rules`, `Feijoa/Kernel`, `Feijoa/Model`):** dual-scoped dependent path & Kan core (`Empty`, `Unit`, `Bool`, `Nat`, `Sum`, `Π` βη, `Σ` βη, `PathP`, global `Sig`, Cartesian cofibrations `=, ∨, ∧, ∀` with sound & complete DNF/unifier decider `entailsDec`, `abort`, `split`, dependent `com`, and Cohen-style `fhcom`), face-aware fuel-bounded bidirectional kernel (`checkDecl_sound`, `checkSig_sound`), and Mathlib-free 0-dimensional cubical PER model (`Model.consistency`, `Model.adequacy_nat`, `Model.path_bool_disjoint`).
- **Directly verified `V1` front end & CLI (`Feijoa/Frontend`, `Feijoa/CLI`, [Main.lean](Main.lean)):** multi-file `.fj` lexer, LL(1) parser (supporting `=`, `\/`, `/\`, `forall`, `abort`, `split`, `com`, `fhcom`, `coe`, `hcom`), acyclic import loader, scope resolver, transitive assumption ledger, human/`--json` diagnostics, 6-clause `checkCharModules_sound` / `CLI.checkFiles_sound`, and zero-assumption standard library examples ([`examples/Path.fj`](examples/Path.fj) deriving `sym`, `trans`, `cong`, `funext`, Cartesian connection `conn`, singleton contractibility `contr`, and propositional `J` `symSym`; [`examples/NatPaths.fj`](examples/NatPaths.fj) proving `add_comm` and certified `certAddComm`).
- **Verified `CoreIR` program extraction (`Feijoa/Extract`):** static cubical residualization eliminating `PathP` witnesses and static `com`/`coe`/`fhcom`/`split`—including dependent-type `coe` across `add_comm`—with zero runtime overhead (`LIVE_CUBICAL_OP` diagnostics for stuck runtime cubical terms), default rejection of entries with non-empty transitive assumptions (`ENTRY_HAS_ASSUMPTIONS`, opt-in `--allow-erased-assumptions`), emitted provenance/erased-precondition headers, total `List Char` JSON codecs (`decodeArgsChars_encodeArgsChars`), `--verify` Lean emission checking `theorem exported_matches_ir := rfl` between printed `exported` and `exportedIR`, and standalone zero-import native C compilation (`lean -c` + `leanc`).
- **Automated audit & CI gate (`Feijoa/Audit.lean`, `scripts/verify.sh`):** enforces `45/45` explicit signature pins + required-theorem inventory + `#print axioms` policy (`43` constructive core theorems strictly within `[propext, Quot.sound]`, `2` allowlisted UTF-8 `String` CLI wrappers, `0` `sorryAx`, `0` `ofReduceBool`, `0` warnings) and full inter-layer DAG import checks across all `43` mainline Lean files ahead of **Phase 3 (`F3`)** — see [PLAN.md](PLAN.md) and [docs/capability-map.md](docs/capability-map.md).

## Build, verify, and run

Install [Elan](https://lean-lang.org/install/) and run from the repository root (`lean-toolchain` selects Lean `4.36.0` automatically):

```sh
bash scripts/verify.sh                       # full 7-gate build, tests, axiom audit, hygiene, native extraction
lake exe feijoa check examples/Path.fj       # check Cartesian cubical Path library (sym, trans, conn, symSym)
lake exe feijoa check --json examples/NatPaths.fj
lake exe feijoa extract --verify examples/NatPaths.fj --entry Examples.NatPaths.certAddComm --output /tmp/VerifyCertAddComm.lean
lake env lean /tmp/VerifyCertAddComm.lean    # kernel-verify emitted Lean matches CoreIR by rfl
lake exe feijoa extract examples/NatPaths.fj --entry Examples.NatPaths.certAddComm --output /tmp/ExtractedCertAddComm.lean
```

`tests/extraction.sh` exercises `feijoa check` across `examples/*.fj`, verifies negative CLI diagnostics (`COVER_NOT_ENTAILED`, `BAD_OVERLAP`, `BAD_CAP`, `DEPENDS_ON_AXIOM`, `ENTRY_HAS_ASSUMPTIONS`, `IMPORT_LIMIT_EXCEEDED`, `LIVE_CUBICAL_OP`) and exit codes (`1` error, `2` usage/IO, `3` out-of-fuel / import budget), checks `--allow-erased-assumptions` and same-typed entry selection, kernel-checks `--verify` emissions, compiles standalone zero-import Lean files via `lean -c` and `leanc`, and runs the native binaries on unbounded JSON inputs (including `[500000, 1] -> 500001` for `NatAdd.add`, proof-erased `NatAdd.certAdd`, and dependent-`coe` `NatPaths.certAddComm`).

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
