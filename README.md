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

Phase 0 (PoCs 1–6), Phase 1 (`F1`), Phase 2 (`F2`), and **Phase 3 (`F3` — Predicative Tarski Universes, `Glue`, Computational Univalence, Verified Native Extraction, and Full Mathlib-Free Stratified Cubical PER Consistency Model, `M3.0`–`M3.7`)** are complete and verified on Lean `4.36.0` ([lean-toolchain](lean-toolchain)); **Phase 4 (`F4` — Circle `S¹`, `List`, Annotated Bidirectional Completeness)** is next:

- **Verified `F1`–`F3` cubical core (`Feijoa/Syntax`, `Feijoa/Rules`, `Feijoa/Kernel`, `Feijoa/Model`):** dual-scoped dependent path, Kan, and univalent core (`Empty`, `Unit`, `Bool`, `Nat`, `Sum`, `Π` βη, `Σ` βη, `PathP`, global `Sig`, Cartesian cofibrations `=, ∨, ∧, ∀` with sound & complete DNF/unifier decider `entailsDec`, `abort`, `split`, dependent `com`, Cohen-style `fhcom`, predicative Tarski universes `U l`/`El`/`lift`/level-indexed codes, `Glue`/`glue`/`unglue`, and Angiuli et al. §2.11–§2.12 `com` in `Glue`/`U l`), face-aware fuel-bounded bidirectional kernel (`checkDecl_sound`, `checkSig_sound`), and full `F3` Mathlib-free stratified open-dimension cubical PER model (`Model.sigWf_sound`, `Model.consistency`, `Model.bool_disjoint`, `Model.nat_injective`, `Model.adequacy_bool`/`nat`/`nat_eq`, `Model.path_bool_disjoint`, `Model.universe_level_disjoint`, `Model.path_empty_bool_disjoint`, all strictly within `[propext, Quot.sound]`).
- **Directly verified `V1` front end & CLI (`Feijoa/Frontend`, `Feijoa/CLI`, [Main.lean](Main.lean)):** multi-file `.fj` lexer, LL(1) parser (`1,449` LOC), acyclic deduplicating import loader (`--max-imports`), scope resolver, transitive assumption ledger, human/`--json` diagnostics, 6-clause `checkCharModules_sound` / `CLI.checkFiles_sound`, and zero-assumption standard library examples ([`examples/Path.fj`](examples/Path.fj), [`examples/NatPaths.fj`](examples/NatPaths.fj), [`examples/Univalence.fj`](examples/Univalence.fj) deriving `Equiv`, `ua`, `negEquiv`, `negByUA`, `negByUARev`, `dynUA`, and [`examples/BinNat.fj`](examples/BinNat.fj) transporting `parityAdd` across `ua parityEquiv : PathP (_. U 0) ParityNat Nat`).
- **Verified `CoreIR` program extraction (`Feijoa/Extract`):** static cubical and `Glue`/`ua` residualization (`Feijoa/Extract/Reduce.lean`, `Feijoa/Extract/Residualize.lean`) eliminating `PathP` witnesses, `F2`-skeleton `coe`, and static `com_glue`/`com_pi`/`com_sigma`/`com_u` with `IRExpr.letIn` sharing and opt-in `--lift-bool` (`negByUA` runs at `1.80 ns/call` vs. `1.78 ns/call` direct `notBool`, **`1.01×`**; `natAddViaParity` runs `[500000, 1] -> 500001` in `4.82 ms` standalone C; `LIVE_CUBICAL_OP` rejects strict `dynUA` and `dynNatUA --lift-bool`), default `ENTRY_HAS_ASSUMPTIONS` rejection (`--allow-erased-assumptions`), emitted provenance/erased-precondition headers, total `List Char` JSON codecs, `--verify` Lean emission (`theorem exported_matches_ir := rfl`), and standalone zero-import native C compilation (`lean -c` + `leanc`).
- **Automated audit & CI gate (`Feijoa/Audit.lean`, `scripts/verify.sh`):** enforces `50/50` explicit signature pins + required-theorem inventory + `#print axioms` policy (`48` constructive core theorems—including all `11` full-`F3` `Feijoa.Model.*` theorems—strictly within `[propext, Quot.sound]`, `2` allowlisted UTF-8 `String` CLI wrappers, `0` `sorryAx`, `0` `ofReduceBool`, `0` warnings) and full inter-layer DAG import checks across all `45` mainline Lean files — see [PLAN.md](PLAN.md) and [docs/capability-map.md](docs/capability-map.md).

## Build, verify, and run

Install [Elan](https://lean-lang.org/install/) and run from the repository root (`lean-toolchain` selects Lean `4.36.0` automatically):

```sh
bash scripts/verify.sh                       # full 7-gate build, tests, axiom audit, hygiene, native extraction
lake exe feijoa check examples/Univalence.fj # check F3 univalence (Equiv, ua, negByUA, negByUARev, β-theorems)
lake exe feijoa check --json examples/BinNat.fj
lake exe feijoa extract --verify examples/Univalence.fj --entry Examples.Univalence.negByUA --output /tmp/VerifyNegByUA.lean
lake env lean /tmp/VerifyNegByUA.lean        # kernel-verify emitted Lean matches CoreIR by rfl
lake exe feijoa extract examples/BinNat.fj --entry Examples.BinNat.natAddViaParity --output /tmp/ExtractedParityAdd.lean
lake exe feijoa extract --lift-bool examples/Univalence.fj --entry Examples.Univalence.dynUA --output /tmp/ExtractedDynUA.lean
```

`tests/extraction.sh` exercises `feijoa check` across `examples/*.fj` (including `Univalence.fj` and `BinNat.fj`), verifies negative CLI diagnostics (`COVER_NOT_ENTAILED`, `BAD_OVERLAP`, `BAD_CAP`, `INVALID_UNIVERSE_LEVEL`, `BAD_GLUE_BOUNDARY`, `DEPENDS_ON_AXIOM`, `ENTRY_HAS_ASSUMPTIONS`, `IMPORT_LIMIT_EXCEEDED`, `LIVE_CUBICAL_OP`) and exit codes (`1` error, `2` usage/IO, `3` out-of-fuel / import budget), checks `--allow-erased-assumptions`, `--lift-bool`, and same-typed entry selection, kernel-checks `--verify` emissions, compiles standalone zero-import Lean files via `lean -c` and `leanc`, and runs native binaries on unbounded JSON inputs (including `[500000, 1] -> 500001` for `NatAdd.add`, `NatAdd.certAdd`, `NatPaths.certAddComm`, and univalent `BinNat.natAddViaParity`, plus both Boolean bits for `negByUA`/`negByUARev` and all 4 inputs for `dynUA --lift-bool`).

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
