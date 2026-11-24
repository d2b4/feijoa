# Feijoa

Feijoa is a standalone theorem prover and verified program extractor for Homotopy Type Theory (HoTT), hosted and proved correct in Lean 4 (`v4.36.0`). Authors write programs and proofs together in `.fj` text files, check them with `feijoa check`, and compile runnable native executables from the checked definitions with `feijoa extract`.

Feijoa uses **Cartesian cubical type theory** so paths, transport, and univalence compute. Version 1 (`F1`–`F4`) pairs a standalone verified syntactic kernel (`feijoa check`) with a Mathlib-free Lean cubical PER model (`Feijoa/Model`, establishing consistency, adequacy, and `S¹` failure of UIP) and a verified extraction pipeline that lowers static cubical operations into typed `CoreIR` and standalone Lean/C executables ([Vision](docs/vision.md) · [Architecture](docs/design/README.md) · [Extraction trust boundary](docs/design/extraction.md)).

## Quick start

**Prerequisites:** [Elan](https://lean-lang.org/install/) (which installs the pinned Lean `4.36.0` toolchain from [lean-toolchain](lean-toolchain) and `leanc`), plus Bash and Python 3 for the verification and benchmark scripts.

```sh
# 1. Check a zero-assumption univalent circle proof (helix, winding, loop_ne_refl : loop = refl -> Empty)
lake exe feijoa check examples/Circle.fj

# 2. Extract a certified list operation and verify printed Lean = CoreIR in Lean's kernel (rfl)
lake exe feijoa extract --verify examples/List.fj --entry Examples.ListOps.certAppend --output /tmp/VerifyCertAppend.lean
lake env lean /tmp/VerifyCertAppend.lean

# 3. Extract a standalone zero-import native C program and run it on JSON input
lake exe feijoa extract examples/Circle.fj --entry Examples.Circle.windLoop2 --output /tmp/WindLoop2.lean
(cd /tmp && unset LEAN_PATH LEAN_SRC_PATH && lean -c WindLoop2.c WindLoop2.lean && leanc -o wind_loop2 WindLoop2.c && ./wind_loop2 '[]')
# -> {"inl":2}

# 4. Run the full 7-gate verification suite (build, tests, axiom/signature audit, hygiene/DAG, CLI & native C tests)
bash scripts/verify.sh

# 5. Replay reproducible checking, native C, and hot-loop univalence benchmarks
bash scripts/bench.sh
```

Other ready-to-check zero-assumption examples include [`examples/NatAdd.fj`](examples/NatAdd.fj), [`examples/Funext.fj`](examples/Funext.fj), [`examples/Path.fj`](examples/Path.fj), [`examples/NatPaths.fj`](examples/NatPaths.fj), [`examples/Univalence.fj`](examples/Univalence.fj) (`negByUA`, `negByUARev`, `--lift-bool` `dynUA`), [`examples/BinNat.fj`](examples/BinNat.fj) (`natAddViaParity`), [`examples/List.fj`](examples/List.fj), and [`examples/Circle.fj`](examples/Circle.fj).

## Where the project stands (Single-source ownership)

Version 1 (`F1`–`F4`, Milestones `M1.0`–`M4.8`) is complete and verified locally on x86-64 Linux with Lean `4.36.0`, zero Mathlib dependencies, zero warnings, and zero `sorry`/`admit`/`axiom`/`partial`/`unsafe`/`native_decide`. Phase 5 (`V2` certifying ergonomic elaborator, Milestones `M5.0`–`M5.5`) is designed in [docs/design/v2-elaborator.md](docs/design/v2-elaborator.md) and gated on [PoC 7](docs/pocs.md#poc-7-bounded-v2-certifying-elaborator-and-statement-skeleton-validator). Rather than duplicating volatile counts here, each authoritative source owns its domain:

- **Active scope, milestones & post-v1 roadmap:** [PLAN.md](PLAN.md)
- **Live audited theorem signatures, axiom policy & scanned module inventory:** [Feijoa/Audit.lean](Feijoa/Audit.lean) and [scripts/verify.sh](scripts/verify.sh)
- **Fragment & subsystem verification matrix:** [docs/capability-map.md](docs/capability-map.md)
- **Exact extraction guarantees & native TCB boundary:** [docs/design/extraction.md](docs/design/extraction.md) (source-to-`CoreIR` lowering and `hasErasedInputPreconds = false` are proved in Lean; the pretty-printer, standalone runtime prelude, `lean -c`/`leanc`, and OS runtime remain in the native TCB)
- **Dated measurements, test profiling & benchmark methodology:** [docs/research-log.md](docs/research-log.md) and [scripts/bench.sh](scripts/bench.sh)

*Distribution note:* Feijoa is currently a source-built research repository verified locally via `bash scripts/verify.sh`; hosted CI workflows, binary release packaging, and a repository license file are not yet configured.

## Documentation map

| Document | What it covers |
| --- | --- |
| [Vision](docs/vision.md) | Product goal, v1 working scope, rationale, and revisable assumptions |
| [Project plan](PLAN.md) | Phases 0–5, milestones `M1.0`–`M4.8` (v1 complete), `M5.0`–`M5.5` (`V2` roadmap), exit gates, and risk register |
| [Capability map](docs/capability-map.md) | Current verification state of fragments `F0`–`F4`, subsystems, PoCs, and defects |
| [Research log](docs/research-log.md) | Living log of open questions (`Q1`–`Q10`), empirical trials, reproducible benchmarks, and revised hypotheses |
| [Organization](docs/organization.md) | Lean module DAG, modular test layout, verification gates (`scripts/verify.sh`), and workflow |
| [Decisions](docs/decisions.md) | Architectural decision records (ADR-01 through ADR-15) |
| [PoC program](docs/pocs.md) | Six concluded v1 PoCs (PoCs 1–6) and planned `V2` gate ([PoC 7](docs/pocs.md#poc-7-bounded-v2-certifying-elaborator-and-statement-skeleton-validator)) |
| [System design](docs/design/README.md) | Checking architecture comparison, CLI contract, trust boundaries, and links to all 7 technical specs ([rule sheet](docs/design/rule-sheet.md), [kernel](docs/design/kernel.md), [model](docs/design/model.md), [language](docs/design/language.md), [`V2` elaborator](docs/design/v2-elaborator.md), [correctness](docs/design/correctness.md), [extraction](docs/design/extraction.md)) |
| [Prototype notes](docs/prototype.md) | Record of the retained `F0` Boolean path prototype (`Feijoa/Cubical.lean`) |
