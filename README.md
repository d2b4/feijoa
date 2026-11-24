# Feijoa

Feijoa is a standalone theorem prover and verified program extractor for Homotopy Type Theory (HoTT), hosted and proved correct in Lean 4 (`v4.36.0`). Authors write programs and proofs together in `.fj` text files, check them with `feijoa check`, and compile runnable native executables from the checked definitions with `feijoa extract`.

Feijoa uses **Cartesian cubical type theory** so paths, transport, and univalence compute. Version 1 (`F1`–`F4`) pairs a standalone verified syntactic kernel (`feijoa check --v1-strict`) with a Mathlib-free Lean cubical PER model (`Feijoa/Model`, establishing consistency, adequacy, and `S¹` failure of UIP) and a verified extraction pipeline that lowers static cubical operations into typed `CoreIR` and standalone Lean/C executables. Version 2 (`V2`, default on `feijoa check` and `feijoa extract`) adds a certifying ergonomic front end—implicit arguments, face-monotonic cubical Miller unification, automatic `El`/`lift` coercion, `let`, `match` with structural recursion, batch cubical tactics (`by { ... }`) with HoTT-respecting `rewrite`, `--goals`, and `--emit-v1`—backed by a verified skeleton validator (`Feijoa/Frontend/V2/Validate.lean`) and the unmodified `V1` kernel ([Vision](docs/vision.md) · [Architecture](docs/design/README.md) · [`V2` Elaborator](docs/design/v2-elaborator.md) · [Extraction trust boundary](docs/design/extraction.md)).

## Quick start

**Prerequisites:** [Elan](https://lean-lang.org/install/) (which installs the pinned Lean `4.36.0` toolchain from [lean-toolchain](lean-toolchain) and `leanc`), plus Bash and Python 3 for the verification and benchmark scripts.

```sh
# 1. Check the zero-assumption V2 proof of Ω¹(S¹) ≃ ℤ (V2.LoopSpace.loopSpaceEquiv, 81 decls, assumptions: [])
lake exe feijoa check examples/v2/LoopSpace.fj

# 2. Emit canonical V1 source from V2 and independently re-verify it under --v1-strict
lake exe feijoa check --emit-v1 examples/v2/Prelude.fj > /tmp/Prelude.fj
lake exe feijoa check --emit-v1 examples/v2/LoopSpace.fj > /tmp/LoopSpace.fj
lake exe feijoa check --v1-strict --root /tmp /tmp/LoopSpace.fj

# 3. Extract a certified V2 program and verify printed Lean = CoreIR in Lean's kernel (rfl)
lake exe feijoa extract --verify examples/v2/NatList.fj --entry V2.NatList.certAppend --output /tmp/VerifyCertAppend.lean
lake env lean /tmp/VerifyCertAppend.lean

# 4. Extract a standalone zero-import native C program from V2.LoopSpace and run it on JSON input
#    (run `lean -c` inside the output directory so Lean derives the module name cleanly from the relative path)
lake exe feijoa extract examples/v2/LoopSpace.fj --entry V2.LoopSpace.windDecodePos3 --output /tmp/WindPos3.lean
(cd /tmp && unset LEAN_PATH LEAN_SRC_PATH && lean -c WindPos3.c WindPos3.lean && leanc -o wind_pos3 WindPos3.c && ./wind_pos3 '[]')
# -> {"inl":3}

# 5. Run the full 7-gate verification suite (build, tests, axiom/signature audit, hygiene/DAG, CLI & native C tests)
bash scripts/verify.sh

# 6. Replay reproducible V1/V2 checking, native C, and hot-loop univalence benchmarks
bash scripts/bench.sh
```

Ready-to-check zero-assumption libraries include the ergonomic `V2` suite ([`examples/v2/Prelude.fj`](examples/v2/Prelude.fj), [`examples/v2/NatList.fj`](examples/v2/NatList.fj), [`examples/v2/LoopSpace.fj`](examples/v2/LoopSpace.fj) proving `Ω¹(S¹) ≃ ℤ`) as well as all 10 `V1` examples ([`examples/NatAdd.fj`](examples/NatAdd.fj), [`examples/Funext.fj`](examples/Funext.fj), [`examples/Path.fj`](examples/Path.fj), [`examples/NatPaths.fj`](examples/NatPaths.fj), [`examples/Univalence.fj`](examples/Univalence.fj), [`examples/BinNat.fj`](examples/BinNat.fj), [`examples/List.fj`](examples/List.fj), [`examples/Circle.fj`](examples/Circle.fj)), all accepted identically under both default `V2` and `--v1-strict`.

## Where the project stands (Single-source ownership)

Version 1 (`F1`–`F4`, Milestones `M1.0`–`M4.8`) and Version 2 (`V2` certifying ergonomic front end & tactics, Milestones `M5.0`–`M5.5`) are complete and verified locally on x86-64 Linux with Lean `4.36.0`, zero Mathlib dependencies, zero warnings, zero `sorry`/`admit`/`axiom`/`partial`/`unsafe`/`native_decide`/`implemented_by`/`extern`/`csimp`/`opaque`, and zero kernel modifications for `V2`. Rather than duplicating volatile counts here, each authoritative source owns its domain:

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
| [Project plan](PLAN.md) | Phases 0–5 (`M1.0`–`M4.8` v1 + `M5.0`–`M5.5` `V2` complete), post-`V2` tracks, exit gates, and risk register |
| [Capability map](docs/capability-map.md) | Current verification state of fragments `F0`–`F4`, subsystems (`V1`/`V2`), PoCs, and defects |
| [Research log](docs/research-log.md) | Living log of open questions (`Q1`–`Q10`), empirical trials, reproducible benchmarks, and revised hypotheses |
| [Organization](docs/organization.md) | Lean module DAG, modular test layout, verification gates (`scripts/verify.sh`), and workflow |
| [Testing guide](docs/testing.md) | Layer-to-fast-test routing, CLI exit codes, standalone compile recipe, and gate self-tests |
| [Decisions](docs/decisions.md) | Architectural decision records (ADR-01 through ADR-15) |
| [PoC program](docs/pocs.md) | All seven concluded architectural PoCs (PoCs 1–6 for v1 and [PoC 7](docs/pocs.md#poc-7-bounded-v2-certifying-elaborator-and-statement-skeleton-validator) for `V2`) |
| [System design](docs/design/README.md) | Checking architecture comparison, CLI contract, trust boundaries, and links to all 7 technical specs ([rule sheet](docs/design/rule-sheet.md), [kernel](docs/design/kernel.md), [model](docs/design/model.md), [language](docs/design/language.md), [`V2` elaborator](docs/design/v2-elaborator.md), [correctness](docs/design/correctness.md), [extraction](docs/design/extraction.md)) |
| [Prototype notes](docs/prototype.md) | Record of the retained `F0` Boolean path prototype (`Feijoa/Cubical.lean`) |
