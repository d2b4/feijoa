# Capability Map

This file tracks the current verification and implementation state of Feijoa's language fragments, subsystems, proof-of-concept experiments, and open defects. It holds **current state only**; history lives in `git log`.

**States:**
- `verified`: implemented in mainline `Feijoa/`, covered by Lean theorems pinned in `Feijoa/Audit.lean` with passing `#print axioms` checks, positive/negative tests, and `scripts/verify.sh`.
- `prototype`: implemented with partial Lean proofs and tests, not yet meeting full v1 specification or audit contract.
- `partial`: started in mainline `Feijoa/` with some components or proofs remaining.
- `absent`: not started.
- `n/a`: does not apply to this row.

## 1. Language fragments

| Fragment | Scope | Syntax & Rules | Stability | Kernel Soundness | Model Cons & Adeq | Completeness / Dec | V1 File Check (`checkFiles`) | Extraction (`extract_sound`) |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| **`F0`** | Single Boolean path (`Feijoa/Cubical.lean`) | prototype | n/a | prototype (boundary check) | n/a | prototype (symbolic reduction) | n/a (Lean constructors only) | prototype (2-row `Table`, native test passes) |
| **`F1`** | Dependent path core (`Empty`, `Unit`, `Bool`, `Nat`, `Sum`, `Π` βη, `Σ` βη, `PathP`, global `Sig`) | verified | verified | verified | verified | absent | verified (`checkCharModules_sound` + `CLI.checkFiles_sound`) | verified (`extract_sound`, `extractToIR_sound_erased`, `CLI.extractFromFiles_sound`, `Codec` round-trip, native `leanc` verified) |
| **`F2`** | `F1` + Cartesian cofibrations (`=, ∨, ∧, ∀`), `abort`, `split`, dependent `com`, Cohen `fhcom` | verified (`Cof`, `CofEntails`, face-indexed `F2` rules) | verified (`dsubst`, `faceWeaken`, `faceCut`, `tsubst`, `sigWeaken`) | verified (`entailsDec` sound & complete; face-aware `checkDecl_sound`/`checkSig_sound`) | verified (`consistency`, `bool_disjoint`, `nat_injective`, `adequacy_bool`, `adequacy_nat`, `path_bool_disjoint` in `[propext, Quot.sound]`) | partial (`Cof` decidable & complete; term completeness deferred) | verified (`F2` `V1` syntax, `checkCharModules_sound`, `CLI.checkFiles_sound`, checked `examples/Path.fj` & `examples/NatPaths.fj`) | verified (static `com`/`coe`/`fhcom`/`split` + dependent `coe` erasure, `LIVE_CUBICAL_OP` diagnostics, native `coeNat`/`transportCert`/`certAddComm` verified) |
| **`F3`** | `F2` + predicative Tarski `U l`, `El`, `lift`, `Glue`, computational `ua` | absent | absent | absent | absent | absent | absent | absent (PoC 6 cleared; mainline `F3` next) |
| **`F4`** | `F3` + Circle `S¹`, `List`, optional Swan `Id` (ADR-13) | absent | absent | absent | absent | absent | absent | absent (`List` recursive extraction) |

Notes:
- `F0` is documented in [prototype.md](prototype.md). On 2026-11-21, `lake build`, `lake test`, and `tests/extraction.sh` pass on Lean `4.36.0`; `#print axioms` on `Expr.reduce_correct`, `Checked.endpoints_correct`, and `Checked.extract_correct` reports `[propext]` only.
- `F1`–`F4` share one evolving `Feijoa/` codebase (ADR-14) and are specified in [design/rule-sheet.md](design/rule-sheet.md).

## 2. Subsystems and verification infrastructure

| Subsystem | Target path | State | Notes / Next step |
| --- | --- | --- | --- |
| Toolchain & Lake build | `lean-toolchain`, `lakefile.toml` | verified | Pinned `v4.36.0`; `Feijoa`, `FeijoaAudit`, `feijoa`, `FeijoaTests`, `FeijoaExperiments` targets active |
| Axiom & signature audit | `Feijoa/Audit.lean` | verified | Pins exact headline theorem signatures and enforces `#print axioms` via `scripts/verify.sh` |
| Unified verification gate | `scripts/verify.sh` | verified | Enforces toolchain, warning-free build, tests, `Audit.lean` axiom policy, hygiene/DAG scan, extraction, `git diff --check` |
| Negative test corpus | `FeijoaTests/Negative.lean` | verified (`F1`–`F2`) | Dedicated negative suite active (`F0`, `F1`, and `F2` cofibrations, Kan kernel, front end, `LIVE_CUBICAL_OP` extraction, JSON codecs, and CLI JSON diagnostics/exit codes `1`/`2`/`3` in `tests/extraction.sh`); expanding across `F3`–`F4` |
| CLI (`check` / `extract` / `--json`) | `Feijoa/CLI/`, `Main.lean` | verified (`F1`–`F2`) | `feijoa check [--fuel N] [--json] [--root DIR]` and `feijoa extract [--verify] [--output]`; `checkFiles_sound` & `extractFromFiles_sound` pinned in `Audit.lean` |
| Verified JSON codecs | `Feijoa/Extract/Codec.lean` | verified | Total `List Char` JSON codec for all 5 `DataTy`s + `HostArgs`; unbounded round-trip theorems pinned in `Audit.lean` (`[propext, Quot.sound]`) |
| Self-certifying Lean emitter | `Feijoa/Extract/EmitLean.lean` | verified (`F1`–`F2`) | Standalone zero-import native C compilation (`NatAdd.add`, proof-erased `certAdd`, `sumDemo`, `Path.coeNat`, dependent-`coe` `Path.transportCert`, and `NatPaths.certAddComm` transporting across `add_comm`) and `--verify` Lean-kernel `exported_matches_ir := rfl` tested in `tests/extraction.sh` |
| `V2` elaborator, metavariables & tactics | `Feijoa/Frontend/Elab/` | absent | Phase 4 (after `F1`–`F3` `V1` end-to-end pipeline works) |
| `V3` LSP server & module cache | `Feijoa/LSP/` | absent | Post-v1 |

## 3. Proof-of-concept experiments

Tracked in [pocs.md](pocs.md). Update state to `in-progress`, `concluded (<link to report>)`, or `dropped` as each runs.

| PoC | Gates | State | Report |
| --- | --- | --- | --- |
| PoC 1: Cubical presheaf model in Lean 4 | ADR-03, ADR-12 | concluded | [poc1-presheaf-model.md](experiments/poc1-presheaf-model.md) |
| PoC 2: Binder representation shootout | ADR-06 | concluded | [poc2-binders.md](experiments/poc2-binders.md) |
| PoC 3: Annotated `.fj` file checker + soundness | ADR-07 | concluded | [poc3-file-check.md](experiments/poc3-file-check.md) |
| PoC 4: Unbounded `Nat` extraction + self-certifying emission | ADR-11 | concluded | [poc4-nat-extract.md](experiments/poc4-nat-extract.md) |
| PoC 5: Cofibrations, `com`, and fuel-bounded NbE speed | Phase 2 (`F2`) | concluded | [poc5-cubical-nbe.md](experiments/poc5-cubical-nbe.md) |
| PoC 6: Computational univalence extraction (`ua`) | ADR-11 (`F3` extract) | concluded | [poc6-ua-extract.md](experiments/poc6-ua-extract.md) |

## 4. Open defects

(none)
