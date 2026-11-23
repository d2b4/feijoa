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
| **`F2`** | `F1` + Cartesian cofibrations (`=, ∨, ∧, ∀`), `abort`, `split`, dependent `com`, Cohen `fhcom` | verified (`Cof`, `CofEntails`, face-indexed `F2` rules) | verified (`dsubst`, `faceWeaken`, `faceCut`, `tsubst`, `sigWeaken`) | verified (`entailsDec` sound & complete; face-aware `checkDecl_sound`/`checkSig_sound`) | verified (`consistency`, `bool_disjoint`, `nat_injective`, `adequacy_bool`, `adequacy_nat`, `path_bool_disjoint` in `[propext, Quot.sound]`) | partial (`Cof` decidable & complete; bidirectional term completeness in Phase 4) | verified (`F2` `V1` syntax, `checkCharModules_sound`, `CLI.checkFiles_sound`, checked `examples/Path.fj` & `examples/NatPaths.fj`; see `D2` for >256-import CLI loader bug) | verified to `CoreIR` (`extract_sound`, `extractToIR_sound_erased`, static `com`/`coe`/`fhcom`/`split` + dependent `coe` erasure, `LIVE_CUBICAL_OP`); qualified for native/erased-precondition use (`D3`) |
| **`F3`** | `F2` + predicative Tarski `U l`, `El`, `lift`, `Glue`, computational `ua` | absent | absent | absent | absent | absent | absent | absent (PoC 6 cleared; mainline `F3` next) |
| **`F4`** | `F3` + Circle `S¹`, `List`, optional Swan `Id` (ADR-13) | absent | absent | absent | absent | absent | absent | absent (`List` recursive extraction) |

Notes:
- `F0` is documented in [prototype.md](prototype.md). On 2026-11-21, `lake build`, `lake test`, and `tests/extraction.sh` pass on Lean `4.36.0`; `#print axioms` on `Expr.reduce_correct`, `Checked.endpoints_correct`, and `Checked.extract_correct` reports `[propext]` only.
- `F1`–`F4` share one evolving `Feijoa/` codebase (ADR-14) and are specified in [design/rule-sheet.md](design/rule-sheet.md).

## 2. Subsystems and verification infrastructure

| Subsystem | Target path | State | Notes / Next step |
| --- | --- | --- | --- |
| Toolchain & Lake build | `lean-toolchain`, `lakefile.toml` | verified | Pinned `v4.36.0`; `Feijoa`, `FeijoaAudit`, `feijoa`, `FeijoaTests`, `FeijoaExperiments` targets active |
| Axiom & signature audit | `Feijoa/Audit.lean` | partial (`D1`) | Audits `#print axioms` on `45` headline declarations (`0` forbidden axioms, `43/45` strictly `[propext, Quot.sound]`); `34/45` currently have explicit `example` signature pins (`11` remaining pins + required-inventory gate tracked in `D1` / `M2.6`) |
| Unified verification gate | `scripts/verify.sh` | partial (`D1`) | Enforces 7 gates (toolchain, warning-free build, tests, `Audit.lean` axiom policy, hygiene/`Experiments` scan, extraction, `git diff --check`); adding expected theorem inventory and full inter-layer DAG check in `M2.6` (`D1`) |
| Negative test corpus | `FeijoaTests/Negative.lean` | verified (`F1`–`F2`) | Dedicated negative suite active (`F0`, `F1`, and `F2` cofibrations, Kan kernel, front end, `LIVE_CUBICAL_OP` extraction, JSON codecs, and CLI JSON diagnostics/exit codes `1`/`2`/`3` in `tests/extraction.sh`); expanding in `M2.6` and `F3`–`F4` |
| CLI (`check` / `extract` / `--json`) | `Feijoa/CLI/`, `Main.lean` | partial (`D2`, `D3`) | `feijoa check [--fuel N] [--json] [--root DIR]` and `feijoa extract [--verify] [--output]`; `checkFiles_sound` & `extractFromFiles_sound` audited. Open fixes in `M2.6`: `Main.lean` 256-step import loader (`D2`) and `extractFromFiles_sound` entry-name binding / erased-field axiom policy (`D3`) |
| Verified JSON codecs | `Feijoa/Extract/Codec.lean` | verified | Total `List Char` JSON codec for all 5 `DataTy`s + `HostArgs`; unbounded round-trip theorems pinned in `Audit.lean` (`[propext, Quot.sound]`) |
| Dual-mode Lean emitter | `Feijoa/Extract/EmitLean.lean` | partial (`D3`) | Emits standalone zero-import Lean (compiled via `lean -c`/`leanc` on `add`, `certAdd`, `sumDemo`, `coeNat`, `transportCert`, `certAddComm`) and `--verify` files checking `exported = IRExpr.eval exportedIR () := rfl` between the two printed forms; source-to-`exportedIR` binding and erased-precondition metadata tracked in `D3` |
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

Tracked from the 2026-11-22 independent `F2` milestone audit and scheduled for remediation in `M2.6` ([PLAN.md](../PLAN.md#milestone-m26-pre-phase-3-hardening--f2-audit-remediation)) ahead of Phase 3 (`F3`):

| ID | Area | Severity | Defect & closure check |
| --- | --- | --- | --- |
| **D1** | `Feijoa/Audit.lean`, `scripts/verify.sh` | Medium | **Incomplete signature pin coverage & partial DAG gate:** `34` of `45` `#print axioms` declarations in `Feijoa/Audit.lean` have explicit `example : ... :=` signature pins (`11` lack pins, including `Kernel.checkType_sound`, `Model.sigWf_sound`, `Frontend.loadModuleGraph_sound`); `scripts/verify.sh` enforces no required theorem list and scans only `Feijoa.Experiments` imports rather than every inter-layer DAG edge. *Closure:* pin `45/45` signatures, check every `#print axioms` target against an `example` pin + required-theorem inventory, and enforce all layer DAG edges in Gate `[5/7]`. |
| **D2** | `Main.lean` (`loadImportsIO`) | Medium | **Silent truncation at 256 import-loader steps:** `loadProjectMap` supplies a fixed `256` steps to `loadImportsIO` (charging even duplicate imports) and returns the partial map on exhaustion, causing `checkFiles` to misreport an existing 257th file as `MISSING_MODULE` (exit `1`) regardless of `--fuel`. *Closure:* deduplicate before charging budget, expose configurable `--max-imports` (or unbounded worklist), return an explicit exit-`3` resource diagnostic on exhaustion, and test neighboring graph sizes + a genuinely missing import. |
| **D3** | `Feijoa/CLI/Extract.lean`, `Feijoa/Extract/EmitLean.lean` | High | **Extraction certificate & erasure boundary gaps:** (1) `extractFromFiles_sound` omits `parseQualifiedEntry entry = some (out.entryDecl.mod, out.entryDecl.source.name)` and `out.leanSource = emitLeanModule ...`; (2) `--verify` checks `exported = IRExpr.eval exportedIR () := rfl` between two printed expressions from the same `prog.ir` rather than independently re-binding `exportedIR` to the `.fj` source entry (and standalone mode inlines a separate runtime prelude); (3) exporting an entry whose *own* erased proof field uses an `axiom` (e.g., `def witness : Sigma (s : Nat) * PathP ... := (zero, premise)`) succeeds without warning, and erased input preconditions (e.g., `transportCert`) are not surfaced in emitted metadata. *Closure:* strengthen `extractFromFiles_sound`, surface source entry / assumption list / erased preconditions in export metadata (and reject non-empty `entryDecl.assumptions` by default unless explicitly opted in), and test both in-domain and out-of-domain erased calls plus a same-typed entry-distinction check. |
