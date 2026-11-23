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

**Version 1 (Phases 0–4, Fragments `F1`–`F4`, Milestones `M1.0`–`M4.6`) is complete and verified** on Lean `4.36.0` ([lean-toolchain](lean-toolchain)), strictly Mathlib-free across `54` mainline Lean modules (`60,372` LOC, `0` warnings, `0` `sorry`/`admit`/`axiom`/`partial`/`unsafe`/`native_decide`):

- **Verified `F1`–`F4` cubical core (`Feijoa/Syntax`, `Feijoa/Rules`, `Feijoa/Kernel`, `Feijoa/Model`):** dual-scoped dependent path, Kan, univalent, list, and circle HIT core (`Empty`, `Unit`, `Bool`, `Nat`, `Sum`, `List A`, `S¹`, `Π` βη, `Σ` βη, `PathP`, global `Sig`, Cartesian cofibrations `=, ∨, ∧, ∀` with sound & complete DNF/unifier decider `entailsDec`, `abort`, `split`, dependent `com`, Cohen-style `fhcom`, predicative Tarski universes `U l`/`El`/`lift`/level-indexed codes, `Glue`/`glue`/`unglue`, Angiuli et al. §2.11–§2.12 `com` in `Glue`/`U l`, `listRec`, and `s1Rec` with `base`/`loop`/`fhcom` rules); face-aware fuel-bounded bidirectional kernel with **Layer `L1`–`L4` soundness** (`checkDecl_sound`, `checkSig_sound`) and **Layer `L5` fuel monotonicity & annotated bidirectional completeness** (`whnfTy_mono`, `whnfTm_mono`, `convTy_mono`, `convTm_mono`, `checkSig_mono`, `checkDecl_complete`, `checkSig_complete`, `BidirSig_sound`, conversion-free `canonSig_complete`, plus the formal unannotated β-redex boundary counterexample `unannotated_beta_redex_uncheckable`); and full `F1`–`F4` Mathlib-free stratified open-dimension cubical PER model (`Model.sigWf_sound`, `Model.consistency`, `Model.bool_disjoint`, `Model.nat_injective`, `Model.adequacy_bool`/`nat`/`nat_eq`/`list`/`list_eq`, `Model.list_nil_cons_disjoint`, `Model.path_bool_disjoint`, `Model.universe_level_disjoint`, `Model.path_empty_bool_disjoint`, and constructive higher-homotopy non-triviality **`Model.circle_loop_ne_refl`** proving `loop ≠ refl`, all strictly within `[propext, Quot.sound]`).
- **Directly verified `V1` front end & CLI (`Feijoa/Frontend`, `Feijoa/CLI`, [Main.lean](Main.lean)):** multi-file `.fj` lexer, LL(1) parser (`1,582` LOC), acyclic deduplicating import loader (`--max-imports`), scope resolver, transitive assumption ledger, human/`--json` diagnostics, 6-clause `checkCharModules_sound` / `CLI.checkFiles_sound`, and zero-assumption standard library examples ([`examples/Path.fj`](examples/Path.fj), [`examples/NatPaths.fj`](examples/NatPaths.fj), [`examples/Univalence.fj`](examples/Univalence.fj), [`examples/BinNat.fj`](examples/BinNat.fj), [`examples/List.fj`](examples/List.fj) with polymorphic `length`/`append`/`map`/`reverse`/`flatten` + `append_length`/`length_map`/`certAppend`, and [`examples/Circle.fj`](examples/Circle.fj) deriving `succPredIntEquiv` via `haEquiv`, `uaSuccInt`, `helix : S1 -> U 0`, `winding : PathP (_. S1) base base -> Sum Nat Nat`, and judgmental theorems `winding_{refl,loop,invLoop,loop2,cancel}` checked in `179 ms`).
- **Verified `CoreIR` program extraction (`Feijoa/Extract`):** static cubical, `Glue`/`ua`, and `S¹` residualization (`Feijoa/Extract/Reduce.lean`, `Feijoa/Extract/Residualize.lean`) eliminating `PathP` witnesses, `F2`-skeleton `coe`, `S¹` inside proofs/closed winding computations, and static `com_glue`/`com_pi`/`com_sigma`/`com_u` with `IRExpr.letIn` sharing, tail-recursive `natFoldHost` & `listFoldHost`, verified `List Char` JSON codecs (including `[...]` lists), opt-in `--lift-bool`, default `ENTRY_HAS_ASSUMPTIONS` rejection (`--allow-erased-assumptions`), emitted provenance/erased-precondition headers, `--verify` Lean emission (`theorem exported_matches_ir := rfl`), and standalone zero-import native C compilation (`lean -c` + `leanc`; `mapSucc` processes 20,000-element JSON lists in `36.5 ms` with O(1) stack, and all 6 `Examples.Circle.wind*` exports execute natively in `2.5–3.2 ms`).
- **Automated audit & CI gate (`Feijoa/Audit.lean`, `scripts/verify.sh`):** enforces `65/65` explicit signature pins + required-theorem inventory + `#print axioms` policy (`63` constructive core theorems—including all `15` full-`F4` `Feijoa.Model.*` theorems and all `11` Layer `L5` theorems—strictly within `[propext, Quot.sound]`, `2` allowlisted UTF-8 `String` CLI wrappers, `0` `sorryAx`, `0` `ofReduceBool`, `0` warnings) and full inter-layer DAG import checks across all `54` mainline Lean files — see [PLAN.md](PLAN.md) and [docs/capability-map.md](docs/capability-map.md).

## Build, verify, and run

Install [Elan](https://lean-lang.org/install/) and run from the repository root (`lean-toolchain` selects Lean `4.36.0` automatically):

```sh
bash scripts/verify.sh                       # full 7-gate build, tests, axiom audit, hygiene, native extraction
lake exe feijoa check examples/Univalence.fj # check F3 univalence (Equiv, ua, negByUA, negByUARev, β-theorems)
lake exe feijoa check examples/List.fj       # check F4 polymorphic List A + append_length / certAppend
lake exe feijoa check examples/Circle.fj     # check F4 Circle S¹ + helix + winding_{refl,loop,invLoop,loop2,cancel}
lake exe feijoa extract --verify examples/List.fj --entry Examples.ListOps.certAppend --output /tmp/VerifyCertAppend.lean
lake env lean /tmp/VerifyCertAppend.lean     # kernel-verify emitted Lean matches CoreIR by rfl
lake exe feijoa extract examples/Circle.fj --entry Examples.Circle.windLoop2 --output /tmp/ExtractedWindLoop2.lean
lake exe feijoa extract --lift-bool examples/Univalence.fj --entry Examples.Univalence.dynUA --output /tmp/ExtractedDynUA.lean
```

`tests/extraction.sh` exercises `feijoa check` across all `examples/*.fj` (including `Univalence.fj`, `BinNat.fj`, `List.fj`, and `Circle.fj`), verifies negative CLI diagnostics (`COVER_NOT_ENTAILED`, `BAD_OVERLAP`, `BAD_CAP`, `INVALID_UNIVERSE_LEVEL`, `BAD_GLUE_BOUNDARY`, `PATH_BOUNDARY_MISMATCH`, `DEPENDS_ON_AXIOM`, `ENTRY_HAS_ASSUMPTIONS`, `IMPORT_LIMIT_EXCEEDED`, `LIVE_CUBICAL_OP`) and exit codes (`1` error, `2` usage/IO, `3` out-of-fuel / import budget), checks `--allow-erased-assumptions`, `--lift-bool`, and same-typed entry selection, kernel-checks `--verify` emissions, compiles standalone zero-import Lean files via `lean -c` and `leanc`, and runs native binaries on unbounded JSON inputs (including `[500000, 1] -> 500001` for `add`/`certAdd`/`certAddComm`/`natAddViaParity`, 20,000-element lists for `ListOps.mapSucc`, nested lists for `flattenNat`, and all 6 `Examples.Circle.wind*` winding-number entries).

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
