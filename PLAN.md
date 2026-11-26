# Feijoa Project Plan

Feijoa's version 1 deliverable is a **standalone, machine-verified batch checker (`feijoa check`) and verified program extractor (`feijoa extract`)** for Cartesian cubical type theory, written and proved sound in Lean 4 (`v4.36.0`). See [docs/vision.md](docs/vision.md) for the product boundary, [docs/design/README.md](docs/design/README.md) for the system architecture, and [docs/capability-map.md](docs/capability-map.md) for live status.

## Where the plan stands (2026-11-26)

Phases 0–9 are concluded: fragments `F1`–`F5c`, the `V1`/`V2` front ends, `V3` tooling and the
semantic extraction bridge are in mainline with their theorems pinned. Their milestones and exit
gates are recorded in [docs/plan-history.md](docs/plan-history.md). Phase 10 is active:

- `M10.0` (PoC 11) and `M10.0r` (closure of the 2026-11-26 full-repository review) are concluded.
- `M10.1` (`F6a` set quotients, core) is next.

This file owns active scope, the risk register and the next step. It does not repeat live counts:
[Feijoa/Audit.lean](Feijoa/Audit.lean) and [scripts/verify.sh](scripts/verify.sh) own the theorem
inventory, and [docs/capability-map.md](docs/capability-map.md) owns current state and open defects.

## Roadmap and phase gates

The project advances through staged phases (`F1`–`F5c`, `V1`–`V3`, and Phase 8 hardening). Every phase ends with an **observable end-to-end exit gate** and keeps `main` green. Risky bets are resolved up front by time-boxed PoCs ([docs/pocs.md](docs/pocs.md)) rather than discovered mid-rewrite.

```mermaid
flowchart LR
    P0["Phase 0: Decision PoCs\n(PoC 1–4 + Owner ADRs)"]
    P1["Phase 1: F1 Vertical Slice\n(Dependent Path Core +\ncheckFiles + Nat Extract +\nAudit & verify.sh)"]
    PoC5["PoC 5 Gate\n(Cofibrations + com +\nNbE Speed)"]
    P2["Phase 2: F2 Full Kan Core\n(Cofibrations, Systems,\ncom on all F1 types,\nF2 Model)"]
    PoC6["PoC 6 Gate\n(Static ua/Glue\nResidualization)"]
    P3["Phase 3: F3 Univalent Core\n(Tarski U l, Glue, ua,\nVerified Univalent Extract)"]
    P4["Phase 4: F4 & v1 Release\n(S1, List, L5 Completeness,\nM4.7–M4.8 Hardening)"]
    PoC7["PoC 7 Gate (M5.0)\n(V2 Certifying Elab &\nSkeleton Validator)"]
    P5["Phase 5: V2 Ergonomic Front End\n(M5.1–M5.5: Implicits, Miller Metas,\nmatch, HoTT rewrite, Ω¹(S¹) ≃ ℤ)"]
    PoC8["PoC 8 Gate (M6.0)\n(coeSusp/coeTrunc,\ntruncSqTy, 2-Cocycle)"]
    P6["Phase 6: F5 Parameterized HITs\n(M6.1–M6.4: Susp A, π₂(S²) ≠ 0,\nTrunc A, Non-Splitting)"]
    PoC9["PoC 9 Gate (M6.5–M6.6)\n(Rules Split + Lvl Algebra\n& eval0 Bridge)"]
    P6b["Phase 6b: F5b Universe Poly\n(M6.7–M6.9: def.{u, v}, ua.{1} on U 0,\nAuto Level Inference & Extract)"]
    PoC10["PoC 10 Gate (M6.10–M6.11)\n(Residualize/Universe Split +\nSwan Id & Strict J Spike)"]
    P6c["Phase 6c: F5c Swan's Id\n(M6.12–M6.14: Id, idIn/reflId,\nStrict J, id_s1_not_uip)"]
    P7a["Phase 7a Speedup\n(8.72× Conv.lean)"]
    P7b["Phase 7b: V3 Tooling\n(M7.1–M7.6: Verified Prefix Cache,\n.fjc Disk Cache, feijoa lsp & Agent Bridges)"]
    P8["Phase 8: Library, Docs & Quality\n(M8.1–M8.5: Doc/Link Gate, Unified V2.Prelude,\ndocs/guide.md, Obs Adequacy & Monolith Splits)"]
    P9["Phase 9: HoTT Foundations, V2 Ergonomics\n& Semantic Extraction Bridge (M9.1–M9.4)"]
    P10["Phase 10: F6 Core & V2 Structures\n(PoC 11: Quot A R, Pushout,\nV2 structure/records over Σ)"]
    P11["Phase 11: Stage 3 TCB, Cold Speed\n& Library Tooling"]
    P12["Phase 12: Quince-Convergence Library\n(Order, Algebra, Dedekind Reals,\nTopology, Measure/Prob, Cat, MDPs)"]

    P0 --> P1 --> PoC5 --> P2 --> PoC6 --> P3 --> P4 --> PoC7 --> P5 --> P7a --> PoC8 --> P6 --> PoC9 --> P6b --> PoC10 --> P6c --> P7b --> P8 --> P9 --> P10 --> P11 --> P12
```

---

### Phase 10: Core Calculus `F6` & `V2` Structures for Quince-Scale Mathematics (`M10.0`–`M10.4`)

**Goal:** Supply the exact minimal core and surface primitives required for a scalable HoTT mathematics library covering algebra, analysis, topology, category theory, and measure/probability without bloating the verified `V1` kernel.

- **Entry gate (cleared 2026-11-25, on a project report) — [PoC 11](docs/experiments/poc11-f6-quot-pushout.md):** *The spike was never committed, so the figures in this bullet cannot be replayed; the exit gate below restates what `M10.1`–`M10.4` must prove in mainline instead of relying on them.* Ephemeral Lean `4.36.0` spike (`1,940` LOC, `6.24 s`, `0` warnings, `0` casts, `12/12` theorems strictly within `[propext, Quot.sound]`) validated both `Quot A R` (`quotTrunc` 4-boundary determinism `mstep_det`, binder-minimal `quotEqTy`/`quotSetTy`, filler-based `coeQuot`, `QuotRel.res`, `quotTrunc_ok`, non-trivial mod-2 `Nat` separation) and `Pushout A B C f g` (`glueP f g c r`, Cavallo–Harper 1-`fhcom` `coePushoutGlueReduct`, `PushoutRel.res`, empty-span separation, and `Pushout Unit Unit Bool` 1-cochain loop separation), locking [docs/design/rule-sheet.md](docs/design/rule-sheet.md#8-fragment-f6-set-quotients-quot-a-r-and-homotopy-pushouts-pushout-a-b-c-f-g).
- **Sequenced milestones (`M10.0`–`M10.4`):**
  1. **`M10.0` (concluded 2026-11-25) — PoC 11 Spike & Rule-Sheet §8 Lock:** Validated `Quot A R` & `Pushout A B C f g` in Lean `4.36.0`, recorded [PoC 11](docs/experiments/poc11-f6-quot-pushout.md), locked [rule-sheet.md §8](docs/design/rule-sheet.md#8-fragment-f6-set-quotients-quot-a-r-and-homotopy-pushouts-pushout-a-b-c-f-g).
  2. **`M10.0r` (concluded 2026-11-26) — Closure of the full-repository review:** An external review under the verified-prover rubric (Edition 3) accepted the mathematical results and found defects `D4`–`D11`, listed with reproductions in [docs/capability-map.md §4](docs/capability-map.md#4-open-defects). This batch closes them before any `F6` code lands, because `M10.2` extends the same validator:
     - **`D4`/`D5` — statement fidelity of the default `V2` front end.** A parameter named like a generated induction-hypothesis binder (`_ih<depth>`), or a `let` whose right-hand side a later binder shadowed, was silently captured: an accepted file computed and stated something other than its text. `etmToSExpr` now refuses any by-name reference that would resolve to a nearer binder (`NAME_CAPTURE`), generated binders are picked fresh, and `V2Matches` gained freshness premises for `V1`-only binders plus a `blocked` set for zeta-`let` names under term and dimension binders ([v2-elaborator.md](docs/design/v2-elaborator.md#binder-hygiene-defects-d4d5), [ADR-17](docs/decisions.md#adr-17-name-based-validation-with-explicit-binder-hygiene)).
     - **`D6` — gates.** The escape-hatch scan now lexes character literals, bans `+native`, kernel-skipping options and non-resource `set_option`s, and has a raw-text net for attribute syntax. Gate `[4/7]` maps every accepting entry point `Main.lean` calls to a pinned theorem about that function; the `--cache-dir` checker gained its own pins.
     - **`D7`–`D9` — tools and boundaries.** The agent tools no longer report `ok` with an open goal; imports never resolve from the working directory; an unwritable cache is a warning; an LSP frame without a usable length ends the session; the daemon refuses a socket directory it does not own.
     - **`D10` — resource bounds.** `--timeout-ms` adds a wall-clock budget, since `--fuel` bounds depth and not work. A step budget inside the kernel stays open (Phase 11).
     - **`D11` — evidence and status drift.** Every PoC report states whether its spike can be replayed; concluded phases moved to [docs/plan-history.md](docs/plan-history.md); stated counts are either removed or checked by a gate.
     - **Tests that would have caught these** are described in [docs/testing.md §5](docs/testing.md#5-test-design-lessons-from-the-2026-11-26-review): renaming invariance, verdict parity between entry points, reason-checked gate controls, and an entry-point-to-theorem map.
  3. **`M10.1` (active) — `F6a` Set Quotients Core (`Quot A R`):** Implement `Ty.quot`, `Tm.{quotIn,quotEq,quotTrunc,quotRec,coeQuot,cQuot}` across `Syntax`, `Rules`, `Kernel` (`L1`–`L5`), `Model` (`RelPer`, `QuotRel`/`QuotExp`, `Kan/Quot.lean`, `Interp/Quot.lean`, proving `quot_empty_rel_disjoint` & `quot_parity_zero_ne_one` strictly in `[propext, Quot.sound]`), `Extract`, and `Audit`.
  4. **`M10.2` — `F6a` Front End (`V1` + `V2`), Adversarial `Validate.lean` Tests & `examples/v2/Quotient.fj`:** `V1` + `V2` parsing/elaboration/validation + adversarial `Validate.lean` bypass suite + zero-assumption `examples/v2/Quotient.fj` (`isSetQuot`, `quotInd`, quotient effectiveness, quotient `ℤ := Quot (Nat * Nat) (~)`, arithmetic & ring laws, certified native extraction).
  5. **`M10.3` — `V2` Named Structures (`structure` / `extends` / `.field` over nested `Σ`) & `examples/v2/Algebra.fj`:** Zero kernel changes; verified in `Validate.lean` with adversarial red-team suite, enabling Quince's single-definition refinement hierarchy (`Preorder → Poset → Lattice`, `Magma → Semigroup → Monoid → Group → AbGroup → Ring`).
  6. **`M10.4` — `F6b` Homotopy Pushouts (`Pushout A B C f g`) Core + Front End + `examples/v2/Pushout.fj`:** `Ty.pushout`, `Tm.{inlP,inrP,glueP,pushoutRec,coePushout,cPushout}`, Cavallo–Harper `coePushoutGlueReduct`, `Kan/Pushout.lean`, `Interp/Pushout.lean`, `pushout_empty_inl_ne_inr` & `pushout_bool_loop_ne_refl`, and zero-assumption `examples/v2/Pushout.fj` (Joins, Wedges, Cofibers, `Susp A ≃ Pushout Unit Unit A`, `S¹ ≃ Pushout Unit Unit Bool`, `S³ := Join S¹ S¹`).

**Phase 10 Exit gate (open):** Phase 10 concludes when all of the following hold on `main` under `bash scripts/verify.sh`:

1. **Earlier results still hold.** Every theorem pinned before Phase 10 keeps its exact statement; `Model.consistency`, `adequacy_obs` and `adequacy_obs_eq` are re-proved over the rules extended with `Quot` and `Pushout`, within `[propext, Quot.sound]`.
2. **`F6a` separation at path level.** For a non-trivial relation (parity on `Nat`), no closed term inhabits the path type between the two classes (`quot_parity_zero_ne_one` stated as emptiness of a `PathP`, not only as a judgmental inequality), and `quot_empty_rel_disjoint` holds.
3. **`F6b` separation at path level.** `pushout_empty_inl_ne_inr` and `pushout_bool_loop_ne_refl` are stated as emptiness of the corresponding path types.
4. **Kernel.** `checkSig_sound`, fuel monotonicity and annotated completeness extend to the new formers, with negative tests for each new boundary condition.
5. **Front end.** `examples/v2/Quotient.fj`, `Algebra.fj` and `Pushout.fj` check with empty assumption lists and round-trip through `--emit-v1` and `--v1-strict`; every new binder form is covered by `tests/alpha_invariance.py` templates and by adversarial pairs in `FeijoaTests/V2.lean`; every new `V1`-only binder or zeta-expanded form has an entry in the binder-hygiene table.
6. **Extraction.** At least one certified entry per new former runs natively with an independently known answer, including a boundary input.
7. **Evidence.** Any spike used to gate a design choice is committed before it is retired, and its report carries a `Replay` line naming that commit.

---

### Phase 11: Stage 3 Extraction TCB Reduction, Cold Batch Speed & Library Tooling (Planned)

**Goal:** Shrink the remaining native-extraction TCB and keep batch checking fast as library size scales from `~10` to `100+` modules.

- **Stage 3 [EmitLean.lean](Feijoa/Extract/EmitLean.lean) TCB reduction:** Replace hand-maintained `standaloneRuntimePrelude` duplication with generated or proof-checked equivalence against `Feijoa/Extract/{CoreIR,Codec}.lean`, and evaluate an optional source-replay `--verify-replay` check.
- **Cold batch kernel optimization:** Profile `Feijoa/Kernel/{Conv,Eval}` on heavy libraries (`examples/v2/Identity.fj` `~1.39 s` cold, `~885 ms` in `qinvToEquiv`) and eliminate hot-path overhead (plus optional fast verified multi-module batch reuse across large library trees).
- **Library scaling & distribution:** Multi-root module search (`lib/` vs `examples/`), selective/qualified import controls in `V2`, editor client packaging (VS Code / Neovim over `feijoa lsp`), hosted CI running `scripts/verify.sh`, and repository license when desired.

- **Follow-ups from the 2026-11-26 review (not blocking `M10.1`):**
  - *`let` under a shadowing binder.* The elaborator refuses with `NAME_CAPTURE` when zeta-expansion would capture. Lowering such a `let` to its β-redex form whenever the body does not depend on the definition would accept more programs without renaming.
  - *Kernel step budget.* `--timeout-ms` bounds time from outside the verified core; a step counter threaded through `whnf`/`conv` would make the bound deterministic and reproducible across hosts. It changes kernel signatures and their proofs, so it needs its own design note.
  - *Numeric literals.* A unary numeral of depth `10^4` needs raised fuel and minutes to check; literals with a verified binary representation are a language change for the owner to schedule.
  - *Module provenance in reports.* The check report names modules but not the file each came from; adding a `sources` field is a JSON schema change to make together with a compatibility policy.
  - *Distribution.* A license, a hosted CI workflow that runs `scripts/verify.sh`, and a compatibility statement for `.fj` syntax, CLI and JSON output are prerequisites for outside use.

---

### Phase 12: Quince-Convergence Mathematical Library Track (`lib/`, Planned)

**Goal:** Progressively build and migrate Quince's mathematical domains into computational cubical HoTT in Feijoa—eliminating `funext`/`ua`/HIT axioms (passing classical hypotheses such as excluded middle or choice explicitly only where mathematically required, e.g., Dedekind real completeness) while gaining verified native C extraction for computable algorithms:

1. **Foundations:** Unified `Prelude`, `Equiv`, `Hedberg`, `HProp`/`HSet`, subtypes, set quotients (`F6a`).
2. **Order Theory:** Preorders, posets, lattices, complete lattices, Galois connections, DCPOs, fixed-point theorems.
3. **Algebra:** `ℤ`, `ℚ`, monoids, groups, subgroups/quotients, rings, ideals, fields, vector spaces.
4. **Analysis:** Dedekind reals (tracking classical hypotheses explicitly), metric spaces, continuity, limits, sequences/series.
5. **Topology:** Point-set topology, synthetic homotopy theory (`S¹`, `S²`, `Hopf`, pushouts, `S³`, van Kampen).
6. **Category Theory:** Precategories, univalent categories, functors, natural transformations, adjunctions, limits.
7. **Measure Theory, Probability, Statistics & MDPs:** σ-algebras, measures, distributions, statistical theorems, and finite/discounted Markov decision processes with verified native extraction for computable solvers.

---

## Risk register

| Risk | Severity | Current status & active signal | Mitigation / Fallback |
| --- | --- | --- | --- |
| **R1: Dimension-indexed fibrant universe & HIT model (`F3`–`F5c`)** | Low | **Resolved across `F1`–`F5c` (`M3.7`–`M8.4`):** Mathlib-free Kripke open-dimension cubical PER (`Feijoa/Model/`, modular `Universe/*`, `Kan/*`, `Interp/*` with binary ground-`eval0` bridge + `HitSoundness.lean`) proved full `F1`–`F5c` consistency, generalized open-level universe separation, full recursive `ObsTy` observable adequacy (`adequacy_obs`/`adequacy_obs_eq`) & `sum_inl_inr_disjoint`/`list_nil_cons_disjoint`, `S¹` `¬ UIP` for both `PathP` (`circle_loop_refl_path_empty`) and Martin-Löf `Id` (**`id_s1_not_uip`**), `id_bool_disjoint`, `Susp Empty` pole separation, constructive **`π₂(S²) ≠ 0` (`susp_s1_surf_refl_path_empty`)**, `Trunc Empty` emptiness (`trunc_empty_empty`), and `Trunc` non-splitting (`trunc_no_choice_bool`) strictly within `[propext, Quot.sound]` (`26` audited model theorems) | Revisit only if future cell complexes (e.g. pushouts, general HIT schemas) require a presheaf rewrite |
| **R2: Dual-scope binder churn (`Fin` vs. `Nat`)** | Low | **Resolved across `F1`–`F5c`:** Well-scoped `Fin` needed **0 dependent syntax casts** across all mainline `F1`–`F5c` files (incl. `Susp`, `Trunc` via `PathP`-encoded `truncSqTy`, declaration-scoped `Lvl` without a 3rd AST index, and Swan `Id` reusing `tsubst2` with `0` terms in `Cof`) | Monitor only if future indexed inductives introduce arithmetic index casts (`n + k`) |
| **R3: Direct parser/elaborator proof burden slows grammar iteration** | Low | **Cleared across `F1`–`F5c` (`M3.3`, `M4.2`, `M4.4`, `M6.2`, `M6.4`, `M6.8`, `M6.13`, `M7.5`):** Direct LL(1) `V1` parser (now strictly lazy in `parseAll`, `parseCofAll`, and `parseLvlAll`) + elaborator keeps all 6 clauses of `checkCharModules_sound` directly verified within `[propext, Quot.sound]`, while `V2` ergonomics live in `Frontend/V2/` (ADR-07 / ADR-15) | Keep new surface sugar in `V2` validated by `Validate.lean` |
| **R4: Face-decider DNF expansion or nested `Glue` face splits slow checking** | Low | **Resolved (`Phase 7a` + `M6.14` + `M7.5` `scripts/bench.sh`):** Batch default `V2` checks `UniversePoly.fj` **`71.4 ms`**, `Prelude.fj` `143.3 ms`, `NatList.fj` `191.7 ms`, `Suspension.fj` **`205.4 ms`**, **`LoopSpace.fj` (`Ω¹(S¹) ≃ ℤ`, `81` decls) `327.4 ms`**, `Truncation.fj` (`83` decls) **`351.0 ms`**, and `Identity.fj` (`98` decls) **`1,198.1 ms`**; interactive `feijoa lsp` incremental tail edits check **`LoopSpace.fj` in `8.70 ms` (`37.8×`)** and **`Identity.fj` in `7.16 ms` (`162.6×`)**! | Monitor batch `V1` kernel checking if future libraries exceed ~200 declarations per file |
| **R5: `Glue`/`com` residualization code blowup or dynamic universe paths** | Low | **Resolved across `F1`–`F5c` (`M3.5`–`M9.4`):** Static residualization + `letIn` + verified `CoreIR.optCase` (`natCase`/`listCase`, fixing simultaneous-recursion blowup so `V2.Hedberg.certDecEqNat [500000, 500000]` runs in `~19 ms`) + `--lift-bool` + `listFoldHost` + `.app` polymorphic monomorphization + `Id`/`idRec`/`coeId` erasure & lowering + certified `hasErasedInputPreconds` + `Feijoa.Bridge` end-to-end semantic adequacy extracts `negByUA`, `V2.NatList.certAddComm`, `ListOps.mapSucc` (20k), `V2.Equiv.certCompNeg`, `V2.Hedberg.certDecEq{Nat,ListNat}`, `V2.LoopSpace.windDecode{Pos3,Neg2}`, `V2.Hopf.certHopfWinding`, `V2.Suspension.certSuspEmptyBit`, `V2.Truncation.certTrunc{Bit,Two}`, polymorphic `V2.UniversePoly.certPoly{UA,LiftNat}`, and Swan-`Id` `V2.Identity.certId{Add,NotByUA}` cleanly to standalone native C | Fall back to verified interpreter backend only if future workloads need unbounded dynamic `ua` |
| **R6: Scope creep into tactics, LSP, or Mathlib-scale libraries** | Low | **Controlled:** v1 (`F1`–`F4`), `V2`, `Phase 7a` speedup, Phase 6 (`F5` `Susp A` & `Trunc A`), Phase 6b (`F5b` universe polymorphism), Phase 6c (`F5c` Swan's `Id`), Phase 7b (`V3` `.fjc` cache & `feijoa lsp`), Phase 8 hardening, and Phase 9 HoTT libraries/ergonomics/`Feijoa.Bridge` all shipped strictly on scope | Keep hosted CI, binary packaging, licensing, and future `F6` HITs cleanly PoC-gated |
| **R7: Audit drift (unpinned theorem signatures, missing theorems, dead doc links, or DAG bypasses)** | Low | **Mitigated (`M2.6`–`M9.4`):** All **`99/99`** headline declarations carry matching explicit signature pins + `REQUIRED_THEOREMS` check in Gate `[4/7]` (`Feijoa/Audit.lean`); Gate `[5/7]` mechanically enforces every inter-layer DAG edge (including `LSP` strictly above `CLI` and `Bridge` strictly above `Model`+`CLI`) plus `sorry`/`admit`/`axiom`/`partial`/`unsafe`/`native_decide`/`implemented_by`/`extern`/`csimp`/`opaque` bans; Gate `[7/7]` mechanically validates all Markdown relative links/anchors and `tools/*.py` syntax; `scripts/test-verify-gates.sh` runs `29` negative-control self-tests across Gates `[4/7]`, `[5/7]`, and `[7/7]` | Keep Gates `[4/7]`, `[5/7]`, `[7/7]` + `test-verify-gates.sh` synced with any future public theorem, layer, or doc surface |
| **R8: Cubical face-context & Miller unification complexity (`V2`)** | Low | **Resolved across `F1`–`F5c` (`M5.2`–`M9.3`):** `faceMonotonic` (`Feijoa.Kernel.entailsDec` freeze) and complete `inferETmType?` + `ELvl` unification (`unifyLvl`) pass `META_SCOPE_ESCAPE`/`META_FACE_ESCAPE`/`UNSOLVED_LEVEL_META` negative tests and cleanly elaborated all `10` unified `examples/v2/` libraries (`Equiv`, `Hedberg`, `LoopSpace`, `Hopf`, `Suspension`, `Truncation`, `UniversePoly`, `Identity`) | Revisit only if future work adds higher-order universe-level constraint solving (`max ?u ?v =?= ...`) |
| **R9: Statement/`def`-body skeleton validator complexity & soundness (`V2`)** | Medium | **Hardened again after the 2026-11-26 review (`M10.0r`):** the review found two capture classes the rule-by-rule red team had missed (`D4` generated binders, `D5` zeta-`let` under a shadowing binder); both are closed in the relation and the elaborator, and the risk stays Medium until `tests/alpha_invariance.py` and the binder-hygiene table have covered `F6` binders. Earlier state: **Hardened in mainline (`M5.1`–`M9.2`):** Factored `V2Leaf`/`V2UnOp`/`V2BinOp` + capture-free `lamWild` keeps `Validate.lean` compact and fast; `loadV2ModuleGraph_sound` (`[propext, Quot.sound]`), `checkV2ModMatches_sound` (`[propext]`), 7-clause `checkV2CharModules_sound`, and 7-clause `checkV2CharModulesWithHints_sound` (`[propext, Quot.sound]`) are pinned in `Audit.lean` with `36` adversarial `Validate.lean` bypass regressions + `§41` tampered-hint regressions in `FeijoaTests/V2.lean` | Preserve `Validate.lean` separation and adversarial red-team tests (`AGENTS.md` #9) for any future surface sugar |
| **R10: `V2` elaboration + `V1` recheck latency overhead** | Low | **Resolved (`M5.5`–`M9.3` `scripts/bench.sh`):** After fixing eager `V1` `parseAll` (`M7.5`), default `V2` checking adds only **`~2%–10%`** over `Emit->V1` across the unified `examples/v2/` library, while warm `.fjc` revalidated hits save `V2` elaboration cleanly and `feijoa lsp` incremental prefix reuse runs in **`~7–9 ms`** | Keep `scripts/bench.sh` Sections 1–4 tracking `V2/V1`, `--cache-dir`, and incremental LSP latency |
| **R11: Cache tampering, stale dependency reuse, or LSP framing bugs (`V3`)** | Low | **Resolved (`M7.2`–`M7.5`):** `checkV2CharModulesWithHints_sound` & `check{SModules,DeclPrefix}_resume_sound` proved in `[propext, Quot.sound]` and pinned in `Feijoa/Audit.lean`; `--cache-dir` always re-runs `Validate.lean` + verified `V1` kernel (rejecting tampered `.fjc` with exit `1` `CACHE_TAMPERED` under `--strict-cache` and healing under default `--cache-dir`); transitive invalidation, `lastGood` downstream preservation, and LSP 3.17 negative protocol controls (`-32700`, `-32002`, `-32601`, `-32600`, `exit` `0`/`1`) verified in `FeijoaTests/V2.lean`, `FeijoaTests/LSP.lean`, and `tests/extraction.sh` | Keep adversarial cache/LSP negative suites in Gate `[3/7]` and Gate `[6/7]` *2026-11-26 (`M10.0r`):* the audit now pins the strict hint-assisted checker that `--cache-dir` actually runs (`D6`), a cache that cannot be written is a warning (`D8`), and a frame without a usable length ends the LSP session (`D8`). |

## Immediate next step

**`M10.0` (PoC 11) and `M10.0r` (review closure) are concluded.** The review found the default front end accepting a statement that was false as written, so the validator work in `M10.2` starts from the binder-hygiene table in [docs/design/v2-elaborator.md](docs/design/v2-elaborator.md#binder-hygiene-defects-d4d5): each new binder form adds a row there, an adversarial pair, and a renaming-invariance template before it is called done. Immediate execution order: **`M10.1`** (`F6a` Set Quotients `Quot A R` core across `Syntax`, `Rules`, `Kernel` `L1`–`L5`, `Model`, `Extract`, `Audit`) → **`M10.2`** (`F6a` `V1` + `V2` front end + `examples/v2/Quotient.fj`) → **`M10.3`** (`V2` named `structure`/`extends`/`.field` over nested `Σ` + `examples/v2/Algebra.fj`) → **`M10.4`** (`F6b` Homotopy Pushouts `Pushout A B C f g` + `examples/v2/Pushout.fj`).
