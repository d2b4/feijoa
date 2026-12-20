# Phase 12 Stage-3 Review: Widen, Hold, or Stop?

- **Date:** 2026-11-30. **Library commit:** `3a40617` (`main`, 47 modules: 37 ported Quince files + 9 `Foundations` modules + `Lib`). **Quince:** `d2b4/quince` at `b351c18` (read-only).
- **Replay:** run `python3 scripts/verify_lib.py` (`47` modules, `46` besides `Lib`, **`28.2 s`**, `0` assumptions) and inspect [lib/LEDGER.md](../../lib/LEDGER.md), [m12-1-library-pilot.md](m12-1-library-pilot.md), [m12-2-algebra-tower.md](m12-2-algebra-tower.md), and [m12-3-integers-rationals.md](m12-3-integers-rationals.md).
- **Status (2026-12-19): hold lifted for the Dedekind-reals pilot.** The owner decided on #351 to build ADR-19 instance arguments and then lift this review's hold for one pilot, `M12.4`, the port of Quince's Dedekind cuts (#405). The reasons are the ADR-19 trial's results (#374): no stage needed a kernel change and every statement checked identically, lemma applications carrying a hand-written hierarchy path fell from 16 of 46 to 1, and neither stop condition of #350 was met. Instance arguments were built (#383, #384, #385), and `ring` and `linarith` had been built for this review's other prerequisites. A stage that needs a kernel change, or a Phase 12 stop condition met during the pilot, would change the decision. The recommendation below is kept as written on 2026-11-30; [PLAN.md Phase 12](../../PLAN.md#phase-12-library-ported-from-quince-lib-m121m123-and-a-review) records the decision.
- **Plan:** [PLAN.md Phase 12](../../PLAN.md#phase-12-library-ported-from-quince-lib-m121m123-and-a-review). **ADR:** [ADR-19](../decisions.md#adr-19-explicit-structures-first-instance-search-gated-on-the-algebra-tower).

## Recommendation: **Hold**

Keep `lib/` (`47` modules, `7,752` code lines, `1,186` declarations, **`28.2 s`** gate time, **`0` assumptions**) as Feijoa's verified mathematical foundation for Feijoa's own cubical developments and certified native extraction work. **Do not widen into Quince's Dedekind reals right now**, and **do not stop/discard the library**.

The data from `M12.1`–`M12.3` makes both halves of this decision sharp:

1. **Why not *stop*:** All three Phase 12 stages succeeded without triggering a single stop condition. The port proved that Feijoa's verified cubical core (`F1`–`F6b`), `M10.3` structures, `M10.3s` sections, `F6a` set quotients, and zero-trust `V1`/`V2` pipeline can state and check real HoTT/algebra/order-theory/rational-arithmetic mathematics (`37` Quince files, `3,895 → 5,649` lines = **`1.45×`**, `28.2 s` total gate time, `0` mis-stated declarations). The library now provides verified, computable `Nat`, `Int`, `Q` (with decidable equality, order, and trichotomy), `OrderTheory` DCPOs, `Hierarchy` algebra/orders, and `SyntheticHomotopy` Syllepsis at negligible maintenance cost.
2. **Why not *widen* now (into Dedekind reals):** `PLAN.md` framed *widen* as "design a ring tactic, then port the Dedekind reals." Inspecting Quince's Dedekind reals tree (`Numbers/RationalsArchimedean.v`, `ArchimedeanRationals.v`, `ConstructiveReals.v`, `Cuts*.v`, `Reals/Dedekind.v`: **28 files, ~3,800 lines**) shows that a ring tactic alone is **insufficient**:
   - Those 28 files contain **`36` `cring_paths` calls**, **`13` `cfield_paths` calls**, and **`125` `linarith` calls** (backed in Quince by 1,035 lines of `Linarith*.v` rational reflection and 663 lines of `CRingTactic.v` / `CFieldTactic.v`), totaling **`174` algebraic/order automation invocations**.
   - Simultaneously, `M12.2` measured that explicit structure passing already reaches **`3.54×` char / `4.06×` token statement length**, **`47.8%–50.4%` hand-written hierarchy paths**, and **`92.9%` operator share** at `OrderedField` — and Dedekind reals sit *above* `OrderedField` and `ArchimedeanField`.
   - Widening into Dedekind reals without first building (a) ADR-19 instance arguments + infix operators, (b) verified reflective `ring`/`field`/`linarith` automation, and (c) fixing the V2 `let`-expansion slowdown would spend substantial effort fighting missing surface/tactic ergonomics rather than advancing Feijoa's unique strengths (verified cubical core + certified native C extraction).

---

## 1. Complete Phase 12 Quantitative Summary (`M12.1`–`M12.3`)

Every number below is measured directly from [lib/LEDGER.md](../../lib/LEDGER.md) and `python3 scripts/verify_lib.py` at `3a40617`.

| Stage | Scope | Modules | Rocq lines | Feijoa lines | Ratio | Emitted decls | `ms/decl` range | Defects filed |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| `M12.1` | Pilot (12 files) + `Hierarchy.Orders` + 7 DCPO files | 20 | 1,982 | 2,747 | **1.39×** | 423 | `0.3–477.0` | `D13`, `D15`, `D16`, `D17` (all closed) |
| `M12.2` | Algebra tower (`Operations` through `OrderedField`) | 9 | 974 | 1,312 | **1.35×** | 278 | `0.0–16.1` | 0 (documented V2 `let` perf issue) |
| `M12.3` | Integers (`Int*`) & Rationals (`Rationals*` over `F6a` `Quot`) | 8 | 939 | 1,590 | **1.69×** | 200 | `1.8–13.1` | 0 (confirmed V2 `let` perf issue) |
| **Ported total** | **All ported Quince modules** | **37** | **3,895** | **5,649** | **1.45×** | **901** | **`0.0–477.0`** | **4 filed, 4 closed** |
| `Foundations` | Feijoa support (`Prelude`, `Equiv`, `Relations`, `Logic`, `Truncation`, `Naturals`, `Identity`, `Quotient`, `Integers`) | 9 | n/a | 2,103 | n/a | 285 | `0.0–6.5` | — |
| **Grand total** | **All `lib/` besides `Lib.fj`** | **46** | **3,895** | **7,752** | — | **1,186** | **`0.0–477.0`** | **Gate time: `28.2 s` (`0` assumptions)** |

### Stop-Condition Audit (`PLAN.md` Phase 12)

| Stop condition | Threshold | Measured result | Status |
| --- | --- | --- | --- |
| False or mis-stated declaration accepted | `> 0` | `0` (all 46 modules kernel-checked via `--v1-strict` + `lib/statements/` snapshots) | **Clear** |
| Feijoa lines per Rocq line after 5 files | `> 3.0×` | **`1.45×`** overall (`1.39×` `M12.1`, `1.35×` `M12.2`, `1.69×` `M12.3`; max file `Syllepsis` `4.35×`, next highest `RationalsRing` `2.43×`) | **Clear** |
| Files needing a Feijoa change before stating | `> 1 in 3` | `0/9` in `M12.2`, `0/8` in `M12.3` (all `M12.1` prerequisites & defects closed on `main`) | **Clear** |
| Library gate wall-clock time | `> 600 s` | **`28.2 s`** (`4.7%` of budget; `21×` headroom) | **Clear** |
| Statement unclassifiable against Quince | any | `0` (`100%` of declarations classified and reviewed in `lib/LEDGER.md`) | **Clear** |

---

## 2. What Phase 12 Taught Us About Feijoa's Language & Tooling

1. **Kernel expressiveness and speed are no longer the bottleneck.**
   - `F6a` set quotients (`Quot` + `Quotient_rec2` with definitional pair β), `F5c` Swan `Id` (4-path `Syllepsis`), `F5a` `Trunc`, `M10.3` structures with `extends`, and `M10.3s` sections handled every Quince construction through `RationalsOrderedField.v` cleanly with `0` assumptions and `28.2 s` total checking time across 47 modules.
   - Even 3-loop `Syllepsis` (`D17` closed in `M10.0d`) and quotient rational arithmetic (`Q_half_plus_third`, `Q_trichotomy_computes`) compute definitionally and verify in milliseconds.
2. **Explicit structures work through `OrderedField`, with measured ergonomic ceilings (ADR-19).**
   - `M12.2` measured `1.57×` surface / `2.04×` expanded char length (`3.54×` at `OrderedField`), `47.8%–50.4%` hierarchy-path share on lemma applications, and `24.5%` overall / `92.9%` `OrderedField` operator share.
   - At `M12.3`'s concrete instances (`Int`, `Q`), explicit structures were noticeably *less* painful than in generic `Hierarchy/OrderedField.fj` (`1.42×–1.69×` except `IntSign`/`RationalsRing`), because concrete operations (`plus_Q`, `le_Q`) need no section-variable hierarchy paths — except where lemmas invoke generic hierarchy theorems (`group_eq_of_op_inv`, `intdom_mult_cancel_l`, `strict_ordered_ring_plus_lt_r`).
   - If the library ever widens to polymorphic analysis over abstract `IsArchimedeanField` / `IsOrderedField` carriers, ADR-19's thresholds are met and restricted instance arguments + infix notations become strongly justified.
3. **Lack of user-defined inductive types shows up most on finite-tag data (`Int`).**
   - Encoding `Int` as `Sum Nat (Sum Unit Nat)` works semantically and computes identically, but inflated `Foundations.Integers` (`822` lines) and nested case-splits in `IntSign.fj` (`2.25×`) and `RationalsField.fj` (`1.95×`).
4. **V2 `let`-expansion is a real compiler performance bug worth fixing regardless of *hold* vs. *widen*.** *(Fixed 2026-12-01, issue #97.)*
   - Nested `let` bindings (both unannotated structure projections in `ApartRing.fj` / `OrderedField.fj` and annotated `Int` bindings in `RationalsRing.fj` / `RationalsOrder.fj`) caused **`7×–40×` V2 elaboration slowdowns** (`68 s → 1.7 s` in `OrderedField.fj`, `5.0 s → 0.29 s` in `RationalsRing.fj`) while `--v1-strict` stayed fast. The fix (issue #97) zonks before zeta-substituting; sharing a `let` used several times remains open (#98).
5. **Warm LSP tooling (`tools/feijoa-lsp-ctl.py`) proved its value once cross-file invalidation was fixed (PR `#86`).**
   - Authoring all 19 modules of `M12.2` + `M12.3` with the fixed warm daemon ran at `60–320 ms` per incremental edit with zero restarts and 100% batch verdict parity.

---

## 3. Options Evaluated

### Option A: *Widen* (ring/linarith tactics + Dedekind reals)
- **What it actually requires (measured against Quince `b351c18`):**
  1. Fix V2 `let`-expansion in `Feijoa/Frontend/V2/Elab/`.
  2. Trial ADR-19 restricted instance arguments + infix operator notation (since Dedekind reals layer `Cuts` over `OrderedField` / `ArchimedeanField`).
  3. Design and certify *both* a polynomial ring/field normalizer (`36` `cring_paths` + `13` `cfield_paths`) **and** a rational linear-arithmetic solver (`125` `linarith` calls across `Cuts*.v`), either by `V2` proof-producing tactics or verified reflection in `lib/`.
  4. Port 28 files (~`3,800` Rocq lines, ~`5,500–6,500` Feijoa lines).
- **Assessment:** High engineering cost across compiler + tactics + library, duplicating work already complete in Quince without directly exercising Feijoa's distinctive certified-extraction advantage.

### Option B: *Hold* (**Recommended**)
- **What it means:** Keep all `47` modules of `lib/` verified and green under `scripts/verify-lib.sh` (`28.2 s`, `0` assumptions), use `lib/` as the verified mathematical foundation for Feijoa's own examples, cubical proofs, and certified native C extraction (e.g., certified rational/integer extraction demos using `Foundations.Integers` and `Numbers.Rationals*`), and focus engineering effort on high-leverage Feijoa core/tooling work:
  1. Fix the `M12.2`/`M12.3` V2 `let`-expansion elaboration performance bug (`7×–40×` slowdown).
  2. Build certified native-extraction examples over `lib/` (`Int`, `Q` arithmetic/comparisons extracted to native C via `CoreIR`).
  3. Resolve remaining owner-gated design/policy issues (`#10`, `#12`, `#54`, `#57` / PR `#58`) and decide whether ADR-19 instance arguments / infix operators or user-defined inductives warrant a dedicated Phase 13.
- **Reversibility:** Fully reversible — if the owner later decides to *widen* into Dedekind reals, all 47 modules and the prerequisite checklist above are already in place and tested.

### Option C: *Stop*
- **Assessment:** Rejected. No stop condition fired, maintenance cost is low (`28.2 s` gate, `0` defects), and `lib/` already supplies verified `Foundations`, `Hierarchy`, `OrderTheory`, `SyntheticHomotopy`, `Int`, and `Q`.
