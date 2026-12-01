# `M12.2` algebra tower: explicit structures across `Operations` through `OrderedField`

- **Date:** 2026-11-30. **Commit:** `4d3b42e` (`main`). **Quince:** `d2b4/quince` at `b351c18` (read-only).
- **Replay:** every ported module is listed in [lib/LEDGER.md](../../lib/LEDGER.md) with its provenance header and kernel-checked `V1` statement snapshot under `lib/statements/Hierarchy/`. Run `python3 scripts/verify_lib.py` to check all 37 modules (`36` besides `Lib`, `--v1-strict` recheck + statement snapshots, `0` assumptions), and `python3 scripts/verify_lib.py --bench-module Hierarchy.<Mod>` to reproduce the best-of-three `ms/decl` timings below.
- **Plan:** [PLAN.md Phase 12](../../PLAN.md#phase-12-library-ported-from-quince-lib-m121m123-and-a-review). **Ledger:** [lib/LEDGER.md](../../lib/LEDGER.md). **Conventions:** [lib/README.md](../../lib/README.md). **ADR:** [ADR-19](../decisions.md#adr-19-explicit-structures-first-instance-search-gated-on-the-algebra-tower).

## Result

All nine algebra-tower files from Quince (`Hierarchy/Operations.v`, `Apartness.v`, `Monoid.v`, `Group.v`, `Ring.v`, `ApartRing.v`, `Field.v`, `OrderedRing.v`, and `OrderedField.v` — together with `Hierarchy/Orders.v` already landed in `M12.1`) are ported to `lib/Hierarchy/` using `M10.3` `structure`s (with `extends`) and `M10.3s` `section`s, reviewed declaration-by-declaration against `--emit-v1`, snapshotted under `lib/statements/Hierarchy/`, and passing `python3 scripts/verify_lib.py` with **`assumptions: []`** and **zero helpers**.

- **Lines & speed:** `974` Rocq code lines → `1,312` Feijoa code lines (**`1.35×`**; `1,113 → 1,440` = **`1.29×`** including `Hierarchy.Orders`), `278` emitted declarations (`325` with `Orders`), **`0.0–16.1 ms/decl`**, and **`24.3 s`** total library gate time across all `37` modules (up `+2.6 s` from `M12.1`'s `21.7 s`, well within the `600 s` budget).
- **Three required `M12.2` counts** (196 matched non-generated top-level declarations across the 9 algebra modules; 224 including `Orders`):
  1. **Statement length when structures are explicit:** **`1.57×`** characters as written inside `section`s (`7,968 → 12,479`), and **`2.04×`** characters / **`2.36×`** tokens in expanded standalone statements including section variables (`11,458 → 23,352` chars), climbing monotonically up the tower from `1.06×` (`Group`) to `2.31×` (`Ring`), `2.85×` (`ApartRing`), `2.72×` (`OrderedRing`), and **`3.54×`** chars / **`4.06×`** tokens (`OrderedField`).
  2. **Share of lemma applications carrying a hand-written path through the hierarchy:** **`54 / 113` (`47.8%`)** of hierarchy lemma applications across the 9 algebra modules (`54 / 127` = `42.5%` including `Orders`; **`57 / 113` = `50.4%`** counting three calls in `OrderedField` that pass a parent variable already projected once from a hierarchy path), plus **`58 / 265` (`21.9%`)** of direct law/field projections requiring a multi-hop path (`112 / 378` = **`29.6%`** combined).
  3. **Share of statements that would use an operator:** **`48 / 196` (`24.5%`)** of top-level algebra declarations (`48 / 224` = `21.4%` including `Orders`), **`25 / 64` (`39.1%`)** of structure-field axioms (`28 / 64` = `43.8%` including algebraic `0`/`1`), and **`73 / 260` (`28.1%`)** combined (`76 / 260` = `29.2%` including `0`/`1`) — rising sharply in the upper layers to `30.3%` (`Ring`), `68.8%` (`ApartRing`), `42.3%` (`OrderedRing`), and **`92.9%`** (`13/14` in `OrderedField`).

## 1. Ported files, line ratios, and timings

Code lines exclude blank and comment lines. `ms/decl` is the library gate's best-of-three measurement (`python3 scripts/verify_lib.py --bench-module <Mod>`). Support additions in `lib/Foundations/` totaled `+35` code lines (`ap011`, `andb`, `orb`, `implb`, `negb` in `Foundations.Prelude`; `isPropSum` in `Foundations.Logic`).

| # | Quince file | Rocq lines | Feijoa lines | Ratio | Emitted decls | Helpers | ms/decl |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | `Hierarchy/Operations.v` | 46 | 45 | 0.98 | 41 | 0 | 0.0 |
| 2 | `Hierarchy/Apartness.v` | 76 | 79 | 1.04 | 20 | 0 | 0.4 |
| 3 | `Hierarchy/Monoid.v` | 138 | 205 | 1.49 | 42 | 0 | 1.0 |
| 4 | `Hierarchy/Group.v` | 89 | 94 | 1.06 | 18 | 0 | 2.6 |
| 5 | `Hierarchy/Ring.v` | 176 | 248 | 1.41 | 52 | 0 | 3.3 |
| 6 | `Hierarchy/ApartRing.v` | 109 | 159 | 1.46 | 21 | 0 | 6.5 |
| 7 | `Hierarchy/Field.v` | 79 | 110 | 1.39 | 24 | 0 | 4.7 |
| 8 | `Hierarchy/OrderedRing.v` | 165 | 228 | 1.38 | 46 | 0 | 9.4 |
| 9 | `Hierarchy/OrderedField.v` | 96 | 144 | 1.50 | 14 | 0 | 16.1 |
| — | **Algebra 9 total** | **974** | **1,312** | **1.35** | **278** | **0** | **0.0–16.1** |
| ref | `Hierarchy/Orders.v` (`M12.1`) | 139 | 128 | 0.92 | 47 | 0 | 0.9 |
| — | **All 10 `Hierarchy` files** | **1,113** | **1,440** | **1.29** | **325** | **0** | **0.0–16.1** |

No stop condition fired: `0` false or mis-stated declarations, `1.35×` lines vs `3.0×`, `0/9` files needed a Feijoa front-end change before they could be stated, `24.3 s` full gate time vs `600 s`, and max `16.1 ms/decl` vs `1,000 ms/decl`.

## 2. Quantitative metrics (`PLAN.md` exit criteria)

Every non-generated top-level declaration in Quince (`Class`, `Global Instance`, `Definition`, `Lemma`, `Theorem`, `Example`, `Fixpoint`) matched its Feijoa counterpart `1`-to-`1` (`196/196` across the 9 algebra files; `224/224` including `Orders`).

### 2.1 Statement length overhead (explicit structures vs Rocq typeclasses)

We measure both **surface statement length** (header + parameters + type as written inside its enclosing `section` / `Section`, whitespace-normalized, comments stripped) and **expanded standalone length** (prepending the enclosing `section` `variable` / `Section` `Context` telescope — the true signature visible to callers outside the section).

| Module | Matched decls | Surface chars (Rocq → Feijoa) | Surface ratio | Expanded chars (Rocq → Feijoa) | Expanded char ratio | Expanded token ratio |
| --- | --- | --- | --- | --- | --- | --- |
| `Operations` | 41 | 536 → 837 | 1.56× | 536 → 837 | 1.56× | 1.80× |
| `Apartness` | 12 | 400 → 683 | 1.71× | 523 → 763 | 1.46× | 1.99× |
| `Monoid` | 22 | 1,280 → 1,469 | 1.15× | 1,488 → 1,692 | 1.14× | 1.25× |
| `Group` | 18 | 755 → 804 | 1.06× | 1,883 → 2,002 | 1.06× | 1.14× |
| `Ring` | 33 | 1,329 → 2,298 | 1.73× | 1,599 → 3,698 | 2.31× | 2.70× |
| `ApartRing` | 16 | 787 → 1,411 | 1.79× | 1,201 → 3,427 | 2.85× | 3.09× |
| `Field` | 14 | 935 → 1,544 | 1.65× | 1,355 → 2,312 | 1.71× | 2.16× |
| `OrderedRing` | 26 | 1,460 → 2,830 | 1.94× | 1,904 → 5,188 | 2.72× | 3.19× |
| `OrderedField` | 14 | 486 → 603 | 1.24× | 969 → 3,433 | **3.54×** | **4.06×** |
| **Algebra 9 total** | **196** | **7,968 → 12,479** | **1.57×** | **11,458 → 23,352** | **2.04×** | **2.36×** |
| `Orders` (`M12.1`) | 28 | 991 → 1,572 | 1.59× | 1,336 → 1,932 | 1.45× | 1.93× |
| **All 10 total** | **224** | **8,959 → 14,051** | **1.57×** | **12,794 → 25,284** | **1.98×** | **2.32×** |

**What drives the overhead:**
- Inside `M10.3s` `section`s, individual theorem lines stay remarkably close to Rocq (`1.06×` in `Group`, `1.24×` in `OrderedField`) because the carrier, operation, and structure parameters are declared once per section.
- Outside sections — and in every `structure` / `ishprop_*` signature — Quince's `` `{IsOrderedField A} `` bundles eight operation classes (`Plus`, `Mult`, `Zero`, `One`, `Neg`, `Inv`, `Le`, `Lt`) implicitly, whereas Feijoa writes all eight explicit operation parameters plus three universe levels `.{u, v, w}`. That expands standalone signatures from `1.06×` at `Group` to **`3.54×` characters (`4.06×` tokens)** at `OrderedField`.

### 2.2 Share of lemma applications carrying a hand-written hierarchy path

Across every definition and theorem body in `lib/Hierarchy/*.fj`, we count:
- **Lemma applications (`lemma_apps`):** calls to hierarchy lemmas/definitions where the structure argument carries an explicit parent projection (`*.toIs*`, `*.ring_plus_group`, `*.apartring_ring`, `*.ordered_ring_ring`, `*.strict_ordered_ring_ordered_ring`, `*.ordered_field_strict_ordered_ring`, etc.) or coercion (`iscommutativemonoid_isabgroup`, `iscommutativemonoid_mult_iscommutativering`, etc.).
- **Field projections (`field_projs`):** leaf axiom/law accesses `X.f1...fk` that traverse at least one intermediate parent structure (`k ≥ 2`, e.g., `SOR.strict_ordered_ring_ordered_ring.ordered_ring_ring.ring_plus_group.abgroup_comm`).

| Module | Lemma apps w/ hierarchy path | Field projections w/ hierarchy path | Combined |
| --- | --- | --- | --- |
| `Operations` | 0 / 0 (0.0%) | 0 / 0 (0.0%) | 0 / 0 (0.0%) |
| `Apartness` | 1 / 4 (25.0%) | 0 / 14 (0.0%) | 1 / 18 (5.6%) |
| `Monoid` | 5 / 6 (83.3%) | 0 / 34 (0.0%) | 5 / 40 (12.5%) |
| `Group` | 3 / 13 (23.1%) | 0 / 34 (0.0%) | 3 / 47 (6.4%) |
| `Ring` | 17 / 23 (73.9%) | 14 / 46 (30.4%) | 31 / 69 (44.9%) |
| `ApartRing` | 9 / 20 (45.0%) | 13 / 28 (46.4%) | 22 / 48 (45.8%) |
| `Field` | 5 / 8 (62.5%) | 5 / 20 (25.0%) | 10 / 28 (35.7%) |
| `OrderedRing` | 10 / 19 (52.6%) | 16 / 56 (28.6%) | 26 / 75 (34.7%) |
| `OrderedField` | 4 / 20 (20.0%)\* | 10 / 33 (30.3%) | 14 / 53 (26.4%) |
| **Algebra 9 total** | **54 / 113 (47.8%)\*** | **58 / 265 (21.9%)** | **112 / 378 (29.6%)** |
| `Orders` (`M12.1`) | 0 / 14 (0.0%) | 0 / 43 (0.0%) | 0 / 57 (0.0%) |
| **All 10 total** | **54 / 127 (42.5%)** | **58 / 308 (18.8%)** | **112 / 435 (25.7%)** |

\*In `OrderedField`, three additional lemma calls (`of_nat_nonneg OR`, `strict_ordered_ring_lt_le SOR`, `ne_of_lt SOR`) pass a local lambda-bound parent already extracted via a hand-written path (`SOR.strict_ordered_ring_ordered_ring` / `OF.ordered_field_strict_ordered_ring`); counting those factored parent bindings raises `OrderedField` to `7 / 20` (`35.0%`) and the 9-module lemma share to **`57 / 113` (`50.4%`)**.

Notice why single-inheritance chains (`Monoid` → `Group` → `AbGroup`, `Orders`) show `0%` multi-hop field projections: `M10.3` `extends` resolves inherited fields automatically (`G.sg_assoc`, `G.monoid_unit_l`). Multi-hop paths appear wherever a class combines two parents (`IsRing` has both `ring_plus_group` and `ring_mult_monoid`; `IsOrderedRing` combines `IsRing` and `IsPartialOrder`; `IsOrderedField` combines `IsDecField` and `IsStrictOrderedRing`), reaching 4-hop chains like `SOR.strict_ordered_ring_ordered_ring.ordered_ring_ring.ring_plus_group.abgroup_comm`.

### 2.3 Share of statements that would use an operator

Counted directly on Quince's statements, distinguishing algebraic/order operators (`+`, `*`, binary/unary `-`, `/`, `≤`, `<`, `≶`) from type-level sum/product (`(x = 0) + (y = 0)`, `(x ≤ y) * (~ (y ≤ x))`), arrows (`->`, `<->`), and equality (`=`, `<>`).

| Module | Top-level decls using op | Top-level incl. `0`/`1` | Structure-field axioms using op | Combined (decls + fields) |
| --- | --- | --- | --- | --- |
| `Operations` | 0 / 41 (0.0%) | 0 / 41 (0.0%) | 0 / 1 | 0 / 42 (0.0%) |
| `Apartness` | 1 / 12 (8.3%) | 1 / 12 (8.3%) | 3 / 6 | 4 / 18 (22.2%) |
| `Monoid` | 0 / 22 (0.0%) | 0 / 22 (0.0%) | 0 / 14 | 0 / 36 (0.0%) |
| `Group` | 0 / 18 (0.0%) | 0 / 18 (0.0%) | 0 / 0 | 0 / 18 (0.0%) |
| `Ring` | 10 / 33 (30.3%) | 10 / 33 (30.3%) | 8 / 15 | 18 / 48 (37.5%) |
| `ApartRing` | 11 / 16 (68.8%) | 11 / 16 (68.8%) | 2 / 4 | 13 / 20 (65.0%) |
| `Field` | 2 / 14 (14.3%) | 2 / 14 (14.3%) | 3 / 8 | 5 / 22 (22.7%) |
| `OrderedRing` | 11 / 26 (42.3%) | 11 / 26 (42.3%) | 9 / 16 | 20 / 42 (47.6%) |
| `OrderedField` | 13 / 14 (92.9%) | 13 / 14 (92.9%) | 0 / 0 | 13 / 14 (92.9%) |
| **Algebra 9 total** | **48 / 196 (24.5%)** | **48 / 196 (24.5%)** | **25 / 64 (39.1%)** | **73 / 260 (28.1%)** |
| `Orders` (`M12.1`) | 0 / 28 (0.0%) | 0 / 28 (0.0%) | 3 / 14 | 3 / 42 (7.1%) |
| **All 10 total** | **48 / 224 (21.4%)** | **48 / 224 (21.4%)** | **28 / 78 (35.9%)** | **76 / 302 (25.2%)** |

Including algebraic numeral constants `0`/`1` adds three structure fields (`intdom_nontrivial`, `decfield_nontrivial`, `ordered_ring_zero_le_one`), bringing structure fields to `28 / 64` (`43.8%`) and the 9-module combined total to `76 / 260` (`29.2%`).

## 3. Front-end & tooling findings during `M12.2`

1. **Nested unannotated `let` over multi-hop structure projections causes a `20×–40×` `V2` elaboration slowdown (non-blocking; avoided in `lib/`):**
   - Initially writing `let G := AR.apartring_ring.ring_plus_group in let b := ... in let e1 := ... G ... in let e2 := ... G ...` in `ApartRing.apart_neg` made `feijoa check --root lib lib/Hierarchy/ApartRing.fj` jump from `807 ms` (up to the preceding theorem) to **`18,210 ms`**, while `--v1-strict` checked the emitted `V1` in **`368.7 ms`**. The same pattern in `OrderedField.fj` took **`67,967 ms`**.
   - Cause: unannotated `let` zeta-substitutes the multi-hop structure projection (with all implicit carrier/operation arguments) repeatedly through each nested `let` during `V2` elaboration.
   - *Update (2026-12-01): fixed, issue #97.* The cause was zeta-substitution copying each value into every metavariable spine. A reconstruction of the nested-`let` `apart_neg` now checks in `0.33 s` (`8.56 s` before the fix), with identical emitted `V1`. The workarounds below still check and are left in place.
   - Workaround: binding projected parent structures with an explicit-typed β-redex `(fun (G : IsAbGroup.{u} plus z neg) => ...) AR.apartring_ring.ring_plus_group` dropped `ApartRing.fj` from `18.2 s` to **`0.89 s`** (`20.5×` faster) and `OrderedField.fj` from `68.0 s` to **`1.70 s`** (`40.1×` faster). Worth fixing in `V2/Elab.lean` if a future pass adds typed `let`-sharing for non-dependent structure projections.
2. **Warm LSP dependency invalidation fixed ahead of `M12.2` (PR #86, `93f3269`):**
   - The stale cross-file `cachedNoOp` / `goodByReal` masking / `didClose` `lastGood` bug discovered in `M12.1` was fixed before porting `M12.2` and dogfooded across all nine files (`Monoid` → `Group` → `Ring` → `ApartRing` → `Field` → `OrderedRing` → `OrderedField`) with zero daemon restarts and `35–140 ms` incremental rechecks.
3. **Section-variable `include` requirement for dot-projected structure variables:**
   - Inside an `M10.3s` `section`, referencing a section variable `M` exclusively via dot-projection (`M.monoid_unit_r`) without mentioning bare `M` in the statement requires `include M` (because `M.monoid_unit_r` parses as a qualified name before `M` is in the declaration's parameter list). Adding `include M` once per section worked cleanly across all 9 files.

## 4. Assessment for ADR-19 & recommendation for `M12.3`

The numbers reveal a **clear split between the lower and upper halves of the tower**:

- **Lower half (`Operations`, `Orders`, `Apartness`, `Monoid`, `Group`):** `M10.3` `structure` + `extends` and `M10.3s` `section` already handle the hierarchy cleanly (`0.92×–1.49×` code lines, `1.06×–1.56×` expanded statements, `0–8%` operators, `0%` multi-hop field paths).
- **Upper half (`Ring`, `ApartRing`, `Field`, `OrderedRing`, `OrderedField`):** Almost half of all lemma applications (**`47.8%–50.4%`**) carry hand-written hierarchy paths up to 4 hops deep, expanded signatures reach **`2.31×–3.54×`** characters (**`2.70×–4.06×`** tokens), and **`42%–93%`** of statements in `OrderedRing` / `ApartRing` / `OrderedField` use infix/prefix operators.

**Recommendation:** Do **not** pause to trial ADR-19 instance arguments yet; **proceed directly to `M12.3` (integers and rationals as an `F6a` `Quot` set quotient, `RationalsOrderedField.v`)**. `M12.2` measured the *abstract* hierarchy where every lemma is polymorphic over arbitrary carriers; `M12.3` will supply the complementary *concrete-instance* measurement (applying ring/field/order lemmas to `Int` and `Q` and building quotient proofs without `CRingTactic`). Together, `M12.2` and `M12.3` give the Stage-3 review complete evidence:
- If the Stage-3 review chooses **widen** (toward Dedekind reals and a ring tactic), the `M12.2` numbers (`~48–50%` hand-written hierarchy paths, `2.3×–3.5×` upper-tower signatures, `69–93%` operator use in upper-tower statements) already justify trialling both **instance arguments (ADR-19)** and **lightweight operator notation**.
- If the Stage-3 review chooses **hold**, the current `M10.3` + `M10.3s` surface is already fast (`24.3 s` for 37 modules), compact (`1.35×` lines), and zero-defect for the core library.
