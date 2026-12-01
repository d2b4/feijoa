# `M12.3` integers and rationals: `F6a` `Quot` ordered field without ring tactics

- **Date:** 2026-11-30. **Commit:** `3a40617` (`main`). **Quince:** `d2b4/quince` at `b351c18` (read-only).
- **Replay:** every ported module is listed in [lib/LEDGER.md](../../lib/LEDGER.md) with its provenance header and kernel-checked `V1` statement snapshot under `lib/statements/Numbers/`. Run `python3 scripts/verify_lib.py` to check all 47 modules (`46` besides `Lib`, `--v1-strict` recheck + statement snapshots, `0` assumptions), and `python3 scripts/verify_lib.py --bench-module Numbers.<Mod>` to reproduce the best-of-three `ms/decl` timings below.
- **Plan:** [PLAN.md Phase 12](../../PLAN.md#phase-12-library-ported-from-quince-lib-m121m123-and-a-review). **Ledger:** [lib/LEDGER.md](../../lib/LEDGER.md). **Conventions:** [lib/README.md](../../lib/README.md). **Stage-3 review:** [stage-3-review.md](stage-3-review.md).

## Result

All eight integer and rational modules from Quince (`Numbers/Int.v`, `IntOrder.v`, `IntSign.v`, `Rationals.v`, `RationalsRing.v`, `RationalsField.v`, `RationalsOrder.v`, and `RationalsOrderedField.v`) are ported to `lib/Numbers/` using Feijoa's kernel `F6a` set quotient `Quot` (`Foundations.Quotient`), `M10.3` `structure Frac`, and `M10.3s` `section Descend`, reviewed declaration-by-declaration against `--emit-v1`, snapshotted under `lib/statements/Numbers/`, and passing `python3 scripts/verify_lib.py` with **`assumptions: []`** and **zero helpers**.

- **Lines & speed:** `939` Rocq code lines → `1,590` Feijoa code lines (**`1.69×`**), `196 / 196` Quince declarations matched (`200` emitted declarations including `Frac_mk` and projections), **`1.8–13.1 ms/decl`**, and **`28.2 s`** total library gate time across all `47` modules (`+3.9 s` over `M12.2`'s `24.3 s`, well inside the `600 s` budget).
- **Exit criterion met:** `Numbers.RationalsOrderedField.isorderedfield_Q` states `IsOrderedField.{0, 0, 0} plus_Q mult_Q zero_Q one_Q neg_Q inv_Q le_Q lt_Q` over `Q := Quot Frac frac_eq` with the exact same decidable-field, strict-ordered-ring, and computable trichotomy laws as Quince's `RationalsOrderedField.v`, together with `apart_Q`, `istightapart_Q`, and `Q_plus_lt_r`.
- **Zero Feijoa changes required:** all 8 modules landed in a pure `lib/` PR (`#89`, `3a40617`) with zero edits to `Feijoa/` or `Main.lean`.

## 1. Ported files, line ratios, and timings

Code lines exclude blank and comment lines. `ms/decl` is the library gate's best-of-three measurement (`python3 scripts/verify_lib.py --bench-module <Mod>`).

| # | Quince file | Rocq lines | Feijoa lines | Ratio | Emitted decls | Helpers | ms/decl | Defects |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| 1 | `Numbers/Int.v` | 104 | 149 | 1.43 | 21 | 0 | 1.8 | none |
| 2 | `Numbers/IntOrder.v` | 158 | 224 | 1.42 | 30 | 0 | 3.8 | none |
| 3 | `Numbers/IntSign.v` | 60 | 135 | 2.25 | 17 | 0 | 2.5 | none |
| 4 | `Numbers/Rationals.v` | 96 | 162 | 1.69 | 34 | 0 | 2.7 | none |
| 5 | `Numbers/RationalsRing.v` | 68 | 165 | 2.43 | 18 | 0 | 11.4 | none |
| 6 | `Numbers/RationalsField.v` | 149 | 290 | 1.95 | 28 | 0 | 8.8 | none |
| 7 | `Numbers/RationalsOrder.v` | 161 | 255 | 1.58 | 32 | 0 | 8.7 | none |
| 8 | `Numbers/RationalsOrderedField.v` | 143 | 210 | 1.47 | 20 | 0 | 13.1 | none |
| | **Total (8 ported files)** | **939** | **1,590** | **1.69** | **200** | **0** | **1.8–13.1** | **0** |

### Foundations support added (`lib/Foundations/`)

Because Feijoa does not ship Coq-HoTT's `Spaces.Int` or `Colimits.Quotient` standard libraries and has no user-defined inductive types yet, `M12.3` added two new `Foundations` modules (and 3 small support lemmas in existing `Foundations` files), paralleling `M12.1`'s `Foundations.Naturals`:

| Module | Code lines | Decls | ms/decl | Role |
| --- | ---: | ---: | ---: | --- |
| `Foundations.Quotient` | 104 | 9 | 6.5 | Universe-polymorphic `Quotient`, `ishset_quotient`, `class_of`, `qglue`, `Quotient_rec`, `Quotient_ind_hprop`, `Quotient_rec2` (definitional β on pairs), `Quotient_ind2_hprop`, `Quotient_ind3_hprop` over kernel `F6a` `Quot` |
| `Foundations.Integers` | 822 | 64 | 1.7 | Coq-HoTT `Spaces.Int` carrier `Sum Nat (Sum Unit Nat)` (`negS`, `int_zero`, `posS`), arithmetic, commutative ring laws, `isSetInt`, `int_dec_paths`, plus 5 small rearrangement lemmas (`int_add_1_l`, `int_add_swap`, `int_add_swap4`, `int_mul_swap`, `int_mul_swap4`) |
| `Foundations.Equiv` (`+7` lines) | +7 | +1 | — | Added `isSetProd` (cubical 2-line proof) for `ishset_frac` |
| `Foundations.Logic` (`+13` lines) | +13 | +2 | — | Added `implb_impl` (for `Q_lift3`) and `decBool` (for `frac_eqb`) |

## 2. How `F6a` `Quot` performed on `Q`

- **Definitional computation through `Quotient_rec2`:** Defining `Quotient_rec2` by recursing into `Quotient R -> B` (with `isSetPi`) yields definitional reduction `Quotient_rec2 R B hB f ... (class_of R a) (class_of R b) ≡ f a b`. Every computational `Example` in Quince's `Rationals*.v` — `Q_half_plus_third`, `Q_half_times_third`, `Q_neg_half`, `Q_two_quarters`, `Q_eqb_half`, `Q_eqb_third`, `Q_inv_two_thirds`, `Q_inv_neg_two_thirds`, `Q_inv_zero`, `Q_two_thirds_inv`, `Q_half_le_two_thirds`, `Q_half_lt_two_thirds`, `Q_two_thirds_not_lt_half`, `Q_neg_half_le_zero`, and `Q_trichotomy_computes` — checked directly by `rfl` (`<i> ...`) or a single `qglue ... (<i> ...)` with no axioms and no univalence.
- **No Funext assumptions required:** Because Feijoa proves `funext` natively in its cubical kernel, `istightapart_int`, `isfield_Q`, `isintegraldomain_Q`, and `istightapart_Q` drop Quince's `{Funext}` hypothesis while preserving Quince's Funext-free `Q_eqb` / `Q_lift3` proof structure.
- **Exact `Int` representation match:** Encoding `Int := Sum Nat (Sum Unit Nat)` with `negS n := inl n`, `int_zero := inr (inl tt)`, `posS n := inr (inr n)` matched Coq-HoTT's three-constructor `Spaces.Int`, allowing `int_pos`, `int_nonneg`, `int_pos_b`, `int_nonneg_b`, and `int_sign_cases` to compute by pattern matching. The main ergonomic cost of nested `Sum`s over a native 3-constructor inductive is verbose nested `match`es (`IntSign.v`: `60 → 135` lines, `2.25×`; `RationalsField.v` `frac_inv_respect`: `149 → 290` lines, `1.95×`).

## 3. Cost of proving integer ring identities without `cring_paths`

Quince's five `Rationals*.v` files invoke `cring_paths` (including `q_law := apply qglue; frac_simpl; cring_paths`) **37 times**:

| File | Quince `cring_paths` / `q_law` uses | Rocq lines | Feijoa lines | Ratio | How Feijoa closed the identities |
| --- | ---: | ---: | ---: | ---: | --- |
| `Rationals.v` | 9 | 96 | 162 | 1.69 | Direct `int_dist_r` + `int_mul_swap4` + `int_mul_assoc/comm` (`frac_plus_respect_l/r`, `frac_mult_respect_l/r`, `frac_neg_respect`, `isequivrel_frac_eq` transitivity) |
| `RationalsRing.v` | 13 | 68 | 165 | 2.43 | 12 ring laws: `Q_plus_assoc` (24 lines) and `Q_distr_l` (26 lines) factor out the common denominator/factor directly; the other 10 are 2–8 lines each |
| `RationalsField.v` | 5 | 149 | 290 | 1.95 | 2–5 line `int_mul_comm` / `int_mul_neg_*` chains (`frac_inv_respect`, `frac_mult_inv`); most line growth here is from nested `Sum` matching on `Int`, not ring algebra |
| `RationalsOrder.v` | 7 | 161 | 255 | 1.58 | `int_mul_sub_l` + `int_sub_sub_add` (`frac_diff_trans`, 24 lines) + `int_add_sub_add` (`frac_diff_plus_l`, 24 lines) |
| `RationalsOrderedField.v` | 3 | 143 | 210 | 1.47 | `int_mul_swap4` + `int_mul_sub_l` (`frac_diff_mult_l/r`, 8 lines each) |
| **Total (`Rationals*`)** | **37** | **617** | **1,082** | **1.75** | **0 helpers in `Numbers/`; 4 general swap lemmas in `Foundations.Integers`** |

Key observation: for `Q`'s ordered-field construction, manual ring proofs were completely manageable (`1.75×` across all five `Rationals*` files, `2.43×` peak in `RationalsRing.v`) and ran fast (`2.7–13.1 ms/decl`). However, as documented in the [Stage-3 review](stage-3-review.md), Quince's Dedekind reals (`Numbers/Cuts*.v`, 28 files) add **`125` `linarith` calls and `13` `cfield_paths` calls** on top of `36` `cring_paths` calls — a substantially larger automation jump than `cring_paths` alone.

## 4. Engineering findings during `M12.3`

1. **V2 `let`-expansion slowdown confirmed on annotated `let`s too:** Just as `M12.2` found a `20×–40×` V2 elaboration slowdown from nested unannotated structure-projection `let`s, `M12.3` hit the same phenomenon even with *type-annotated* nested `let`s:
   - `Numbers.RationalsRing`: replacing `let a : Int := q.frac_num in ...` (6–8 nested `let`s in `Q_plus_assoc` and `Q_distr_l`) with an explicit-typed lambda `(fun (a b c d e f : Int) => ...) q.frac_num ...` cut warm check time from **`5,033 ms` → `286 ms` (`17.6×`)**.
   - `Numbers.RationalsOrder`: inlining 3 `let` equality proofs (`pA`, `pB`, `pC`) in `frac_diff_trans` cut warm check time from **`2,310 ms` → `316 ms` (`7.3×`)**.
   - Root cause: `V2` elaborator substitutes `let` definitions eagerly inside nested terms during elaboration/unification; fixing `let` sharing in `Feijoa/Frontend/V2/Elab/` is a concrete, high-leverage compiler improvement for future work.
   - *Update (2026-12-01): fixed, issue #97.* Zeta-substitution copied each value into every metavariable spine; the elaborator now zonks before substituting. A reconstruction of `frac_diff_trans` with its three `let`-bound proofs checks in `1.16 s` (`2.19 s` before the fix, whole file with imports), with identical emitted `V1`.
2. **Wildcard binders in dependent `Sum` `match`es:** Using `| inl _ =>` / `| inr _ =>` in a dependent `match` without an explicit `return` motive caused `UNKNOWN_NAME: '_'` in `Integers.fj` and `Int.fj`; naming pattern binders (`| inl a =>`, `| inr b =>`) avoided the issue cleanly.
3. **Warm LSP daemon dogfooding:** After PR `#86` fixed cross-file invalidation in `tools/feijoa_lsp_client.py` and `didClose` cleanup in `Feijoa/LSP/Server.lean`, all 10 `M12.3` modules were authored and checked interactively with `tools/feijoa-lsp-ctl.py` (`60–320 ms` incremental checks) with **zero daemon restarts** and exact batch parity.
