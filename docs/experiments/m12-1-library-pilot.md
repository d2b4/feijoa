# `M12.1` library pilot: five of twelve Quince files ported, stopped on the gate's time

- **Date:** 2026-11-26. **Branch:** `ccr-d50e27f6-gulg0k`. **Quince:** `d2b4/quince` at `b351c18` (read-only).
- **Replay:** the ports are the five files listed in [lib/LEDGER.md](../../lib/LEDGER.md), each with its provenance header; `feijoa check --root lib lib/<path>.fj` checks one file and `bash scripts/verify-lib.sh` runs the library gate. The probes in [§ D17](#d17-what-makes-file-5-slow) and [§ Algebra probe](#algebra-probe-structures-passed-explicitly) are written out below so they can be rerun.
- **Plan:** [PLAN.md Phase 12](../../PLAN.md#phase-12-library-ported-from-quince-lib-m121m123-and-a-review). **Ledger:** [lib/LEDGER.md](../../lib/LEDGER.md). **Conventions:** [lib/README.md](../../lib/README.md).

## Result

Five files are ported, reviewed against their kernel-level statements, and accepted with `assumptions: []` on every declaration. The four Nat and combinatorics files took 0.78–1.34 Feijoa lines per Rocq line and 11–23 ms per declaration to check. The fifth, `SyntheticHomotopy/EckmannHiltonSquares.v`, took 2.03 lines per Rocq line and about 24 seconds per declaration: one check of the file takes 900 s. The library gate checks every module several times (below), so with this file it would take well over an hour, against the 10-minute stop threshold. **The stop condition on the gate's time fired, and the pilot stopped after file 5**, as PLAN.md says. Its cause is a kernel cost, filed as defect [`D17`](../capability-map.md#4-open-defects): check time grows with the length of the context and the size of the variables' types, and the Eckmann-Hilton statements carry up to sixteen implicit paths whose types are other paths. No other stop condition fired.

## Files

Lines are counted without blank and comment lines. *Support* is the code written for Feijoa that the file needed, in `lib/Foundations/`; Quince takes the same material from Coq-HoTT. `ms/decl` is the gate's measurement, best of three checks of the module minus best of three of a stub with its imports, divided by the module's own declarations (`scripts/verify-lib.sh --bench` since the PR #1 review), except where marked.

| # | Quince file | Rocq lines | Feijoa lines | Ratio | Support lines | Decls | ms/decl | Defects | State |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | `Numbers/NatArithmetic.v` | 116 | 108 | 0.93 | 105 (`Naturals` §1–4) | 16 | 13.2 | `D15` filed | ported |
| 2 | `Combinatorics/NatPow.v` | 41 | 55 | 1.34 | 87 (`Naturals` §5) | 10 | 20.9 | none new; `D10` hit | ported; `Example` ported for its first component (below) |
| 3 | `Combinatorics/NatDivides.v` | 117 | 91 | 0.78 | 88 (`Naturals` §6, `Relations`) | 27 | 23.0 | none new; `D13` hit | ported |
| 4 | `Combinatorics/Cantor.v` | 137 | 116 | 0.85 | 51 (`Logic`, `Truncation`, `Naturals` §7) | 33 | 11.4 | `D16` filed | ported |
| 5 | `SyntheticHomotopy/EckmannHiltonSquares.v` | 148 | 300 | 2.03 | 44 (`Identity`) | 38 | 23,700 (one run) | `D17` filed | ported |
| 6 | `SyntheticHomotopy/EckmannHiltonNatural.v` | 102 | — | — | — | — | — | — | not ported: stage stopped. It imports file 5, so each check would include file 5's 900 s and its own 3-paths. |
| 7 | `SyntheticHomotopy/Syllepsis.v` | 80 | — | — | — | — | — | — | not ported: stage stopped; imports file 6 |
| 8 | `Combinatorics/SchroederBernstein.v` | 135 | — | — | — | — | — | — | not ported: stage stopped (needs embeddings and the perfect-image construction) |
| 9–12 | `OrderTheory/Preorders.v`, `PartialOrder.v`, `MonotoneMaps.v`, `LeastFixpoint.v` | 68, 98, 121, 47 | — | — | — | — | — | — | not ported: stage stopped. They use Quince's order classes, which would be explicit structures here; `LeastFixpoint.v` also imports Quince's DCPO modules, outside the pilot's list |

Over the five ported files: 559 Rocq lines, 670 Feijoa lines (**1.20**), 1,045 with support (**1.87**). Port lines per file range from 0.78 to 2.03.

File 5 has 28 Quince declarations and 10 helpers: `lrucancel_inv` (Quince writes `lrucancel^-1` inside an eliminator), and for each of `rlucancel_sVs_1_pp`, `lrucancel_sHs_1_pp`, `eh_1p_gen`, `eh_p1_gen` a named family (`*_ty`) and its all-`idpath` case (`*_base`), plus `wlrnat_ty`. The helpers are the `D17` workaround (next section) and take 77 of the 300 lines; the statements of `eh_1p_gen` and `eh_p1_gen` are written out twice, once as the statement and once as the family. Without the helpers the ratio is 1.49. Most of the rest of the excess is what Rocq infers and Feijoa needs written: the squares' sixteen arguments in `eh_1p_gen` and `eh_p1_gen`, `@idpath` with its type where nothing determines it, and the carrier of every `=`.

Not everything was ported as stated. `NatPow.v`'s `Example nat_pow_example` is a pair whose second component computes `2^10 = 1024`; the unary numeral 1024 exhausts the kernel's default fuel (`D10`), so only the first component is ported. Every other declaration is ported with its statement. (Since `M10.0n`, 2026-11-27, numerals in `lib/` are decimal literals and the example is ported in full; see the module's ledger row.)

## Stop conditions: first guesses and what was measured

| First guess (PLAN.md) | Measured | Fired? |
| --- | --- | --- |
| The port finds an acceptance of a false or mis-stated declaration | None. Every ledger row was reviewed against `--emit-v1`; the gate's self-test keeps a false theorem as a negative control | no |
| After five files, Feijoa lines per Rocq line exceed 3 | 1.20 over five files (0.78–2.03 per file); 1.87 with support code | no |
| More than one file in three needs a Feijoa change before it can be stated | None of five. Three of five found a defect (`D15`, `D16`, `D17`), each worked around in `lib/` | no |
| The library gate takes more than 10 minutes | 97 s with files 1–4 (11 modules). File 5 alone takes 900 s to check once, and the gate checks it at least six times | **yes, at file 5** |
| A reviewer cannot classify a statement against its Quince original | Every statement was classified; the differences are listed in the ledger rows | no |

Why "at least six times": for each module the gate runs the default check (`--json`), `--emit-v1` (which checks again) and `--v1-strict` on the emitted `V1`; and `Lib.fj`, which imports every module, is checked by default, emitted and rechecked under `--v1-strict`. Each of these is a full kernel check of the module, because no step reuses another's result. When the pilot stopped, the gate also made three timed checks of each module, nine in all for file 5; after the PR #1 review those repetitions are behind `--bench` and not charged to the budget, which does not bring file 5 under 10 minutes. The gate now stops at its budget: run on `lib/` with file 5, it fails with `BUDGET` after 606 s. Since the third round of the PR #1 review, file 5 is *deferred* in the gate while `D17` is open (lib/README.md): it is not checked, `Lib.fj` does not import it, and the gate passes on the rest in 52 s. `bash scripts/verify-lib.sh --include-deferred` checks it, and fails with `BUDGET` after 607 s, while checking file 5.

**Proposed thresholds for the next stage**, from these measurements (a proposal for the owner; the gate's budget is unchanged):

- *Lines:* keep 3 Feijoa lines per Rocq line for port lines. The measured maximum is 2.03, and a structure-heavy stage will add telescopes that the Nat files did not have.
- *Time:* replace "the gate takes more than 10 minutes" with two numbers that do not depend on how many times the gate repeats a check: a file's mean check time above **1 s per declaration** (measured: 11–23 ms for files 1–4 and for the algebra probe, about 24 s for file 5), or one check of `lib/Lib.fj` above **2 minutes** (measured: 3.5 s with files 1–4).
- *Defects:* keep "more than one file in three needs a Feijoa change before it can be stated".

## D17: what makes file 5 slow

The kernel's term substitutions are functions (`TSub d m n := Fin n → Tm d m` in `Feijoa/Syntax/Subst.lean`). `TSub.lift` wraps one closure per binder and re-renames each substituted term once per binder it passes, and `Ctx.lookup` shifts a variable's type once per binder between the variable and the end of the context. Each step is linear; together they make every variable occurrence cost about the length of the context times the size of its type. The Nat files have short contexts of small types and never notice. File 5's squares have sixteen implicit arguments whose types mention other paths.

Measurements on this machine (4 cores; timings in seconds, one run unless stated):

| Check | Time |
| --- | --- |
| `Foundations.Identity` with Coq-HoTT's `concat` (induction on both paths): the module / `concat_pp_p` / `concat_conj_retr` | 37 / 12 / 24 |
| The same module with `concat` by induction on the second path only (the version in `lib/`) | 1.0 |
| `--v1-strict` on the emitted `V1` of the two-path module up to `concat_pp_p` | 12.4 (the default pipeline: 12.2), so the cost is the kernel's |
| `concat_square_vert` (five compositions, 16 variables) | 5–6 |
| Its chain of compositions cut to its first 1, 2, 3, 4 steps, in the same 16-variable context (each time includes 1.0 s for the import) | 2.1, 3.0, 4.1, 5.0; the first step alone in a 4-variable context, 1.06 |
| `rlucancel_sVs_1_pp_ty`, a definition whose value is a universe code over 8 variables | 27 |
| `rlucancel_sVs_1_pp` by induction, its all-`idpath` case checked in the 8-variable context | more than 120 (stopped) |
| The same with the family written out in each motive instead of named | more than 570 (stopped) |
| The same with the all-`idpath` case a separate declaration over 2 variables (the version in `lib/`) | 3.4 |
| File 5 up to `eh_1_1` (28 declarations of 38) | 155 |
| File 5 up to and including `eh_1p_gen_ty`, the universe-code family of `eh_1p_gen`'s statement (two 16-argument squares under 8 variables), run while five checks shared the 4 cores | 601 |
| The same with `eh_1p_gen_base` and `eh_1p_gen`, and then also `eh_1p`, in the same parallel batch | 641, 625 (the difference is below the noise) |
| File 5, complete (one run, while the `--v1-strict` recheck ran on another core; 810 for the version before `wlrnat_1`, `eh_1p_gen` and `eh_p1_gen` had their statements written out) | 900 |

Two observations narrow it down. First, the same statement costs far more as the value of a definition into a universe (a code) than as the declared type of a theorem: `rlucancel_sVs_1_pp_ty` takes 27 s, while `rlucancel_sVs_1_pp`, which states the same thing as its type and proves it, takes 3.4 s. The largest costs measured in file 5 are in such families (`rlucancel_sVs_1_pp_ty`, and `eh_1p_gen_ty`, which accounts for most of the batch time above); the other three families were not timed separately. They cannot simply be dropped: the family is what keeps the eliminators' motives small, and `equiv_path_ind_rlucancel` takes its family as a function into a universe. Second, the cost is not the size of the terms: the emitted `V1` of file 5 up to `rlucancel_sVs_1_pp_ty` is 21 KB, and the implicit arguments of `concat_square_vert` and of its uses there are syntactically the expected ones, so no conversion has to unfold anything. The time goes into substitution and renaming under the long context (next paragraph).

Under callgrind, the 3-step probe (4.1 s) ran 64 G instructions: closure application (`lean_apply_1`, `lean_apply_2`) about 31%, allocation, freeing and reference counting (`lean_dec_ref_cold`, `mi_free`, `lean_del_core`, `mi_malloc`, `lean_alloc_*`, `lean_free_object`) about 38%, and `Fin.induction`, `Tm.tren`, `TSub.lift` and `TSub.single` most of the rest.

Reproduction (from the repository root, after `lake build`):

```sh
# 1. The kernel's cost on a two-path concat: save as /tmp/d17/Probe/PP.fj and check.
mkdir -p /tmp/d17/Probe && cat > /tmp/d17/Probe/PP.fj <<'FJ'
module Probe.PP
def idpath.{u} {A : U u} {x : A} : Id A x x := idIn [0 = 0] (<i> x)
def concat.{u} {A : U u} {x y z : A} (p : Id A x y) (q : Id A y z) : Id A x z :=
  (idRec (w _. Pi (z0 : A) -> Id A w z0 -> Id A x z0) _ _
     (fun z0 q0 => idRec (v _. Id A x v) _ _ (@idpath.{u} A x) q0) p) z q
def concat_pp_p.{u} {A : U u} {x y z w : A} (p : Id A x y) (q : Id A y z) (r : Id A z w) :
    Id (Id A x w) (concat (concat p q) r) (concat p (concat q r)) :=
  (idRec (y0 p0. Pi (z0 : A) (q0 : Id A y0 z0) (w0 : A) (r0 : Id A z0 w0) ->
           Id (Id A x w0) (concat (concat p0 q0) r0) (concat p0 (concat q0 r0))) _ _
     (fun z0 q0 =>
        idRec (z1 q1. Pi (w0 : A) (r0 : Id A z1 w0) ->
                Id (Id A x w0) (concat (concat idpath q1) r0) (concat idpath (concat q1 r0))) _ _
          (fun w0 r0 =>
             idRec (w1 r1. Id (Id A x w1) (concat (concat idpath idpath) r1) (concat idpath (concat idpath r1))) _ _
               idpath r0)
          q0)
     p) z q w r
FJ
time lake exe feijoa check --root /tmp/d17 /tmp/d17/Probe/PP.fj      # about 12 s
# 2. The whole port, whose 16-variable squares show the context-length cost (about 15 minutes).
time lake exe feijoa check --root lib lib/SyntheticHomotopy/EckmannHiltonSquares.fj
```

The workarounds in `lib/` are recorded as conventions in [lib/README.md](../../lib/README.md): `concat` by induction on the second path only, which is agda-unimath's definition (the two agree when both paths are `idpath`, which is where Quince's examples compute); and, for a proof by induction whose all-`idpath` case is a long computation, the statement's family named as a definition and that case proved as its own declaration over the fewest variables. Neither changes a statement. A fix belongs in the kernel: substitutions as data, or an environment-based evaluator, with the proofs in `Feijoa/Kernel/` and `Feijoa/Syntax/` redone. That is a milestone of its own, not part of the pilot.

## Algebra probe: structures passed explicitly

`M12.2` passes structures explicitly as nested `Σ` types (ADR-19), which adds telescopes to contexts. A five-field monoid, its projections and five lemmas over up to six variables (associativity across four and five elements, uniqueness of the unit, whiskering an equation, cancelling a unit inside a product), checked in 0.72 s against 0.45 s for a stub with the same import: 14 declarations, about **19 ms per declaration**, the regime of files 1–4. With 1-paths between elements of a structure the contexts are long but their types are small, so `D17` does not bite; it bites when variables' types are themselves paths between composites. The probe is not committed; its text:

```text
module Probe.Alg
import Foundations.Prelude
def Assoc.{u} (A : U u) (op : A -> A -> A) : U u := Pi (x y z : A) -> Path A (op (op x y) z) (op x (op y z))
def LeftUnit.{u} (A : U u) (op : A -> A -> A) (e : A) : U u := Pi (x : A) -> Path A (op e x) x
def RightUnit.{u} (A : U u) (op : A -> A -> A) (e : A) : U u := Pi (x : A) -> Path A (op x e) x
def Monoid.{u} (A : U u) : U u :=
  Sigma (op : A -> A -> A) * Sigma (e : A) * Sigma (_ : Assoc A op) * Sigma (_ : LeftUnit A op e) * RightUnit A op e
def mop.{u} {A : U u} (M : Monoid A) : A -> A -> A := fst M
def munit.{u} {A : U u} (M : Monoid A) : A := fst (snd M)
def massoc.{u} {A : U u} (M : Monoid A) : Assoc A (mop M) := fst (snd (snd M))
def mlu.{u} {A : U u} (M : Monoid A) : LeftUnit A (mop M) (munit M) := fst (snd (snd (snd M)))
def mru.{u} {A : U u} (M : Monoid A) : RightUnit A (mop M) (munit M) := snd (snd (snd (snd M)))
theorem unit_unique.{u} {A : U u} (M : Monoid A) (e : A) (h : LeftUnit A (mop M) e) : Path A e (munit M) :=
  trans (sym ((mru M) e)) (h (munit M))
theorem assoc4.{u} {A : U u} (M : Monoid A) (w x y z : A) :
    Path A (mop M (mop M (mop M w x) y) z) (mop M w (mop M x (mop M y z))) :=
  trans ((massoc M) (mop M w x) y z) ((massoc M) w x (mop M y z))
theorem assoc5.{u} {A : U u} (M : Monoid A) (v w x y z : A) :
    Path A (mop M (mop M (mop M (mop M v w) x) y) z) (mop M v (mop M w (mop M x (mop M y z)))) :=
  trans ((massoc M) (mop M (mop M v w) x) y z) (assoc4 M v w x (mop M y z))
theorem left_mul.{u} {A : U u} (M : Monoid A) (a : A) {x y : A} (p : Path A x y) :
    Path A (mop M a x) (mop M a y) :=
  ap (fun (t : A) => mop M a t) p
theorem middle_unit.{u} {A : U u} (M : Monoid A) (x y : A) :
    Path A (mop M (mop M x (munit M)) y) (mop M x y) :=
  ap (fun (t : A) => mop M t y) ((mru M) x)
```

## Defects

| Defect | Found by | State |
| --- | --- | --- |
| `D15` structural recursion that changes a trailing argument is refused | file 1 | open; worked around by putting trailing parameters in a `Pi` after the colon (every two-argument recursion of files 1–3) |
| `D16` the kernel does not reduce a redex inside the domain of a `cPi` code | file 4 | open; worked around by naming the pair (`unit_hprop`) |
| `D17` kernel check time grows with context length and type size | file 5 | open; worked around where possible; fired the stop condition |
| `D10` `--fuel` bounds depth, not work; numerals are unary, so `1024` exhausts the default fuel | hit by file 2 | known before the pilot |
| `D13` `a = b` rejected as the value of a type-valued definition | hit by file 3 | known before the pilot; `Path X a b` written instead |

Details and reproductions are in [docs/capability-map.md §4](../capability-map.md#4-open-defects).

## Conventions that changed during the pilot

Each is recorded in [lib/README.md](../../lib/README.md); the ones added by the ports, in order:

- File 1: a two-argument recursion names the trailing argument in a `Pi` after the colon (`D15`); a hypothesis that a case split must refine is taken by a helper after the split variable; `x'` is `x_prime`; `n > m` is `lt m n`.
- File 3: a class is a definition and an instance a named definition passed explicitly (ADR-19); `a = b` inside a type-valued definition is `Path X a b` (`D13`).
- File 4: a `Context` of an axiom Feijoa proves (`Funext`) is dropped; a section's variables are written on each declaration, with `@` where no argument determines one; `merely` is `Trunc`; a pair or applied function inside a function-type code's domain is named (`D16`).
- File 5: in files that compute with paths, `x = y` is Swan's `Id`, with the path groupoid of `Foundations.Identity` (one-sided `concat`, `D17`); `p @ q @ r` is `(p @ q) @ r`, since Rocq parses a notation declared without associativity as left-associative (the `no_associativity` footnote of the Rocq manual's chapter on notations); a square's sixteen arguments are written out where Rocq fixes them by unification; proofs by path induction use a named family and a separate all-`idpath` case (`D17`).

The module layout (`lib/<Dir>/<File>.fj` declaring `module <Dir>.<File>`, keyword segments renamed) and the provenance header did not change after step 2.

## Recommendation on `M12.2` (the algebra tower)

**Go ahead when its entry conditions hold (`M10.3` and `M10.3s` on `main`), with a time stop condition from the measured numbers (above).** The evidence for algebra is good but thin, one probe: on the 1-path, structure-passing shape of a monoid, explicit structures cost about 19 ms per declaration, the regime of files 1–4, and no file needed a Feijoa change before it could be stated. The evidence against it is `D17`. Any stage that computes with higher paths, which includes the rest of the Eckmann-Hilton chain and the syllepsis, should wait for the kernel fix rather than more workarounds: file 5 already needed one-sided `concat` and ten helper declarations, and still checks in 900 s. The four order-theory files do not depend on file 5 and could be ported under the current kernel if the owner wants the pilot's twelve completed first.

## What is not finished or not verified

- Files 6–12 are not ported (stage stopped).
- PLAN.md's exit criterion for `M12.1`, "the library gate passes", is met only with file 5 deferred, which is not what the criterion says: with file 5 checked, the gate exceeds its time budget. Run with `--include-deferred`, the gate stops with `BUDGET` after 607 s; to finish it would need at least six checks of 15 minutes each, about 90 minutes. Each step of the gate was run on file 5 separately: header and module path, ledger row, default check with `assumptions: []`, `--emit-v1`, and `--v1-strict` on the emitted `V1` of the file and of `Foundations.Identity` (898 s), all passing.
- File 5's check time per declaration is from one run, not best of three: three more runs would take about 45 minutes.
- The time thresholds above are proposals. The gate's `FEIJOA_LIB_BUDGET_S` (600 s) is unchanged, since raising it to let file 5 pass would remove the signal that fired.
- The algebra probe is a 14-declaration file, not a ported Quince file.

---

## Addendum (2026-11-29): all 12 of 12 `M12.1` pilot files completed

Following the kernel/frontend fixes (`M10.0d` `FastSubst` closing `D17`, `M10.0n` decimal literals closing `D10`, `M10.3` `structure` + `M10.3s` `section`, `#51` closing `D13`/`D15`/`D16`, Phase 11.3 cold-batch optimizations, and `scripts/verify_lib.py` combined `[4a]+[4b]` + `--bench-module`), **all 12 pilot files** plus their 8 transitive `Hierarchy.Orders` / `OrderTheory` DCPO dependencies are ported, reviewed against `--emit-v1`, snapshotted under `lib/statements/`, and passing `scripts/verify-lib.sh` on `main` (`236ab94`) with **`assumptions: []`** and zero deferred modules.

- **Replay:** `python3 scripts/verify_lib.py` (checks all 28 modules — 27 besides `Lib` — in `21.7 s`); `python3 scripts/verify_lib.py --bench-module <Mod>` reproduces per-module best-of-three `ms/decl` timings.

### Completed pilot 12 + transitive `OrderTheory`/`Hierarchy` dependencies

| # | Quince file | Rocq lines | Feijoa lines | Ratio | Decls | ms/decl | Notes |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | `Numbers/NatArithmetic.v` | 116 | 108 | 0.93 | 16 | 0.5 | `D15` closed; `#51` cleaned |
| 2 | `Combinatorics/NatPow.v` | 41 | 55 | 1.34 | 10 | 1.1 | `D10` closed; `nat_pow_example` full |
| 3 | `Combinatorics/NatDivides.v` | 117 | 91 | 0.78 | 27 | 1.2 | `D13` closed; `#51` cleaned |
| 4 | `Combinatorics/Cantor.v` | 137 | 114 | 0.83 | 31 | 0.7 | `D16` closed; `#51` cleaned |
| 5 | `SyntheticHomotopy/EckmannHiltonSquares.v` | 148 | 284 | 1.92 | 34 | 30.3 | `D17` closed; deferral & workarounds removed |
| 6 | `SyntheticHomotopy/EckmannHiltonNatural.v` | 102 | 242 | 2.37 | 26 | 119.4 | 17 Quince decls + 9 `*_ty` families |
| 7 | `SyntheticHomotopy/Syllepsis.v` | 80 | 348 | 4.35 | 13 | 485.3 | 2 Quince `def`s (`eh_V_gen`, 3-loop `eh_V`) + 11 helpers |
| 8 | `Combinatorics/SchroederBernstein.v` | 135 | 211 | 1.56 | 20 | 4.6 | 20 Quince decls, 0 helpers, `M10.3s` `section`s |
| 9 | `OrderTheory/Preorders.v` | 68 | 65 | 0.96 | 15 | 0.3 | `M10.3` `structure`s + `M10.3s` `section`s, 0 helpers |
| 10 | `OrderTheory/PartialOrder.v` | 98 | 146 | 1.49 | 22 | 1.9 | `structure PartialOrder`, 0 helpers |
| 11 | `OrderTheory/MonotoneMaps.v` | 121 | 156 | 1.29 | 27 | 2.4 | `path_partial_order` via cubical `propUnivalence`, 0 helpers |
| 12 | `OrderTheory/LeastFixpoint.v` | 47 | 66 | 1.40 | 9 | 8.1 | Kleene's fixpoint theorem; 1 `Nat`-induction helper |
| dep | `Hierarchy/Orders.v` | 139 | 128 | 0.92 | 47 | 0.9 | `IsEquivRel`..`IsStrictOrder` with `extends` |
| dep | `OrderTheory/{LeastUpperBounds,DirectedSets,DCPOs,ScottContinuous,ScottContinuousMaps,SubDCPO,FixpointDCPO}.v` | 633 | 733 | 1.16 | 126 | 0.7–9.7 | 7 transitive DCPO modules, 0 helpers |

- **Totals:**
  - **Pilot 12 files:** `1,210` Rocq lines → `1,886` Feijoa lines (**`1.56×`**), `250` declarations.
  - **All 20 ported Quince files:** `1,982` Rocq lines → `2,747` Feijoa lines (**`1.39×`**), `423` declarations (plus `7` `Foundations/` support modules totaling `1,122` lines and `203` declarations).
  - **Gate wall time:** **`21.7 s`** for all 28 modules (vs. `600 s` budget); max `485.3 ms/decl` on 3-loop `Syllepsis`, and **`0.3–9.7 ms/decl`** across all 17 non-Eckmann-Hilton ported files.
- **Stop conditions:** Every stop condition is clear (`0` false/mis-stated declarations, `1.56×` / `1.39×` lines vs `3×`, `0/20` files blocked from being stated, `21.7 s` gate time vs `600 s`, max `485 ms/decl` vs proposed `1,000 ms/decl`).
- **Two minor follow-ups noted during Files 8–12 (non-blocking):**
  1. Under a dependent `Sum` `match` motive that itself contains a `match` on the scrutinee, `emptyRec _` or an unannotated `fun p =>` can capture an unreduced `sumRec ... (inl r)` in its lowered V1 type and fail `kernel/CANNOT_INFER` (`SchroederBernstein.fj` avoided this cleanly with explicit reduced motives/binder annotations).
  2. When an imported `.fj` file is modified on disk during an active `feijoa-lsp-ctl.py` daemon session, downstream modules checked in the same daemon can see stale cached diagnostics until the daemon is restarted.
- **Next stage (`M12.2`):** Proceed directly to the algebra tower (`Hierarchy/Operations.v`, `Monoid.v` through `Ring.v`, and the field/ordered-ring/ordered-field classes) with explicit `M10.3` structures — the order-theory structure slice of `M12.2` is already in place via `Hierarchy.Orders` and `OrderTheory/*`.
