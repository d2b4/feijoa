# The Feijoa library

The library contains mathematics ported from Quince (Rocq with Coq-HoTT) and [components for certified programs](#data-structures-for-programs) written in Feijoa. The verified core has no dependency on `lib/`. The [long-term goal](../docs/vision.md#the-libraries) is to replace Quince. Until then, Quince is the reference for ported results.

A module's header identifies its origin. For a port, the header names the Quince file and commit. The [ledger](LEDGER.md) records the review of each module. [`Foundations.Prelude`](Foundations/Prelude.fj) and [`Foundations.Equiv`](Foundations/Equiv.fj) originated in Feijoa and provide the basic definitions of equivalences and homotopy levels.

## Gate

After [building Feijoa](../README.md#building), run the library checks from the repository root.

```sh
python3 scripts/verify_lib.py
python3 scripts/verify_lib.py --bench
python3 scripts/verify_lib.py --self-test
```

The default check requires a provenance header, a unique module name, and one reviewed ledger row for each module. Active modules must satisfy three further conditions.

- `Lib.fj` imports the module.
- `feijoa check` accepts every declaration with an empty assumption list.
- The emitted core lists the same declarations as the check report.

The script normally checks the import graph in one pass with `--emit-core-dir`. It can fall back to per-module checks. The `--self-test` option exercises the verification script on test cases.

| Bazel target | Role |
| --- | --- |
| `//:library_gate_test` | Checks the library using Bazel's object files. This runs under `bash scripts/verify.sh` as part of `bazel test //...`. |
| `//:library_gate_source_test` | Repeats the check from source. This manual target is part of `//:weekly_tests`. |
| `//:library_gate_self_test` | Runs the verification script's self-test. |

**Timing.** The default report includes lines and declarations per module. With `--bench`, it also reports time per declaration. The estimate subtracts the best of three checks of an import-only stub from the best of three checks of the module. Measurement runs do not count against the checking budget.

**Budget.** `FEIJOA_LIB_BUDGET_S` defaults to 600 seconds. Exhausting the budget fails the check with `BUDGET`. When Bazel supplies object files, the budget includes the recorded elaboration times. Bazel also limits each module's elaboration to 600 seconds of processor time.

**Deferred modules.** A `deferred: Dnn` entry in the ledger's `Defects` column skips the module's type check while `Dnn` is [open](../docs/capability-map.md#4-open-defects). The header and ledger checks still apply. The gate reports `DEFERRAL` if the defect is absent or closed, or if any active module imports the deferred one. Pass `--include-deferred` to check all modules.

**Review scope.** A ledger row records review at a particular point. It cannot establish that a later edit preserves the meaning of a declaration. Compare changed statements with their sources and update the ledger. The project retired generated statement snapshots in #480 because regenerating the snapshots could conceal the very changes they were meant to flag.

## Layout and names

- A module's name is its path under `lib/`: `lib/Numbers/NatArithmetic.fj` declares `module Numbers.NatArithmetic`. Check a file with `feijoa check --root lib <file>`; files elsewhere that import library modules add `--root lib` (`--root` repeats, and two roots offering different files for one module cause `AMBIGUOUS_MODULE`).
- A segment of a module name cannot be a keyword of the language. `Pilot.Nat` does not parse (`Nat` is a type former), so a Quince file `Nat.v` needs another name here; record the rename in the ledger row.
- Identifiers cannot contain `'`: a Rocq name `x'` becomes `x_prime` (`ineq_sub'` is `ineq_sub_prime`). Rocq's `n > m` is written `lt m n`. Other renames are recorded in the ledger row.
- A hypothesis that a case split must refine is taken after the split variable (either in a `Pi` after the colon or in a helper), and the statement as Quince writes it is then one line that calls the helper when needed.
- Instance arguments (`` `{IsSurjection f} ``, `` `{DecidablePaths X} ``) use Feijoa's restricted instance binders `[R : C ...]` and `instance def` where they fit ([ADR-19](../docs/decisions.md#adr-19-explicit-structures-first-instance-search-gated-on-the-algebra-tower), used in `M12.4`), and explicit structure arguments in the earlier `M12.1`–`M12.3` ports and wherever search cannot fill a slot. A `Context` of an axiom that Feijoa proves (`Funext`, `Univalence`) is dropped; the module's header or its ledger row says so.
- Shared `Section` variables use `section ... end` with `universe`/`variable`/`include` (`M10.3s`); earlier files that predate `section` repeat them on each declaration. A variable that no argument determines is passed with `@` at the uses. `include h` gives `h` to every declaration after it, used or not, where Rocq drops what a proof does not use. So put it below the declarations that do not need it. `//:unused_includes_test` lists those that take a hypothesis for nothing.
- Rocq's `Type` is `U u`, with one universe parameter per independent `Type` of the original. `~ A` is `A -> Empty`, `merely` is `Trunc` and `tr` is `inTrunc` ([Foundations/Truncation.fj](Foundations/Truncation.fj)).
- Coq-HoTT's set truncation `Tr 0 A` is `SetTrunc A`, the set quotient of `A` by its own paths, and its `tr` is `tr0` ([Foundations/SetTruncation.fj](Foundations/SetTruncation.fj)). Feijoa has no truncation above the level of sets. `Trunc_rec` into a set is `SetTrunc_rec`, or `SetTrunc_map` when it applies a map, and `strip_truncations` before a proposition is `SetTrunc_ind_hprop`.
- Coq-HoTT's `Circle` is the built-in `S1`, with its `base`. Its `loop` is `circle_loop`, because `loop` is a keyword that takes a point of the interval, and `Circle_code`, `Circle_encode` and `Circle_decode` keep their names ([Foundations/Circle.fj](Foundations/Circle.fj)).
- Pointed types are those of [Foundations/Pointed.fj](Foundations/Pointed.fj): `pType` is `PType`, `X ->* Y` is `PMap X Y`, and `g o* f` is `pmap_compose g f`. Feijoa has no coercions, so the carrier (`X.pointed_type`) and the map (`f.pointed_fun`) are written out. A pointed homotopy `f ==* g` becomes a path `f = g`, because Feijoa proves function extensionality, and a law that Quince states in both forms is ported once, as the path. A pointed equivalence `X <~>* Y` becomes an `Equiv` of the carriers.
- A suspension is a pushout, as in Quince's `Hierarchy/Suspension.v`: `def Sus.{u} (A : U u) : U u := Pushout Unit Unit A (fun _ => tt) (fun _ => tt)`, with the poles `inlP tt` and `inrP tt` and the meridian `glueP a i`. Feijoa has no built-in suspension ([ADR-32](../docs/decisions/adr-32-suspensions-from-pushouts.md)). `match` does not cover pushouts, so use `pushoutRec` ([trial and reasons](../docs/research-log/2026-12-29-deleting-unused-proofs.md#suspensions-as-pushouts)).
- Finite types are those of [Combinatorics/FiniteType.fj](Combinatorics/FiniteType.fj). `Finite X` is a structure passed as an instance argument, and `fcard X` finds it. Search goes one level deep: it finds `Finite (Sum X Y)` from hypotheses `Finite X` and `Finite Y`, but for `Sum (Fin 3) (Fin 4)` the outer instance is named, `fcard (Sum (Fin 3) (Fin 4)) {{finite_sum}}`. The finiteness of a family, `Pi (x : X) -> Finite (Y x)`, is an explicit argument `fY`. A definition of a finite type gives the cardinality as an arithmetic expression, apart from the proof that the type has that many elements, so that the cardinality computes.
- A finite sum is `fsum plus z f`, in [Combinatorics/FiniteSum.fj](Combinatorics/FiniteSum.fj): the operations are explicit, and the commutative monoid and the finiteness of the type are instance arguments. In a ring `R` the monoid is `{{ring_sum_monoid R}}`. State a property of a program with `fsum`, and run `sum_range`: `fsum_fin_range` proves that they agree, and an extracted `sum_range` is linear in the length, while the time of `fsum` over `Fin n` grows with the square of `n` ([#615](https://github.com/d2b4/feijoa/issues/615)).
- A module over a ring is stated by `IsLeftModule plus mult o plusM zM negM scalar` ([Algebra/Module.fj](Algebra/Module.fj)): the operations of the ring, those of the module, and the action. The same operations are arguments of `IsSubmodule`, and a homomorphism takes the additions and actions of both sides. Quince finds these and the proofs of the laws as instances. Here a lemma takes the proofs as explicit arguments, usually `R1` for the ring and `L` for the module, and Feijoa infers the operations from them.
- A vector of length `n` is a function `fvec R n` from `Fin n`, and a matrix with `m` rows and `n` columns is `matrix R m n` ([Algebra/Matrix.fj](Algebra/Matrix.fj)). The operations and the sizes are explicit arguments, as in `matrix_mult plus mult z m n k A B`, because the types do not determine them.
- A subset of `X` is a function `X -> HProp.{v}`, and `G x` holds when `fst (G x)` has an element ([Hierarchy/Subsets.fj](Hierarchy/Subsets.fj)). Quince's subset `U` is `G` here, because `U` is a keyword. The level `v` is a parameter of its own. It is also the level of the types that index a union, so a union over the points of `X : U u` needs a `v` of at least `u`.
- A topology is given by its predicate `is_open` on subsets, of type `Open X` ([Topology/Space.fj](Topology/Space.fj)), and the laws `IsTopology is_open` are an instance argument. Nothing in a statement such as "`f` is continuous" determines the predicates, so they are explicit there: `IsContinuous openX openY f`, `IsCompact is_open K`, `neighborhood is_open x P`.
- A metric on `X` is a distance `d : X -> X -> R` with the laws `IsMetric d` as an instance argument, and its topology is `open_metric d` ([Topology/Metric.fj](Topology/Metric.fj)). Subsets of a metric space have their values in `HProp.{1}`, the level of the order of `R`. The space can be at any level.
- An operation class with an implicit argument, such as `Sup`, is applied as `@sup I f`, because `sup f` is refused when `sup` is a variable ([#236](https://github.com/d2b4/feijoa/issues/236)).
- Coq-HoTT's modalities are represented by `TruncModality` ([Foundations/TruncModality.fj](Foundations/TruncModality.fj)), which has `purely` and `Tr n` only, the two that Quince's `Hierarchy/Projective.v` is used with. `HasChoice` and `HasTrChoice n` are definitions over it.
- In a file whose statements or `Example`s compute with paths (the Eckmann-Hilton files), Rocq's `x = y` is Swan's `Id A x y`, whose eliminator computes on `idpath` as Rocq's does, and the path operations are those of [Foundations/Identity.fj](Foundations/Identity.fj) under Coq-HoTT's names and definitions (including two-sided `concat`). Elsewhere `x = y` is `Path X x y` (or the surface `x = y`). Files on loop spaces (`M12.8`) use `Path` although their `Example`s compute with paths, because the loops of the circle are `Path`s. There an `Example` that still holds by computation is ported with a constant path as its proof. One that does not, such as a law about composing with a constant path, is left out, and the ledger row names it.
- Rocq's `p @ q @ r` is `(p @ q) @ r`: Coq-HoTT declares `@` without an associativity, which Rocq parses as left associativity (the `no_associativity` footnote of the Rocq manual's chapter on notations). `p^` is `inverse p`, `1` is `idpath` with the arguments the statement needs, and a square `s [-] t` is `concat_square_vert s t`, written with all sixteen arguments (`@concat_square_vert`) where Rocq fixes them by unification.
- A proof by path induction whose nested eliminators share a long motive names the statement as a family (`*_ty`) for readability. A helper is a `def` when the declaration it serves is `Defined` in Quince, so that it computes, and a `theorem` when it is `Qed`.
- A statement does not leave out an argument that Feijoa can infer only from the proof, because the build elaborates the statements before the proofs. Write it with `@`, as `sym_refl` in [Foundations/Equiv.fj](Foundations/Equiv.fj) does. `feijoa check` accepts such a statement, but the build fails with `UNSOLVED_META`.
- One module per file, with qualified references across files ([ADR-18](../docs/decisions.md#adr-18-no-ml-style-modules-or-functors-for-now)).
- `Lib.fj` imports every module that is not deferred, so `feijoa check --root lib lib/Lib.fj` checks the whole library apart from those.

## Data structures for programs

`Programs/` holds data structures for people and agents who write certified programs ([ADR-34](../docs/decisions/adr-34-program-library.md)). They are written for Feijoa and follow these conventions:

- The interface is a `structure` with the operations and their laws, such as `FiniteMap` in [Programs/FiniteMap.fj](Programs/FiniteMap.fj). A program or a theorem takes a value of it as an explicit argument, `(D : FiniteMap E)`, and calls `D.find`. An implementation is a value of the structure, such as `hash_map nat_keys nat_hash`, and only the entry that is extracted names one.
- A map that keeps its keys in order is an `OrderedMap` ([Programs/OrderedMap.fj](Programs/OrderedMap.fj)), such as `b_tree nat_order`. It extends `FiniteMap`, so the functions for finite maps take `D.toFiniteMap`. A client that asks for a finite map with a certain test for equal keys takes `for_keys D.toFiniteMap nat_keys`. Use an ordered map when strangers choose the keys: they can choose keys that share a hash, and `hash_map` then takes quadratic time.
- A field takes the type of the values as an explicit argument, `D.find V k m`, because Feijoa refuses an implicit argument there. The functions derived from the interface take it implicitly, `put D k v m`.
- A test that a program branches on is a `Bool` with laws, not a decision that carries a proof. Use `nat_leqb` for `leq`, and a `KeyEq` for equal keys. [Programs/BoolTest.fj](Programs/BoolTest.fj) has the lemmas for proofs about them.
- An operation goes through a recursive result once and calls the function it is given once. Reading the old value in two places doubled the time with each change in a trial.
- A recursive result is not used under a condition inside another expression, because the compiled program then reads the whole list ([rules for programs that run](../docs/design/program-library.md#rules-for-programs-that-run)).
- A program holds a matrix as the list of its rows. `rows_product` in [Programs/MatrixProduct.fj](Programs/MatrixProduct.fj) multiplies two, and `rows_product_correct` says that the result has the rows of `matrix_mult`, which itself takes twice as many steps for two 10 by 10 matrices and four times as many for 40 by 40, because it holds a matrix as a function on `Fin n` ([#615](https://github.com/d2b4/feijoa/issues/615)). A matrix has no interface, for [these reasons](../docs/design/program-library.md#matrices-are-lists-of-rows). The client is [`examples/matrices/Product.fj`](../examples/matrices/Product.fj).
- A queue is a `Queue A` ([Programs/Queue.fj](Programs/Queue.fj)), such as `two_list_queue A`. To look at the first item, call `C.first`. A program that takes it out with `C.pop` and goes on with the queue from before can take quadratic time.
- A message format is a `Format A` ([Programs/Format.fj](Programs/Format.fj)): `F.enc` writes a value as a list of bytes and `decode F` reads a whole message. Put formats together with `pair_of`, `either`, `list_of` and `as_type`, and nobody has to prove anything about bytes. For input from strangers, read numbers with `number_upto` and lists with `list_upto` ([Programs/LimitFormat.fj](Programs/LimitFormat.fj)), because a very long number takes quadratic time to read. Writing one does too.
- A program that answers requests is a `Service A B` ([Programs/Service.fj](Programs/Service.fj)). Its specification is a second service that is easy to read, and an `InStep` shows that both give the same replies. `on_bytes` ([Programs/Wire.fj](Programs/Wire.fj)) makes a service on bytes from it and two formats, and `same_serve` carries the theorem over.
- A test of an answer that another program computes is a `Checker Right` ([Programs/Checker.fj](Programs/Checker.fj)): `K.test x w` is `none` when the witness `w` shows `Right x`, and otherwise says what is wrong. Put checkers together with `both`, `either` and `decide_by`, and turn one question into another with `through`. To ask a SAT solver, write the question as a `Formula` and use [Programs/SatChecker.fj](Programs/SatChecker.fj). Inside a proof, run a checker on `list_map_of`.
- What a program costs is proved about the function that `feijoa extract --steps-module` writes ([guide](../docs/guide.md#proving-what-a-program-costs)). The counted forms of library operations have names that end in `_c`, such as `drop_c`, and their bounds are in the modules whose names end in `Cost`. Use `sums` ([Programs/Sums.fj](Programs/Sums.fj)) for the inequalities.
- A proof by cases on what a test or a look-up says uses `by_test` or `by_option`, which give each case the equation. A theorem that needs two such answers at once uses `at_answers`.
- The clients and the deliberately wrong implementations are in [`examples/finite_maps/`](../examples/finite_maps/README.md), [`examples/ordered_maps/`](../examples/ordered_maps/README.md), [`examples/services/`](../examples/services/README.md) and [`examples/checkers/`](../examples/checkers/README.md), and the growth of the running time is tested in `tests/extraction.sh` and `tests/steps.py`.

## Provenance header

A ported file starts with exactly these two lines before `module` (other comment lines may follow them):

```text
-- Ported from Quince: <path of the .v file in Quince> at <Quince commit>
-- Upstream source: <the original source that Quince's own provenance header names, or "none, original to Quince"> (license: <that source's license>)
```

A file written for Feijoa (for example a lemma the port needed and Quince proves elsewhere) starts with `-- Origin: written for Feijoa` and the reason. Quince's provenance headers and its `docs/sources/` give the upstream source and license; copy them, do not infer them. A file written for Feijoa is under Feijoa's own [MIT license](../LICENSE), and its ledger row says so. If it takes names, definitions or statements from another library, the row also names that library's license. A source under a license that [NOTICE](../NOTICE) does not list needs its notice in `licenses/` and an entry there.

## Ledger

[LEDGER.md](LEDGER.md) has one row per module. The `Reviewed` column is filled only after someone compared every declaration's *kernel-level* statement (`feijoa check --emit-core --root lib <file>`) with the Quince original, not the surface text: implicit arguments, omitted motives and the carrier of `a = b` are chosen by the unverified elaborator, and `--emit-core` shows what the kernel checked. Write the reviewer and date, or why a statement differs from the original.

The pilot records three numbers per ported file: Feijoa lines per Rocq line (both counted without blank and comment lines), check time per declaration (the gate prints it with `--bench`), and defects filed against Feijoa. A defect goes in [docs/capability-map.md §4](../docs/capability-map.md#4-open-defects) with its reproduction; the ledger row names it.

## Commits

These rules shape the commits a pull request is developed and reviewed in:

- One ported file per commit, with its ledger row, so that each port can be reviewed on its own.
- A commit to `lib/` touches no file under `Feijoa/` or `Main.lean`. A front-end fix that a port needs is a separate commit under Feijoa's own rules ([AGENTS.md](../AGENTS.md)), with its own tests, and `scripts/verify.sh` before it.

When it lands, a pull request may be squashed into one commit on `main` (the sponsor's choice for PR #1, 2026-11-27); its review history stays on the pull request. Documents therefore do not cite a pull request's intermediate commits by hash.
- Pilot defects `D13`–`D17` and `D19` are all closed ([docs/defect-history.md](../docs/defect-history.md)); if a new port hits an open defect, record it in the [open-defect table](../docs/capability-map.md#4-open-defects) and work around it rather than mixing front-end fixes into a `lib/` commit.
- License notices of upstream sources that `lib/` files derive from are kept verbatim in [licenses/](licenses/).
