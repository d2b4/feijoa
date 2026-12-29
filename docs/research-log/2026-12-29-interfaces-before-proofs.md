# 2026-12-29 — With Interfaces Written First, the Library Builds in 22 Instead of 33 Seconds

- **Finding:** if importers wait only for a module's interface file, and that file is written before the module's proofs are elaborated, the library builds in two thirds of the time after a change that affects most of it. A build of every target gains nothing on 4 cores.
- **Change:** `fj_module` in [`bazel/feijoa.bzl`](../../bazel/feijoa.bzl) runs `feijoa elaborate --statements` to write the interface file, and then `feijoa elaborate --same-interface` on the whole module. Before, one step wrote the interface and the core. [The design](../design/object-files.md#elaborating-modules-in-parallel) gives the reasons.
- **Time after a new `def` in `Foundations.Prelude`**, on a 4-core cloud worker with Bazel 9.4.0. The program and the `.fj` files are the same in both columns, those of this change on top of `dcbd0e9`. Only the rules differ. Each cell lists three runs. The longest chain is what Bazel reports as "Critical Path".

  | Build | One step | Interface first |
  | --- | --- | --- |
  | `//lib:Lib --norun_validations`, the library without the goal pass | 32.3, 33.9, 33.1 s | 22.4, 21.3, 22.3 s |
  | Its longest chain of steps | 30.6, 32.0, 31.3 s | 15.2, 14.3, 14.7 s |
  | `//lib/... //examples/...`, with the goal pass on every module | 49.3, 47.4, 51.6 s | 49.6, 47.4, 46.7 s |
  | Its longest chain of steps | 36.8, 33.9, 35.7 s | 33.3, 33.7, 33.1 s |

- **Why the larger build does not gain:** it keeps all four processors busy already, and the statements are now elaborated twice, which costs 10 s of processor time over all modules. More processors would not help it much either. The goal pass elaborates each module once more, after the module's own elaboration. For `Surface.LinarithCorpus` the two took 18 and 16 s in a fourth run, one after the other, and those two steps were the whole critical path.
- **The interfaces agree.** For all 172 modules of `lib/` and `examples/`, the interface file made without proofs has the same bytes as the one made with them. Two statements had to be changed for that, `sym_refl` in `Foundations.Equiv` and in `Surface.Identity`. Each left out an argument that only its proof determined, and now writes it out.
- **What now sets the limit** is one module, `Surface.LinarithCorpus`, which takes 17 s to elaborate. The slowest in the library is `Numbers.CutsAdd`, at 5 s.
- **Replay:** `python3 docs/experiments/object-files/interfaces.py` compares the interfaces and computes the chains. For the times, build `//lib/... //examples/...`, add a `def` with a new name to `lib/Foundations/Prelude.fj`, and build the target in the table. For the first column, take `bazel/feijoa.bzl` from `dcbd0e9`.
