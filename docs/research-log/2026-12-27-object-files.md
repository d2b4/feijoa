# 2026-12-27 — What Object Files Would Save

- **Question:** the owner asked for a design for object files, so that importing a module does not mean checking it from scratch. This entry holds the measurements behind [the design](../design/object-files.md). Nothing in Feijoa changed.
- **Machine:** Linux x86-64, 4 cores, Lean 4.36.0, Feijoa's sources as of `50048c7`. One run each unless two figures or a range are given.
- **Where the time goes.** `feijoa check --root lib lib/Lib.fj` takes 61.6 s for 85 modules and 1,801 declarations. In a second program that times each step (54 to 58 s): parsing 0.05 s, elaboration 46.0 to 50.0 s, matcher 0.4 s, resolver 4.0 to 4.4 s, kernel 3.3 to 3.6 s.
  - 14 declarations take 45 % of the time, 30 take 66 % and 100 take 87 %. Declarations that use `linarith` take 34.4 s, those that use `ring` 2.7 s, and the rest 21.3 s.
  - 40 stack samples of `Numbers.CutsBoxDecide` show no single hot spot.
- **With stored core.** The matcher, resolver and kernel run in full on core read from files:

| Module | From source | From stored core |
| --- | --- | --- |
| `Lib` | 61.6 s | 7.2 to 7.6 s |
| `Numbers.CutsMinMax` | 39.8 s | 4.8 to 5.7 s |
| `SyntheticHomotopy.Syllepsis` | 4.7 s | 0.25 to 0.26 s |
| `Numbers.RationalsOrderedField` | 1.23 s | 0.25 to 0.26 s |

- **As separate build steps.** One process elaborates a module from its source and its imports' interface files. Another checks a module and its imports from their sources and core files. Four ran at a time.
  - Elaborating all 85 modules: 42.8 and 46.0 s of work, 25.3 and 26.7 s elapsed. Checking each with its imports: 94.6 and 104.6 s of work, 28.4 and 31.3 s elapsed. Checking each from source would be 662 s of work, added up from the profile and not run.
  - The interface files are 2,922,488 bytes and the core files 5,249,992.
  - A second run from a copy in another directory gave the same bytes for all 170 files. Another machine was not tried.
  - A new comment in `Foundations.Logic`, or another proof of one of its theorems, changed its core file and left its interface file the same.
- **Skipping every check** is the lower bound. The whole checked state of the library is 10.2 MB, takes 1.9 to 2.1 s to save and maps in 0.1 ms.
- **Checking stored core in parallel.** The matcher and kernel took 1.2 to 1.6 s on 4 cores instead of 4.0 s. The resolver got slower, 10 to 11 s instead of 4.4 s, because every task searches one shared list of names.
- **Damage.** Of 60 copies of the file for `Foundations.Prelude` with one bit flipped, 9 crashed the program, 5 were rejected and 46 accepted.
- **A bug found:** 83 of 85 modules elaborate the same with only their imports loaded. `Hierarchy.OrderedRing` and `Hierarchy.OrderedSquares` differ, because `lookupGlobalForLet` in `Feijoa/Frontend/V2/Elab.lean` finds an unqualified name in modules that are not imported. Both forms are accepted by the kernel. [#459](https://github.com/d2b4/feijoa/pull/459) fixed it later the same day.
- **Not tested:** the prototype has no header, digests or checksum, and was not run under Bazel.
- **Replay:** at `2ce611e` with `docs/experiments/object-files/` added, copy the repository with its built `.lake` to a scratch directory and run `bash docs/experiments/object-files/run.sh <copy>` (4 min 22 s). It covers the profile, stored core, parallel, separate-step and `let` measurements. The bit flips, stack samples and grouping by tactic were done by hand and are not in the script.

## Later the same day: our own format, Bazel, and interfaces without proofs

On a 4-core cloud container with Lean 4.36.0, one run each unless noted. The exact commit was not written down for each run. All ran on `main` between `2ce611e` and `7bfb249` ([#459](https://github.com/d2b4/feijoa/pull/459)). The library, the examples, the matcher, the resolver and the kernel are the same in both; the elaborator differs by that fix. The container is not the machine used above, so times in the two sections should not be compared.

- **Our own format.** A reader and writer of about 340 lines of ordinary Lean, for core files only, without a header or checksum. The core files of 112 modules (the library, the examples and a root that imports all) take 1,099,992 bytes, or 400,027 with proofs left out. Writing took 1.2 s and reading 39 ms in all. Every module read back the same. `Lib`'s 85 modules loaded in 16 ms (two runs), and the matcher, resolver and kernel then accepted them in 8.3 to 9.3 s.
- **Under Bazel 9.4.0's sandbox,** with files in Lean's memory format: elaborating 111 modules took 37 s, and rechecking each with its imports 27 s. A second workspace with the same disk cache took 8 s. After a proof edit in `Foundations.Logic`, one module was elaborated again, but 73 checks ran again in 35 s, because each check included its imports. Building again from nothing gave no different file.
- **Imports without proofs.** All 111 modules passed the kernel when the theorems and opaque definitions of their imports, 1,355 of 2,690 declarations, were reduced to statements.
- **Interfaces without proofs.** Each library module was elaborated twice, once as it is and once with every theorem and opaque definition turned into an axiom. The names, universe parameters, types, argument kinds and `def` bodies were compared. 84 of 85 were the same. `Foundations.Equiv` failed with an unsolved argument in `sym_refl`, and its time counts only up to there. Total work was 53.5 s as it is and 8.1 s without proofs. The longest chains, added up from the times per module, were 32.7 s and 3.6 s. With interfaces first and proofs after them, the longest chain would be 9.3 s, ending in `Numbers.CutsAdd`.
- **Replay:** not retained. The commands of [`feijoa elaborate`](../design/object-files.md#bazel) will replace these prototypes.

## A draft proof about joining modules

This is a machine-checked draft of about 2,400 lines of Lean, on top of `Feijoa.Rules`. It was not in the repository when this was written; [step 5 of the design](../design/object-files.md#order-of-work) adds it.

- **Statement.** Three things are given for each module: `view`, the declarations of its imports as its check saw them; `decls`, its own declarations; and `place`, which maps the declaration numbers of that check to those of the joined whole. `LinksFrom T ms` says that for each module in turn, `view` followed by `decls` is well-formed, `place` sends each entry of `view` to an entry of the whole so far that has the same type, the same number of universe parameters and, for a `def`, the same body (`SigMaps`), and the module's own declarations get the next free numbers. Then:

  ```lean
  theorem SigWf.linkAll : ∀ (ms : List CheckedModule) {T : Sig},
      SigWf T → LinksFrom T ms → SigWf (Rules.linkAll T ms)
  ```

- **Hidden proofs.** `SigMaps.hide` proves that the condition on `view` still holds when opaque declarations and theorems, which the rules treat as one kind, are replaced there by bare statements.
- **Not covered:** the matcher, the resolver, the list of axioms, and the step that establishes `SigMaps` for real files.
- **Axioms:** `#print axioms` gives `[propext, Quot.sound]` for `SigWf.linkAll` and `SigMaps.hide`. Compiling the three files took 2 min 43 s with Lean 4.36.0 against the `Feijoa.Rules` of `5cda597`.
- **Replay:** the draft itself was not retained. The proof is now in the repository, as [`Syntax/CMap.lean`](../../Feijoa/Syntax/CMap.lean), [`Rules/Stability/CMap.lean`](../../Feijoa/Rules/Stability/CMap.lean) and [`Rules/Link.lean`](../../Feijoa/Rules/Link.lean), where `CheckedModule` is called `SeparateModule`. `bash scripts/bazel.sh build //:Feijoa.Rules.Link` checks it. The compile time above is that of the draft, and does not apply to these files.
