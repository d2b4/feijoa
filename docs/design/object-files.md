# Object Files: a Stored Form of an Elaborated Module

Status: **being built.** The owner made the [decisions](#decisions) below on 2026-12-27. The split of elaboration into [interfaces and proofs](#module-boundaries-and-parallel-builds), the join step and the names of files and commands are proposals. Done: a module now sees only its imports ([#459](https://github.com/d2b4/feijoa/pull/459)), and names are looked up faster ([#466](https://github.com/d2b4/feijoa/pull/466)). The rest is not built. The measurements come from throwaway prototypes, recorded in the [research log](../research-log/2026-12-27-object-files.md). [The specification](specification.md#generated-files) says what each file guarantees.

## The design

Feijoa will write what it learns about each module to files, so that a build runs a step again only when something that step reads has changed. There are three steps:

| Step | Reads | Writes |
| --- | --- | --- |
| **Elaborate** a module | Its source and its imports' interface files | Its interface file and its core file |
| **Check** a module | Its source, its core file and its imports' checked interfaces | Its checked interface |
| **Join** the modules | Every module's checked interface and core file | The report for the whole source |

Elaboration takes 46 to 50 of the 54 to 58 seconds that a check of the whole library takes. The [matcher](../terminology.md#translation-validation-with-a-verified-validator), the resolver and the kernel, which make a result trustworthy, take the other 8. With stored core, checking the library took about 7.5 s in the prototype instead of 61.6 s.

**A module's check takes its imports as given.** The owner chose this, on the condition that it is proved correct. Until the proof covers the checker that runs, the join step is a full check: it runs the matcher and the kernel on every module again ([when the full check can stop](specification.md#generated-files)).

## What it is for

The [vision](../vision.md) asks for fast checking so that agents can work on a growing library. Today every check of a module elaborates everything it imports. From the library profile, by adding up times per module:

| Checking one library module, without `Lib` itself | Median | Slowest tenth starts at | Slowest |
| --- | --- | --- | --- |
| Today | 0.83 s | 30.6 s | 52.6 s |
| The module was edited, its imports have object files | 0.31 s | 5.5 s | 10.6 s |
| Nothing changed | 0.19 s | 4.3 s | 7.8 s |

## What other systems do

- **[Lean](../bibliography.md#lean-compiled-modules)** stores checked declarations in `.olean` files and maps them into memory. Importing does not check them again. `leanchecker` can replay them through the kernel, and says that it is not an independent verifier.
- **[Rocq](../bibliography.md#rocq-compiled-libraries)** stores compiled libraries in `.vo` files, with opaque proofs in a separate part that is loaded only when needed. A file records a digest of each library it was compiled against, and loading fails if they disagree. A separate program, `rocqchk`, checks compiled files again.
- **[Agda](../bibliography.md#agda-interface-files)** stores the result of type checking, solved implicit arguments included, in `.agdai` files. It checks a module again when a hash of its source, its imports or the format version differs.
- **[con-leche](../bibliography.md#con-leche)**, a verified checker for Lean, reads `.olean` files. One of its theorems combines runs on single modules, on the assumption that each module's run succeeds on the same files.
- **[Khan et al.](../bibliography.md#khan-et-al-2026)** state when separate compilation is correct: linking the compiled parts must behave like the merged sources. In their system a module compiles to the same term wherever it appears.

All three provers trust a loaded file and offer a separate way to check it. Feijoa aims to prove when that is right.

## The files

| File | Holds | Read by |
| --- | --- | --- |
| **Interface file**, `M.fji` | For each declaration: its elaborated type, the kinds of its arguments, its universe parameters, its record fields, whether it is an instance, and the body if it is a `def` | The elaborator, when it elaborates an importer |
| **Core file**, `M.fjo` | The module in core, proofs and source positions included | The check of `M`, and the join |
| **Checked interface**, `M.fjk` | For each declaration: its statement in core, the body if it is a `def`, what the matcher needs to know about it, and the axioms it depends on | The check of an importer, and the join |

The interface file and the checked interface never hold the proof of a `theorem`. Neither the elaborator nor the kernel unfolds a theorem, so no importer needs its proof. In the prototype, editing a comment or a proof in `Foundations.Logic` changed its core file but not a byte of its interface file. All 111 modules of the library and the examples also pass the kernel when the proofs in their imports are left out.

Each file begins with a format version, the identity of the `feijoa` program that wrote it, the kind of file, the module's name, a length and a checksum.

**What stays out.**

- *Digests of the inputs.* The first draft had them in the header. They would change the file whenever an import's file changed, even if nothing this module wrote had changed. Bazel would then run every later step again. Bazel keeps its own record of the inputs. Where Feijoa manages files itself, the digests are part of the file's name.
- *Declaration numbers.* The kernel numbers declarations by position, and each module sees different positions. Names stay, and each step numbers them again.

**The format is our own**, read by a function that always terminates and needs no `unsafe` code. A file is a table of terms in which each distinct subterm is stored once and refers to earlier entries. In a prototype the core files of all 111 modules take 1.1 MB, and `Lib`'s 85 modules load in 16 ms. Lean's memory image takes 7.1 MB and loads in 6 to 17 ms. It would need `unsafe`, and a damaged file could crash it. The prototype had no header, and it did not cover the interface file.

## Trust

**What can be proved.** Suppose each module passes against its imports' checked interfaces. The claim is that the joined modules pass too. A proof exists for the typing rules, though not yet in this repository: modules checked separately, with their imports' proofs hidden and their declarations renumbered, join into one well-formed signature. It assumes that what each module saw of its imports agrees with what is joined. [Khan et al.](../bibliography.md#khan-et-al-2026) state the general form of such a result, and [con-leche](../bibliography.md#con-leche) proves one for a verified Lean checker.

**What is still to be proved:**

1. The same for the checker that runs, including the matcher, name lookup and the list of axioms.
2. *Agreement:* if each core file holds what the elaborator produces for its inputs, the report equals that of a plain check. Until then, comparing the two over the whole library tests it.

**What the join step checks.** It compares what each module saw of its imports with the modules being joined. That is a comparison of files, not a new check, and it establishes the proof's assumption. It also catches a build that passed the wrong interface file.

**What is trusted.** That a file with a valid checksum holds what the step wrote. The matcher does not fix every term that the author left out ([#154](https://github.com/d2b4/feijoa/issues/154), [#225](https://github.com/d2b4/feijoa/issues/225)), so invariants 2 and 5 also rest on the core file being the elaborator's own output. Forged files are out of scope ([ADR-23](../decisions.md#adr-23-local-files-are-trusted-security-is-a-non-goal)).

**Checking everything from source.** `feijoa check` without an object-file option reads none, as today. That stays the default, and `scripts/verify.sh` and the library gate keep using it.

## When a step runs again

A step runs again exactly when a file it reads, the `feijoa` program or a setting has changed. So after a proof is edited, that module is elaborated and checked again, its importers are not, and the join runs.

This is as precise as files allow, and not perfectly precise. If a `def` changes, every module that reads its interface runs again, also one that never uses the `def`. Smaller modules reduce that. A finer record of which declarations were used is possible, and worth it only if a measurement shows much wasted work.

## Module boundaries and parallel builds

**The problem.** A module cannot be elaborated before its imports' interfaces exist. Of the 54 s that it takes to elaborate the library, 33 s lie on one chain of modules that wait for each other. However many cores there are, elaborating it then takes at least 33 s.

**The remedy** is to write the interface before the proofs are elaborated. An importer needs only statements and `def` bodies, so elaboration splits into two steps:

- *Interface:* elaborate the statements and the `def` bodies.
- *Proofs:* elaborate the whole module. Nothing waits for this except the module's own check.

| Elaborating the 85 library modules | Total work | Longest chain |
| --- | ---: | ---: |
| One step per module, as today | 54 s | 33 s |
| Interfaces only | 8 s | 4 s |
| Interfaces, then proofs in parallel | 62 s | 9 s |

The last row is computed from the measured times of the modules, not from a parallel run. It costs 8 s more work, because statements are elaborated twice.

**The condition.** A statement must have its meaning without its proof. For 84 of the 85 modules, the interface made without proofs was the same as the full one. The exception is `Foundations.Equiv`: the elaborator cannot fill in every argument that the statement of `sym_refl` leaves out until it reads the proof. Such a statement needs the argument written out.

The slowest single modules then set the limit: `Numbers.CutsAdd` alone takes 7 s. Splitting it, or making its proofs faster, is the next gain after this one.

## Damaged files

The checksum is verified before the contents are used, and a damaged file is refused. Under Bazel the step then fails. It does not fall back to the source, because Bazel would not know that the result came from another input. Without Bazel, Feijoa ignores the file and makes it again.

## Bazel

**Where the build stands.** The owner is moving Feijoa's build from Lake to Bazel in steps. Lake still decides merges, and [`scripts/verify-bazel.sh`](../../scripts/verify-bazel.sh) runs every gate on a Bazel build as a trial ([bazel/README.md](../../bazel/README.md)). Object files don't depend on how far that move has come: they change only the rules for `.fj` files. Those rules have a target for each module of `lib/` and `examples/`, but each target checks all its imports from source.

**What changes in the rules.** In [feijoa.bzl](../../bazel/feijoa.bzl), `fj_module` gets the steps above in place of its one check, and `FjInfo` carries the files they write. These stay as they are:

- the import graph in [fj_graph.bzl](../../bazel/fj_graph.bzl);
- the rule that a target fails on an axiom that `allowed_assumptions` does not name. The full check reports the axioms now, and the join step will;
- `feijoa_binary`, which extracts from source until [extraction](#the-agent-server-and-extraction) can use core files.

**What Bazel does.** It stores the files, decides what runs again, runs steps in parallel, and shares results between worktrees and machines. Two conditions have to hold:

- *The same inputs give the same bytes.* In a prototype under Bazel's sandbox, building all 111 modules again from nothing gave no different file. Two machines were not compared. Our own format helps here: some of Lean's `.olean` files differ between machines.
- *Every input is declared.* The sandbox showed that the steps read only the files they were given.

In that prototype, elaborating all 111 modules took 37 s on 4 cores. A second workspace with the same cache took 8 s and ran nothing again. After a proof edit in `Foundations.Logic`, only that module was elaborated again.

**The shared cache.** The [relay](../../bazel/README.md#shared-cache) lets machines share finished steps through S3. Its rule covers these files too: a check that decides a merge reads only what CI on `main` wrote. This matters more once the full check stops. A checked interface from the cache is then taken on trust, and the proof cannot cover a cache that returns the wrong file. The weekly run on `main`, which reads nothing from the cache, would catch one.

**The gates.** `scripts/verify.sh` and `scripts/verify-lib.sh` keep checking from source. When the migration turns gates into Bazel tests, the library gate can use these steps instead.

**What Feijoa must offer:** each step as a command that takes explicit paths. The names are not final:

```sh
feijoa elaborate M.fj --interface A.fji --write-interface M.fji --write-core M.fjo
feijoa check-module M.fj --core M.fjo --import A.fjk --write-checked M.fjk
feijoa join --module A.fj A.fjo A.fjk --module M.fj M.fjo M.fjk
```

Under Bazel, `feijoa` does not compute a digest of its own program on each run. Bazel tracks the program as an input, and computing it takes about 0.35 s each time. The identity in the header is set when `feijoa` is built.

**Without Bazel**, and for `feijoa lsp`, `feijoa check --objects DIR` would keep files in `DIR` under a digest of their inputs. A new file is written under a temporary name and then renamed. Deleting the directory is always safe.

## The agent server and extraction

**Agent server.** `feijoa lsp` already keeps checked imports in memory, but only while the whole list of imports is unchanged: an edit to one import checks all of them again. It can use object files at that point, and on a cold start. Its soundness theorem does not depend on the elaborator. Its theorems about agreeing with a batch check need *agreement*, above.

**Extraction.** `feijoa extract` runs the same check first, so it can take core from the same files and nothing after the check changes. Its end-to-end theorem is stated for a run from source and would need it too. It can stay from source at first.

## Simpler steps

- **Speed up the slowest proofs.** Thirty of the 1,801 declarations take two thirds of the time, and those that use `linarith` take 34 s. This would help a first check too, which object files don't. Samples of the slowest module showed no single cause, so it is a series of fixes and not a replacement.

## Order of work

1. Elaborate each module with only its imports. **Done** ([#459](https://github.com/d2b4/feijoa/pull/459)).
2. Look names up faster. **Done** ([#466](https://github.com/d2b4/feijoa/pull/466)).
3. Write and read the interface and core files, with the `elaborate` command. Compare a check that uses them with a plain check over the whole library.
4. Add the elaborate step to the Bazel rules, with a full check at the end. This can land at any point of the move to Bazel.
5. Add the proof about joining modules to the repository, and extend it to the checker that runs.
6. Add checked interfaces and the join step. When the proof is complete, the full check stops.
7. Split elaboration into interfaces and proofs, after `sym_refl` is fixed.
8. Use the files in the agent server and in extraction.

## Decisions

The owner made these on 2026-12-27:

1. **Build the first step,** with four changes to the first draft: no digests in the files, no falling back to source under Bazel, no digest of the program on each run, and faster name lookup in the same step.
2. **Use a format of our own,** so that no file needs `unsafe`.
3. **A module's check takes its imports as given, with no full check afterwards, if that is proved correct.** The aim is to run a step again only when that is necessary, to prove that this is right, and to choose module boundaries so that large libraries build quickly.
