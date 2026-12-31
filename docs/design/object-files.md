# Object Files: Reusing the Work Done on a Module

**Status:** in use by the Bazel build and by the [agent server](#the-agent-server). Extraction does not read the files yet. The sponsor made the [decisions](#decisions) at the end of this document on 2026-12-27. [Order of work](#order-of-work) says what is done.

Feijoa will write what it learns about each module to files. A later build then repeats a step only when something that the step reads has changed. No proof is skipped: a source is accepted only after the matcher and the kernel have checked every declaration in it, proofs included.

This document covers the files, the steps that write them, what has to be proved about them, and how Bazel runs the steps. [The specification](specification.md#generated-files) says what a reader may conclude from each file.

## The problem

`feijoa check` processes everything that a module imports again, from source. The build did the same before it used object files, and the times here are from then. Of the 54 to 58 seconds that this takes for the whole library, the elaborator uses 46 to 50. The elaborator turns the text that authors write into [core](specification.md#concepts), the explicit language that the kernel checks. The parts that make a result trustworthy take the other 8 seconds: the [matcher](../terminology.md#translation-validation-with-a-verified-validator), which compares core with the source, the resolver, which looks up names, and the kernel.

The [vision](../vision.md) asks for fast checking, so that agents can work on a growing library. Stored results would help most when little has changed. These times are for checking one library module with all its imports. They are sums of times measured per module, and leave out `Lib`, which imports every other module:

| Situation | Median | Slowest tenth starts at | Slowest |
| --- | ---: | ---: | ---: |
| `feijoa check` | 0.83 s | 30.6 s | 52.6 s |
| The module was edited, and its imports have stored results | 0.31 s | 5.5 s | 10.6 s |
| Nothing was edited | 0.19 s | 4.3 s | 7.8 s |

The matcher, the resolver and the kernel run on every module in all three rows. The [research log](../research-log/2026-12-27-object-files.md) has the method behind every measurement in this document. Most come from throwaway prototypes. A [second entry](../research-log/2026-12-27-object-file-commands.md) measures the commands that now exist.

## Steps and files

Three steps replace the single check. In this document, a module's *imports* are all the modules it imports, directly or through others.

| Step | Reads | Writes |
| --- | --- | --- |
| **Elaborate** module `M` | `M`'s source, and its imports' interface files | `M`'s interface file and core file, the first [before any proof is elaborated](#elaborating-modules-in-parallel) |
| **Check** module `M` | `M`'s source and core file, and its imports' checked interfaces | `M`'s checked interface and check record |
| **Join** all modules | Every module's checked interface and check record | The report on the whole source |

The check runs the matcher and the kernel on every declaration of `M`, proofs included. It takes the statements and definitions of `M`'s imports as given, because their own checks cover them. The join makes sure that all these separate checks were about the same modules. A *full check* does the work of the last two steps in one: it reads every module's source and core file, and runs the matcher and the kernel on all of them. The library gate still runs one.

| File | Holds |
| --- | --- |
| **Interface file**, `M.fji` | What the elaborator needs in order to elaborate a module that imports `M`: the names of the modules that `M` imports directly, and for each declaration its type, universe parameters, kinds of argument and record fields, whether it is an instance, and the body of a `def` |
| **Core file**, `M.fjo` | The whole module in core, with its proofs and its positions in the source, and SHA-256 digests of what it was made from: `M`'s source, `M.fji`, and the interface file of each import. Also which build of `feijoa` made it, and the bound on recursion (`--fuel`) |
| **Checked interface**, `M.fjk` | What the matcher and the kernel need in order to check a module that imports `M`: the names of the modules that `M` imports directly, and for each declaration its kind (`def`, `opaque`, `theorem` or `axiom`), its statement in core, the body of a `def`, the facts that the matcher uses, and the axioms that it depends on. It refers to declarations of other modules by name, and names every declaration that the check of `M` saw, used or not |
| **Check record**, `M.fjr` | Which files the check of `M` used: a digest of `M.fjk`, and one of the checked interface of each import. Also the digests that `M.fjo` holds of `M.fji` and of each import's interface file, and the bound on recursion (`--fuel`) |

An interface file and a checked interface leave out the proofs of theorems and the bodies of opaque definitions. A module that imports `M` cannot use them: neither the elaborator nor the kernel unfolds them. All 111 modules of the library and the examples pass the kernel with those parts of their imports removed.

Two entries in these files are there because of what the others leave out. A theorem without its proof looks like an axiom, so a checked interface records each declaration's kind and the axioms behind it. And a step receives its imports as a set of files, so each file names its module's direct imports, from which the step works out the order in which to read them.

This is what makes reuse effective. When someone changes a proof in `M`, `M` is elaborated and checked again, but its interface file stays the same, byte for byte, because the build [makes it without the proofs](#elaborating-modules-in-parallel). The modules that import `M` are therefore not elaborated again. The same holds for its checked interface, unless the new proof depends on different axioms, so they are not checked again either.

## When a step runs again

A step runs again when a file it reads, the `feijoa` program or a setting has changed, and at no other time. After a change to a proof that depends on the same axioms, that means elaborating and checking one module. The join does not run again, because neither the checked interface nor the check record has changed ([measured](../research-log/2026-12-28-separate-checks-under-bazel.md)).

The unit of change is a whole file. When a `def` changes, every module that imports it is elaborated again, including one that never mentions it. Smaller modules reduce this waste. Recording which declarations each module used would reduce it further. That is worth building only if measurements show that much work is wasted.

## Elaborating modules in parallel

**The problem.** Nothing can be elaborated before its imports' interface files exist. If one step wrote both files of a module, modules that wait for each other would form a chain that takes 30 of the 66 seconds of elaboration in the library and the examples. Extra processors could not bring the time below 30 seconds.

**The solution** is to write the interface file before elaborating any proof, in two steps:

1. **Interface** (`feijoa elaborate --statements`): elaborate the statements and the `def` bodies of `M`, and write `M.fji`. Modules that import `M` can start now.
2. **Proofs** (`feijoa elaborate --same-interface M.fji`): elaborate all of `M`, proofs included, compare the interface that results with `M.fji`, and write `M.fjo`. If the two interfaces differ, the step fails.

Every proof is still elaborated and then checked. If a proof in `M` is wrong, the second step or the check of `M` fails. `M` then has no checked interface, so no module that imports `M` can be checked, and the join cannot run. The modules that import `M` may already have been elaborated by then. That wastes time and accepts nothing.

| Elaborating the 172 modules of the library and the examples | Total work | Longest chain |
| --- | ---: | ---: |
| One step per module | 66 s | 30 s |
| Two steps per module | 76 s | 17 s |

The chains are sums of times measured per module, not the times of a parallel run. The 10 seconds of extra work come from elaborating statements twice. The gain therefore depends on idle processors: [with four, the library builds faster after a change to a module that most others import, and a build of every target takes as long as before](../research-log/2026-12-29-interfaces-before-proofs.md).

**Why the second step repeats the statements.** It could read them from `M.fji` and elaborate only the proofs. But a proof can settle an argument that its statement leaves out, and `feijoa check` elaborates the two together. Repeating the statements keeps one way of elaborating a module, and lets the step compare the results.

**The condition** is that a statement has the same meaning without its proof. The author has to write out an argument that the elaborator can infer only from the proof. Two of the 172 modules had such a statement, `sym_refl` in `Foundations.Equiv` and its copy in `Surface.Identity`, and both now write the argument out. For every other module, the interface made without proofs was the same as the full one. `feijoa check` still accepts a statement that breaks the condition. The build does not, and the error says what to do. It does not fall back to one step for such a module, because then the modules that import it would wait again without anyone noticing, and there would be a second way to build a module.

After this, the slowest single module sets the limit. `Surface.LinarithCorpus`, an example, takes 17 seconds alone. In the library the slowest is `Numbers.CutsAdd`, at 5 seconds. The next gain is to split such modules or to make their proofs faster.

## What has to be proved

**The claim.** If every module passes its own check, and the join finds that those checks agree about the modules they import, then a full check's guarantees hold for the whole source. [The specification](specification.md#generated-files) lists what that includes.

**What is proved.** The claim holds for the typing rules. If modules were checked separately, with their imports' proofs hidden and their declarations numbered differently, then joining them gives a well-formed whole. The theorem is `SigWf.linkAll` in [`Rules/Link.lean`](../../Feijoa/Rules/Link.lean). It assumes that what each module saw of its imports agrees with the modules being joined (`LinksFrom`).

The same is proved for most of the checker that runs: name lookup, the kernel and the list of axioms. The theorems are `Joins.report_sound` and `Joins.report_syms_sound` in [`Link/Module.lean`](../../Feijoa/Frontend/Resolve/Link/Module.lean). If each module's check accepted it over its own view of its imports, and each view agrees with the library that the modules join into, then the joined library has every property that a check of all the modules in one run guarantees, apart from the matcher's. Those are that every declaration of the source is there, that its core is what the resolver gives for it, that all of them are derivable, that each lists every axiom it depends on, and that every name stands for one declaration.

The matcher compares a module's core with its source. To read a name from another module, it uses facts about that module's declarations, such as which arguments may be left out. `MatchJoins.sound` in [`Link/Matcher.lean`](../../Feijoa/Frontend/Resolve/Link/Matcher.lean) shows that in the joined library the matcher accepted every module, each against exactly the library's facts about the modules that it reaches through its imports. That is what [the specification](specification.md#generated-files) asks for. A full check in one run gives the matcher the facts about every module loaded so far, reached or not. The theorem doesn't say that the matcher's answer would be the same with those.

These theorems assume that each check saw a view that agrees with the library. For name lookup, the kernel and the axioms, `SeparateChecks.sound` in [`Link/Separate.lean`](../../Feijoa/Frontend/Resolve/Link/Separate.lean) proves it for views made from checked interfaces. A checked interface refers to other modules' declarations by name, so checks that number declarations differently can use each other's interfaces. The theorem assumes four things of the checks, taken in order: every module has a name of its own, each check reads only interfaces that earlier checks wrote, it reads one for each module that it imports directly, and it accepts its module. Then the modules join into one library, with the properties above. An interface that needs a missing module is refused when the view is made.

For the matcher's facts, `SeparateMatches.joins` in [`Link/SeparateMatcher.lean`](../../Feijoa/Frontend/Resolve/Link/SeparateMatcher.lean) proves the same. There each check also tests that the files it was given are those of the modules it reaches, neither fewer nor more (`coversImports`).

It follows that the join can read the axioms of the whole library from the checked interfaces: a view made from all of them, in the order in which the checks wrote them, has every declaration of the library, with the axioms that the declaration rests on.

Following `viewOf`'s definition step by step is slow, because it searches a list for every name. `fastViewOf` in [`Link/FastView.lean`](../../Feijoa/Frontend/Resolve/Link/FastView.lean) uses a hash table, and `fastViewOf_eq` proves that it gives the same view and refuses the same interfaces.

A checked interface and a check record read back from their files as they were written (`decodeChecked_encodeChecked` and `decodeRecord_encodeRecord` in [`ObjectFile/Checked.lean`](../../Feijoa/Frontend/ObjectFile/Checked.lean)). The writer makes this true: it reads the bytes back and returns them only if the result is the same.

`feijoa check-module` runs the check of one module. `checkModule_sound` in [`CLI/CheckModule.lean`](../../Feijoa/CLI/CheckModule.lean) says what an accepted run establishes: the matcher and the kernel accepted every declaration over the view and the facts that the checked interfaces give, those cover exactly the modules that this one reaches, and the files that it wrote hold the result. These are the steps that `SeparateChecks` and `SeparateMatches` are made of.

`feijoa join` tests that the separate checks fit together. `joinFiles_sound` in [`CLI/Join.lean`](../../Feijoa/CLI/Join.lean) proves the claim for it. If the check records come from accepted runs of `feijoa check-module`, and no two of the checked interfaces that those runs read or wrote are different files with the same digest, then the joined modules have the guarantees of a full check, except that the matcher saw only the facts about the modules that each module reaches. The report lists exactly their declarations and axioms. [The specification](specification.md#what-the-files-prove) gives the steps of the argument.

**What is not proved yet.** Neither of these is needed for the guarantees of a full check:

1. That elaborating a module from its imports' interface files gives the core that a run from source gives it. [`compare_library.py`](../experiments/object-files/compare_library.py) compared the two over the whole library once, on 2026-12-27, and no gate repeats that. The merge check runs the matcher and the kernel on core made from interface files, and the weekly run does the same from source. The rest of the agreement is proved: when the core files are up to date and hold the core that a plain check used, a full check that reads them gives the same report (`checkFilesFromCore_agrees`).
2. That the matcher's answer for a module stays the same when it is also given the facts about loaded modules that the module does not reach, as in a full check. Without this proof, a source whose modules all pass could in principle still fail a full check. [The specification](specification.md#generated-files) says that this should not happen, but it is not one of the guarantees that the separate checks need.

**What the join does.** It computes the digest of every checked interface that it is given, and compares it with the digests in the check records. If they agree, each module was checked against the very interfaces that are being joined. It also compares the digests of interface files in the records. The check of one module cannot tell that its core file was made against an old interface file of an import, because it does not read the import's core file. The join also makes sure that no import is missing, that no module appears twice and that every check had the same `--fuel`, and it lists the axioms. It ignores the files of modules that the root does not reach. It checks no proof a second time. A build that gave some check an old version of an import fails here.

**Why every check needs the same `--fuel`.** The kernel checks a whole library with one bound on recursion, and the theorem about its separate checks (`SeparateChecks.sound`) is stated for one bound too. The guarantees themselves do not mention the bound, so checks with different bounds may be just as good, but that is not proved, and the join refuses them. The cost is that no module can be given a larger bound on its own: if one needs it, everything that is joined with it has to be checked with the larger bound too. To lift this, the theorems have to be extended first.

**What stays trusted.** Feijoa trusts that two files with the same SHA-256 digest are the same, which `joinFiles_sound` takes as an assumption about the files that the runs read and wrote. It trusts that a file with a valid checksum holds what a step wrote ([ADR-23](../decisions.md#adr-23-local-files-are-trusted-security-is-a-non-goal) puts forged files out of scope). And it trusts that the elaborator which wrote a core file belongs to the same version of Feijoa as the checker that reads it. Bazel makes sure of that. The core file records the program that wrote it, but `check --core` does not compare it. Only the [agent server](#step-2-read-the-files-that-bazel-made), which runs outside Bazel, does.

**A core file that is out of date is refused.** The matcher cannot notice every old core file. It does not compare a theorem's proof, or the body of an opaque definition, with the source, and it does not settle every term that an author left out ([#154](https://github.com/d2b4/feijoa/issues/154), [#225](https://github.com/d2b4/feijoa/issues/225)). Without the digests, `check --core` would accept a source whose proof had been broken since the core file was made. So the check compares the recorded digest of the source with the source, and the recorded digest of each import's interface file with the one in that import's own core file.

**Checking from source stays the default.** Neither `feijoa check` nor `feijoa lsp` reads an object file unless an option asks for it. The library gate asks for it in Bazel, where the core files already exist, and the matcher and the kernel then run on every module as they do from source. The weekly [`verify-cold.yml`](../../.github/workflows/verify-cold.yml) also runs that gate from source.

## The file format

A file has a format version, the kind of file, a length, the contents and a checksum. The contents are a table of terms. Each distinct term is stored once, and larger terms refer to the smaller ones by position.

**Feijoa uses a format of its own.** The alternative was Lean's own memory format, which loads about as fast but needs `unsafe` code. A damaged file in that format can crash the program: in a test without a checksum, 60 copies each had one bit flipped, and 9 of them crashed it. Our own format stores the core of all 111 modules in 1.2 MB, against 7.1 MB in Lean's. The reader always terminates. The writer reads each file back and compares it before handing it over, so a mistake in the format code stops the step and never stores a wrong term.

**A damaged file is refused.** The reader verifies the checksum before it uses the contents. Under Bazel the step then fails. It does not fall back to the source, because Bazel would not know that the result came from another input. Without Bazel, Feijoa ignores the file and makes it again.

**Three things stay out of interface files and checked interfaces,** the files that other modules' steps read in this design:

- *Digests of the inputs.* With them, a file would change whenever an import's file changed, even if nothing else in it did, and every later step would run again. Bazel keeps its own record of the inputs. The digests that the join needs are in the check record, which no module's step reads. Where Feijoa manages the files itself, the digests are part of the file's name.
- *The identity of the `feijoa` program.* Bazel tracks the program as an input, and elsewhere its digest is part of the file's name too. The format version must be increased whenever the format or the meaning of a file changes.
- *Declaration numbers.* The kernel numbers declarations by position, and the same declaration has different positions in different checks. The files use names, and each step assigns its own numbers.

**Core files do hold digests of their inputs**, of the module's source and of the interface files, so that the check can [refuse one that is out of date](#what-has-to-be-proved). They also hold the digest of the program, for the [agent server](#step-2-read-the-files-that-bazel-made). Bazel computes that one once for each build of the program, and not on each run. They cause no extra work. No other module is elaborated or checked from a core file. A change to a proof in an import changes no interface file, so the core files of the modules that import it stay the same. The check record cannot hold these digests, because the check itself writes it, after it has read the core file. A separate file beside the core file could, but the check would have to read both, and nothing would run less often.

## Bazel

Bazel builds Feijoa and decides merges ([bazel/README.md](../../bazel/README.md)). Object files change only the rules for `.fj` files.

**What changes in the rules.** Each module of `lib/` and `examples/` already has a Bazel target, `fj_module` in [feijoa.bzl](../../bazel/feijoa.bzl), which used to check the module and its imports from source in one action. It now writes the module's interface file, elaborates the module from its imports' interface files, checks it over their checked interfaces, and joins its check with theirs. The import graph and the list of allowed axioms work as before. `feijoa_binary`, which extracts programs, keeps reading the source until [extraction](#extraction) can use core files.

**What Bazel does.** It stores the files, decides which steps to run again, runs steps in parallel, and shares results between worktrees and machines. Two conditions have to hold:

- *The same inputs give the same bytes.* Building all 111 modules twice from nothing on one machine gave the same files. Two machines have not been compared.
- *Every input is declared.* In a prototype, the steps ran in Bazel's sandbox, which hides undeclared files.

In that prototype, elaborating all 111 modules took 37 seconds on 4 processors. A second workspace that shared the cache took 8 seconds and ran no step again.

**The commands** name every file they read or write. The full check reads sources and core files, and the join reads neither:

```sh
feijoa elaborate --statements M.fj --interface A.fji --write-interface M.fji
feijoa elaborate M.fj --interface A.fji --same-interface M.fji --program-digest-file feijoa.sha256 --write-core M.fjo
feijoa check M.fj --root DIR --core A.fjo --core M.fjo
feijoa check-module M.fj --core M.fjo --checked A.fjk --write-checked M.fjk --write-record M.fjr
feijoa join M --module A.fjk A.fjr --module M.fjk M.fjr
```

**The shared cache.** Machines can share finished steps through S3 ([how](../../bazel/README.md#shared-cache)). A check that decides a merge reads only what CI on `main` wrote. That rule matters more now than when each module had a full check, because Feijoa relies on a checked interface from the cache without repeating the work behind it. No proof about Feijoa can cover a cache with a wrong record of what a step made ([the specification](specification.md#files-in-the-build-and-its-cache) says what a cached file guarantees). The weekly run on `main` reads nothing from the cache, so it can reveal such an error, though only afterwards.

**Without Bazel**, an option such as `feijoa check --objects DIR` would keep the files in `DIR`, each named by a digest of its inputs. Feijoa would write a file under a temporary name and then rename it, so that no reader sees half a file. Deleting the directory is always safe.

## The agent server

**The problem.** Agents check their work with [`feijoa lsp`](agent-tooling.md), which stays running and keeps what it has checked in memory. After an edit in the open module it checks only from the edited declaration on. But an edit to an import made it elaborate and check every import again, and then the open module. For `Numbers.CutsAdd`, which has 42 imports, that took 10 seconds, as long as the first check, even if the edit was a comment. The [measurements](../research-log/2026-12-30-server-keeps-elaborations.md) show that four fifths of this was elaboration. The matcher and the kernel took under 2 seconds.

There are two things to improve, a check after an import changed and the first check of a session, and each has its own step.

### Step 1: keep elaborations in memory

**What it does.** The server keeps the elaboration of each import, together with everything that the elaboration depended on: the bound on recursion, the parsed module with its source positions, and the entries of the modules that it reaches, which are what an interface file holds. It uses the result again when all three are the same. The open module is treated likewise. If its imports still show the same entries, the server takes the elaboration of its declarations from the last check, up to the first one that differs.

So the work depends on what the edit changed:

| Edit in an import | Elaborated again |
| --- | --- |
| A comment after its last declaration | Nothing |
| A comment or line above a declaration, or another proof | That import |
| A statement, or the body of a `def`, or a new declaration | That import, the modules that import it, directly or not, and the open module |
| A mistake that the elaborator reports | That import. The elaborations of all other modules are kept |

**The matcher and the kernel still check every import**, and every declaration of the open module, whenever an import has changed. No verdict rests on a stored one from before the edit.

**What is proved.** The server gives the verdict, and the error, that it would give if it elaborated everything again: `elabDepModulesMemo_eq` for the imports and `checkDeclsKnown_eq` for the open module. Both have a condition, that the stored elaborations are what the elaborator gave, and `ServerStateInv` includes it. The server starts with nothing stored, and every message keeps the invariant. The theorems that its verdict is sound, and the same as a fresh check's, therefore hold as before, without a new assumption.

**What it does not do.** It keeps one elaboration for each module name, the latest, and at most 512 of them. Beyond that it drops the oldest, so that a long session cannot grow without end. A change to one entry of an import elaborates every module that reaches it, including one that does not use that entry. And it does nothing for the first check of a session.

### Step 2: read the files that Bazel made

**What it does.** `feijoa lsp --objects DIR` reads the interface files and core files in `DIR` when it starts. It keeps what they hold in the form of step 1: the elaboration of a module, with everything that the elaboration depended on. When it has no elaboration of an import from the session itself, it uses the one from the files, under the same condition as in step 1. The bound on recursion, the parsed module and the entries of the modules that it reaches must all be the same. So a file whose source has changed since the build is not used, and the files of the other modules still are, unless what those modules see has changed too.

The first check of `Analysis.IntermediateValue`, with 85 imports, takes 6 seconds instead of 39, and that of `Numbers.CutsAdd` 5.4 seconds instead of 8.5. Reading the files of all 150 library modules adds 0.3 seconds to the start ([measurements](../research-log/2026-12-30-server-reads-object-files.md)).

**The matcher and the kernel still check every import** in every session. The files only save elaboration.

**Which files it reads.** An agent's tools start the server ([agent tooling](agent-tooling.md)). If the `feijoa` that they start lies in Bazel's output folder, they pass the folders `lib` and `examples` beside it. The files are there after `bash scripts/bazel.sh build //lib/...`. The tools do not run Bazel themselves, because an agent that only wants a verdict should not wait for a build. The server leaves out a file that does not fit, and elaborates that module:

- a core file whose digests do not fit: that of the module's source, that of its interface file, or those of its imports' interface files,
- a damaged file,
- a core file that another build of `feijoa` made, or that was made with another bound on recursion.

A folder that cannot be read is an error, because it was named on the command line.

**Files from another build of `feijoa`.** Under Bazel, a step cannot meet such files, because the program is an input of the step. The server can, for example after a change to the elaborator when only the program has been built again. The checksums and the other digests would fit, and the server might then answer differently from `feijoa check`. So a core file records which program made it, as the SHA-256 digest of the program. Bazel computes that digest in a step of its own, once for each build of the program. The tools compute it once when they start a server, which takes 12 ms, and pass it on. No check computes one, so the [decision](#decisions) against a digest on each run stands. The digest causes no extra work in the build, because every step runs again anyway when the program changes.

**What is proved.** Two statements, with different conditions:

- *Whatever the files hold, what the server accepts is proved.* The kernel has a proof of every statement, and the matcher found that the statements are those of the source. The theorems that its verdict is sound hold for every content of the files, and `startServerState_inv` shows that the server starts in a state that they cover.
- *If `feijoa elaborate` wrote the files, the server accepts what a check without files accepts.* `ObjectsWritten.faithful` in [`LSP/ObjectsSound.lean`](../../Feijoa/LSP/ObjectsSound.lean) shows that an elaboration from such files is exactly what the elaborator gives for that source and those entries. `checkDepsPrefix_faithful` shows that the outcome for the imports is then the same, errors included. The proof assumes that no two different interface files or sources that the server and those runs read have the same digest, as `joinFiles_sound` does for checked interfaces.

So the server's verdict is that of a fresh check, on two conditions that Feijoa trusts elsewhere too. SHA-256 has to tell files apart, and a file has to hold what the step wrote. The second includes that a file which names this program was written by it. The proof does not need elaboration against interface files to agree with elaboration from source (item 1 of [the list](#what-has-to-be-proved)). If the two differed, the entries would differ, and the server would not use the file.

If somebody replaced a file by a forged one, the server could reject a correct module. It could also accept an import whose written proof does not work, because the file has another proof that does: the matcher does not compare proofs with the source. In both cases `feijoa check`, which reads no files, would show it.

**What it does not do.** It elaborates the module that the agent opens, even if there is a file for it. That is most of the time that is left: 4.3 of the 5.4 seconds for `Numbers.CutsAdd`. An agent usually opens a module in order to change it, but not always, so this may be a next step.

### Alternatives

- **Do nothing.** Agents change imports often while they build up a theory, and the wait grows with the library.
- **Leave the first check as it is, with step 1 alone.** For a quarter of the library's modules it takes 14 seconds or more, and for the newest ones about 40. An agent waits that long each time it starts a server, and the time grows with the library.
- **Files only, without step 1.** The files of a module are out of date as soon as somebody edits it, so an edit to an import would still elaborate it and, without a comparison of the entries, every module after it.
- **Skip the check of the imports as well,** by reading checked interfaces. It would save the 1 to 2 seconds that remain. The verdict would then rest on files instead of on a check in the same process, which is a large price for an interactive tool. We would think again if those seconds grew to dominate.
- **Elaborate imports in parallel.** It would need no files, and the theorems would not have to assume anything about them. But the imports of a module form long chains, so we estimate that 39 seconds would become about 20, on 4 processors that several agents may be sharing.
- **Check again without the files whenever a check that used them fails.** The server would then accept what a fresh check accepts without any condition on the files. But checks fail all the time while a proof is being written, and the first failure would cost the full 39 seconds that the files were to save.
- **Let the tools bring the files up to date with Bazel** before they start the server. Then no file could be from another build. But a start could take minutes, and Bazel would become a condition for using the server.
- **Read each file when it is first needed.** Reading takes 0.3 seconds for the whole library, and a server that reads files later could meet a build that is replacing them.
- **Compare digests instead of the entries themselves.** A check that uses a stored elaboration for everything takes about as long as one from core files, which compares no entries, so a digest would save little. It would also add the assumption that no two modules have the same one.
- **Record which entries a module uses,** and elaborate it again only if one of those changed. This would help after a new `def`, the slow case that is left (7.7 seconds). It needs a proof that elaboration depends on nothing else, and the elaborator's searches look at all the entries that they are given. It is worth trying if new definitions in imports turn out to be common.

### What comparable systems do

- **Build systems** call this [early cutoff](../terminology.md#early-cutoff): a step whose result did not change does not cause the steps after it to run. [Mokhov, Mitchell and Peyton Jones](../bibliography.md#mokhov-mitchell-and-peyton-jones-2020) describe it, and call a store that holds results together with the hashes of their direct inputs *constructive traces*. Step 1 is such a store, with the inputs themselves in place of hashes. They also show that comparing only the first inputs, here the source texts, rules early cutoff out. That is how the server compared imports before.
- **[Salsa](../bibliography.md#salsa)**, a library for incremental compilers written in Rust, does the same for functions inside one program. It numbers the revisions of its inputs, and keeps the old number for a result that comes out the same. We compare the values, because a proof about equal values is simpler than one about revision numbers.
- **[rocq-lsp](../bibliography.md#rocq-lsp)** stores the result of each command under the command, without its position, and the state before it. Our stored declarations work like that. It reads imports from compiled `.vo` files, so it leaves an edited import to the build. Its README announces a store on disk for a future release.
- **[Lean](../bibliography.md#lean-language-server)** loads imports only from compiled files. An edit to an import reaches a file that is open after the user has saved it and asked for a refresh, which builds the import and starts the file's process again. We don't adopt the manual step, because an agent wants the verdict on the sources as they are.

### Costs

`ServerState` has one more store. For the open module and 42 imports the process used 184 MB after seven checks, against 212 MB before the change. The likely reason is that the versions of the imports now share what they have in common, which we have not measured. The change added about 900 lines to `Feijoa/LSP/`, over half of them for a proof that elaborator terms which compare equal are equal. That part is gone since 2026-12-30, when core became the elaborator's own terms ([ADR-31](../decisions/adr-31-numbered-core-variables.md)). The proof is now `ETm.eq_of_same` in [`Frontend/Core.lean`](../../Feijoa/Frontend/Core.lean), about 20 lines, in which one tactic covers nearly all forms of a term. A new form needs a line in the comparison `ETm.same`, and seldom a case of its own in the proofs.

With step 2, the server keeps the contents of all the files for as long as it runs, whether or not a check needs them. After the first check of `Analysis.IntermediateValue` it uses 163 MB, against 188 MB without files. For a small module the files cost about 40 MB. The theorems that the server accepts what a fresh check accepts now assume that `feijoa elaborate` wrote the files. The build has one more step, the digest of the program, and an agent has to build the library once to profit.

## Extraction

`feijoa extract` checks the source before it extracts, and could take core from the same files. Its end-to-end theorem describes a run from source, so it needs a proof that elaborating from interface files gives the same core. It can keep reading the source for now.

## What other systems do

[Lean](../bibliography.md#lean-compiled-modules), [Rocq](../bibliography.md#rocq-compiled-libraries) and [Agda](../bibliography.md#agda-interface-files) store checked modules and trust them when they are imported.

- **Lean** maps `.olean` files into memory. A separate program, `leanchecker`, can run their declarations through the kernel again.
- **Rocq** keeps opaque proofs in a separate part of each `.vo` file and loads it only when needed. A file records a digest of every library it was compiled against, and loading fails if one differs. `rocqchk` checks compiled files again.
- **Agda** stores the result of type checking, inferred arguments included. It checks a module again when a hash of the source, of an import or of the format version differs.

Two works address when this is correct. [Khan et al.](../bibliography.md#khan-et-al-2026) state the general condition: linking separately compiled parts must behave like compiling the merged source. [con-leche](../bibliography.md#con-leche), a verified checker for Lean, proves a theorem that combines runs on single modules, assuming that every run succeeds on the same files. Feijoa needs a theorem of that kind for its own checker.

## Order of work

1. Elaborate each module with only its imports visible. **Done** ([#459](https://github.com/d2b4/feijoa/pull/459)).
2. Look names up faster. **Done** ([#466](https://github.com/d2b4/feijoa/pull/466)).
3. Write and read interface files and core files, and add the `elaborate` command. Compare a check that uses them with a plain check over the whole library. **Done.**
4. Use them in the Bazel rules, with a full check of each module and its imports. **Done**, until step 6 replaced that check.
5. Add the proof about joining modules to the repository and extend it to the checker that runs (**done**). That the matcher answers the same in a full check is still open (item 2 of [the list](#what-has-to-be-proved)).
6. Add checked interfaces, check records and the join. `feijoa check-module` writes the first two (**done**), and all 132 library modules [pass with it](../research-log/2026-12-28-check-module.md), each checked over the files of its imports. `feijoa join` puts the checks together (**done**, with its proof), and [reports the same as a full check](../research-log/2026-12-28-join.md) on every library module. The Bazel rules use both in place of the full check of each module (**done**), and [the specification](specification.md#generated-files) says that a source whose modules all pass, and whose checks join, is checked.
7. Split elaboration into interfaces and proofs. **Done**: the Bazel rules write each interface file first.
8. Make the agent server faster in two steps: [keep elaborations in memory](#step-1-keep-elaborations-in-memory) (**done**), then [read the files](#step-2-read-the-files-that-bazel-made) (**done**).
9. Use the files in extraction.

Making the slowest proofs faster is separate work that would help even a first check, which object files cannot. Thirty of the 1,801 declarations take two thirds of the time.

## Decisions

The sponsor made these on 2026-12-27:

1. **Build this design**, with four changes to its first draft: no digests of the inputs in the files, no falling back to the source under Bazel, no digest of the program on each run, and faster name lookup as part of the first step. The digests were left out because they would make later steps run again for nothing. Core files got them afterwards, where [they do not](#the-file-format), because without them a check accepted a file that was out of date.
2. **Use a format of our own**, so that no file needs `unsafe` code.
3. **Let a module's check take its imports as given, with no full check afterwards, once that is proved correct.** The aim is to run a step again only when that is necessary, to prove that this is right, and to choose module boundaries so that large libraries build quickly.
