# Feijoa's Abstract Specification

**Status:** draft. The goals below come from the [vision](../vision.md), which the sponsor approved on 2026-12-26. On the same day the sponsor agreed to invariants 6, 9 and 10, and decided how strong invariants 2, 7 and 11 are. The sponsor has not yet confirmed the rest, which summarizes commitments recorded elsewhere in this repository. Where the intent is unclear, this document asks a [question](#open-questions) and states no requirement.

Feijoa tells a reader whether a proof establishes the statement its author wrote, and it runs the programs it has checked. This document says what that requires, in terms that a different implementation could also satisfy. Read it before you make a design decision, and settle the decision in these terms before you open the code.

What follows is what Feijoa guarantees and what it aims for. The [capability map](../capability-map.md) says how much of it holds today and how that is known.

**MUST and SHOULD.** MUST marks a guarantee: a case where it fails is a defect. SHOULD marks an aim that Feijoa works to keep but cannot always guarantee. A known gap in a SHOULD is recorded below, and a change needs a good reason to widen it. A promise in the component table is a MUST unless it says SHOULD.

## Goals

The [vision](../vision.md) says what Feijoa is for. In short, Feijoa is two things: a certified theorem prover for homotopy type theory, and a framework for building programs that come with a checked proof of what they do. It is part of an experiment to find out how far certified programming can go, and it develops together with the libraries that agents build in it.

Three points in the vision shape this specification:

- **Principles such as univalence compute.** They are not axioms, so a definition that uses them can still be run.
- **Agents write most of the code.** They need the same result every time, errors they can act on, and fast checking.
- **People read definitions, statements and reported assumptions, and should not have to read proofs.** When agents write the proofs, the main risk is a correct proof of the wrong statement.

## Concepts

| Concept | Meaning |
| --- | --- |
| **Declaration** | A name, a statement (its type) and usually a body. A *definition* has a body that other declarations may compute with, unless it is marked opaque. A *theorem* has a body that only shows that the statement holds. An *axiom* has no body. |
| **Source** | The text an author wrote: a file and everything it imports. |
| **Surface language** | The language authors write. It lets them leave out what Feijoa can infer. |
| **Core language** | A small, fully explicit language in which nothing is left to infer. Feijoa translates the surface language into it and checks the result. It belongs to Feijoa's own working and can change whenever Feijoa needs it to. |
| **Rules** | They define which core statements are derivable, and Feijoa has no other definition of truth. |
| **Model** | A mathematical interpretation of the rules, used to show that they are consistent. |
| **Acceptance** | The verdict that every declaration in a source is complete and derivable. |
| **Assumptions of a result** | Every axiom it depends on, directly or through anything it uses. |
| **Observable data** | Values that can cross the boundary to the outside world: unit, booleans, natural numbers, pairs, sums and lists of these. |

## Components and their promises

The elaborator turns source, written in the surface language, into the core language. In what follows, "core" means a source's translation into the core language. The kernel checks core against the rules, and the extractor turns checked definitions into programs:

```mermaid
flowchart LR
    Source --> Parser --> Elaborator -->|proposed core| Matcher --> Kernel -->|checked core| Extractor --> Program
    Parser --> Matcher
    Rules -. define what is derivable .-> Kernel
    Model -. shows consistent .-> Rules
```

| Component | Promises to the others | Does not promise |
| --- | --- | --- |
| **Rules** | Every core term has one fixed meaning, and paths, equivalences and transport compute. | That derivability is easy to decide. |
| **Model** | The rules prove no contradiction, and a closed term of observable type has exactly one value. Both hold when no axiom appears in the checked files. | Anything about a particular source file. It plays no part in checking one. |
| **Parser** | The author's text and everything it imports, read as the grammar says, with nothing skipped. | That the source makes sense. |
| **Elaborator** | A proposal: core for a source that leaves things out. Tactics, inference and search all live here. | That the proposal is right. Nothing may rely on it. |
| **Matcher** | The proposed core has the same declarations as the source, in the same order. Their statements and definitions SHOULD say what the source says. | That every elaborator mistake is caught ([what this means for a reader](#what-a-reader-can-rely-on)). That a theorem's proof, or an opaque definition's body, follows the author's text. For those, it matches only the statement. |
| **Kernel** | Whatever it accepts is derivable by the rules, and the assumptions it lists omit none. | To accept everything derivable. It reports running out of resources separately from finding the input wrong. |
| **Extractor** | The program it produces returns the value the definition has, for every valid input. | To handle every definition. It refuses what it cannot run faithfully. |
| **Agent session** | The same verdicts as a fresh check, only sooner, with the open goals that an agent needs next. Its errors SHOULD be [informative](#invariants). | Any verdict of its own. |
| **Libraries** | Checked mathematics, and in time checked parts for building programs, that other work can build on. | Anything that a gate may rely on. The elaborator's tactics may use their lemmas. |

Only the parser, the matcher and the kernel decide acceptance, and this document calls them the gates. New notation has to be parsed and matched, so it makes the gates larger. Inference, tactics and search belong in the elaborator, where a mistake should lead to a rejection and never to a false acceptance.

## Invariants

Every change has to respect these. If a change seems to need one of them relaxed, it takes a [design proposal](../statement-review-guidelines.md#design-decisions).

1. **Sound.** If Feijoa accepts a source, every declaration in its core MUST be derivable by the rules.
2. **Faithful.** The core that Feijoa checks SHOULD say what the author's text says. Feijoa may infer a term that the source leaves out, and the reader MUST be able to see the core that was checked.
3. **Honest about assumptions.** The assumptions reported for a result MUST include every axiom it depends on. The report may list too many.
4. **Complete files only.** Feijoa MUST NOT accept a source that has a hole or a missing import, or whose check exhausted a limit.
5. **One verdict.** Every route that reports acceptance MUST agree with a fresh check of the same source. Feijoa MUST NOT call a result checked if it was obtained by skipping the check.
6. **Convenience never changes the logic.** A new notation, tactic or search method MUST NOT change the rules or the kernel.
7. **Expansion is hygienic.** When Feijoa expands a source into core, every variable MUST keep referring to the binder it refers to in the source, so the choice of a bound variable's name MUST NOT change what is stated or computed. If Feijoa cannot expand a source without confusing two variables, it MUST refuse the source. It SHOULD avoid the refusal by choosing a fresh name itself.
8. **Programs agree with definitions.** Running a program MUST return the value that its definition has. If the definition's inputs include a proof that the program cannot check, Feijoa MUST say so.
9. **Refuse rather than approximate.** A component that knows it cannot keep a promise for some input MUST report that and stop.
10. **Claims match evidence.** Feijoa's own documents MUST keep apart what is proved, what is tested and what is trusted.
11. **Informative errors.** An error SHOULD say what is wrong, where it is, and what Feijoa expected there. Where a short error and an informative one conflict, prefer the informative one.

### What a reader can rely on

People decide whether to trust a result by reading its statement in the source. An accepted theorem is always a real theorem of the rules, but because invariant 2 is a SHOULD, it might be a theorem about a slightly different statement from the one on the page. That would take a wrong choice by the elaborator that the matcher also misses. A reader who needs certainty can print the core and read the statement and the definitions it uses there, because that is what the kernel checked.

### Where the present system falls short

- **Faithful (2).** When a source reads a field of a record, the matcher can accept a field of the same name from a different record type with the same layout, so an elaborator mistake could pass ([#154](https://github.com/d2b4/feijoa/issues/154)). The matcher also does not always fix how many omitted arguments a name stands for ([#235](https://github.com/d2b4/feijoa/issues/235)). Open question 3 covers a third gap.
- **Expansion is hygienic (7).** Feijoa refuses a few recursive definitions because a bound variable reuses a name. This meets the MUST, because no meaning changes, but falls short of the SHOULD ([what is left](elaborator.md#binder-hygiene-defects-d4d5)).
- **Programs agree with definitions (8).** The proof reaches as far as an intermediate program, which Feijoa can run itself. Anyone who runs a standalone native program must also trust the printer, the compiler and the operating system ([extraction](extraction.md)).
- **Informative errors (11).** Some kernel errors about generated terms do not say which part of the term failed. An error from the elaborator says where it is. For most errors from the kernel about two types that differ, so do `feijoa check`, `feijoa extract` and the language server; `feijoa check-module` names only the declaration ([how, and the exceptions](elaborator.md#where-an-error-is)).

## Generated files

**Status:** draft (2026-12-27). `feijoa elaborate` writes interface files and core files, and with `--statements` an interface file alone. `feijoa check` prints the report, which a build can save, and `feijoa extract` writes the program. `feijoa check-module` writes checked interfaces and check records, and `feijoa join` reads them. The Bazel build checks every module of `lib/` and `examples/` this way, and the library gate still runs a full check of `lib/`. The [design for object files](object-files.md) gives the reasons. An agent session reads interface files and core files (`feijoa lsp --objects`) to save elaboration. The disk cache is left out, because the sponsor decided on 2026-12-26 to remove it.

A build runs Feijoa in steps, and each step writes files that later steps read. This section says what a reader may conclude from those files:

- what each file that Feijoa writes guarantees (below);
- [what a Bazel build guarantees](#what-a-bazel-build-guarantees) about the order of the steps and the files that they read;
- [what every file of the build guarantees](#files-in-the-build-and-its-cache), also when it comes from the shared cache;
- [what the files prove](#what-the-files-prove), what is only tested, and what is trusted;
- [what a passing merge check rests on](#what-a-passing-merge-check-rests-on).

A change to what a file guarantees MUST change this section in the same pull request.

**No file stands in for a missing proof.** Feijoa MUST NOT accept a source until the matcher and the kernel have checked every declaration in it, proofs included. A build may use a module's statements and definitions before that module's proofs have been checked, or even elaborated, so that work on other modules can start. If one of those proofs then fails, Feijoa MUST NOT accept any source that includes the module, whatever other files the build has already written.

**Every generated file:**

- It MUST exist only if the step that writes it succeeded, and it MUST be complete.
- Its content MUST depend only on the inputs that the table names, on the settings of the run and on the `feijoa` program. The same inputs MUST give the same content.
- It counts only for those exact inputs. When one of them changes, the file says nothing about the new version.
- A reader MUST refuse a file that is damaged or that has a different format version. The version MUST change whenever the format or the meaning of a file changes.
- It is not a proof. It records that a step succeeded, and whoever relies on it trusts that record, as they trust [local files](#what-may-be-trusted).

**What each file guarantees.** In this table, a module's *imports* are all the modules it imports, directly or through other modules.

| File | Made from | Guarantees | Does not guarantee |
| --- | --- | --- | --- |
| **Interface file** | A module's source and its imports' interface files | It holds what the elaborator needs to elaborate an importer: the module's statements and definitions, as the elaborator understood them. The build writes it with `feijoa elaborate --statements`, which elaborates no proof and no body of an opaque definition, so only a change to a statement or a definition changes it. Without `--statements`, a statement may leave out an argument that the elaborator can infer only from the proof or body, and then a new proof can change the file. | That the elaborator accepts the module's proofs, that any theorem in the module has a proof, or that anything in the file matches the source or is derivable. |
| **Core file** | A module's source and its imports' interface files | It holds the elaborator's complete proposal for the module, proofs included, with no holes. It agrees with the module's interface file: if that file was written first, the step that writes the core file compares the two and fails if they differ. It records a digest of the source, of that interface file and of each import's interface file, so that a check can tell whether it is out of date. It also records which build of `feijoa` made it and the bound on recursion, for an agent session, if the step was told the digest of the program, as the Bazel build does. | That the core matches the source, or that any of it is derivable. Nothing has checked it yet. |
| **Checked interface** | A module's source, its core file and its imports' checked interfaces | The matcher accepted the core for this source. The kernel derived every declaration, proofs included, *taking as given* the imports' statements and definitions. The file lists every axiom that each declaration depends on, including those that come through imports. | That the imports are derivable. That rests on the runs that wrote their checked interfaces. |
| **Check record** | The same files as the checked interface | It identifies the checked interface that the run wrote and each one that it took as given. It also repeats, from the core file, the digests of the interface files that the core was made with. | That those interfaces are the ones another run wrote or used, or that the core was made against the imports' present interface files. Whoever joins the modules has to compare them. |
| **Report of a join** | The checked interfaces and check records of a module and its imports | The files fit together: each check took as given exactly the checked interfaces that are joined, and each core file was made against the interface files that belong to its imports' core files. The report lists every declaration in the checked interfaces, with the axioms that it rests on. | That the files come from accepted runs, or which sources those runs checked. The join reads no source. If they do, a full check's guarantees follow, with [one difference](#what-the-files-prove) in what the matcher saw. |
| **Report of a full check** | The sources of a module and its imports, and optionally their core files | Acceptance: the matcher and the kernel ran on every declaration of every one of these modules, in this run. If the check read core files, each one was up to date: it was made from the present source, against the interface files that belong to the imports' core files. Invariants 1, 3 and 4 hold whatever the core files contained. Invariants 2 and 5 also rest on each core file holding what the elaborator of this version of Feijoa wrote, because the matcher does not compare a theorem's proof or an opaque body with the source. | That a statement says what its author meant ([what a reader can rely on](#what-a-reader-can-rely-on)). |
| **Extracted program** | A module that passed a full check in the same run | Running it returns the value that the definition has (invariant 8). | What the [gaps above](#where-the-present-system-falls-short) list for native programs. |

**Which results may be called checked.** Two things make a source *checked*, *accepted* or *verified*: a full check, and an accepted join of accepted runs of `feijoa check-module` on that source, one for each module. A module that only has a checked interface *passes against its imports*. Feijoa and the build MUST use words that keep the two apart, which is how invariant 5 applies to files.

**How the two relate.** If every module of a source passes against its imports, a full check of that source SHOULD accept it. If it does not, Feijoa has a defect.

**Why no full check has to follow the separate checks.** The sponsor decided on 2026-12-27 that a module's check takes its imports as given, and that no full check has to follow once this is proved correct. Each module's proofs are then checked once, by that module's own check, and not again for every module that imports it. `joinFiles_sound` [proves](#what-the-files-prove), for the checker that runs, that joined checks have a full check's guarantees for the whole source:

- the declarations of all the modules, joined, are derivable (invariant 1);
- the reported assumptions include every axiom that a declaration depends on through any import (invariant 3);
- the matcher accepted every module against the same imports that it is joined with, which the check records show, and no module has a hole or a missing import (invariants 2 and 4).

**What the separate checks trust that a full check does not.** A full check repeats all the work, so a wrong file from an earlier step cannot make it accept a wrong proof. A join does not. It relies on every checked interface and check record coming from an accepted run. The join catches a build that checked a module against the wrong version of an import. Nothing catches a build that gives a check the wrong source, or a cache with [a wrong record](#files-in-the-build-and-its-cache) of what a check made. Those stay in what is trusted.

### What a Bazel build guarantees

**Status:** describes the present build ([bazel/README.md](../../bazel/README.md)). What it says about failed and forbidden steps was [tried on a small build](../research-log/2026-12-27-bazel-guarantees.md) on 2026-12-27. No test repeats that.

Bazel builds Feijoa, runs its tests, and runs Feijoa on every `.fj` module of `lib/` and `examples/`. The build is made of *steps*: a step is one command with a list of the files that it reads. The step that makes a file is *upstream* of every step that reads it.

**A step runs only after every step upstream of it has succeeded.** If a step fails, no step that reads its files runs. The rest of the build goes on, so that one run reports every failure.

| Step | Runs after | Does not wait for |
| --- | --- | --- |
| **Compile a Lean module** | Lean accepted every module that it imports. | Tests, and the check of which axioms the proofs use. |
| **Link `feijoa`** | Lean accepted every module that the program is built from, and the proofs that the checker is sound. | The check of which axioms those proofs use. |
| **Write the interface of a `.fj` module** (`feijoa elaborate --statements`) | The interfaces of all its imports have been written. The step fails if the elaborator rejects a statement or a `def`, or cannot settle a statement without its proof, or if it takes more than 600 s of processor time. | The module's proofs, and the elaboration and checks of its imports. |
| **Elaborate a `.fj` module** (`feijoa elaborate`) | Its own interface and those of all its imports have been written. The step elaborates everything, proofs included. It fails if its result has another interface than the one written before, or if it takes more than 600 s of processor time. | The elaboration and the checks of its imports. If a proof in one of them is wrong, this module is never checked. |
| **Check a `.fj` module** (`feijoa check-module`) | The module has been elaborated, and all its imports have passed their own checks. The step runs the matcher and the kernel on this module alone. | The joins of those imports. |
| **Join the checks of a `.fj` module and its imports** (`feijoa join`) | The module and all its imports have passed their own checks. The step fails if the checks do not fit together, or if anything rests on an axiom that the module's target does not allow. Only after it does the module have a *check result*. | The joins of its imports. |
| **Compare the goal pass with the elaborator** (`check --goals`) | The module has been elaborated, and the interfaces of all its imports have been written. | The elaboration of its imports, and the check of the module. No step waits for this one, but a build of the module's target fails if it fails. |
| **Rewrite the declarations of a `.fj` module** ([`tools/FjRewrites.lean`](../../tools/FjRewrites.lean)) | The module has been elaborated, and all its imports have passed their own checks. The step writes each declaration in another way that means the same, and elaborates and checks the copy. It fails if a copy is refused that [`tests/rewrites_refused.txt`](../../tests/rewrites_refused.txt) does not list. | The check of the module. No step waits for this one, but a build of the module's target fails if it fails. For all of `lib/` it takes about 175 s of processor time, and elaborating `lib/` takes about 86 s. |
| **Extract a program** | The join of its module succeeded. | Tests. |
| **Run a test** | Everything that the test declares has been built. | Other tests. |

**`feijoa` exists only if Lean accepted the proofs that its checker is sound.** The program does not import those proofs. The build file therefore makes the link step wait for them, so a check result always comes from a program whose theorems Lean accepted. What only `scripts/verify.sh` tests in full is that the theorems rest on no forbidden axiom, and that every command that can report acceptance has its theorem. The target `//:feijoa-unproved` is the same program without the wait, for trying out a change to the checker. No other target uses it, and nothing vouches for what it accepts. `scripts/verify.sh` tests that, and that `feijoa` waits for the proofs.

**The order follows the `import` lines.** A script reads them and tells Bazel which modules each module imports. A mistake in it cannot make Feijoa accept too much. If it misses an import, the interface file is not passed to the step and `feijoa elaborate` refuses the module. If modules import each other in a circle, Bazel runs none of their steps.

**A step reads the files that it declares, with two exceptions.** Bazel runs each step in a sandbox that holds no other file of the repository, so a step that needs an undeclared file fails. But the rest of the machine stays readable, and a step that named a file there by its full path would not be caught. And on a machine that has no sandbox, Bazel runs the step without one.

**A step runs again when its command, its tools or the contents of a file that it declares have changed.** Otherwise Bazel uses the files that the step made before. That gives the right files only if the step reads nothing else, and makes the same files each time or files that serve equally well.

**What the build does not guarantee:**

- *That a file in the output folder is up to date.* When a build stops at a failed step, the files of the steps after it stay as an earlier build left them. If an import no longer elaborates, the check result that the module got before is still in `.bazel/bin`. So a reader MUST go by the outcome of the build and not by the file: a file counts only if a build of its target succeeded on the present sources. That build also fails if the goal pass disagrees with the elaborator, or if a rewritten copy of a declaration is refused, even though the module passed its check.
- *That the targets of a module's imports succeed.* The proofs of the imports have been checked. But an import's own target may allow fewer axioms, or fail in the goal pass or in the rewrites, while the module's target succeeds.
- *Anything about a target that was not asked for.* Building one module says nothing about the modules that import it.
- *That the sources stayed the same while the build ran.* Bazel looks for this only before it stores a result in the shared cache.

### Files in the build and its cache

**Status:** the shared cache exists, CI on `main` fills it, and the check before a merge reads it ([below](#what-a-passing-merge-check-rests-on)).

Bazel keeps the files that a step made, and uses them again wherever the same command would run on the same files. Through a shared cache, other machines can use them too. A file from the cache guarantees what the same file guarantees when it was made here, provided that the cache's record of the step is true (*What is checked on download*, below).

**Does every file in the cache check? No.** A stored file shows that the step that made it succeeded, and nothing more. For many steps, success says nothing about proofs in `.fj` files. A core file in the cache is only what the elaborator proposed, and the kernel may still reject it.

| File | What its existence guarantees | What it does not guarantee |
| --- | --- | --- |
| **Compiled Lean module** | Lean accepted the module, and Lean's kernel checked its proofs, given the compiled modules that it imports. | That it uses only the allowed axioms, or passes any other gate. Separate steps test those. Two machines may also produce slightly different bytes. |
| **The `feijoa` program** | It was compiled from modules that Lean accepted, and Lean also accepted [the proofs that the checker is sound](#what-a-bazel-build-guarantees). | That Lean's compiler, the C compiler and the linker translated those modules correctly. |
| **Interface file** | What the [table above](#generated-files) says: the elaborator accepted the module's statements and definitions. | That it accepts the module's proofs, or that the module passes its check. |
| **Core file** | What the table above says: the elaborator accepted the whole module. | That the module passes its check. |
| **Checked interface, check record** | What the table above says: the module passes against its imports. | That its imports pass. |
| **Check result of a `.fj` module** | The checks of the module and of everything it imports passed and fit together, and nothing in these modules rests on an axiom that the module's build target does not allow. So [they are accepted](#what-the-files-prove). | Anything about modules that it does not import. It rests on the records of the earlier steps, for the imports too. |
| **Passing test result** | The test ran on exactly these files and passed. | More than the test covers. |

The report that a test writes is not a passing result. The report of a failed test can be in the cache too, and says that the test failed.

**What is stored.** Bazel stores a step's files only if the step succeeded and made every file that it promised. It does so even if a later step fails. The cache can therefore hold an interface file of a module with a wrong proof, a core file whose check failed, and files from a commit whose build failed as a whole. No file in the cache says that a commit passed every gate. Only a run of `bazel test //...` shows this.

**What is checked on download.** The cache holds the files and, for each step, a record of which files it made. Bazel recomputes the SHA-256 digest of a file that it downloads, and if the digest is not the recorded one, it discards the file and runs the step again. It does not run the step to find out whether the record is true. The record is believed because of who was able to write it.

**Who can write.** The cache has two areas, and AWS enforces who may use them. The sponsor, who administers the account, can change both.

| Area | Written by | Read by | What a record in it is worth |
| --- | --- | --- | --- |
| `main/` | GitHub jobs that run on `main` | CI on every branch, and cloud workers | The step ran on `main` with that result, provided that GitHub, AWS and Bazel work and that the step declared every file it reads. The sandbox catches most undeclared files, not all. |
| `workers/` | Cloud workers | Cloud workers only | Nothing is guaranteed. A worker can store any result for any step, including a wrong one. |

- A check that decides a merge MUST NOT use a result that a worker wrote. On GitHub, AWS refuses it, and the runner of the autonomous workers merges only after a run on GitHub. A setting of that runner, `FEIJOA_RUNNER_HOSTED_CHECK=0`, gives the check to a cloud worker instead. That worker is only told to read `main/` alone, and nothing enforces it. This is a gap whenever the setting is used.
- Once a week, a run on `main` reads nothing from the cache and writes every result again. This replaces a wrong result for a step that has not changed since. It does not undo what was built from it.
- A file that is missing or has expired is made again. It is never a reason to fail or to skip a check.

[bazel/README.md](../../bazel/README.md#shared-cache) says how it works. The design document with the reasons is not public.

### What the files prove

A check result contains no proof. It is a list of names and axioms, written by a program that accepted the module. The argument from such a file to a claim about a source has three links:

1. **What acceptance means.** Theorems in Lean say it: if the checking function accepts, the claim holds for the source that the function was given.
2. **The program did what the function says.** This is trusted. It covers Lean's compiler and linker, and the short code around the function that reads the files and writes the result.
3. **The file came from such a run on this source.** This rests on the build and its cache, not on a theorem.

A theorem removes doubt only about the first link. The theorems named here are in `Feijoa/Audit.lean`, and `scripts/verify.sh` checks which axioms they rest on. The table says what follows from the files a reader may have, and on what grounds.

| The reader has | What follows | Proved in Lean | Tested or trusted |
| --- | --- | --- | --- |
| **A module's source, and a check result from a build that succeeded on it** | The module and its imports are accepted: every declaration of the source is there, the matcher accepted it over the modules that its module reaches, it is derivable, and the list includes every axiom that it rests on. | `joinFiles_sound`, whatever the core files held. | Trusted: links 2 and 3 for the check of every one of these modules, that no two of the checked interfaces involved are different files with the same SHA-256 digest, and `fj-join`, the small program that compares the axioms with the allowed ones. |
| **The sources and core files of a module and its imports, and no check result** | Nothing yet. But running `feijoa check --core` on them decides, and who made the files does not matter for soundness. | `checkFilesFromCore_sound`, whatever the core files held. | Trusted: link 2. |
| **A core file that this check accepted** | It is up to date: it records the digest of the present source, and of each interface file that belongs to an import's core file. | The last part of `checkFilesFromCore_sound`, about the digests. | Trusted: link 2, and that files with the same SHA-256 digest are the same. |
| **Core files that are up to date and hold what elaborating from source gives** | If a check from source accepts, this check gives the same report (invariant 5). | `checkFilesFromCore_agrees`. | Tested: that core files do hold this, on a small example at every merge check, and [over the whole library](../research-log/2026-12-27-object-file-commands.md) once, by hand. |
| **The core files and interface files that an agent session reads** | Whatever they hold, a source that the session accepts has the guarantees that the theorems give for a fresh check. If `feijoa elaborate` wrote them, the session also accepts whatever a fresh check accepts. | `handleMessage_checkedOk_sound` for the first. For the second, `ObjectsWritten.faithful` and `checkDepsPrefix_faithful` for the imports, and `analyzeDocument_checkedOk_complete_cold` for a first check. | Trusted: that files with the same SHA-256 digest are the same, and that a file which names this program holds what the program wrote. The session compares the digests of the sources and of the interface files, and the program's digest in the file with the one that its caller gives. It leaves out a file that does not fit. |
| **An interface file or a core file alone** | A core file: that the elaborator accepted the module. An interface file: that it accepted the statements and definitions. Neither says anything about truth. | Nothing. | Tested: a damaged file is refused, and the same inputs give the same bytes. |
| **An extracted program** | Its result is the value of the definition, up to the intermediate program ([gaps](#where-the-present-system-falls-short)). | `extractSurfaceFromFiles_sound`. | Tested: some native programs give the expected output. |
| **A checked interface that `feijoa check-module` wrote** | The module passes against the checked interfaces that the run read. Nothing about whether its imports are derivable, so the module is not *checked*. | `checkModule_sound`. | Trusted: links 2 and 3. |
| **A report of `feijoa join` on files that accepted runs of `feijoa check-module` wrote, and the sources and core files that those runs read** | What an accepted full check of the module and its imports establishes, with one difference: the matcher saw only the facts about the modules that each module reaches. The report lists every declaration, with exactly the axioms recorded for it. | `joinFiles_sound`. | Trusted: links 2 and 3 for every run, not only for the last one, and that no two of the checked interfaces that these runs read or wrote are different files with the same SHA-256 digest. Tested: the report equals that of the full check, on a small example at every merge check, and [on every library module](../research-log/2026-12-28-join.md) once, by hand. |

**What is proved about separate checks.** Each module's own check takes the module's imports as given. `joinFiles_sound` shows that such checks, once joined, have the guarantees of a full check, with the one difference that the table names. It assumes that every check record given to the join came from an accepted run on the sources and core files in question, and the condition on digests in the table. It then says of the module and its imports, taken together, what `checkFilesFromCore_sound` says of a full check, with that difference. In outline:

1. An accepted run of `feijoa check-module` is one step of the kind that the next theorems are about (`checkModule_sound`). The files that it wrote read back as what it found (`decodeChecked_encodeChecked`).
2. The join compares digests. Files with the same digest are the same file, so each check read exactly the interfaces that the other checks wrote, and it read one for every module that its own module reaches.
3. A view made from those interfaces agrees with the library that the modules join into (`SeparateChecks.sound` for the kernel and `SeparateMatches.joins` for the matcher).
4. That library therefore has these guarantees. `SigWf.linkAll` shows it for the rules, `Joins.report_sound` and `Joins.report_syms_sound` for the kernel, the axioms and the names, and `MatchJoins.sound` for the matcher.

The theorem speaks about runs, because the files alone cannot show that a run took place. A full check depends on one run of one program. A join depends on a run for every module, and on whoever kept the files in between.

**What stays trusted even then:** link 2, that Bazel ran each step on the files that it declares, that the records in the cache are true, that different files have different digests, and that nobody changed a source while the build read it. No theorem about Feijoa's checking functions covers these. The weekly builds without a cache would show a wrong record.

### What a passing merge check rests on

**For now, merges do not wait for `verify.yml`.** GitHub can't start its jobs, so [a temporary rule](../testing.md#merging-while-github-cant-run-checks) lets a run on an agent's machine take its place: of the same gates, or of the documentation check alone if only Markdown changed that no other gate reads. In that run, only a setting keeps out what a worker wrote to the cache. What follows describes `verify.yml`, which decides merges again once that rule ends.

`verify.yml` decides merges. It runs `scripts/verify.sh` on the exact commit, which holds [every gate](../organization.md#verification-gates-scriptsverifysh): `bazel test //...`, and one that compares a list with `main`. Bazel does not repeat a step, such as compiling a module or running a test, if the shared cache holds its result for the same command, input files and tools, the Lean toolchain included. So a pass means that every gate accepted this commit, on steps that succeeded either in that run or in an earlier GitHub run on `main`.

- The library gate still runs a full check of all of `lib/` in one run, on the core files, whenever one of them has changed. So for the library, a wrong checked interface in the cache cannot by itself make a wrong proof pass. The [guarantee of a check result](#files-in-the-build-and-its-cache) does not depend on this.
- Nothing checks a cached result again when it is read. The merge check trusts it because only GitHub's runs on `main` can write what the check reads. `verify.yml` MUST NOT read what a cloud worker wrote.
- A pass of the tests in gate `[6/7]` is reused too. It says that they passed with this `feijoa` and these files. They also use the machine's own Python and shell tools, which Bazel does not track, so a change in those tools shows only in the weekly run.
- The toolchain check, the warnings check, the axiom policy, the source scan, the environment audit, the test that `feijoa` waits for its proofs, the document checks and the syntax check run again in every merge check. Their passes are never in the shared cache. The axiom policy reads the messages that Lean printed when it compiled `Feijoa/Audit.lean`, and that compile step is reused like any other.
- That a file is in the cache does not show that any commit passed the merge check. Only a run of the gates shows that.
- `verify-cold.yml` MUST repeat the gates every week without any cache. That is how a wrong result, or a step that reads a file it does not declare, would come to light.

## What may be trusted

Every guarantee rests on some things that Feijoa does not check: the proof assistant that verifies and compiles Feijoa, the machine, the local files, the cached results that a check uses and those who can write them, the small program that reads those files and reports the verdict, and the definitions themselves. Those definitions are the rules, which should follow the published theory, the grammar, and what it means for core to match a source. Trusting a further axiom of the proof assistant would lengthen this list, and that takes a design proposal ([ADR-05](../decisions.md#adr-05-lean-axiom-policy)). Shortening the list is worth doing where the value to the product justifies the work.

## Out of scope

- **Defence against forged files.** Feijoa trusts local files. A defect matters when honest input, corruption or a bug can cause it ([ADR-23](../decisions.md#adr-23-local-files-are-trusted-security-is-a-non-goal)).
- **Text-editor features** ([ADR-26](../decisions/adr-26-no-editor-features.md)).
- **The core language as a target.** Nobody has to be able to write files in the core language, and no other language or tool needs to target it. Its form does not have to stay stable. The sponsor decided this on 2026-12-26, because nothing outside the project depends on either of Feijoa's languages yet, and an outside user would be a reason to look at it again. Feijoa still has to print core for a reader (invariant 2), but it does not have to read the printed form back.
- **Running every checked definition.** Some cubical computations have no executable form, and the extractor refuses them.

Feijoa also has two limits today that the vision leaves [open](../vision.md#open-questions), so they are not exclusions. Authors choose from a fixed list of built-in types and cannot define their own inductive types. Extracted programs are pure functions on observable data, and nothing is proved about how long they take to run.

The vision asks for fast checking. This specification does not say how fast checking or programs must be, because that is a [quality goal](quality-goals.md).

## Using this for a decision

Answer these questions before reading code:

1. Which part of the vision does the change serve? If none, what is the reason for making it?
2. Which component's promise does it change? If it changes none, the change is internal, and any simpler implementation that keeps the promises is better.
3. Can it live in the elaborator or a library instead of in a gate?
4. Which invariants could it break, and what would show that it does not break them?
5. What could be deleted if the change were made, or if the feature it supports were dropped?

A part of Feijoa that serves no promise here is either a candidate for deletion or a sign that this document is missing something. Say which it is.

## Open questions

The vision has [open questions](../vision.md#open-questions) of its own about what Feijoa should become. The questions here are about parts it already has, where the vision does not settle whether they are needed. Until a question is answered, leave the present behaviour as it is: neither extend it nor delete it. A design proposal and its reviews answer a question, or a part of one, [as the review guidelines say](../statement-review-guidelines.md#design-decisions). Its pull request writes the answer here.

1. **Which built-in types are essential?** The library is built on functions, pairs, sums, numbers, paths, universes, truncations and quotients. The circle is used only for its own fundamental group, and pushouts appear only in examples and tests. Are they wanted for later mathematics, or to show what the theory can do? Answered for suspensions on 2026-12-30: they are not built in, and are defined from pushouts ([ADR-32](../decisions/adr-32-suspensions-from-pushouts.md)).
2. **Are two notions of equality needed?** Paths are the primary one. There is also a second identity type, whose eliminator computes strictly, and one small part of the library uses it.
3. **How far should the matcher go to catch wrong inferences?** Today only typing constrains a term that the author left out, and where typing leaves a choice open, the matcher accepts any choice ([#225](https://github.com/d2b4/feijoa/issues/225)). Invariant 2 makes this an aim, not a guarantee. Requiring more would catch more elaborator mistakes but make the matcher larger.
4. **Is a standalone native program the product, or is running inside Feijoa enough?** Version 1 set out to produce native programs. A program run inside Feijoa asks its user to trust less. A native program can be shipped and used without Feijoa.
5. **How much of a checked module should be stored for the next run?** The sponsor removed the disk cache on 2026-12-26 ([ADR-27](../decisions/adr-27-no-core-text-format-no-disk-cache.md)). [Object files](object-files.md), which are being built, are the way to reuse work between runs.
6. **How much must Feijoa prove about not rejecting valid input?** Soundness needs no such proof. Agents need rejections they can act on, but tests might serve them as well as proofs do. Answered in part on 2026-12-31: tests do not serve as well as proofs. A theorem is preferred, and it names the class of input that is always accepted. A theorem that is missing gets an issue, and a test is for what no theorem fits ([ADR-40](../decisions/adr-40-prefer-proofs.md)). Still open is how much of the valid input such theorems must cover. The [coverage map](proof-coverage.md) records, part by part, what is proved and what is missing.

## Related documents

The [vision](../vision.md) says what Feijoa is for and why. The [rule sheet](rule-sheet.md) states the rules exactly. [Correctness](correctness.md) and [extraction](extraction.md) state the theorems behind the invariants. The [system architecture](README.md) leads to the design of each component.

**When to change this document:** change it when the vision, a promise, an invariant or a boundary changes. A [design proposal](../statement-review-guidelines.md#design-decisions) decides a change to the vision and whether an invariant may be relaxed. Any other sentence here that would promise less goes through [the test for a weakening](../statement-review-guidelines.md#theorems-about-feijoa-itself), which a separate agent applies. What it decided is [reported at the merge](../../AGENTS.md#changed-statements), in public and to the sponsor, and anybody can object with reasons. A new feature, or a refactor that keeps the promises, leaves it alone. It gives no sizes, and it names theorems, modules and build targets only under [Generated files](#generated-files), where a reader needs to know which theorem stands behind which file. Whoever renames one of those updates this document.
