# Feijoa's Abstract Specification

**Status:** draft. The goals below come from the [vision](../vision.md), which the owner approved on 2026-12-26. On the same day the owner agreed to invariants 6, 9 and 10, and decided how strong invariants 2, 7 and 11 are. The owner has not yet confirmed the rest, which summarizes commitments recorded elsewhere in this repository. Where the intent is unclear, this document asks a [question](#open-questions) and states no requirement.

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

Every change has to respect these. If a change seems to need one of them relaxed, that is a question for the owner.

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
- **Expansion is hygienic (7).** Feijoa refuses a few files because a bound variable reuses a name, where it could have chosen a fresh name itself. This meets the MUST, because no meaning changes, but falls short of the SHOULD ([ADR-17](../decisions.md#adr-17-name-based-validation-with-explicit-binder-hygiene)).
- **Programs agree with definitions (8).** The proof reaches as far as an intermediate program, which Feijoa can run itself. Anyone who runs a standalone native program must also trust the printer, the compiler and the operating system ([extraction](extraction.md)).
- **Informative errors (11).** Some kernel errors about generated terms do not say which part of the term failed.

## Generated files

**Status:** draft for the owner (2026-12-27). `feijoa elaborate` writes interface files and core files, `feijoa check` prints the report, which a build can save, and `feijoa extract` writes the program. Checked interfaces and check records belong to the [design for object files](object-files.md) and do not exist yet. The disk cache is left out, because the owner decided on 2026-12-26 to remove it.

A build runs Feijoa in steps, and each step writes files that later steps read. This section says what a reader may conclude from the fact that a file exists. It covers the files that Feijoa writes, and then [everything that the build makes and shares](#files-in-the-build-and-its-cache). A change to what a file guarantees MUST change this section in the same pull request.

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
| **Interface file** | A module's source and its imports' interface files | It holds what the elaborator needs to elaborate an importer: the module's statements and definitions, as the elaborator understood them. It changes only when one of these changes. A new proof of a theorem, or a new body of an opaque definition, therefore does not change it, unless the statement leaves out an argument that the elaborator can infer only from the proof or body. | That any theorem in the module has a proof, or that anything in the file matches the source or is derivable. |
| **Core file** | A module's source and its imports' interface files | It holds the elaborator's complete proposal for the module, proofs included, with no holes. It agrees with the module's interface file. It records a digest of the source, of that interface file and of each import's interface file, so that a check can tell whether it is out of date. | That the core matches the source, or that any of it is derivable. Nothing has checked it yet. |
| **Checked interface** | A module's source, its core file and its imports' checked interfaces | The matcher accepted the core for this source. The kernel derived every declaration, proofs included, *taking as given* the imports' statements and definitions. The file lists every axiom that each declaration depends on, including those that come through imports. | That the imports are derivable. That rests on the runs that wrote their checked interfaces. |
| **Check record** | The same files as the checked interface | It identifies the checked interface that the run wrote and each one that it took as given. | That those interfaces are the ones another run wrote or used. Whoever joins the modules has to compare them. |
| **Report of a full check** | The sources of a module and its imports, and optionally their core files | Acceptance: the matcher and the kernel ran on every declaration of every one of these modules, in this run. If the check read core files, each one was up to date: it was made from the present source, against the interface files that belong to the imports' core files. Invariants 1, 3 and 4 hold whatever the core files contained. Invariants 2 and 5 also rest on each core file holding what the elaborator of this version of Feijoa wrote, because the matcher does not compare a theorem's proof or an opaque body with the source. | That a statement says what its author meant ([what a reader can rely on](#what-a-reader-can-rely-on)). |
| **Extracted program** | A module that passed a full check in the same run | Running it returns the value that the definition has (invariant 8). | What the [gaps above](#where-the-present-system-falls-short) list for native programs. |

**Which results may be called checked.** Only a full check makes a source *checked*, *accepted* or *verified*. A module that has a checked interface *passes against its imports*. Feijoa and the build MUST use words that keep the two apart, which is how invariant 5 applies to files.

**How the two relate.** If every module of a source passes against its imports, a full check of that source SHOULD accept it. If it does not, Feijoa has a defect.

**When the full check can stop.** The owner decided on 2026-12-27 that a module's check takes its imports as given, and that no full check has to follow once this is proved correct. Each module's proofs are then checked once, by that module's own check, and not again for every module that imports it. The proof has to show that if every module of a source passes against its imports, a full check's guarantees hold for the whole source:

- the declarations of all the modules, joined, are derivable (invariant 1);
- the reported assumptions include every axiom that a declaration depends on through any import (invariant 3);
- the matcher accepted every module against the same imports that it is joined with, which the check records show, and no module has a hole or a missing import (invariants 2 and 4).

Until that is proved for the checker that runs, a full check MUST still run, and only it makes a source *checked*. This section MUST then change to say that a source whose modules all pass is checked, which is how invariant 5 will hold. Comparing the check records catches a build that checked a module against the wrong version of an import. Nothing catches a build that gives a step the wrong source, or a cache with [a wrong record](#files-in-the-build-and-its-cache) of what a step made. Those stay in what is trusted.

### Files in the build and its cache

**Status:** the shared cache exists, CI on `main` fills it, and the check before a merge reads it ([below](#what-a-passing-merge-check-rests-on)).

The build also compiles Feijoa itself and runs its tests. It is made of *steps*: a step is one command with the exact files that it reads. Bazel keeps the files that a step made, and uses them again wherever the same command would run on the same files. Through a shared cache, other machines can use them too.

**Does every file in the cache check? No.** A stored file shows that the step that made it succeeded, and nothing more. For many steps, success says nothing about proofs in `.fj` files. A core file in the cache is only what the elaborator proposed, and the kernel may still reject it.

| File | What its existence guarantees | What it does not guarantee |
| --- | --- | --- |
| **Compiled Lean module** | Lean accepted the module, and Lean's kernel checked its proofs, given the compiled modules that it imports. | That it uses only the allowed axioms, or passes any other gate. Separate steps test those. Two machines may also produce slightly different bytes. |
| **The `feijoa` program** | It was compiled from modules that Lean accepted, among them the proofs that the checker is sound. | That Lean's compiler, the C compiler and the linker translated those modules correctly. |
| **Interface file, core file** | What the [table above](#generated-files) says: the elaborator succeeded. | That the module passes its check. |
| **Checked interface, check record** (planned) | What the table above says: the module passes against its imports. | That its imports pass. |
| **Check result of a `.fj` module** | A full check accepted the module and everything it imports, and they rest on no axiom except those that the module's build target allows. | Anything about modules that it does not import. The check reads core files that earlier steps made, so the table above says what also rests on those steps (*report of a full check*). |
| **Passing test result** | The test ran on exactly these files and passed. | More than the test covers. |

The report that a test writes is not a passing result. The report of a failed test can be in the cache too, and says that the test failed.

**What is stored.** Bazel stores a step's files only if the step succeeded and made every file that it promised. It does so even if a later step fails. The cache can therefore hold a core file whose check failed, and files from a commit whose build failed as a whole. No file in the cache says that a commit passed every check. Only a run of `bazel test //...` shows this.

**What is checked on download.** The cache holds the files and, for each step, a record of which files it made. Bazel recomputes the SHA-256 digest of a file that it downloads, and if the digest is not the recorded one, it discards the file and runs the step again. It does not run the step to find out whether the record is true. The record is believed because of who was able to write it.

**Who can write.** The cache has two areas, and AWS enforces who may use them. The owner, who administers the account, can change both.

| Area | Written by | Read by | What a record in it is worth |
| --- | --- | --- | --- |
| `main/` | GitHub jobs that run on `main` | CI on every branch, and cloud workers | The step ran on `main` with that result, provided that GitHub, AWS and Bazel work and that the step declared every file it reads. The sandbox catches most undeclared files, not all. |
| `workers/` | Cloud workers | Cloud workers only | Nothing is guaranteed. A worker can store any result for any step, including a wrong one. |

- A check that decides a merge MUST NOT use a result that a worker wrote. On GitHub, AWS refuses it, and the runner of the autonomous workers merges only after a run on GitHub. A setting of that runner, `FEIJOA_RUNNER_HOSTED_CHECK=0`, gives the check to a cloud worker instead. That worker is only told to read `main/` alone, and nothing enforces it. This is a gap whenever the setting is used.
- Once a week, a run on `main` reads nothing from the cache and writes every result again. This replaces a wrong result for a step that has not changed since. It does not undo what was built from it.
- A file that is missing or has expired is made again. It is never a reason to fail or to skip a check.

The [design of the cache](https://github.com/d2b4/danblick/blob/main/y2026/m12/d12/feijoa_workers/docs/feijoa-bazel-s3-cache-design.md) gives the reasons and the details.

### What a passing merge check rests on

`verify.yml` decides merges. It runs `bazel test //...` on the exact commit, which holds [every gate](../organization.md#verification-gates-scriptsverifysh). Bazel does not repeat a step, such as compiling a module or running a test, if the shared cache holds its result for the same command, input files and tools, the Lean toolchain included. So a pass means that every gate accepted this commit, on steps that succeeded either in that run or in an earlier GitHub run on `main`.

- Nothing checks a cached result again when it is read. The merge check trusts it because only GitHub's runs on `main` can write what the check reads. `verify.yml` MUST NOT read what a cloud worker wrote.
- A pass of the tests in gate `[6/7]` is reused too. It says that they passed with this `feijoa` and these files. They also use the machine's own Python and shell tools, which Bazel does not track, so a change in those tools shows only in the weekly run.
- The toolchain check, the warnings check, the axiom policy, the source scan, the environment audit, the document checks and the syntax check run again in every merge check. Their passes are never in the shared cache.
- That a file is in the cache does not show that any commit passed the merge check. Only a run of the gates shows that.
- The weekly run of `bazel.yml` MUST repeat the gates, and every step before them, without reading any cache. It writes its results to the cache, but its connection to the cache refuses every read. That is how a wrong result, or a step that reads a file it does not declare, would come to light.

## What may be trusted

Every guarantee rests on some things that Feijoa does not check: the proof assistant that verifies and compiles Feijoa, the machine, the local files, the cached results that a check uses and those who can write them, the small program that reads those files and reports the verdict, and the definitions themselves. Those definitions are the rules, which should follow the published theory, the grammar, and what it means for core to match a source. Trusting a further axiom of the proof assistant would lengthen this list, and that is the owner's decision ([ADR-05](../decisions.md#adr-05-lean-axiom-policy)). Shortening the list is worth doing where the value to the product justifies the work.

## Out of scope

- **Defence against forged files.** Feijoa trusts local files. A defect matters when honest input, corruption or a bug can cause it ([ADR-23](../decisions.md#adr-23-local-files-are-trusted-security-is-a-non-goal)).
- **Text-editor features** ([ADR-26](../decisions/adr-26-no-editor-features.md)).
- **The core language as a target.** Nobody has to be able to write files in the core language, and no other language or tool needs to target it. Its form does not have to stay stable. The owner decided this on 2026-12-26, because nothing outside the project depends on either of Feijoa's languages yet, and an outside user would be a reason to look at it again. Feijoa still has to print core for a reader (invariant 2), but it does not have to read the printed form back.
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

The vision has [open questions](../vision.md#open-questions) of its own about what Feijoa should become. The questions here are about parts it already has, where the vision does not settle whether they are needed. Until the owner answers, leave the present behaviour as it is: neither extend it nor delete it.

1. **Which built-in types are essential?** The library is built on functions, pairs, sums, numbers, paths, universes, truncations and quotients. The circle, suspensions and pushouts appear only in examples and tests. Are they wanted for later mathematics, or to show what the theory can do?
2. **Are two notions of equality needed?** Paths are the primary one. There is also a second identity type, whose eliminator computes strictly, and one small part of the library uses it.
3. **How far should the matcher go to catch wrong inferences?** Today only typing constrains a term that the author left out, and where typing leaves a choice open, the matcher accepts any choice ([#225](https://github.com/d2b4/feijoa/issues/225)). Invariant 2 makes this an aim, not a guarantee. Requiring more would catch more elaborator mistakes but make the matcher larger.
4. **Is a standalone native program the product, or is running inside Feijoa enough?** Version 1 set out to produce native programs. A program run inside Feijoa asks its user to trust less. A native program can be shipped and used without Feijoa.
5. **How much of a checked module should be stored for the next run?** The owner removed the disk cache on 2026-12-26 ([ADR-27](../decisions/adr-27-no-core-text-format-no-disk-cache.md)). [Object files](object-files.md), which are being built, are the way to reuse work between runs.
6. **How much must Feijoa prove about not rejecting valid input?** Soundness needs no such proof. Agents need rejections they can act on, but tests might serve them as well as proofs do.

## Related documents

The [vision](../vision.md) says what Feijoa is for and why. The [rule sheet](rule-sheet.md) states the rules exactly. [Correctness](correctness.md) and [extraction](extraction.md) state the theorems behind the invariants. The [system architecture](README.md) leads to the design of each component.

**When to change this document:** change it when the vision, a promise, an invariant or a boundary changes. The owner decides a change to the vision and whether an invariant may be relaxed. Any other sentence here that would promise less goes through [the test for a weakening](../statement-review-guidelines.md#theorems-about-feijoa-itself), which a separate agent applies, and the owner is told what it decided and can reverse it. A new feature, or a refactor that keeps the promises, leaves it alone. It names no modules, sizes or theorems, so that it stays true while the code changes.
