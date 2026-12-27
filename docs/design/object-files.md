# Object Files: a Stored Form of an Elaborated Module

Status: **proposal for the owner** (2026-12-27). Nothing here is built. The measurements come from a throwaway prototype, recorded with its code in the [research log](../research-log/2026-12-27-object-files.md).

## The proposal

Feijoa should write the core that its elaborator produces to a file for each module. When another module imports that one, Feijoa should read the file and **check it again**, instead of elaborating the source again.

Elaboration takes 46 to 50 of the 54 to 58 seconds that a check of the whole library takes. The [matcher](../terminology.md#translation-validation-with-a-verified-validator), the resolver and the kernel, which are the parts that make a result trustworthy, take the other 8. With stored core, checking the library took about 7.5 s in the prototype instead of 61.6 s, and every declaration still went through all three.

This keeps Feijoa's present guarantee, because no check is skipped. A further step would skip checking the imports. That needs a change to the [specification](specification.md), so it is described [below](#later-skipping-the-check-of-imports) and not recommended now.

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

All three provers trust a loaded file and offer a separate way to check it. Feijoa can do better cheaply, because elaboration is most of its cost and was never trusted.

## The two files

Each module `M` gets two files. They are separate because importers need them for different purposes, and because a build system can then tell when an edit stops mattering.

| File | Holds | Read by |
| --- | --- | --- |
| **Interface file**, `M.fji` | For each declaration: its elaborated type, the kinds of its arguments, its universe parameters, its record fields, whether it is an instance, and the body if it is a `def` | The elaborator, when it elaborates an importer |
| **Core file**, `M.fjo` | The module in core, proofs and source positions included | The matcher, the resolver and the kernel |

The interface file never holds the proof of a `theorem`. The elaborator cannot unfold a theorem, so no importer needs its proof. In the prototype, editing a comment or a proof in `Foundations.Logic` changed its core file but not a byte of its interface file.

Both begin with a format version, the identity of the `feijoa` program that wrote them, the module's name, digests of the inputs, a length and a checksum.

**What stays out.** No file records that a module was checked. Declaration numbers, the symbol table and the list of assumptions are also left out: each check computes them again, so no stored copy can disagree with them. Names stay, because the matcher compares them with the source. Proofs stay in the core file, because the kernel checks them again.

For the 85 library modules the interface files take 2.9 MB and the core files 5.2 MB.

## Trust

**What loading assumes.** For soundness, nothing about the contents. The matcher compares the stored core with the source, and the kernel checks it, just as they do with core that was elaborated a moment ago. The theorem already exists: [`checkV2ValidatedModules_sound`](../../Feijoa/Frontend/V2/Lower/Sound.lean) holds for *any* proposed core. It takes the core as a value in memory, so reading the bytes correctly into that value is trusted, as reading source files is.

**What still depends on the file being right.** The matcher does not fix every term that the author left out ([#154](https://github.com/d2b4/feijoa/issues/154), [#225](https://github.com/d2b4/feijoa/issues/225)). A stored core with a different choice there would be a valid proof of a slightly different elaboration. So agreement with a fresh check, invariant 5, rests on the file being what the elaborator wrote for these inputs. The digests and the checksum establish that for honest files. Forged files are out of scope ([ADR-23](../decisions.md#adr-23-local-files-are-trusted-security-is-a-non-goal)).

That invariant was the reason to stop reading stored core on 2026-12-04 ([ADR-16](../decisions.md#adr-16-v3-revalidated-checked-module-cache-and-incremental-lsp-architecture)). ADR-23, of the same day, put forged files out of scope and says that the lost speed can be restored if wanted. This proposal does so.

**Theorems.**

1. *Soundness:* whatever the files hold, an accepted run has the guarantee of a plain check. This exists.
2. *Agreement:* if each file holds what the elaborator produces for its inputs, the report equals that of a plain check. This is to be proved. Until then, comparing the two over the whole library tests it.

**Rejections.** If a run that used object files rejects, Feijoa discards it and runs again from source. No error that a user sees then depends on an object file.

**Checking everything from source.** `feijoa check` without an object-file option reads none, as today. That stays the default, and `scripts/verify.sh` and the library gate keep using it. A run that used stored core says for which modules.

## Stale and damaged files

A file is used only if all its recorded inputs match: the format version, the `feijoa` program, the limits that affect elaboration, the module's name and source, and the interface files of everything it imports. These are all that the elaborator reads. Digests are SHA-256.

A core file does not depend on its imports' proofs. After a proof is edited, that module is elaborated again and its importers are only rechecked.

A damaged file is ignored and the module elaborated again. The checksum has to be verified *before* the contents are used. Of 60 copies of a file with one bit flipped, 9 crashed the prototype, 5 were rejected and 46 were accepted. Verifying 7 MB takes 0.15 to 0.26 s.

## One bug to fix first

What a module elaborates to must depend only on its source and its imports. That is nearly true today: 83 of 85 library modules elaborate the same with only their imports loaded. The other two, `Hierarchy.OrderedRing` and `Hierarchy.OrderedSquares`, do not. When the elaborator translates a `let`, `lookupGlobalForLet` ([Elab.lean](../../Feijoa/Frontend/V2/Elab.lean)) looks for an unqualified name in every loaded module, imported or not. An unrelated `Foundations.Identity.transport` therefore changes how these two are translated. Both translations are accepted, so nothing unsound follows.

The remedy is to elaborate each module with only its imports' interfaces, in an order that the module itself fixes. A module that is not imported then cannot influence it. Plain `feijoa check` has to do the same, or the two routes would disagree.

## Bazel

The [Bazel build](../../bazel/README.md) (PR [#456](https://github.com/d2b4/feijoa/pull/456), now merged) has a target for each `.fj` module, but each target checks all its imports from source. Its README lists reuse of a checked import as missing. Object files supply that.

**What Bazel takes over.** It stores the files, decides which are stale, runs modules in parallel, and shares results between worktrees through its disk cache. Two conditions have to hold, and the prototype suggests both do:

- *The same inputs give the same bytes.* All 170 files were identical in a second run from another directory. This was on one machine; two machines were not compared.
- *Every input is declared.* Elaborating `M` read `M.fj` and its imports' interface files, whose paths it was given, and nothing else. It ran as an ordinary process, not in Bazel's sandbox.

**The two build steps.** *Elaborate* turns `M.fj` and the interface files of its imports into `M.fji` and `M.fjo`. *Check* turns the sources and core files of `M` and its imports into today's report. When a proof is edited, `M.fji` keeps its bytes, so Bazel elaborates no importer again. The Lean rules of the same build already work this way with the public part of a compiled Lean module.

Run as separate processes, four at a time, elaborating the 85 library modules took 43 to 46 s of work and checking each with its imports 95 to 105 s, together 54 to 58 s on the clock. Checking each from source adds up to 662 s of work in the profile.

**What Feijoa must still do.**

- Offer both steps as commands that take explicit paths, so that Bazel can declare them:

  ```sh
  feijoa elaborate M.fj --interface A.fji --interface B.fji --write-interface M.fji --write-core M.fjo
  feijoa check --root lib --core A.fjo --core B.fjo --core M.fjo M.fj
  ```

- Run every check again on stored core. Bazel shows that a file came from its declared inputs. It does not show that the contents are a proof.
- Manage files itself for people who don't use Bazel, and for `feijoa lsp`, which agents run outside it. `feijoa check --objects DIR` would keep files in `DIR` under a digest of their inputs, as the owner preferred for the earlier cache. A new file is written under a temporary name and then renamed. Deleting the directory is always safe. Bazel targets must not use this directory, because Bazel would not know about it.

**What should change in the Bazel build.** Nothing now. When the two commands exist, `fj_module` in [feijoa.bzl](../../bazel/feijoa.bzl) gains the elaborate step, `FjInfo` carries the two files, and the check step and `feijoa_binary` pass the core files along. The import graph, the rule about allowed axioms and `fj-check` stay as they are.

Bazel can also share its cache between machines. ADR-16 and ADR-23 both make that a separate decision for the owner. Checking stored core again keeps an accepted result sound even then.

## The agent server and extraction

**Agent server.** `feijoa lsp` already keeps checked imports in memory, but only while the whole list of imports is unchanged: an edit to one import checks all of them again. It can use object files at that point, and on a cold start. Its soundness theorem does not depend on the elaborator. Its theorems about agreeing with a batch check need theorem 2.

**Extraction.** `feijoa extract` runs the same check first, so it can take core from the same files and nothing after the check changes. Its end-to-end theorem is stated for a run from source and would need theorem 2. It can stay from source at first.

## The bytes

Two formats would work:

- **Lean's own memory image**, the format behind `.olean`. The prototype uses it: about 100 lines, no parser, and the library maps in 6 to 17 ms. Only the same `feijoa` program can read a file, which the recorded identity ensures. Reading it needs Lean's `unsafe` keyword in one IO file, which gate `[5/7]` bans in mainline code.
- **A format of our own**, with a total reader. It needs no exception, a damaged file cannot crash it, and reading back what was written could be proved. It is more code and slower to read, by how much was not measured.

I recommend the first, with an exception for that one file. The files are temporary, so changing the format later costs nothing but a rebuild.

## Simpler steps

- **Speed up the slowest proofs.** Thirty of the 1,801 declarations take two thirds of the time, and those that use `linarith` take 34 s. This would help a first check too, which object files don't. Samples of the slowest module showed no single cause, so it is a series of fixes and not a replacement.
- **Look up names faster.** The resolver searches a linear list of all earlier names, and takes over 4 of the 7.5 s that remain with object files. An index should remove most of that, and is worth doing next.

## Later: skipping the check of imports

Lean, Rocq and Agda do not check an import again. The most that this could still save on the library is the 7.5 s, less what the faster lookup saves. It needs three things:

- **A change to invariant 5**, which says that Feijoa "MUST NOT call a result checked if it was obtained by skipping the check". This is the specification's [open question 5](specification.md#open-questions).
- **A theorem about linking.** The kernel numbers declarations by their position in the whole load, so a module checked alone has other numbers than the same module in a larger one. Today's theorems cover adding declarations at the end, not renumbering.
- **A weaker claim.** The result would say "checked, if the earlier runs on these files succeeded", as in con-leche's modular theorem. Under Bazel that condition is natural, because Bazel runs each import's check first.

I would look at this again when rechecking imports is still the slowest part after the faster lookup.

## Order of work

1. Elaborate each module with only its imports, which also fixes the `transport` bug.
2. Write and read the two files, with the header, the checksum and the `elaborate` command.
3. Add `--core` and `--objects` to `feijoa check`, and compare against a plain check over the whole library.
4. Add the elaborate step to the Bazel rules.
5. Prove agreement, then use the files in the agent server and in extraction.

## Decisions for the owner

1. **Build the first step?** Recommended: yes.
2. **Allow `unsafe` in one IO file** to read Lean's memory image? Recommended: yes. Otherwise Feijoa needs its own format.
3. **Leave skipping the check of imports for later?** Recommended: yes.
