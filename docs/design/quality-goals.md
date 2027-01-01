# Quality Goals and How Each Is Kept

Feijoa's correctness goals are proved or gated almost everywhere. Its speed goals are not: checking speed is guarded only where a past incident added a test, and the speed of extracted programs only where a defect was found. This document lists the qualities the project tries to guarantee, what enforces each one, and where the enforcement stops. The [abstract specification](specification.md) says what must hold. This document says how well it is kept, and adds the goals about speed and engineering that the specification leaves out.

The verdicts come from the audit of 2026-12-25 at `e1bfae0`. Its measurements, commands and limits are in the [audit entry](../research-log/2026-12-25-quality-audit.md). Theorem statements, live counts and test lists stay in the documents linked from each section.

## How to read the status

| Status | Meaning | What happens on a regression |
| --- | --- | --- |
| **Proved** | A Lean theorem pinned in `Feijoa/Audit.lean` states it | The build or gate `[4/7]` fails |
| **Gated** | A test or script that a gate runs checks it on chosen cases | The gate fails, if a chosen case is affected |
| **Measured** | Someone has recorded numbers, but no gate reads them | Nothing |
| **Stated** | A document says it, with no check | Nothing |

## Summary

| Goal | Status | Kept consistently? | Main gap |
| --- | --- | --- | --- |
| [Sound acceptance](#sound-acceptance) | Proved | Yes | The Lean toolchain, the lexer's definition and `IO` are trusted |
| [Consistent logic](#consistent-logic) | Proved | Yes | Covers assumption-free signatures only |
| [Faithful statements](#faithful-statements) | Partly proved | Mostly | The validator does not pin down every inferred term |
| [Visible assumptions](#visible-assumptions) | Proved to omit none | Yes | That none is listed needlessly is only tested |
| [Correct extracted programs](#correct-extracted-programs) | Proved to `CoreIR`, then gated | Mostly | The printer, the Lean compiler and the OS are trusted |
| [One verdict on every route](#one-verdict-on-every-route) | Proved for the server core, gated for the tools | Yes | File loading in `IO` is only tested |
| [Accepting correct input](#accepting-correct-input) | Proved for annotated core, gated for the surface language | Partly | Library work keeps finding valid surface code that is rejected |
| [Bounded checking](#bounded-checking) | Proved to terminate, time limit gated | Mostly | No limit on work that is the same on every machine |
| [Checker efficiency](#checker-efficiency) | Gated on past incidents | Partly | Elaboration, `ring`, wide structures and whole-library time |
| [Speed of extracted programs](#speed-of-extracted-programs) | Measured, gated for programs on large numbers | Partly | A yardstick for our own work. What to promise users is open ([proposal 3](#proposals)), and there are gates only where a defect was found |
| [Speed of extraction](#speed-of-extraction) | Search and some passes proved, time gated on past incidents | Partly | Some passes over the translated program have no bound, and a program can come out larger than it has to be |
| [Fast answers for agents](#fast-answers-for-agents) | Reuse gated, time measured | Partly | No gate on time, and large library files take far longer than the quoted figure |
| [Useful errors](#useful-errors) | Gated on chosen cases | Mostly | Some codes are untested, and some kernel errors do not locate the term |
| [Stable interfaces](#stable-interfaces) | Gated | Yes | |
| [Maintainable code](#maintainable-code) | Layering gated, size stated | Partly | Many modules exceed the preferred size |
| [Trustworthy gates](#trustworthy-gates) | Gated | Yes | GitHub does not require a green run before a merge |
| [Sound library](#sound-library) | Gated | Yes | |
| [Accurate documentation](#accurate-documentation) | Links gated, claims stated | Partly | Performance claims went stale unnoticed |

Two things are not goals: defence against forged local files ([ADR-23](../decisions.md#adr-23-local-files-are-trusted-security-is-a-non-goal)) and text-editor features ([ADR-26](../decisions/adr-26-no-editor-features.md)). Whether to prove anything about the running time of extracted programs is an [open question in the vision](../vision.md#open-questions).

## Correctness

### Sound acceptance

If `feijoa check` accepts a file, every declaration in it is derivable by the rules. `checkSurfaceFiles_sound` proves this, and gate `[4/7]` requires a pinned theorem for every function through which `Main.lean` or the server accepts a file ([correctness](correctness.md)).

The proof covers the checker's Lean source. The Lean kernel, compiler and runtime, the definition of the lexer, and the `IO` code in `Main.lean` are trusted ([trust boundary](README.md#trust-boundary-accounting)).

### Consistent logic

The rules cannot prove `Empty`, and closed terms of observable type have the expected values. The [model](model.md) proves both. The theorems apply only when the signature contains no `axiom`.

### Faithful statements

What was checked should be what the author wrote. The sponsor made this an aim and not an absolute requirement, provided that the reader can see what was checked ([invariant 2](specification.md#invariants)). A verified validator proves that the generated core has the same declarations, statements and `def` bodies as the source, up to the terms the source leaves out.

**Gap.** Where typing does not determine an omitted term, the validator accepts any choice, so an elaborator bug could change a meaning unnoticed ([#154](https://github.com/d2b4/feijoa/issues/154), [#225](https://github.com/d2b4/feijoa/issues/225), [#231](https://github.com/d2b4/feijoa/issues/231), [#235](https://github.com/d2b4/feijoa/issues/235); risk R9 in [PLAN.md](../../PLAN.md)). `--emit-core` prints the statement that was actually checked. The printer is only partly verified. The names that it shows for bound variables are proved to read back as the core that was checked (`prettyCoreModuleChecked_named`, [ADR-31](../decisions/adr-31-numbered-core-variables.md)). Since [ADR-27](../decisions/adr-27-no-core-text-format-no-disk-cache.md) nothing proves the last step, from that tree with names to text. The proposed repair is in [validator determinacy](validator-determinacy.md).

### Visible assumptions

Every axiom a result depends on is reported. `AssumptionsSound` proves that none is omitted. It allows extra entries, and tests check that there are none.

### Correct extracted programs

An extracted program returns the value its definition has. This is proved from the source to `CoreIR`, for JSON decoding and encoding, and for `extract --run`, which evaluates inside `feijoa` ([extraction](extraction.md)).

A standalone native program also trusts the Lean printer, `lean -c`, `leanc` and the operating system. `--verify` proves that two printed forms of the same `CoreIR` agree. It does not replay the source. `tests/extraction.sh` compares native output with expected values on chosen entries. [Native trusted base](native-tcb.md) compares ways to trust less.

### One verdict on every route

Batch check, the server and the agent tools give the same answer, whatever the working directory or the names of bound variables. The server's verdict is proved sound and complete against a fresh check. `tests/boundaries.sh` covers the tools, renaming and search roots. Loading files through `IO` is outside the theorems.

## Usability of the checker

### Accepting correct input

Correct input should be accepted. Kernel completeness is proved for annotated core terms, along with the fact that more fuel never changes an answer. For the surface language there is no theorem, because elaboration is a search. Tests pin the forms known to work.

**Gap.** Writing library code keeps finding valid surface code that is rejected. The Dedekind-reals work led to a run of such fixes on 19 and 20 December, and [#236](https://github.com/d2b4/feijoa/issues/236) is still open. Feijoa also refuses a few recursive definitions because a bound variable reuses a name ([what is left](elaborator.md#binder-hygiene-defects-d4d5)). These failures cost an author time but never admit a wrong proof.

### Bounded checking

A check always ends, and running out of resources is never reported as a type error. Every function in the checker is total. `--fuel` bounds recursion depth and not work, so a small file can still run for a long time within its fuel. `--timeout-ms` bounds time, and its result depends on the machine. A step count that would be the same everywhere was considered and deferred ([step budget](step-budget.md)).

### Fast answers for agents

An agent should see the result of an edit quickly. `feijoa lsp` rechecks from the first changed declaration, and tests assert how many declarations were reused. After an edit to an import it checks all imports again, but elaborates only what [the edit can affect](object-files.md#the-agent-server), and tests assert how many elaborations were used again. The first check uses the elaborations that Bazel left on disk, if the library has been built, and a test asserts that too. No gate measures time. `scripts/bench.sh` times two small examples, and [a script](../experiments/object-files/server_times.py) times a first check and edits to an import.

**Gap.** The often-quoted 7–10 ms holds for those examples. On three library files a tail edit took 30–103 ms. First opening the largest took 58 s, because opening performs a full check. An edit near the top of a file costs whatever its later declarations cost. After an edit to an import, `Numbers.CutsAdd`, which has 42 imports, takes 1.7 to 2 s if the import's statements stay the same, and 7.7 s after a new `def` ([log](../research-log/2026-12-30-server-keeps-elaborations.md)). The first check of that module takes 5.4 s after a build of the library, and 6 s for `Analysis.IntermediateValue`, one of the largest ([log](../research-log/2026-12-30-server-reads-object-files.md)). Without that build it takes 8.5 and 39 s.

### Useful errors

An error should say what is wrong, where, and what was expected there ([invariant 11](specification.md#invariants)). It should also carry a stable code. Codes, spans and JSON shape are tested on chosen failures.

**Gap.** At least 15 of 114 diagnostic codes are named in no test, by code or by the error constructor behind them. Kernel errors on generated terms can also omit the failing subterm; #432 had to be found by bisection. In a trial with 320 mistakes in library files, the kernel reported 79, and `feijoa check` gave all of them a place, and both types or both ends of a path ([log](../research-log/2026-12-30-kernel-error-positions.md)).

### Stable interfaces

Surface syntax, flags, exit codes and JSON change only as the [compatibility policy](compatibility.md) allows. The core language does not have to stay stable, and it has no text format to read back ([ADR-27](../decisions/adr-27-no-core-text-format-no-disk-cache.md)). Exit-code properties of `check` are pinned theorems, and the test suites check the rest.

## Speed

### Checker efficiency

The [vision](../vision.md#who-writes-and-who-reads) asks for fast checking and sets no number. Here the goal is that checking time grows in step with the input. Eight mechanisms guard this:

| Mechanism | What it catches | What it cannot see |
| --- | --- | --- |
| Equations proved by `rfl` ([ADR-25](../decisions/adr-25-retire-monadtick.md)) | A change to the shape of fast substitution | Every other function |
| Allocation ladders at `N`, `2N`, `4N` ([testing](../testing.md#allocation-ladders-issue-365)) | Steeper growth on the listed workloads | Other workloads, and time spent without allocating |
| Compiled-code audit and call-by-value gate ([ADR-24](../decisions/adr-24-cbv-trap-gate.md)) | Known slow constants, and arguments evaluated when they are not needed | Algorithmic growth |
| Library gate budget of 600 s | A severalfold slowdown of the whole library | Anything smaller |
| Limit of 30 s on ten numbers that come out of loops ([`ClosedNumbers.fj`](../../examples/surface/ClosedNumbers.fj), checked in `tests/boundaries.sh`) | A slowdown of about eight times in computing winding numbers, univalence included, since the check takes about 4 s | Anything smaller, and other computations with paths |
| Limit of 20 s on products, powers, differences, quotients and a greatest common divisor of large numbers (`tests/boundaries.sh`, `[#594]`) | A return to one step for each unit of a number | Comparisons, which still take one ([#595](https://github.com/d2b4/feijoa/issues/595)), and smaller slowdowns |
| Limits of 1.5 s on a numeral of 200,000 digits (`tests/boundaries.sh`, `[#629]`) and on a module of 16,000 declarations (`[#620]`) | A return to quadratic time in either, since both take under 0.2 s | Declarations that refer to far earlier ones, which take longer ([#724](https://github.com/d2b4/feijoa/issues/724)) |
| Limit of 120 MB on a loop and on reversing, sorting and reading a list of 1,000 elements (`tests/boundaries.sh`, `[#623]`) | The evaluator keeping arguments that no step needs any more | Anything smaller. These take up to 73 MB |

The step-count proofs that once covered part of the checker were retired on 2026-12-19. ADR-25 records what that gave up.

**Proved.** Shifting has a bound on its steps in the size of the term. The bound of term substitution is the size of the term times the size of the largest term that is put in. For leaving out variables, which only gives the others new numbers, it is `n + 3` times the size of the term, with `n` variables in scope. The bound of dimension substitution is in the size of the term, but it counts looking up one dimension as a fixed number of steps, which is assumed and not proved: a general substitution carries a function there. The only ones that the kernel builds read an array. In the elaborator, shifting is linear and substitution takes at most the size of the term times that of the value (`ETm.tsubst1_steps_le`). In a module of any size, the checker takes at most 15 steps from the hash of a name to the list of the declarations with that hash (`Trie.get_steps_le`). It reads that list entry by entry. How long the list can get, and what computing the hash costs, have no bound. Also, a gate keeps a list complete of [every recursive function without a good one](../../scripts/gates/cost_gaps.txt) ([proof coverage](proof-coverage.md#how-a-cost-is-proved)). **Gated:** a recursive function that is new or changes fails the checks without a proved bound, unless the reviewers accept it by name as [an exception](../../scripts/gates/cost_exceptions.txt).

**Gap.** Most functions have no bound yet ([#669](https://github.com/d2b4/feijoa/issues/669)), and a bound on steps would have ruled out 9 to 14 of 29 slowdowns. [What a proof of speed has to say](checker-cost.md) names what else to prove. Four cases doubled on correct files. The ones in the matcher ([#673](https://github.com/d2b4/feijoa/issues/673)) and in the comparison of terms ([#677](https://github.com/d2b4/feijoa/issues/677)) are repaired by memoization, each with a proved bound. The bound for the matcher is in the number of its questions, which is not proved to be small ([#685](https://github.com/d2b4/feijoa/issues/685)). The bound for the second has the written-out size of the terms in it, so a comparison of terms that share their parts can still double ([#752](https://github.com/d2b4/feijoa/issues/752)). Two in the elaborator are open ([#680](https://github.com/d2b4/feijoa/issues/680), [#681](https://github.com/d2b4/feijoa/issues/681)). Each ladder was added after a slowdown had been found, so the set follows past incidents, not the paths that cost most. The audit found no guard on these:

- **Elaboration and validation as a share of the whole.** Checking the library from its sources cost about 4.3 times as much time as checking its emitted core on 2026-12-25. The command that made this comparison was removed with the core text format ([ADR-27](../decisions/adr-27-no-core-text-format-no-disk-cache.md)).
- **`ring`.** Reversing a sum of `n` distinct variables grows roughly as `n^3.5`. At 24 variables it takes 38 s.
- **Structures with many fields.** Growth steepens past the cube of the field count. At 160 fields it takes 3.8 s. The library's widest structure has 9.
- **Whole-library time.** Neither its time nor its allocation count is compared with an earlier value.

Most other forms measured grew about linearly or quadratically.

### Speed of extraction

The goal is that extracting a program takes about as long as checking it. What guards this:

| Mechanism | What it catches | What it cannot see |
| --- | --- | --- |
| A proved bound on how many terms the extractor tries to translate, and on looking up one that failed before ([statement](extraction-search.md#what-is-proved), ADR-42) | Work that is repeated at each level of a nested program | Evaluating the program's types and calls, and the size of the result |
| Proved bounds on the steps of the simplifier and of the pass that makes loops, and on the size of what they give ([statement](extraction.md#recursions-over-the-numbers-below-n-615)) | A pass that doubles its work or the program at each level | Growth up to the fourth power of the size, and the other passes ([#669](https://github.com/d2b4/feijoa/issues/669)) |
| An end after 1,000 failures that could not be remembered: terms of 65,536 nodes or more, and terms that already failed inside their own attempt (`EXTRACT_GAVE_UP`) | A search that would not end | – |
| Limits on time for 40 to 160 nested functions and `let`s, extracted or refused (`tests/extraction.sh`, the sections for #661 and for #617 and #632) | Exponential growth in these shapes, and growth beyond the cube of the depth for the chains around a path | Other shapes |
| A limit on time for a chain of 800 `let`s that all stay (`tests/extraction.sh`, the section for #615) | A walk through the whole rest of the program at each `let` | Other shapes |
| Limits on allocations, and on time compared with checking (`tests/boundaries.sh`, `[#697]`) | Slow lookups in a search over `Fin 100`, in a program with shared parts and in a chain of 20,000 successors, and doubling where each level needs a second attempt | Smaller slowdowns |

**Gap.** Four shapes are known to be slow: [#616](https://github.com/d2b4/feijoa/issues/616), [#636](https://github.com/d2b4/feijoa/issues/636), [#664](https://github.com/d2b4/feijoa/issues/664) and [#679](https://github.com/d2b4/feijoa/issues/679). In #636 and #664 the translated program itself doubles with each level.

### Speed of extracted programs

Feijoa has not yet said what speed it promises its users ([proposal 3](#proposals)). How one program can state and prove its own cost is [decided](../decisions/adr-33-program-cost.md), and `feijoa extract` counts the steps of a run and writes the function on which [a bound is proved](program-cost.md#what-the-author-does). Three examples have such a bound, and in the library the queue with two lists, the map that is a list, and the checker for SAT proofs over any map. For our own work there is a yardstick: a program that needs a hundred times what an ordinary program for the same task by the same method needs [has a defect](../../AGENTS.md#how-to-read-our-docs-rationale-over-dogma), which we look for and fix (from the sponsor's request of 2026-12-30, in an agent's wording). `scripts/bench.sh` times native programs, but no gate or CI job runs it. It does confirm one claim: transport along univalence costs nothing at run time in the program it measures. The only gates on time and memory are those in `tests/extraction.sh` and `tests/steps.py` that the facts below name. The [step ladders](../testing.md#step-ladders-adr-33) gate the number of steps of a list of programs. They catch a listed program that takes more steps than before, and see neither other programs, nor the cost of long numbers, nor the time that one step takes.

These facts matter to a user:

- **Library `Nat` arithmetic is binary where the extractor recognizes it** (#568). Addition, multiplication, subtraction, minimum, comparison, division with remainder, greatest common divisor and powers take time that depends on the number of digits, not on the value (#568, #586). Some other recursions take time in proportion to the value ([which ones](extraction.md#folds-over-nat-568)). `tests/extraction.sh` runs nine programs over the library's `Nat` on large numbers, each in 4 GB of address space and within 60 s. By counting, most of them would never end.
- **A recursion stops where its step needs no more** (#592, #599), as it does in an ordinary program ([how](extraction.md#folds-that-stop-early-592-599)). `tests/extraction.sh` gives a merge of two lists of 100,000 items 20 s, and it takes 0.15 s. Before, two lists of 100 would never have ended. It also gives a search and a count over 20 million numbers 150 MB each.
- **A long loop under `--run` takes no more memory than a short one** (#627), with and without `--steps`, if the recursive call is the last thing that a turn does. `tests/steps.py` runs 20 million turns of such a loop under `--run` in less than 100 MB, and they take 21 MB; it runs 12 million with `--steps`, and 8 million over a list. If a turn has work left after the call, it needs stack, and `--run` ends with `Stack overflow detected` after some 11 million turns, `--run --steps` after some 7 million ([which loops](../guide.md#running-an-entry-without-compiling-it---run)). The test runs 4 million of these.
- **Long numbers are read and printed fast** (#586): a number of 477,122 digits in well under a second. The same test gives this 20 s.
- **Finite maps** (#649): writing and finding a million entries takes 0.6 to 1.6 s on three machines, 2 to 5 times as long as with Lean's `Std.HashMap` ([times](../experiments/m12-10-finite-maps.md#times)). `tests/extraction.sh` gives each of four programs with 100,000 entries 20 s, and each needs about 0.2 s or less.
- **Maps that keep their keys in order** (#678): writing and finding 100,000 entries takes 0.13 s, 3 times as long as with Lean's `Std.TreeMap`. A million take 3.5 to 4.1 s on two machines, 8 to 9 times as long, because the rows of the tree are lists ([times](../experiments/m12-12-ordered-maps.md#times)). `tests/extraction.sh` gives one program 20 s for 100,000 writes and then 100,000 commands of all kinds, and it needs about 1 s. A first version of the map took more than 20 s, because a recursion went on where its step needed no more (#684).
- **A recursion over `Fin n` runs as a loop** (#615), if it passes its function on and looks only at the last element ([how](extraction.md#recursions-over-the-numbers-below-n-615)). A sum over 100,000 elements takes 0.006 s, as an ordinary loop does, and a search for a repeated value takes 4 to 7 times as long as an ordinary one. `tests/steps.py` holds the steps of a sum and two searches to the power of `n` that they should have, and `tests/extraction.sh` compares their times with the same searches over `Nat`. A function that counts up from 0 for each element, such as the library's `finnat_to_fin`, makes a search slower by another power of `n` ([#759](https://github.com/d2b4/feijoa/issues/759)).
- **A product of two matrices** (#691) held as lists of rows: two of 400 by 400 take 0.44 s compiled with `-O3`, of which 0.05 s is reading them, and a hand-written Lean program that does the same steps takes 0.34 s for the product ([run.py](../experiments/m12-13-modules-matrices/run.py) measures them on a cloud machine). `tests/extraction.sh` gives two of 200 by 200 20 s without `-O3`, and they take 1 s. A program that looks up each entry in the lists takes more than 25 s there. The [step ladders](../testing.md#step-ladders-adr-33) hold the product's steps to the third power of the size.
- **Services on bytes** (#715): a job queue answers 400,000 requests in 1.7 s, 10 times as long as a hand-written Lean program, and most of that goes into reading and writing bytes ([times](../experiments/m12-14-small-service.md#times)). The [step ladders](../testing.md#step-ladders-adr-33) hold its steps to the number of requests, and those of a rate limiter whose queue grows. `tests/extraction.sh` gives each of 32 runs on up to 3,000 messages 30 s, and all of them take under a second. Messages with numbers of 65,000 digits, 20 for each service, have to be refused within 8 s (#716), and so must 40,000 names that a client chose to share a hash. Each takes under half a second.
- **Checkers of answers** (#767): the checker for proofs of SAT solvers takes 6.3 s for a proof with 4.3 million hints, and 4 to 7 times as long as the proved checker that comes with Lean. The checker for shortest paths takes 0.45 s for 300,000 edges, 13 to 15 times as long as one written by hand ([times](../experiments/m12-16-checkers.md#times)). The [step ladders](../testing.md#step-ladders-adr-33) hold the first to 18,000 steps and the second to 11,500 for each unit of the size, on a proof that names short clauses and on a graph with three edges for each vertex. A proof that names one long clause many times takes the square of its length, here and in Lean's checker. The steps of the checker for proofs have a [proved bound](../experiments/m12-16-checkers.md#the-bound) in terms of what one operation of the map costs, which is proved for a list and not for the tree.
- **`leanc` does not optimize unless told to.** Adding `-O3` made the longer programs 6 to 16 times faster. The [recipe](../testing.md#3-standalone-compilation--native-verification-recipe) now says so.

## Engineering

### Maintainable code

Gate `[5/7]` enforces the layering between libraries and bans proof escapes such as `sorry`, `axiom` and `native_decide`. The preferred module size of 1,000–1,800 lines in `AGENTS.md` is only stated, and 36 of 213 files in `Feijoa/` exceed it.

### Trustworthy gates

A gate should fail when the thing it guards breaks. `scripts/test-verify-gates.sh` and the library gate's self-test plant faults and check that each fails for its stated reason. `verify.yml` runs all gates on request, and a weekly job repeats them from a clean build.

**Gap.** The branch rules on GitHub require a pull request but no passing check. A green run before each merge is a practice, not a rule that GitHub enforces.

### Sound library

Library modules must check without assumptions, record their provenance, and keep their reviewed statements. The library gate enforces this ([library guide](../../lib/README.md)).

### Accurate documentation

Gate `[7/7]` checks links, anchors, log names and the headline count. It cannot check a sentence. The audit found stale performance claims in `PLAN.md` and `AGENTS.md`, and corrected them.

## Proposals

None of these is decided. They are ordered by how much of the gap each closes for its cost. An agent can take up 1, 2 or 4 without a design proposal: each adds a check or a goal, weakens no promise, and can be reverted. Proposal 3 needs one, because it says what Feijoa promises its users. Proposal 5 is [the sponsor's](../governance.md#what-the-sponsor-decides), because it changes what a merge needs. No work waits for either.

1. **Record the library's allocation count and fail when it rises by more than a set percentage.** The count repeats exactly for one build, whatever the machine's load, and a margin would absorb a compiler change. The library already exercises the surface language, `ring` and `linarith`. This one check would cover most of the unguarded cost.
2. **Add ladders for `ring` and for structure width.** Both can be written with the existing generator. Decide first whether the present growth is acceptable, because a ladder would lock it in.
3. **Say what speed extracted programs should have.** "No promise" is a valid answer and would settle the row. [ADR-33](../decisions/adr-33-program-cost.md) lets each library program state its own cost, and makes no promise for programs in general. If there is a promise, begin with the compiler flag.
4. **Set a time goal for an agent's edit on a library file.** Without one, 100 ms is neither good nor bad.
5. **Require the `verify` check on GitHub,** if the runner's own rule is not considered enough.

## Keeping this document true

Update a row when its enforcement changes: a new theorem, ladder or gate, or one removed. Put new measurements in a dated [research log](../research-log/README.md) entry and link it here. A new goal needs a status from the table above, and "stated" is an acceptable one if it is honest.
