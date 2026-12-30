# AGENTS.md

Guidance for contributors and coding agents working in `feijoa`.

## What Feijoa is

Feijoa is a long-running scientific and engineering project building a standalone theorem prover and verified program extractor for Cartesian cubical type theory, hosted and verified in Lean 4 (`lean-toolchain` pins `leanprover/lean4:v4.36.0`).

## How to read our docs (rationale over dogma)

Process notes and architectural decisions in this repository record **current preferences, rationale, and working assumptions**, not permanent decrees. Later agents should understand *why* a preference was chosen, test it empirically when doubts arise, and propose evidence-backed alternatives in a new [research-log entry](docs/research-log/README.md) and a new [ADR file](docs/decisions/README.md) rather than blindly working around an earlier guess.

**Avoid arbitrary binding decisions; make progress on changeable hypotheses.** Most choices here can be revised later. When one comes up, take the option the evidence best supports and record it as a working hypothesis. Say what it rests on and what result would change it. Then test or verify it at the level its risk calls for: a probe, a measurement, a differential run, a gate, or a proof. Keep working rather than waiting for a ruling on such a choice. Bring the owner a question when no test can settle it or no later change could undo it, such as licensing or a commitment outside the repository. [docs/organization.md](docs/organization.md#how-preferences-and-decisions-evolve) lists the high-leverage boundary shifts that also go to the owner before they land in mainline, even when a trial supports them. Rules that require the owner's approval, such as ADR-05's for allowlist additions, stay in force until the owner changes them, and the owner's statements are recorded as theirs. Since 2026-12-26 a session may follow a set procedure instead of asking on some other questions; "Decides unless a written rule reserves the decision" below says which.

**Security is a non-goal (owner, 2026-12-04).** Feijoa is a local program, and the files it reads are trusted like the sources and the binary. Do not analyze, design or test against an attacker who forges files. A defect matters when an honest input, a corrupted file or a bug in Feijoa can make it report something false ([ADR-23](docs/decisions.md#adr-23-local-files-are-trusted-security-is-a-non-goal)).

**No text-editor features (owner, 2026-12-20).** Feijoa has no user interface and no text-editor user: `feijoa lsp` serves agents proving theorems. Never add a text-editor feature to Feijoa: hover, go-to-definition, completion, document outlines or symbols, semantic highlighting, queries by cursor position, or editor client packaging ([ADR-26](docs/decisions/adr-26-no-editor-features.md)). If an agent needs something one of these features used to give, that is a new question for the owner, not a reason to restore the feature.

**Build on existing work (owner, 2026-12-26).** It is a goal to place Feijoa correctly within the history of its field and what is already known. Adopt the established name, definition or technique unless there is a reason not to, and do not reinvent one needlessly. Before you name a concept, choose, propose or try a design, or say that something is new (proposals added by the owner, 2026-12-29):
- **Look here first:** [`docs/terminology.md`](docs/terminology.md) for the names Feijoa has settled, and [`docs/bibliography.md`](docs/bibliography.md) for the works it draws on.
- **Then search the literature:** papers, and the documentation and source of systems such as Rocq, Lean, Agda and cooltt. A search summary, a page-reading tool's answer and your memory are leads, not sources.
- **Obtain the work and read it.** Follow Danblick's [source custody workflow](https://github.com/d2b4/danblick/blob/main/y2026/m05/d09/agent_protocols/docs/source_custody.md): look for a copy in its store, otherwise get the original, check that it is the right work and complete, store it, and read the passages you cite in that copy. If you cannot get or store it, say so where you cite it and tell the owner which work is missing.
- **End the search by adopting, adapting or creating.** Do not assume that a standard work exists, or that you know which one it is before you search. If you find one that its field relies on and it fits, adopt it whole and in its own terms, and adapt it only for a good reason that you can name. If several works compete, compare them and say why you chose one. Treat a work that few have used or tested as a candidate and not as an authority. Create your own when nothing fits, and say what the nearest match lacks. Putting parts of several works together counts as creating. Danblick's [When to invent and when to search](https://github.com/d2b4/danblick/blob/main/y2026/m12/d27/feijoa_foundations/invent-or-search.md) says how to choose, by kind of work. An agent added this bullet on 2026-12-28 as a working hypothesis, and that page says what would change it.
- **Record what you find in the same pull request:** the work in the bibliography with how much of it you read, a name in the terminology page, and a design comparison in the proposal, design note or ADR it informs. A proposal without one is [not ready for review](docs/design-document-guidelines.md#how-to-review-it). If Feijoa departs from the literature, say how and why. If you found nothing, say where you looked, and do not claim that nothing exists.

Keep the search in proportion: a bug fix or a local helper needs none.

**Judgment over literal instruction (owner, 2026-12-11).** "I think theres a problem in that you need literal instruction and arent showing enough taste and judgement." A session therefore:
- **Chooses work by its value to the product.** The library, extraction of checked mathematics, and defects that honest input reaches come first. Hardening against a bug that no honest input reaches needs a measured exposure first. When a measurement says the value is low, say so and stop.
- **Decides unless a written rule reserves the decision.** Before bringing the owner a question, name the rule that reserves it: ADR-05's allowlist, the boundary list in [docs/organization.md](docs/organization.md#how-preferences-and-decisions-evolve), licensing, or a commitment outside the repository. If there is none, apply the hypothesis rule above: make the call, record it in one line, and keep working. If a wrong call would waste more than about a day of agents' work, or no test can settle the question, a session may follow Danblick's [Settling a question without Dan](https://github.com/d2b4/danblick/blob/main/y2026/m12/d27/feijoa_foundations/settling-a-question.md) instead of asking (owner, 2026-12-26). The four kinds of question named above stay with the owner, and so does everything else that the page lists under "What stays with Dan".
- **Keeps issues moving without the owner.** An issue waits for the owner only if it carries the label `needs-dan`. In any other issue, do not make the owner's choice a condition, such as "the owner picks an option" under "Done when", and do not add `agent-skip`, the label that keeps the autonomous runner from taking an issue, only so that the owner can read the issue first. Say which step an agent can take next, or what evidence would reopen the issue. An agent added this bullet on 2026-12-28 as a working hypothesis, because six open issues still asked the owner for a choice that no work was waiting for or that an agent could begin. It should change if agents who follow it settle questions that turn out to be the owner's.
- **Claims only what was shown.** Say what an input, a test or a theorem establishes. Write "fixed" or "closed" only after the independent review and the probes agree. A session may close an issue with appropriate justification, such as when it is unambiguously resolved (owner, 2026-12-26), and says why in a comment on the issue.
- **Keeps the process in proportion.** A pull request body gives the change, the evidence and what remains in about 20 lines. A fact changes only where it lives (preference 6 below). A report to the owner fits in a few lines: what changed, what it is worth, what comes next.

Beyond the owner's approval rules, the firm principles are **scientific and mathematical honesty**: never present a proof containing `sorry` or an unchecked compiler escape hatch as verified, always report actual `#print axioms` outputs and test runs accurately, and keep what is proved distinct from what remains in the Trusted Computing Base.

## Start here

Read only the documents relevant to your task:

- **What Feijoa must do, apart from its code:** [`docs/design/specification.md`](docs/design/specification.md). Read all of it before you make a design decision, and settle the decision in its terms before you open the code
- **Author-facing `.fj` language, tactics, LSP/MCP & extraction handbook:** [`docs/guide.md`](docs/guide.md)
- **How the code works, part by part, and what could be deleted:** [`docs/design/how-it-works.md`](docs/design/how-it-works.md)
- **Vision, v1 working scope, and rationale:** [`docs/vision.md`](docs/vision.md)
- **Research log and active open questions:** [`docs/research-log.md`](docs/research-log.md) (open questions and entries to 2026-12-17); new entries are files in [`docs/research-log/`](docs/research-log/README.md)
- **Current status of fragments, subsystems, PoCs, and defects:** [`docs/capability-map.md`](docs/capability-map.md)
- **Phases, critical path, and risks:** [`PLAN.md`](PLAN.md)
- **Proof-of-concept experiments and decision matrices:** [`docs/pocs.md`](docs/pocs.md)
- **Codebase organization, workflow preferences, and verification gates:** [`docs/organization.md`](docs/organization.md)
- **Fast layer-to-test routing & CLI/extraction test procedures:** [`docs/testing.md`](docs/testing.md)
- **Architectural decisions and working assumptions (ADRs):** [`docs/decisions.md`](docs/decisions.md) (ADR-01 to ADR-23); ADR-24 on are files in [`docs/decisions/`](docs/decisions/README.md)
- **Technical specifications:** [`docs/design/README.md`](docs/design/README.md) (routes to every design note, including `rule-sheet.md`, `kernel.md`, `correctness.md`, `extraction.md` and `agent-tooling.md`)
- **Which changes need a design document, what it says, and how a reviewer checks it:** [`docs/design-document-guidelines.md`](docs/design-document-guidelines.md). Read it before you start a change that is more than a bug fix
- **Quality goals, and whether each is proved, gated or only measured:** [`docs/design/quality-goals.md`](docs/design/quality-goals.md)
- **Works cited in the docs, and how to add one:** [`docs/bibliography.md`](docs/bibliography.md)
- **Feijoa's names for things, the literature's names, and how to choose one:** [`docs/terminology.md`](docs/terminology.md)
- **Record of the first prototype, `F0` (history):** [`docs/prototype.md`](docs/prototype.md)
- **Concluded phases (history, not current scope):** [`docs/plan-history.md`](docs/plan-history.md)

## Current engineering preferences (with rationale)

1. **Keep verified core functions total (avoid `partial`/`unsafe`).** *Why:* Lean treats `partial def` as opaque in its kernel, which blocks proving soundness theorems about it. Use structural recursion, well-founded recursion, or an explicit `fuel : Nat` returning `.outOfFuel`.
2. **Track Lean axioms honestly.** *Why:* Silent `sorryAx`, `native_decide` (since Lean 4.35, one axiom with a `_native` name component per computation, which trusts the compiler), or unexpected `Classical.choice` undermine what a theorem claims to guarantee. Check `#print axioms` on claimed theorems; prefer `[propext, Quot.sound]` max in core kernel/token-parser/lowering proofs, and log any `Classical.choice` (e.g., from Lean `4.36.0` UTF-8 `String` operations or `F2`–`F3` semantic models) explicitly per [ADR-05](docs/decisions.md#adr-05-lean-axiom-policy).
3. **Evolve one mainline codebase; isolate and retire experiments.** *Why:* Copying whole language rungs caused ~31% line duplication in Loquat before refactoring. Keep mainline `Feijoa/` as one evolving codebase across `F1`–`F5c`. Place active spike code under `Feijoa/Experiments/` (never imported by `Feijoa.lean` or `Main.lean`), commit it at least once, name a commit that a fresh clone can fetch in the report's `Replay` line ([how](docs/organization.md#proof-of-concept-poc-lifecycle)), and only then delete it once the design graduates or is dropped. An uncommitted spike leaves a claim nobody can replay (PoC 8–11; Gate `[7/7]` now requires the `Replay` line).
4. **Keep dependency edges acyclic.** *Why:* Reverse imports (e.g., `Kernel` importing `Frontend` or `Model`) break modularity and leak axioms across layers. Follow the DAG in [`docs/organization.md`](docs/organization.md#codebase-layout-and-dependency-direction), or propose a DAG change with rationale if a design genuinely needs it.
5. **Pair positive checks with negative tests.** *Why:* Soundness proofs catch implementation bugs inside verified code; negative tests catch specification omissions and CLI/driver bugs.
6. **Keep single-source doc ownership & log trials.** *Why:* Repeating live counts or scope across overview pages causes drift. Let `PLAN.md` own active scope, `Feijoa/Audit.lean` + `scripts/gates/axioms.py` own live theorem counts, `docs/design/extraction.md` own the native extraction TCB, and the research log own dated trials and reproducible measurements. Add a new trial as its own file in [`docs/research-log/`](docs/research-log/README.md) and a new ADR as its own file in [`docs/decisions/`](docs/decisions/README.md), without editing a shared index or summary table, and do not restate a feature's or fix's progress in `PLAN.md`, which changes only when phase scope, the active critical path or the risk register changes: parallel pull requests editing one shared Markdown list collided on every merge (#322; [organization.md](docs/organization.md#avoiding-merge-bottlenecks-across-workstreams)). `docs/bibliography.md` owns the details of each cited work. In Markdown, link to its entry relative to the citing file and put the section after the link, as in [Cohen et al.](docs/bibliography.md#cohen-et-al-2018) §4.5. If the entry is missing, follow the instructions at the top of the bibliography to add and check it first. An invariant the code relies on is stated in the doc comment beside that code, and a design note links to the definition instead of restating it. A recipe that takes more than one command, such as extracting a certificate and then checking it, lives in [`docs/testing.md`](docs/testing.md); the guide and this file link to it, and only the README quick start repeats it, so that a first reader can follow the quick start from top to bottom.
7. **Keep Lean modules modular (`~1,000–1,800` LOC), keep the unit tests fast, and batch compiler fixes.** *Why:* Re-elaborating monolithic `4,000–8,000`-LOC proof files takes `15–30 s` per tweak, and running multi-declaration `checkCoreModules` + `extractToIR` inside Lean's uncompiled kernel `rfl` reducer can take `>100 s` per test file. Split large developments along dependency seams with thin re-export barrels, put multi-declaration `.fj` end-to-end checks in compiled `tests/extraction.sh` and core-`Sig` checks as `#guard`s in modular `FeijoaTests/*` (kernel-checked witnesses: [docs/testing.md §6](docs/testing.md#6-kernel-checked-tests-and-guard)), put new declarations (a proof, a helper) in a new file until production code imports them rather than appending them to a widely imported module (#317 edited 9 s of code and rebuilt 114 modules for 1,747 s downstream; [organization.md](docs/organization.md#avoiding-merge-bottlenecks-across-workstreams)), grep upstream signatures once before authoring a module, and sweep all errors from a failed build log in one batch before rebuilding the narrowest affected target.
8. **Factor pass-through AST constructors, separate structural recursion from fuel, avoid `String.toList` in `Frontend/`, and probe early (`Lean 4.36.0`).** *Why:* Duplicating `~58` flat AST constructors across surface/IR types bloats traversals, `deriving DecidableEq/BEq` or simultaneous `match x, y` on `20+`-constructor inductives triggers `~20 s` quadratic elaboration (profile with `bash scripts/bazel.sh run //:lean_env -- lean -Dprofiler=true "$PWD/<file>"`), `let go := f ...` before `match` fails structural termination, decrementing `fuel` on structural AST descent truncates deep terms (`zonkStep` decrements `fuel` only on meta-chain unfolding), `let a := match e, v1 with ...; if a ...` + `split at h` triggers quadratic splitter blowup, and any `"word".toList` or `(toString n).toList` inside `Feijoa/Frontend/` pulls Lean `4.36.0`'s UTF-8 `Classical.choice` into `checkSurfaceCharModules_sound` (ADR-05). Group pass-through leaves/unary/binary ops into small enums, isolate stable IR files from fast-iterated passes (`~2–6 s` rebuilds), use 1-level outer-dispatch manual `BEq`, explicit `List Char` patterns / pure `natToChars` in `Frontend/`, compose verified Boolean validators as `checkStage1 || checkStage2 || ...`, run a 2-second `bash scripts/bazel.sh run //:lean_env -- lean --stdin` probe on the first non-obvious elaborator/runtime failure instead of multi-turn guessing, and avoid Lean `4.36.0`'s reserved `meta` keyword as a constructor name.
9. **Adversarially red-team every trust gate and non-formal boundary before committing.** *Why:* Soundness theorems prove code obeys a specification, not that the specification is tight—and compiler escape hatches (`@[implemented_by]`, `@[extern]`, `@[csimp]`, `opaque`) or unvalidated parser/CLI assumptions can bypass `#print axioms`. Never weaken a specification, theorem, or gate to clear a build. Any commit introducing or modifying a parser, validator (`Validate.lean`), audit gate (`Feijoa/Audit.lean`, `scripts/gates/`), extractor/codec (`EmitLean.lean`/`Codec.lean`), or CLI boundary (`Main.lean`) must attempt concrete adversarial bypasses (inputs and bugs that make the checker accept what the specification forbids, not forged files on disk, which are trusted: ADR-23)—binder capture, dimension escape, argument dropping, shadowing, dropped/weakened theorem clauses, runtime escape hatches, conflicting CLI flags, and malformed/non-UTF-8 inputs—and commit them as executable negative tests (`FeijoaTests/Surface.lean`, `FeijoaTests/Negative.lean`, `scripts/test-verify-gates.sh`, `tests/extraction.sh`, `tests/boundaries.sh`). Rule-by-rule red-teaming is not enough on its own: the 2026-11-26 review found a capture that 36 such tests had missed. State the *property* as well and test it ([docs/testing.md §5](docs/testing.md#5-test-design-lessons-from-the-2026-11-26-review)): renaming a bound variable never changes a verdict (`tests/alpha_invariance.py`); every entry point that reports acceptance agrees with batch `feijoa check`; a negative control must fail for its stated reason, not merely exit non-zero; every accepting function `Main.lean` calls has a pinned theorem about itself.

## Changed statements

A passing check shows that a proof establishes its statement. It does not show that the statement still says what people wanted. A theorem's meaning also changes when a definition it uses changes, directly or through other definitions, and then its own text stays the same and no check fails ([an example, and the reasons for these rules](docs/design/statement-changes.md)).

These rules apply to a pull request that changes a `.fj` file, the parser, elaborator or matcher (`Feijoa/Frontend/`) or code that they import, the statement of a theorem in `Feijoa/Audit.lean`, or a Lean definition that says what such a theorem promises: the rules, the grammar, a relation between core and source such as `SurfaceMatches`, the meaning of an extracted program, or anything that one of these is built from. A change to the program that such a theorem is about needs no entry, because the theorem is proved again for the new program.

**The author** adds a section "Changed statements" to the description:
- List each existing theorem whose statement changed or that was removed or renamed, and each existing definition whose type or body changed, with the theorems and other results that rest on it. (Many results in `lib/` are `def`s.) For a long list, give the number and the most important ones, and put the comparison's full output in a comment.
- For each entry, say what it said before, what it says now, whether that is the same, stronger, weaker or different, and why it changed.
- If a `.fj` file, `Feijoa/Frontend/` or code that it imports changed, [run the comparison](docs/testing.md#7-compare-statements-with-an-earlier-version) on the final version and give its summary. If nothing changed, write "none" and how you know.

**The reviewer** follows the [guidelines for reviewing changed statements](docs/statement-review-guidelines.md) and writes the section that they ask for. An agent's review is enough (owner, 2026-12-27) if:
- the agent did not write the change,
- it was given the guidelines word for word, as they are on `main` and not on the pull request's branch,
- its review names their version, and whoever merges checks that `git rev-parse origin/main:docs/statement-review-guidelines.md` prints the same one ([one exception](docs/testing.md#when-an-approval-carries-over), for a review that lists no entry), and
- its review names the pull request's last commit. A later commit needs a new review, unless it only merges `main` and [the approval carries over](docs/testing.md#when-an-approval-carries-over).

For a theorem about Feijoa itself, and for a sentence of the specification or the quality goals that would promise less, a separate agent answers three questions in the guidelines, which say whether it or the owner decides. Whoever merges the pull request copies that agent's line `Decided without asking the owner:` into the message that tells the owner about the merge. [Changing the guidelines](docs/design/statement-changes.md#who-may-change-the-guidelines) takes two approvals of the new wording, and the owner's as well if it sends fewer changes to the owner or changes who decides.

If the declaration belongs to a ported module, compare it with its source again and update its [ledger](lib/README.md#ledger) row.

## Build, benchmark, and verification commands

On a pull request, start GitHub's `verify.yml` only after the reviews cover the latest commit, with [one exception](docs/testing.md#when-to-run-verifyyml-on-a-pull-request). Reviewers do not wait for it. While GitHub can't run checks, [a temporary rule](docs/testing.md#merging-while-github-cant-run-checks) replaces its pass.

The author adds the label `review requested` when the latest commit is ready, because the reviewers look only at pull requests that carry it. The author merges once both reviewers have approved the latest commit, and first considers one more update that takes up the remarks which the reviews list as not blocking. An approval can [carry over](docs/testing.md#when-an-approval-carries-over) to a commit that only merges `main`. Danblick's [merge instructions](https://github.com/d2b4/danblick/blob/main/y2026/m12/d27/feijoa_foundations/review/merge-instructions.md) give the steps.

Run from the repository root (see [`docs/testing.md`](docs/testing.md) for fast per-layer iteration commands):

```sh
bash scripts/verify.sh                         # every check: `git diff --check`, then `bazel test //...`, which repeats only what a change affects
bash scripts/test-verify-gates.sh              # fast negative-control self-test for Gates [1/7], [4/7], [5/7] and [7/7]
bash scripts/bench.sh                          # reproducible CLI check, native C, and hot-loop univalence benchmarks
bash scripts/verify-lib.sh                     # library gate for lib/ (Phase 12; conventions in lib/README.md)
bash scripts/bazel.sh build //:Feijoa //:feijoa # build the mainline targets; the program is .bazel/bin/bin/feijoa
bash scripts/bazel.sh test //:unit_tests       # run modular FeijoaTests/* suites in parallel
bash scripts/bazel.sh test //...               # every Bazel test, reusing results whose inputs did not change
.bazel/bin/bin/feijoa check --root lib examples/surface/LoopSpace.fj # check the Ω¹(S¹) ≃ ℤ proof (assumptions: [])
.bazel/bin/bin/feijoa check examples/Circle.fj
.bazel/bin/bin/feijoa check --root lib --emit-core lib/Foundations/Prelude.fj
.bazel/bin/bin/feijoa check --root lib --goals --json examples/surface/NatList.fj
# --verify extraction and its Lean check, and native compilation: docs/testing.md §3
bash tests/extraction.sh                       # end-to-end CLI, LSP/MCP, --verify, prelude parity, and native C tests
bash tests/boundaries.sh                       # renaming invariance, batch/agent verdict parity, import roots, LSP framing, socket dir, --timeout-ms
git diff --check
```

## Interactive `.fj` proof authoring via `feijoa lsp` (for agents)

When authoring or debugging multi-declaration `.fj` files (e.g. `examples/surface/`), prefer the warm persistent LSP daemon or MCP bridge over cold batch `feijoa check --root lib` to reuse verified in-memory module and declaration prefixes (`~7–10 ms` tail checks on small files and 30–103 ms on three large library files, whose cold checks take 0.7–58 s: [measurements](docs/research-log/2026-12-25-quality-audit.md); reported lines and columns are **1-based**):

```sh
# Persistent warm CLI daemon (auto-starts per workspace, auto-exits on idle or `stop`):
python3 tools/feijoa-lsp-ctl.py check examples/surface/Identity.fj
python3 tools/feijoa-lsp-ctl.py try examples/surface/Identity.fj --append 'theorem t (b : Bool) : Id Bool (notBool (notBool b)) b := by { cases b }'
python3 tools/feijoa-lsp-ctl.py goals examples/surface/Identity.fj
python3 tools/feijoa-lsp-ctl.py stop

# Zero-dependency stdio MCP server (register with MCP-capable agents):
python3 tools/feijoa-mcp.py   # default: lib/ as the root, examples/surface searched for modules lib/ does not offer
```

`check` prints `ok` and exits `0` only when batch `feijoa check` with the same roots would accept the file (by default, `feijoa check --root lib <file>`); a file with an open goal prints `goals` and exits `1`. Batch soundness before committing still requires running `bash scripts/verify.sh` (`tools/` sits outside the soundness TCB).

Run `bash scripts/bazel.sh build //lib/...` once before the first check. The server then takes the elaborations of the imports from the build's files, and the first check of a large module takes about 6 s instead of 39 ([design](docs/design/object-files.md#step-2-read-the-files-that-bazel-made)). Without them everything works, only slower. Files from another build of `feijoa` are ignored, so repeat the command after a change to the checker.
