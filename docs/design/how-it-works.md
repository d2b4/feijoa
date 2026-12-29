# How Feijoa Works, and What Could Go

This is a short account of the code as it stands, written so that the owner can choose which parts to delete. It follows the implementation, not the older design notes. The numbers were measured on 2026-12-29 at commit `12fd15f` and are not kept up to date; [How the numbers were measured](#how-the-numbers-were-measured) says how to read them. An earlier version measured commit `e1bfae0` on 2026-12-25 ([#449](https://github.com/d2b4/feijoa/issues/449)), and two of the parts it listed are [already gone](#already-gone).

The [specification](specification.md) says what each component promises, and [quality goals](quality-goals.md) says how well each promise is kept. Authors write the *surface language*, and Feijoa translates it into the *core language* ([terminology](../terminology.md#surface-language-and-core-language)).

## What stands out

- **Most of the code is proof.** `Feijoa/` and `Main.lean` hold about 177,500 lines of Lean. About 29,500 of them run in the `feijoa` binary. The rest states and proves things about those lines.
- **There is almost no dead code.** Only about 2,100 lines are reached by neither the binary nor a theorem pinned in `Feijoa/Audit.lean`. Making the code much smaller means giving up a feature or a theorem.
- **The largest part is the consistency proof.** `Feijoa/Model/` is 53,200 lines. The checker's soundness theorem says that accepted files follow the rules, and the model proves that the rules cannot prove `Empty`. Trusting an accepted theorem takes both. Like most of Feijoa it is proof, so it does its work when Feijoa is built, not when a command runs.
- **Each type former is paid for in every layer.** The circle, suspensions and pushouts take at least 10,800 lines between them. No module of `lib/` uses any of the three yet, but the approved plan for the library reaches loop spaces next.
- **Core has names only because it used to be a source language.** The elaborator works with numbered variables, turns them into names, and the resolver turns the names back into numbers. About 7,700 lines prove that nothing goes wrong on the way. [Names in core](#names-in-core) proposes to skip the detour.
- **There is one pipeline.** Core, the explicit language, is only the form that surface files elaborate into. Feijoa can print it but not read it. Until 2026-12-27 core was also a source language with its own parser.

## What happens to a file

```mermaid
flowchart TD
    Src["Surface .fj sources"] --> Load["Load: lex, parse, expand structures and sections, order imports"]
    Load --> Elab["Elaborate: fill implicits, run tactics (untrusted)"]
    Elab --> Core["Core syntax tree, every argument written out"]
    Core --> Val["Validate: does the core say what the source said?"]
    Load --> Val
    Val --> Res["Resolve: names to core terms with de Bruijn indices"]
    Res --> Ker["Kernel: check the core term"]
    Ker --> Sig["Checked signature, with each declaration's axioms"]
    Sig --> Rep["check: report"]
    Sig --> Ext["extract: remove the cubical parts, make CoreIR"]
    Ext --> Run["--run: evaluate now"]
    Ext --> Lean["emit a standalone Lean program"]
```

**`feijoa check`** runs `Surface.checkSurfaceCharModules` (`Feijoa/Frontend/Surface/Lower/Defs.lean`):

1. **Load.** The parser reads the file and its imports. It expands `structure` and `section` as it goes, so later steps see only plain declarations.
2. **Elaborate.** For each declaration, the elaborator creates unknowns for the missing arguments, solves them by unification, and runs the tactics. The result is a core declaration with nothing left implicit. No proof covers this step, because the next two check its output.
3. **Validate.** The validator compares the core with the source. It compares every statement, and the body of every `def`. It does not compare the body of a `theorem`, since any proof the kernel accepts will do.
4. **Resolve.** Names become numbered references into the signature and the local context.
5. **Check.** The kernel checks types in two directions, inferring some and checking the rest. It compares terms by reducing them step by step to weak-head form. It splits on the open faces of the cube when the context has any. *Fuel* limits the depth of recursion; running out is its own outcome, never a type error.

`--emit-core` prints the result of step 2. `--goals` stops at the open holes.

**`feijoa elaborate`** does steps 1 and 2 for one module, and writes two files: the module's core, and an *interface file* with what a module that imports it needs. It reads its imports' interface files instead of their sources. With `--statements` it skips the proofs and writes only the interface file, so that work on importers can start before the proofs are elaborated. **`feijoa check --core`** takes the core from such files instead of doing step 2, and then runs steps 3 to 5 on every module as usual. **`feijoa check-module`** runs them on one module alone, over what the checks of its imports wrote, and **`feijoa join`** tests that such checks fit together. The Bazel build uses these two. The design is in [object-files.md](object-files.md).

**`feijoa extract`** first runs steps 1 to 5, as `feijoa check` does. It rejects an entry that depends on an axiom, normalizes the types, erases paths, and evaluates the cubical operations away. If one is left that depends on run-time data, it fails with `LIVE_CUBICAL_OP`. What remains is `CoreIR`, a small typed language of functions, pairs, sums, naturals and lists. `--run` evaluates it inside the binary. Otherwise `EmitLean` prints a Lean program to compile.

**`feijoa lsp`** keeps checked modules and declarations in memory. After an edit it elaborates, validates and checks only from the first changed declaration on. The Python tools `feijoa-lsp-ctl` and `feijoa-mcp` are thin clients of it, and they are how an agent gets fast answers.

## The parts

"Runs" counts the lines that the `feijoa` binary can reach. A zero there means that a part is proof or specification, not that it is unused.

| Part | Lines | Runs | What it does | What needs it |
| --- | ---: | ---: | --- | --- |
| `Syntax/` | 13,090 | 3,123 | Core terms, levels, faces, and substitution written twice: a plain version for the rules, and `FastSubst`, which runs, with a proof that they agree | Everything |
| `Rules/` | 25,745 | 190 | The typing and equality rules as inductive definitions, and facts such as "substitution preserves typing". The running part decides whether one face implies another | Kernel, model and extraction proofs |
| `Kernel/` | 18,785 | 2,724 | The checker, its soundness proof, and a completeness proof | Every command |
| `Frontend/` (core) | 3,963 | 1,198 | Core syntax tree, resolver and declaration loop | Every command |
| `Frontend/Resolve/Link/` | 2,661 | 133 | Proof that modules checked apart, each over its imports' interfaces, fit together | `check-module`, `join`, the Bazel build |
| `Frontend/ObjectFile/` | 2,271 | 1,636 | The format of the files that a build stores for a module, and the commands' work on one module | `elaborate`, `check --core`, `check-module`, `join` |
| `Frontend/Surface/` | 30,023 | 15,034 | Surface parser, elaborator, tactics, validator, core printer ([map](elaborator.md#21-map-of-the-code)) | Every command |
| `Extract/` | 9,384 | 1,659 | From checked terms to `CoreIR`, its evaluator, JSON, and Lean output | `extract` |
| `CLI/` | 5,224 | 1,920 | Import loading, diagnostics, JSON, object files on disk, and the theorems about whole runs | Every command |
| `LSP/` | 5,986 | 1,250 | The server and proofs that its verdict matches `check` | Agents, through the Python tools |
| `Model/` | 53,170 | 0 | A model of the rules, which proves them consistent | The claim that accepted theorems can be trusted; the proof in `Bridge.lean` |
| `Bridge.lean` | 284 | 0 | Joins the model to extraction: the extracted value is the one the program means | The claim that extraction is correct from source to value |
| `Cost/`, `Cubical.lean` | 1,622 | 0 | Bounds on elaborator output size; the first prototype | No other part |
| `Audit.lean` | 4,400 | 0 | Pins theorem statements and the axioms they use | The gates |
| `Main.lean` | 758 | 673 | Flags, files and exit codes | |

Within the surface front end, the running lines are mostly the elaborator (`Elab` 3,557, `ElabIR` 2,299, `Unify` 1,737), tactics (`Tactic` 1,442, `RingNorm` 493, `Linarith` 373), the validator (1,302), the printer (626), and syntax and parsing (about 3,000).

Outside `Feijoa/` there are 15,734 lines of Lean tests, 25,102 lines of library source in 135 modules, and about 16,700 lines of scripts, shell tests and other tools.

## What each guarantee rests on

A pinned theorem brings along every lemma it uses. The sets below overlap, so they do not add up.

| Guarantee | Theorem | Lines of proof and definitions behind it |
| --- | --- | ---: |
| An accepted core signature follows the rules | `checkSig_sound` | 43,900 |
| An accepted file means what its source says, and follows the rules | `checkSurfaceFiles_sound` | 63,800 |
| The rules cannot prove `Empty` | `Model.consistency` | 54,900 |
| An extracted program computes the value the source denotes | `extractSurfaceFromFiles_semantic_adequacy` | 118,500 |
| The server's "ok" is sound | `handleRawMessage_checkedOk_sound` | 68,200 |
| Modules checked apart amount to one check of them all | `joinFiles_sound` | 59,400 |

The second and third together are the core claim: accepted files follow the rules, and the rules are consistent. They share only the syntax and the rules.

## Why a type former costs so much

The reduction behaviour of the theory is written three times: as rules (`Rules/Judgments.lean`), in the kernel's evaluator (`Kernel/Eval`), which the extractor uses too, and in the model's step relation (`Model/Step.lean`). The elaborator has an evaluator of its own as well (`eWhnf` in `Unify.lean`), which no proof relates to the rules. Substitution has its two versions on top of that. Each version is an independent object that proofs compare with another.

So a type former needs a case in every version and in every induction over terms or rules. The eliminator of suspensions, `suspRec`, is named in 74 files. Deleting a type former shrinks every later change to the kernel, which is worth more than its line count.

| Type former | Lines in declarations named after it, at least | Use in `lib/` |
| --- | ---: | --- |
| Quotients | 8,300 | One module uses the rules directly; 51 depend on it, the rationals and the reals among them |
| Pushouts | 6,200 | None |
| Truncation | 4,500 | 41 modules |
| `Glue` | 4,300 | `Prelude` and `Equiv`, which give univalence |
| Swan's `Id` | 4,000 | 4 modules, in `Foundations/Identity` and `SyntheticHomotopy` |
| Suspensions | 3,000 | None |
| Circle | 1,600 | None |
| Lists | 1,100 | 9 modules, and extraction uses them as data |

## What could go

"Freed" counts lines that nothing else needs once the part is gone: neither the binary nor another pinned theorem. It is an estimate, and no cut has been tried. Rows overlap and cannot be added. [Already gone](#already-gone) lists what was deleted before this measurement.

### Costs little to lose

| Candidate | Freed | Of those, run | What is lost |
| --- | ---: | ---: | --- |
| Proofs about the elaborator's internal form (`ElabIR/{Sound,HintSound,EmitSound,Mono}`) | 3,100 | 0 | Nothing about soundness, since elaborator output is checked anyway |
| Declarations nothing reaches | up to 2,100 | 0 | Nothing pinned. Check the tests first, and keep `LSP/CompleteWarm`, which is left unpinned on purpose. The largest are in `Model/Step` (236 lines) and `Syntax/Lvl` (190) |
| Bounds on elaborator output (`Cost/`) | 1,000 | 0 | Theorems that no command and no other proof uses |
| First prototype (`Cubical.lean`) and `Model/Presheaf.lean` | 300 | 0 | Two early experiments, which the kernel and the model replaced |
| Server completeness (`Complete`, `CompleteWarm`, `DeclSpan`, `CheckpointElab`) | 600 | 0 | The proof that the server accepts whatever `check` accepts. Most of those files also carry its soundness, which stays |
| `feijoa extract --lift-bool` | not measured | some | One example (`dynUA` in `examples/Univalence.fj`) and its tests |

### Costs a guarantee

| Candidate | Freed | Of those, run | What is lost |
| --- | ---: | ---: | --- |
| Kernel completeness (`Complete`, `CodeComplete`, `LitComplete`) | 4,600 | 0 | The proof that well-annotated terms are not wrongly rejected; the library and the tests would have to catch that |
| The proof that the matcher keeps bindings (`Binding/`) | 5,700 | 0 | The proof that a name in accepted core means the same binder as in the source. Name capture let false theorems through before it ([ADR-17](../decisions.md#adr-17-name-based-validation-with-explicit-binder-hygiene)). Do not drop it alone; [Names in core](#names-in-core) would make it unnecessary |
| The proof that separate checks fit together (`Resolve/Link`) | 4,900 | 0 | What lets the Bazel build check each module once |

### Changes what Feijoa is

| Candidate | Freed | Of those, run | What is lost |
| --- | ---: | ---: | --- |
| Suspensions as a primitive, derived from pushouts instead | at least 3,000 | about 50 | One computation rule holds as a path instead of exactly ([below](#suspensions-from-pushouts)) |
| Swan's `Id` | at least 4,000 | about 90 | An identity type whose `J` computes exactly. Four library modules would have to use paths |
| Circle, suspensions and pushouts | at least 10,800 | about 170 | `Ω¹(S¹) ≃ ℤ`, `π₂(S²) ≠ 0`, the Hopf examples, and synthetic homotopy theory in `lib/` |
| Extraction | 10,300 | 1,900 | Running checked programs, and `Bridge.lean` |
| The model and `Bridge.lean` | 50,600 | 0 | The consistency proof. `check` and its soundness theorem are untouched, but nothing would then rule out an inconsistent rule |
| `Bridge.lean` alone | 300 | 0 | The end-to-end meaning of extraction |

The tactics are not a candidate worth the trouble. `lib/` uses only `ring` and `linarith`, and the examples never use `refine`, `apply`, `split` or `cong`, but the short tactics are a few hundred lines together, and agents may use them while they work.

### Already gone

The owner chose both on 2026-12-26, and they were deleted on 2026-12-27. [ADR-27](../decisions/adr-27-no-core-text-format-no-disk-cache.md) records the reasons.

| Part | Freed, as estimated | Of those, run | What was lost |
| --- | ---: | ---: | --- |
| Core's text format: parser, grammar, `--v1-strict`, and the proof that printed core reads back the same | at most 10,600 | 1,660 | The independent recheck of the elaborator's output, and any proof that printed core means what was checked. The files in `lib/statements/`, which the core parser read, went at the same time ([#480](https://github.com/d2b4/feijoa/issues/480)) |
| Disk cache | 1,000 | 640 | `--cache-dir` and `--trust-cache`. The cache saved time only when it skipped checking: 11 s against 64 s for the whole library, with no soundness theorem for such a run |

Together they removed about 10,000 lines from `Feijoa/` and `Main.lean`.

### Should stay

- **The rules, the kernel's soundness proof, the elaborator and the validator.** They are what makes "accepted" mean something. The validator is what ties the core that was checked to the source that was written.
- **The model.** Every new rule costs a proof there, but it is the only proof that the rules are consistent, and without it the soundness of the checker would say much less.
- **`ring`, `linarith`, `structure`, `section`, quotients, truncation and `Glue`.** The library uses all of them.
- **The circle and pushouts.** The owner approved a plan on 2026-12-29 whose second stage is loop spaces and homotopy groups ([#561](https://github.com/d2b4/feijoa/issues/561)). In Quince, which `lib/` should replace ([vision](../vision.md#the-libraries)), 10 files name the circle and 31 name pushouts, mostly under `theories/SyntheticHomotopy`. An earlier version of this page asked whether these types should go.
- **The server.** Feijoa is written mainly by agents, and this is their fast loop.

## Names in core

**The detour.** Inside the elaborator a bound variable is a number, and in the kernel it is a number too. Between them, core is a tree with names (`CoreExpr`):

1. The elaborator prints its terms to names (`etmToCoreExpr`), and refuses if a name would then mean another binder.
2. The validator compares the named core with the named source.
3. The resolver (`Resolve/Elab`) looks each name up again and makes it a number.

Names were needed while core was a language that people could write. Since [ADR-27](../decisions/adr-27-no-core-text-format-no-disk-cache.md) nothing reads core text. Core is only printed, and a printer can choose names at the end.

**What it costs.**

- **Proof.** `Binding/`, `ElabIR/HintSound` and `ElabIR/EmitSound` prove that names keep their binders. Without them and the theorems pinned from them, 7,700 lines would go. Resolving names and its proofs are 1,800 lines more, of which looking up declarations would stay.
- **Rules by hand.** The validator needs a guard for each form in which only one side has a binder. The [table of guards](elaborator.md#binder-hygiene-defects-d4d5) is the hardest part of its specification to review.
- **Mistakes.** Name capture has caused defects `D4` and `D5` and the eight bugs of [#16](https://github.com/d2b4/feijoa/issues/16), four of which let a false theorem check.
- **Correct programs that are refused.** This theorem fails with `NAME_CAPTURE`, and passes if the second `a` is called `b`:

  ```text
  theorem g (a : Bool) : Pi (b : Bool) -> Path Bool a a :=
    let y := a in fun (a : Bool) => <i> y
  ```

**The proposal.** Give core numbers for its bound variables, and keep the author's names beside the binders for printing. References to declarations stay qualified names, so object files stay independent of each other. The validator then carries a list that says which number each source name stands for. A one-sided binder shifts the numbers and cannot capture anything, so its guard goes away.

**What is known about it.** ADR-17 weighed this as "validate resolved terms", and chose names because numbers needed a second resolver, whose correctness would have had to be proved. That reason is weaker now: the list in the validator does that work, and core no longer has a text form. ADR-17 also says that one more capture found by a review would count as evidence for this alternative, and the eight bugs of #16 were found after it. The answer then was to keep names and write the proof in `Binding/`.

**What is not known.** Nobody has tried it. It changes `SurfaceMatches` and `ElaboratesDecl`, which say what Feijoa promises, so the changed statements need the [review for changed statements](../statement-review-guidelines.md). The validator's soundness proof, the proof about separate checks, the format of core files and the tests' reader of core text change too. The hardest case is probably a `let` that is replaced by its value: the value then stands under more binders than where it was written, so the relation must shift it. A trial should start there, with `fun`, application, `let` and `match` on `Nat` only, and stop if the new relation is not clearly shorter than the old one for those forms.

## Suspensions from pushouts

A suspension of `A` is the pushout of `Unit` and `Unit` over `A`. Quince defines it that way (`theories/Hierarchy/Suspension.v`). `examples/surface/Pushout.fj` proves that the two are equivalent, and this can replace the primitive type:

```text
def Sus.{u} (A : U u) : U u := Pushout Unit Unit A (fun _ => tt) (fun _ => tt)
```

A trial on 2026-12-29 defined the points, the meridian and the recursor this way ([log](../research-log/2026-12-29-design-review.md)). The recursor computes exactly on both points and on the meridian. Coercion computes exactly on the points. It does not compute exactly on the meridian: for the primitive type `coeSusp` of `merid a j` equals `merid (coe a) j` by reflexivity. For the pushout Feijoa refuses that proof, and a path between the two sides has a one-line proof.

So the primitive buys one exact equation, at a price of at least 3,000 lines and a case in every proof about the rules. The circle is different. The suspension of `Bool` is equivalent to it, but has two meridians instead of one loop, so the exact rule for `loop` would be lost, and the winding numbers in `examples/Circle.fj` compute by that rule. Keep the circle.

## Recommendation

In this order:

1. **Try core with numbers.** It would shorten the trusted specification, rule out by construction a kind of bug that has let false theorems check, and accept more programs. Do a small trial first, and write an ADR if it succeeds.
2. **Delete what costs little to lose:** the proofs about `ElabIR`, `Cost/`, `Cubical.lean`, `Model/Presheaf.lean` and the declarations nothing reaches, about 6,000 lines together. If the trial succeeds, two of the `ElabIR` files go in any case.
3. **Decide on suspensions before stage 2 of the library plan.** Library files written over the primitive would have to change later. Only the owner decides which types are built in.
4. **Leave the rest.** The model, the kernel's soundness and the separate checks are large, but each carries a guarantee that nothing else gives.

These are recommendations. The only deletions decided so far are the two under [Already gone](#already-gone).

## How the numbers were measured

- **Scripts:** [`Dump.lean` and `measure.py`](../experiments/design-review/measure.py) compute the numbers about dependencies in a minute. The [log entry](../research-log/2026-12-29-design-review.md) says how to run them.
- **Dependencies** come from the compiled `.olean` files of `Feijoa`, `Feijoa.Audit` and `Main`: 41,794 constants, each with the constants its type and body mention.
- **Lines** come from each declaration's source range. The ranges cover 161,167 lines of `Feijoa/` and `Main.lean` without `Audit.lean`; blank lines, module comments and headers make up the rest. The "Lines" column of the parts table counts whole files.
- **Runs** means reachable from `Main` without passing through a theorem. It includes some proofs written inside definitions.
- **Freed** means no longer reachable from `Main`, or from any pinned name that stays. For a type former and for extraction, a pinned theorem that uses the part counts as lost. For the other rows, only the theorems about the part itself do.
- **Type former lines** count declarations whose names mention the former. They leave out its cases inside shared proofs, so they are lower bounds. The version of 2026-12-25 also counted whole files, so its figures were larger.
- **Library use** was counted in the sources of all 135 modules, and Quince's in its 3,566 `.v` files at `2646818`.
- **Not measured:** what an agent uses during a session and then deletes, build time per part, and whether any cut compiles. Each cut needs a trial branch.
