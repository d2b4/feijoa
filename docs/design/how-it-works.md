# How Feijoa Works, and What Could Go

This is a short account of the code as it stands, written so that the owner can choose which parts to delete. It follows the implementation, not the older design notes. The numbers were measured on 2026-12-25 at commit `e1bfae0` and are not kept up to date; [How the numbers were measured](#how-the-numbers-were-measured) says how to read them. Issue: [#449](https://github.com/d2b4/feijoa/issues/449).

The [specification](specification.md) says what each component promises, and [quality goals](quality-goals.md) says how well each promise is kept. This document uses the names in the code: `V2` is the [surface language](../terminology.md#surface-language-and-core-language) that authors write, and `V1` is the text form of the core language it is translated into.

## What stands out

- **Most of the code is proof.** `Feijoa/` and `Main.lean` hold about 181,800 lines of Lean. About 29,400 of them run in the `feijoa` binary. The rest states and proves things about those lines.
- **There is almost no dead code.** Only about 3,100 lines are reached by neither the binary nor a theorem pinned in `Feijoa/Audit.lean`. Making the code much smaller means giving up a feature or a theorem.
- **The largest part is the consistency proof.** `Feijoa/Model/` is 53,100 lines. The checker's soundness theorem says that accepted files follow the rules, and the model proves that the rules cannot prove `Empty`. Trusting an accepted theorem takes both. Like most of Feijoa it is proof, so it does its work when Feijoa is built, not when a command runs.
- **Each type former is paid for in every layer.** The circle, suspensions and pushouts take at least 14,800 lines between them. No module of `lib/` uses any of the three.
- **Two pipelines share one kernel.** V1, the explicit language, is both a source language and the form that V2 elaborates into. The second role is essential. The first is not a goal: the owner decided on 2026-12-26 that V1 need not exist as a language of its own.

## What happens to a file

```mermaid
flowchart TD
    Src["V2 .fj sources"] --> Load["Load: lex, parse, expand structures and sections, order imports"]
    Load --> Elab["Elaborate: fill implicits, run tactics (untrusted)"]
    Elab --> V1["V1 syntax tree, every argument written out"]
    V1 --> Val["Validate: does the V1 say what the V2 said?"]
    Load --> Val
    Val --> Res["Resolve: names to core terms with de Bruijn indices"]
    Res --> Ker["Kernel: check the core term"]
    Ker --> Sig["Checked signature, with each declaration's axioms"]
    Sig --> Rep["check: report"]
    Sig --> Ext["extract: remove the cubical parts, make CoreIR"]
    Ext --> Run["--run: evaluate now"]
    Ext --> Lean["emit a standalone Lean program"]
```

**`feijoa check`** runs `V2.checkV2CharModules` (`Feijoa/Frontend/V2/Lower/Defs.lean`):

1. **Load.** The parser reads the file and its imports. It expands `structure` and `section` as it goes, so later steps see only plain declarations.
2. **Elaborate.** For each declaration, the elaborator creates unknowns for the missing arguments, solves them by unification, and runs the tactics. The result is a V1 declaration with nothing left implicit. No proof covers this step, because the next two check its output.
3. **Validate.** The validator compares the V1 with the V2 source. It compares every statement, and the body of every `def`. It does not compare the body of a `theorem`, since any proof the kernel accepts will do.
4. **Resolve.** Names become numbered references into the signature and the local context.
5. **Check.** The kernel checks types in two directions, inferring some and checking the rest. It compares terms by reducing them step by step to weak-head form. It splits on the open faces of the cube when the context has any. *Fuel* limits the depth of recursion; running out is its own outcome, never a type error.

`--v1-strict` replaces steps 1 to 3 with the V1 parser. `--emit-v1` prints the result of step 2. `--goals` stops at the open holes.

**`feijoa elaborate`** does steps 1 and 2 for one module, and writes two files: the module's core, and an *interface file* with what a module that imports it needs. It reads its imports' interface files instead of their sources. **`feijoa check --core`** takes the core from such files instead of doing step 2, and then runs steps 3 to 5 on every module as usual. The design is in [object-files.md](object-files.md).

**`feijoa extract`** first runs the same check. It rejects an entry that depends on an axiom, normalizes the types, erases paths, and evaluates the cubical operations away. If one is left that depends on run-time data, it fails with `LIVE_CUBICAL_OP`. What remains is `CoreIR`, a small typed language of functions, pairs, sums, naturals and lists. `--run` evaluates it inside the binary. Otherwise `EmitLean` prints a Lean program to compile.

**`feijoa lsp`** keeps checked modules and declarations in memory. After an edit it elaborates, validates and checks only from the first changed declaration on. The Python tools `feijoa-lsp-ctl` and `feijoa-mcp` are thin clients of it, and they are how an agent gets fast answers.

## The parts

"Runs" counts the lines that the `feijoa` binary can reach. A zero there means that a part is proof or specification, not that it is unused.

| Part | Lines | Runs | What it does | What needs it |
| --- | ---: | ---: | --- | --- |
| `Syntax/` | 12,321 | 3,169 | Core terms, levels, faces, and substitution written twice: a plain version for the rules, and `FastSubst`, which runs, with a proof that they agree | Everything |
| `Rules/` | 24,090 | 195 | The typing and equality rules as inductive definitions, and facts such as "substitution preserves typing". The running part decides whether one face implies another | Kernel, model and extraction proofs |
| `Kernel/` | 17,760 | 2,482 | The checker, its soundness proof, and a completeness proof | Every command |
| `Frontend/` (V1) | 7,527 | 2,241 | V1 syntax tree, resolver and declaration loop; also the V1 text parser and its grammar | Every command needs the first three |
| `Frontend/V2/` | 33,992 | 15,155 | V2 parser, elaborator, tactics, validator, V1 printer | Every command except `--v1-strict` |
| `Extract/` | 12,605 | 1,964 | From checked terms to `CoreIR`, its evaluator, JSON, and Lean output | `extract` |
| `CLI/` | 5,546 | 2,108 | Import loading, diagnostics, JSON, disk cache, and the theorems about whole runs | `check`, `extract`; the server uses its JSON |
| `LSP/` | 5,981 | 1,252 | The server and proofs that its verdict matches `check` | Agents, through the Python tools |
| `Model/` | 53,127 | 0 | A model of the rules, which proves them consistent | The claim that accepted theorems can be trusted; the proofs in `Bridge/` |
| `Bridge/` | 1,776 | 0 | Joins the model to extraction: the extracted value is the one the program means | The claim that extraction is correct from source to value |
| `Cost/`, `Cubical.lean` | 1,622 | 0 | Bounds on elaborator output size; the first prototype | No other part |
| `Audit.lean` | 4,180 | 0 | Pins theorem statements and the axioms they use | The gates |
| `Main.lean` | 930 | 840 | Flags, files and exit codes | |

The table was counted before object files were added. `Frontend/ObjectFile/` (1,147 lines) has their format and the separate elaboration of a module, and `CLI/ObjectFiles.lean` (148 lines) reads and writes them. `elaborate` and `check --core` need both.

Within V2, the running lines are mostly the elaborator (`Elab` 3,603, `ElabIR` 2,531, `Unify` 1,721), tactics (`Tactic` 1,442, `RingNorm` 493, `Linarith` 371), the validator (1,271), and syntax and parsing (about 2,500).

Outside `Feijoa/` there are 13,657 lines of Lean tests, 16,927 lines of library source in 85 modules, and about 14,500 lines of scripts, shell tests and Python tools.

## What each guarantee rests on

A pinned theorem brings along every lemma it uses. The sets below overlap, so they do not add up.

| Guarantee | Theorem | Lines of proof and definitions behind it |
| --- | --- | ---: |
| An accepted core signature follows the rules | `checkSig_sound` | 42,200 |
| An accepted V2 file means what its source says, and follows the rules | `checkV2Files_sound` | 61,900 |
| The rules cannot prove `Empty` | `Model.consistency` | 54,900 |
| An extracted program computes the value the source denotes | `extractV2FromFiles_semantic_adequacy` | 120,200 |
| The server's "ok" is sound | `handleRawMessage_checkedOk_sound` | 66,300 |

The second and third together are the core claim: accepted files follow the rules, and the rules are consistent. They share only the syntax and the rules.

## Why a type former costs so much

The reduction behaviour of the theory is written four times: as rules (`Rules/Judgments.lean`), in the kernel's reducer (`Kernel/Eval`), in the extraction reducer (`Extract/Reduce`), and in the model's step relation (`Model/Step.lean`). Substitution has its two versions on top of that. Each version is an independent object that proofs compare with another.

So a type former needs a case in every version and in every induction over terms or rules. The eliminator of suspensions, `suspRec`, is named in 73 files. Deleting a type former shrinks every later change to the kernel, which is worth more than its line count.

| Type former | Lines in declarations that name it, at least | Use in `lib/` |
| --- | ---: | --- |
| Quotients | 10,900 | One module uses the rules directly; 25 files depend on it, the rationals among them |
| Pushouts | 8,500 | None |
| Swan's `Id` | 5,200 | 4 files, all in `Foundations/Identity` and `SyntheticHomotopy` |
| `Glue` | 5,200 | `Prelude` and `Equiv`, which give univalence |
| Suspensions | 4,400 | None |
| Truncation | 4,300 | 31 files or more |
| Circle | 2,000 | None |
| Lists | 1,400 | None, but extraction uses them as data |

## What could go

"Freed" counts lines that nothing else needs once the part is gone: neither the binary nor a pinned theorem that does not use the part. It is an estimate. Rows overlap and cannot be added.

### Costs little to lose

| Candidate | Freed | Of those, run | What is lost |
| --- | ---: | ---: | --- |
| Prototype (`Cubical.lean`) and `Cost/` | 1,200 | 0 | Bounds that no command relies on |
| Declarations nothing reaches | up to 3,100 | 0 | Nothing pinned; check the tests first |
| Proof that printing V1 and reading it back gives the same program | 3,900 | 0 | The library gate still rechecks the printed V1 of every module. This proof uses the V1 text parser, so it is also counted in the V1 row below and goes if that parser goes |
| Proofs about the elaborator's internal form (`ElabIR/{Sound,HintSound,EmitSound,Mono}`) | 3,100 | 0 | Nothing about soundness, since elaborator output is checked anyway |
| Kernel completeness (`Complete`, `CodeComplete`, `LitComplete`) | 4,500 | 0 | The proof that well-annotated terms are not wrongly rejected; tests would have to catch that |
| Server completeness (`Complete`, `CompleteWarm`, `DeclSpan`, `CheckpointElab`) | 2,200 | 0 | The proof that the server accepts whatever `check` accepts; its soundness stays |
| Disk cache | 1,000 | 640 | `--cache-dir` and `--trust-cache` (measurements below) |
| Tactics that `lib/` never uses | about 300, more with `rewrite` | all | `intro`, `exact`, `refine`, `apply`, `split`, `cases`, `induction`, `rewrite` and the path tactics. `lib/` runs only `linarith` (102 times) and `ring` (61). Agents may use the others while working, which nothing records |

**The disk cache saves time only when it skips checking.** With `--cache-dir` alone, every file is still checked and the cache is only written:

| Run, one machine | Plain | `--cache-dir` | With `--trust-cache` |
| --- | ---: | ---: | ---: |
| `RationalsOrderedField`, 25 modules, 3 runs | 1.1 s | 1.4 s | 0.4 s |
| `Lib`, 85 modules, 1 run plain and cached, 2 trusted | 64 s | 76 s | 11 s |

No soundness theorem covers a trusted run. The server already keeps checked modules in memory, but only while it is running.

### Changes what Feijoa is

| Candidate | Freed | Of those, run | What is lost |
| --- | ---: | ---: | --- |
| Circle, suspensions and pushouts | at least 14,800 | not measured | `Ω¹(S¹) ≃ ℤ`, `π₂(S²) ≠ 0`, the Hopf examples, and the circle's proof that identity proofs are not unique |
| V1 as a source language (text parser, grammar, `--v1-strict`) | at most 10,600 | 1,660 | The independent recheck of V2 output, and the check of the 84 reviewed statement snapshots in `lib/statements/`, which are V1 files. The library gate runs both, so the snapshots need a replacement first. The V1 syntax tree, resolver and kernel stay |
| Extraction | 13,900 | 2,180 | Running checked programs, and `Bridge/` |
| Only the Lean program output of extraction | 1,050 | 250 | Native binaries; `extract --run` still works |
| The model and `Bridge/` | 52,300 | 0 | The consistency proof. `check` and its soundness theorem are untouched, but nothing would then rule out an inconsistent rule |
| `Bridge/` alone | 1,750 | 0 | The end-to-end meaning of extraction |

**V1 no longer has to be kept as a language.** The owner decided this on 2026-12-26: everything that uses Feijoa changes together with it, so no outside user or language depends on V1 staying stable. That removes the reason to protect the V1 text form for its own sake. What still argues for it is the gate work in the table. The decision does not ask for a deletion.

A middle course for the first row keeps pushouts only. `examples/v2/Pushout.fj` proves that a suspension and the circle are each equivalent to a pushout. The computation rules of the circle and suspensions would then need restating through pushouts.

### Should stay

- **The rules, the kernel's soundness proof, the V2 elaborator and the validator.** They are what makes "accepted" mean something. The validator is what ties the V1 that was checked to the V2 that was written.
- **`ring`, `linarith`, `structure`, `section`, quotients, truncation and `Glue`.** The library uses all of them.
- **The server.** Feijoa is written mainly by agents, and this is their fast loop.

## Recommendation

Decide on the circle, suspensions and pushouts first. It is the largest cut that no library module would notice, and the only one that makes every later kernel, model and extraction change smaller. The price is Feijoa's showcase homotopy results, so it is a question about what Feijoa is for.

Check Quince before cutting them. The owner decided on 2026-12-26 that `lib/` should eventually replace Quince ([vision](../vision.md#the-libraries)), and the [rule sheet](rule-sheet.md) gives synthetic homotopy theory at Quince's scale as a reason for adding pushouts. "No use in `lib/`" describes only the files ported so far. Whether Quince's remaining files use these types was not checked here.

Whatever that answer is, the proofs about output that is checked anyway (V1 printing and `ElabIR`) are the safest next cut: together about 7,000 lines, with no effect on soundness. The prototype, `Cost/` and the disk cache can go with them if nobody relies on trusted runs.

Keep the model. Every new rule costs a proof there, but it is the only proof that the rules are consistent, and without it the soundness of the checker would say much less.

V1's text form is the next candidate after that, now that V1 is not a goal in itself. It needs a new way to keep and check the statement snapshots first.

These are recommendations. Nothing has been deleted, and the only decision so far is that V1 need not be a language of its own.

## How the numbers were measured

- **Dependencies** come from the compiled `.olean` files of `Feijoa`, `Feijoa.Audit` and `Main`: 43,028 constants, each with the constants its type and body mention.
- **Lines** come from each declaration's source range. The ranges cover 166,304 of the 177,451 lines measured; blank lines, module comments and headers make up the rest. The "Lines" column of the parts table counts whole files.
- **Runs** means reachable from `Main` without passing through a theorem. It includes some proofs written inside definitions.
- **Freed** means no longer reachable from `Main`, or from any of the 420 names pinned in `Feijoa/Audit.lean` whose proof does not use the part. A theorem that uses the part for one small lemma counts as lost, so a row can overstate what must go. The V1 row does.
- **Type former lines** count declarations and files named after the former. They leave out its cases inside shared proofs, so they are lower bounds.
- **Library use** was counted in the sources and in the emitted V1 of all 85 modules (1,801 declarations).
- **Not measured:** what an agent uses during a session and then deletes, build time per part, and whether any cut compiles. Each cut needs a trial branch.
