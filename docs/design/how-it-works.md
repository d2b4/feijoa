# How Feijoa Works, and What Could Go

This is a short account of the code as it stands, written so that the sponsor can choose which parts to delete. It follows the implementation, not the older design notes. The numbers were measured on 2026-12-29 at commit `12fd15f` and are not kept up to date. The text about core was updated on 2026-12-30, when core got numbered variables, and the text about suspensions on the day their built-in type was removed. [How the numbers were measured](#how-the-numbers-were-measured) says how to read them. An earlier version measured commit `e1bfae0` on 2026-12-25 ([#449](https://github.com/d2b4/feijoa/issues/449)), and two of the parts it listed are [already gone](#already-gone).

The [specification](specification.md) says what each component promises, and [quality goals](quality-goals.md) says how well each promise is kept. Authors write the *surface language*, and Feijoa translates it into the *core language* ([terminology](../terminology.md#surface-language-and-core-language)).

## What stands out

- **Most of the code is proof.** `Feijoa/` and `Main.lean` hold about 177,500 lines of Lean. About 29,500 of them run in the `feijoa` binary. The rest states and proves things about those lines.
- **There is almost no dead code.** Only about 2,100 lines are reached by neither the binary nor a theorem pinned in `Feijoa/Audit.lean`. Making the code much smaller means giving up a feature or a theorem.
- **The largest part is the consistency proof.** `Feijoa/Model/` is 53,200 lines. The checker's soundness theorem says that accepted files follow the rules, and the model proves that the rules cannot prove `Empty`. Trusting an accepted theorem takes both. Like most of Feijoa it is proof, so it does its work when Feijoa is built, not when a command runs.
- **Each type former is paid for in every layer.** When this was measured, the circle, suspensions and pushouts took at least 10,800 lines between them. Suspensions are [gone since](#suspensions-from-pushouts). No module of `lib/` used any of the three, but the approved plan for the library reaches loop spaces next.
- **Core has numbered variables since 2026-12-30.** Before, the elaborator turned its numbers into names, and the resolver turned the names back into numbers. About 7,700 lines proved that nothing went wrong on the way. They had no use any more and [are gone](#already-gone). [Names in core](#names-in-core) has the reasons.
- **There is one pipeline.** Core, the explicit language, is only the form that surface files elaborate into. Feijoa can print it but not read it. Until 2026-12-27 core was also a source language with its own parser.

## What happens to a file

```mermaid
flowchart TD
    Src["Surface .fj sources"] --> Load["Load: lex, parse, expand structures and sections, order imports"]
    Load --> Elab["Elaborate: fill implicits, run tactics (untrusted)"]
    Elab --> Core["Core syntax tree, every argument written out"]
    Core --> Val["Validate: does the core say what the source said?"]
    Load --> Val
    Val --> Res["Resolve: declaration names to numbers, and no holes"]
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
4. **Resolve.** The names of declarations and level parameters become numbers. A variable is a number already, and the resolver tests that a binder binds it. A term with a hole that the elaborator left open is refused.
5. **Check.** The kernel checks types in two directions, inferring some and checking the rest. It compares terms by reducing them step by step to weak-head form. It splits on the open faces of the cube when the context has any. *Fuel* limits the depth of recursion; running out is its own outcome, never a type error.

`--emit-core` prints the result of step 2. `--goals` stops at the open holes.

**`feijoa elaborate`** does steps 1 and 2 for one module, and writes two files: the module's core, and an *interface file* with what a module that imports it needs. It reads its imports' interface files instead of their sources. With `--statements` it skips the proofs and writes only the interface file, so that work on importers can start before the proofs are elaborated. **`feijoa check --core`** takes the core from such files instead of doing step 2, and then runs steps 3 to 5 on every module as usual. **`feijoa check-module`** runs them on one module alone, over what the checks of its imports wrote, and **`feijoa join`** tests that such checks fit together. The Bazel build uses these two. The design is in [object-files.md](object-files.md).

**`feijoa extract`** first runs steps 1 to 5, as `feijoa check` does. It rejects an entry that depends on an axiom, normalizes the types, erases paths, and evaluates the cubical operations away. If one is left that depends on run-time data, it fails with `LIVE_CUBICAL_OP`. What remains is `CoreIR`, a small typed language of functions, pairs, sums, naturals and lists. `--run` evaluates it inside the binary. Otherwise `EmitLean` prints a Lean program to compile.

**`feijoa lsp`** keeps checked modules and declarations in memory. After an edit it elaborates, validates and checks only from the first changed declaration on. After an edit to an import it validates and checks all imports again, but elaborates only what [the edit can affect](object-files.md#the-agent-server). For the first check it takes the elaborations of the imports from the files of the [Bazel build](object-files.md#step-2-read-the-files-that-bazel-made), if there are any that fit. The Python tools `feijoa-lsp-ctl` and `feijoa-mcp` are thin clients of it, and they are how an agent gets fast answers.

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
| `Cost/` | 1,432 | 0 | Bounds on elaborator output size | No other part |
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

The reduction behaviour of the theory is written three times: as rules (`Rules/Judgments.lean`), in the kernel's evaluator (`Kernel/Eval`), which the extractor uses too, and in the model's step relation (`Model/Step.lean`). The elaborator has an evaluator of its own as well (`eWhnf` in `Unify.lean`), which no proof relates to the rules. Substitution has its two versions on top of that. The kernel's evaluator is in two parts: `Kernel/Eval/Base.lean` has all rules and substitutes, and `Kernel/Eval/Shared`, the one that runs, repeats only the rules whose work it [shares](shared-evaluation.md). Each version is an independent object that proofs compare with another.

So a type former needs a case in every version and in every induction over terms or rules. The eliminator of suspensions, `suspRec`, was named in 74 files. Deleting a type former shrinks every later change to the kernel, which is worth more than its line count.

| Type former | Lines in declarations named after it, at least | Use in `lib/` |
| --- | ---: | --- |
| Quotients | 8,300 | One module uses the rules directly; 51 depend on it, the rationals and the reals among them |
| Pushouts | 6,200 | None |
| Truncation | 4,500 | 41 modules |
| `Glue` | 4,300 | `Prelude` and `Equiv`, which give univalence |
| Swan's `Id` | 4,000 | 4 modules, in `Foundations/Identity` and `SyntheticHomotopy` |
| Suspensions, now removed | 3,000 | None |
| Circle | 1,600 | None |
| Lists | 1,100 | 9 modules, and extraction uses them as data |

## What could go

"Freed" counts lines that nothing else needs once the part is gone: neither the binary nor another pinned theorem. It is an estimate. The one cut tried so far freed less than its estimate ([log](../research-log/2026-12-29-deleting-unused-proofs.md)). Rows overlap and cannot be added. [Already gone](#already-gone) lists what was deleted.

### Costs little to lose

| Candidate | Freed | Of those, run | What is lost |
| --- | ---: | ---: | --- |
| Proofs about the elaborator's internal form (`ElabIR/{Sound,Mono}`) | 1,200 | 0 | Nothing about soundness, since elaborator output is checked anyway. They stay for now ([why](#kept-after-a-second-look)) |
| Bounds on elaborator output (`Cost/`) | 1,000 | 0 | Theorems that no command and no other proof uses. They stay by the sponsor's decision ([why](#kept-after-a-second-look)) |
| Server completeness (`Complete`, `CompleteWarm`, `DeclSpan`, `CheckpointElab`) | 600 | 0 | The proof that the server accepts whatever `check` accepts. Most of those files also carry its soundness, which stays |
| `feijoa extract --lift-bool` | not measured | some | One example (`dynUA` in `examples/Univalence.fj`) and its tests |

### Costs a guarantee

| Candidate | Freed | Of those, run | What is lost |
| --- | ---: | ---: | --- |
| Kernel completeness (`Complete`, `CodeComplete`, `LitComplete`) | 4,600 | 0 | The proof that well-annotated terms are not wrongly rejected; the library and the tests would have to catch that |
| The proof that separate checks fit together (`Resolve/Link`) | 4,900 | 0 | What lets the Bazel build check each module once |

### Changes what Feijoa is

| Candidate | Freed | Of those, run | What is lost |
| --- | ---: | ---: | --- |
| Swan's `Id` | at least 4,000 | about 90 | An identity type whose `J` computes exactly. Four library modules would have to use paths |
| Circle, suspensions and pushouts | at least 10,800 | about 170 | `Ω¹(S¹) ≃ ℤ`, `π₂(S²) ≠ 0`, the Hopf examples, and synthetic homotopy theory in `lib/` |
| Extraction | 10,300 | 1,900 | Running checked programs, and `Bridge.lean` |
| The model and `Bridge.lean` | 50,600 | 0 | The consistency proof. `check` and its soundness theorem are untouched, but nothing would then rule out an inconsistent rule |
| `Bridge.lean` alone | 300 | 0 | The end-to-end meaning of extraction |

The tactics are not a candidate worth the trouble. `lib/` uses only `ring` and `linarith`, and the examples never use `refine`, `apply`, `split` or `cong`, but the short tactics are a few hundred lines together, and agents may use them while they work.

### Already gone

The sponsor chose the first two on 2026-12-26, and they were deleted on 2026-12-27. [ADR-27](../decisions/adr-27-no-core-text-format-no-disk-cache.md) records the reasons.

| Part | Freed, as estimated | Of those, run | What was lost |
| --- | ---: | ---: | --- |
| Core's text format: parser, grammar, `--v1-strict`, and the proof that printed core reads back the same | at most 10,600 | 1,660 | The independent recheck of the elaborator's output, and any proof that printed core means what was checked. The files in `lib/statements/`, which the core parser read, went at the same time ([#480](https://github.com/d2b4/feijoa/issues/480)) |
| Disk cache | 1,000 | 640 | `--cache-dir` and `--trust-cache`. The cache saved time only when it skipped checking: 11 s against 64 s for the whole library, with no soundness theorem for such a run |
| First prototype (`Cubical.lean`), a first sketch of the model (`Model/Presheaf.lean`), and declarations that nothing reached | 1,250 | 0 | Four pinned theorems, about the prototype and the sketch only. Deleted on 2026-12-29 ([log](../research-log/2026-12-29-deleting-unused-proofs.md)) |
| The rules for core with names (`Validate/{Defs,Sound}`), the proof that they keep bindings (`Binding/`), and the step that gave core names (`etmToCoreExpr`, `ElabIR/{EmitSound,HintSound}`) | 11,700 | 0 | Nothing used them since core has numbers. The new rules look a name up in the list of the author's binders, and nine theorems say that core matches nothing but what the list holds ([elaborator.md](elaborator.md#binder-hygiene-defects-d4d5)). Deleted on 2026-12-30 ([log](../research-log/2026-12-30-old-core-rules-removed.md)) |

The first two together removed about 10,000 lines from `Feijoa/` and `Main.lean`.

### Kept after a second look

An earlier version of this page recommended deleting these two as well.

- **`Cost/`.** [ADR-25](../decisions/adr-25-retire-monadtick.md) records the sponsor's decision of 2026-12-19 that the proofs about the size of the elaborator's output stay. The recommendation had missed it.
- **The theorems about `ElabIR`.** The code that they describe is still there, and no promise mentions them. The [guidelines for changed statements](../statement-review-guidelines.md#theorems-about-feijoa-itself) call the removal of such a theorem a weakening, and refuse it unless the theorem is too restrictive, which these are not. Those about giving core names (`EmitSound`, `HintSound`) went with the code that they described when core got numbers.

### Should stay

- **The rules, the kernel's soundness proof, the elaborator and the validator.** They are what makes "accepted" mean something. The validator is what ties the core that was checked to the source that was written.
- **The model.** Every new rule costs a proof there, but it is the only proof that the rules are consistent, and without it the soundness of the checker would say much less.
- **`ring`, `linarith`, `structure`, `section`, quotients, truncation and `Glue`.** The library uses all of them.
- **The circle and pushouts.** The sponsor approved a plan on 2026-12-29 whose second stage is loop spaces and homotopy groups ([#561](https://github.com/d2b4/feijoa/issues/561)). In Quince, which `lib/` should replace ([vision](../vision.md#the-libraries)), 10 files name the circle and 31 name pushouts, mostly under `theories/SyntheticHomotopy`. An earlier version of this page asked whether these types should go.
- **The server.** Feijoa is written mainly by agents, and this is their fast loop.

## Names in core

**This is built,** since 2026-12-30 ([ADR-31](../decisions/adr-31-numbered-core-variables.md)). Core is now the elaborator's own type `ETm`. The rest of this section is the case for the change as it was made the day before, so "today" in it means 2026-12-29.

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

**What other systems do.** The five provers for dependent types that we looked at all store a bound variable in core as a number, and keep the author's name on the binder. We read these source files on 2026-12-29:

| System | A bound variable in core | From text to core | From core to text | `let` in core |
| --- | --- | --- | --- | --- |
| [Rocq](../bibliography.md#rocq) | a number ([`Rel`](https://github.com/rocq-prover/rocq/blob/3e800ca/kernel/constr.mli#L242)) | names are resolved in a [stage between the text and core](https://github.com/rocq-prover/rocq/blob/3e800ca/pretyping/glob_term.mli) | [numbers become names](https://github.com/rocq-prover/rocq/blob/3e800ca/pretyping/detyping.mli), and names in use are avoided | yes |
| [Lean 4](../bibliography.md#lean-4) | a number ([`bvar`](https://github.com/leanprover/lean4/blob/54c9df4/src/Lean/Expr.lean#L338)); a unique identifier while its body is being worked on | [during elaboration](https://github.com/leanprover/lean4/blob/54c9df4/src/Lean/Elab/Term/TermElabM.lean#L1907) | an [unused name](https://github.com/leanprover/lean4/blob/54c9df4/src/Lean/PrettyPrinter/Delaborator/Basic.lean#L286) is chosen | yes |
| [Agda](../bibliography.md#agda-core-language) | a number ([`Var`](https://github.com/agda/agda/blob/153f16c/src/full/Agda/Syntax/Internal.hs)) | names are resolved in a [scope check](https://github.com/agda/agda/blob/153f16c/src/full/Agda/Syntax/Abstract.hs) before type checking | a [name that nothing shadows](https://github.com/agda/agda/blob/153f16c/src/full/Agda/Syntax/Translation/AbstractToConcrete.hs) is chosen | [no](https://github.com/agda/agda/blob/153f16c/doc/user-manual/language/let-and-where.lagda.rst): it is replaced by its value, as in Feijoa |
| [Idris 2](../bibliography.md#idris-2) | a number, with a [proof of which name in scope it stands for](https://github.com/idris-lang/Idris2/blob/8a3ddca/src/Core/TT/Var.idr) | not looked at | not looked at | yes |
| [cooltt](../bibliography.md#cooltt) | a number ([`Var`](https://github.com/RedPRL/cooltt/blob/b39bf29/src/core/SyntaxData.ml)) | [during elaboration](https://github.com/RedPRL/cooltt/blob/b39bf29/src/core/RefineEnv.ml#L61) | names are chosen while printing | yes |
| [HOL Light](../bibliography.md#harrison-2006), not a dependent type theory | a name, and [substitution renames binders](https://github.com/jrh13/hol-light/blob/c5a0d88/fusion.ml#L350) to avoid capture | not looked at | not looked at | no |

[Charguéraud](../bibliography.md#charguéraud-2012) traces this use of numbers through Coq, LEGO, Isabelle and HOL 4 back to implementations of the 1980s (§8.1), and gives the reason: terms that differ only in names become the same term, so nothing has to be renamed. The cost is that numbers shift when a term moves under a binder (§2.3). [Harrison](../bibliography.md#harrison-2006), the author of HOL Light, reports that almost all implementation bugs in it and in other versions of HOL "have involved variable renaming" (§3). Feijoa's record is the same: `D4`, `D5` and #16.

What Feijoa adds is the check of finished core against the author's text. [Pollack](../bibliography.md#pollack-1998) gives the reason for wanting one: if we do not understand how the text and the checker's own representation are related, "nothing the proof checker says can be believed" (§3.1). We found no such check in the files we read for these provers, and did not search their other files for one. The nearest match is in [MetaRocq](../bibliography.md#metarocq). It proves that a program with numbers and its version with names evaluate alike (`eval_to_eval_named_full`), and the relation [`represents`](https://github.com/MetaRocq/metarocq/blob/2301883/theories/Erasure/EWcbvEvalNamed.v#L309) says when a named program and a numbered one are the same. It carries a list of the names in scope, in which the position of a name is its number, and an environment that maps other names to values.

**The proposal.** Use the standard design, and adapt MetaRocq's relation:

- **Adopt:** numbers for the bound variables of core, the author's names beside the binders, and names chosen again when core is printed. A name that would clash is changed, as Rocq, Lean and Agda do, where Feijoa now refuses the program. References to declarations stay qualified names, so object files stay independent of each other.
- **Adapt:** the validator carries a list that says which number each source name stands for, as `represents` does. A one-sided binder shifts the numbers and cannot capture anything, so its guard goes away. Two things differ from MetaRocq. The author leaves arguments out, so core has parts with no source. And a `let` name can stand for a term with variables of its own, which must be shifted when it is used under more binders. MetaRocq's names stand for values without free variables, so it needs no shift.
- **Not proposed:** a `let` in core, which four of the five provers have. It would make the `let` rule simple, but it adds a term former to the kernel, the model and extraction. Agda does without one, at the price that a `let` shares no work.

**Why Feijoa does it differently today.** ADR-17 weighed this as "validate resolved terms", and chose names because numbers needed a second resolver, whose correctness would have had to be proved. It did not compare other systems. Its reason is weaker now: the list in the validator does that work, and core no longer has a text form. ADR-17 also says that one more capture found by a review would count as evidence for this alternative, and the eight bugs of #16 were found after it. The answer then was to keep names and write the proof in `Binding/`.

**What a trial showed.** On 2026-12-29 the rules were written with numbers for functions, application, implicit arguments, `let`, `match` on `Nat` and simple paths ([log](../research-log/2026-12-29-design-review.md#trial-of-core-with-numbers)). They take 85 lines where today's take 209 for the same forms, or 172 if near-copies in today's rules were merged, which needs no numbers. They accept all 223 declarations that use only these forms in the 61 library modules tried, and they accept the theorem above. One condition on recursion stays, because it is not about names.

**A second trial covered every form,** on the same day ([log](../research-log/2026-12-29-numbered-core-all-forms.md)). It answers what the first one left open. The rules take 397 lines where today's take 524. Their proof does not use `Classical.choice`, which the first trial's did. They accept every statement and every `def` body in the library. Printed with names again, every type and body in the library reads back as the same term, and choosing the names takes 0.4 s for all of it.

**What was not known** was the work of moving the object files, the resolver, the language server and the tests to numbers. The [log of that step](../research-log/2026-12-30-numbered-core-switch.md) has what it took and how the library was compared before and after.

## Suspensions from pushouts

A suspension of `A` is the pushout of `Unit` and `Unit` over `A`. Quince defines it that way (`theories/Hierarchy/Suspension.v`), and so does `examples/surface/Suspension.fj`. Feijoa also had a built-in type `Susp A`, until [ADR-32](../decisions/adr-32-suspensions-from-pushouts.md) removed it for this definition:

```text
def Sus.{u} (A : U u) : U u := Pushout Unit Unit A (fun _ => tt) (fun _ => tt)
```

A trial on 2026-12-29 defined the points, the meridian and the recursor this way ([log](../research-log/2026-12-29-design-review.md)). The recursor computes exactly on both points and on the meridian. Coercion by `coePushout` computes exactly on the points. It does not compute exactly on the meridian: for the built-in type `coeSusp` of `merid a j` was equal to `merid (coe a) j` by reflexivity. For the pushout Feijoa refuses that proof, and a path between the two sides has a one-line proof.

**What other systems do.** We read these on 2026-12-29:

| Library | Suspension | Equation for a function on a meridian |
| --- | --- | --- |
| [Coq-HoTT](https://github.com/HoTT/Coq-HoTT/blob/8716247/theories/Homotopy/Suspension.v#L21) | the pushout, "not having to assume any new HITs" | a path |
| [agda-unimath](https://github.com/UniMath/agda-unimath/blob/86c8c81/src/synthetic-homotopy-theory/suspensions-of-types.lagda.md#L71) | the pushout | a path |
| [Lean 2 HoTT](https://github.com/leanprover/lean2/blob/8072fdf/hott/homotopy/susp.hlean) ([paper](../bibliography.md#van-doorn-von-raumer-and-buchholtz-2017), §5) | the pushout, which is itself built from one quotient type | a path |
| [cubical](https://github.com/agda/cubical/blob/374ed76/Cubical/HITs/Susp/Base.agda#L24), for Cubical Agda | its own type, [proved equivalent](https://github.com/agda/cubical/blob/374ed76/Cubical/HITs/Pushout/Base.agda#L60) to the pushout | exact |
| [Coquand, Huber and Mörtberg](../bibliography.md#coquand-huber-and-mörtberg-2018) §3.3 | its own type, beside pushouts | exact |
| [cooltt](../bibliography.md#cooltt) | none; the circle is its only higher inductive type | |

So defining it is common, but the three libraries that do so had no exact equation to lose: whatever they prove about a meridian holds up to a path in any case. In the two cubical systems it has its own type. That costs Cubical Agda little, because users declare such types there, while each one costs Feijoa rules and proofs in the kernel. The table is about functions on a meridian. Coercion along a meridian is not exact for a type declared in Cubical Agda either ([test](../research-log/2026-12-30-higher-inductive-types.md)).

The literature also explains the lost equation. In Coquand, Huber and Mörtberg, transport takes a meridian to a meridian, but on a pushout's `push` it has to correct the endpoints with a composition (§3.3.5). They note that for types with simple endpoints, "like suspensions and propositional truncation, but not pushouts", the correction can be left out, and that the two results are then equal "up to a Path" (§3.4). Feijoa's `glueP` has the same correction ([rule sheet](rule-sheet.md) §8). So the loss is expected, and not a defect of the trial.

**Rewriting the examples.** A second trial on 2026-12-29 rewrote `Suspension.fj` and `Hopf.fj` over the definition ([log](../research-log/2026-12-29-deleting-unused-proofs.md#suspensions-as-pushouts)). Feijoa accepts all of it, including the Hopf fibration and the proof that the sphere's surface is not constant. Of 59 declarations, one needed a longer proof: the one that used the lost equation. Running a program that coerces along a meridian again and again still gives the right answer, but more slowly: 0.41 s against 0.03 s for eight coercions.

So the built-in type gave one exact equation and faster coercion along a meridian, at a price of about 7,250 lines of Lean ([log](../research-log/2026-12-30-built-in-suspension-removed.md)) and a case in every proof about the rules. (The estimate before the removal was at least 3,000.) The circle is different. The suspension of `Bool` is equivalent to it, but has two meridians instead of one loop, so the exact rule for `loop` would be lost, and the winding numbers in `examples/Circle.fj` compute by that rule. Keep the circle.

## Recommendation

In this order:

1. **Give core numbers for its bound variables, as other provers do.** It would shorten the trusted specification, rule out by construction a kind of bug that has let false theorems check, and accept more programs. Two trials succeeded. The project's agents decided on 2026-12-29 to go ahead on the merits of the evidence above, and the sponsor has not reviewed that decision. [ADR-31](../decisions/adr-31-numbered-core-variables.md) records it and lists the steps. The new rules are written and tested beside today's, and nothing else uses them yet.
2. **Delete what costs little to lose.** Done on 2026-12-29 for the prototype, the sketch of the model and the declarations nothing reached. [Two larger parts stay](#kept-after-a-second-look).
3. **Define suspensions as pushouts in the library, and drop the built-in type.** Done. It was decided on 2026-12-30, after the [proposal on higher inductive types](higher-inductive-types.md) set out the options. [ADR-32](../decisions/adr-32-suspensions-from-pushouts.md) says who decided.
4. **Leave the rest.** The model, the kernel's soundness and the separate checks are large, but each carries a guarantee that nothing else gives.

Apart from what this list calls decided or done, these are recommendations.

## How the numbers were measured

- **Scripts:** [`Dump.lean` and `measure.py`](../experiments/design-review/measure.py) compute the numbers about dependencies in a minute. The [log entry](../research-log/2026-12-29-design-review.md) says how to run them.
- **Dependencies** come from the compiled `.olean` files of `Feijoa`, `Feijoa.Audit` and `Main`: 41,794 constants, each with the constants its type and body mention.
- **Lines** come from each declaration's source range. The ranges cover 161,167 lines of `Feijoa/` and `Main.lean` without `Audit.lean`; blank lines, module comments and headers make up the rest. The "Lines" column of the parts table counts whole files.
- **Runs** means reachable from `Main` without passing through a theorem. It includes some proofs written inside definitions. The scripts do not print two numbers that rest on it: the 1,800 lines for resolving names, and the sizes of single files that nothing reaches.
- **Freed** means no longer reachable from `Main`, or from any pinned name that stays. For a type former and for extraction, a pinned theorem that uses the part counts as lost. For the other rows, only the theorems about the part itself do.
- **Type former lines** count declarations whose names mention the former. They leave out its cases inside shared proofs, so they are lower bounds. The version of 2026-12-25 also counted whole files, so its figures were larger.
- **Library use** was counted in the sources of all 135 modules, and Quince's in its 3,566 `.v` files at `2646818`.
- **Not measured:** what an agent uses during a session and then deletes, build time per part, and whether any cut compiles. Each cut needs a trial branch.
