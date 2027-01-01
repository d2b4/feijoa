# What is Proved for Each Part, and Preferring Proofs to Tests

Feijoa's proofs keep it from accepting a wrong theorem. Few of its recorded defects did that. Most refused correct input or took far too long, and few theorems speak about either. This document says which kinds of defect a proof can rule out, lists what is proved for each part of the program, and sets the rule that new work prefers a proof to a test. Scripts check that the list leaves out no part and that a new function without a cost bound does not go unnoticed.

[Quality goals](quality-goals.md) has the goals for Feijoa as a whole, and this document has the parts. [Correctness](correctness.md) explains the theorems about acceptance. The decision is [ADR-40](../decisions/adr-40-prefer-proofs.md).

## What went wrong so far

An agent read the titles of all issues of the repository up to #667 and put each defect in what `feijoa` does into one class. Plans, documents, gates and the editor features that are gone are left out:

| Kind | Defects | Could a proof rule it out? |
| --- | ---: | --- |
| Refuses correct input | 41 | Yes where the correct inputs can be described. For the elaborator only in pieces, since it searches |
| Takes far too long | 32 | Yes, by a bound on the steps, wherever the work depends on the size of the input |
| Runs out of fuel or stack on input of ordinary size | 8 | Partly: a theorem can say how much fuel is enough. The stack is not visible to a proof |
| Accepts or computes the wrong thing | 5 | Yes, and the theorems of the time covered none of the five |
| Accepts more than one reading of the source | 4 | Yes, with a stronger statement ([validator determinacy](validator-determinacy.md)) |
| Writes Lean that does not compile | 2 | Yes in principle. The Lean printer has no theorem about types |
| Message without a place or a cause | 11 | Rarely. What helps a reader is not a formal property |

The [log entry](../research-log/2026-12-31-proof-coverage.md) names the issues in each class. The counts rest on one reading of the titles, so a few issues may sit in the wrong class.

So the missing proofs are mostly of two kinds: that a part **accepts** what it should, and that it is **fast**.

### Since the map began

Do the proofs reduce defects? This table has the defects that were filed in the first 24 hours of [the map](#the-map) (2026-12-31 07:00 to 2027-01-01 07:00 UTC, #697 to #773), each with the map's answer for that part and question at the hour when it was filed. Requests, missing proofs and defects of documents are left out.

| Part | Question | The map said | Defects | A change since the map began caused it |
| --- | --- | --- | --- | --- |
| Elaborator | Fast | Partly | #721, #724, #727, #748, #755, #760 | The second shape of #755 (#749) |
| Elaborator | Accepts | Tested | #745, #746, #750, #768 | – |
| Extraction to `CoreIR` | Fast | Partly | #697, #698, #703 | #697 and #698 (#655) |
| Extraction to `CoreIR` | Accepts | Tested | #751 | – |
| Running and printing | Fast | Partly | #726, #765, #769 | – |
| Running and printing | Accepts | Partly | #739, #763 | – |
| Type checker, evaluator | Fast | Open | #700, #720, #723, #752 | – |
| Matcher | Fast | Partly | #754 | #754 (#689) |
| Matcher | Accepts | Partly | #773 | – |
| Reading a source file | Fast | Open, then Partly | #707, #766 | – |
| Reports and messages | Right | Partly | #770 | – |
| Programs in `lib/`, and programs that Feijoa writes | – | Not on the map | #711, #714, #716, #757, #759 | #757 (#740) |

When #768 was filed, the map had just gained a first theorem on what the elaborator accepts, so it said *Partly*. An empty last column means that the issue names no such change. Nobody ran each case on an older version.

- **No defect was inside something called *Proved*.** For *Right* that says something: 11 of the 17 parts have that answer, and no issue reports that something wrong was accepted or computed. For *Fast* it says nothing, since no part has that answer yet.
- **A theorem can hold and not help.** The lookup of #697 had a proved bound when it made programs ten times slower. The bound was in the size of a term written out as a tree, and a term that shares its parts is much smaller than that in memory. [ADR-41](checker-cost.md#the-rule) says which size a bound has to use where, and why.
- **Chains of `let`s keep coming back:** #603, #721, #727, #754 and #755, and #727 and #755 are what the repair of another one left. Each repair removed one shape. What is missing is one bound for the whole elaborator ([#681](https://github.com/d2b4/feijoa/issues/681)).
- **Repairs for speed cause slowdowns:** five of the 33 defects, and each of the four pull requests behind them was made so that Feijoa repeats less work.
- **More defects found is not more defects made.** Trying to prove bounds found several of these, such as #707 and #766. So the count of a day does not show whether proofs help. What would show it is the first defect in a part that is *Proved*, and how many defects new changes cause in parts with a bound and in parts without one.

## How others do it

- **Verified software fails where its theorems stop.** [Fonseca et al.](../bibliography.md#fonseca-et-al-2017) tested three verified distributed systems and found 16 bugs: eleven in the unverified code around the verified part, three in the tools and two in the specifications. None was in a proved protocol. [Yang et al.](../bibliography.md#yang-et-al-2011) tested C compilers with random programs. In the verified CompCert, six bugs were in the unproved front end, and two came from a limit on the size of a number that its model of the processor left out. They found none in its optimizer, where every other compiler had some. So a map of what no theorem covers is worth having.
- **Limits on resources are easy to leave out.** Three of the eleven bugs around the verified part came from the size of a buffer, a packet or the stack. The last was a recursive function, extracted from a verified program, that ran out of stack on a long list. The authors' own tests catch the other ten and miss this one. Our programs can fail in the same way ([which ones](../guide.md#running-an-entry-without-compiling-it---run)), and it is why the rule below keeps tests for the stack.
- **A gap in a specification shows when code is taken out.** Fonseca et al. switched off the part of one system that drops repeated requests, by changing seven lines, and every proof still checked. We did this [for the cost bounds](../research-log/2026-12-31-proof-coverage.md#the-counts), and the proofs failed as they should. We then did it [for the comparison of types](../research-log/2027-01-01-comparison-gaps.md), and nearly every proof still checked: 513 of the 515 pinned theorems allow it to refuse any two types that are not the same text.
- **A type checker can be proved to accept enough.** [Sozeau et al.](../bibliography.md#metarocq) prove a checker for a large part of Coq sound and complete against its specification. The proof uncovered a fault in Coq's own checker, which refused some correct terms from version 8.11 until 8.14. Three things limit what we can take over. That the checker ends rests on an axiom, that evaluation always ends (§5.5). Their comparison of types leaves out η (§8), which [our rules have](rule-sheet.md). And they prove nothing about speed: on the one file they timed, their checker took 11.2 times as long as Coq's (§6.4.1). Our kernel has a completeness theorem for annotated terms, and the comparison of types inside it has only partial ones ([#671](https://github.com/d2b4/feijoa/issues/671)).
- **A cost can be counted by a generated function.** Isabelle's [`time_fun`](../bibliography.md#isabelle-time-functions) writes a function that counts the calls of another, and the author proves a bound on it. Isabelle trusts the command that writes it. We do the same ([below](#how-a-cost-is-proved)).
- **A table of what is proved, with no silent gap,** comes from [SPARK](../bibliography.md#spark-users-guide), as in [program cost](program-cost.md), which [compares eight systems](program-cost.md#what-other-systems-do) in which a cost can be proved.

## The rule

1. **A repair names the kind of its defect,** and says which theorem would rule out that kind in that part. Prove it in the same pull request if it is within reach, or open an issue for it. If no theorem fits, say why, and test the kind and not the one case: a family of generated input, at growing sizes for a slowdown.
2. **A new recursive function comes with a proved bound on its steps, and so does one that changes.** The bound is in the right size, and each phase has one of its own ([the rule in full](checker-cost.md#the-rule)).
3. **A bound speaks about the size of the input,** not about the steps of other functions, and covers input that is refused. A bound that repeated the code allowed an exponential slowdown (#258), and three slowdowns by doubling (#258, #617, #668) showed only where the answer was no.
4. **A theorem about acceptance names its class of input.** "Some inputs are accepted" is not one.
5. **A changed row** in the map below is part of the pull request that changes it.
6. **A change for speed proves that no answer is lost.** The old version stays in the tests, and a theorem says that whatever it answered, the new one answers. If that is out of reach, the pull request says so and compares both on generated input that uses every form that the changed code reads. The first repair of #700 had only such a comparison, without two of the forms, and refused two programs that were accepted before.

A test is the right choice for what a proof can't see: constant factors, the stack and memory of the compiled program, reading and writing files, the Lean compiler, and whether a statement says what people meant. It is also the way to find out what to prove.

## How a cost is proved

`count_steps f` ([`tools/CountSteps.lean`](../../tools/CountSteps.lean)) reads the definition of `f` and defines `f.steps`: one step for each call, with arguments, `let` values and `Thunk`s worked out first, and only the branch that is taken. A bound is then an ordinary theorem about `f.steps`:

```lean
theorem Tm.shiftDT_steps_le … (t : Tm d n) :
    shiftDT.steps dc dd hd tc td hn t ≤ 4 * t.size + 3 * t.cofSize
```

One tactic proves every case: `unfold_steps`, then `use_bounds` for the hypotheses, then `omega`. The product code stays as it is.

**What the bound rests on.** The command is trusted to count what the definition does. It has about 350 lines, and [its tests](../../FeijoaTests/CountSteps.lean) compare counts on small functions with the ones worked out by hand. A call that it can't count is an error, never a zero. Four counts are written by hand, `FastDSub.applyDim.steps` and those of the three fields of `Extract.Fold`, because the substitution and the `Fold` carry functions. The gate lists every such count, in any module of the program. It looks only at the form of a bound: that the bound says something, as `f.steps x * 0 ≤ 0` would not, is for the reviewer to see.

**What a bound leaves out.**

- Constant factors. A step is a call, and calls differ in cost.
- Long numbers. An operation on `Nat` is one step, though it takes longer above 63 bits.
- Memory and stack.
- What the Lean compiler does to the definition. It mostly saves work. Where it once added some, by working out arguments that a branch ignores ([ADR-24](../decisions/adr-24-cbv-trap-gate.md)), the count includes that work too.

**Which functions have no bound.** A gate walks from `main` through the compiled definitions, takes every recursive function of ours, and looks for a theorem in `Feijoa/Cost/` whose left side has its steps and whose right side has no steps. The rest must be exactly the lines of [`cost_gaps.txt`](../../scripts/gates/cost_gaps.txt), which only gets shorter, and of [`cost_exceptions.txt`](../../scripts/gates/cost_exceptions.txt), which the reviewers accept line by line ([ADR-45](../decisions/adr-45-bounds-per-phase.md)). A function that loops only through one of Lean's own, such as `List.map`, is not on the list; its loops count in the bounds of its callers. [#669](https://github.com/d2b4/feijoa/issues/669) is for shortening the list. Three kinds of function will stay on it. [What a proof that Feijoa is fast has to say](checker-cost.md) proposes what to prove for them, and a bound on the size of the core that a pass returns:

- **The evaluator and what calls it** run the user's program, so no bound in the size of the input exists. What can be stated is that one step of evaluation costs little, that equal work is not repeated ([ADR-36](../decisions/adr-36-shared-evaluation.md)), and that the answer does not depend on the fuel, which is proved.
- **Unification, instance search and the tactics** search. What can be stated is a bound on the number of tries, or on each try.
- **Functions that run once on a few words,** such as those that read the command line, where a bound would be true and useless.

### Alternatives

| Way | Why not |
| --- | --- |
| Write the product code in a monad that counts | Done until [ADR-25](../decisions/adr-25-retire-monadtick.md). It needed second copies, bridge proofs and thousands of lines |
| Write each counting function by hand | It counts what its author remembered to count, and drifts from the code |
| Prove the equations of a function instead of a count, as ADR-25 does for substitution | One theorem for each case, it covers no function whose cost is not visible in one equation, and gives no number |
| Count in the compiled code, or in Lean's intermediate code ([#521](https://github.com/d2b4/feijoa/issues/521)) | It measures runs and proves nothing about other input. It complements bounds, where none exists |
| Measure only | Each allocation ladder was added [after a slowdown had been found](quality-goals.md#checker-efficiency) |

ADR-25 named what would reopen it, and one case was a generic check that covers every case and every future constructor. The bounds are that. They give back what it gave up for shifting and for both substitutions, in about 180 lines and with no change to the code that runs.

## The map

Each part names its modules. A module belongs to the longest name that fits it, and [a script](../../scripts/gates/coverage.py) checks that every module of `feijoa` is in a part, that each part answers the three questions, that the theorems are pinned in [`Feijoa/Audit.lean`](../../Feijoa/Audit.lean) (names leave out `Feijoa.`), that the tests exist, and that whatever is not fully proved links an issue, or starts with "Accepted:" and a reason.

- **Right:** what it returns is what it should be.
- **Accepts:** it does not refuse input that it should take.
- **Fast:** its steps are bounded in the size of its input.

The answers are *Proved*, *Partly* (a theorem covers some of it), *Tested*, *Open*, or *Does not apply*. The last column says what is left, or why.

<!-- coverage map: scripts/gates/coverage.py reads the rest of this section -->

### Reading a source file

Modules: `Feijoa.Frontend.Lexer`, `Feijoa.Frontend.Span`, `Feijoa.Frontend.Surface.Lexer`, `Feijoa.Frontend.Surface.AST`, `Feijoa.Frontend.Surface.Parser`, `Feijoa.Frontend.Surface.Section`, `Feijoa.Frontend.Surface.Struct`

| Question | Answer | Theorems | Tests | What is left |
| --- | --- | --- | --- | --- |
| Right | Partly | `Frontend.Surface.expandSectionDecl_spec`, `Frontend.Surface.expandStructDecl_names` | `FeijoaTests/Surface/Core.lean` | Accepted: the parser defines the syntax, so there is nothing else to compare it with. What it expands has theorems |
| Accepts | Tested | – | `FeijoaTests/Surface/Core.lean`, `tests/boundaries.sh` | The [grammar](surface-grammar.md) is a document, not a definition to compare with ([#670](https://github.com/d2b4/feijoa/issues/670)) |
| Fast | Partly | `Frontend.takeDigits_steps_le` | `tests/boundaries.sh` | The digits of a numeral are read in one pass. The rest has no bound yet ([#669](https://github.com/d2b4/feijoa/issues/669)) |

### Finding and ordering imports

Modules: `Feijoa.CLI.Import`, `Feijoa.Frontend.Resolve.Graph`, `Feijoa.Frontend.ObjectFile.ImportOrder`

| Question | Answer | Theorems | Tests | What is left |
| --- | --- | --- | --- | --- |
| Right | Proved | `Frontend.Surface.loadSurfaceModuleGraph_sound`, `CLI.resolveImport_ambiguous_iff` | `tests/boundaries.sh` | – |
| Accepts | Partly | `CLI.resolveImport_fallback_only_when_no_root_offers`, `CLI.loadTransitiveImportsFrom_batch_lsp_agrees` | `tests/boundaries.sh` | The server and `check` agree, but nothing says that a complete set of files loads ([#670](https://github.com/d2b4/feijoa/issues/670)) |
| Fast | Open | – | – | No bound yet ([#669](https://github.com/d2b4/feijoa/issues/669)) |

### Elaborator

Modules: `Feijoa.Frontend.Surface.Elab`, `Feijoa.Frontend.Surface.ElabIR`, `Feijoa.Frontend.Surface.Infer`, `Feijoa.Frontend.Surface.Unify`, `Feijoa.Frontend.Surface.Explain`, `Feijoa.Frontend.Surface.Lower`

| Question | Answer | Theorems | Tests | What is left |
| --- | --- | --- | --- | --- |
| Right | Proved | `Frontend.Surface.checkSurfaceCharModules_sound` | `tests/alpha_invariance.py` | Not about the elaborator: the matcher and the kernel check what it returns |
| Accepts | Partly | `Frontend.Surface.finishLetIn_shares_closed`, `Frontend.Surface.alignHeads_left`, `Frontend.Surface.ELvl.withoutMeta_least` | `tools/FjRewrites.lean`, `FeijoaTests/Surface/Features.lean`, `FeijoaTests/Surface/Hygiene.lean`, `tests/alpha_invariance.py` | A name for the expected type is seen through, and an unknown universe gets the least solution. One theorem says when a `let` may be shared. Each build of the library rewrites its declarations without changing their meaning, and the elaborator, the matcher and the kernel have to accept them. No theorem covers whole programs ([#670](https://github.com/d2b4/feijoa/issues/670)) |
| Fast | Partly | `Frontend.Surface.finishLetIn_size_le`, `Frontend.Surface.finishLetIn_open_size_eq`, `Frontend.Surface.ETm.tsubst1_steps_le`, `Frontend.Surface.ETm.dsubst1_steps_le`, `Frontend.Surface.ETm.occursMeta_steps_le`, `Frontend.Surface.ETm.closeLets_steps_le` | `tests/boundaries.sh` | Two bounds on the size of a `let`, and the steps of shifting, substituting, searching in a term and closing the `let`s that were kept, for sizes written out. How often elaboration does these is not bounded ([#669](https://github.com/d2b4/feijoa/issues/669)) |

### Tactics

Modules: `Feijoa.Frontend.Surface.Tactic`, `Feijoa.Frontend.Surface.RingNorm`, `Feijoa.Frontend.Surface.Linarith`

| Question | Answer | Theorems | Tests | What is left |
| --- | --- | --- | --- | --- |
| Right | Proved | `Kernel.checkDecl_sound` | – | Not about the tactics: the kernel checks the proofs that they write |
| Accepts | Partly | `Frontend.Surface.firstUnfolded_eq_ok_some_iff` | `FeijoaTests/Surface/Recent.lean`, `tools/FjRewrites.lean` | `linarith` finds the relation that a goal or a hypothesis names, and `rewrite` the left side of its equation. No class of goals is stated that a tactic always solves ([#670](https://github.com/d2b4/feijoa/issues/670)) |
| Fast | Open | – | `tests/boundaries.sh` | `ring` on wide sums, and no bound for the others ([#669](https://github.com/d2b4/feijoa/issues/669)) |

### Matcher

Modules: `Feijoa.Frontend.Surface.Validate`

| Question | Answer | Theorems | Tests | What is left |
| --- | --- | --- | --- | --- |
| Right | Partly | `Frontend.Surface.checkSurfaceModsMatches_sound`, `Frontend.Surface.Numbered.check_iff`, `Frontend.Surface.Numbered.var_only_binder` | `FeijoaTests/Surface/Hygiene.lean` | The relation leaves some inferred terms free ([#154](https://github.com/d2b4/feijoa/issues/154), [#225](https://github.com/d2b4/feijoa/issues/225), [#235](https://github.com/d2b4/feijoa/issues/235)) |
| Accepts | Partly | `Frontend.Surface.checkSurfaceModsMatches_complete`, `Frontend.Surface.Numbered.checkBody_iff` | `FeijoaTests/Surface/Numbered.lean` | It accepts all that the relation allows, at any size. The relation leaves out some correct bodies ([#236](https://github.com/d2b4/feijoa/issues/236)) |
| Fast | Partly | `Frontend.Surface.Numbered.Ask.follow_steps_le`, `Frontend.Surface.searchField_steps_le` | `tests/boundaries.sh`, `FeijoaTests/Surface/Numbered.lean` | The number of comparisons is at most the size of core times that of the text. What one comparison costs has bounds for some of its parts, and the others are on the list of gaps ([#685](https://github.com/d2b4/feijoa/issues/685)) |

### Resolver and declaration loop

Modules: `Feijoa.Frontend.AST`, `Feijoa.Frontend.Core`, `Feijoa.Frontend.Resolve`

| Question | Answer | Theorems | Tests | What is left |
| --- | --- | --- | --- | --- |
| Right | Proved | `Frontend.checkCoreModules_sound` | `FeijoaTests/Frontend/Multi.lean` | – |
| Accepts | Tested | – | `FeijoaTests/Frontend/Basic.lean` | Nothing says that a name that is in scope resolves ([#670](https://github.com/d2b4/feijoa/issues/670)) |
| Fast | Partly | `Frontend.Trie.get_steps_le`, `Frontend.Trie.insert_steps_le`, `Frontend.Trie.ofList_steps_le`, `Frontend.globalNames_steps_le` | `tests/boundaries.sh` | In a module of any size it takes at most 15 steps from the hash of a name or number to the list of the declarations with that hash. The list is read entry by entry, without a bound on its length, and the rest has no bound yet either ([#669](https://github.com/d2b4/feijoa/issues/669)) |

### Core terms

Modules: `Feijoa.Syntax`, `Feijoa.Rules`

| Question | Answer | Theorems | Tests | What is left |
| --- | --- | --- | --- | --- |
| Right | Proved | `Syntax.Tm.tsubst_comp`, `Syntax.Tm.tsubst_dsubst_comm`, `Syntax.Tm.beqFast_eq`, `Syntax.Lvl.leDec_iff` | `FeijoaTests/Core.lean` | – |
| Accepts | Does not apply | – | – | These functions refuse nothing |
| Fast | Partly | `Syntax.Tm.shiftDT_steps_le`, `Syntax.Tm.tsubstFastAt_steps_le`, `Syntax.Tm.dsubstFastAt_steps_le`, `Syntax.FastTSub.applyVar_steps_le`, `Syntax.Tm.beqFast_steps_le`, `Syntax.Lvl.eqDec_steps_le`, `Syntax.Tm.lmap_steps_le`, `Syntax.Ctx.lookupFastAux_steps_le`, `Syntax.Tm.used_steps_le` | `tests/boundaries.sh` | Shifting, substitution, comparison, levels, lookup in a context and finding the variables of a term are bounded. Substitution in a context, and the general versions of substitution and equality that the fast ones replace in most places, are left ([#669](https://github.com/d2b4/feijoa/issues/669)) |

### Faces of the cube

Modules: `Feijoa.Rules.Cof`, `Feijoa.Rules.CofDec`, `Feijoa.Kernel.Cof`

| Question | Answer | Theorems | Tests | What is left |
| --- | --- | --- | --- | --- |
| Right | Proved | `Kernel.entailsDec_sound`, `Kernel.cofEqDec_sound` | `FeijoaTests/Kan.lean` | – |
| Accepts | Proved | `Kernel.entailsDec_complete`, `Kernel.cofEqDec_complete` | `FeijoaTests/Kan.lean` | – |
| Fast | Open | – | `tests/boundaries.sh` | The question is hard in general, since a face can be any formula. A bound for the search has yet to be stated ([#669](https://github.com/d2b4/feijoa/issues/669)) |

### Evaluator

Modules: `Feijoa.Kernel.Eval`, `Feijoa.Kernel.Outcome`

| Question | Answer | Theorems | Tests | What is left |
| --- | --- | --- | --- | --- |
| Right | Proved | `Kernel.whnfTm_sound`, `Kernel.whnfTy_sound`, `Kernel.Shared.whnfTm_ok`, `Kernel.Shared.whnfTy_ok`, `Kernel.Shared.whnfTm_mono`, `Kernel.evalNatLit_sound` | `FeijoaTests/F4.lean`, `FeijoaTests/SharedEval.lean` | – |
| Accepts | Partly | `Kernel.evalNatLit_complete`, `Kernel.litAll_complete`, `Kernel.Shared.whnfTm_of_ok` | `tests/boundaries.sh` | Complete for arithmetic on literals, and the evaluator that shares answers whatever the one that substitutes does. Some closed terms run out of fuel ([#635](https://github.com/d2b4/feijoa/issues/635)). Which equal terms the evaluator leaves apart is not stated as a theorem ([#671](https://github.com/d2b4/feijoa/issues/671)) |
| Fast | Partly | `Kernel.cofCases_steps_le`, `Kernel.Shared.Env.get_steps_le`, `Kernel.Shared.Tree.find_steps_le`, `Kernel.Shared.Tree.insert_steps_le` | `tests/boundaries.sh` | It runs the user's program, so no bound in the size of the input exists. The aim is to repeat no work. An argument is stored and computed once, and a stuck composition at a sum or list type is evaluated once ([#700](https://github.com/d2b4/feijoa/issues/700)). Both are tested and not proved, and neither is a bound on a collection of the stored arguments ([#669](https://github.com/d2b4/feijoa/issues/669)). Numbers still copy ([#636](https://github.com/d2b4/feijoa/issues/636)), and what is found on one face of a composition is not used on another ([#517](https://github.com/d2b4/feijoa/issues/517)) |

### Type checker

Modules: `Feijoa.Kernel.Check`, `Feijoa.Kernel.Conv`, `Feijoa.Kernel.Question`

| Question | Answer | Theorems | Tests | What is left |
| --- | --- | --- | --- | --- |
| Right | Proved | `Kernel.checkDecl_sound`, `Kernel.checkSig_sound`, `Kernel.convTy_sound`, `Kernel.convTm_sound` | `FeijoaTests/Negative.lean` | – |
| Accepts | Partly | `Kernel.checkDecl_complete`, `Kernel.canonSig_complete`, `Kernel.convTm_closed`, `Kernel.convTyWith_le_convTy`, `Kernel.convTmWith_le_convTm` | `FeijoaTests/F3.lean` | Complete for annotated terms, given the answers of the comparison of types. No theorem says when it must answer yes, except for some codes of function types and, in one step of it, closed numbers. It misses some equal types ([#671](https://github.com/d2b4/feijoa/issues/671)). Each rule that we know to matter has a test, 13 of them in [`Conversion.fj`](../../examples/surface/Conversion.fj). [What to prove](comparison-completeness.md) |
| Fast | Partly | `Kernel.Question.stored_steps_le`, `Kernel.Question.hash_steps_of_trim`, `Kernel.Question.trim_steps_le` | `tests/boundaries.sh` | It evaluates types, so the same limit holds as for the evaluator. All steps of a comparison together are bounded by the different questions and their written-out sizes, with further terms for questions that were too large and for answers that the table already had, and the work for one look-up by a limit that grows with the steps ([design](conversion-table.md#what-is-proved)). Written-out sizes can be exponential ([#752](https://github.com/d2b4/feijoa/issues/752)). Variables that a question does not use don't make it another question. The walk of `checkDecl` around it can be bounded ([#669](https://github.com/d2b4/feijoa/issues/669)) |

### Checking modules apart

Modules: `Feijoa.Frontend.Resolve.Link`, `Feijoa.Frontend.ObjectFile`, `Feijoa.CLI.CheckModule`, `Feijoa.CLI.Join`, `Feijoa.CLI.ObjectFiles`, `Feijoa.CLI.Sha256`

| Question | Answer | Theorems | Tests | What is left |
| --- | --- | --- | --- | --- |
| Right | Proved | `CLI.checkModule_sound`, `CLI.joinFiles_sound`, `CLI.checkFilesFromCore_sound`, `Frontend.ObjectFile.decodeChecked_encodeChecked` | `FeijoaTests/Surface/Join.lean`, `FeijoaTests/Sha256.lean` | – |
| Accepts | Partly | `CLI.checkFilesFromCore_agrees` | `FeijoaTests/Surface/ObjectFile.lean`, `FeijoaTests/Surface/CheckedFile.lean` | That the separate checks accept whatever `check` accepts is only tested, by building the library both ways ([#670](https://github.com/d2b4/feijoa/issues/670)) |
| Fast | Open | – | – | No bound yet ([#669](https://github.com/d2b4/feijoa/issues/669)) |

### Extraction to `CoreIR`

Modules: `Feijoa.Extract.CoreIR`, `Feijoa.Extract.Reduce`, `Feijoa.Extract.Residualize`, `Feijoa.CLI.Extract`

| Question | Answer | Theorems | Tests | What is left |
| --- | --- | --- | --- | --- |
| Right | Proved | `Extract.extract_sound`, `CLI.extractSurfaceFromFiles_sound`, `Bridge.extractSurfaceFromFiles_semantic_adequacy` | `FeijoaTests/Extract.lean`, `tests/extraction.sh` | – |
| Accepts | Tested | – | `tests/extraction.sh` | No class of programs is stated that always extracts ([#692](https://github.com/d2b4/feijoa/issues/692), [#555](https://github.com/d2b4/feijoa/issues/555), [#508](https://github.com/d2b4/feijoa/issues/508)) |
| Fast | Partly | `Extract.lowerTm_asked_le`, `Extract.Failed.why?_steps_le`, `Extract.Failed.add_steps_le`, `Extract.isShaped_steps_le`, `Extract.EShape.recast_steps_le`, `Extract.EShape.recast_loopFree` | `tests/extraction.sh`, `tests/boundaries.sh` | [How many terms the search tries](extraction-search.md#what-is-proved) is bounded, and so are a lookup of a failed term, the question what a program leaves out, and the conversion between two forms of a value. The converting program has no loop and no call. The other passes are not ([#669](https://github.com/d2b4/feijoa/issues/669)), nor is the size of the translated program. Known slowdowns: [#616](https://github.com/d2b4/feijoa/issues/616), [#636](https://github.com/d2b4/feijoa/issues/636), [#664](https://github.com/d2b4/feijoa/issues/664), [#679](https://github.com/d2b4/feijoa/issues/679) |

### Running and printing programs

Modules: `Feijoa.Extract.Runtime`, `Feijoa.Extract.RunExported`, `Feijoa.Extract.EmitLean`, `Feijoa.Extract.CoreIR.Run`, `Feijoa.Extract.CoreIR.Steps`

| Question | Answer | Theorems | Tests | What is left |
| --- | --- | --- | --- | --- |
| Right | Partly | `CLI.runExtracted_extractSurfaceFromFiles_sound`, `Extract.decodeArgsChars_encodeArgsChars`, `Extract.emitIRExpr_eq_spec`, `Extract.IRExpr.run_eq`, `CLI.runExtractedSteps_eq` | `tests/extraction.sh`, `FeijoaTests/Steps.lean` | Accepted: `--run` is proved, and the printed Lean and its compiler are only tested, and [another document](native-tcb.md) weighs the ways to trust less. Printed Lean has failed to compile twice (#562, #591). What counts as a step under `--steps` is a definition, compared with counts made by hand |
| Accepts | Partly | `Extract.runExportedChars_ok`, `Extract.runExportedChars_error` | `tests/extraction.sh`, `tests/steps.py` | Accepted: a long recursion with work left after each call runs out of stack ([how long](../guide.md#running-an-entry-without-compiling-it---run)), as it does in the compiled program. That other recursions do not is tested, since Lean's logic does not speak of the stack (#627) |
| Fast | Partly | `Extract.natFoldLoopC_steps_le`, `Extract.DataTy.toCounted_steps_le` | `tests/extraction.sh`, `tests/steps.py` | The simple loops of `--steps` and its passing of arguments are bounded. No bound yet for the printer and the JSON reader ([#669](https://github.com/d2b4/feijoa/issues/669)). The cost of the programs themselves is [another matter](program-cost.md) |

### Counting functions

Modules: `Feijoa.Extract.Counting`, `Feijoa.CLI.Extract.CountedDefs`

| Question | Answer | Theorems | Tests | What is left |
| --- | --- | --- | --- | --- |
| Right | Proved | `CLI.countedByFromFiles_sound`, `Extract.ExtractedProg.stepFun_sound`, `Extract.ExtractedProg.stepTerm_eval` | `tests/counted.py` | – |
| Accepts | Tested | – | `tests/counted.py` | Nothing says that the module that Feijoa writes elaborates to what it checks, since that is about the elaborator. A run over the library and the examples [found two ways](../research-log/2026-12-31-counting-functions.md) in which it did not ([#670](https://github.com/d2b4/feijoa/issues/670)) |
| Fast | Partly | `Extract.IRExpr.flat_steps_le`, `Extract.ExtractedProg.stepTerm_steps_le`, `Extract.ExtractedProg.checkSteps_work`, `Extract.ExtractedProg.showSteps_steps_le` | `tests/counted.py` | Writing the module is bounded. So is what the check does before it compares two core terms and asks the kernel about the functions of `lib/` that it uses. These two are not, and neither is elaborating the module, which [takes the most time](program-cost.md#the-cost-of-counting) ([#669](https://github.com/d2b4/feijoa/issues/669)). It was cubic in a chain of calls while the module left types out ([#603](https://github.com/d2b4/feijoa/issues/603)) |

### Reports and messages

Modules: `Feijoa.Frontend.Surface.PrettyCore`, `Feijoa.CLI.Json`, `Feijoa.CLI.Diagnostics`, `Feijoa.CLI.Check`, `Feijoa.CLI.Defs`

| Question | Answer | Theorems | Tests | What is left |
| --- | --- | --- | --- | --- |
| Right | Partly | `Frontend.Surface.prettyCoreModuleChecked_named`, `CLI.parseJson_render`, `CLI.CheckOutcome.exitCode_eq_zero_iff` | `FeijoaTests/Surface/ErrorPositions.lean`, `tests/boundaries.sh` | Accepted: whether a message helps is judged by people |
| Accepts | Partly | `CLI.parseJson_render` | `tests/boundaries.sh` | Our own JSON reads back. Other valid JSON is tested ([#670](https://github.com/d2b4/feijoa/issues/670)) |
| Fast | Open | – | `tests/boundaries.sh` | No bound yet ([#669](https://github.com/d2b4/feijoa/issues/669)) |

### Server

Modules: `Feijoa.LSP`

| Question | Answer | Theorems | Tests | What is left |
| --- | --- | --- | --- | --- |
| Right | Partly | `LSP.analyzeDocument_checkedOk_sound`, `LSP.handleRawMessage_checkedOk_sound` | `FeijoaTests/LSP.lean`, `tests/lsp_root_precedence.py` | The theorem about its start is not pinned ([#612](https://github.com/d2b4/feijoa/issues/612)), and sockets and frames are only tested |
| Accepts | Proved | `LSP.checkDeclsIncremental_warm_complete`, `LSP.analyzeDocument_checkedOk_complete_cold` | `FeijoaTests/LSP.lean` | – |
| Fast | Open | – | – | No bound yet ([#669](https://github.com/d2b4/feijoa/issues/669)) |

### Commands

Modules: `Main`

| Question | Answer | Theorems | Tests | What is left |
| --- | --- | --- | --- | --- |
| Right | Tested | – | `tests/boundaries.sh`, `tests/extraction.sh` | Accepted: files, flags and time limits are outside the theorems. Gate `[4/7]` checks that each function that it calls to accept a file has a pinned theorem |
| Accepts | Tested | – | `tests/boundaries.sh` | Accepted: as above |
| Fast | Does not apply | – | – | It calls the parts above, once for each file |

<!-- end of the coverage map -->

## What to prove next

For cost, [the list](../../scripts/gates/cost_gaps.txt) is in the order of work, and [the table of phases](checker-cost.md#the-phases) says what each phase still owes. By how many defects each would have ruled out:

1. **The matcher:** the number of its different questions is polynomial in the text and the core, which gives the first theorem for a whole phase ([#685](https://github.com/d2b4/feijoa/issues/685)).
2. **The functions that can double,** at the top of the list ([#669](https://github.com/d2b4/feijoa/issues/669)).
3. **The comparison of types:** which equal types it finds equal ([#671](https://github.com/d2b4/feijoa/issues/671)). Our checker has fuel, so the theorem can do without the axiom of Sozeau et al.: for two types of a stated class, if the comparison ends and says no, the rules do not make them equal. That it ends is a separate question. [The proposal](comparison-completeness.md) starts with one theorem for each rule of the comparison, which a trial has for 51 of 75 rules. The next says that the level of a code is found, which is false today ([#777](https://github.com/d2b4/feijoa/issues/777)).
4. **The elaborator:** more rewrites that keep the meaning, such as writing out an omitted argument or replacing a name by its definition, and theorems for the pieces that fail ([#670](https://github.com/d2b4/feijoa/issues/670)).

## Open questions

- Which parts of the program could refuse more, or be taken out, with every pinned theorem still proved. For the comparison of types [the answer](../research-log/2027-01-01-comparison-gaps.md) is almost all of it. The matcher and the resolver have not been tried. The method: on a copy, let the part refuse whenever an `opaque` function says so, and build the proofs. Each theorem that passes allows the part to refuse anything.
- Whether `count_steps` can be tied to the compiled code by a proof, as [ADR-33](../decisions/adr-33-program-cost.md) does for extracted programs. Lean's compiler has no formal semantics to prove it against, so we trust the command and test it.
- Whether the bounds should replace the equations of ADR-25. The bounds say more and are fewer. Removing pinned theorems is a separate decision.
