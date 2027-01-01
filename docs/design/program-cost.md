# How a Program Should State and Prove What It Costs

[ADR-33](../decisions/adr-33-program-cost.md) adopted this design on 2026-12-30. Feijoa can count the steps of one run, generate a counting function, and [check that the function counts the extracted program's steps](#what-ties-a-bound-to-the-program). The [library](#what-the-library-provides) supports proofs of bounds for a [queue](../../examples/program_cost/README.md), a [rate limiter](../../examples/services/README.md), and a [SAT proof checker](../../examples/checkers/README.md). The [implementation plan](#what-to-build) also describes work beyond these examples.

**The question.** How should a certified program in Feijoa state and prove what it costs to run, so that the bound still means something for the extracted program? And how should each program show which claims are proved, which are only tested, and which nobody has made?

**The recommendation:**

1. **Count the steps of the extracted program, not of the author's text.** A step is one operation of the program that the extractor prints. The size of numbers is stated separately, because a step does not count it.
2. **Let Feijoa write the function that counts.** From the extracted program it generates a Feijoa function that returns the number of steps along with the result. The author writes the program once, without any counting, and proves a bound on the generated function.
3. **Put the parts of such proofs that repeat in a library:** loop theorems such as the potential method, and a bound for each operation of each data structure. We tried this. A bound proved once for a queue was used in the proof about somebody else's program.
4. **Give every library program a row in a table of claims,** which says for its result, steps, number sizes, memory and speed whether each is proved, tested or not stated. A script checks what a script can.

## The problem

People will write their own programs in Feijoa and build on its library. Today they can prove what a program computes and can say nothing about what it costs. The sponsor asked for a way to prove the efficiency of programs, as a facility that applies to users' programs and not only to our examples (2026-12-30).

A proof that counts the wrong thing is worse than none. We found one of our own. Our first drafts of certified programs, which are not public, contain a merge of two sorted lists, written to repair one that takes exponential time. A correct proof says that it makes at most `2n - 1` comparisons for two lists of `n`. It takes quadratic time:

| Two lists of | Comparisons proved | Steps of the extracted program | Native instructions |
| ---: | ---: | ---: | ---: |
| 50 | 99 | 6,043 | 4.0 million |
| 100 | 199 | 17,093 | 6.7 million |
| 200 | 399 | 54,193 | 16.9 million |
| 400 | 799 | 188,393 | 55.9 million |

About 2.9 million of the instructions are start-up. The cause was in the extractor, which turned the recursion into a loop that visits the whole second list for each item of the first. That is [repaired](extraction.md#folds-that-stop-early-592-599) (#592), and two lists of 20,000 now take 0.04 s. No count of comparisons shows that, and neither does reading the source.

Sharing was also lost, in the elaborator and in the extractor. A value that the author computed once with `let` could be computed again at each use, and with nested pairs the number of copies doubled at each level. That is [repaired](extraction.md#arguments-computed-once-593) too (#593). A cost read off the author's text would have been wrong for both reasons.

## The design

### What a step is

The extractor turns a checked definition into a small program called `CoreIR` ([extraction](extraction.md)), and prints that program for Lean to compile. **Each operation of `CoreIR` that runs costs one step, and each turn of a loop costs one more.** Reading a variable, building a pair, a branch, a call and an addition are all operations. The count is made on the program that is printed, after all of the extractor's own improvements.

What this promises, and what it does not:

- **It covers all of the program's work.** There is no list of things that are free.
- **It also bounds memory use from above.** Each operation builds at most a number of new cells that is fixed by the program, apart from the digits of numbers. So the steps bound what is allocated in total, though not what is live at once, and not the depth of the stack.
- **It does not count the size of numbers.** Adding two numbers is one step, however many digits they have. Squaring a number 20 times takes 145 steps and 49 million instructions. So a claim about steps comes with a claim about the largest number, or says that there is none.
- **One operation may not hide a long computation.** Addition, subtraction, multiplication and division qualify, because the result has at most one digit more than the two inputs together. A power does not: `2^n` has `n` digits. Since #586 power is an operation of `CoreIR`, computed by squaring. So it has to cost one step for each multiplication that it makes, about two for each binary digit of the exponent.
- **A fold that stops early has to count what it runs.** Since #592 `CoreIR` has such folds. The turns after the stop cost nothing. A step that waits for the recursive result costs one more when the result arrives. A fold over numbers computes a step twice when more than a million steps wait, and both runs count.
- **It is not time.** In the programs that we measured on small numbers, one step took between about 20 and 280 native instructions. The proof stops at `CoreIR`, like the proofs that the program is [correct](extraction.md). Lean's compiler, its memory management and the reading and printing of data are trusted, and we measure them.

### What the author does

1. **Write the program and prove it correct,** as today.
2. **Ask for its steps on some inputs.** `feijoa extract --run` prints them with the option `--steps` ([guide](../guide.md#counting-the-steps-of-a-run---steps)). The count is the same on every machine and in every run, so it can be a test: run growing inputs and compare. This is what "tested" means below, and it is where to begin, because it finds a quadratic program in a second.
3. **Let Feijoa write the counting function.** For an entry `answers`, `feijoa extract --steps-module` writes a module with

   ```text
   def answers_steps (cs : List (Sum Nat Unit)) : Nat * List (Sum Nat Unit) := ...
   ```

   which gives the steps and the result ([guide](../guide.md#proving-what-a-program-costs)). It is ordinary Feijoa, made of two operations: `tick n m` adds `n` steps to `m`, and `bnd m k` runs `m` and then `k`. Each loop is a definition of its own, `answers_steps_loop1` and so on, so that a lemma can speak about it. The module goes into the repository beside the proof. Nobody edits it.
4. **State and prove what the algorithm costs,** as a theorem about that function:

   ```text
   theorem answers_cost (cs : List (Option Nat)) :
     leq (fst (answers_nat_steps cs)) (add (mul (length cs) 56) 30)

   theorem answers_linear :
     GrowsLike (fun n => n) length (fun cs => fst (answers_nat_steps cs))
   ```

   The kernel checks these like any other theorem. The second is what a book on algorithms says about a queue made of two lists: `n` requests take O(`n`) steps. `GrowsLike f size steps` says that the steps are at most `f (size x) * a + b` for some numbers `a` and `b` and every `x`, so a bound such as `n * n` reads the same way.
5. **Have the build check the tie,** with `feijoa extract --counted-by` or the Bazel rule `fj_counted_test`. When the program changes, the check fails until the module is written again.

**The analysis comes first, and the steps are what it is about.** The author starts from the algorithm: which problem it solves, which bound is known, and by which argument. For the queue that is Tarjan's [potential method](../bibliography.md#tarjan-1985), because one request can turn a whole list round. The proof follows that argument, and the generated function makes sure that it is about the program that runs. A bound on steps that no analysis explains is a number, and it says little about the next program.

**The bound must be in terms of the size of the input,** with numbers written out, and may not repeat the program's own recursion. Feijoa's earlier attempt to count steps in its own checker had a bound that restated the code, and it was proved while the code took exponential time ([ADR-25](../decisions/adr-25-retire-monadtick.md)). Reviewers check this. The measured steps stand beside the bound, so a loose bound shows.

### What the library provides

**The statement and the method.** [`Programs/StepBounds.fj`](../../lib/Programs/StepBounds.fj) has `GrowsLike`, and `pay`, which is one turn of a proof by the potential method: what the turn takes and what it saves for later stay within its budget and what was saved before. The queue's proof uses it for each of its four cases.

**For a program made of library parts,** the library has these since `M12.14`:

- [`Programs/Credits.fj`](../../lib/Programs/Credits.fj): `Costs m p Q`, the same method with credits. It has a rule for `tick`, for `bnd` and for a result, so a proof follows the generated function.
- [`Programs/QueueCost.fj`](../../lib/Programs/QueueCost.fj) and [`Programs/AssocListCost.fj`](../../lib/Programs/AssocListCost.fj): the counted versions of the operations of `two_list_queue` and of the map that is a list, with their bounds. For the queue these are adding an item, a look at the first one, taking it, and taking items while they pass a test.
- [`Programs/MapCost.fj`](../../lib/Programs/MapCost.fj): `CountedMap D`, what a proof of cost needs to know about a finite map `D`: its operations in counted form, and `cost n`, which bounds the steps of each with `n` entries. A bound proved for any `CountedMap` holds for each map that has one. `cost n` is for the most expensive single operation. So a map that is cheap only on average over a run, as the queue is, gets the bound of its worst operation from it, and needs a proof with credits instead. [`Programs/ListMapCost.fj`](../../lib/Programs/ListMapCost.fj) has it for the map that is a list with numbers as keys.
- [`Programs/ServiceCost.fj`](../../lib/Programs/ServiceCost.fj): `run_costs`, the loop theorem for services.
- [`Programs/Sums.fj`](../../lib/Programs/Sums.fj): `sums` proves inequalities between sums of natural numbers by computation, from facts that the author names.

[`examples/services/LimiterCost.fj`](../../examples/services/LimiterCost.fj) uses these for a rate limiter with a map and a queue, except `CountedMap`. [`Programs/RefutationCost.fj`](../../lib/Programs/RefutationCost.fj) proves the cost of a program for any `CountedMap`, and [`RefutationBound.fj`](../../examples/checkers/RefutationBound.fj) ties it to the extracted program. The two paragraphs below say how such parts fit together, with the examples of the trial.

**Loop theorems.** The potential method says: if each command's steps and the change in some stored credit come to at most `k`, a run of `n` commands takes about `k` times `n`. We proved this once for any type of command and state (`potential` in [`Steps.fj`](../experiments/program-cost/Steps.fj)). An author supplies the credit function and the inequality for one command.

**Bounds for operations.** Extraction copies a library function into each program that uses it, so the generated functions of two programs both contain the queue's steps. The library therefore ships a counted version of each operation, written once for any type of item, with its bound. The author's proof begins with an equation that says how the generated function is made of these pieces:

```text
theorem parts (n : Nat) (jobs : List Job) :
  robin_steps n jobs = tick 22 (then_ (goC n) jobs nil nil) := <i> robin_steps n jobs
```

It is proved by computation. If the library's counted version differs from what the extractor produced by a single step, the equation is refused, so nobody has to trust the hand-written copy.

### What the trial tried

Three programs, with [all files and a script](../experiments/program-cost/run.py) that reruns everything in about a minute:

| Program | Proved | Counted on large inputs | Lines of proof |
| --- | --- | --- | ---: |
| A queue made of two lists, run on `n` commands | `87n + 16` steps | 49 for each command | 36 |
| A scheduler in which jobs take turns, `n` turns. It uses the queue's operation with another type of item | `60n + 44` | 46 for each turn | 48 |
| A merge written with one recursion on a number, `n` items in all | `50n + 39` | 45 for each item | 133 |

The first two rest on the library's 36 lines about the queue. The first also uses the loop theorem, which with `tick` and `bnd` takes 42. The scheduler could not, because its loop runs on a number and the theorem is about lists, so a library needs one for each kind of loop. The merge shares only `tick` and `bnd`, and about two fifths of its lines are arithmetic on natural numbers. `ring` and `linarith` do not cover that, because they need a commutative ring and an ordered field. No proof has an assumption. Checking takes 1 to 5 seconds each.

In the trial, the generated functions agreed with the count in Lean on six inputs of up to seven items. That they always agree has [since been proved](#what-ties-a-bound-to-the-program) for the functions that `feijoa` writes. The queue of `examples/program_cost/` has the bound `56n + 30`, where the trial had `87n + 16` for a similar program and an older extractor. Its proof of the cost has 97 lines, and 1,000 requests that all find the queue empty take 54,030 steps.

### What ties a bound to the program

A bound is proved about a function of Feijoa. It is worth something only if that function returns the steps of the extracted program, so `feijoa extract --counted-by` checks that it does, and a theorem says what the check means. `countedByFromFiles_sound`, pinned in [`Audit.lean`](../../Feijoa/Audit.lean):

> When the check succeeds, then for all inputs the function equals the pair of the steps that `--run --steps` prints and the result that the program returns.

It uses Lean's `propext` and `Quot.sound`, and `Classical.choice` only because file names and entries are `String`s, which use it in Lean itself. The theorem about the check, `checkSteps_sound`, does without. The theorem above is about the call that the command makes, and "equals" is equality in Feijoa's own theory, so a theorem about the function is one about the steps. The proof has three parts:

1. **The pass.** From the `CoreIR` program, `ExtractedProg.stepFun` makes a program that returns its steps with its result. For every input it returns what `runSteps` counts (`stepFun_sound`).
2. **The definitions.** `ExtractedProg.stepTerm` turns that program into core terms of Feijoa, one definition for each loop. Their meaning is that of the program (`stepTerm_eval`).
3. **The check.** It compares each definition of the project with the one that part 2 makes, symbol by symbol, and has the kernel find the functions of `Programs.Steps` equal to the ones that Feijoa knows. By the rules of the theory each definition then has the value that part 2 gives it (`checkSteps_sound`).

**No text is trusted.** The generated module is text that is parsed, elaborated and checked like any other, and the check reads the result. An error in the printer or the elaborator makes the check fail, for that program. So the module can be in the repository, where its readers and the proofs need it, and a test finds a stale one.

**What the proposal expected instead.** It asked for a function `quote` from any `CoreIR` program to a core term, and a theorem that `quote` keeps the meaning. The proof here speaks only about the programs that part 1 writes. Those have fewer forms: values, runs, and loops whose turns are runs.

### The cost of counting

The commands themselves have to be fast on large programs, and [ADR-40](../decisions/adr-40-prefer-proofs.md) asks for a proof. Each part is a known problem:

| Part | The known problem | What is known | What is proved here |
| --- | --- | --- | --- |
| Making the counting program | Translation to a [monadic normal form](../bibliography.md#danvy-2003) | One pass, no copied code | At most `n * (8n + 100)` steps, and at most a quarter as many parts in the result (`flat_steps_le`). Its size is in proportion to the program (`countFun_le`). The square is there because the program numbers its variables, and a number is found by a walk |
| A definition for each loop | [Lambda lifting](../bibliography.md#johnsson-1985) | [Quadratic time](../bibliography.md#danvy-and-schultz-2004) in the size of the program, which is the size of the largest result | At most `110 * M^3` steps, and the same for the size of the definitions (`stepTerm_steps_le`). `M` is 25 times the parts of the program and of its largest type together. The third factor is the types: every parameter of a definition is written with its own |
| Collecting the definitions and the library functions that they call | Removing duplicates from a list | A sort, or a comparison with each one kept | `16000 * M^3` for each library function that occurs, once for each type that it is used at (`checkSteps_work`) |
| Printing them | A walk over a tree | Linear | `4000 * M^3` pieces of text for all of it (`showSteps_steps_le`) |

Three parts of `--counted-by` have no bound yet: elaborating and checking the generated module, comparing its core terms, and what the kernel does with the functions of `Programs.Steps`, which do not grow with the program ([#669](https://github.com/d2b4/feijoa/issues/669)). The first takes the most time. These are the seconds for the whole command, for a chain of calls `add (nat_mod a 7) (…)` inside one another:

| Calls | Size of the module | With every type written out | With the types of `bnd` and `tick` left out |
| --- | --- | --- | --- |
| 200 | 294 kB | 0.6 | 6.5 |
| 400 | 592 kB | 1.5 | 46 |
| 800, with `--fuel 100000` | 1,189 kB | 4.0 | more than 120 |

The elaborator looks for a type that is left out among all variables in scope, which makes a long chain cubic ([#603](https://github.com/d2b4/feijoa/issues/603)). So the generated module leaves none out. What remains still grows a little faster than the module.

The constants are generous, and a program with many loops inside one another is needed to reach the power. In a chain of calls the text grows in proportion to the program: 11,068 characters for 200 calls `dbl (…)` inside one another and 22,268 for 400, with `def dbl (x : Nat) : Nat := add x x`. While they were written, the proofs found three faults in our drafts that no test had shown: a power inside a power was written twice at each level, making the program was cubic, and the variables in scope were counted again at every part.

## How each program shows what is proved

The [quality goals](quality-goals.md) already separate proved, gated, measured and stated for Feijoa itself. The same words serve for programs. The library gets one table, `lib/PROGRAMS.md`, with a row for each program or operation that a user can call and these columns:

| Column | The claim |
| --- | --- |
| Result | What it computes |
| Steps | A bound in the size of the input |
| Number sizes | How large the numbers become |
| Memory | How deep the stack gets, and how much is live |
| Speed | Native time beside an ordinary program's, at the sizes a user wants |

Each cell holds one of these:

- **Proved**, with a link to the theorem
- **Tested**, with the test that a gate runs and the sizes it runs at
- **Measured**, with a date, when no gate repeats it
- **Not stated**. A cell may not be empty, so a gap is visible

For the [queue](../../examples/program_cost/README.md) the row would read:

| Program | Result | Steps | Number sizes | Memory | Speed |
| --- | --- | --- | --- | --- | --- |
| `Queue.answers_nat` | Proved: `answers_right` | Proved: `56n + 30` for `n` requests, `answers_cost` | Not stated | Not stated | Not stated |

**What a script checks:** every program has a row, no cell is empty, each theorem named exists, mentions the program or its generated function, and rests on no assumption, and each test named runs in a gate. **What only a reviewer can check:** that the theorem says what the cell says, and that the columns are the right questions. A claim that is missing from the table's columns is missing for every program, so a reviewer who notices one proposes a column.

There is no single grade. SPARK's levels rank programs from "stone" to "platinum", which suits a language in which each level includes the one before. Here a program can have a proved bound and no proved result, as above, and one grade would hide that.

## What other systems do

We compare them on what this design changes: what is counted, who puts the counting in, and what ties the count to the program that runs.

| System | What is counted | Who puts it in | Tie to the program that runs |
| --- | --- | --- | --- |
| [Forster and Kunze](../bibliography.md#forster-and-kunze-2019), Coq | Reductions of the extracted λ-term | A tactic gives the recurrences, and the author gives the function that solves them | **Proved**, for each term. The target is a calculus for studying complexity, not a compiler. |
| [Certified Complexity](../bibliography.md#amadio-et-al-2010), a C compiler | Cost of the object code | The compiler writes it back into the source as instructions that add up the cost | **Proved** on paper and partly in Coq for a small compiler, tested for a larger one |
| [Isabelle's time functions](../bibliography.md#isabelle-time-functions) | Calls of the function's equations. Arithmetic is free by declaration. | A command generates `T_f` from `f` | None: "The time framework is not verified", and "There is no underlying formal model" |
| [Danielsson](../bibliography.md#danielsson-2008), Agda | Ticks | The author | None |
| [CSLib's `TimeM`](../bibliography.md#cslib-timem), Lean | Ticks | The author | None: the time "is NOT verified against actual cost" |
| [Findler's running-time monad](../bibliography.md#findler-running-time-monad), Coq | Units added with `+=` | The author. The bound is in the function's type. | None in the file we read |
| [Danner and Licata](../bibliography.md#danner-and-licata-2022), on paper | Turns of folds | A translation, from the source program | Proved for the source language's own semantics |
| [Calf](../bibliography.md#niu-et-al-2022), Agda | Steps in a type theory with cost | The author | None. The theory does guarantee that a program cannot drop or read its own cost. |
| **This design** | Operations of the extracted program | Feijoa generates the function | **Proved**, for whatever function the check accepts. It ends at `CoreIR`, before Lean's compiler. |

Three things follow.

**Where the tie is proved, the compiler writes the cost.** Forster and Kunze and the Certified Complexity project both start from the compiled program and bring its cost back to where the author can reason about it. The second gives our reason: "the estimated cost of executing a piece of source code is determined only at the end of the compilation process". This is the design adopted here. CakeML's [space bounds](https://doi.org/10.1145/3428272) (Gómez-Londoño et al., OOPSLA 2020) appear to do the same with an intermediate language of its compiler. We saw only a search engine's summary of that paper, because the network settings here block its host.

**Generating the function has a precedent that people use.** Isabelle's command does it, and its bounds are then ordinary theorems. We take that from it, and generate from the extracted program instead of the source, for the two reasons in [the problem](#the-problem).

**The shape of the count is standard.** A function's cost has the type `A → Nat × B`, as in Forster and Kunze, so that a function passed as an argument brings its cost with it. Calf also proves an amortized bound for a two-list queue. The inequality for one command is the "physicist's view" of amortized cost, equation (1) of [Grodin et al.](../bibliography.md#grodin-et-al-2026).

**On showing what is proved,** [SPARK](../bibliography.md#spark-users-guide) has both a scale of levels and a generated table that counts, for each kind of check, how many were proved, justified by hand or left unproved. We take the table and its refusal to leave a gap silent. Ours is written by hand, because a program does not say which claims it ought to have.

## The alternatives

| Alternative | For | Against |
| --- | --- | --- |
| **Do nothing, and measure** | Free. It finds most slow programs. | No statement holds for all inputs. The step count still helps here, so it comes first in the plan. |
| **The author places ticks** (Danielsson, `TimeM`, Findler) | Simple, and works today without any tool. The author can count only comparisons. | The count is a claim about the text. Both failures above pass it, and Feijoa's own drafts did. The program is also written in a monad, or twice. |
| **Generate the count from the source** (Isabelle, Danner and Licata) | Shorter terms, closer to what the author wrote. Works for polymorphic functions. | Misses what the extractor does. Our merge would have counted as linear while it was quadratic. It could return if extraction kept the source's cost, with a proof. |
| **A type theory with cost built in** (Calf) | The best language for bounds that compose, with abstraction built in | New rules in the kernel, the model and their proofs, and authors still place the ticks. It would not tie the count to extraction. Its main gain over plain pairs is that a program cannot tamper with its own cost (Calf §1.7.3), and nobody writes our counted functions by hand. |
| **Types that carry credits, with inference** ([automatic amortized analysis](../bibliography.md#grodin-et-al-2026)) | Finds many bounds without a proof | It needs its own type system. As a tool that proposes a credit function it would fit on top of this design. |
| **Separation logic with time credits** | Suits programs that change memory | Feijoa's programs have no memory to change. We read only Calf's account of it (§1.7.6). |
| **Prove the bound in Lean, about `CoreIR`** | No generated text. The tie to the program is direct. | Feijoa's authors would have to write Lean, and could not use the library's facts about their own data. |
| **Bound the machine code** (Certified Complexity) | The truest answer | It needs a verified compiler for Lean's output. None exists. Our bounds would carry over to one. |
| **Count number operations by their digits** | One claim covers everything | Every bound would carry the sizes of all numbers. A separate claim keeps both readable. For additions, a user of long numbers can multiply the two. A multiplication costs more than its digits. |

## The costs

- **Proofs depend on the extractor.** A change to it can change the constants, or the shape that `parts` states, and the proof has to follow. A slower program should break a proof. A faster one will too, and that is a nuisance. Room in the bound helps with constants and not with shapes.
- **Generated functions are hard to read.** The one for the scheduler is about 3,700 characters on one line. The author has to find the pieces for `parts`. Each loop now has a definition of its own and the text has lines, 55 for the queue. A program with a B-tree still has about 8,000, because extraction copies the tree's operations.
- **Bounds are for programs, not for polymorphic functions.** The extractor produces a program only for closed definitions on plain data. The library's counted versions cover any type of item, but each needs an entry that ties it to the extractor.
- **The generated function can be run only if `bnd` names its second part.** As the trial wrote it, `bnd` uses that part twice, and running the scheduler's takes 5 seconds for 4 turns, 12 for 10 and more than two minutes for 12. Since #593 is repaired, a `let` in `bnd` is enough: 4 turns and 1,000 turns both take under 0.1 s. We did not check the proofs of the trial with that `bnd`.
- **The table is one more thing to keep true.** The script finds a broken link, not a claim that has become too weak.

## What to build

Each step is useful without the next.

1. **The count. Built** ([log](../research-log/2026-12-30-step-counts.md)). `IRExpr.evalSteps` in [`Steps.lean`](../../Feijoa/Extract/CoreIR/Steps.lean) counts, `extract --run --steps` prints the count, and [`tests/steps.py`](../../tests/steps.py) gates the growth of a list of programs, among them the merge above. The function takes the count so far as an argument, so that a loop whose recursive call is the last thing that a turn does needs no stack for each turn. The trial's function and the generated one return the steps of each part instead, and `stepFun_sound` says that the two give the same total.
2. **The generated function. Built** ([log](../research-log/2026-12-31-counting-functions.md)). `extract --steps-module` writes it, with a definition for each loop, and `extract --counted-by` checks it, by the [theorem](#what-ties-a-bound-to-the-program) above. The code is in [`Feijoa/Extract/Counting/`](../../Feijoa/Extract/Counting/Defs.lean).
3. **The library:** the loop theorems, then a queue with its operations, their correctness and their bounds, and `lib/PROGRAMS.md` with its script. The queue is the first program with a row. `tick`, `bnd`, `GrowsLike` and `pay` are there since step 2. The queue with two lists, the map that is a list and the loop theorem for services have [their bounds](#what-the-library-provides) since `M12.14`. Since `M12.16` a bound can be proved for any finite map. The other structures, among them the tree, and `lib/PROGRAMS.md` are missing.
4. **Arithmetic.** A tactic for inequalities on natural numbers. It would shorten every one of these proofs, and others in the library. `sums` in [`Programs/Sums.fj`](../../lib/Programs/Sums.fj) does the last part, adding up facts that the author names.

A cell for steps says "proved" when the bound is proved and a gate runs `--counted-by` on its function. Without that check it says "tested".

The trial found three defects in extraction, #591, #592 and #593. All are repaired. The repairs changed the counts, so the bounds of the trial have to be measured again, with `--steps`.

## What is open

- **Will proofs stay easy for larger programs?** The largest one with a bound is the checker for SAT proofs, with 79 lines of program, and its bound took 681. The example in the trial had 19. Each loop is a definition now, but the counting module of a program with a B-tree has about 8,000 lines, and nobody has proved a bound on one. If finding the pieces takes longer than proving the bound, generate from the source and prove that extraction keeps its cost.
- **Checking a very long counting module.** Of the programs that we tried in the library and the examples, the elaborator takes every module. With the usual fuel it stops at that of 800 calls `add (nat_mod a 7) (…)` inside one another, which we made up. `--fuel 100000` is enough for it.
- **How often will a change to the extractor break proofs?** The first change after the trial did (#586, #592). It added three kinds of fold and three operations, so the Lean files of the trial, which name each kind, do not compile any more, and the trial [reruns only on the commit before it](../experiments/program-cost/run.py). The proofs about the three programs were not tried again. If most changes do, bounds should be stated up to a constant factor that the author does not choose.
- **Memory that is live at once, and the depth of the stack.** Neither is covered. The count could return the stack depth as well as the steps, in the same way.
- **Bounds that depend on more than size,** such as the number of repeated items, are possible and untried. So are lower bounds.
- **Effects.** This is about pure programs. [ADR-39](../decisions/adr-39-programs-with-effects.md) says how programs do input and output, and leaves open what that costs.
