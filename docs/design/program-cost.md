# How a Program Should State and Prove What It Costs

**Status:** proposal, 2026-12-30. [ADR-33](../decisions/adr-33-program-cost.md) adopts it. The first step of [what to build](#what-to-build) is built: Feijoa counts the steps of a run. It does not write the function that counts yet.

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

Sharing is also lost, in two ways ([#593](https://github.com/d2b4/feijoa/issues/593)). The elaborator puts the value of a `let` in the place of each use that it calls dependent, as it does under `snd` and in the first part of a pair. So a pair of which both parts are used is computed twice, and with nested pairs the number of copies doubles at each level. The extractor does the same with a `let` that builds a pair, when `fst` or `snd` reads that pair. In both, if the use is in a function, each call computes the value again. A cost read off the author's text would have been wrong for both reasons, and is still wrong for the second.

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
3. **Import the generated function.** For an entry `Queue.answers` the build writes a module with

   ```text
   def answers_steps (cs : List Nat) : Nat * List Nat := ...
   ```

   which gives the steps and the result. It is ordinary Feijoa, made of two operations: `tick n m` adds `n` steps to `m`, and `bnd m k` runs `m` and then `k`. Nobody edits it or checks it in.
4. **Prove a bound on it:**

   ```text
   theorem answers_bound (cs : List Nat) :
     leq (fst (answers_steps cs)) (add 15 (add (mul (size cs) 87) 1))
   ```

   The kernel checks this like any other theorem.

**The bound must be in terms of the size of the input,** with numbers written out, and may not repeat the program's own recursion. Feijoa's earlier attempt to count steps in its own checker had a bound that restated the code, and it was proved while the code took exponential time ([ADR-25](../decisions/adr-25-retire-monadtick.md)). Reviewers check this. The measured steps stand beside the bound, so a loose bound shows.

### What the library provides

**Loop theorems.** The potential method says: if each command's steps and the change in some stored credit come to at most `k`, a run of `n` commands takes about `k` times `n`. We proved this once for any type of command and state (`potential` in [`Steps.fj`](../experiments/program-cost/Steps.fj)). An author supplies the credit function and the inequality for one command.

**Bounds for operations.** Extraction copies a library function into each program that uses it, so the generated functions of two programs both contain the queue's steps. The library therefore ships a counted version of each operation, written once for any type of item, with its bound. The author's proof begins with an equation that says how the generated function is made of these pieces:

```text
theorem parts (n : Nat) (jobs : List Job) :
  robin_steps n jobs = tick 22 (then_ (goC n) jobs nil nil) := <i> robin_steps n jobs
```

It is proved by computation. If the library's counted version differs from what the extractor produced by a single step, the equation is refused, so nobody has to trust the hand-written copy.

### What we tried

Three programs, with [all files and a script](../experiments/program-cost/run.py) that reruns everything in about a minute:

| Program | Proved | Counted on large inputs | Lines of proof |
| --- | --- | --- | ---: |
| A queue made of two lists, run on `n` commands | `87n + 16` steps | 49 for each command | 36 |
| A scheduler in which jobs take turns, `n` turns. It uses the queue's operation with another type of item | `60n + 44` | 46 for each turn | 48 |
| A merge written with one recursion on a number, `n` items in all | `50n + 39` | 45 for each item | 133 |

The first two rest on the library's 36 lines about the queue. The first also uses the loop theorem, which with `tick` and `bnd` takes 42. The scheduler could not, because its loop runs on a number and the theorem is about lists, so a library needs one for each kind of loop. The merge shares only `tick` and `bnd`, and about two fifths of its lines are arithmetic on natural numbers. `ring` and `linarith` do not cover that, because they need a commutative ring and an ordered field. No proof has an assumption. Checking takes 1 to 5 seconds each.

The generated functions agree with the count in Lean on six inputs of up to seven items. That they always agree is not proved.

### What ties a bound to the program

A bound is proved about a term of Feijoa. It is worth something only if that term returns the steps of the extracted program. Three statements give that, for an extracted program `e`. The first two are proved, in [`Tie.lean`](../experiments/program-cost/Tie.lean), with no axioms beyond Lean's `propext` and `Quot.sound`:

1. **The count is a program.** `IRExpr.count e` is another `CoreIR` program, and evaluating it gives exactly the count: `e.count.eval ρ = e.steps ρ` (`eval_count`).
2. **The count returns the program's own result** beside the steps. For data the two are equal, and functions take equal arguments to equal results (`steps_same`).
3. **Owed: every `CoreIR` program is the value of a core term.** A function `quote` turns a closed `CoreIR` program `c` of type `T` into a core term, and `ExtRel S ⌜T⌝ (quote c) (some T) (c.eval ())` holds, where `⌜T⌝` is the core type for `T`. `ExtRel` is the relation in which [extraction's own theorem](extraction.md) `extractToIR_sound_erased` is stated. That theorem goes from a core term to a program. This one goes back, by induction on `c`.

The count that `--steps` prints has its own proof of the second statement, `IRExpr.runSteps_eq` in [`StepsSound.lean`](../../Feijoa/Extract/CoreIR/StepsSound.lean), for the kinds of expression that `CoreIR` has today. The files of the trial know only those of the commit before #606.

Applied to `e.count`, the three say that for all inputs `quote e.count` equals the steps and the result. **So the theorems are about core terms and not about text.** The text that an author reads is elaborated like any other, and the build then has the kernel check that the result equals `quote e.count` by computation. An error of the printer or the elaborator is caught there, for each program.

**The generator therefore has to write what `count` says.** The one that we tried writes a tidier function, which adds up the fixed steps first. For all three programs the kernel refused the equation between the two (`PATH_BOUNDARY_MISMATCH`). They add the same numbers in another order, and that takes a proof. Step 2 below has to give `count` the tidy order and prove `eval_count` again for it.

**If the third statement cannot be proved,** the fallback is a check for each program. Extract the generated function too. By the existing theorem the term equals what that second program computes, so a proof in Lean that the second program computes the same as `e.count`, for all inputs, closes the gap for that program. Comparing the two on some inputs, as the trial does, is a test. A bound whose tie is only tested is shown as tested.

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

For the queue of the trial the row would read:

| Program | Result | Steps | Number sizes | Memory | Speed |
| --- | --- | --- | --- | --- | --- |
| `Queue.answers` | Not stated | Tested: `87n + 16`, proved for the generated function, which agrees with the count on two inputs | Not stated | Not stated | Not stated. It did not compile when the trial ran ([#591](https://github.com/d2b4/feijoa/issues/591), since repaired) |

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
| **This design** | Operations of the extracted program | Feijoa generates the function | Two of three statements proved. The third is owed, and until then the tie is tested on six inputs. It ends at `CoreIR`, before Lean's compiler. |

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
- **Generated functions are hard to read.** The one for the scheduler is about 3,700 characters on one line. The author has to find the pieces for `parts`. Giving each loop its own definition would help, and is part of step 2 below.
- **Bounds are for programs, not for polymorphic functions.** The extractor produces a program only for closed definitions on plain data. The library's counted versions cover any type of item, but each needs an entry that ties it to the extractor.
- **The generated function is for proofs, not for running, until [#593](https://github.com/d2b4/feijoa/issues/593) is fixed.** Running the scheduler's takes 5 seconds for 4 turns, 12 for 10 and more than two minutes for 12, while the program itself takes 0.03. `bnd` uses its second part twice, and extraction computes such a value again at each use, even when it is named with `let`. So the generator can be tested only on small inputs today. The count in Lean is linear, and is the one to run.
- **The table is one more thing to keep true.** The script finds a broken link, not a claim that has become too weak.

## What to build

Each step is useful without the next, and step 3 waits for step 2.

1. **The count. Built** ([log](../research-log/2026-12-30-step-counts.md)). `IRExpr.evalSteps` in [`Steps.lean`](../../Feijoa/Extract/CoreIR/Steps.lean) counts, `extract --run --steps` prints the count, and [`tests/steps.py`](../../tests/steps.py) gates the growth of eleven programs, among them the merge above. The function takes the count so far as an argument, so that long loops do not run out of stack. The trial's function, and the `count` of step 2, return the steps of each part instead. Step 2 has to prove that the two give the same total.
2. **The generated function,** written by `feijoa extract` and by the Bazel build, with a definition for each loop. Move `count` and its two theorems from the trial into `Feijoa/Extract`, in the order that the text should have, and prove the [third statement](#what-ties-a-bound-to-the-program).
3. **The library:** `tick`, `bnd` and the loop theorems, then a queue with its operations, their correctness and their bounds, and `lib/PROGRAMS.md` with its script. The queue is the first program with a row. **The library does not start to collect bounds before step 2 has its theorem or its fallback,** because the bounds are what would be costly to redo.
4. **Arithmetic.** A tactic for inequalities on natural numbers. It would shorten every one of these proofs, and others in the library.

Until the tie is proved, in general or for the program in question, a cell for steps says "tested", even where the bound on the generated function is proved.

The trial found three defects in extraction. #591 and #592 are repaired, and [#593](https://github.com/d2b4/feijoa/issues/593) is open. Fixing it does not depend on this plan. The plan depends on it in two ways. The repair changes counts, so it is best done before many bounds exist. And #593 limits how far the generator can be tested.

## What is open

- **Can the third statement be proved at a fair cost?** It is untried. The theorem in the other direction takes some thousands of lines, most of them about proofs and transports that extraction erases, and `quote` meets neither. If it cannot, the fallback decides whether this design is still worth its cost.
- **Will `parts` stay easy for larger programs?** The largest one here is a 14-line program. If finding the pieces takes longer than proving the bound, generate from the source and prove that extraction keeps its cost.
- **How often will a change to the extractor break proofs?** The first change after the trial did (#586, #592). It added three kinds of fold and three operations, so the Lean files of the trial, which name each kind, do not compile any more, and the trial [reruns only on the commit before it](../experiments/program-cost/run.py). The proofs about the three programs were not tried again. If most changes do, bounds should be stated up to a constant factor that the author does not choose.
- **Memory that is live at once, and the depth of the stack.** Neither is covered. The count could return the stack depth as well as the steps, in the same way.
- **Bounds that depend on more than size,** such as the number of repeated items, are possible and untried. So are lower bounds.
- **Effects.** This is about pure programs. [The vision](../vision.md#open-questions) leaves effects open.
