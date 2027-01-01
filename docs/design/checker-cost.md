# What a Proof That Feijoa is Fast Has to Say

**Status:** proposal, 2026-12-31. [ADR-41](../decisions/adr-41-checker-cost.md) adopts it, and [ADR-45](../decisions/adr-45-bounds-per-phase.md) adds [the rule](#the-rule) and [the table of phases](#the-phases). It adds to [proof coverage](proof-coverage.md) (ADR-40), which decides how the steps of Feijoa's own functions are counted. It changes nothing in the checker by itself.

**The questions.** Feijoa's own Lean code has often taken exponential time. What would prove that it is efficient? And is that the right way to prove it for the programs that users write in Feijoa?

**The answer in short:**

1. **A bound on the steps of each function is needed and is not enough.** It would have ruled out 9 to 14 of the 29 slowdowns that we had recorded in Feijoa's own code.
2. **A pass that builds terms also needs a bound on the size of its result,** from the source of a declaration to its core. Functions with linear bounds can make an exponential program ([proved](#why-a-bound-on-steps-is-not-enough)).
3. **A checked search asks no question twice, and is told the choices that multiply its questions.** Memoization does the first. For the second, the untrusted part that made such a choice writes it down. In a trial on Feijoa's matcher, 17,701 comparisons fell to 2,874 with a table, and to 42 when core also said which `let`s it keeps.
4. **For evaluation and the comparison of terms, no useful bound in the size of the terms exists,** as long as the terms are all that the checker gets. There we claim that no work is repeated and that one step costs little, also in what it reads, and we test how the time grows.
5. **Users' programs get the same method and not the same claims.** In both cases Feijoa generates the count from the code, tests it at growing sizes, and proves a bound in the size of the input. The two counts are made on different code, and proved in different systems ([table](#users-programs-and-feijoas-own-code)).

## The problem

The sponsor asked on 2026-12-31 for a way to prove that Feijoa's code is efficient. ADR-40 now generates a function that counts the steps of another. It kept a list of the 553 recursive functions without a bound, and says that some will stay on the list, because they evaluate or search. This document says what to prove for those, and what a bound on steps misses for the rest.

We sorted 34 slowdowns by what would have ruled each one out: the 32 that ADR-40 counted, [#668](https://github.com/d2b4/feijoa/issues/668) and [#673](https://github.com/d2b4/feijoa/issues/673). Five are in programs that Feijoa extracted, and belong to [ADR-33](../decisions/adr-33-program-cost.md). These are the other 29. The [log](../research-log/2026-12-31-checker-cost.md) names the issues and gives the reason for each.

| What would have ruled it out | Slowdowns |
| --- | ---: |
| A bound on steps in the size of the input | 9 |
| A bound on the size of the result | 7 |
| No question asked twice, in a search or an evaluation | 6 |
| A bound on the number of cases that a search visits | 2 |
| An audit of the compiled code of named functions | 3 |
| None of these: one is about the length of numbers, and one was a constant factor of three | 2 |

Some fit two rows, and we put each where its cause is. A proof of a bound on steps would also have failed for five of the repeated questions and long lists of cases (#152, #301, #617, #632, #661), so the 9 can be read as 14. Five of the 9 were polynomial and not exponential. So a bound has to be tight enough to show it: a proof of `size ^ 3` would have hidden them.

**Four more came out of testing this design,** each on a correct file. For each search and each comparison in the code, an agent asked what it repeats, and wrote a file that makes it do so:

| Defect | Time |
| --- | --- |
| The matcher pairs `let`s of equal value in every possible way ([#673](https://github.com/d2b4/feijoa/issues/673)) | 29 s at 20 `let`s |
| The comparison of terms asks each question again ([#677](https://github.com/d2b4/feijoa/issues/677)) | 8.6 s at 20 definitions |
| The elaborator elaborates nested codes for types twice at each level ([#681](https://github.com/d2b4/feijoa/issues/681)) | 3.6 s at 22 levels |
| The elaborator copies a `let` that a type depends on ([#680](https://github.com/d2b4/feijoa/issues/680)) | 4 s at 18 `let`s |

## The rule

Hours after ADR-40 was merged, a change to the extractor (#655) passed its gate and made some programs ten times slower to extract ([#697](https://github.com/d2b4/feijoa/issues/697)). It looked up each term by a hash, and proved that the hash takes at most five steps for each node. The bound was true, and in the size of the term written out. The slow terms had shared parts, so they were far larger written out than stored. Eight more functions got a line on the list of gaps and no bound at all. The sponsor then asked for proofs of efficiency instead of repairs one by one, and whether the theory of algorithms fits better than counting steps. This rule answers both, and has five parts:

1. **Start from the problem.** For a phase or a search, name the standard problem that it solves, the best known algorithm with its cost and a source, and the algorithm that Feijoa uses, with the reason if it costs more. [The table below](#the-phases) has this for each phase. A change of the algorithm changes the table. Counting steps is only how the claim is then proved.
2. **A phase has one theorem,** which bounds all its steps and shows the degree. [`cost_phases.txt`](../../scripts/gates/cost_phases.txt) names it, or the issue for it. Bounds for single functions are lemmas: they can all hold while the phase is slow, as the [next section](#why-a-bound-on-steps-is-not-enough) proves.
3. **A new recursive function comes with a proved bound, and so does one that changes.** The functions that had none when the rule began are on [`cost_gaps.txt`](../../scripts/gates/cost_gaps.txt), each with a fingerprint of its definition. Taking `private` away is no change, and a line gets another kind when a bound on the calls of its function is proved. `//:cost_coverage_test` refuses a function that has neither a bound nor a line, and [`cost_list.py`](../../scripts/gates/cost_list.py) a line that is new. So the list only gets shorter. The second check compares with `main`. `scripts/verify.sh` runs it, here and in the run on GitHub that decides merges, and `bazel test //...` alone does not. A function that isn't recursive needs no bound of its own, though it may loop through `List.foldl`: its steps count in the bounds of its callers, if they have one.
4. **The bound is in the right size.**
   - Up to core, that is the size written out. Reading, elaborating and matching work on text and on its translation, and [the size of core](#1-functions-that-walk-their-input) is to have its own bound.
   - For the terms that evaluation and extraction build, it is not. Such a term can have `k + 1` stored nodes and size `2 ^ k` ([`Tm.size_not_bounded_by_stored`](../../Feijoa/Cost/Stored.lean)). There a bound uses the number of stored nodes (`Tm.StoredIn`), a height, the length of a list, the number of variables, or a fixed limit. A bound in the size written out leaves the function on the list, marked `written`.
5. **An exception is visible.** Where no bound is possible yet, or ever, a line in [`cost_exceptions.txt`](../../scripts/gates/cost_exceptions.txt) names the function and gives an issue or the reason. The pull request says for each what is claimed instead: the number of different questions times the cost of one, or that no work is repeated. It can be merged only if each approval names the line and says that it accepts it.

**The order of work** is the order of `cost_gaps.txt`. First come the functions that call themselves more than once on one way through their body, because only there can the work double with each level. Then come those that count down a number, those with a bound in the wrong size, and last those that visit each part of their argument once.

**Would it have stopped the changes that were slow?** We ran the new tool on the commits before and after the change behind #697. It refuses 22 functions and 3 counts written by hand. Among them are the hash of a term, the renumbering of its variables and the walk that finds what a term uses, which are the ones that were slow. On the matcher as it was before #689 it puts `checkBody`, the source of #673, among the functions that can double. It can't see everything: a term that is built twice, or an attempt that a search forgets ([#703](https://github.com/d2b4/feijoa/issues/703), repaired by #710), shows only in the theorem for the phase. That defect was found by writing down what the theorem for the extractor would have to assume.

## The phases

| Phase | Problem, and the best known cost | Feijoa's algorithm | What to prove |
| --- | --- | --- | --- |
| Read | Parsing with one token of lookahead (LL(1)). Linear in the text ([Lasser et al.](../bibliography.md#lasser-et-al-2019)) | Recursive descent, which tries a second way in some places | Linear in the number of characters. Not proved yet ([#737](https://github.com/d2b4/feijoa/issues/737)) |
| Elaborate | Inferring what the text leaves out. With unknown functions this is undecidable ([Goldfarb](../bibliography.md#goldfarb-1981)), and decidable where an unknown is applied to different variables ([Miller](../bibliography.md#miller-1991)) | Bidirectional checking, with Miller's kind of unification, and evaluation where types are compared | Each part of the text is elaborated a fixed number of times, and core is polynomial in the text. Not true today (#681, #680). Unification and evaluation count apart |
| Match | Is there a derivation by a fixed set of rules? The number of facts and partial matches ([Ganzinger and McAllester](../bibliography.md#ganzinger-and-mcallester-2002)), so with a table the number of different questions times the cost of one | The same, with a table and marks (#689) | The number of different questions is polynomial in text and core (#685) |
| Check | Comparing terms by evaluation. No useful bound in their size ([Courant and Leroy](../bibliography.md#courant-and-leroy-2026)). If they are equal without evaluation, linear in the stored size ([Condoluci et al.](../bibliography.md#condoluci-et-al-2019)) | Evaluation with shared work (ADR-36). The comparison is memoized ([ADR-44](../decisions/adr-44-conversion-table.md)) | Proved for one comparison: its steps are bounded by the different questions and their written-out sizes, with [further terms](conversion-table.md#what-is-proved) for the questions that are too large to keep and for the answers that the table already had (`Question.stored_steps_le`). The same terms under more variables are not a new question. Still owed: a bound in the sizes that are stored, for the steps ([#752](https://github.com/d2b4/feijoa/issues/752)) and for what one step costs (#730) |
| Extract | A search that tries ways in order. With a table of all results, the number of different questions ([Ford](../bibliography.md#ford-2002), for parsing) | A table of the attempts that failed. A success is not stored, because the translated part depends on where it stands | The number of different failed attempts times the cost of one, plus the size of the program that comes out. Proved for the number of attempts ([`lowerTm_asked_le`](extraction-search.md#what-is-proved), #690) and for a look-up in the table. What an attempt itself costs has no bound yet ([#736](https://github.com/d2b4/feijoa/issues/736)) |
| Extract, the passes over the program | Simplifying with the uses of each variable counted in one walk ([Peyton Jones and Marlow](../bibliography.md#peyton-jones-and-marlow-1999)). About linear in the program, if a variable is found in one step | The same, with a walk again wherever a value goes in. A variable is its number of binders away | On the order of `n⁴` for the simplifier and for the pass that makes loops ([what is proved](extraction.md#recursions-over-the-numbers-below-n-615)). In a chain of `let`s the time grows with the square. The other passes have no bound ([#669](https://github.com/d2b4/feijoa/issues/669)) |

Finding out whether faces cover a face can encode 3-SAT, so no polynomial bound is known, in any phase.

**Looking up a term in a table** is a problem of its own, because two terms may be equal up to the names or numbers of their variables. A hash of a whole term walks it at each lookup, and with de Bruijn indices the hash of a part changes with its place. [Maziarz et al.](../bibliography.md#maziarz-et-al-2021) hash all parts of a term together in `O(n (log n)²)`, in the size written out. We know of no such result for the stored size. The extractor stops each walk after a fixed number of nodes ([ADR-42](../decisions/adr-42-extraction-search.md)).

## Why a bound on steps is not enough

A step can use a value twice at no cost. The result then takes little memory, and is twice as large when it is written out, which is the size that the next function pays for:

```lean
def double (t : T) : T := .node t t
```

[`Chain.lean`](../experiments/checker-cost/Chain.lean) proves that `double` takes one step, that `k` calls of it take at most `2k + 1`, and that reading a term takes at most as many steps as its size. It also proves that doubling `k` times and then reading takes at least `2 ^ k`. So with every line of the list of gaps gone, Feijoa could still take exponential time. This has happened: a `let` that is used twice was copied at each level (#98, and today #680), a rule of composition copied its tube twice (#493, #503), and the extractor writes a function out at each call ([#664](https://github.com/d2b4/feijoa/issues/664), 16 small functions, 25 MB).

**It happened again on the day of this proposal, with the bounds in place** ([#697](https://github.com/d2b4/feijoa/issues/697)). [#655](https://github.com/d2b4/feijoa/pull/655) made the extractor remember the terms that it could not translate, and look each term up before it tries it. It came with proved bounds for the functions that compute and search the hash of a term, most of them linear. They are true. But they are in the size of the term written out, and the terms come from evaluation and share their parts. We built the program with and without #655: `repeated_in 19` takes 44 s to extract instead of 4.3 s, with the same result, and the added time doubles with each step of `n` ([log](../research-log/2026-12-31-lookup-cost.md)). [`Lookup.lean`](../experiments/checker-cost/Lookup.lean) proves the general case: `k` steps that each build one node take at least `2 ^ k - 1` steps in all, if a function with a linear bound reads the term before each. The rule for this is [below](#work-beside-an-evaluation).

## The design

### 1. Functions that walk their input

Most of the 553 functions are of this kind: the parser, substitution, the printer, the passes over `CoreIR`, the coding of files. ADR-40 stands for them. We add two things.

- **The bound shows its degree.** It is linear, or it says why not. A square or a cube goes in the statement and in the pull request, so that a reviewer sees it.
- **A pass that returns a term, a type or a program has a second theorem,** which bounds the size of the result by a polynomial in the size of the source. "Size" is the size written out, with shared parts counted each time, because that is what the next function pays for. This holds up to core. For the terms that evaluation builds, see [the rule](#the-rule), part 4.

**The second theorem has to be about the whole pass.** A bound for one step is easy to prove and can allow the defect. `double` has a result of size `2n + 1`. `finishLetIn_size_le`, proved today, allows one copy of the value for each use of a `let`, and it stood while #98 was open. In a chain such factors multiply. For a single step only one form is safe: the result is at most the sum of its parts plus a constant, with each part counted once. A step that needs a part twice then has to share it.

The aim for the front end is one theorem: the core of a declaration without tactics is at most a stated polynomial in the size of its source. It is not true today, because of #680. So the theorem has to name what it leaves out, and that is useful to know.

### 2. Functions that search

A search tries more than one way: the matcher, the elaborator where it tries again with an expected type, the extractor's attempts to translate a term, unification, instance search, the solver for faces. Call each call with its arguments a **question**. A search is slow when it asks a question again, or when there are too many different ones. The first two steps cure one each, and the third is for what remains.

**First: ask no question twice.** The search keeps a table of the questions that it has answered. [`Ask.lean`](../experiments/checker-cost/Ask.lean) defines this for any function `next` that lists the ways to answer a question, and proves:

```lean
theorem work_le (hq : q ∈ U) (hn : m q < n) : (solve next cost n q {}).2.work ≤ (U.map cost).sum
theorem solve_iff (hq : q ∈ U) (hn : m q < n) : (solve next cost n q {}).1 = true ↔ Yes next q
```

Here `U` is any set of questions that contains the first one and is closed under `next`, `cost q` is what it takes to list the ways of `q` and go through them, and `m` is a measure that gets smaller from each question to those it leads to. **`cost q` has to include looking up the questions of these ways.** The theorem does not count that by itself, and a lookup in the table of #655 could cost exponentially more than the work that it guards. The first theorem says that every question is paid for once, and the second that yes and no are both right. The measure is needed. Two reviewers of an earlier version found that a "no" can be wrong if it is remembered while the question is still open, or because the fuel ran out. So a table comes with three proofs: the measure, a polynomial bound on the length of `U`, and one on `cost`.

**Second: write down a choice that multiplies the questions.** If a choice changes every question after it, `n` such choices make up to `2 ^ n` different questions, and no table helps. Before the matcher runs, the untrusted elaborator has already chosen. It leaves a mark, and the checked part skips the ways that do not fit the mark. The mark is not trusted. It only takes ways away, so a wrong one can lead to a refusal and never to a wrong yes:

```lean
theorem Yes.mono (h : ∀ q, ∀ w ∈ next' q, w ∈ next q) : Yes next' q → Yes next q
```

At the far end every choice is written down. Then the checked part does not search at all, needs no table, and makes at most one comparison for each entry of the record (`follow_iff`). We mark only what the table cannot cure, because marks have to be made and stored, and a record of everything has an entry for each step of the derivation, also where the same part comes up again.

**Third: treat it like evaluation.** Some searches have no polynomial bound to find. Deciding which faces cover a face can encode satisfiability of formulas (3-SAT). The extractor runs a recursion over a number in the source. For these, and for unification and instance search, we claim what the next part claims.

**The matcher needs the first two.** We ran its real comparison of a declaration's body, `checkBody`, in four forms ([`Matcher.lean`](../experiments/checker-cost/Matcher.lean)). The answers are the same each time, and the columns count comparisons and not time:

| Input | As it was | With a table | With a table and marks | With a full record |
| --- | ---: | ---: | ---: | ---: |
| `true` against `false`, each under 10 annotations, refused (#668) | 4,094 | 77 | 77 | no record exists |
| the same with `true` twice, accepted | 22 | 13 | 13 | 22 |
| 10 `let`s, every other one kept, accepted (#673) | 17,701 | 2,874 | 42 | 42 |
| 6 `let`s that each use the one before twice, accepted | 262 | 22 | 22 | 262 |

The table repairs #668. For #673 it only helps, because the matcher does not know which `let`s the elaborator kept, and each guess gives other questions. The marks in the trial say that and nothing else: each names the `let`, and no two have the same name.

**Someone else came to the same repair,** starting from the matcher and not from this proposal. Pull request [#689](https://github.com/d2b4/feijoa/pull/689), open when this was written, gives the matcher a table with the proofs asked for above, except the bound on the number of questions ([#685](https://github.com/d2b4/feijoa/issues/685)). In core, a `let` that is kept carries the size of that `let` in the text. A `let` never has the size of one inside it. Two others can have the same size, and then the matcher tries both. The relation that the matcher's theorems speak about asks for that size, so they still say that the matcher accepts exactly what the relation allows. It also tried the table alone, and reports 2.8 s at 18 `let`s, and less than 0.01 s with the sizes.

### 3. Evaluation and the comparison of terms

Both run the user's program, so their work cannot be bounded by the size of the input. For the comparison this is a theorem about the problem and not about our code: "There is no useful upper bound as a function of the size n of the input terms", because it is as hard as a tower of exponentials, already for simply typed terms ([Courant and Leroy](../bibliography.md#courant-and-leroy-2026), §9). What can be claimed, from the strongest to the weakest:

1. **Nothing is computed twice.** ADR-36 decides this for the evaluator. **It leaves the comparison open, and the comparison repeats its questions too** (#677). Lean's kernel keeps a table of the comparisons that succeeded. It also keeps one of pairs whose arguments did not match, so that it does not try that shortcut again ([source](../bibliography.md#lean-4-kernel-evaluator)). That second table does not say that the terms differ, and ours must not either. With all work shared, a bound of a useful form exists on paper: the size of the terms times the number of reductions to their full normal forms (Condoluci 2020, as [Courant and Leroy](../bibliography.md#courant-and-leroy-2026) report in §9). Our comparison could take exponentially longer than that. Since [ADR-44](../decisions/adr-44-conversion-table.md) it keeps its answers in a table, and looks a question up without the variables that it does not use. What is left is a question that is very large when written out ([#752](https://github.com/d2b4/feijoa/issues/752)).
2. **One step costs little.** Each rule of the evaluator makes a stated number of new nodes, and shares a part that it needs twice. This is part 1 again, for one step. It would have ruled out #493 and #503.
3. **The growth is tested** on families of input that are generated and not taken from past incidents, among them refused ones ([#521](https://github.com/d2b4/feijoa/issues/521)).

What remains is the user's own program: a proof by computation takes as long as the computation.

#### Work beside an evaluation

**It has a bound without the size of the term.** The second claim above counts the nodes that a step makes. It says nothing about the nodes that it reads, and #655 only added reading. The rule is for each function that the evaluator, the comparison or the extractor runs at a step, on a term that was computed. A bound in `size` does not count there, unless a theorem bounds that size. There are three ways to meet the rule:

| Way | What the theorem bounds the steps by | What it costs |
| --- | --- | --- |
| **Stop** after a fixed number of nodes | `c * limit`, as `look_steps_le` in [`Lookup.lean`](../experiments/checker-cost/Lookup.lean) does for a small model. `lookSome_le` proves that the whole is then linear in the number of steps | What lies beyond the limit is not seen |
| **Store** the result in each node when it is built | A constant | A field in the type of terms, which the kernel, the model and the proofs share. Each function that builds a term has to fill it, and it has to be right |
| **Keep terms in a table,** where a part is a number, and equal parts have the same one | A constant for each lookup, and a constant for each different part that is added | The terms have to be made in the table from the start, because turning an ordinary term into a table reads all of it |

A Lean function on an ordinary term cannot read each shared part once, since it cannot tell that two parts are one object in memory. In the definition, which is what we count, they are two. That takes the third way.

**Other systems use the last two.** In Lean each node of a term holds its hash ([source](../bibliography.md#lean-4-kernel-evaluator)). Rocq weighs all three in a comment ([source](../bibliography.md#rocq-shared-terms)). It does not stop at a limit, because the large numerals `S (S …)` then have the same hash. It does not store a hash in each term, because most terms are small and would take more memory. For checking types it builds a table of the term, where equal parts are shared, each has its hash, and variables with different types are kept apart. In Agda 2.8 terms hold no hash ([source](../bibliography.md#agda-terms)). We did not look for how it finds a term in a table.

**For the lookup of failed terms we propose the first way** ([#698](https://github.com/d2b4/feijoa/issues/698)). It is a change to a few functions of the extractor. The theorem to prove bounds the steps of `Failed.why?` in the limit, the height of the tree of failed terms and the number of variables in scope. For the lookup of #655 that is false, so nobody could have proved it.

**What the limit costs:** a term above it is not remembered. So it is tried again at each level, and a chain around such a term takes exponential time as it did before #655. The limit has to be far above the terms of the chains that #655 repaired, and nobody has measured where that is. If a program has failed terms above any limit that is fast enough, the third way is the one to take. It has no such gap. The evaluator of ADR-36 already keeps its values in a table, but it gives them back as ordinary terms, so the extractor would have to work on that table. The second way loses nothing either, but it changes the type that all our theorems are about, to speed up one lookup.

The repair of the slowdown ([#702](https://github.com/d2b4/feijoa/pull/702), open when this was written) makes the full reading rare, and leaves the theorem open. Since then the lookup stops after 65,536 nodes, and the theorem is proved ([The search for a translation](extraction-search.md)). The largest failed term in `lib/` and `examples/` has 1,874 nodes.

**Substitution and shifting** have bounds in the size of the term too, and the evaluator runs them at its steps. For most of these the cure is the evaluator of ADR-36, which runs terms in an environment instead of substituting. It does not meet the rule in full: it reads the term of a waiting step to find its variables (`Tm.used`, with a bound in the size), [at most once for each step](shared-evaluation.md#the-design), where substitution copies the term.

**So the tests of growth need two more things:**

- **A family whose terms share their parts.** The tests of #655 had chains of nested calls, whose terms are small. The generated count shows the defect without any timing: on a pair of a pair of a pair, with the same term on both sides, the count of the real `Tm.fold` is 2,043 at 8 levels, 32,763 at 12 and 524,283 at 16 ([`Real.lean`](../experiments/checker-cost/Real.lean)).
- **The time of large programs before and after a change,** also of programs that the change is not about. #655 also doubled the time of a search over all pairs of `Fin 200`, by reading the types of hundreds of variables. That is polynomial, and only such a comparison shows it.

### 4. What a proof cannot show here

The count is read off the Lean definition. Three things are outside it, and keep their gates: what the compiler does ([ADR-24](../decisions/adr-24-cbv-trap-gate.md) and the lists of allowed closures, which cover only the functions they name), the time of operations on long numbers (#629), and constant factors.

## Users' programs and Feijoa's own code

| | Feijoa's own functions | A user's program |
| --- | --- | --- |
| What is counted | Calls, in the Lean definition | Operations of the extracted `CoreIR` program |
| Why there | Lean has no smaller form that we can reason about | The extractor can change the cost, and did (#592) |
| Who writes the count | `count_steps` | `feijoa extract --steps-module` |
| Where the bound is proved | In Lean | In Feijoa, with the library's facts about the user's own data |
| What ties the count to what runs | Trust in `count_steps`, and tests | A theorem: `--counted-by` accepts a function only if it returns the steps of the extracted program ([what it says](program-cost.md#what-ties-a-bound-to-the-program)) |
| What is claimed | A bound in the size of the input, a bound in the number of different questions, or no repeated work, by the kind of function | A bound in the size of the input, and one on the size of numbers |
| What is not | The compiled code: Lean's compiler is the last step of both | The same |

**The method is the same** because the reasons are. A count written by hand drifts from the code or changes it. A bound that repeats the code proves nothing, as ADR-25 found. And a count can be run before anything is proved, which finds most defects.

**The claims differ for two reasons.** A user's certified program is a finished product with a known input, so a bound in the size of the input is what its reader wants. And a checker has to run whatever it is given, so for its central part no such bound can exist.

**Can one tool serve both?** Not today. Counting Feijoa's functions in Lean's compiled form, as users' programs are counted, would need a formal meaning for that form, and Lean gives none. The other way round, counting a user's program in its source gives wrong answers until the extractor is proved to keep the cost. What the two can share is the rules for a bound, the words for what is proved (*proved, tested, measured, not stated*), and the potential method.

One thing connects them. To check and extract a program is work of Feijoa's own functions, and it can take exponential time for a program that runs fast (#664). A bound on the user's program does not say how long it takes to build.

## What others do

We compare them on what this proposal changes: what the work is bounded by, for a checker of types or terms.

| System | Bounded by | Status |
| --- | --- | --- |
| [Courant and Leroy](../bibliography.md#courant-and-leroy-2026), comparison of terms, in Rocq | An exponential in the size of the smallest proof that the terms are equal or differ, for one version of the algorithm | On paper. The Rocq proof is about correctness. Comparisons are not shared, and §6.3 says that this can repeat them exponentially often, with sharing as the cure |
| [Condoluci, Accattoli and Sacerdoti Coen](../bibliography.md#condoluci-et-al-2019) | Equality of terms with sharing: linear in their size with sharing | On paper |
| [Accattoli, Condoluci and Sacerdoti Coen](../bibliography.md#accattoli-et-al-2021), evaluation | The size of the input times the number of reductions | On paper |
| [Ganzinger and McAllester](../bibliography.md#ganzinger-and-mcallester-2002), algorithms written as inference rules | The number of facts and of partial matches of rules | A general theorem, on paper. Our `work_le` is a small case of the idea, proved in Lean: its questions are the facts, and `cost` stands for the partial matches |
| [Metamath Zero](../bibliography.md#carneiro-2019) | The length of the proof times the longest statement. The proof says where to unfold a definition, so the checker does not look for it | On paper |
| [Lean's kernel](../bibliography.md#lean-4-kernel-evaluator) | Nothing is stated. It keeps tables of inferred types, of reduced terms, of comparisons that succeeded, and of a shortcut that failed | Practice |
| [Isabelle's time functions](../bibliography.md#isabelle-time-functions) | The size of the input, for the functions of a library | Proved, with a generated count that is trusted, as in ADR-40 |
| This proposal | One of three, by the kind of function | The theorems about tables, marks and records are proved. The bounds are to be proved pass by pass |

We found no proof assistant with a machine-checked bound on the time of its own checker. We searched for verified conversion checkers, for tools that generate running-time functions in Lean, and for time bounds of type checkers. We take from Metamath Zero, and from the conclusion of Courant and Leroy, that a checker which is told a choice does not have to look for it, from Ganzinger and McAllester that the thing to count in a search is distinct questions, and from Courant and Leroy that the size of the input is the wrong measure for a comparison.

[Guéneau, Charguéraud and Pottier](../bibliography.md#guéneau-et-al-2018) warn about bounds with exact constants, because a caller's proof breaks when a constant changes, and about `O` in an induction, which can prove false things. Our bounds have numbers in them, and hold for all inputs. If repairing constants becomes a burden, the way out is to state "for some constant" at the outside and keep numbers inside the proof.

## Alternatives

| Alternative | Why not |
| --- | --- |
| **Do nothing beyond ADR-40** | It covers 9 to 14 of the 29, and its list would look finished while terms can still double in size |
| **A table alone in the matcher** | It leaves #673 exponential |
| **A record of every choice in the matcher, and no table.** An earlier version of this proposal chose this | It repairs both defects too. But the elaborator would have to write it, core files would have to hold it, and the matcher would be complete only for those who have the right record. The marks need one number for each `let` that is kept |
| **Record the choices in each comparison of terms too,** as Metamath Zero does for every step, and as [Courant and Leroy](../bibliography.md#courant-and-leroy-2026) suggest in their conclusion for the unfoldings that are not obvious | It would give the kernel a bound in the size of the record. The record can be as long as the computation, and core files would hold it. The [design](conversion-table.md#alternatives) for #677 weighs it |
| **A limit on the total number of steps** ([step budget](step-budget.md)) | It turns a hang into a refusal. The correct file of #673 would be refused. It can stand beside this proposal |
| **Count in Lean's compiled code** ([#521](https://github.com/d2b4/feijoa/issues/521)) | It measures and proves nothing about other input. It is the best test for the parts without a bound, because it can also count repeated questions |
| **Relational cost analysis or credits in types** | They need another type system. Our functions are ordinary Lean |
| **Write the searching parts as inference rules with a general engine** (Ganzinger and McAllester) | The theorem would come for free. The code of the matcher and its proofs would have to be written again, and the number of facts would still have to be bounded by hand |
| **Write Feijoa's checker in Feijoa,** and use ADR-33 for both | One method for everything. It is a rewrite of the whole program, and the checker is not a total function on plain data without its fuel |

## The costs

- **More to prove.** A generic attempt is no substitute for that. We ran `count_steps` and one tactic on all 553 functions, with no help by hand. 59 got a proved linear bound, where a number such as the fuel counts with its value, and 225 more a count without a bound. For 234 the count could not be made, mostly because a function takes an operation of an unknown instance (a class argument) or gets a function as data. The other 35 gave no answer in ten minutes for their module.
- **A table is more code to trust or to prove,** and it takes memory. It needs a fast test whether two questions are equal, and a proof that questions get smaller.
- **A mark becomes part of what core has to say.** Core from which it is missing or in which it is wrong is refused, though it may be a right translation. So each mark changes the relation that the theorems speak about, and the format of core files.
- **A lookup that stops forgets large terms.** Above the limit, the repeated work that the table was made to prevent comes back ([why](#work-beside-an-evaluation)).
- **Bounds that chain break together.** If one pass gets slower, the bounds after it move.

## What to build

1. **Generated growth tests** ([#521](https://github.com/d2b4/feijoa/issues/521)) for each pass, on accepted and on refused files, and on terms that share their parts. The four new defects were found in this way by hand in one evening.
2. **A lookup that stops** (#698), the first use of the rule for work beside an evaluation. Built ([ADR-42](../decisions/adr-42-extraction-search.md)).
3. **The matcher** (#668 and #673). It is the test of this design, because it is on every path. #689 builds the table and the marks. The bound on the number of questions is left (#685).
4. **The elaborator's second attempt** (#681), which needs no design.
5. **The copied `let`** (#680): the [proposal](let-values.md) names a large value with a definition of its own, and leaves core as it is ([ADR-43](../decisions/adr-43-let-values.md)). To build it, and then to prove the theorem on the size of core.
6. **The comparison of terms** (#677): built, with its [design](conversion-table.md). It is memoized, with proofs that no answer changes and that all steps together are bounded by the different questions and their written-out sizes, with [further terms](conversion-table.md#what-is-proved) for the questions that are too large to keep and for the answers that the table already had. For terms that share their parts the sizes can be exponential, which is left ([#752](https://github.com/d2b4/feijoa/issues/752)).

The bounds on steps go on beside this in [#669](https://github.com/d2b4/feijoa/issues/669). We do not ask for a bound on the size of each function's result. It would be many theorems, and part 1 shows how little one says.

## What is open

- **Are the matcher's questions few?** With the marks we know of no input where they are many. A theorem is missing (#685). Before it is proved, another choice like that of the `let`s could still hide there.
- **Which other searches have a choice that multiplies their questions?** We looked for one only in the matcher.
- **Is "no question twice" enough for the comparison?** Its questions carry a context and a type, and may differ in ways that do not matter. Then a table finds nothing. Untried.
- **Which other functions read a computed term at each step?** We looked at the lookup of #655 only. A gate could list them: the functions that the extractor and the evaluator call, whose bound names `size`.
- **Is the sorting of the slowdowns right?** One agent did it from the issues. Another did it again, and agreed on most. Its doubts are in the log.

This proposal is wrong if a slowdown reaches `main` in a function that has the bounds asked for here, for a reason that is not in [part 4](#4-what-a-proof-cannot-show-here).
