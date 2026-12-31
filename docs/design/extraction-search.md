# The Search for a Translation: What It Costs

**Status:** design note, implemented 2026-12-31 and adopted by [ADR-42](../decisions/adr-42-extraction-search.md). It follows point 3 of [ADR-41](../decisions/adr-41-checker-cost.md): a search asks no question twice, and keeps a table with a proof that the questions are few and that each is cheap. The [extraction specification](extraction.md#deeply-nested-programs-617-632-661) says which ways the extractor tries.

## The problem

The extractor translates a term by translating its parts. When a part cannot be translated, there is sometimes a second way: evaluate the function, or put the value of a `let` in, and translate the result. Whoever writes a program expects that extracting it takes about as long as checking it. But if both ways are tried at each level of a nested program, the work doubles at each level.

This went wrong four times, each time in a new place:

| Slowdown | Cause |
| --- | --- |
| #617, #632, #661 | a second attempt translated the same failing terms again |
| [#697](https://github.com/d2b4/feijoa/issues/697) | looking up what had failed was slower than the work it saved, by 2 to 10 times |
| [#698](https://github.com/d2b4/feijoa/issues/698) | a lookup read a term to its end, and a term that shares its parts can be exponentially larger written out than in memory |
| [#703](https://github.com/d2b4/feijoa/issues/703) | a failure inside a part that was translated in the end was forgotten |

Each repair was tested on the programs that had shown the defect. None came with a bound on the whole search, so none could show that it was the last one.

## The algorithm

This is a standard problem. A **backtracking search with ordered choices** tries the ways to answer a question in a fixed order, takes the first that works, and asks further questions on the way. A recursive-descent parser with unlimited lookahead does this, and so does the resolution of typeclass instances. Done plainly it takes exponential time. The known remedy is to **keep each answer in a table**. In parsing it is called packrat parsing: [Ford 2002](../bibliography.md#ford-2002) shows that it takes linear time, because every pair of a rule and a place in the text is answered at most once, and looking up an answer takes constant time. In logic programming and in Lean's typeclass resolution it is called tabling ([Selsam, Ullrich and de Moura 2020](../bibliography.md#selsam-ullrich-and-de-moura-2020)). Lean's table also has the questions that wait for further answers. Here the first answer is the only one, so there is nothing to wait for.

Such an argument has three parts, and the design has to supply each:

1. **the questions:** when are two of them the same?
2. **the number of different questions** that can come up;
3. **the cost of one lookup.**

Two things differ here from parsing. The questions are not given in advance, because evaluating a term makes new terms. So the bound is in what the search finds: the parts of the result and the number of different failures. And a question is a term, not a pair of numbers, so looking it up is not free.

## The design

**One table for the whole search.** `LowerM` is a computation that gets the state of the search (`Search`) and returns it with its answer, also when it fails. A failure is in the table from then on, wherever it happened. Before, a failure carried its list along with the error, and the list was lost when a second way worked.

**Two terms are the same question** if they have the same `Problem`: the term, the type that is asked for with the form in which the program has to hold the value, and the types of the variables that these need, with the variables numbered again in order. The numbered copy is built only when a question with the same hash comes up, because it shares nothing with the program. Without that, a chain of 80 levels took 2.1 GB instead of 0.75 GB.

**Only failures are in the table.** An answer that worked is part of the result, and the bound below charges it there.

**A lookup reads fewer than `Problem.room` = 65,536 nodes.** `t.room r` counts the nodes of `t` and stops at `r`. A term with that many nodes or more, written out together with the type and the form that are asked for and the types of its variables, is not remembered. The largest term that failed in `lib/` and `examples/` has 1,874 nodes. This is the first of the three ways that ADR-41 allows for [work beside an evaluation](checker-cost.md#work-beside-an-evaluation), and that section says why the other two do not fit here.

**The search gives up** after `Search.maxMissed` = 1,000 failures that added nothing to the table (`EXTRACT_GAVE_UP`). There are two kinds: a term that was too large to remember, and a term that came up inside its own attempt and failed there too. Only these can come back again and again, so only these could still double the work. No program in `lib/` or `examples/` has even one. The limit is a constant and not a setting, because no known program comes near it.

**A second table is for calls whose types do not fit** (`Search.misfits`). There the function and its argument can both be translated, but not the call. This happens when evaluating the function shows a type that a program can hold, and it is found only after both were translated. Without the table such calls could double the work as well.

## What is proved

All of it depends on `[propext, Quot.sound]` at most. `Feijoa/Audit.lean` pins the statements.

**The number of questions** (`lowerTm_asked_le` in `Feijoa/Cost/ExtractSearch.lean`). At the end of the search

```text
asked ≤ 3 * parts + (9 * largest + 3) * failures + 1
```

- `asked` is how many terms the search was asked to translate, counted by the code itself;
- `parts` is how many terms the result was made from;
- `largest` is the most parts that any one translated term had, including those that were thrown away;
- `failures` is how often an attempt failed.

The argument is one of paying ahead. A term that is translated becomes a part, and pays for its own question. It also pays for one question below it that got the answer no from a table, because the extractor goes on after at most one such answer. If a term fails, then what was translated below it is thrown away, and the failure pays for that. It is at most four terms with `largest` parts each: a case split on an element of `Fin n` asks for four, the element, the number `n` and the two cases. The proof gives a little less than the statement says, `2 * parts + (8 * largest + 3) * failures + 1` (`Paid`).

**The failures are different** (`Search.Distinct`, in the same theorem). `failures` has two parts: how many problems are in the two tables, and how many failures added nothing (`missed`). Each table has the problems of a list without repetition. And `missed` is at most `1000 + 2 * fuel`, because after 1,000 of them no attempt starts, and each of the attempts that had started, at most `fuel` inside each other, can add two. So `failures` is the number of different questions with the answer no, and at most `1000 + 2 * fuel` more. This is what [#690](https://github.com/d2b4/feijoa/issues/690) asked for.

**The table is right.** A term is found exactly if its problem is in the table (`Failed.Holds.why?_iff`), and after a failure it is there, unless it is too large (`Failed.Holds.add`).

**A lookup is cheap** (`Failed.why?_steps_le` and `Failed.add_steps_le` in `Feijoa/Cost/FailedTerms.lean`). With `n` variables in scope and a tree of height `h`, a lookup takes at most

```text
(n + 45) * 65536 + n * (4 * n + 13) + (4 * 65536 + n + 10) * h + 261
```

steps, **however large the term is**. The same holds for remembering a term, and this includes building its numbered copy later. `h` is at most the number of failures, and above 31 only for terms with the same hash, because the hash has 31 binary digits. That is the worst case. Most lookups end after the first comparison, which takes at most 200 steps (`shapeDigit_steps_le`).

**The search changes no answer.** The theorem that the translated program is right holds for every state of the table (`lowerTm_sound`, `[propext, Quot.sound]`), because the table can only turn an attempt into an error.

## What the bound leaves out

- **Evaluation.** For each question the extractor evaluates types and calls, substitutes, and compares types. How long that takes depends on the program: [ADR-41](../decisions/adr-41-checker-cost.md), point 4, says what is claimed about it.
- **The size of the result.** `parts` counts the translated program written out. A value that is put in twice ([#636](https://github.com/d2b4/feijoa/issues/636)) or a function that is called in two branches ([#664](https://github.com/d2b4/feijoa/issues/664)) is translated twice and is there twice. The search then takes no longer than its result is large, but the result is larger than it has to be.
- **The number of different failures.** It is counted, not bounded in the size of the program. In a chain that passes on `succ n` and `succ m`, it grows nearly with the cube of the depth ([#679](https://github.com/d2b4/feijoa/issues/679)).
- **The list of functions whose bodies failed** (`Search.consts`). Each use of a constant walks through it. It has one entry for each such function.
- **The passes over the translated program** that come afterwards, such as `optDemand`.

## What we measured

Processor time in seconds, once each, with 0.05 to 0.15 s for the start of the program and reading the library. "Before" is `main` at f0aad23. The shapes are those of the [extraction specification](extraction.md#deeply-nested-programs-617-632-661).

| Program | Before | Now |
| --- | --- | --- |
| #703: nested calls, each with one part that fails and is then translated with the number put in, 10 levels | 0.4 | 0.2 |
| the same, 20 levels | over 40 | 0.2 |
| the same, 80 levels | | 0.5 |
| a search over `Fin 200` | 3.2 | 3.4 |
| the same with the recursive result in the branches of a `match` ([#631](https://github.com/d2b4/feijoa/issues/631)) | 8.4 to 11.1 | 8.2 to 9.3 |
| 160 levels around a path argument, extracted | 0.6 | 0.6 |
| the same, `fst` of it, refused | 1.5, 63 MB | 2.2, 104 MB |
| 80 levels that pass on `succ n`, refused | 5.4, 569 MB | 6.3, 749 MB |
| 80 levels that pass on `succ n` and `succ m`, refused | 19.9, 1,290 MB | 20.1, 1,527 MB |
| the same around a call that is refused at once | 11.3, 734 MB | 7.2, 797 MB |

Times vary by about a fifth from run to run.

**The programs of the library.** We gave 2,585 definitions of `lib/` and `examples/` to both versions. 347 give the same program, byte for byte, and both versions refuse the other 2,238 with the same code. None of them now takes more than twice its old time and half a second. Left out are 171 definitions in files that take over 5 s to check, and 61 files that take over 20 s.

**How far the limits are.** In 337 programs of `lib/` and `examples/` no failure was missed and no call was in the table for types that do not fit. The largest term that failed has 1,874 nodes of the 65,536 that are allowed.

## What it costs

- **Programs in which many terms fail take longer.** Each failure is now stored, also where a second way works at once, and with it a part of the program that could otherwise be freed. In the table above this costs up to half more time and two thirds more memory.
- **A new way to be refused,** `EXTRACT_GAVE_UP`, which no known program meets.
- **A proof to keep up.** Whoever adds a way to translate a term, or a second attempt, has to count its questions in `Feijoa/Cost/ExtractSearch.lean`, or the build fails.
- **The state has to be taken apart by matching.** With `{ s with .. }` Lean's elaborator needed over 13 GB to evaluate the extractor in one test. A comment in the code says so.

## The alternatives

- **Keep the failures in the error,** as before. A failure is then forgotten as soon as something around it works. Programs that do this on every level took twice as long for each (#703).
- **Remember the answers that worked too,** as packrat parsing does. Then no term is translated twice, also in an attempt that is thrown away, and the bound loses the factor `largest`. But then every question has to be put into the table, and not only those that failed. A search over `Fin 200` asks 287,011 questions and fails 807 times, so it would compute the problem of a term 355 times as often. What it would save is small: in 337 programs of `lib/` and `examples/`, five threw away any part at all. This is the next step if a program shows up whose time goes into parts that are thrown away.
- **Store a hash in each term when it is built,** as [Lean](../bibliography.md#lean-4-expressions) does, or compute hashes for all parts of a term in one pass, as [Maziarz and others 2021](../bibliography.md#maziarz-et-al-2021) do for terms with bound variables. Either makes the second comparison cheaper. With the first, Feijoa's kernel, model and proofs would all carry the hash. The second works on one large term, while here each question comes with a new term. Neither bounds the comparison of the problems themselves, and `room` does.
- **Compare the addresses of shared parts,** so that a lookup visits each part in memory once ([Condoluci and others 2019](../bibliography.md#condoluci-et-al-2019) have an algorithm that is linear in the shared size). Lean's logic cannot see addresses, so this would be code that no theorem covers. It could replace `room` if a program needs terms that are larger.
- **A limit on the number of attempts,** and nothing else. It bounds the time, but it refuses programs that need many attempts and would end. [ADR-35](../decisions/adr-35-finite-types-as-numbers.md) rejected it for this reason. The limit here is beside the table, and counts only failures that added nothing to it.
- **Do nothing.** 18 levels of the program in #703 took 29 s, and we could not say whether a fifth place was left.

## What would change this

- A program that is refused with `EXTRACT_GAVE_UP`. Then failures that the table cannot hold do happen in practice. If the terms were too large, the limit has to grow or give way to the comparison by address.
- A program whose time goes into parts that are thrown away. Then the answers that worked belong in the table too.
- A failure that depends on something that the `Problem` leaves out. We know of one: how much of the limit on the depth was left. A term that ran out of it is not tried again where more is left, so a program close to the limit can be refused although one way through it fits. A higher `--fuel` helps.
