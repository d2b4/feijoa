# Memoizing the Comparison of Terms

**Status:** built, for issues [677](https://github.com/d2b4/feijoa/issues/677) and [720](https://github.com/d2b4/feijoa/issues/720). [ADR-44](../decisions/adr-44-conversion-table.md) records the decision. The figures are in the [log](../research-log/2026-12-31-conversion-table.md).

**In short.** To check a definition, the kernel often has to decide whether two terms are equal after computing. It splits this question into questions about the parts, and used to answer the same question again wherever a part came up again. Now the comparison is memoized with a hash table. The key is the question without the variables that it does not use. We prove that memoization changes no answer, and that all steps together are bounded by the different questions and their written-out sizes, with [further terms](#what-is-proved). A question that is very large when written out can still be asked again ([#752](https://github.com/d2b4/feijoa/issues/752)).

## The problem

```text
def a1 (op : Nat -> Nat -> Nat) (z : Nat) : Nat := op (a0 op z) (a0 op z)
def a2 (op : Nat -> Nat -> Nat) (z : Nat) : Nat := op (a1 op z) (a1 op z)
```

Take a second chain `b0`, `b1`, `b2` with the same bodies. Whether `a2` equals `b2` leads twice to `a1` against `b1`, and four times to `a0` against `b0`. With 20 links that took 8.6 s, and twice as long with one more. There were 21 different questions.

A question also came up again after a failure. The kernel first tries to compare two calls of the same function by their arguments. If that fails, it computes both sides and compares the results, whose parts are often the ones that it has just compared. Two programs of that kind took 4.8 s and 2.4 s at 18 levels.

**Most repeated questions don't look the same.** A function type `A -> A` asks about `A` twice, the second time under one more variable that `A` does not use. So a chain of function types `A1 := A0 -> A0`, `A2 := A1 -> A1` doubles with each link too. In the library this is the usual case. The comparisons of `Analysis.CauchyProduct` ask 363,683 questions. 308,509 of them differ if each is taken as it stands, and 2,688 if the variables that a question does not use are left out. We counted them with a changed copy of the program, which is not in the repository.

## The problem in the theory of algorithms

- **No bound in the size of the terms exists that would be of use.** The comparison runs the user's program, and already for simply typed terms its cost can grow as a tower of exponentials ([Courant and Leroy](../bibliography.md#courant-and-leroy-2026), §9).
- **For two terms that are fully computed, linear time is possible,** also in the size with sharing, where a part that is used twice counts once ([Condoluci et al.](../bibliography.md#condoluci-et-al-2019)). That algorithm needs terms with addresses, so that it can see that two parts are one object. Feijoa's kernel works on plain terms, and its evaluator produces them step by step.
- **What remains is the standard way to stop repeated questions: memoization,** as in dynamic programming. The cost is then the number of different questions times the cost of one. This is what we build and prove. It does not say that the different questions are few. That depends on the program, and we test it on families that grow.

## The design

**A question** is a pair of types, or a pair of terms with their type, together with the types of the variables in scope, the faces that hold, and whether the comparison may still try the arguments first ([`Question`](../../Feijoa/Kernel/Question.lean)).

**The steps say what to ask and not how it is answered.** `convTyStep`, `convTmStep` and `convNeutStep` are the rules of the comparison. They call the comparison of the parts through an interface with two operations: give a result, and go on after one (`Steps`, in [`Conv/Core.lean`](../../Feijoa/Kernel/Conv/Core.lean)). The same rules run in two ways:

- `convTyWith`, `convTmWith` and `convNeutWith` answer each question by its step. This is the comparison as it was. It is the specification now.
- `convTy` and `convTm`, which the checker calls, look a question up first, and carry the table from one step to the next ([`Conv/Stored.lean`](../../Feijoa/Kernel/Conv/Stored.lean)). A table lives as long as one comparison.

**The hash table** is a tree. A hash of the question leads to its place, and the question itself is stored there and compared, so a hash that two questions share costs time and never gives a wrong answer. The hash reads all of the question: its terms and types, with their levels, dimensions and faces. The first version left out most of what the types of the variables say. Then all questions that differ only there had one hash, and comparing 65,536 of them took 657 s in place of 2 s.

**Unused variables are left out.** Before a look-up, `Question.trim` finds the variables that the terms use and those that the types of these variables use. It drops all others from the list and numbers the rest again. This is right because no rule of the comparison looks at a variable that the terms don't mention, and none depends on a variable's number. The first is a fact about our rules and not about type theory: `convTm` decides from the terms alone whether a type has at most one element, and does not search the variables in scope for a proof of `Empty`. The proof goes through every rule of the evaluator and of the comparison ([`Eval/Rename.lean`](../../Feijoa/Kernel/Eval/Rename.lean), [`Conv/Rename.lean`](../../Feijoa/Kernel/Conv/Rename.lean) and the files beside them), so a new rule that breaks it does not compile. The used variables are the bits of one number. The program reads it 31 bits at a time (`Ctx.trimFast`, `rankFast`), which is proved to give the same as one at a time. Questions about two terms whose type is to be found keep their variables, because the answer is a type in these variables.

**What is kept.** Most comparisons are short, and for them a table costs more than it saves. So the first 4,096 answers are not kept. After that one is kept, then the next 15 are not, nor one more for each 16 nodes of the question that was kept. That is enough for a bound on all steps, and it keeps the table small, with at most 16 nodes for each step. The first version kept every answer and needed 1.2 GB for a module of the library.

**One look-up has a limit, which grows with the work.** Terms that come out of the evaluator share their parts, so one can be exponentially larger than the memory that it takes, and a function that reads it to the end is slow. [#697](https://github.com/d2b4/feijoa/issues/697) was such a defect, in the extractor. So a question is looked up only if it has fewer nodes than the limit, counted with the types of the variables that it uses. Counting stops there, and a question above the limit is answered by its steps, each time.

The limit starts at 2,048. Whenever the steps reach the square of the limit, divided by 256, it doubles. So a question of `m` nodes is found again once the comparison has taken about `m² / 256` steps: 4,000 nodes after 62,500 steps. In the other direction, the limit is at most 32 times the square root of the steps (or 2,048), so look-ups stay cheap next to a long comparison. With a fixed limit, a chain whose argument has 800 leaves still took twice as long with each link.

## What is proved

| Claim | Theorem |
| --- | --- |
| The table loses nothing: what the specification decides, the comparison with the table decides in the same way with the same fuel | `convTyWith_le_convTy`, `convTmWith_le_convTm` |
| It adds nothing: what the comparison with the table decides, the specification decides in the same way with enough fuel | `convTy_ev_convTyWith`, `convTm_ev_convTmWith` |
| Leaving out the variables that a question does not use changes no answer of the specification. Neither does any other way of giving the variables new numbers, one to one. Both are stated for the evaluator that substitutes (`cmp.head = .terms`), and the first two rows use them for the one that the program runs | `Question.trim_direct`, `conv_tren` |
| Equal means equal by the rules, as before | `convTy_sound`, `convTm_sound` |
| More fuel changes no answer, as before | `convTy_mono`, `convTm_mono` |
| All steps of a comparison together are at most 16 for each question in the table and one more for each 16 of its nodes, plus 4,096, plus the fuel, plus the square of the largest limit that a question did not meet, divided by 256, plus the number of answers that the table already had when it was time to keep them. The questions in the table are all different, and are stored without their unused variables. The square of the limit is at most 1,024 times the steps, or 2,048² | `Question.stored_steps_le` |
| Only a question that has as many nodes as the limit is too large | `Question.le_nodes_of_trim` |
| With `n` variables in scope and the limit `k`, leaving out the unused ones takes at most `(n + 16) k + 8 n + 32` steps, however large the terms are | `Question.trim_steps_le` |
| The hash takes at most 7 steps for each node of the question, and so at most `7 k + 12` for one that is looked up | `Question.hash_steps_le`, `Question.hash_steps_of_trim` |

"With enough fuel" is needed, because an answer from the table can come from a place that was less deep, so the comparison with the table gets by with less fuel. The proofs of the first four rows have one common part: every rule keeps a relation between two ways of running it, if the two operations of the interface keep it (`Calls.Lift.next`). It is proved once and used with four relations.

**Not proved:**

- **How many steps come before a question that was too large.** The limit doubles as soon as the steps reach its square divided by 256. So that term of the bound is at least as large as all steps up to the last question that was too large to keep, and the theorem says something only of the steps after it. Repeated questions of that size are what [#752](https://github.com/d2b4/feijoa/issues/752) is about.
- **How often a question comes up again inside itself.** Its answer is there already when the outer one is done, so the outer one is not kept. The bound counts these answers (`T.again`), and no theorem bounds their number.
- **That a program leads to few different questions, or to small ones.** Seven families are tested in `tests/boundaries.sh`.
- **The time of one step.** A step evaluates terms, and it can compare two terms for being written the same, which reads them to the first difference.
- **The depth of the tree.** A look-up passes the questions on its path, and compares those with the same hash. The hash is a number below 2⁶⁴ that reads every node, and no theorem says that different questions have different ones. A file written to make them collide would be checked slowly, and its answer would be right.

## What it costs

The modules of the library with the longest comparisons are checked faster than before, and with as much memory. `Analysis.CauchyProduct` went from 1.83 s to 0.51 s. Most modules take the same time. With the table alone, without leaving out variables, that module took 1.4 times as long as before and 210 MB in place of 75, because few of its questions came back in the same form. The [log](../research-log/2026-12-31-conversion-table.md) has the figures.

**Slower than before.** A long comparison whose questions all differ takes two to four times as long, and keeps them in memory: 65,536 leaves take 7 s in place of 1.7 s, and 97 MB. If each question also holds a large term, the memory counts more: 65,536 leaves with 300 uses of a variable in each took 29 s and 265 MB in the review, in place of 7.7 s and 18 MB. The look-up also takes longer with more variables in scope: 4,096 leaves under 1,000 variables take 0.7 s in place of 0.1 s, and the factor grows with their number. For 8,192 leaves the review measured 7 times the time under 1,000 variables and 22 times under 4,000. Reading the variables one at a time took 6.3 s.

## What is still asked again

- **A question above the limit** is answered again until the limit has grown to its size. If the terms share their parts, their written-out size can double with each link, and then so does the time ([#752](https://github.com/d2b4/feijoa/issues/752)).
- **A question about two terms whose type is to be found** counts as a new one under another list of variables. The questions that it leads to are found.

## What others do

- **Lean 4** keeps two tables for the life of a type checker. `m_success` holds pairs that are equal. `m_failure` holds pairs with the same head whose arguments did not match, so that this shortcut is not tried again ([source](../bibliography.md#lean-4-kernel-evaluator)). Each term holds its hash, and each variable in scope has a name of its own, so the context is not part of a question.
- **Rocq** had no such table up to version 9.3. Its development version has an optional one, which holds successes and failures for the two terms with their pending shifts ([source](../bibliography.md#rocq-comparison-of-terms)).
- **smalltt** has no table. It bounds the repeated tries instead: on the way from a question to a part, it tries the arguments first at most once, and after a failure it computes everything ([source](../bibliography.md#smalltt)). Feijoa has the same rule since `D18`, the flag `tryFast`. It does not help with the chain above, where every try succeeds.
- **Courant and Leroy** work on both ways at the same time, and bound the cost by the shortest proof ([paper](../bibliography.md#courant-and-leroy-2026)).

Lean and Rocq do not prove anything about the cost of theirs.

## Alternatives

| Alternative | Why not |
| --- | --- |
| **Keep only successes,** as Lean's first table does | A failure that is asked again doubles the work as much as a success. Our theorems cover both, because an answer in the table agrees with the specification |
| **Restart a step when an answer is missing,** so that the rules need no interface | It was built first. Each step ran up to three times, and one module took 5 times as long |
| **Keep every answer** | 1.2 GB for one module. One in 16 has the same kind of bound |
| **Give each variable in scope a name of its own,** as Lean does, so that the context is not part of a question | Two parts of one term under two binders of the same type would still be different questions, and `A -> A` asks about its variable's type each time. Core has numbers and not names ([ADR-31](../decisions/adr-31-numbered-core-variables.md)) |
| **Keep the variables, and look a question up in each shorter list too** | As many look-ups as there are variables, and a list that differs in the middle is not found |
| **One table for a whole module** | Answers would have to stay right when definitions are added, which needs another proof, and the table would grow without a limit. Lean does it |
| **A fixed limit on the size of a question,** 2,047 nodes | It was built first. The chain of #677 with an argument of 300 leaves then doubled with each link, and was 6 to 11 times slower than without a table |
| **No limit** | Reading a term that shares its parts can take exponential time at each step |
| **Store a hash in each term,** as Lean does | A look-up would cost nothing, and no question would be too large. This is what [#752](https://github.com/d2b4/feijoa/issues/752) would need. It changes the type of terms, on which all proofs rest, and Lean's way of doing it is a feature of the compiler (`computed_field`) that our proofs would have to trust |
| **Record the choices of a comparison in core,** so that the kernel only follows them | The record can be as long as the computation, and core files would hold it |
| **A limit on all steps** | It turns a correct file into a refusal |
