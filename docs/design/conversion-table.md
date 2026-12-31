# Comparing Each Pair Once

**Status:** built, for issues [677](https://github.com/d2b4/feijoa/issues/677) and [720](https://github.com/d2b4/feijoa/issues/720). [ADR-44](../decisions/adr-44-conversion-table.md) records the decision. The figures are in the [log](../research-log/2026-12-31-conversion-table.md).

**In short.** To check a definition, the kernel often has to decide whether two terms are equal after computing. It splits this question into questions about the parts, and used to answer the same question again wherever a part came up again. Now it keeps answers in a table. We prove that the table changes no answer, and that all the work together is bounded by the number of different questions.

## The problem

```text
def a1 (op : Nat -> Nat -> Nat) (z : Nat) : Nat := op (a0 op z) (a0 op z)
def a2 (op : Nat -> Nat -> Nat) (z : Nat) : Nat := op (a1 op z) (a1 op z)
```

Take a second chain `b0`, `b1`, `b2` with the same bodies. Whether `a2` equals `b2` leads twice to `a1` against `b1`, and four times to `a0` against `b0`. With 20 links that took 8.6 s, and twice as long with one more. There were 21 different questions.

A question also came up again after a failure. The kernel first tries to compare two calls of the same function by their arguments. If that fails, it computes both sides and compares the results, whose parts are often the ones that it has just compared. Two programs of that kind took 4.8 s and 2.4 s at 18 levels.

**Most repeated questions don't look the same.** A function type `A -> A` asks about `A` twice, the second time under one more variable that `A` does not use. So a chain of function types `A1 := A0 -> A0`, `A2 := A1 -> A1` doubles with each link too. In the library this is the usual case. The comparisons of `Analysis.CauchyProduct` ask 363,683 questions. 308,509 of them differ if each is taken as it stands, and 2,688 if the variables that a question does not use are left out.

## The problem in the theory of algorithms

- **No bound in the size of the terms exists that would be of use.** The comparison runs the user's program, and already for simply typed terms its cost can grow as a tower of exponentials ([Courant and Leroy](../bibliography.md#courant-and-leroy-2026), §9).
- **For two terms that are fully computed, linear time is possible,** also in the size with sharing, where a part that is used twice counts once ([Condoluci et al.](../bibliography.md#condoluci-et-al-2019)). That algorithm needs terms with addresses, so that it can see that two parts are one object. Feijoa's kernel works on plain terms, and its evaluator produces them step by step.
- **What remains is the standard way to stop repeated questions: a table,** as in dynamic programming. The cost is then the number of different questions times the cost of one. This is what we build and prove. It does not say that the different questions are few. That depends on the program, and we test it on families that grow.

## The design

**A question** is a pair of types, or a pair of terms with their type, together with the types of the variables in scope, the faces that hold, and whether the comparison may still try the arguments first ([`Question`](../../Feijoa/Kernel/Question.lean)).

**The steps say what to ask and not how it is answered.** `convTyStep`, `convTmStep` and `convNeutStep` are the rules of the comparison. They call the comparison of the parts through an interface with two operations: give a result, and go on after one (`Steps`, in [`Conv/Core.lean`](../../Feijoa/Kernel/Conv/Core.lean)). The same rules run in two ways:

- `convTyWith`, `convTmWith` and `convNeutWith` answer each question by its step. This is the comparison as it was. It is the specification now.
- `convTy` and `convTm`, which the checker calls, look a question up first, and carry the table from one step to the next ([`Conv/Stored.lean`](../../Feijoa/Kernel/Conv/Stored.lean)). A table lives as long as one comparison.

**The table** is a tree. A hash of the question leads to its place, and the question itself is stored there and compared, so a hash that two questions share costs time and never gives a wrong answer.

**Unused variables are left out.** Before a look-up, `Question.trim` finds the variables that the terms use and those that the types of these variables use. It drops all others from the list and numbers the rest again. This is right because no rule of the comparison looks at a variable that the terms don't mention, and none depends on a variable's number. The first is a fact about our rules and not about type theory: `convTm` decides from the terms alone whether a type has at most one element, and does not search the variables in scope for a proof of `Empty`. The proof goes through every rule of the evaluator and of the comparison ([`Eval/Rename.lean`](../../Feijoa/Kernel/Eval/Rename.lean), [`Conv/Rename.lean`](../../Feijoa/Kernel/Conv/Rename.lean) and the files beside them), so a new rule that breaks it does not compile. Questions about two terms whose type is to be found keep their variables, because the answer is a type in these variables.

**What is kept.** Most comparisons are short, and for them a table costs more than it saves. So the first 4,096 answers are not kept, and after that one in 16 is. That is enough for a bound on all steps, and it keeps the table small. The first version kept every answer and needed 1.2 GB for a module of the library.

**One look-up has a limit.** Terms that come out of the evaluator share their parts, so one can be exponentially larger than the memory that it takes, and a function that reads it to the end is slow. [#697](https://github.com/d2b4/feijoa/issues/697) was such a defect, in the extractor. So a question with 2,047 nodes or more, counted with the types of the variables that it uses, is not looked up and its answer is not kept. Finding out reads at most that many nodes. The hash of a smaller question reads the terms and at most 16 nodes of the type of each variable. A comparison with a question in the table stops after 2,047 nodes too, because it ends where the two differ.

## What is proved

| Claim | Theorem |
| --- | --- |
| The table loses nothing: what the specification decides, the comparison with the table decides in the same way with the same fuel | `convTyWith_le_convTy`, `convTmWith_le_convTm` |
| It adds nothing: what the comparison with the table decides, the specification decides in the same way with enough fuel | `convTy_ev_convTyWith`, `convTm_ev_convTmWith` |
| Leaving out the variables that a question does not use changes no answer. Neither does any other way of giving the variables new numbers, one to one | `Question.trim_direct`, `conv_tren` |
| Equal means equal by the rules, as before | `convTy_sound`, `convTm_sound` |
| More fuel changes no answer, as before | `convTy_mono`, `convTm_mono` |
| All steps of a comparison together are at most 16 for each question in the table, plus 4,096, plus the fuel, plus the number of answers that were not kept when it was time to. The questions in the table are all different, and are stored without their unused variables | `Question.stored_steps_le` |
| Leaving out the variables takes at most 2,055 steps for each variable in scope and 32,768 more, however large the terms are | `Question.trim_steps_le` |
| The hash of a question takes at most 147 steps for each variable in scope and 18,432 more, however large the terms are | `Question.hash_steps_le` |

"With enough fuel" is needed, because an answer from the table can come from a place that was less deep, so the comparison with the table gets by with less fuel. The proofs of the first four rows have one common part: every rule keeps a relation between two ways of running it, if the two operations of the interface keep it (`Calls.Lift.next`). It is proved once and used with four relations.

**Not proved:**

- **That a program leads to few different questions.** Four families are tested in `tests/boundaries.sh`.
- **The time of one step.** A step evaluates terms, and it can compare two terms for being written the same, which reads them to the first difference.
- **The depth of the tree.** If many questions had the same hash, a look-up would pass all of them.
- **The size of the faces.** The comparison with a question in the table reads them, and the limit does not count them.

## What it costs

The modules of the library with the longest comparisons are checked faster than before, and with as much memory. `Analysis.CauchyProduct` went from 1.83 s to 0.51 s. Most modules take the same time. With the table alone, without leaving out variables, that module took 1.4 times as long as before and 210 MB in place of 75, because few of its questions came back in the same form. The [log](../research-log/2026-12-31-conversion-table.md) has the figures.

## What is still asked again

- **A question that is larger than the limit** is answered again each time.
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
| **Store a hash in each term,** as Lean does | A look-up would cost nothing, and no question would be too large. It changes the type of terms, on which all proofs rest, and Lean's way of doing it is a feature of the compiler (`computed_field`) that our proofs would have to trust |
| **Record the choices of a comparison in core,** so that the kernel only follows them | The record can be as long as the computation, and core files would hold it |
| **A limit on all steps** | It turns a correct file into a refusal |
