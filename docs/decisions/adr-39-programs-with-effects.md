# ADR-39: Programs do input and output as state machines, run by a loop that is tested

- **Status:** Working decision, 2026-12-31. The project's agents decided it on the merits, in the pull request that adds the [proposal](../design/programs-with-effects.md). Nothing is built yet.
- **Decision:**
  1. Certified programs may do input and output. The language gets no new feature for it.
  2. Such a program is a state machine. In each state it stops with a result or asks a question, and it moves on when it hears an answer. A short loop outside Feijoa carries out the questions.
  3. Every way in which the system can answer is part of the type of answers, failures and short writes included. A separate definition says which answers may follow each question, and the theorems hold for all of them.
  4. The loop makes no decisions. Lean proofs that come with it cover its order and its handling of plain data. Its calls to the system are tested, and are part of what an extracted program trusts.
  5. A library module proves the part about input and output once, for every program that reads bytes one after another. It comes first, with two example programs. An option of `feijoa extract` waits until a program of another shape has used the loop.
- **Rationale:** In [a study of three verified systems](../bibliography.md#fonseca-et-al-2017), none of the faults was in the proved protocols and eleven of sixteen were in the unproved layer around the program. In a trial, two programs were proved and run without a change to Feijoa. The second one's author reused the first one's proof about input and output, and changed no step of it. The checker rejected seven planted faults. Five more faults lay in the 35 lines outside that proof, and every author of a loop would have to find them again. Short Lean proofs now exclude three of the five.
- **Consequences:**
  - What an extracted program of this kind trusts grows by the lines that call the system and by the description of the system.
  - The theorems do not say that a program replies, or what happens when it is killed. In the same study, nine of the eleven faults made a server crash or hang.
  - A program must handle an answer of the wrong kind, because all questions share one type of answer.
- **Alternatives:** leaving the loop to each author; interaction trees as library code; effects in the language's types; an abstract type `IO`; proofs down to the system calls. The [proposal](../design/programs-with-effects.md#alternatives) weighs each.
- **Revisit if:** the loop has to make decisions, a real program needs answers whose type depends on the question, or authors find a loop of their own as easy.
