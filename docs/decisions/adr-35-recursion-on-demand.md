# ADR-35: Extracted programs compute a recursive result only where they use it

- **Status:** Working decision, 2026-12-30. The project's agents decided it on the merits, in the pull request that adds the [proposal](../design/recursion-on-demand.md). The owner has not reviewed it. Nothing is built yet.
- **Decision:** The extractor gets one more pass, `optDemand`, after `optCase` and `optNat`. A fold whose step can finish without the recursive result in some branch runs from the start, and asks for the result inside the branches that use it. A fold over a list to functions runs from the front, as `natFoldFun` does for numbers. A `let` moves into the one branch that uses it. A fold whose step always needs the result stays a loop. The pass is proved to keep the value of every program, and the extraction theorems keep their statements and axioms.
- **Rationale:** Today the result is computed first. That makes the textbook merge exponential and a merge with a dummy argument quadratic ([#592](https://github.com/d2b4/feijoa/issues/592)). A [trial](../design/recursion-on-demand.md#what-the-trial-shows) brought both to under 0.01 s for two lists of 2,000, with the proof done. Epigram and AnTT, whose compilers also start from eliminators, compute such a result only when it is used.
- **Consequences:**
  - A recursion that does work after its call needs stack for each step. In the trial native programs overflowed between ten and thirty million steps, and `extract --run` between one and three million.
  - A loop that can do without its result only at the last step gets slower, 2.4 times in the trial, and uses much more memory.
  - `CoreIR` gains one construct, `listFoldFun`.
  - The steps of extracted programs change, so the pass should come before proofs of [bounds on steps](https://github.com/d2b4/feijoa/pull/596) are collected.
- **Alternatives:** do nothing, change only the runtime, delay every result, stop loops early, and repair only folds to functions. The proposal [weighs each](../design/recursion-on-demand.md#alternatives).
- **Revisit if:** a program that people use overflows the stack because of this pass; keeping the pass in step with `CoreIR` costs more than it saves; or Lean's compiler turns out to do the same reliably for a plain recursion.
