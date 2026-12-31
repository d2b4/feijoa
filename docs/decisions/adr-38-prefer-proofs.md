# ADR-38: Prefer a proof that rules out a kind of defect, and keep a map of what is not proved

- **Status:** Working decision, 2026-12-31. The sponsor asked for it that day (a paraphrase): favour proofs that make the kinds of defect we have seen impossible, with proofs of computational cost where possible, and cover the program systematically, without large gaps. How to do it is the agents' design, in the [proposal](../design/proof-coverage.md) that comes with this record.
- **Decision:**
  1. **The rule.** A repair names the kind of its defect and the theorem that would rule it out, and proves it or opens an issue for it. A test is for what no theorem fits. A new recursive function comes with a bound on its steps or a line in a list of those without one ([the rule in full](../design/proof-coverage.md#the-rule)).
  2. **The map.** The proposal lists the parts of the program and says for each whether three things are proved, tested or open: it is right, it accepts what it should, and it is fast. A script checks that no module and no answer is missing.
  3. **The cost of our own functions** is counted by a function that the command `count_steps` generates from the definition. Bounds on it are pinned like other theorems. A second script compares the list of recursive functions without a bound with the compiled code.
- **Rationale:** Of about 100 defects in the program's behaviour, 41 refused correct input and 32 were slowdowns, and 5 gave a wrong result. The theorems were mostly about wrong results. ADR-25 gave up cost proofs because each needed a counted copy of the function by hand, and because one bound restated the code. A generated count removes the first reason. The second is met by a check: the right side of a bound may not mention a count.
- **Relation to [ADR-25](adr-25-retire-monadtick.md):** its decision stands that no product function is written to be counted. Its statement that the bounds on substitution are lost no longer holds: they are proved again, with other constants. Its equations stay for now.
- **Consequences:**
  - `tools/CountSteps.lean` is trusted to count what a definition does. It proves nothing about the compiled code.
  - A pull request that adds a recursive function has to prove a bound or add a line. That is some work each time, and it is the point.
  - A large refactoring can break bounds, and has to repair them.
  - The list starts with every recursive function except the ones about shifting and substitution.
- **Alternatives:** a monad that counts, counts written by hand, equations, counting at run time, and only measuring. The proposal [weighs each](../design/proof-coverage.md#alternatives).
- **Revisit if:** a slowdown reaches `main` in a function that has a bound; authors add lines to the list where a proof was within reach, so that it grows; or repairing bounds takes more time than the slowdowns they prevent.
