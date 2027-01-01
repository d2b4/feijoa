# ADR-43: A large value that types depend on becomes a definition

- **Status:** Working decision, 2026-12-31. The project's agents decided it on the merits, in the pull request that adds the [proposal](../design/let-values.md). Not built yet ([#680](https://github.com/d2b4/feijoa/issues/680)).
- **Decision:** A `let` whose variable a type depends on is copied to its uses, as now, if the copies add at most a fixed number of nodes. Above that, the elaborator adds a definition of the value in front of the declaration, with the variables in scope as parameters, and uses it. It decides when the declaration is elaborated, from the outermost `let` inwards. Core gets no `let`. A `let` under a path variable is still copied.
- **Rationale:** A chain of 18 `let`s takes 15 s (2027-01-01) and doubles with each more. A chain of 2,000 values that are definitions takes 0.15 s. The kernel's rules and proofs stay as they are. [ADR-41](adr-41-checker-cost.md) asks that a step which builds a term returns at most the sum of its parts plus a constant, and this gives it. In the library, 1 of 1,252 substituted `let`s with two or more uses is under a path variable.
- **Consequences:**
  - The core of one declaration can be several definitions. Object files, interfaces and the commands that list declarations have to know.
  - The matcher gets a case, and a theorem on the size of core comes within reach.
  - Little changes for the library's time, because its copies share memory today.
- **Alternatives:** doing nothing; a `let` in core, as in Lean and Rocq; a typing rule for the redex; sharing always, which the kernel refuses in 108 of 235 modules; sharing where the elaborator did not use the value; numbered shared parts; a refusal. The proposal [weighs each](../design/let-values.md#alternatives).
- **Revisit if:** declarations need large `let`s under path variables, programs need a named value computed once, or deciding at the end changes the library's core in ways that nobody can explain. A `let` in core is then the next thing to consider.
