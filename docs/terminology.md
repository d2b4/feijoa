# Terminology

This page matches Feijoa's names for its concepts to the names the literature uses. Read it before you name something. Each entry gives the name to use, what the sources say, and where Feijoa's older documents say something else.

[AGENTS.md](../AGENTS.md#how-to-read-our-docs-rationale-over-dogma) says when to search the literature. The [bibliography](bibliography.md) holds the details of each work cited here.

**To add an entry:** read the passage in the work itself, add the work to the bibliography, and say which name Feijoa uses and why. Where sources disagree, say so. Where Feijoa means something different from the usual sense, state the difference.

## Surface language and core language

**Use:** *surface language* for what authors write, in which terms may be left out, and *core language* for what the kernel checks, in which nothing is left to infer. *Elaboration* turns the first into the second. Dan chose both names on 2026-12-26.

**Sources:**
- [Slattery and Sterling](bibliography.md#slattery-and-sterling-2026) describe Rocq, Lean, Agda and Idris alike as translating surface syntax to a more explicit core syntax (abstract and §1).
- [Gratzer et al.](bibliography.md#gratzer-et-al-2025) elaborate a "surface language" into a "core calculus" (§§2–4). Their system is implemented in cooltt, a prover for the same family of type theories as Feijoa.
- [Ferreira and Pientka](bibliography.md#ferreira-and-pientka-2014) mostly say "source language" and "core language", and in their conclusion "surface and core languages".
- [Agda's manual](bibliography.md#agda-core-language) says "concrete" syntax for what the user wrote and "internal" syntax for the checked form, on a page titled "Core language".

So "core" is common to most of these, and the other half varies. Feijoa uses "surface" because "source" already means the text of a file.

**Older names:** `V2` is the surface language and `V1` is the core language. The code and most documents still use them; [issue #454](https://github.com/d2b4/feijoa/issues/454) tracks the change. Some older documents also call `V1` a surface language. `CoreIR` is a different thing, the extractor's intermediate program.

## Translation validation with a verified validator

**Use:** *translation validation* for the approach of checking each output of the elaborator against what the author wrote, instead of proving the elaborator correct. Call the checker that does it a *verified validator*, since it is proved sound.

**Sources:**
- [Pnueli, Siegel and Singerman](bibliography.md#pnueli-siegel-and-singerman-1998) introduced translation validation: each run of a translator is followed by a check that its output correctly implements its input.
- [Leroy](bibliography.md#leroy-2009) §2.2.2 defines a verified validator, and shows that an unverified compiler combined with one gives guarantees as strong as a verified compiler's.

**How Feijoa differs:** Leroy's validator establishes that two programs behave alike. Feijoa's establishes that the core text matches the surface text in structure. It does not show that the arguments the elaborator filled in are the ones the author had in mind ([correctness](design/correctness.md)).

**In the specification:** the [abstract specification](design/specification.md) calls this checker the *matcher*, for its job.

**Older names:** until 2026-12-26 Feijoa's documents said "certifying elaborator" and "skeleton validator", and dated records still do. In Leroy's §2.2.3 a *certifying* compiler returns a proof along with its output. Feijoa's elaborator returns no proof that its output matches the author's text, so "certifying" was the wrong word for it. The extractor's "self-certifying" output does carry a proof, so that name stays. "Skeleton" stays as a word for the structure that the validator compares ([ADR-15](decisions.md#adr-15-untrusted-v2-elaborator-with-a-verified-validator)).

## De Bruijn criterion

**Use:** only for the property that a proof can be checked independently by a small program.

**Source:** [Barendregt and Wiedijk](bibliography.md#barendregt-and-wiedijk-2005) §3 say that a system satisfies the criterion when its proofs can be checked independently by a small program. The aim is that a person can inspect that program and so trust it.

**How Feijoa differs:** Feijoa's checker is trusted because it is proved correct in Lean, not because it is small. Those are separate reasons, so name the soundness theorem when that is the reason you mean. Two documents used the term for soundness until 2026-12-26.

## First-order approximation

**Use:** *first-order approximation* for the unifier's step from `f a ≡ f b` to `a ≡ b`.

**Sources:** [same-head unification](design/same-head-unification.md) §2 compares this step in Rocq, Lean and Agda, with its sources.

**Older name:** "same-head rule", in dated records. In code, names such as `sameHeadCands` describe the pair of terms, two applications of the same function, and stay.

## Names not yet checked

Neither of these has been compared with the literature. Check one when your work touches it, and move it to an entry above.

- **Residualization**, for how the extractor removes cubical operations before a program runs. Compare the literature on partial evaluation.
- **Binder hygiene**, for the rules that stop elaboration from capturing an author's variable. Compare the literature on macro hygiene.
