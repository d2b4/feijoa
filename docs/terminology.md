# Terminology

This page matches Feijoa's names for its concepts to the names the literature uses. Read it before you name something. Each entry gives the name to use, what the sources say, and where Feijoa's older documents say something else.

[AGENTS.md](../AGENTS.md#how-to-read-our-docs-rationale-over-dogma) says when to search the literature. The [bibliography](bibliography.md) holds the details of each work cited here.

**To add an entry:** obtain and read the work as [AGENTS.md](../AGENTS.md#how-to-read-our-docs-rationale-over-dogma) says, add the work to the bibliography, and say which name Feijoa uses and why. Where sources disagree, say so. Where Feijoa means something different from the usual sense, state the difference.

## Surface language and core language

**Use:** *surface language* for what authors write, in which terms may be left out, and *core language* for what the kernel checks, in which nothing is left to infer. *Elaboration* turns the first into the second. Dan chose both names on 2026-12-26.

**Sources:**
- [Slattery and Sterling](bibliography.md#slattery-and-sterling-2026) describe Rocq, Lean, Agda and Idris alike as translating surface syntax to a more explicit core syntax, and speak of a "surface language" and a "core language" (abstract and §1).
- [Gratzer et al.](bibliography.md#gratzer-et-al-2025) elaborate a "surface language" into a "core calculus" (§§2–4). They implemented it in cooltt, a proof assistant for Cartesian cubical type theory (§5), the theory Feijoa uses.
- [Ferreira and Pientka](bibliography.md#ferreira-and-pientka-2014) mostly say "source language", for the text with arguments left out, and "core language" or "target language" for the explicit one. Their conclusion says "surface language" and "surface and core languages" (§7).
- [Agda's manual](bibliography.md#agda-core-language) says "concrete" syntax for what the user wrote and "internal" syntax for the checked form, which it describes as "core Agda terms".
- [de Moura et al.](bibliography.md#de-moura-et-al-2015) §2 call the syntax of Lean's type theory its "core syntax". For what the user writes they use no name for a language, only "a partially specified expression".

So all of these use "core" in this sense, and the name for the other half varies. Feijoa uses "surface" because "source" already means the text of a file.

**Older names:** `V2` is the surface language and `V1` is the core language. Dated records still use them, in names such as `Feijoa/Frontend/V2/` and `checkV2Files`, now `Feijoa/Frontend/Surface/` and `checkSurfaceFiles`. `V3` was the agent server and its tools, which are not a language. Some older documents also call `V1` a surface language. `CoreIR` is a different thing, the extractor's intermediate program.

## Translation validation with a verified validator

**Use:** *translation validation* for the approach of checking each output of the elaborator against what the author wrote, instead of proving the elaborator correct. Call the checker that does it a *verified validator*, since it is proved sound.

**Sources:**
- [Pnueli, Siegel and Singerman](bibliography.md#pnueli-siegel-and-singerman-1998) present translation validation as a new approach: each run of a translator is followed by a check that its output correctly implements its input (§1). Their analyzer writes a proof script, and a separate checker confirms it. They keep that checker so simple that it is almost "verifiable by inspection". For them a correct implementation is a refinement: every observable behaviour of the output is one the input allows (§4).
- [Leroy](bibliography.md#leroy-2009) §2.2.2 defines a verified validator, and shows that an unverified compiler combined with one gives guarantees as strong as a verified compiler's.

**How Feijoa differs:** Feijoa's validator writes no proof script for each run. It is trusted because it is proved sound once, as in Leroy's definition. Leroy's validator establishes that compilation preserved the meaning of the program, in one of several senses that he defines in §2.1. Feijoa's establishes that the core text matches the surface text in structure. It does not show that the arguments the elaborator filled in are the ones the author had in mind ([correctness](design/correctness.md)).

**A proof about the elaborator is a different claim:** [Ferreira and Pientka](bibliography.md#ferreira-and-pientka-2014) prove their elaboration *sound*, which there means that when it succeeds the result is well typed (§5). They leave relating the result to the source text for future work (§7). So "sound elaboration" does not by itself say that the core text matches what the author wrote, which is what Feijoa's validator checks.

**In the specification:** the [abstract specification](design/specification.md) calls this checker the *matcher*, for its job.

**Older names:** until 2026-12-26 Feijoa's documents said "certifying elaborator" and "skeleton validator", and dated records still do. "Certifying" is a standard word, but it names only half of what happens here. In Leroy's §2.2.3 a *certifying* compiler returns evidence that its output has some property, and for type safety that evidence can be the typed output itself. In that sense Feijoa's elaborator does certify that its core text is well typed, because the kernel can check it. It returns no evidence that the core text matches the author's, and that is what the validator is for. [Slattery and Sterling](bibliography.md#slattery-and-sterling-2026) §1.3 use "certifying elaborator" for a tool that is "certifying rather than certified", meaning that it is not guaranteed to terminate or to succeed on every well-typed input. The extractor's "self-certifying" output carries a proof about the extracted program, so that name stays. "Skeleton" stays as a word for the structure that the validator compares ([ADR-15](decisions.md#adr-15-untrusted-v2-elaborator-with-a-verified-validator)).

## De Bruijn criterion

**Use:** only for the property that a proof can be checked independently by a small program.

**Source:** [Barendregt and Wiedijk](bibliography.md#barendregt-and-wiedijk-2005) §3 say that a system satisfies the criterion when its proofs can be checked independently by a small program. The aim is that a mathematician or logician can inspect that program and so trust it.

**How Feijoa differs:** Feijoa's checker is trusted because it is proved correct in Lean, not because it is small. Those are separate reasons, so name the soundness theorem when that is the reason you mean. Barendregt and Wiedijk keep them apart too: their §5 treats a checker that was itself checked by computer as a further step, and cites Barras's work on Coq for it. Two documents used the term for soundness until 2026-12-26.

## First-order approximation

**Use:** *first-order approximation* for the unifier's step from `f a ≡ f b` to `a ≡ b`.

**Sources:** [same-head unification](design/same-head-unification.md) §2 compares this step in Rocq, Lean and Agda, with its sources.

**Older name:** "same-head rule", in dated records. In code, names such as `sameHeadCands` describe the pair of terms, two applications of the same function, and stay.

## Object file and interface file

**Use:** *object files* for what the [design](design/object-files.md) stores for each module: an *interface file*, which holds what importers elaborate against, a *core file*, which holds the module in core, a *checked interface*, which holds what the check of an importer takes as given, and a *check record*, which says which checked interfaces a check used.

**Sources:**
- [Agda's manual](bibliography.md#agda-interface-files) calls its one stored file per module an "interface file".
- [Rocq](bibliography.md#rocq-compiled-libraries) speaks of compiled libraries, and of compiled interfaces for files without their proofs.

**How Feijoa differs:** Agda's interface file stands for a checked module. Feijoa's interface file leaves proofs out and says nothing about checking. Only the checked interface says that a module was checked, and then only against its imports. "Object file" is Dan's word, taken from C.

## Early cutoff

**Use:** *early cutoff* when a step runs again, gives the same result as before, and the steps that depend on it are therefore not repeated.

**Sources:** the name is from [Mokhov, Mitchell and Peyton Jones](bibliography.md#mokhov-mitchell-and-peyton-jones-2020), §2.3. [Salsa](bibliography.md#salsa) calls its version "backdating".

## Glued evaluation

**Use:** *glued evaluation* for an evaluator that keeps a definition's folded form together with what it unfolds to, and computes the second only when it is needed.

**Sources:**
- [smalltt](bibliography.md#smalltt)'s notes, "Glued evaluation": "We call the implementation **glued evaluation**, where the evaluator lazily computes two different values on each unfolding choice." In smalltt only top-level definitions have the two forms.

**In Feijoa:** the evaluator that [ADR-36](decisions/adr-36-shared-evaluation.md) adopts works in this way ([design](design/shared-evaluation.md#the-design)). It has nothing to do with `Glue` types.

## Static argument transformation

**Use:** *static argument transformation* for rewriting a recursion so that an argument which every recursive call passes on unchanged is no longer an argument of the recursion.

**Source:** [Santos](bibliography.md#santos-1995) §7.1 defines it for Haskell, and calls such arguments static.

**How Feijoa differs:** the [proposal for finite types](design/finite-types-in-programs.md#three-passes-over-the-extracted-program) applies it to folds that return functions, where it leaves a loop. For Santos the gain is that less is allocated and passed.

## Names not yet checked

Neither of these has been compared with the literature. Check one when your work touches it, and move it to an entry above.

- **Residualization**, for how the extractor removes cubical operations before a program runs. Compare the literature on partial evaluation.
- **Binder hygiene**, for the rules that stop elaboration from capturing an author's variable. Compare the literature on macro hygiene. [How Feijoa works](design/how-it-works.md#names-in-core) compares how other provers avoid capture, but not this name.
