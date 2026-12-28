# Guidelines for Design Documents

These guidelines say which changes to Feijoa need a design document, what the document must say, and how a reviewer checks it. Authors use them before they write code, and reviewers use them on every pull request.

A **design document** here is a file that says what a part of Feijoa promises, how it works, or why it is the way it is. The [system architecture](design/README.md#design-documents) lists the living specifications and the design notes. Decision records (ADRs) are in [decisions.md](decisions.md) and [decisions/](decisions/README.md). [bazel/README.md](../bazel/README.md) covers the build, and [lib/README.md](../lib/README.md) the library.

## What we aim for

Somebody who has the documents, and neither the pull requests nor the author, can answer four questions about each part of Feijoa:

| Question | Where the answer belongs |
| --- | --- |
| What does it promise, and to whom? | The [specification](design/specification.md), with the exact form in the [rule sheet](design/rule-sheet.md), the [grammar](design/surface-grammar.md) or the [compatibility policy](design/compatibility.md) |
| How does it keep the promise? | The part's living specification, such as [kernel.md](design/kernel.md) or [extraction.md](design/extraction.md) |
| Why this way and not another? | An ADR for a decision, or a design note for a longer comparison |
| How good must it be, and how do we know that it is? | The [quality goals](design/quality-goals.md) |

We want every promise and every decision covered, not every file. A module needs no document of its own, an invariant of the code belongs in the comment beside it, and one sentence in an existing document is often enough. More pages are not better coverage: each one has to be kept true.

## Which changes need one

| The change | What must cover it |
| --- | --- |
| Changes what a component promises, an invariant, or what a generated file guarantees | The specification |
| Adds, changes or removes syntax, a tactic, or something the elaborator fills in | The grammar if the syntax changes, [elaborator.md](design/elaborator.md), the [guide](guide.md) for authors, and the reasons in an ADR or a design note |
| Changes the rules or the built-in types | The rule sheet and an ADR. The [owner decides](statement-review-guidelines.md#theorems-about-feijoa-itself) |
| Changes how the kernel, the matcher, the elaborator, the extractor or the server works, so that its living specification is no longer the whole story | That specification |
| Changes a command, an exit code, a JSON field or a file format | The compatibility policy, which also asks for an ADR if the change breaks something, or [object-files.md](design/object-files.md) for the files of a build |
| Changes the build, or what a passing check shows | bazel/README.md or the [verification gates](organization.md#verification-gates-scriptsverifysh), and the specification if a [guarantee of the build](design/specification.md#what-a-bazel-build-guarantees) changes |
| Starts a stage of the library | Its entry in [PLAN.md](../PLAN.md), which says why this mathematics comes next. A new convention goes in lib/README.md. A ported file needs only its ledger row |
| Picks one of several real alternatives, where changing it later would mean redoing work that rests on it | An ADR |
| Departs from an ADR, or from how the literature does it | A new ADR, or a revision of the old one. [Some ADRs](decisions.md) change only through the owner |

Removing something needs the same documents as adding it. A change can match several rows.

**These need no new document:**

- a fix that makes the code do what a document already says
- a refactoring that changes neither a promise nor a design that a document describes
- a proof, a test, or a clearer error message
- a speedup with the same results, unless it brings in an idea that the next person has to know before they can change the code safely

They still have to leave the existing documents true.

**When the document is due.** It lands before the code or in the same pull request. If a design takes several pull requests, the document comes first and says which steps are done, as [object-files.md](design/object-files.md) does. A promise to write it later does not count. Experiments under `Feijoa/Experiments/` follow the [proof-of-concept rules](organization.md#proof-of-concept-poc-lifecycle) instead, and need a design document when they graduate.

## What the document must say

A reader needs these five things about a design. A small decision may take a sentence for each.

1. **The problem,** and which goal or user it serves.
2. **The design,** precisely enough to predict what happens in the corner cases, and what it does not promise.
3. **The alternatives,** with the reason against each. Doing nothing is one of them. Say what the literature or a comparable system does, as [Build on existing work](../AGENTS.md#how-to-read-our-docs-rationale-over-dogma) asks.
4. **The costs,** such as a larger gate, slower checking, or something that users can no longer do.
5. **What is open,** and what evidence would change the decision.

An ADR's fields hold these, with the last under "Revisit if". A living specification needs only the second, and links to the ADR or the note for the rest.

## How to review it

1. **List the decisions before you read the description.** Go through the diff, and write down what each part of it decides that a later reader could ask "why?" about. Match each decision with a row of the table above. One that matches no row needs no document.
2. **Find the sentence that covers each one.** Look under `docs/design/` and `docs/decisions/`, and in the files that the row names. A pull request's description, an issue, a comment and a commit message do not count, because a reader of the repository does not find them. A [research log](research-log/README.md) entry is evidence for a decision and does not replace its ADR.
3. **Check the document against the code** at the commit you review. Search the documents for each name, limit and claim that the diff changes, including the lists of what is done and what is missing.
4. **Judge the design as the document gives it.** Is a case missing? Is a claim wrong? Is there an obvious alternative that it does not mention? Are the costs believable?
5. **Report it** under "Design documents", with a line for each decision: the decision, and a link to what covers it or what is missing. If the change needs none, say which line of the list above it falls under.

**These block the pull request:**

- a decision in the table that no document covers
- a document that the change makes false
- a document that leaves out one of the five things, so that a reader could not tell why this design was chosen or what it does

**These do not block it:**

- a gap that `main` already had. The author documents what this change decides, and not the whole part it touches. Report the old gap as an issue.
- a wish for a longer document, another format or a separate file. If a sentence in an existing document would do, ask for the sentence.

A missing document is for the author to write, and not a question for the owner. If a changed sentence of the specification or the quality goals would promise less, the [guidelines for changed statements](statement-review-guidelines.md) also apply.

## Where this comes from

Comparable projects ask for a design document for some changes and exempt the rest. We follow them where they agree:

| Rule | Source |
| --- | --- |
| Which changes need a document | [Rust](bibliography.md#rust-rfc-process) asks for one for any change to the language that is not a bug fix, for removing a feature and for large library additions. [GHC](bibliography.md#ghc-proposals) names changes to syntax or semantics, major changes that users can see and major features. |
| Which need none | Rust exempts a refactoring that "changing shape does not change meaning" describes, and an improvement in a measurable quality such as speed. GHC exempts bug fixes and minor changes. |
| What it says | The templates of Rust, GHC and [Rocq](bibliography.md#rocq-cep-0) all ask for the motivation, the detailed design, the drawbacks, the alternatives and the unresolved questions. |
| The document comes no later than the code | Rocq: a proposal "is about the design, and has to happen before code is written", and is "finally used as a reference". |
| Questions for judging the design | GHC asks for feedback on completeness, soundness, alternatives, costs and motivation. |
| The reviewer checks that documents stay true | [Google's review guide](bibliography.md#google-code-review-guide): check that a change also updates the documentation, consider deleting what describes deleted code, and "if documentation is missing, ask for it". |

We depart from them in three ways. A group approves their proposals before the code is written, while here the document may arrive with the code, because the same two reviewers read both. Rust and GHC leave most of the compiler's internals to a lighter process, and we ask for them to be covered, because the next author is usually an agent that has only the repository. "What evidence would change the decision" is Feijoa's own, from its [ADRs](decisions.md).

**What we tried.** The session that wrote this compared the table with 15 merged pull requests, by looking at which documents each one changed and at parts of the text. It did not review any of them in full. Fourteen had a document in the place that the table names: #502, #505 and #507 update a living specification, #513, #516, #522, #530 and #535 update the design for object files, #514 and #525 follow ADR-29, #523, #528 and #531 have their stage in PLAN.md, and #526 updates `bazel/README.md`. The exception is [#499](https://github.com/d2b4/feijoa/pull/499), which replaced Lake by Bazel as the only build. The [research log](research-log/2026-12-27-lake-removed.md) records the owner's decision and its reason, and no ADR does.

**Who relies on this page.** Danblick's [prompt for reviewing pull requests](https://github.com/d2b4/danblick/blob/main/y2026/m12/d27/feijoa_foundations/review/pull-request-review.md), which Fable and Antigravity follow, sends reviewers here and does not repeat the rules. A pull request that renames this file or the review section "Design documents" needs a matching one in Danblick.

**What we do not know.** We found three more works that bear on this and could not open them from the session that wrote this page: Parnas and Clements's *A Rational Design Process: How and Why to Fake It* (1986), Nygard's *Documenting Architecture Decisions* (2011) and Ubl's *Design Docs at Google*. Nothing above rests on them, and the four questions under [What we aim for](#what-we-aim-for) are our own arrangement of the documents that Feijoa already has. Nobody has reviewed a pull request with these guidelines yet, and none of the sources measures whether such a rule improves the code. Change the table if reviewers ask for documents that nobody uses, or if a decision that nobody can explain gets through.
