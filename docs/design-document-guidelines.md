# Guidelines for Design Documents

These guidelines say which changes to Feijoa need a design document, what the document must say, and how a reviewer checks it. Authors use them before they write code, and reviewers use them on every pull request.

A **design document** here is a file that says what a part of Feijoa promises, how it works, or why it is the way it is. The [system architecture](design/README.md#design-documents) lists the living specifications and the design notes. Decision records (ADRs) are in [decisions.md](decisions.md) and [decisions/](decisions/README.md). [bazel/README.md](../bazel/README.md) covers the build, and [lib/README.md](../lib/README.md) the library.

## What we aim for

Somebody who has the documents, and neither the pull requests nor the author, can answer five questions about each part of Feijoa:

| Question | Where the answer belongs |
| --- | --- |
| What does it promise, and to whom? | The [specification](design/specification.md), with the exact form in the [rule sheet](design/rule-sheet.md), the [grammar](design/surface-grammar.md) or the [compatibility policy](design/compatibility.md) |
| Which part is responsible, and what does it rest on? | The specification's [components](design/specification.md#components-and-their-promises), and the [layout of the code](organization.md#codebase-layout-and-dependency-direction) |
| How does it keep the promise? | The part's living specification, such as [kernel.md](design/kernel.md) or [extraction.md](design/extraction.md) |
| Why this way and not another? | An ADR for a decision, or a design note for a longer comparison |
| How good must it be, and how do we know that it is? | The [quality goals](design/quality-goals.md) |

We want every promise and every decision covered, not every file. A module needs no document of its own, an invariant of the code belongs in the comment beside it, and one sentence in an existing document is often enough. More pages are not better coverage: each one has to be kept true.

## Which changes need one

| The change | What must cover it |
| --- | --- |
| Changes what a component promises, an invariant, or what a generated file guarantees | The specification |
| Adds, changes or removes syntax, a tactic, or something the elaborator fills in | The grammar if the syntax changes, [elaborator.md](design/elaborator.md), the [guide](guide.md) for authors, and the reasons in an ADR or a design note |
| Changes the rules or the built-in types | The rule sheet, a proposal and an ADR. The [review guidelines](statement-review-guidelines.md#design-decisions) say what else it must show |
| Changes how the kernel, the matcher, the elaborator, the extractor or the server works, so that its living specification is no longer the whole story | That specification |
| Adds or removes a part, or moves a responsibility from one part to another | The layout of the code, and the specification if a component changes |
| Changes a command, an exit code, a JSON field or a file format | The compatibility policy, which also asks for an ADR if the change breaks something, or [object-files.md](design/object-files.md) for the files of a build |
| Changes the build, or what a passing check shows | bazel/README.md or the [verification gates](organization.md#verification-gates-scriptsverifysh), and the specification if a [guarantee of the build](design/specification.md#what-a-bazel-build-guarantees) changes |
| Adds, loosens or removes a limit on time, memory or size, changes whether a quality is proved, gated or only measured, or starts or stops measuring one | The [quality goals](design/quality-goals.md), and the specification if it promises the limit |
| Starts a stage of the library | Its entry in [PLAN.md](../PLAN.md), which says why this mathematics comes next. A new convention goes in lib/README.md. A ported file needs only its ledger row |
| Decides something [architecturally significant](bibliography.md#nygard-2011), which means that it affects "the structure, non-functional characteristics, dependencies, interfaces, or construction techniques", where there was a real alternative | An ADR |
| Proposes or recommends a different design, or reports a trial of one, without changing the code | The note that makes the proposal, with the [five things](#what-the-document-must-say) below. The comparison with the literature and other systems comes before the trial, because it can change what is worth trying |
| Departs from an ADR, or from how the literature does it | A new ADR that supersedes the old one, or a revision of it. [Some ADRs](decisions.md) change only through the owner |

Removing something needs the same documents as adding it. A change can match several rows.

**These need no new document:**

- a fix that makes the code do what a document already says
- a refactoring that changes neither a promise nor a design that a document describes
- a proof, a test, or a clearer error message
- a speedup with the same results, unless it brings in an idea that the next person has to know before they can change the code safely
- a choice with no real alternative. A document that only says how the code will be written is not worth its upkeep

They still have to leave the existing documents true.

**When the document is due.** It lands before the code or in the same pull request. If a design takes several pull requests, the document comes first and says which steps are done, as [object-files.md](design/object-files.md) does. A promise to write it later does not count. Experiments under `Feijoa/Experiments/` follow the [proof-of-concept rules](organization.md#proof-of-concept-poc-lifecycle) instead, and need a design document when they graduate.

## What the document must say

A reader needs these five things about a design. A small decision may take a sentence for each.

1. **The problem,** and which goal or user it serves.
2. **The design,** precisely enough to predict what happens in the corner cases, and what it does not promise.
3. **The alternatives,** with the reason against each. Doing nothing is one of them. Say how the literature and comparable systems solve the problem, with links to what you read, and say what the design adopts from them, adapts or does differently, and why. If you found nothing, say where you looked. [Build on existing work](../AGENTS.md#how-to-read-our-docs-rationale-over-dogma) says how to search and what to record. The owner asked for this in every design proposal (2026-12-29).
   - Weigh every way that one of those systems uses, or say in a sentence why it does not fit Feijoa.
   - Compare the systems on the very thing that would change. If a design gives up an equation, find out whether each system has that equation, and not a similar one.
4. **The costs,** such as a larger gate, slower checking, or something that users can no longer do.
5. **What is open,** and what evidence would change the decision.

**Test what the recommendation rests on.** For each claim that would change it if it were false, give the evidence, or say that the claim is untested. Test a claim about Feijoa in Feijoa, because another system with the same types can behave differently. "A much larger project" is such a claim too: say what the work would be, part by part.

An ADR's fields hold these, with the last under "Revisit if". A living specification needs only the second, and links to the ADR or the note for the rest.

## From the proposal to the decision

1. **Write the proposal before you ask anyone to choose.** A question with two answers hides the alternatives that nobody has looked for. A choice that needs no document needs no proposal either: make it, and record it in a line.
2. **Decide in the pull request that adds the proposal.** Say in the description what it decides, and add the ADR in the same pull request. The two approvals then cover the decision, and nobody is asked again. If the evidence does not settle the choice yet, say what is missing and who will supply it.
3. **Ask the owner only if a written rule reserves the choice.** Name each rule that reserves it, and check whether its reason applies to this change. Ask by adding an entry, with a link to the proposal, to [the list of proposals that need the owner](https://github.com/d2b4/danblick/blob/main/y2026/m12/d27/feijoa_foundations/open-proposals.md). That entry is the one time the owner is asked, so no issue or message repeats it. Where the reason of a rule does not apply, say so in the same entry and propose the narrower rule, because only the owner can change who decides.

## How to review it

1. **List the decisions before you read the description.** Go through the diff, and write down what each part of it decides that a later reader could ask "why?" about. Match each decision with a row of the table above. One that matches no row needs no document.
2. **Find the sentence that covers each one.** Look under `docs/design/` and `docs/decisions/`, and in the files that the row names. A pull request's description, an issue, a comment and a commit message do not count, because a reader of the repository does not find them. A [research log](research-log/README.md) entry is evidence for a decision and does not replace its ADR.
3. **Check the document against the code** at the commit you review. Search the documents for each name, limit and claim that the diff changes, including the lists of what is done and what is missing.
4. **Judge the design as the document gives it.** Is a case missing? Is a claim wrong? Is there an obvious alternative that it does not mention, such as the way that one of the systems it names works? Does it compare them on the thing that would change? Are the costs believable? Pick the claim that the recommendation rests on most, and test it yourself.
5. **Report it** under "Design documents", with a line for each decision: the decision, and a link to what covers it or what is missing. If the change needs none, say which line of the list above it falls under.

**These block the pull request:**

- a decision in the table that no document covers
- a document that the change makes false
- a design or a proposal that does not say how the literature and comparable systems solve the problem, or where the author looked. One sentence is enough for a small design, and so is a link to an ADR or a note that says it
- a document that leaves out one of the five things, so that a reader could not tell why this design was chosen or what it does. A link to where the other things are said counts, and a living specification needs only the design and that link
- a claim that the recommendation rests on, with neither evidence nor a note that it is untested

**These do not block it:**

- a gap that `main` already had. The author documents what this change decides, and not the whole part it touches. Report the old gap as an issue.
- a wish for a longer document, another format or a separate file. If a sentence in an existing document would do, ask for the sentence.

A missing document is for the author to write, and not a question for the owner. If a changed sentence of the specification or the quality goals would promise less, the [guidelines for changed statements](statement-review-guidelines.md) also apply.

## Where this comes from

Published advice and the rules of comparable projects agree on most of this, and we follow them where they do:

| Rule | Source |
| --- | --- |
| The aim is a set of questions that the documents answer | [Parnas and Clements](bibliography.md#parnas-and-clements-1986) design each document "by stating the questions that it must answer", for the maintainers who come later. Their documents cover requirements, the responsibilities of the modules, their interfaces and their internal design, close to our first three questions. |
| Which changes need a document | [Rust](bibliography.md#rust-rfc-process) asks for one for any change to the language that is not a bug fix, for removing a feature and for large library additions. [GHC](bibliography.md#ghc-proposals) names changes to syntax or semantics, major changes that users can see and major features. The row on significant decisions is [Nygard's](bibliography.md#nygard-2011), whose format our ADRs resemble. |
| Which need none | Rust exempts a refactoring that "changing shape does not change meaning" describes, and an improvement in a measurable quality such as speed. GHC exempts bug fixes and minor changes. [Ubl](bibliography.md#ubl-2020) finds little value in a document when the solution is not ambiguous. |
| What it says | The templates of Rust, GHC and [Rocq](bibliography.md#rocq-cep-0) all ask for the motivation, the detailed design, the drawbacks, the alternatives and the unresolved questions. Parnas and Clements record every alternative that they rejected, with the reason. |
| The document comes no later than the code | Rocq: a proposal "is about the design, and has to happen before code is written", and is "finally used as a reference". Parnas and Clements count no decision as made until it is in the documents. |
| The pull request that adds the proposal decides | [Rust](bibliography.md#rust-rfc-process): once the RFC is merged, it is "active" and "may be implemented". A decision needs "enough of the tradeoffs" discussed and the argument for it "clearly articulated". It does not need everybody to agree. |
| Questions for judging the design | GHC asks for feedback on completeness, soundness, alternatives, costs and motivation. |
| A change leaves no document false | Parnas and Clements: "If a change is made, all documentation that is invalidated must be changed." [Google's review guide](bibliography.md#google-code-review-guide) has the reviewer check it, and "if documentation is missing, ask for it". |

We depart from them in four ways. In Rust, GHC and Rocq a group approves a proposal before the code is written, while here the document may arrive with the code, because the same reviewers read both. Rust and GHC leave most of the compiler's internals to a lighter process, and we ask for them to be covered, because the next author is usually an agent that has only the repository. "What evidence would change the decision" is Feijoa's own, from its [ADRs](decisions.md). Rust also keeps a decision open for ten days of final comments. We do not wait, because both reviewers have to approve and a decision can be revised later. On 2026-12-30 the owner asked that merges not wait for time to pass.

**What we tried.** The session that wrote this compared the table with 15 merged pull requests, by looking at which documents each one changed and at parts of the text. It did not review any of them in full. Fourteen had a document in the place that the table names: #502, #505 and #507 update a living specification, #513, #516, #522, #530 and #535 update the design for object files, #514 and #525 follow ADR-29, #523, #528 and #531 have their stage in PLAN.md, and #526 updates `bazel/README.md`. The exception is [#499](https://github.com/d2b4/feijoa/pull/499), which replaced Lake by Bazel as the only build. The [research log](research-log/2026-12-27-lake-removed.md) records the owner's decision and its reason, and no ADR does ([danblick issue 62](https://github.com/d2b4/danblick/issues/62)).

**Where it failed.** On 2026-12-29 a session recommended numbers for the bound variables of core, and then tried them, without saying that Rocq, Lean and Agda already work that way. The rule to search was in AGENTS.md and in item 3 above. But the table listed only changes, and the recommendation was one section of a report that changed no code, so neither the author nor the two reviewers applied it ([pull request 565](https://github.com/d2b4/feijoa/pull/565)). The owner noticed. The row on proposals and the matching line under "These block the pull request" are from that day.

**A worked example.** The [proposal on higher inductive types](design/higher-inductive-types.md) asks whether Feijoa should keep its built-in suspension. The question went to the owner on 2026-12-29 with a trial, a comparison of six systems and two answers, remove or keep. Five things were wrong on the way to a decision, and each one is behind a rule above:

| What was wrong | What showed it |
| --- | --- |
| The question left out a third answer. In most cubical systems authors declare such types. The comparison said so, and nobody took it up as an alternative. | The owner asked what the literature does |
| An agent called that third answer "a much larger project" without having looked at the code. | The owner asked why it would be larger |
| The comparison was about the wrong equation. It gave the one for functions on a meridian, which Feijoa keeps, and not the one for coercion, which it would lose. Both reviewers passed it. | A test in Cubical Agda, made for the proposal. Its declared suspension lacks that equation too |
| The proposal said that Feijoa's circle has an equation, because Agda's has it. | Both reviewers tested it in Feijoa |
| The owner was asked with the proposal, and once more after it had merged. Neither message said which rules keep the choice with the owner. | The owner asked: "You've now written a design doc on the decision, why would you need outside input on this" (2026-12-30) |

The recommendation stayed the same throughout. What changed is what it rests on, and that it now names a better next step, the graph quotient. The pull request with the proposal was open ten minutes after the owner asked for it, and merged an hour and a half later, so writing it first would have cost little.

Asking once with the proposal was right, because the statement guidelines of that day kept this choice with the owner twice:

- **A change to the built-in types.** The reason given is that no check can catch a wrong rule. A change that only takes a type out adds no rule, so this reason does not reach it.
- **A change that settles one of the specification's open questions.** The [first of them](design/specification.md#open-questions) asks which built-in types are essential, and named suspensions then. Until the owner answered, the specification said, the present behaviour was neither extended nor deleted. The reason given is that nobody has written down what is wanted. That does reach a removal.

So the second rule alone was enough to need the owner's answer, and a message that named it would have told the owner why. The same day the owner asked for the rules to change, because such a decision "should be based on merits and analysis rather than escalation to me". A proposal now [settles both kinds of change](design/statement-changes.md#design-decisions).

**Who relies on this page.** Danblick's [prompt for reviewing pull requests](https://github.com/d2b4/danblick/blob/main/y2026/m12/d27/feijoa_foundations/review/pull-request-review.md), which Fable and Antigravity follow, sends reviewers here and does not repeat the rules, from Danblick's [pull request 60](https://github.com/d2b4/danblick/pull/60) on. So does the [brief](https://github.com/d2b4/danblick/blob/main/y2026/m12/d12/feijoa_workers/templates/pr-reviewer.txt) for the reviewer that Feijoa's runner starts. A pull request that renames this file or the review section "Design documents" needs a matching one in Danblick.

**What we do not know.** None of the sources measures whether such a rule improves the code. The cost is a list of decisions in the review of every pull request, even one that needs no document, and we have not measured how long that takes. Change the table if reviewers ask for documents that nobody uses, or if a decision that nobody can explain gets through.

An agent added the section [From the proposal to the decision](#from-the-proposal-to-the-decision) and the reviewer's own test of the main claim on 2026-12-30, as working hypotheses that rest on the one example above. They cost a proposal before each large question, and a test in each review of a proposal. They should change if agents who follow them settle questions that turn out to be the owner's, or if the reviewers' tests keep finding nothing.
