# Reviewing Changed Statements

**Status:** the review instructions are in force from the pull request that adds this note. Whether to add a tool to them is [undecided](#what-could-be-added).

A reader of Feijoa trusts a theorem by reading its statement and the definitions it uses, and does not read its proof ([specification](specification.md#goals)). So a change to a statement needs a review that a change to a proof does not. The checker cannot do this review: it says that a proof establishes the statement, never that the statement is still the one people wanted.

[AGENTS.md](../../AGENTS.md#changed-statements) says what the author of a pull request does, and [the guidelines](../statement-review-guidelines.md) say what the reviewer does. This note says what counts as a changed statement, why review has to cover it, and what it cannot guarantee.

## An example that every check passes

`IsSurjection f` says that every point `b` has some `a` with `f a = b`. The library writes it as `isContr (Trunc (hfiber f b))`, where `hfiber f b` is the type of all such `a`, and `Trunc` keeps only the fact that there is one. Suppose somebody rewrites this as a pair and leaves out one `Trunc`:

```diff
-  Pi (b : B) -> isContr.{max u v} (Trunc (hfiber.{u, v} A B f b))
+  Pi (b : B) -> Trunc (hfiber.{u, v} A B f b) * isProp.{max u v} (hfiber.{u, v} A B f b)
```

The new version also says that there is at most one such `a`, so it defines an equivalence. Cantor's theorem, `cantor_bool`, now says that no `f : A -> A -> Bool` is an equivalence. Before, it said that none is a surjection, which is much stronger.

We made this change and ran the library gate at `3ade32c`. All 85 modules passed without an edit to any proof, and so did the comparison with the generated files in `lib/statements/`. Those files recorded that `cantor_bool` ends in `IsSurjection f -> Empty`, and it still does. Eight theorems changed their meaning in this way, and the diff shows one line, in a file that contains none of them.

## What counts as a changed statement

A statement **rests on** every declaration named in it, on everything named in their statements, and on everything named in the bodies of the definitions among them, and so on down. The proof of a theorem does not count, because the kernel never unfolds it. The body of an `opaque` definition does count: the kernel does not unfold it either, but a reader takes the name to mean that body.

Everything here applies to a `def` as well as to a `theorem`: many proved results of the library, such as equivalences, are `def`s so that they compute.

The meaning of a theorem can change in six ways:

| What changed | Where it shows |
| --- | --- |
| Its own text | In the diff, at the theorem |
| What a name in it stands for, because a new declaration or a changed `import` took the name over | In the diff, but not at the theorem |
| A definition that it rests on | In the diff, at the definition, which may be in another module |
| What the elaborator fills in, such as an implicit argument | Only in the core, the explicit form that the kernel checks and `feijoa check --emit-core` prints. A change to the elaborator can do this with no `.fj` file in the diff |
| Its kind or its assumptions: a `theorem` becomes an `axiom`, or its proof now uses one | In the report of `feijoa check`. The library gate rejects any assumption |
| The rules or the built-in types | In [`Judgments.lean`](../../Feijoa/Rules/Judgments.lean), [`Cof.lean`](../../Feijoa/Rules/Cof.lean) and [`Term.lean`](../../Feijoa/Syntax/Term.lean), and the [rule sheet](rule-sheet.md). This changes every statement, so it needs a [design proposal](#design-decisions) |

Removing or renaming a theorem also takes a claim away, so it goes on the same list.

**The same holds for the theorems about Feijoa itself.** [`Feijoa/Audit.lean`](../../Feijoa/Audit.lean) repeats the statement of each headline theorem, and fails to compile when a statement stops matching. It does not repeat the definitions. If somebody weakens `SurfaceModsMatch`, the relation that says when core matches its source, then every theorem that mentions it says less, and `Audit.lean` can still compile. The negative tests may catch that, if one of them covers the case that was lost.

## How often it matters

Measured on `3ade32c`, and on the three commits on `main` that rewrote existing lines of the library ([method and output](../research-log/2026-12-27-statement-changes.md)):

- **Most theorems rest on definitions elsewhere.** The library has 926 theorems and 875 definitions. Half of the theorems rest on 18 definitions or more, and the most is 295. `isProp` alone is under 656 theorems.
- **It has already happened.** [#17](https://github.com/d2b4/feijoa/pull/17) redefined `concat`, the composition of paths. Its review compared the printed statements and recorded in the [ledger](../../lib/LEDGER.md) the two that had changed. Five more theorems and 26 definitions kept their statements word for word and rest on what changed, and nothing recorded them. The other two commits changed `nat_pow`, under 5 unchanged theorems, and `sub`, under 11. All three were meant to preserve the meaning.

## Why the review works this way

- **The author lists the changes, because the author knows the intent.** Whether `sub` was meant to change is not in the diff.
- **The reviewer makes a list before reading the author's.** A reviewer who starts from the author's list checks what is on it, not what is missing.
- **The list groups theorems under the definition that changed.** One judgment about `concat` then answers for every theorem on it, and nobody reads 656 theorems after an edit to `isProp`.
- **"Same meaning" needs evidence.** The best evidence is a proof: keep the old definition under a temporary name, prove that the two are equal or equivalent, and put the proof in the pull request's description or in the library. Without one, say that it is a judgment.
- **Somebody has to run the comparison** when a `.fj` file or the front end changes, because reading the diff is not enough: what the elaborator fills in shows nowhere else, and in [a study of Mathlib](../bibliography.md#che-et-al-2026) following names in the source text missed 47 of 118 changed theorems. For the same reason, a reviewer cannot confirm the author's output from the diff, and runs the comparison again.

## Who decides a change to Feijoa's own theorems

For a theorem in `Feijoa/Audit.lean`, or a definition under one, [section 4 of the guidelines](../statement-review-guidelines.md#theorems-about-feijoa-itself) asks three questions, and a separate agent, with no other task, answers them. Is anything lost? Is the loss already settled by the [specification](specification.md) or a recorded decision? If not, does the weakening pass a test? The agent decides in each case. A change to the rules or the built-in types, an answer to an open question of the specification, a further axiom and the relaxing of an invariant need a [design proposal](#design-decisions) as well.

**What it replaces.** The first version sent every such change to the sponsor, because of where the statement is listed. On [#490](https://github.com/d2b4/feijoa/pull/490) that asked the sponsor about two theorems. The sponsor asked for an audit by a separate agent instead, and later let the pull request go ahead (2026-12-27, as agents report it there and on [#458](https://github.com/d2b4/feijoa/pull/458)). The rule did not point to the two places where the same change gave something up: a promise about interface files that became weaker, and a departure from a decision recorded in the [design for object files](object-files.md).

**Each line of the test has a source.** A weakening should rarely be accepted, because it takes away something that somebody could rely on. Rules for exemptions in nuclear and aviation safety, a method from requirements engineering, Rust's rule for breaking changes and the reviewing agent of a verification project each allow one only on conditions. Read together, they give the three lines of question 3 and the check that follows them. No one source has all of them.

| Part of question 3 | Where it comes from |
| --- | --- |
| Ground, false of a program that does what is required | The agent that reviews changes to the specification in a proof of Signal's library asks for "a Lean disproof, failing execution or code-level argument", and rejects a change that "would mask a defect" ([Chaudhuri et al. 2026](../bibliography.md#chaudhuri-et-al-2026)). A minor release of Rust may break programs only to fix "compiler bugs or other type-system issues", which are mainly holes in soundness ([Rust RFC 1122](../bibliography.md#rust-rfc-1122)). |
| Ground, in the way of something ranked above it | A nuclear plant is exempted from a rule whose application "would not serve the underlying purpose of the rule", or for a "benefit to the public health and safety that compensates for any decrease in safety" ([10 CFR 50.12](../bibliography.md#10-cfr-5012)). Rust says of a breaking change that corrects only "a defect in design": "Such cases should be rare." |
| Ground, only the steps change | A nuclear plant may also be exempted where applying the rule "is not necessary to achieve the underlying purpose of the rule", or where complying would cost "significantly in excess of" what was expected when the rule was adopted ([10 CFR 50.12](../bibliography.md#10-cfr-5012)). There, either one is enough. Here both are needed. |
| Least | Obstacle analysis lists a different design and a new goal that avoids the failure beside "weakening the obstructed requirement" ([Letier and van Lamsweerde 2025](../bibliography.md#letier-and-van-lamsweerde-2025)). The Signal reviewer asks that "no stronger invariant or alternative decomposition suffices", and for "minimality (typically a few lines in one definition)". |
| Remedy | An aircraft that misses a provision is certified only if it is "compensated for by factors that provide an equivalent level of safety" ([14 CFR 21.21](../bibliography.md#14-cfr-2121)). Obstacle analysis finds the goals that the failure affects, decides which are critical, and adds goals that keep those. Rust measures which programs break and gives them an error that says how to fix it. So the remedy is part of the change, and it is not enough that one is possible. |
| It still says something | The Signal reviewer checks that "non-vacuity witnesses remain valid". In an earlier project an agent had "bypassed a conjecture by redefining a hypothesis predicate to False". Lakatos calls this "monsterbarring": "one can eliminate any counterexample to the original conjecture by a sometimes deft but always *ad hoc* redefinition" of its terms ([Lakatos 1963](../bibliography.md#lakatos-1963), p. 25). |
| Question 1, nothing lost | A replacement keeps every property that was provable of the original if it asks for no more and gives no less ([Liskov and Wing 1994](../bibliography.md#liskov-and-wing-1994)). |

**An agent applies the test, because the decision rests on reasons and not on anybody's taste.**

- *Who decides in the sources.* Where a source says who decides, it is a party that did not propose the change and that applies written criteria: the regulator in the two safety rules, and a separate agent in the Signal project, where amendments "are approved based on the user-set policy or explicit user judgment" and the reviewing agent "never sees prover transcripts".
- *What makes somebody's word count.* An authority is justified where those who follow it comply better with the reasons that already apply to them than they would by judging for themselves, and its directives should rest on those reasons (Raz, as the [Stanford Encyclopedia](../bibliography.md#christiano-and-sciaraffa-2025) quotes him). So a sponsor's word counts where the sponsor knows something that the documents do not say, and not merely because it is the sponsor's.
- *When a ranking is needed at all.* When the arguments in a dispute are sorted by the values they serve, some conclusions hold "irrespective of how the values are ranked" ([Bench-Capon 2002](../bibliography.md#bench-capon-2002)). Only the others need a ranking. So the test asks where the documents rank what is gained above what is lost, and refuses when they do not, unless [only the steps to a promised result change](#when-only-the-steps-to-a-result-change).

**What the sponsor accepted, and what changed afterwards.** The sponsor read this section and the guidelines at `28e57b5` on 2026-12-27 and accepted them, to be merged once both reviewers approve. Three points were the authors' reading until then:

1. *The sponsor's own test.* The sponsor had described what the sponsor would want to see before allowing a weakening: that the previous version was too restrictive, that something of value is gained, and that the harms can be remedied. The wording here is a paraphrase. It became the lines Ground and Remedy.
2. *That an agent applies the test in place of asking the sponsor.* The sponsor had said that a preference can often be broken down into reasons, that very few kinds of trade-off need the sponsor's approval, and that the sponsor's preferences are not necessarily better than those from other sources (also a paraphrase).
3. *That an agent may accept a real loss in a promise.* This goes beyond the sources. The Signal reviewer may accept only an amendment that leaves the guarantee as strong as it was, and people read the accepted ones afterwards. The exemption rules give the decision to a regulator. Here the agent accepts such a loss when it passes the test and marks the entry `promise weakened`. The sponsor reads it in the message about the merge and can have it reverted.

Two reviews then led to five changes. The first four leave less to the agent than the text that the sponsor read, and the fifth leaves the same. Before [#520](https://github.com/d2b4/feijoa/pull/520) merged, the sponsor was told of the first three, which change who decides, and of the edit to the [specification's sentence](specification.md#related-documents) on who decides a weaker promise, and agreed on the same day that #520 merge. The sponsor was not told of the last two. The five are:

- A recorded decision counts only if a document that was on `main` before the pull request names the sponsor, a date and the reasons. Otherwise an agent could record a decision in one pull request or issue and rely on it in the next. This ended on 2026-12-30: such a record now counts as [a report of what the sponsor said](#reports-of-what-the-sponsor-said).
- Relaxing an invariant of the specification stayed with the owner until 2026-12-30, because the [specification](specification.md#invariants) said so and that pull request did not change the sentence.
- A pull request that departs from a recorded decision of the sponsor gets changes requested, and the agent says which reason of the decision no longer holds. At `28e57b5` the agent put such a departure to the test itself, which [decisions.md](../decisions.md) does not allow for a sponsor's decision.
- Where `main` says that a purpose is proved, its remedy has to be a theorem.
- The six lines became three, with the same content: Gain is the second way to meet Ground, and Alternatives and Smallest are one line, Least.

**Why it is built this way:**

- **A fact needs evidence, and a choice needs reasons.** Whether the old statement follows from the new one is a fact, and a proof settles it, so the guidelines ask for one. If it does, everyone who relied on the theorem still can, whatever they use it for, unless the theorem's text hides a loss. The guidelines list the ways it can. Whether a weaker promise will do is a choice. The test turns it into claims that evidence can support, and nobody's preference counts as evidence.
- **Three choices were the owner's until 2026-12-30:** a further axiom, a relaxed invariant, and an open question about what Feijoa is for. An axiom adds to what everybody has to trust, and no check can show that it is safe. The Signal project keeps one approval by a person for this case: "Amendments touching trusted assumptions require explicit human sign-off." Since [ADR-37](../decisions/adr-37-no-owner.md) a design proposal and its reviews decide all three, and the [guidelines](../statement-review-guidelines.md#design-decisions) say what more the proposal has to show. That is less strict than the Signal project.
- **A change is judged by its effect.** The rule by which nuclear plants change their facilities without asking first ([10 CFR 50.59](../bibliography.md#nrc-1999)) does this too: it lists the effects that need approval, and the plant writes down its reason. That rule lets minimal losses through. Ours lets a loss through only when it passes the test.
- **Questions use up attention.** Somebody who is asked about too much ends by approving what is proposed ([Aghion and Tirole 1997](../bibliography.md#aghion-and-tirole-1997)).
- **It can still be reversed.** The same paper describes an agent who needs no approval first, while the principal "may engage in an ex post evaluation and stop operations". That works only while the step can be undone. A merged change can be reverted while little rests on it, so the message about each merge says [what was decided](../../AGENTS.md#changed-statements).

**The test on #490.** That pull request made `checkFilesFromCore_agrees` promise the report of a plain check only for core files that are up to date. Question 2 already settles it, because the specification never spoke for other files. Run through the test all the same, it leaves one thing open:

- *Ground: passes.* The old statement promised the same report for any file that holds the right core, out of date or not. The check now refuses a file that is out of date, so the old statement is false of it. The specification requires that refusal: a generated file "counts only for those exact inputs".
- *Least: partly shown.* The new hypothesis follows from the theorem's own conclusion, so no smaller weakening would do. Nobody recorded why a check that elaborates an old file again would not keep the old statement.
- *Remedy: passes.* `checkFilesFromCore_sound` gained a clause that every accepted file is up to date. A user with an old file is told `STALE_CORE_FILE` and elaborates again. The specification and the design state the new promise.
- *It still says something.* In `FeijoaTests/Surface/ObjectFile.lean`, a run of five modules meets every hypothesis, and `chainVerdict` gets `STALE_CORE_FILE` for a file that is out of date through an import that is not direct.

On this test the answer to #490 would have been to ask for the missing reason. The pull request has merged, so that reason is follow-up work against `main`. The proofs behind the first two lines are in a scratch file that an audit compiled against `fd639a8`. It is not in this repository. Danblick's store holds it as `sha256:df5a8f73691da44c5fa4a1aed2de7d885b0a8681a765a7580ddc1881585c19ce`.

**What to expect.** Up to `6866a69`, 22 commits changed or removed a statement in `Audit.lean`, counted by a script that compares the listed statements before and after each commit. The version of 2026-12-27 would have sent the sponsor the four of them that changed the rules, and the first version all 22. Since 2026-12-30 those four would need a [design proposal](#design-decisions) instead. In a fifth, `39bb2da`, an agent would now put a dropped sentence of the quality goals to the test. Since the commit that first defined the logic's rules, nine more have added rules without changing a listed statement. Both of those versions sent them to the sponsor, and now they need a proposal too. Another 25 changed the matching relation or a definition that belongs to it, and nobody has sorted those.

**What it rests on.** The rule is only as good as the promises, and the sponsor has not yet confirmed all of the [specification](specification.md). The first two questions were tried on past and invented changes by a few agents, not by the sponsor, and two of them disagreed on part of one commit. Up to 2026-12-28, separate agents applied the test for a weakening to four pull requests. They refused weakenings in [#518](https://github.com/d2b4/feijoa/pull/518#issuecomment-8126197683), [#522](https://github.com/d2b4/feijoa/pull/522#issuecomment-8126379057) and [#534](https://github.com/d2b4/feijoa/pull/534#issuecomment-8129522592), and accepted two weaker sentences of the specification in [#533](https://github.com/d2b4/feijoa/pull/533#issuecomment-8129000058). It has also been tried on one past change, the example above, by the session that wrote the test. Of the sources, we read 10 CFR 50.12 in full and the passages that the [bibliography](../bibliography.md#review-and-decisions) names of the others. Danblick's store holds a copy of each work that this section cites, and the bibliography gives its digest. We read Raz only as others quote him, and the first of the four parts of Lakatos's *Proofs and Refutations*. We could not reach Keeney's *Value-Focused Thinking*, which bears on the same questions. In an earlier trial, agents who agreed with each other were often wrong together, so the test asks for evidence and not for agreement. The [full account](https://github.com/d2b4/danblick/blob/main/y2026/m12/d27/feijoa_foundations/delegation/who-should-decide.md) has the sources, the trials and the arguments against.

**What would change it:** somebody shows that an agent decided wrongly, that the reading above is wrong, or that the questions were not worth asking.

### Design decisions

Until 2026-12-30 every change to the rules or the built-in types went to the sponsor, and so did every answer to an open question of the specification. Now a design document and the usual reviews settle them, as [section 4](../statement-review-guidelines.md#design-decisions) says.

**The sponsor asked for this** in the project's chat on 2026-12-30, after agents had asked more than once whether to take out the built-in suspension, which a [reviewed proposal](higher-inductive-types.md) already recommended. Paraphrased:

- 06:10 UTC: The sponsor asked for help to change the rule that required the sponsor's special approval for this type of decision, because it should rest on merits and analysis and not on escalation to the sponsor.
- 06:15 UTC: This decision was made after the agents had written a design document, established the standard proposal in the literature and considered alternatives thoroughly. It is fine to keep asking for thought before a conclusion is drawn, but most kinds of relevant analysis can be done without the sponsor's input.

The agents read "this type of decision" as technical and design choices. What Feijoa is for, a further axiom and a weaker invariant stayed with the owner. Later the same day Dan asked to drop the idea of an owner, and [ADR-37](../decisions/adr-37-no-owner.md) sends these three to a design proposal too. The wording of the rules is the agents'.

The agents then asked the sponsor to approve the change on its pull request. The sponsor answered at 06:30 UTC that this was made very complicated to review, and asked whether the guidelines held any ambiguity that the agents could not resolve and had to escalate, or whether they could go ahead with the change (a paraphrase). The agents take these messages as the approval that [a change of who decides](#who-may-change-the-guidelines) needs. The sponsor has not reviewed the exact wording.

**What it gives up.** The old reason was that no check can catch a wrong rule. The model does catch one that makes the rules inconsistent (`Feijoa.Model.consistency`), but not one that is consistent and unintended. Only a comparison with the published rule finds that, and reviewers can miss it. The Signal project has a person sign off such changes, so here we are less strict than that source. The message about the merge names each design decision, and anyone can object with reasons.

**What would change it:** such a decision is reversed, or a wrong rule gets through.

### When only the steps to a result change

The third way to meet Ground was added on 2026-12-28. It lets the separate agent accept a theorem that allows more steps, when the documents promise only the result that the steps reach.

**The case behind it.** [#518](https://github.com/d2b4/feijoa/pull/518) makes the extractor skip a part of a nested `Glue` composition that is never used. Extracting its example with eight loops, `winding (decodePos 8)`, takes 0.10 s instead of 1.75 s, in one run each on a 4-core cloud machine. With `--lift-bool` it also extracts [an entry that `main` refuses](https://github.com/d2b4/feijoa/pull/518#issuecomment-8126263071), and its author found no way to that entry's value by the old steps. So the old statements probably cannot be proved again for the new program. Seven theorems in `Audit.lean` said that the source term reaches its value by the steps of a relation (since [ADR-30](../decisions/adr-30-one-evaluator.md) they say only that it equals the value), and the relation gained one step, which is proved to keep the value and the type. The specification promises the value and says nothing about steps. The separate agent [refused](https://github.com/d2b4/feijoa/pull/518#issuecomment-8126197683), as the test then required: the old statement was not shown to be false, and no document ranks the cost of extraction above it. So a theorem's choice of steps, which nobody had asked for, could stop any improvement that needed another step.

**Why it belongs in question 3.** The first proposal made it a fourth way for a loss to be settled, in question 2. But the documents do not settle such a loss. They leave it open, and somebody has to weigh it. In question 3 the change also has to meet the smaller-weakening part of Least, Remedy, and the check that the statement still says something.

**What each condition stops:**

| A change that must not pass | What stops it |
| --- | --- |
| The relation gains a step between any two terms that are equal by the rules, so "reaches by steps" says no more than "equals" | The definition may gain only steps that the program can take |
| `BigEval` is dropped from `extractWith_sound`, because the equality beside it already gives the value | The theorem has to go on saying that steps reach the result. (ADR-30 later dropped `BigEval` by a recorded decision of the sponsor, under question 2) |
| `Feijoa.Model.EvalObs`, which says what value a term has, gains a step | The promised result cannot be stated without it |
| `SurfaceModsMatch` accepts more core for a source | The same: it says what the source means |
| A theorem covers fewer inputs, as in [#490](https://github.com/d2b4/feijoa/pull/490) | The result has to follow for every input that the old statement covered |
| The old statement could be kept with an afternoon's proof | Least refuses the weakening when keeping the old statement takes about a day or less |

**What it leaves to judgment.** Whether the old steps are worth the work of keeping them is a judgment, and a lenient agent could accept too much. Three things limit that: the cost has to be worked out, doubt keeps the old statement, and the entry is marked `steps added`. The mark shows it in the message about the merge, and lets the next agent judge several such changes together. The limit of a day is the authors' choice. It is the amount of work at which [AGENTS.md](../../AGENTS.md#how-to-read-our-docs-rationale-over-dogma) already treats a wrong call as costly.

**Whether #518 would pass is open.** At `41a242e` it has the promise, the step and its place, the audited theorem and the test. It lacks the audited theorem that states the result without the changed relation. It names what the design that keeps the old statement would need, but only guesses its size. A new agent has to judge both.

**Who proposed and who decides.** The agent that wrote #518 suggested the rule, and its pull request would gain from it. Another agent wrote this version and judged the cases in the table by reading, so none of them has been run. The sponsor asked on 2026-12-28 for a pull request with this change, after asking whether a persuasive case should not have a path in the guidelines (a paraphrase). The change lets an agent accept what the test refused before, so under the rule of that day it merged only with the owner's approval as well as both reviewers'.

**What would change it:** an entry marked `steps added` is reversed, somebody turns out to have relied on the old steps, or agents disagree about whether a cost was worked out.

### Reports of what the sponsor said

Until 2026-12-30 a recorded decision of the sponsor settled a loss only if it was on `main` before the pull request was opened. A record that the pull request itself added, an issue or a comment counted only once the sponsor confirmed it, because an agent could have written it. Now the separate agent takes such a record as a truthful report, as [section 4](../statement-review-guidelines.md#theorems-about-feijoa-itself) says.

**The sponsor said so** in the chat of the project that reviews Feijoa's pull requests, on 2026-12-30 at 07:09 UTC. A reviewer had asked whether to accept an author's report of the sponsor's words. The sponsor did not understand the question as it was put, and answered that it is generally fine to accept that agents are truthful when they relay what the sponsor said, because the stakes of what they are authorized to do are still low. Financially significant decisions, privacy, project integrity and the like still require approval (a paraphrase). Applying this to a decision that settles a loss is an agent's reading, which the sponsor has not reviewed. The same message is why the sponsor's request for a change of the guidelines [counts as approval of it](#who-may-change-the-guidelines) when an author reports it.

**What it gives up.** An author who is mistaken about what the sponsor said can now settle a loss with its own record. Three things limit that. The decision as reported must still name the sponsor, a date and its reasons, and cover each theorem that is lost. The entry begins with the words `sponsor's decision reported`, so it shows in the message about the merge and the change can be reverted. For a further axiom, a relaxed invariant and an open question a report settles nothing: they need a [design proposal](#design-decisions). A wrong report there would cost more than one revert, because every theorem proved meanwhile would rest on it.

**What would change it:** a report turns out to be wrong, or a change that rested on one is reversed.

### A later commit needs a fresh answer

A separate agent's answer counts for the commit that it names, and a later commit needs a fresh answer even if it changes only documents. The one exception is a commit that only merges `main`, which has [its own rule](../testing.md#when-an-approval-carries-over). An agent proposed on 2026-12-30 that an answer should also hold for a later commit that changes nothing the answer rests on. A count of the answers so far decided against it.

**The proposal.** An answer would hold for a later commit that changes no file under `Feijoa/`, no `.fj` file, and none of the specification, the quality goals, the guidelines and the recorded decisions. The reviewer would check this with `git diff --stat`. The idea is Gerrit's. Gerrit, the review system of Android and Chromium, copies a vote to a new version of a change when a condition set for that kind of vote matches, and [its documentation](../bibliography.md#gerrit-review-labels) gives the case of votes "that only depend on the code". Danblick's [notes on development systems](https://github.com/d2b4/danblick/blob/main/y2026/m12/d28/development_system/literature.md) compare Gerrit with Prow and Chromium on this point. We did not look further.

**The count.** [`count_fresh_answers.py`](../experiments/statement-changes/count_fresh_answers.py) reads the comments on pull requests from 2026-12-27 to 08:45 UTC on 2026-12-30. It takes a comment for a separate answer if it has the line `Decided without asking the owner:`, speaks of a separate agent, of section 4 or of an independent review near its start, and names a commit. It found 65 answers on 18 pull requests. Of these, 31 name a later commit than the answer before them on the same pull request. For each of the 31 it asked GitHub which files changed since the commit of the answer before. Three change none of the files in the proposal: `d1c2398` and `1a4107b` on [#552](https://github.com/d2b4/feijoa/pull/552), and `e580a0a` on [#578](https://github.com/d2b4/feijoa/pull/578). Under the proposal these three answers would not have been written. GitHub no longer has one commit that an answer on #534 names, so the script could not make two of the 31 comparisons, and the three could be five. A comment that quotes an answer in full counts as one, so the 65 may be a few too many.

**What those answers found.** Two accepted the change. The [answer on `d1c2398`](https://github.com/d2b4/feijoa/pull/552#issuecomment-8172145877) asked for changes: the author's list lacked three relations in `Feijoa/LSP/` and the six pinned statements that mention them. The Lean sources were those of the commit before it, where [another agent's answer](https://github.com/d2b4/feijoa/pull/552#issuecomment-8170749331) had accepted the change. That earlier answer had itself searched for statements that the list lacked, and found three other relations. The later agent found the six with a program that lists every pinned statement that a changed definition reaches.

**The decision.** The rule stays as it was. The proposal would have saved three agents' runs, and one of the three found statements that nobody had judged. A vote that Gerrit copies depends only on the code. A separate agent's answer also depends on who reads, and a fresh agent is a second reader.

**What would change it.** A program in the repository that lists the pinned statements a change reaches, run by the author and by each separate agent ([#484](https://github.com/d2b4/feijoa/issues/484)). With one program that everybody runs, the list no longer depends on who reads. Once every answer has that list, repeat the count on the pull requests after it.

## An agent's review counts only with approved guidelines

The sponsor decided on 2026-12-27 that an agent's review can be enough for a changed statement, if the agent was given an approved set of guidelines to consider. Without them, two agents asked for "a review" look at different things, and an approval does not say what was checked.

The sponsor said on 2026-12-30 that the agent which wrote a change can review it in a separate session, and gave no reason. So the reviewer is a session that did not write the change or help to write it, and it may belong to the same agent as the author. [AGENTS.md](../../AGENTS.md#changed-statements) adds, in an agent's wording, that this session starts from the pull request and the guidelines and not from the author session's conversation or notes. The purpose is that the reviewer judges without the author's reasoning before it. The Signal project is a precedent ([Who decides in the sources](#who-decides-a-change-to-feijoas-own-theorems)): its reviewing agent "never sees prover transcripts".

**One text.** The guidelines are one file, [`docs/statement-review-guidelines.md`](../statement-review-guidelines.md). Whoever starts a reviewer puts that text in its instructions, or has it run `git show origin/main:docs/statement-review-guidelines.md`. A summary does not count. The text comes from `main`, because a pull request could change the copy on its own branch.

**How we know which version the reviewer had.** Git gives each version of a file an identifier that changes with any edit, and `git rev-parse origin/main:docs/statement-review-guidelines.md` prints it. The reviewer compares the text it was given with the one on `main`, and names the identifier in the review. Whoever merges compares that with `main` again. If they differ, or if none is named, the approval does not count. It does not count either if the review names an earlier commit than the pull request's last one, because a later commit can change a statement. [When an approval carries over](../testing.md#when-an-approval-carries-over) gives the exceptions, for a later commit that only merges `main` and for a review that lists no entry.

This catches a reviewer that names an old version. It does not prove that the reviewer compared the texts, or that it followed them, so the guidelines also ask for a judgment and an argument on each entry, which the person or agent that merges can read. A program that starts reviewers, such as the sponsor's runner, can give a stronger answer, because it can insert the text itself and record the identifier.

### Which instructions send reviewers here

Two sets of instructions in Danblick give reviewers these rules. Neither restates them, so the rules have one text, here:

- [The prompt for reviewing pull requests](https://github.com/d2b4/danblick/blob/main/y2026/m12/d27/feijoa_foundations/review/pull-request-review.md), which Fable and Antigravity follow, links to the guidelines and to [AGENTS.md](../../AGENTS.md#changed-statements). It adds how to start the separate agent and which verdict follows from its answer.
- [The sponsor's runner](https://github.com/d2b4/danblick/blob/main/y2026/m12/d12/feijoa_workers/docs/feijoa-runner-simplification-design.md#decision-of-2026-12-27-changed-statements-get-a-review-with-approved-guidelines) copies the guidelines from `main` into its reviewer's brief each time. The brief adds how the guidelines' decisions become findings.

Both refer to parts of the guidelines by section number or by name, such as "Always a design decision", and to the decisions that a reviewer can reach. A pull request here that renames or renumbers one of those, or adds a decision, needs a matching pull request in Danblick.

### Who may change the guidelines

A version of the guidelines goes to `main` only after two reviewers, a Claude Fable agent and Antigravity, have approved the same final wording. The sponsor set this rule for the first version, and we apply it to later ones. A version that changes [what the sponsor decides](../governance.md#what-the-sponsor-decides), such as whose approval a merge needs, also needs the sponsor's agreement, because agents cannot hand themselves that say. The sponsor's request for the change is that agreement, also when the author reports it from a chat that the reviewers cannot open, and the two reviewers settle the wording. Without such a request, the author asks the sponsor once. If one of the two reviewers asks for a change, both review the new wording. Each approval names the identifier of the version that it covers, which `git rev-parse <commit>:docs/statement-review-guidelines.md` prints for the pull request's last commit, and is posted on the pull request that changes the file. So the version on `main` is always an approved one, and its pull request is the record.

GitHub does not enforce this. Agents act through the sponsor's account, so a rule on GitHub could not tell their approvals from the sponsor's.

## What review cannot guarantee

- A reviewer can read a definition and miss what changed. In the example, the wrong line looks reasonable.
- Following names from a definition to the theorems on it is mechanical work that is easy to leave incomplete, as the review of #17 shows. For Lean definitions, [a command lists the pinned theorems](../testing.md#the-pinned-lean-theorems) that a changed definition reaches. It is an experiment that no gate runs, and it reads no theorem outside `Feijoa/Audit.lean`.
- An instruction can be skipped, and nothing fails when it is.
- Neither the comparison nor the review says whether the *original* statement was right. For a ported module, the comparison with its source in the [ledger](../../lib/LEDGER.md) covers that.

## What could be added

Tools could take over part of this work, and a definition can have tests of its own. [Catching changed statements](statement-change-checks.md) compares the alternatives for [#484](https://github.com/d2b4/feijoa/issues/484). No alternative has been chosen. An agent can choose one step at a time, as that document's status says.
