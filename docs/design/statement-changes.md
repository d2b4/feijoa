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
| What the elaborator fills in, such as an implicit argument | Only in the core, the explicit form that the kernel checks and `feijoa check --emit-v1` prints. A change to the elaborator can do this with no `.fj` file in the diff |
| Its kind or its assumptions: a `theorem` becomes an `axiom`, or its proof now uses one | In the report of `feijoa check`. The library gate rejects any assumption |
| The rules or the built-in types | In [`Judgments.lean`](../../Feijoa/Rules/Judgments.lean), [`Cof.lean`](../../Feijoa/Rules/Cof.lean) and [`Term.lean`](../../Feijoa/Syntax/Term.lean), and the [rule sheet](rule-sheet.md). This changes every statement, and is one of the [changes the owner discusses first](../organization.md#how-preferences-and-decisions-evolve) |

Removing or renaming a theorem also takes a claim away, so it goes on the same list.

**The same holds for the theorems about Feijoa itself.** [`Feijoa/Audit.lean`](../../Feijoa/Audit.lean) repeats the statement of each headline theorem, and fails to compile when a statement stops matching. It does not repeat the definitions. If somebody weakens `V2ModsMatch`, the relation that says when core matches its source, then every theorem that mentions it says less, and `Audit.lean` can still compile. The negative tests may catch that, if one of them covers the case that was lost.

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

For a theorem in `Feijoa/Audit.lean`, or a definition under one, [section 4 of the guidelines](../statement-review-guidelines.md#theorems-about-feijoa-itself) asks three questions, and a separate agent, with no other task, answers them. Is anything lost? Is the loss already settled by the [specification](specification.md) or a recorded decision? If not, does the weakening pass a test? The agent decides in each case. The owner decides only a change to the rules or the built-in types, a further axiom, and an answer to an open question of the specification.

**What it replaces.** The first version sent every such change to the owner, because of where the statement is listed. On [#490](https://github.com/d2b4/feijoa/pull/490) that asked the owner about two theorems. The owner asked for an audit by a separate agent instead, and later let the pull request go ahead (2026-12-27, as agents report it there and on [#458](https://github.com/d2b4/feijoa/pull/458)). The rule did not point to the two places where the same change gave something up: a promise about interface files that became weaker, and a departure from a decision recorded in the [design for object files](object-files.md).

**Each line of the test has a source.** A weakening should rarely be accepted, because it takes away something that somebody could rely on. Rules for exemptions in nuclear and aviation safety, a method from requirements engineering, Rust's rule for breaking changes and the reviewing agent of a verification project all ask for the same three things before they allow one: a ground, a gain or a necessity, and a way to carry the harm. Between them they give the six lines of question 3.

| Line of question 3 | Where it comes from |
| --- | --- |
| Ground | A nuclear plant is exempted from a rule whose application "would not serve the underlying purpose of the rule" ([10 CFR 50.12](../bibliography.md#10-cfr-5012)). The agent that reviews changes to the specification in a proof of Signal's library asks for "a Lean disproof, failing execution or code-level argument", and rejects a change that "would mask a defect" ([Chaudhuri et al. 2026](../bibliography.md#chaudhuri-et-al-2026)). |
| Alternatives | Obstacle analysis lists a different design and a new goal that avoids the failure before "weakening the obstructed requirement" ([Letier and van Lamsweerde 2025](../bibliography.md#letier-and-van-lamsweerde-2025)). The Signal reviewer asks that "no stronger invariant or alternative decomposition suffices". |
| Smallest | The Signal reviewer asks for "minimality (typically a few lines in one definition)". |
| Gain, for a choice only | An exemption may rest on a "benefit to the public health and safety that compensates for any decrease in safety" (10 CFR 50.12). Rust lets a release break programs on the single ground that it closes a hole in soundness, and says that other breaking changes "should be rare" ([Rust RFC 1122](../bibliography.md#rust-rfc-1122)). So a gain is asked for only where something is traded. |
| Remedy | An aircraft that misses a provision is certified only if it is "compensated for by factors that provide an equivalent level of safety" ([14 CFR 21.21](../bibliography.md#14-cfr-2121)). Obstacle analysis finds the goals that the failure affects, decides which are critical, and adds goals that keep those. Rust measures which programs break and gives them an error that says how to fix it. So the remedy is part of the change, and it is not enough that one is possible. |
| Still a statement | The Signal reviewer checks that "non-vacuity witnesses remain valid". In an earlier project an agent had "bypassed a conjecture by redefining a hypothesis predicate to False". |
| Question 1, nothing lost | A replacement keeps every property that was provable of the original if it asks for no more and gives no less ([Liskov and Wing 1994](../bibliography.md#liskov-and-wing-1994)). |

**An agent applies the test, because the decision rests on reasons and not on anybody's taste.**

- *Who decides in the sources.* None lets the party that proposes a weakening decide it, and none asks for anybody's taste. Each gives the decision to a party that did not propose the change and that applies written criteria. In the Signal project, amendments "are approved based on the user-set policy or explicit user judgment", and the reviewing agent "never sees prover transcripts".
- *What makes somebody's word count.* An authority is justified where those who follow it comply better with the reasons that already apply to them than they would by judging for themselves, and its directives should rest on those reasons (Raz, as the [Stanford Encyclopedia](../bibliography.md#christiano-and-sciaraffa-2025) quotes him). So an owner's word counts where the owner knows something that the documents do not say, and not merely because it is the owner's.
- *When a ranking is needed at all.* When the arguments in a dispute are sorted by the values they serve, some conclusions hold "irrespective of how the values are ranked" ([Bench-Capon 2002](../bibliography.md#bench-capon-2002)). Only the others need a ranking. So the test asks where the documents rank the gain above the loss, and refuses when they do not.

**What the owner has not confirmed.** The owner's approval of this section should cover three points, because none of them is the owner's word yet:

1. *The owner's own test.* On 2026-12-27 the owner described what the owner would want to see before allowing a weakening: that the previous version was too restrictive, that something of value is gained, and that the harms can be remedied. These are the lines Ground, Gain and Remedy. The wording here is a paraphrase.
2. *That an agent applies the test in place of asking the owner.* The owner said the same day that a preference can often be broken down into reasons, that very few kinds of trade-off need the owner's approval, and that the owner's preferences are not necessarily better than those from other sources (also a paraphrase). The step from there to this rule is ours.
3. *That an agent may accept a real loss in a promise.* This goes beyond the sources. The Signal reviewer may accept only an amendment that leaves the guarantee as strong as it was, and people read the accepted ones afterwards. The exemption rules give the decision to a regulator. Here the agent accepts such a loss when it passes the test and marks the entry `promise weakened`. The owner reads it in the message about the merge and can have it reverted. If the owner should be asked first, one sentence changes: an entry marked `promise weakened` waits for the owner.

**Why it is built this way:**

- **A fact needs evidence, and a choice needs reasons.** Whether the old statement follows from the new one is a fact, and a proof settles it, so the guidelines ask for one. If it does, everyone who relied on the theorem still can, whatever they use it for, unless the theorem's text hides a loss. The guidelines list the ways it can. Whether a weaker promise will do is a choice. The test turns it into claims that evidence can support, and nobody's preference counts as evidence.
- **What stays with the owner has a reason too.** A wrong rule or an unsafe axiom passes every check, so the checks cannot answer for it, and the owner is the one who vouches for the result. The Signal project keeps one approval by a person for the same case: "Amendments touching trusted assumptions require explicit human sign-off." An open question of the specification has no requirement to test a change against, and the specification says to leave such a part as it is until the owner answers.
- **A change is judged by its effect.** The rule by which nuclear plants change their facilities without asking first ([10 CFR 50.59](../bibliography.md#nrc-1999)) does this too: it lists the effects that need approval, and the plant writes down its reason. That rule lets minimal losses through. Ours lets a loss through only when it passes the test.
- **Questions use up attention.** Somebody who is asked about too much ends by approving what is proposed ([Aghion and Tirole 1997](../bibliography.md#aghion-and-tirole-1997)).
- **The owner can still reverse it.** The same paper describes an agent who needs no approval first, while the principal "may engage in an ex post evaluation and stop operations". That works only while the step can be undone. A merged change can be reverted while little rests on it, so the owner hears at each merge [what was decided](../../AGENTS.md#changed-statements).

**The test on #490.** That pull request made `checkFilesFromCore_agrees` promise the report of a plain check only for core files that are up to date. Question 2 already settles it, because the specification never spoke for other files. Run through the test all the same, it passes four lines and leaves two open:

- *Ground: passes.* The old statement promised the same report for any file that holds the right core, out of date or not. The check now refuses a file that is out of date, so the old statement is false of it. The program is right to refuse: before, `feijoa check --core` accepted a source whose proof was wrong, if it was given the core file from before the proof was changed.
- *Alternatives: not examined.* Nobody asked whether a check that elaborates an old file again would keep the old statement.
- *Smallest: passes.* The new hypothesis follows from the theorem's own conclusion. This and the failure of the old statement are proved in a file that Lean accepts.
- *Gain: does not apply.* The old statement is false of a correct program.
- *Remedy: partly shown.* `checkFilesFromCore_sound` gained a clause that every accepted file is up to date, a user with an old file is told `STALE_CORE_FILE` and elaborates again, and the specification and the design state the new promise. No committed test covers a file that is out of date through an import that is not direct.
- *Still a statement: passes.* Tests in `FeijoaTests/V2/ObjectFile.lean` meet every hypothesis and fail the new one.

On this test the answer to #490 would have been to ask for changes. The pull request has merged, so the two open lines are follow-up work against `main`: a test for an import that is not direct, and a recorded reason why no design keeps the old statement.

**What to expect.** Up to `6866a69`, 22 commits changed or removed a statement in `Audit.lean`, counted by a script that compares the listed statements before and after each commit. This version sends the owner the four of them that changed the rules, and the first version would have sent all 22. In a fifth, `39bb2da`, an agent would now put a dropped sentence of the quality goals to the test. Since the commit that first defined the logic's rules, nine more have added rules without changing a listed statement, and both versions send those to the owner. Another 25 changed the matching relation or a definition that belongs to it, and nobody has sorted those.

**What it rests on.** The rule is only as good as the promises, and the owner has not yet confirmed all of the [specification](specification.md). The first two questions were tried on past and invented changes by a few agents, not by the owner, and two of them disagreed on part of one commit. Nobody has tried the test for a weakening on a past change, apart from the example above, and that example was run by the session that wrote the test. Of the sources, we read the two regulations in full and the named passages of the others. We read Raz only as others quote him, and could not reach Lakatos's *Proofs and Refutations* or Keeney's *Value-Focused Thinking*, which bear on the same questions. In an earlier trial, agents who agreed with each other were often wrong together, so the test asks for evidence and not for agreement. The [full account](https://github.com/d2b4/danblick/blob/main/y2026/m12/d27/feijoa_foundations/delegation/who-should-decide.md) has the sources, the trials and the arguments against.

**What would change it:** the owner reverses something that an agent decided, says that the reading above is wrong, or says that the questions were not worth asking.

## An agent's review counts only with approved guidelines

The owner decided on 2026-12-27 that an agent's review can be enough for a changed statement, if the agent was given an approved set of guidelines to consider. Without them, two agents asked for "a review" look at different things, and an approval does not say what was checked.

**One text.** The guidelines are one file, [`docs/statement-review-guidelines.md`](../statement-review-guidelines.md). Whoever starts a reviewer puts that text in its instructions, or has it run `git show origin/main:docs/statement-review-guidelines.md`. A summary does not count. The text comes from `main`, because a pull request could change the copy on its own branch.

**How we know which version the reviewer had.** Git gives each version of a file an identifier that changes with any edit, and `git rev-parse origin/main:docs/statement-review-guidelines.md` prints it. The reviewer compares the text it was given with the one on `main`, and names the identifier in the review. Whoever merges compares that with `main` again. If they differ, or if none is named, the approval does not count. It does not count either if the review names an earlier commit than the pull request's last one, because a later commit can change a statement.

This catches a reviewer that names an old version. It does not prove that the reviewer compared the texts, or that it followed them, so the guidelines also ask for a judgment and an argument on each entry, which the person or agent that merges can read. A program that starts reviewers, such as the owner's runner, can give a stronger answer, because it can insert the text itself and record the identifier.

### Who may change the guidelines

A version of the guidelines goes to `main` only after two reviewers, a Claude Fable agent and Antigravity, have approved the same final wording. The owner set this rule for the first version, and we apply it to later ones unless the owner says otherwise. A version that sends fewer changes to the owner, or changes who decides, also needs the owner's approval, because agents cannot hand themselves the owner's decisions. If one of the two reviewers asks for a change, both review the new wording. Each approval names the identifier of the version that it covers, which `git rev-parse <commit>:docs/statement-review-guidelines.md` prints for the pull request's last commit, and is posted on the pull request that changes the file. So the version on `main` is always an approved one, and its pull request is the record.

GitHub does not enforce this. Agents act through the owner's account, so a rule on GitHub could not tell their approvals from the owner's.

## What review cannot guarantee

- A reviewer can read a definition and miss what changed. In the example, the wrong line looks reasonable.
- Following names from a definition to the theorems on it is mechanical work that is easy to leave incomplete, as the review of #17 shows. For Lean definitions there is no command for it yet.
- An instruction can be skipped, and nothing fails when it is.
- Neither the comparison nor the review says whether the *original* statement was right. For a ported module, the comparison with its source in the [ledger](../../lib/LEDGER.md) covers that.

## What could be added

Tools could take over part of this work, and a definition can have tests of its own. [Catching changed statements](statement-change-checks.md) compares the alternatives for [#484](https://github.com/d2b4/feijoa/issues/484). The owner has not chosen one.
