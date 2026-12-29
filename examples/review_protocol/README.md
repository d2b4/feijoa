# The review protocol, as a program with proofs

Pull requests here and in Danblick land under a protocol: two reviewers must both approve the latest commit, and authors follow Danblick's [merge instructions](https://github.com/d2b4/danblick/blob/main/y2026/m12/d27/feijoa_foundations/review/merge-instructions.md). This example models that protocol and proves what it guarantees. It also replays runs in which the rules as they stood on 2026-12-28 go wrong. [Danblick pull request 88](https://github.com/d2b4/danblick/pull/88) has since repaired them, as proposed here. Nothing here is extracted, and no tool uses the model.

## What it shows

The rules as written on 2026-12-28 had two problems ([Failures.fj](Failures.fj)):

1. **They could deadlock.** Take three pull requests that all conflict, of which 2 depends on 1. Number 0 lands. The author of 2 brings in `main` first, so the author of 1 must let 2 land first. But 2 may not land before 1 (`deadlock_2026_12_28`).
2. **They could cost a quadratic number of reviews.** Take ten pull requests, where each of the first five conflicts with each of the last five. Land the first five one at a time, and each landing sends the last five back for two reviews each. That makes 70 reviews (`reviews_of_ten`). The merge instructions count 38 for ten, where all ten conflict.

Two changes repair them, and the merge instructions have both since 2026-12-29:

- **Bring in `main` only after everything that the pull request depends on has landed.** This alone removes the deadlock.
- **A pull request that has brought in `main` has its turn.** Until the turn ends, those that conflict with it neither bring in `main` nor land. The turn ends when the pull request lands, when a reviewer refuses it, when its author pushes an optional update, or when another landing makes it conflict again. If two have their turn at once, the lower number lands first.

With both, [Protocol.fj](Protocol.fj) proves:

| Theorem | Statement |
| --- | --- |
| `nothing_lands_unread` | Whatever has landed has both approvals on its latest commit. |
| `all_land` | If the reviewers and all authors keep working, there is a time from which on everything has landed. |
| `some_land` | If some authors stop, for example in the middle of their turn, the pull requests of the others still land, unless they depend on one of those authors. |
| `linear_reviews` | `N` pull requests cost at most `4 * (N + R) - 2` reviews, where `R` counts the refusals and the optional updates. For ten without refusals that is 38, and `ten_with_turns` reaches it. |
| `quadratic_reviews` | If two authors can take a turn at the same moment without seeing each other, the bound is `2 * (N + R) + N * (N - 1)`, which is 110 for ten. |

`no_deadlock` in [Progress.fj](Progress.fj) says that at any time, unless those pull requests have all landed, a reviewer or one of the authors that keep working can act. It and `everything_lands` need only the first repair, and `reviews_quadratic` in [Reviews.fj](Reviews.fj) holds for every version of the rules.

## What the theorems assume

- **Each reviewer, and each author who counts as working, keeps working.** Whoever can do something eventually does something, or can no longer do it (*weak fairness*). `reviewer_stops` shows that one reviewer who stops blocks everything. This has happened: on [pull request 535](https://github.com/d2b4/feijoa/pull/535#pullrequestreview-6533832085) one reviewer answered a new commit after 20 hours. So a run that looks for waiting pull requests at fixed times serves the assumption better than an event that can be lost.
- **Dependencies do not go round in a circle.** The theorems ask for a rank for each pull request, higher than the ranks of those it depends on. Without a circle there always is one, such as the length of the longest chain of dependencies. An older pull request may depend on a newer one. `circle_never_lands` shows two pull requests that wait for each other forever.
- **Each pull request has finitely many refusals and optional updates.** The model fixes the number beforehand and does not say what ends a disagreement. `disagreement` shows a run with a review for each refusal, so `R` cannot be left out of the bound.
- **The pull requests, their conflicts and their dependencies are fixed at the start.** The bound counts the pull requests of one batch. `linear_reviews` also asks that there is at least one, and that if one conflicts with another, the other conflicts with it.
- **Authors know that they must add the label `review requested`,** and merge by the reviews and not by the approval labels. `without_the_label` and `merged_by_a_stale_label` show what goes wrong otherwise.

## The model

[Model.fj](Model.fj) has a state for each pull request, the events, and for each event when the rules allow it. Where the text leaves room, the model reads it like this:

- **Approvals that carry over.** An author who brings in `main` may keep the approvals or lose them. The model does not say which, so the theorems hold for every answer of the script that decides it.
- **Landing.** Each landing may put any of the open pull requests that conflict with it in conflict with `main`, and no others.
- **Asking for reviews.** Adding the label `review requested` is an event of its own, at the start and after an optional update, which takes the label off. After a refusal the label stays on, as the merge instructions say since [Danblick pull request 80](https://github.com/d2b4/danblick/pull/80), so the reviewers can look again as soon as the author has pushed a fix or answered. `without_the_label` is about an author who never adds the label.
- **Answering a refusal.** The model lets the author respond as soon as one reviewer has refused. Since [Danblick pull request 82](https://github.com/d2b4/danblick/pull/82) the instructions have the author first wait for the other review, for up to 60 minutes. That only delays an event, and the theorems do not depend on when the author responds.
- **Letting another land first.** The instructions of 2026-12-28 said this of a pull request that "is waiting for a review of its own conflict". The model takes it to last until that pull request lands. Read to the letter, the wait ends with the approval. Then the deadlock turns into a second merge of `main`, which those instructions also forbade.
- **An absent author.** Any working author may merge an approved pull request, as step 4 of the instructions allows. That is why nobody waits for an author who stops during their turn.

It leaves out time, the text of the reviews, failing checks, closed pull requests, and how a reviewer claims a pull request before reviewing it.

## How the proofs work

- **Bounds.** [Weights.fj](Weights.fj) gives each pull request a weight, the reviews that it may still cost. An event that posts a review lowers the weight by at least one, and [Bounds.fj](Bounds.fj) adds the weights up.
- **Progress.** Another weight falls with every event. So a fair run ends in a state where nobody who keeps working can act, and by `never_stuck` everything has then landed. The argument for any such system is `fair_run_reaches` in [`Temporal.Fairness`](../../lib/Temporal/Fairness.fj).
- **Finite cases.** [Tests.fj](Tests.fj) turns a claim about all combinations of the fields into a Boolean, which Feijoa evaluates. [Replay.fj](Replay.fj) does the same for a run given as a list of events.

Check it from the root of the repository, which takes a few seconds:

```sh
for f in Protocol Failures; do .bazel/bin/bin/feijoa check --root lib examples/review_protocol/$f.fj; done
```

## Why it is done this way

**Proofs and not a model checker.** A checker such as TLC for TLA+ tries every run for a few pull requests, and would find the deadlock sooner. It would not give the bounds for every `N`. The proofs also try Feijoa on reasoning about a system, which `lib/` had not done.

**Temporal logic as types over time.** `leads_to` and fairness are ordinary definitions about functions from `Nat`, not a logic of their own with a syntax. That is enough for "eventually", which is all that this example needs. A proof with many nested temporal operators might justify more.

**Sources.** The rules for *leads to* are UNITY's, from [Ruíz Barradas and Bert](../../docs/bibliography.md#ruíz-barradas-and-bert-2005), and weak fairness is from [van Glabbeek and Höfner](../../docs/bibliography.md#van-glabbeek-and-höfner-2019). On 2026-12-28 we searched the web for formal models of merge queues and of code review. The results named two merge queues modelled in TLA+: Mergify's ["How We Formally Verified Our Merge Queue with TLA+ (and Found Bugs That Tests Missed)"](https://mergify.com/blog/how-we-formally-verified-our-merge-queue-with-tla-plus) and Aviator's ["Modeling a merge queue with TLA+"](https://www.aviator.co/blog/merge-queue-tla/). We could not open either page, so we know them only from the search summaries. We found no model of reviews that expire.

**What would change it.** A new version of the merge instructions needs a new look at the rules here, and nothing checks that the two agree. They were last compared on 2026-12-29, with the version of Danblick pull request 82, which landed after 88.
