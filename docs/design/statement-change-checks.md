# Catching Changed Statements: the Alternatives

**Status:** first draft, 2026-12-27, for [#484](https://github.com/d2b4/feijoa/issues/484). Nothing here is decided, and the only thing built is [an experiment](#a-list-for-the-lean-theorems) that no gate runs. No rule reserves the choice for the sponsor, so an agent can make it one step at a time under Danblick's [Settling a question without Dan](https://github.com/d2b4/danblick/blob/main/y2026/m12/d27/feijoa_foundations/settling-a-question.md), beginning with the first measurement under [What we do not know yet](#what-we-do-not-know-yet). This document then records the choice and its reasons. Alternative 5 stays with the sponsor, because it would make the sponsor approve changes.

**The question.** A theorem can come to say something weaker while its own text stays the same, because a definition that it rests on changed. [Reviewing changed statements](statement-changes.md) gives an example that every check passes, says what "rests on" means, and explains the review rules in [AGENTS.md](../../AGENTS.md#changed-statements) and the [guidelines for reviewers](../statement-review-guidelines.md). This document asks what to add to those rules, if anything.

## Where the evaluation stands

- **A report on each pull request looks like the best first step.** It does the mechanical part of the review, and the stricter alternatives need the same comparison.
- **Theorems that test a definition are worth writing for a few definitions, not for all.** They are the only alternative that also finds a definition that was wrong from the start, and they need no new tool. But the library's own proofs already [notice nearly every small mistake](#the-proofs-notice-nearly-every-small-mistake) in a definition.
- **For the Lean theorems, a script now makes the list** that reviewers made by hand ([below](#a-list-for-the-lean-theorems)). It is not a gate, and nothing is decided about making it one.
- **The first view rests on few cases:** three merged changes and one that we made up. [What we do not know](#what-we-do-not-know-yet) lists the measurements that could overturn it.

## What a good answer does

1. **It finds the change**, also when only a definition changed, and when only the elaborator's choice changed.
2. **It cannot be skipped unnoticed.**
3. **It asks for attention only when the meaning may have changed.** People stop reading a list that is nearly always harmless.
4. **It leaves the judgment with a reviewer.** A step that a command can satisfy gets satisfied by the command. The sponsor removed the files in `lib/statements/` for this reason ([#480](https://github.com/d2b4/feijoa/issues/480)).
5. **It covers the theorems about Feijoa itself**, in Lean, as well as the library.
6. **It costs little** to build and to live with.

## The alternatives

| Alternative | Finds a changed definition | Can be skipped | Finds one that was always wrong | Continuing work |
| --- | --- | --- | --- | --- |
| **1. Review rules alone** | If the reviewer runs the command | Yes | Only by reading | The author and the reviewer run and read a comparison |
| **2. A report** | Yes | The report appears by itself, but reading it can be skipped | No | Reading the report |
| **3. A check that each change is named** | Yes | No, but it can be answered without thought | No | Naming each change |
| **4. A record of each accepted statement** | Yes | No | When the record is first made | Renewing records |
| **5. Pinned statements and definitions** | For the pinned ones | No | When they are chosen | Choosing them, and unpinning for each intended change |
| **6. Theorems that test a definition** | If a test covers the difference | No | Yes, where there is a test | Writing the tests |

### 1. Review rules alone

This is what [#483](https://github.com/d2b4/feijoa/pull/483) sets up: the author lists the changes, the reviewer makes a second list, and [a command](../testing.md#7-compare-statements-with-an-earlier-version) compares two versions of the library. It takes about a minute, plus the time to build `feijoa`. Since 2026-12-30 a second command lists the pinned Lean theorems that a change reaches ([below](#a-list-for-the-lean-theorems)). This is enough if such changes stay rare and reviewers follow the rules.

### 2. A report on each pull request

A workflow on GitHub runs the comparison and shows each changed definition with its old and new text and the theorems that rest on it, each changed statement, and what was removed. It blocks nothing and stores nothing.

For the library, [`compare_core.py`](../experiments/statement-changes/compare_core.py) already makes such a list from printed core. The planned [checked interface files](object-files.md) would be a better source. They hold the statement of each declaration and the body of each `def`, with names already resolved, and Bazel would keep them for `main`. They leave out the bodies of `opaque` definitions, which only the core files hold, so the report would read those too. The library has no `opaque` definition today. The Lean theorems need a second program that walks Lean's compiled modules.

### 3. A check that each change is named

This is the report, made binding: it fails until the pull request's description names every changed definition and statement and says "same", "stronger", "weaker" or "different". Unlike `lib/statements/`, no command writes the answer. An agent can still write "same" everywhere, so a reviewer has to judge the answers. What the check adds to the report is that a change cannot go unmentioned.

### 4. A record of each accepted statement

[ProofPatch](../bibliography.md#che-et-al-2026), a review tool for Lean, works this way. It stores each decision with a fingerprint of the statement and of everything the statement rests on, and asks for a new decision when one of them changes. This is the only alternative that remembers who accepted what, so a statement that nobody has looked at stays visible.

The library had 926 theorems and 875 definitions at `3ade32c`, and the [ledger](../../lib/LEDGER.md) records reviews by module, so the first round would be large. After that, few records may need renewal: in the ProofPatch study, 118 of 12,898 over 229 pairs of revisions. A change to `isProp` would still reach 656 theorems here. Agents would do most of the renewing, which the sponsor allows for a reviewer that has the approved guidelines.

### 5. Pinned statements and definitions

The repository lists the few theorems and definitions that matter most, and a change to one of them, or to anything it rests on, needs the sponsor's approval. ProofPatch offers this as well. Lean's own [comparator](../bibliography.md#lean-comparator) makes the same comparison between two versions, and stops at the first difference.

It costs little for the library, where the list could hold the definitions of `isProp`, `isEquiv` and the number types, and the headline results. For the Lean theorems, `Feijoa/Audit.lean` already pins the statements but not what they rest on. Pinning all of that would block ordinary work ([below](#the-lean-theorems-need-a-choice)).

### 6. Theorems that test a definition

A test of a definition is a theorem that holds for the right definition and fails for a likely wrong one. For `IsSurjection`:

```text
-- A surjection need not be injective: both booleans go to the one point.
def to_point (b : Bool) : Unit := tt

theorem to_point_surjective : IsSurjection.{0, 0} to_point :=
  fun (p : Unit) => (inTrunc (true, <i> p), isPropTrunc.{0} (inTrunc (true, <i> p)))
```

The library passes this today. With the weakened definition from the example, the kernel rejects it. Such a theorem runs with the library, needs no new tool, and tells a reader what the definition is meant to include. It is the library's version of the [negative tests](../testing.md#5-test-design-lessons-from-the-2026-11-26-review) that Feijoa keeps for its own code. It catches only the mistakes that somebody thought of, and it says nothing about a theorem whose own statement is edited.

## What we tried

[The research log](../research-log/2026-12-27-statement-changes.md) has the method and how to repeat it.

**The kernel can remove some harmless changes from the list.** We put the old and the new version of four definitions side by side:

| Change | Equal by computation | Equal by a proof |
| --- | --- | --- |
| `nat_pow`, which wrote `succ zero` for `1` (#13) | Yes | |
| `sub`, whose second argument moved (#51) | Yes | |
| `concat`, defined by two inductions instead of one (#17) | No | Yes, in 8 lines |
| `IsSurjection`, the weakened version | No | No, because it is false |

If the report left out definitions that are equal by computation, the first two changes would ask for nothing, and `concat` would ask for the short proof that a careful author can give anyway. ProofPatch does the same.

**Reading source text is not enough.** In the ProofPatch study, following names in the source missed 47 of the 118 theorems whose meaning had changed. So alternatives 2 to 5 should compare core, or Lean's compiled terms.

### The proofs notice nearly every small mistake

We made small wrong edits to 208 of the library's 875 definitions at `3ade32c`, one at a time, and checked the whole library after each. An edit drops a hypothesis or a `Trunc`, empties a field, exchanges two branches of a `match`, or swaps a name for a similar one, such as `isProp` for `isSet`, or `x` for `y`. No proof was edited.

We tried only definitions that a theorem rests on and that such an edit fits. There are two groups. A *definition of a type* says what a term means, such as `isProp` or `IsSurjection`. We tried all 115 of them. A *definition of a value* computes something, such as `add` or `cut_plus`. Of these there are 180, and we picked 93 by hand, leaving out those that are proofs.

An edit is *valid* if Feijoa accepts the edited definition by itself. A valid edit is *noticed* if Feijoa then rejects a later declaration, and *unnoticed* if it accepts the whole library.

| Definitions | Tried | With a valid edit | Valid edits | Noticed | Unnoticed |
| --- | ---: | ---: | ---: | ---: | ---: |
| Of a type | 115 | 105 | 298 | 297 | 1 |
| Of a value | 93 | 67 | 157 | 155 | 2 |

The 3 unnoticed edits only rename a bound variable. So all 452 edits that changed a definition were noticed. The first declaration that Feijoa rejected was a theorem in 351 cases and a `def` in 101, and in 88% of the cases it was in the definition's own module. A proof uses a definition in detail, so it rarely fits another one.

This says two things about the alternatives:

- **An accident is not the main risk.** A definition gets weaker unnoticed when somebody also repairs the proofs, as in any deliberate rewrite, or picks a new version that the old proofs happen to fit, as in our `IsSurjection` example. A failing proof does not say whether the definition or the proof is wrong. That is where a report and a reviewer help. A test helps there too, because changing a test's statement is easy to see.
- **Tests matter most where the library never shows that a definition holds for anything.** We looked for each definition of a type in the result types of the library's other declarations. This covers all 135 that a theorem rests on, including 20 that none of our edits fits. For 9 of them no other declaration gives an element. Seven of these are relations, names for longer statements, or part of a definition that is established. The other two are properties that theorems only assume: `IsSurjection` and `is_mere_relation`. If such a property became too strong, or impossible, the theorems about it would say less, and no proof has to show an example. One test for each would notice that. It would be a theorem that gives an example, as in alternative 6.

These numbers are for one small edit at a time, chosen by a program, and at most 4 valid ones for each definition. The `IsSurjection` example is larger than any of them.

### A list for the Lean theorems

[`pinned_statements.py`](../experiments/statement-changes/pinned_statements.py) gives each theorem in `Audit.lean` a fingerprint of its statement and of everything that the statement is built from, and compares two builds ([the trial](../research-log/2026-12-30-pinned-statements.md), [how to run it](../testing.md#the-pinned-lean-theorems)). It is alternative 1 with a command for Lean, and the comparison that alternatives 2 to 4 would need. The fingerprint is ProofPatch's, without its stored decisions. [#484](https://github.com/d2b4/feijoa/issues/484) asks that nothing be built from this page before somebody chooses among the alternatives. The script is an experiment that adds the command which alternative 1 lacked. It adds no gate and chooses none of the alternatives.

On [#552](https://github.com/d2b4/feijoa/pull/552), which changed the evaluator, it lists 66 of the 450 pins. For 42 of them the text is the same in both versions. 23 reach one of 19 relations that mean something else, and among them are six statements about the language server that the author's list, the reviewer's list and one separate agent's answer had all missed.

It does not make [the choice below](#the-lean-theorems-need-a-choice). It sorts the changed pins by whether they reach a changed relation, which is a definition whose result is a `Prop`. That is a rough stand-in for "the specification": on #552 it puts the 43 theorems that only run the changed checker in the second group, and it would put a change to the grammar there too. A reader still decides which entries matter.

### The Lean theorems need a choice

At `2fe74e0`, the 420 theorems in `Audit.lean` rest on 3,118 definitions that somebody wrote. 53 of them are in `Feijoa/Rules/`, which defines what is derivable and also holds a decision procedure, and 1,791 are in `Feijoa/Frontend/`. Many of the latter are the program that the theorem is about. When a theorem says "if `checkFiles` accepts, the file is derivable", a change to `checkFiles` is ordinary work, and the proof covers it. A change to "derivable" is the kind that a reader must hear about.

A tool cannot see the difference. Of the 202 commits on `main` from 2026-12-01 to `2fe74e0`, 52 touch `Feijoa/Frontend/`, so a list that includes the program would appear on every fourth pull request. A list limited to the rules would almost never appear: 9 commits touch `Feijoa/Rules/`, 8 of them only its decision procedure, and the ninth changed no rule. So for the Lean theorems, somebody first has to write down which definitions are the *specification*: the rules, the grammar, the relation between core and source, and perhaps a few more. The [specification](specification.md#what-may-be-trusted) already names these as things that Feijoa trusts.

## What we do not know yet

1. **How often does a change to the elaborator alter the library's core?** Every measurement above used one version of `feijoa`. If it is often, alternatives 2 to 4 need the filter by computation from the start. *To find out:* print the library's core with the program before and after each recent merge that touched `Feijoa/Frontend/`.
2. **Which Lean definitions are the specification?** *To find out:* write the list, and see how many of the 3,118 definitions it leaves.
3. **Do the rules work?** *To find out:* look at the "Changed statements" sections of the first ten pull requests that need one, and run the comparison on each.

The first needs only a script and some computer time.

## Questions

- **May an agent's judgment count** as the review of a changed statement? *Answered on 2026-12-27:* yes, if the agent is given [approved guidelines](statement-changes.md#an-agents-review-counts-only-with-approved-guidelines).
- **Is a record of who accepted each statement worth having in itself?** If so, alternative 4 is the goal and the report a step towards it. No rule reserves this for the sponsor, so an agent settles it together with the choice, after the first measurement.
