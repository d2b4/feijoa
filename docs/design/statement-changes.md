# Reviewing Changed Statements

**Status:** the review instructions are in force from the pull request that adds this note. The [automatic report](#a-better-check-a-report-on-each-pull-request) is a proposal, which the owner has not decided on.

A reader of Feijoa trusts a theorem by reading its statement and the definitions it uses, and does not read its proof ([specification](specification.md#goals)). So a change to a statement needs a review that a change to a proof does not. The checker cannot do this review: it says that a proof establishes the statement, never that the statement is still the one people wanted.

[AGENTS.md](../../AGENTS.md#changed-statements) says what the author and the reviewer of a pull request do. This note says what counts as a changed statement, why review has to cover it, and what would do part of the work better.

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

The meaning of a theorem can change in five ways:

| What changed | Where it shows |
| --- | --- |
| Its own text | In the diff, at the theorem |
| A definition that it rests on | In the diff, at the definition, which may be in another module |
| What the elaborator fills in, such as an implicit argument | Only in the core, the explicit form that the kernel checks and `feijoa check --emit-v1` prints. A change to the elaborator can do this with no `.fj` file in the diff |
| Its kind or its assumptions: a `theorem` becomes an `axiom`, or its proof now uses one | In the report of `feijoa check`. The library gate rejects any assumption |
| The rules or the built-in types | In [`Feijoa/Rules/`](../../Feijoa/Rules) and the [rule sheet](rule-sheet.md). This changes every statement, and is one of the [changes the owner discusses first](../organization.md#how-preferences-and-decisions-evolve) |

Removing or renaming a theorem also takes a claim away, so it goes on the same list.

**The same holds for the theorems about Feijoa itself.** [`Feijoa/Audit.lean`](../../Feijoa/Audit.lean) repeats the statement of each headline theorem, and fails to compile when a statement stops matching. It does not repeat the definitions. If somebody weakens `V2ModsMatch`, the relation that says when core matches its source, then every theorem that mentions it says less, and `Audit.lean` can still compile. The negative tests may catch that, if one of them covers the case that was lost.

## How often it matters

Measured on `3ade32c`, and on the three commits on `main` that rewrote existing lines of the library ([method and output](../research-log/2026-12-27-statement-changes.md)):

- **Most theorems rest on definitions elsewhere.** The library has 926 theorems and 875 definitions. Half of the theorems rest on 18 definitions or more, and the most is 295. `isProp` alone is under 656 theorems.
- **It has already happened.** [#17](https://github.com/d2b4/feijoa/pull/17) redefined `concat`, the composition of paths. Its review compared the printed statements and recorded in the [ledger](../../lib/LEDGER.md) the two that had changed. Five more theorems kept their statements word for word and rest on the new `concat`, and nothing recorded them. The other two commits changed `nat_pow`, under 5 unchanged theorems, and `sub`, under 11. All three were meant to preserve the meaning.

## Why the review works this way

- **The author lists the changes, because the author knows the intent.** Whether `sub` was meant to change is not in the diff.
- **The reviewer makes a second list before reading the author's.** A reviewer who starts from the author's list checks what is on it, not what is missing.
- **The list groups theorems under the definition that changed.** One judgment about `concat` then answers for every theorem on it, and nobody reads 656 theorems after an edit to `isProp`.
- **"Same meaning" needs evidence.** The best evidence is a proof: keep the old definition under a temporary name, prove that the two are equal or equivalent, and put the proof in the pull request's description or in the library. Without one, say that it is a judgment.
- **Somebody has to run the comparison** when a `.fj` file or the front end changes, because reading the diff is not enough: the third row of the table shows nowhere else, and in [a study of Mathlib](#related-work) following names in the source text missed 47 of 118 changed theorems. A reviewer without a build can rely on the author's output, but must say so.

## What review cannot guarantee

- A reviewer can read a definition and miss what changed. In the example, the wrong line looks reasonable.
- Following names from a definition to the theorems on it is mechanical work that is easy to leave incomplete, as the review of #17 shows. For Lean definitions there is no command for it yet.
- An instruction can be skipped, and nothing fails when it is.
- Neither the comparison nor the review says whether the *original* statement was right. For a ported module, the comparison with its source in the [ledger](../../lib/LEDGER.md) covers that.

## A better check: a report on each pull request

**Proposal.** GitHub computes the list for every pull request, from the two versions themselves, and shows it on the pull request. It gives each changed definition with its old and new text and the theorems that rest on it, then each theorem whose own statement changed, then what was removed. It is a report and not a gate: whether a change is right is a judgment, and a gate that a command can satisfy teaches people to run the command.

This takes the mechanical part away from the author and the reviewer, and leaves them the judgment. It does not make the judgment better.

| Option | Finds a changed definition | Cost |
| --- | --- | --- |
| **Files in the repository that restate each theorem** (`lib/statements/`, which [#480](https://github.com/d2b4/feijoa/issues/480) removes) | No, as the example shows | About 700 KB of generated text. The command that repairs a failure also accepts the change |
| **A record of what was reviewed**, as in [ProofPatch](#related-work): a digest of each statement and everything it rests on, which goes out of date when one of them changes | Yes, and it remembers who accepted what | A record for each of 926 theorems, and a rule for who may renew them. Few should go out of date at a time, but a change to `isProp` would reach 656 |
| **A report computed from the two versions** (proposed) | Yes | Nothing is stored. It needs the core of both versions |

**How to build it, in two steps:**

1. **The library and the examples.** [`compare_core.py`](../experiments/statement-changes/compare_core.py) does the comparison today by reading printed core as text, in under a second. Printing the core takes about a minute for each version. The planned [checked interface files](object-files.md) hold exactly what the report needs: the statement of each declaration and the body of each `def`, already resolved, with its axioms. Bazel keeps them for `main`, so the report would compare two sets of files. It should wait for those files.
2. **The Lean theorems.** The same walk over Lean's compiled modules, starting from the theorems in `Audit.lean`. A [trial](../experiments/statement-changes/CountDefinitions.lean) finds the definitions under all 420 of them in 13 seconds. Lean has a tool with the same idea, [`lake comparator`](../bibliography.md#lean-comparator): it accepts a proof only if every declaration that the statement rests on is the same in two versions. It stops at the first difference, so it can say that something changed but cannot make the list.

**Leave out changes that the kernel can see through.** If the old and the new definition are equal by computation, the report should say so and not ask for a review. A pure rewrite then costs the reviewer nothing.

**Why not records first.** They need the same comparison, so the report is a step towards them. They add a history of who accepted each statement, and a way to pin the few definitions that matter most.

**What would change this proposal.** If the lists turn out long and nearly always harmless, people will stop reading them, and the report should then show less. If a harmful change is merged although the report showed it, records and pinned definitions become worth their cost.

## Related work

- **Lean's comparator** also takes the view that a statement is only the same if everything it rests on is the same. It guards against a dishonest proof. Feijoa's concern is an honest mistake ([ADR-23](../decisions.md#adr-23-local-files-are-trusted-security-is-a-non-goal)), so a report is enough here.
- **ProofPatch** ([Che et al.](../bibliography.md#che-et-al-2026)) is a review tool for Lean, and the second option in the table. It stores each reviewer's decision with a fingerprint of the statement and of everything the statement rests on, and it can pin a declaration so that no patch may change it. What a statement rests on means nearly the same there as here. Two of its measurements, on 229 pairs of revisions of Mathlib, bear on this design. Following names in the *source text* missed 47 of the 118 theorems whose meaning had changed, so the comparison has to use core. And only those 118 of 12,898 theorems needed another look, once changes that the kernel can see through were left out.
