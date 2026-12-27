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

For a theorem in `Feijoa/Audit.lean`, or a definition under one, [section 4 of the guidelines](../statement-review-guidelines.md#theorems-about-feijoa-itself) asks whether anything is lost, and whether the loss is already settled. A separate agent, with no other task, decides if nothing is lost, or if the [specification](specification.md) or a decision of the owner settles it. Otherwise the owner decides.

**What it replaces.** The first version sent every such change to the owner, because of where the statement is listed. On [#490](https://github.com/d2b4/feijoa/pull/490) that asked the owner about two theorems. The owner asked for an audit by a separate agent instead, and later let the pull request go ahead (2026-12-27, as agents report it there and on [#458](https://github.com/d2b4/feijoa/pull/458)). The rule did not point to the two parts of the same change that are the owner's: a promise about interface files that became weaker, and a departure from a decision recorded in the [design for object files](object-files.md).

**Why these questions:**

- **A fact needs evidence, and a preference needs the owner.** Whether the old statement follows from the new one is a fact, and a proof settles it, so the guidelines ask for one. If it does, everyone who relied on the theorem still can, whatever they use it for, unless the theorem's text hides a loss. The guidelines list the ways it can. Whether a weaker promise will do depends on what the owner wants, and nobody else can say.
- **A change is judged by its effect.** The rule by which nuclear plants change their facilities without asking first ([10 CFR 50.59](../bibliography.md#nrc-1999)) does this too: it lists the effects that need approval, and the plant writes down its reason. That rule also lets minimal losses through. Ours does not.
- **Questions use up attention.** Somebody who is asked about too much ends by approving what is proposed ([Aghion and Tirole 1997](../bibliography.md#aghion-and-tirole-1997)).
- **The owner can still reverse it.** A merged change can be reverted while little rests on it. So the owner hears at each merge [what was decided](../../AGENTS.md#changed-statements).

**What to expect.** Up to `6866a69`, 22 commits changed or removed a statement in `Audit.lean`, counted by a script that compares the listed statements before and after each commit. This version sends the owner the four of them that changed the rules and part of a fifth, and the first version would have sent all 22. Since the commit that first defined the logic's rules, nine more have added rules without changing a listed statement, and both versions send those to the owner. Another 25 changed the matching relation or a definition that belongs to it, and nobody has sorted those.

**What it rests on.** The rule is only as good as the promises, and the owner has not yet confirmed all of the [specification](specification.md). It was tried on past and invented changes by a few agents, not by the owner, and two of them disagreed on part of one commit. The [full account](https://github.com/d2b4/danblick/blob/main/y2026/m12/d27/feijoa_foundations/delegation/who-should-decide.md) has the sources, the trials and the arguments against.

**What would change it:** the owner reverses something that an agent decided, or says that the questions were not worth asking.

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
