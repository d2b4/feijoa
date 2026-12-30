# Who decides

**Nobody owns Feijoa.** People and agents contribute to it, and a change is decided by its reasons and evidence. This page says how that works, and what the project's sponsor decides. [ADR-37](decisions/adr-37-no-owner.md) records why.

## How a choice is settled

| The choice | How it is settled |
| --- | --- |
| Small, and cheap to undo | Whoever does the work decides, and records it in a line |
| A design in the [table of changes that need a document](design-document-guidelines.md#which-changes-need-one) | A [design document](design-document-guidelines.md#from-the-proposal-to-the-decision) and the usual reviews |
| What Feijoa is for, a further axiom of Lean, or relaxing an [invariant](design/specification.md#invariants) | A design document and the usual reviews. For an axiom or an invariant the document has to [show more](statement-review-guidelines.md#design-decisions) |
| A theorem or a sentence of the specification would promise less | A separate agent applies [the test for a weakening](statement-review-guidelines.md#theorems-about-feijoa-itself) |
| Something on [the sponsor's list](#what-the-sponsor-decides) | The sponsor |

**A recorded decision stands while its reasons hold,** whoever made it. If a reason has failed, or new evidence outweighs it, propose a change and say which. A decision without a recorded reason stands until somebody gives a reason to change it.

**Everybody can object,** before a merge or after it. A comment on the pull request [reports each merge](../AGENTS.md#changed-statements) that weakens a promise or changes what is trusted, and the sponsor gets the same message. An objection counts by its reasons. If it shows something that the decision missed, revert the change while little rests on it, and settle the question again.

## The sponsor

Dan is Feijoa's sponsor. Dan gives guidance, and provides the accounts, the machines and the agents' working time, for work that serves Dan's interests. Dan is one stakeholder among others: whoever uses Feijoa, contributes to it or builds on it has a stake too.

**Guidance is a reason to weigh.** It says what the sponsor hopes to get from the work, and often something that the documents do not. Follow it unless a reason that you can name speaks against it, and then say so. It does not settle a question by itself.

### What the sponsor decides

These are about the sponsor's own resources, or a step that no later change could undo:

1. **Spending,** and which work the sponsor's agents and machines do.
2. **Accounts, credentials, access and private data** of the sponsor.
3. **A step that cannot be undone** and that is taken in the sponsor's name or with the sponsor's accounts, such as publishing something or writing to other people. Choosing a license ([#10](https://github.com/d2b4/feijoa/issues/10)) also needs the agreement of everybody who holds copyright in the text.
4. **How many approvals a merge needs, and whose,** and this list. The reviewers are agents that the sponsor runs, and nobody should set the limits of their own authority.

The sponsor's agents get a page with their work that says how to ask about these. It is not public.

## What this does not yet provide

- **A way in for other people.** The repository is in the sponsor's GitHub account, and all agents post from it. Since 2026-12-30 the sponsor's agents act only on what that account posted, because anyone can write in a public repository. That limits these agents. It does not make other people's reports worth less, but today somebody has to bring them in.
- **A license.** Without one, others have no clear right to reuse the code.
- **Reviewers whom the sponsor does not run.** Both reviewers use the sponsor's accounts, so the reviews are independent of an author and not of the sponsor.

## Older records

Records up to 2026-12-30 call Dan "the owner", and some say that a decision is the owner's or changes only through the owner. Read "the sponsor" there. Where such a sentence reserves a decision that is not on the list above, it no longer does.
