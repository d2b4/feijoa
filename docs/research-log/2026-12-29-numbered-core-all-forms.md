# 2026-12-29 — Numbered Variables in Core, All Forms

- **Question:** The [design review](2026-12-29-design-review.md#trial-of-core-with-numbers) tried numbered variables on a few forms and left four things open: the other forms, a proof without `Classical.choice`, the time it takes, and the cost of printing names again. Does any of them undermine the case?
- **Answer:** no. The rules cover every form in 397 lines where today's take 524. The proofs use `[propext, Quot.sound]`. The rules accept the statement and the `def` body of all 2,874 declarations in the library. Choosing names for printing takes 0.4 s for the whole library.
- **Base:** `9fb4007` with the [deletions of the same day](2026-12-29-deleting-unused-proofs.md), on a 4-core cloud worker. Nothing in `Feijoa/` was changed.

## The rules

The text is compared with the elaborator's own term type (`ETm`), which already has numbers. A function `ways` lists the ways in which a core term can say a piece of text; each way is a list of smaller comparisons. The relation `Matches` has one constructor: some way holds. The checker tries the ways. So the rules are written once, where today `SurfaceMatches` and `checkSurfaceMatches` each write them.

| Lines without comments and blank lines, up to the body of a declaration | Today | Trial |
| --- | ---: | ---: |
| The rules: what a reader has to trust | 524 | 397 |
| The checker | 655 | 8 |
| The proof that the checker obeys the rules | 1,359 | 41, which also prove the converse for expressions |
| Helpers about names, levels, imports and structures | 429 | reuses those about levels, imports and structures |

Two things make the difference. Numbers remove the guards about names. Writing the rules once removes the checker and most of its proof, and that part would be possible with names too. The proof that names keep their binder (`Binding/` and `Binding.lean`, 5,700 lines) is not in the table. The trial needs none of it.

## What was run

| Test | Result |
| --- | --- |
| The library: 140 modules, 2,874 declarations, statements and `def` bodies | all accepted |
| The same, with the bodies of theorems that are not written wholly with `by` | 127 refused. Each of the 127 contains a `by { … }` inside its text, which no comparison with core can follow. Today no theorem body is compared. |
| The files in `examples/` | all accepted, with the same exception |
| 223 pairs of text and core in `FeijoaTests/Surface/`, 151 of them wrong on purpose | today's verdict on 220. The other three (`d15AccRenameCore`, `d15MotClashBadCore`, `advPushoutRecBinderCore`) are core that means the right thing with other names beside the binders, so accepting them is correct. |
| The first trial's 11 correct programs | all accepted, two of which Feijoa refuses today with `NAME_CAPTURE` |
| The first trial's wrong core | all refused |
| Time to compare the library | 2.2 s against 1.3 s for today's validator, one run each. Elaborating the library took 82 s in the same run. |

## Printing names again

A binder keeps the author's name, unless an outer variable or a declaration of that name is used under it, or it is `_` and is used. Then it gets the first free name of the form `x1`, `x2`. Dimensions are treated more simply: a binder is renamed whenever its name is taken.

- **It is right on the library.** All 5,748 types and bodies were printed this way and read back with today's reader for named core. Each came back as the same term.
- **It is right on bad names.** The same holds after every binder was first given one name, or `_`, or one of two names in turn. As a control, today's printer without the renaming gets 4,450 of the 5,748 wrong when every binder has one name.
- **It costs little.** Choosing the names took 0.4 s for the whole library, and only output for a reader needs it. 1,883 of the 5,748 terms had at least one binder renamed.

Reading declarations without their module was not tested: the test wrote a module in front of every declaration's name.

## What this does not show

- Nobody has moved the object files, the resolver, the language server or the tests to numbers.
- The comparison can try more than one way at each step, so some input could make it slow. None in the library does.
- 397 lines of rules still have to be right. A test on the library shows that they accept what they should. What they must refuse rests on the pairs and on review.

**Now in the tree:** the rules, tidied, are in [`Validate/Numbered.lean`](../../Feijoa/Frontend/Surface/Validate/Numbered.lean) ([ADR-31](../decisions/adr-31-numbered-core-variables.md)). The tidied version was run on the library and on the pairs again, with the same results, and it also proves the converse for bodies. Review found that the trial's rules let an instance or a projection come from a module that the declaration's module does not import, which today's rules refuse. The resolver refuses such core anyway. The version in the tree refuses it too, and still accepts the library and the examples. The program that chooses names is not in the tree yet. When it is, Feijoa will [read the names back](../decisions/adr-31-numbered-core-variables.md) before it shows core, so the test above becomes a check on every run.

**Replay:** the files of the trial are in the owner's private store as `sha256:787840f26c156366bfcaa54b3018295303643b3eba074dd5c9efb1eb5b911966`, with a README.
