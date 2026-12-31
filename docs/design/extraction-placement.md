# Computing a Value Only Where It Is Used

**Status:** design note, implemented 2026-12-31. It describes the last pass over an extracted program, `IRExpr.optDemand` (`Feijoa/Extract/CoreIR/Demand.lean`). The [extraction specification](extraction.md#folds-that-stop-early-592-599) says what the pass does to a program and why programs need it. This note says how it finds the place of each value, and what that costs.

## The problem

An extracted program computes the value of a `let` before the rest. If only one branch of a `match` uses the value, the other branches pay for it too. In a recursion they can pay with exponential time (#599). So the pass moves each value into the branches that use it.

The first version of the pass worked from the inside out. At each `let` it asked which parts of the rest use the value, and went through the rest to find out. In a chain of `n` nested values it went through the innermost part `n` times ([#631](https://github.com/d2b4/feijoa/issues/631)). A search over all pairs of 400 numbers took 80 s to extract instead of 25 s. The proof said that the pass keeps the value of every program. Nothing said how long it takes.

## The algorithm

Compilers have solved this. It is called **floating inwards** ([Peyton Jones, Partain and Santos 1996](../bibliography.md#peyton-jones-partain-and-santos-1996)), and [GHC](../bibliography.md#ghc-floating-inwards) does it in two walks:

1. **Bottom up,** note for each part of the program which variables it uses.
2. **Top down,** carry the values that have no place yet. At each node, look at which parts use a value. If one part uses it, carry it on into that part. If several do, it gets its place here.

No part of the program is visited once for each `let`. At a node there is work for each value that waits, so the time is at most the size of the program times the number of variables in scope.

We do the same, with three differences, each because our programs compute a `let` at once while Haskell's compute it when it is needed:

- **A value that several branches use, and another does without.** GHC leaves its `let` in front of the branches, which costs little there, because nothing is computed yet. Here that would compute it for the branch that does without. So the `let` binds a function that computes the value, and the branches call it. A small expression is copied, as in GHC.
- **A value that is needed on every way through the node** gets its place at once. For this the first walk notes a second set for each part: the variables that it needs on every way through it.
- **The step of a fold that can stop** is translated by the same walk. At the end of each branch it says whether the fold stops there. Before, this was a pass of its own, with its own walk through the step for each fold.

## The design

**The first walk** (`IRExpr.usesIn`) returns a tree with two sets of variables for each part (`Uses`). A set is a number, and each of its binary digits says whether one variable is in it. Joining two sets is then one operation, and moving a set out of the scope of a variable is a division by 2.

**The second walk** (`IRExpr.place`) carries a list with one entry for each variable of the old program (`Places`). It says what the variable is in the new one: a variable, a small expression that may be copied, or a value that waits. A waiting value is kept as it was in the old program, together with the number of variables that are in scope where it stands. So nothing is renamed on the way, and each value is translated once, when it gets its place.

**At each node** one look through the list (`Places.sweep`) finds out which parts use each value, also through other values that wait. The outermost value whose place is here is translated, and then the node is looked at again. The look ends at the first variable from which on nothing is used. Without that, a program with 200 variables in scope took a sixth longer to extract.

**`fst`, `snd` and arguments go along** (`Then`). `fst` of a `match` becomes `fst` in each branch, and then a pair that is written there loses its other half. An argument of a function that is written out becomes a value that waits.

**A budget makes the recursion structural.** `place` goes from a value to the scope where the value stood, which is no part of the expression at hand. So the walk counts down a number and would give up at `0`. The number is the proved bound on the steps of the walk, so this never happens.

## What is proved

All of it depends on `[propext, Quot.sound]` at most, and `Feijoa/Audit.lean` pins the statements. `nodes` is the size of the program, and `height` its depth, where each variable that a part adds counts as one more level.

| Statement | Theorem |
| --- | --- |
| The new program has the same value as the old one | `IRExpr.eval_optDemand` |
| The pass takes at most `1100 * (height + 1) * nodes` steps | `IRExpr.optDemand_steps_le` |
| It always gives a program, and never keeps the old one because something was missing | `IRExpr.placeAll_isSome` |
| The new program has at most `8800 * (height + 1) * nodes` nodes | `IRExpr.optDemand_nodes_le` |

**How the bound on the steps works.** It is an argument of paying ahead. Each node of the program brings a fixed amount, and a waiting value keeps the amount of its own nodes. The first part is that one visit of a node takes at most a constant times `height + 1` steps. The second is that a visit uses up part of the amount, and that the parts together, with the values that go into them, get no more than what is left. This holds because every value goes to one place, and it is the reason why a value has to count as used twice if two values that get their place here use it, also if one does so through a third. A first version of the code missed that last case, and would have computed the value once in each of the two. The attempt to prove the bound found that.

**The constants are not measured.** They are what the proof needs, and the tests below say what the pass takes.

**The third statement is there because a silent failure would be slow, not wrong.** If the walk gives no program, `optDemand` keeps the old one, and every other theorem still holds. The first version of the new walk had a budget that was guessed.

## What the bounds leave out

- **Work that the new program repeats.** No theorem says that the new program takes no more steps than the old one. A value never moves into a function or into the step of a fold, and that is the rule that prevents it, but it is only tested: `tests/steps.py` limits the steps of programs, and we compared all programs of the library ([below](#what-we-measured)).
- **The size, more exactly.** Each value is placed once, so the new program should be at most a constant times larger than the old one. The proved bound has the factor `height + 1` as well, because it is read off the number of steps. It rules out doubling at each level.
- **Long numbers.** A step on a set counts as one, but a set of more than 63 variables is a long number and takes longer. With `v` variables in scope that is a factor of `v / 64`.
- **The other passes** ([#669](https://github.com/d2b4/feijoa/issues/669)), and the size of the program that this pass is given ([#636](https://github.com/d2b4/feijoa/issues/636), [#664](https://github.com/d2b4/feijoa/issues/664)).

## What we measured

Processor time to extract, on a cloud machine with four cores. In both programs the count of the other rows is the recursive result. In the first it is used inside the branches of nested `match`es ("inside" in `[#631]` of `tests/boundaries.sh`), in the second beside them. The times for 200 are the lowest of four or more runs, those for 400 are single runs.

| A search over all pairs of | Before | Now | Allocations before | now |
| --- | --- | --- | --- | --- |
| 200 numbers, count inside | 11.3 s | 6.4 s | 284M | 254M |
| 200 numbers, count beside | 5.7 s | 6.3 s | 240M | 254M |
| 400 numbers, count inside | 100 s | 47 s | | |

Now both forms cost the same, and the memory is as before. The second form got a tenth slower. There the old pass had nothing to search for, while the new one always notes for each part which variables it uses. We did not find out how much of this comes from sets of more than 63 variables, which are long numbers. The rest of the time goes with the size of the emitted program, 63 MB for 200 numbers. About nine tenths of that are types, which are written in full at each use ([#726](https://github.com/d2b4/feijoa/issues/726)). For this search they go away when an element of `Fin n` runs as its number ([#615](https://github.com/d2b4/feijoa/issues/615)).

## What it costs

- **More proof.** The pass has about 540 lines instead of 270. The proofs about its cost have about 3,600, and there were none before. A change to how values are placed has to keep the argument of paying ahead, or the build fails.
- **Other text for some programs.** The new walk finds places that the old one missed, and names values in another order. We extracted all 2,440 definitions of `lib/` and `examples/` that check in 20 seconds a file, before and after. 171 of them have another program now, 161 the same one, and the others are refused with the same code as before. We ran 148 of the 171 on small inputs. All values are equal, no program takes more steps, and the 159 runs together take 13,060 steps instead of 18,562. No input of the comparison fits the other 23. For larger inputs `tests/steps.py` counts the steps: merging two sorted lists takes 37 for each element instead of 57, and Euclid's algorithm 50 for each turn instead of 70. Its ceilings are lower now.

## The alternatives

- **Keep the old pass, and carry one renaming through it.** That removes the renaming at each `let`, which took most of the time, but each `let` would still ask the whole rest which parts use its value.
- **Remember the used variables in each node of the program.** The other passes and their proofs would have to keep them up to date. A tree beside the program is thrown away after the walk.
- **Make every value wait as a function, and share its result.** This is what a lazy language does. The runtime would need a memory cell that is written once, and `IRExpr.eval` has none.
- **Stop at a limit on the number of steps and keep the old program.** That is what a guessed budget did. The user would get a program that is right and exponentially slower, without a word.
- **Do nothing, since only large programs are slow.** The search in the issue has a few hundred nested values, which is not much for a program that a proof has written.

## What would change this

- A program that takes more steps after the pass than before. Then the rule for functions and folds has a gap, and the theorem that is missing above should be proved.
- A program with thousands of variables in one scope. Then a set should be a tree and not one long number.
