# 2026-12-31 — The Rewritten Declarations, Through the Matcher and the Kernel (#670)

- **Question:** do the matcher and the kernel accept what the elaborator makes of a rewritten declaration?
- **Change:** `tools/FjRewrites.lean` runs them. A repair in `Feijoa/Frontend/Surface/Unify.lean`, proved in `Levels.lean`, and a rule in `Validate/Numbered.lean`.

[The first run](2026-12-31-rewrites.md) only elaborated the rewritten declarations. The kernel checks everything after the elaborator, so a wrong guess of the elaborator shows there first.

## Results

With one rewrite for each declaration of the library, 25 more were refused, 24 of them for one reason. The type was given by a name, and the test had asked the elaborator for its universe.

**The wrong universe.** Where a type is an argument, as in `size (Nat -> A -> Nat)`, the elaborator finds its universe. It went wrong in two ways:

- `Nat` has a code in every universe, which gives the equation `l = max l (max u l)`. It was solved only if `l` was the first or the last part of the maximum. Otherwise `l` became 0.
- The first universe in the type fixed `l`. So `Pi (B : U u) -> C` got the universe of `U u`, whatever that of `C` was.

I tried 15 kinds of type, and 11 were refused. Now none is. An author could always give the universe, as in `size.{u}`, and the library does that in many places.

**`El A` in the place of a code.** The examples showed a defect of the matcher. In `def t (A : U 0) : U 0 := El A`, the elaborator writes the code `A`, and the matcher had no rule that compares it with `El A`. So each definition that has such a type as its value, or in it, was refused. The first new rule compared `a` instead of `El a`, wherever it stood. The review of pull request #784 refused it: the matcher then took the number `zero` for the text `El zero`, and only the elaborator stood in the way. Now the elaborator writes `(A : U 0)` there, and the rule asks for that annotation, which the kernel checks.

**Two exceptions.** All rewrites together found two more refusals in the library. In one, a named pair has no expected type, and the elaborator then takes the type without a dependency. In the other, unification unfolds one side too far and guesses the wrong function. Both are in `tests/rewrites_refused.txt`.

**A wrong refusal in a newer example (2027-01-01).** `CheckerExamples.ShortestPaths` came into the repository after this test was written, and the test found a defect with it. With `def T : U 1 := Nat -> U 0`, the kernel refuses `def equal : T := fun u => u = u`, because the equation gets its code in `U 1`. That is #783. Until it is repaired, it is the last line of `tests/rewrites_refused.txt`.

The core of all 212 library modules is the same as before, but for the digest of the program that wrote it. Elaborating them takes 86.2 s of processor time (85.8 s before).

## Cost

One rewrite for each declaration takes about 175 s of processor time for the library, against 107 s without the matcher and the kernel. All of them take 6.4 minutes on three processors, and run once a week.

**Added on 2027-01-01: the modules that came since.** All rewrites together, run on `main` with the ports of topology and the checkers of answers (M12.15 to M12.17), refuse nine more. Four are right: a `let` names an argument whose omitted parts only the application gives, as in `IsPreFilter_mk`. One is #783. Two are a new defect: a guess does not compare two calls argument by argument if neither has an unknown in it ([#787](https://github.com/d2b4/feijoa/issues/787)). Two are in a theorem about the steps of a program, `RefutationBound.four_cost`, whose type takes more fuel to evaluate than there is by default ([#595](https://github.com/d2b4/feijoa/issues/595)). `tests/rewrites_refused.txt` lists all nine. So a new module can make the weekly run fail, which is what the run is for.

The search for the cause of #787 found a wrong refusal that the repair of the day before had brought in. For `def T (x : Nat * Nat) := P (snd x)`, an omitted `n` in `P n` against `T (a, b)` was solved by `snd (a, b)`, and the kernel can't infer the type of a pair. `main` solves it by `b`. No program of the library showed it. Now the pair keeps its type (`betaSpine`). [`random_names.py`](../experiments/same-head-12/random_names.py) writes random programs of this kind: a type with two or three names, whose definitions take pairs, sums and functions apart. Of 400, `main` at `0850bad` accepts 274. The version with the mistake accepted 370, and refused 10 of the 274. The repaired one accepts all 400. Of 3,000 others `main` accepts 2,016, and the repaired version all 3,000.
