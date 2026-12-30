# 2026-12-30 — Two Precautions about Names Removed from the Elaborator

- **Question:** the elaborator had two precautions against capture from the time when core had names. Does anything still need them? This is step 4 of [ADR-31](../decisions/adr-31-numbered-core-variables.md).
- **Answer:** not for names. Without them the elaborator is about 260 lines shorter, and Feijoa accepts a few more programs. The first also had an effect on speed that nobody had written down, and a rule about speed now takes its place.

## What they did

1. **A `let` used once under a binder that hides a name in its value** stayed a redex, `((fun (x : A) => b) : Pi (_ : A), B) v`. Putting the value in place of `x` would have put a name under another binder of that name. With numbers it cannot go wrong, so names are no reason to keep such a `let`. For the kernel the two forms are equal (`letBetaAnn_tmEq_zeta`).
2. **An instance argument whose only match is a hypothesis that an inner binder hides** was refused with `NAME_CAPTURE`. It is now filled with that hypothesis:

   ```text
   def ok {A : U 0} {op : A -> A -> A} [M : IsMag op] (x : A) : A := (fun (M : Nat) => useMag x) zero
   ```

   Lean 4.36 accepts the same program and uses the hidden instance. We ran it there. The author can still pass another instance with `{{e}}`, and two hypotheses that both fit are still an error.

## What the first one was still good for

The review of [#622](https://github.com/d2b4/feijoa/pull/622) found that it kept a value shared:

```text
def shadow (a m : Nat) : Nat := let y := burn a in apply_all (fun (a : Nat) => add a y) m
```

Expanded, `burn a` runs at each of the `m` calls. With another name for the inner variable this was so before, too: a `let` used once was expanded wherever the use was ([#593](https://github.com/d2b4/feijoa/issues/593)). Now a `let` whose one use can run again stays, whatever the names are ([rule](../design/elaborator.md)). It can run again in the body of a function and in the step of a recursion over `Nat` or `List`. The rule is GHC's ([Peyton Jones and Marlow 1999](../bibliography.md#peyton-jones-and-marlow-1999)).

The review proposed to keep a `let` whose use is under any binder. The branches of a `match` on a sum or a truncation also bind names, but run once, so there the `let` is still expanded.

`feijoa extract --run` on `[20000, 20]`, with a `burn` of 20,000 steps, on `main` at `f560fda` and with the change:

| The one use is | Before | After |
| --- | ---: | ---: |
| in a function | 0.40 s | 0.07 s |
| in a function that hides a name of the value | 0.08 s | 0.07 s |
| in the step of a recursion | 0.40 s | 0.10 s |
| in a function that is returned | 0.39 s | 0.07 s |
| in the value of an inner `let` that is used in a function | 0.36 s | 0.06 s |

Each was measured once. `tests/extraction.sh` runs four of them with 200,000 steps and 400 uses.

## What was run

| Test | Result |
| --- | --- |
| Core of all 4,853 declarations of `lib/` and `examples/`, before and after the removal, with `compare_core.py` | None changed |
| The same with the rule about speed, for 4,874 declarations with those of [#606](https://github.com/d2b4/feijoa/pull/606) | No statement changed. One definition (`retractIsContr`) and seven proofs now share a value that they computed again. All are checked, and no result gained or lost an assumption |
| `tests/alpha_invariance.py`, 65 templates and 4,978 checks | No renaming changes an answer. The six instance templates that expected a refusal now expect none. Five refusals are left, all in recursion |

`NAME_CAPTURE` is now only about recursion ([list](../design/elaborator.md#binder-hygiene-defects-d4d5)).
