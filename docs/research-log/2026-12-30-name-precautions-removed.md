# 2026-12-30 — Two Precautions about Names Removed from the Elaborator

- **Question:** the elaborator had two precautions against capture from the time when core had names. Does anything still need them? This is step 4 of [ADR-31](../decisions/adr-31-numbered-core-variables.md).
- **Answer:** no. Without them the elaborator is about 260 lines shorter, no declaration of `lib/` or `examples/` changes, and Feijoa accepts a few more programs.

## What they did

1. **A `let` used once under a binder that hides a name in its value** stayed a redex, `((fun (x : A) => b) : Pi (_ : A), B) v`. Putting the value in place of `x` would have put a name under another binder of that name. With numbers it cannot go wrong, so such a `let` is now expanded like every other that is used once. For the kernel the two forms are equal (`letBetaAnn_tmEq_zeta`).
2. **An instance argument whose only match is a hypothesis that an inner binder hides** was refused with `NAME_CAPTURE`. It is now filled with that hypothesis:

   ```text
   def ok {A : U 0} {op : A -> A -> A} [M : IsMag op] (x : A) : A := (fun (M : Nat) => useMag x) zero
   ```

   Lean 4.36 accepts the same program and uses the hidden instance. We ran it there. The author can still pass another instance with `{{e}}`, and two hypotheses that both fit are still an error.

## What was run

| Test | Result |
| --- | --- |
| Core of all 4,853 declarations of `lib/` and `examples/`, before and after this step, with `compare_core.py` | None changed |
| `tests/alpha_invariance.py`, 65 templates and 4,978 checks | No renaming changes an answer. The six instance templates that expected a refusal now expect none. Five refusals are left, all in recursion |

`NAME_CAPTURE` is now only about recursion ([list](../design/elaborator.md#binder-hygiene-defects-d4d5)).
