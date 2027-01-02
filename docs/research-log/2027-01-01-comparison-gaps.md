# 2027-01-01 — What the Checker May Refuse with Every Theorem Proved (#671)

- **Question:** [Proof coverage](../design/proof-coverage.md#open-questions) asked which parts of the program could refuse more with every pinned theorem still proved. This entry answers it for the comparison of types and terms (`Feijoa/Kernel/Conv/Core.lean`), at `1f5676e`.
- **Answer:** All of it, except for codes of function types. Tests notice most changed rules, and 13 were noticed by nothing. They have tests now. Checking the result turned up a correct program that the kernel refuses today ([#777](https://github.com/d2b4/feijoa/issues/777)). The [proposal](../design/comparison-completeness.md) says what to prove.

## The theorems

- **Method:** [`refuse-anything.patch`](../experiments/comparison-gaps/refuse-anything.patch) adds three `opaque` functions, for types, terms and stuck terms. When two of them are not the same text, the comparison first asks such a function whether to refuse. Lean's kernel does not unfold an `opaque` constant, so a proof that passes would pass for any such function.
- **Result:** the 75 modules from `Conv/Core.lean` to `Feijoa/Audit.lean` compile. Six places in three files of proofs needed the new case "it refused". Of 515 pinned theorems, 513 stay. The other two are `convTm_cPi_codeRed_complete` and `convTy_el_cPi_codeRed_complete`. They are the only theorems that `Conv/CodeComplete.lean` exports, and their proofs fail. So the patch takes them out of `Audit.lean`, and that file out of `Conv.lean`.
- **Axioms:** the audit lists none beyond `propext`, `Quot.sound` and, for 16 theorems, `Classical.choice`.
- **An example of what is allowed:** refusing every two types that are not the same text. Of our 63 example files, `Funext.fj`, `NatAdd.fj`, `NatBase.fj` and `NatClient.fj` are still accepted.

## The rules, one at a time

- **Method:** [`switches.py`](../experiments/comparison-gaps/switches.py) gives each rule a switch that an environment variable turns off, so one build serves all. A rule that is off answers "no". There are 84 rules, six shortcuts that only save work, and two controls that refuse every two types or terms that differ. We ran each of the 63 example files that reach a rule with that rule off, smallest first, until one was refused. For rules that no example noticed we ran `lib/Lib.fj`, the modules of `FeijoaTests` and sections of `tests/boundaries.sh` and `tests/extraction.sh`.

| Noticed by | Rules |
| --- | ---: |
| An example | 50 |
| A test or the library, and no example | 12 |
| Nothing, and a correct program needs it | 13 |
| Nothing, and it can't matter | 9 |

- **The 12:** the type `Glue` and its η rule (`F3.lean`); `quotEq`, `quotTrunc` and the codes of quotients and pushouts (`F6.lean`); the code of lists (`F4.lean`) and of `Id` (`F5.lean`); `quotRec`, and the codes of function types and truncations (the library); and `unglue` (`[#544]` in `tests/boundaries.sh`).
- **The 13:** the stuck terms `s1Rec`, `idRec`, `pushoutRec`, and a stuck coercion at a truncation, an `Id` or a quotient; the codes of `Empty`, `Unit`, `Bool`, `Nat`, `S1` and `U` at two ways of writing one level, such as `max u v` and `max v u`; and `lift`. [`Conversion.fj`](../../examples/surface/Conversion.fj) has a theorem for each. With a rule off, its theorem is the one that is refused.
- **The 9:** `true`, `false`, `nil` and `base` are compared with themselves, which an earlier test for the same text has answered. So are two `loop`s, because where no face is assumed, equal dimensions are the same text. The four cases for a `split` are not reached, because a `split` whose faces cover everything has a side that always holds, and the evaluator returns it. This is an argument and not a proof. In support, none of our example files reaches any of the nine, nor did twelve small theorems about `split` written to reach them.
- **The shortcuts:** with any of five off, every example keeps its answer. Without the sixth, which compares the arguments before it unfolds the same head, `Steps.fj` and `Replay.fj` had no answer after 60 s.
- **Both controls** were noticed by the first file.

## All checks at once

- **Method:** [`take-rules-out.patch`](../experiments/comparison-gaps/take-rules-out.patch) removes the 13 rules and seven of the nine that can't matter from the source, with ordinary functions and no switch. We ran `bazel test //...` on that, without the new example.
- **Result:** every theorem is proved and the whole library is accepted. 30 of the 32 tests pass. `cost_coverage_test` and `verify_gates_test` fail for one reason: `cost_gaps.txt` holds a hash of each listed function, and `convNeutWith` has changed. That gate would say the same of any change to it, and names no rule.
- **Proofs:** three files needed a new case, and one proof in `CodeComplete.lean` a name to unfold.

## The theorems for each rule

- **Change:** none to the program. [`NeverApart.lean`](../experiments/comparison-gaps/NeverApart.lean) proves, for 51 rules, that if the parts are never told apart, neither is the whole.
- **Proofs:** 54 theorems about the comparison, two that carry them to the program, and some lemmas. `#print axioms` gives no more than `propext` and `Quot.sound` for any of them.
- **Do they notice?** Yes. Compiled against a comparison with a switch in the definition of each of the 84 rules, each of the 47 theorems that speak of a rule fails (one of them covers five rules). Six of the other seven say how the rules fit together, and `TmNeverApart.succ_noLit` is a special case.
- **After [#742](https://github.com/d2b4/feijoa/pull/742),** which wrote every rule in a new form, the file had 69 errors. Now it compiles at the merge of `0850bad` into this work. No statement changed. `switches.py` finds the same 84 rules in the new form, and the same 47 theorems fail. Two theorems are new, `TyNeverApart.convTy_ne` and `TmNeverApart.convTm_ne`. They carry the result over to the comparison with a table of answers. Everything else in this entry was measured at `1f5676e` and not again.
- **Who wrote them:** one agent proved 45 rules. Another, who had not seen them before, added six by the same pattern. Five took no new idea. The sixth, `succ`, needed the assumption that evaluating literals gives equal numbers.

## What this leaves out

- Only the comparison was changed. The matcher, the resolver and the rest of the checker are open.
- A rule that is off is a crude fault, and no recorded fault was a missing rule. In #494, #517 and #544 the evaluator left a term stuck, and in #4 and #588 the level of a code was not found. In the theorems for each rule these are hypotheses. Only in #544 was there also a rule that was too strict, the one for two stuck `unglue` terms.
- No trial here looked for faults of those kinds. An agent that checked the proposal wrote about ten variants of one program, each with a term replaced by an equal one, and found [#777](https://github.com/d2b4/feijoa/issues/777).
- Tests that Lean checks by computing (`rfl`, `decide`) fail for any change to an `opaque` switch, so for them the switch can't say anything. The second patch is an ordinary change and covers them.
- The order of the trial: the rules that no example noticed were tried against the tests first and the library after, so "noticed by a test" does not say that the library would not.

## Replay

The patches and scripts came after `1f5676e`, and each changes the source. So for each, make a fresh copy of that commit, and put `docs/experiments/comparison-gaps/` of this one into it. Then run one of these in the copy:

```bash
git apply docs/experiments/comparison-gaps/refuse-anything.patch    # then build //:Feijoa.Audit
git apply docs/experiments/comparison-gaps/take-rules-out.patch     # then test //...
python3 docs/experiments/comparison-gaps/switches.py .              # then build //:feijoa-unproved
```

The last prints the number of each switch with its rule. With the program built from it, and `examples/surface/Conversion.fj` copied too (the second patch refuses that file, as it should, so leave it out there):

```bash
FEIJOA_GATE=26 .bazel/bin/bin/feijoa-unproved check --root lib examples/surface/Conversion.fj
python3 docs/experiments/comparison-gaps/run_switches.py .bazel/bin/bin/feijoa-unproved $(find examples -name '*.fj')
```

`NeverApart.lean` needs a finished build and the `lean` of its toolchain: `LEAN_PATH=.bazel/bin lean docs/experiments/comparison-gaps/NeverApart.lean`. To see which theorems depend on a rule, change a copy of this commit, not of `1f5676e`, with `switches.py . --in-definitions`, and compile `Gate.lean` and `Conv/Core.lean` there. Then check the file against those, without its two theorems about `convTy` and `convTm` and the import that they need.
