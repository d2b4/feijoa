# Ring and field automation

Design note (2026-12-12) for [PLAN.md](../../PLAN.md) "Immediate next step" item 3, the prerequisite the [stage-3 review](../experiments/stage-3-review.md) names for widening `lib/` into Dedekind reals.

- **Replay:** `python3 Feijoa/Experiments/RingPaths/ring_paths.py Feijoa/Experiments/RingPaths/corpus.txt > DIR/RingPaths.fj`, then `feijoa check --root lib DIR/RingPaths.fj`, for any scratch directory `DIR`. The generator prints which identities it closed and the size of each proof on standard error.

## Recommendation

Build `ring` as a `V2` tactic that emits an ordinary proof term: a chain of `trans`, `sym` and `ap` over the commutative-ring lemmas `lib/` already proves. A spike of that design closes 43 of the 45 ring and field identities transcribed from the Quince files the stage-3 review scopes. Its proofs check in about 36 ms each.

The tactic needs no new validator rule and no proof about itself. A `by { ... }` block is allowed only in a `theorem` or `opaque` body, where the verified validator checks the statement and the verified kernel checks the proof ([v2-elaborator.md](v2-elaborator.md)). `ring` is therefore untrusted in the same way `rewrite` is, and the trusted base does not change.

## What the Dedekind reals need

The stage-3 review scopes the widening as 28 Quince files: `Numbers/Cuts*.v`, `RationalsArchimedean.v`, `ArchimedeanRationals.v`, `ConstructiveReals.v` and `Reals/Dedekind.v`. At Quince `b351c18`, `grep -o '\b<tactic>\b'` over those files reproduces the review's 36, 13 and 125 to within one `linarith`. Four of the matches are prose in comments, so the calls are:

| Tactic | Calls | This note |
| --- | ---: | --- |
| `cring_paths` (commutative-ring identities) | 35 | covered |
| `cfield_paths` (field identities with non-zero side conditions) | 12 | covered |
| `linarith` (linear arithmetic over `Q`) | 122 | not covered |

Ring and field automation therefore covers 47 of the 169 calls. `linarith` is the larger need, and `ring` is a prerequisite for it rather than a substitute. A `linarith` certificate is a non-negative combination of the hypotheses. Checking one takes the order lemmas plus one ring identity: the combination must equal the goal's difference, and that identity is what `ring` proves.

## The corpus

[`corpus.txt`](../../Feijoa/Experiments/RingPaths/corpus.txt) lists one identity per goal that a call closes, named by file and line. It holds 45 identities from 42 of the 47 calls, since one call can close two goals:

- 26 identities are written in the source, as a typed hole `(_ : x = y)`, an `assert`, a `change` or a lemma statement;
- 19 are reconstructed from the surrounding proof, as the goal after the `rewrite` the call follows, the endpoint a `transport` needs, or the statement a lemma use leaves;
- five calls are not transcribed: two prove identities on fraction representatives after `frac_simpl`, and three are over `Int` with one side left to unification as `_`.

Every identity is checked at `lib/`'s `Q`, including one Quince states over `Int` and five it states over an abstract ordered field. Quince is not built in this environment, so the reconstructed goals were read rather than printed by Rocq.

## The spike

[`ring_paths.py`](../../Feijoa/Experiments/RingPaths/ring_paths.py) normalizes both sides to a sorted sum of signed monomials and records every rewrite as one lemma application. Distribution, sign handling, insertion with cancellation, and sorting under associativity and commutativity each become a lemma application. It prints an ordinary `.fj` theorem, and `feijoa check --root lib` is the only judge.

- **Lemma basis.** It uses `Q_plus_assoc`, `Q_plus_comm`, `Q_plus_0_l`, `Q_plus_0_r`, `Q_plus_neg_l`, `Q_plus_neg_r`, `Q_mult_assoc`, `Q_mult_comm`, `Q_mult_1_l`, `Q_mult_1_r`, `Q_distr_l`, `Q_distr_r`, `Q_mult_0_l`, `Q_neg_mult` and `Q_mult_inv`. Five one-line lemmas instantiate the generic `group_inv_inv`, `group_inv_unit`, `abgroup_inv_op`, `ring_mult_0_r` and `ring_neg_mult_r` at `Q`.
- **Field identities.** `inv_Q t` is an atom that cancels against `t` when the identity's hypotheses include `t = zero_Q -> Empty`.

### Measurements

Each time is the best of three wall-clock runs of `feijoa check --root lib` on one machine. The baseline is the same module with only the five lemmas; it re-checks the 21 imported `lib/` modules on each run.

| Measure | Result |
| --- | --- |
| Identities closed | 43 of 45: all 32 from `cring_paths` calls and 11 of the 13 from `cfield_paths` calls |
| Not closed | `CutsApprox.v:37`, `e / 2 + e / 2 = e` with `2 = 1 + 1`, and `ArchimedeanRationals.v:119`, `/ (y - x) * (y - x) = 1` |
| Proof size | 169 to 8,370 characters, median 2,007 (`cring_paths` 1,873, `cfield_paths` 3,546); 119,640 in total |
| Against a hand proof | `CutsAdd.v:87` (`q - d + d = q`): 2,173 characters against 132 (16×); `CutsBoxDecide.v:67`: 7,049 against 164 (43×) |
| Check time | 2.14 s against a 0.59 s baseline: 1.55 s for 43 proofs, about 36 ms each; the two hand proofs are within noise of the baseline |

Both proofs that are not closed have a sum as a denominator, `1 + 1` and `y - x`. The normal form distributes the sum, so no atom is left to cancel against its inverse.

## Design

1. **Where it lives.** Add a `ring` case to `Feijoa/Frontend/V2/Tactic.lean`, beside `rewrite`, with the spike's normalizer ported from Python and the corpus as its tests. No change is needed in `Validate`, `Binding` or the kernel.
2. **Which ring.** Feijoa has no instance arguments ([ADR-19](../decisions.md#adr-19-explicit-structures-first-instance-search-gated-on-the-algebra-tower)), so the tactic takes the structure explicitly, as in `ring iscommutativering_Q`. It reads the lemma basis from the record's fields, which provide the same laws for any commutative ring: `Int` and `Q` now, and the cuts if `lib/` widens. The spike names `Q`'s lemmas directly; the basis is the same up to renaming.
3. **Fields.** Inverse atoms cancel under hypotheses passed to the tactic. A compound denominator needs a clearing step first: multiply both sides by `t`, prove that identity, and conclude with `intdom_mult_cancel_r` from `lib/Hierarchy/Ring.fj`. Two corpus identities need this; the spike does not build it.
4. **Proof size.** The terms are long because every lemma application repeats its subterms in full, and because of the padding `* one_Q` and `+ zero_Q`. The cheap reductions are to drop the padding for one-element products and sums, and to skip subterms already in normal form. Size matters for the `.fjc` cache and for `--emit-v1` output, not for check time, which these measurements put at about 36 ms an identity.
5. **Reflection, not now.** A reflective `ring` would prove an identity by evaluating a normalizer on a syntax tree, with a proof term of constant size. Feijoa has no user-defined inductive types ([vision.md](../vision.md)), so the syntax tree would have to be encoded in `List` and `Sum`, and the soundness proof written over that encoding. The rewriting design closes the corpus without it.
6. **Numerals.** Coefficients stay as repeated monomials, so `x + x` is two terms, and `of_nat n` is an atom. No corpus identity needs coefficient arithmetic beyond Quince's `Q_two = 1 + 1`.

Whether `lib/` widens into the Dedekind reals stays the stage-3 review's hold. This note prices the ring and field part of that widening: a tactic port with no trusted-base change. The `linarith` part is not priced here.
