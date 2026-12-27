# Ring and field automation

Design note (2026-12-12) for [PLAN.md](../../PLAN.md) "Immediate next step" item 3. The [stage-3 review](../experiments/stage-3-review.md) names ring and field automation as one of three prerequisites for widening `lib/` into Dedekind reals, and says a ring tactic alone is insufficient.

- **Status (2026-12-16, issue #302):** commutative-ring identities are built: the `ring C` tactic (`Feijoa/Frontend/Surface/RingNorm.lean`, the `ring` case of `Tactic.lean`) over the lemmas of [lib/Hierarchy/RingTactic.fj](../../lib/Hierarchy/RingTactic.fj), with design points 1, 2 and 4. All 33 `cring_paths` identities close ([measurements](../research-log.md#2026-12-16--issue-302-the-ring-tactic-against-the-spike)). Field identities (point 3) are built as `ring F, h1, ..., hk` over [lib/Hierarchy/FieldTactic.fj](../../lib/Hierarchy/FieldTactic.fj), with the first of the two steps below for a compound denominator: 12 of the 13 `cfield_paths` identities close, including `ArchimedeanRationals.v:119` ([measurements](../research-log.md#2026-12-16--issue-302-field-identities-under-non-zero-hypotheses)). `CutsApprox.v:37` needs the second step, clearing the denominator, which `ring` does not do; `linarith OF` proves it (#324, [linarith note](linarith.md)).
- **Status (2026-12-16, issue #316):** design point 6 is revised: the normal form has integer coefficients, so `8 * x` is one monomial ([measurements](../research-log.md#2026-12-16--issue-316-integer-coefficients-in-ring)).
- **Replay:** the spike is in `Feijoa/Experiments/RingPaths/` as of the commit that adds this note. Run `python3 Feijoa/Experiments/RingPaths/ring_paths.py Feijoa/Experiments/RingPaths/corpus.txt > DIR/RingPaths.fj` for any scratch directory `DIR`, then `.bazel/bin/bin/feijoa check --root lib DIR/RingPaths.fj`. The generator prints which identities it closed and the size of each proof on standard error. `.bazel/bin/bin/feijoa check --root lib Feijoa/Experiments/RingPaths/RingPathsHand.fj` checks the two hand proofs compared below.

## Recommendation

Build `ring` as a tactic that emits an ordinary proof term: a chain of `trans`, `sym` and `ap` over the ring and field lemmas `lib/` already proves. A spike of that design closes 44 of the 46 ring and field identities transcribed from the Quince files the stage-3 review scopes. Checking its 44 proofs takes 1.59 s over a baseline, about 36 ms a proof.

The proof term is untrusted: the verified kernel checks it. A `by { ... }` block is allowed only in a `theorem` or `opaque` body, where the verified validator checks the statement and the kernel checks the proof ([elaborator.md](elaborator.md)), so the tactic needs no validator rule and no proof about itself. Its one change to trusted code is in the parser: `parseSurfaceTactic` gains the keyword, and `parseSurfaceChars` is in the surface trusted base.

Twelve of the calls sit inside `Defined` proofs: the cut constructions in `CutsAdd.v`, and `CutsInv.v:142`. `lib/` ports `Defined` as a transparent `def`, which rejects a `by` block (`TACTIC_IN_TRANSPARENT_DEF`). At those sites `ring` proves a separate `theorem`, and the `def` cites it.

## What the Dedekind reals need

The stage-3 review scopes the widening as 28 Quince files: `Numbers/Cuts*.v`, `RationalsArchimedean.v`, `ArchimedeanRationals.v`, `ConstructiveReals.v` and `Reals/Dedekind.v`. At Quince `b351c18`, `grep -o '\b<tactic>\b'` over those files gives 36, 13 and 124 matches, against the review's 36, 13 and 125. Four of the matches are inside Rocq comments, so with `(* … *)` removed first the calls are:

| Tactic | Calls | In scope here |
| --- | ---: | --- |
| `cring_paths` (commutative-ring identities) | 35 | yes |
| `cfield_paths` (field identities with non-zero side conditions) | 12 | yes |
| `linarith` (linear arithmetic over `Q`) | 122 | no |

Ring and field automation is therefore 47 of the 169 calls, and `linarith` is the larger need. A Feijoa `linarith` could check a certificate: scale the hypotheses by non-negative rational constants, add them, and show the sum equals the goal's difference. That last identity has numeral coefficients, so `ring` proves it only once it has the coefficient arithmetic design point 6 leaves out, and some `linarith` goals divide by `Q_two`, the denominator the spike cannot clear (design point 3). Quince's own `linarith` searches for no certificate and does not call `cring_paths` (its `Linarith.v` header), so building `linarith` on `ring` is a design option here, not how Quince does it.

## The corpus

[`corpus.txt`](../../Feijoa/Experiments/RingPaths/corpus.txt) lists one identity per goal that a call closes, named by file and line. It holds 46 identities from 43 of the 47 calls; a call can close two goals.

- 27 identities are written in the source: a typed hole `(_ : x = y)`, an `assert`, a `change` or a lemma statement, possibly after unfolding a local `set` or `cbn [of_nat]`.
- 19 are reconstructed from the surrounding proof: the goal after the `rewrite` the call follows, the endpoint a `transport` needs, or the statement a lemma use leaves.
- Four calls are not transcribed. Two prove identities on fraction representatives after `frac_simpl`, and two are over `Int` with one side left to unification as `_`.

Every identity is checked at `lib/`'s `Q`, including two that Quince states over `Int` and four it states over an abstract ordered field. Quince is not built in this environment, so this note reconstructs those goals from the source text, not from goals Rocq printed.

## The spike

[`ring_paths.py`](../../Feijoa/Experiments/RingPaths/ring_paths.py) normalizes both sides to a sorted sum of signed monomials and records every rewrite as one lemma application. Distribution, sign handling, insertion with cancellation, and sorting under associativity and commutativity each become a lemma application. It prints an ordinary `.fj` theorem whose statement comes from the same parse as its proof, and `feijoa check --root lib` is the only judge.

- **Lemma basis.** It uses `Q_plus_assoc`, `Q_plus_comm`, `Q_plus_0_l`, `Q_plus_0_r`, `Q_plus_neg_l`, `Q_plus_neg_r`, `Q_mult_assoc`, `Q_mult_comm`, `Q_mult_1_l`, `Q_mult_1_r`, `Q_distr_l`, `Q_distr_r`, `Q_mult_0_l`, `Q_neg_mult` and `Q_mult_inv`. Five one-line lemmas instantiate the generic `group_inv_inv`, `group_inv_unit`, `abgroup_inv_op`, `ring_mult_0_r` and `ring_neg_mult_r` at `Q`.
- **Field identities.** `inv_Q t` is an atom that cancels against `t` when the identity's hypotheses include `t = zero_Q -> Empty`.

### Measurements

Each time is the best of three wall-clock runs of `.lake/build/bin/feijoa check --root lib` on one machine. The baseline is the same module with only the five lemmas; it re-checks the 21 imported `lib/` modules on each run.

| Measure | Result |
| --- | --- |
| Identities closed | 44 of 46: all 33 from `cring_paths` calls and 11 of the 13 from `cfield_paths` calls |
| Not closed | `CutsApprox.v:37`, `e / 2 + e / 2 = e` with `2 = 1 + 1`, and `ArchimedeanRationals.v:119`, `/ (y - x) * (y - x) = 1` |
| Proof size | 169 to 8,370 characters, median 2,007 (`cring_paths` 1,906, `cfield_paths` 3,546); 125,249 in total |
| Against a hand proof | `CutsAdd.v:87` (`q - d + d = q`): 2,173 characters against 132 (16×); `CutsBoxDecide.v:67`: 7,049 against 164 (43×) |
| Check time | 2.19 s against a 0.60 s baseline: 1.59 s for 44 proofs, about 36 ms each and 12.7 µs a character |

Check time grows with size. Checked on their own, the ten largest proofs take about 73 ms each and the ten smallest are within noise, at the same rate per character as the whole module.

Both proofs that are not closed have a sum as a denominator, `1 + 1` and `y - x`. The normal form distributes the sum before it looks for an inverse, so no atom is left to cancel.

## Design

1. **Where it lives.** Add a `ring` case to `Feijoa/Frontend/Surface/Tactic.lean`, beside `rewrite`, with the spike's normalizer ported from Python and the corpus as its tests. A new tactic also touches `AST.lean` (the `SurfaceTactic` constructor, and its cases in `anyScoped`, `mapScoped` and `beq`), one case of the `SurfaceTactic.beq_eq` proof in `Feijoa/LSP/BeqSound.lean`, and the keyword in `parseSurfaceTactic`. The validator's named-hole check runs through `anyScoped`. No proof in `Validate`, `Binding` or the kernel names an individual tactic.
2. **Which structures.** Feijoa has no instance arguments ([ADR-19](../decisions.md#adr-19-explicit-structures-first-instance-search-gated-on-the-algebra-tower)), so the tactic takes its structures explicitly. An `IsCommutativeRing` supplies the ring laws as fields, and the five helper lemmas are generic theorems over it in `lib/Hierarchy/`. Inverses need a field structure: `decfield_mult_inv` in `lib/Hierarchy/Field.fj` is the law behind `Q_mult_inv`. The spike names `Q`'s lemmas directly; going through the structures is not measured.
3. **Fields.** Inverse atoms cancel under hypotheses passed to the tactic. A denominator that is a sum needs one of two steps, which the spike does not build:
   - Match a compound `t` against `inv_Q t` before distributing. One `Q_mult_comm` and one `Q_mult_inv` at `t := y - x` close `ArchimedeanRationals.v:119`.
   - Clear the denominator, keeping `t` as an atom while cancelling and expanding it after. With `t` an atom, the spike closes `(e / t + e / t) * t = e + e` and `e + e = e * (1 + 1)`. Instantiating `t := 1 + 1` and cancelling with `intdom_mult_cancel_r` (`lib/Hierarchy/Ring.fj`) then gives `CutsApprox.v:37`.
4. **Proof size.** The terms are long because every lemma application repeats its subterms in full, and because of the padding `* one_Q` and `+ zero_Q`. Since check time grows with size, shrinking them saves checking as well as `--emit-core` output. The cheap reductions are to drop the padding for one-element products and sums, and to skip subterms already in normal form.
5. **Reflection, not now.** A reflective `ring` would prove an identity by evaluating a normalizer on a syntax tree, with a proof term of constant size. Feijoa has no user-defined inductive types ([vision.md](../vision.md)), so the syntax tree would have to be encoded in `List` and `Sum`, and the soundness proof written over that encoding. The rewriting design closes 44 of the 46 identities without it, and the other two need point 3, not reflection.
6. **Numerals.** The 2026-12-12 plan kept coefficients as repeated monomials, since no corpus identity needed more than Quince's `Q_two = 1 + 1`. The `linarith` certificates do need more ([linarith note](linarith.md#measurements)), so since #316 a monomial carries a coefficient. A coefficient `n + 1` is `ringtac_coef plus o n`, which unfolds to `n + 1` copies of `o`, so a numeral `1 + (1 + ...)` in the goal reads as one coefficient. Merging and multiplying monomials apply the `ringtac_scale_*` lemmas of [lib/Hierarchy/RingTactic.fj](../../lib/Hierarchy/RingTactic.fj). Their statements compute indices with `ringtac_cadd` and `ringtac_cmul`, and the checker evaluates those on the literals the proof names. `of_nat n` stays an atom.

Whether `lib/` widens into the Dedekind reals stays the stage-3 review's hold. This note prices the ring and field part of that widening: a tactic port whose only trusted change is a parser keyword. The `linarith` part is not priced here.
