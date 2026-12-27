# Linear arithmetic automation (`linarith`)

Design note (2026-12-16, issue #313) for [PLAN.md](../../PLAN.md) "Immediate next step" item 3. It prices a `linarith` tactic the way [ring-automation.md](ring-automation.md) priced `ring`. `linarith` accounts for 122 of the 169 automation calls in the 28 Quince files the [stage-3 review](../experiments/stage-3-review.md) scopes. This note does not build the tactic, and it leaves the review's hold on widening `lib/` into the Dedekind reals in place.

- **Status (2026-12-16, issue #316):** step 1 is built. With the generator unchanged, the four goals that took minutes now check in 1.31 to 1.75 s per file, against a 1.00 s baseline. That is below the 2 s threshold under [What would change this](#what-would-change-this), so the two-step recommendation holds ([measurements](../research-log.md#2026-12-16--issue-316-integer-coefficients-in-ring)).
- **Status (2026-12-17, issue #324):** step 2 is built. `linarith OF` (`Feijoa/Frontend/Surface/Linarith.lean`, the `linarith` case of `Tactic.lean`) applies the lemmas of [lib/Hierarchy/LinarithTactic.fj](../../lib/Hierarchy/LinarithTactic.fj), which include the generic forms of the lemmas [listed below](#order-lemmas-lib-lacks). It proves all 138 corpus goals ([examples/surface/LinarithCorpus.fj](../../examples/surface/LinarithCorpus.fj)) and `CutsApprox.v:37`, with no change under `Feijoa/Kernel/` or to the validator. A file with one goal takes at most 2.14 s against a 1.04 s baseline, and the corpus takes 23.0 s as one module against the spike's 14.0 s ([measurements](../research-log.md#2026-12-17--issue-324-the-linarith-tactic-against-the-spike)). **Choice:** the tactic uses every hypothesis in scope that is `lt a b`, `le a b` or `Path A a b` over the carrier, and also the terms written after the field (`linarith OF, e1, ..., ek`). The corpus supports this: a certificate uses at most 4 of up to 30 listed hypotheses, and the search over all of them is cheap. An equation goal is proved as two inequalities. A field fact is cleared by `lintac_inv_rel` rather than a `ring F` call per fact.
- **Replay:** the spike was removed by #324. It is in `Feijoa/Experiments/Linarith/` at commit `db7a20f` (`git checkout db7a20f -- Feijoa/Experiments/Linarith` restores it). From the repository root, after `lake build`, run `python3 Feijoa/Experiments/Linarith/linarith_spike.py Feijoa/Experiments/Linarith/corpus.txt DIR` for any scratch directory `DIR`. It writes `DIR/G001.fj` to `DIR/G138.fj`, checks each with `.lake/build/bin/feijoa check --root lib --root Feijoa/Experiments/Linarith` under a 60 s limit (`--timeout=S` changes the limit), and prints one line per goal. It then checks `DIR/LinAll.fj` (every closed goal) and `DIR/LinBase.fj` (the imports alone), taking the best of three runs of each. A full run takes about 5 minutes on 4 cores. `.lake/build/bin/feijoa check --root lib --root Feijoa/Experiments/Linarith Feijoa/Experiments/Linarith/CutsApprox37.fj` checks the denominator example below.

## Recommendation

**Build it in two steps.**

1. **Coefficients in `ring`.** Give `ring`'s normal form integer coefficients ([ring note design point 6](ring-automation.md#design)), so that `8 * x` is one monomial rather than eight copies of `x`.
2. **The tactic.** Build `linarith` as a tactic that searches for a certificate outside the trusted base and emits an ordinary proof term for the kernel to check.

The spike finds a certificate for all 138 corpus goals with every non-arithmetic subterm kept as an opaque atom. `feijoa check --root lib` accepts 134 of the proofs within 60 s each, all with `assumptions: []`. The other four do check, but take minutes each, because their final ring identity has 126 to 198 monomial copies and only 4 to 6 distinct monomials. Step 1 removes that cost.

Like `ring`, the tactic needs no validator rule and no proof about itself. Its one trusted change is a parser keyword, since a `by` block is allowed only in a `theorem` or `opaque` body ([ring note](ring-automation.md#recommendation)). The goals inside `Defined` proofs need the same workaround `ring` uses there: prove a separate `theorem` and cite it.

## The corpus

`corpus.txt` is the first comment of issue #313. It gives the hypotheses and goal at each of the 122 `linarith` calls, as Rocq printed them at Quince `b351c18`: 138 goals and 556 hypothesis lines. The spike reads the text as follows:

- `(e; ep).1` is `e`, as the issue says.
- `Q_two` is `1 + 1`, and a numeral `n` is `1 + ... + 1`.
- `a - b` is `a + -b`, `a / b` is `a * / b`, and `/ b` is `inv_Q b`.
- Every other application is an atom: `of_nat m`, `of_nat j.+1`, `e.1`, `box_a B`, `Q_max (- a) (a + 1)`, `cof_of_Q q1`, `qpos_plus d (d'; dp)`.

Each goal becomes one `.fj` theorem over `lib/`'s `Q`. It quantifies over the atoms and takes every listed hypothesis, so its statement is at least as strong as the Quince goal.

| Feature | Goals |
| --- | ---: |
| Goal `Empty` (contradictory hypotheses) | 16 |
| Closed goal, no atom (`1 / 2 * (3 / 2) < 1`) | 13 |
| A product of atoms, used as one atom (`s * t`, `e * My`) | 29 |
| A numeral denominator (`e / 2`, `(r - q) / 8`) | 36 |
| The inverse of an atom (`δ / K`, `/ a`) | 6 |
| An applied atom (`of_nat m`, `box_c B`, `Q_max …`) | 37 |

**No goal needs more than opaque atoms.** No certificate uses `of_nat j.+1 = of_nat j + 1`, the definition of `Q_max`, or the pairing behind `e.1`. A certificate never uses more than 4 hypotheses, although `CutsBoxDecide.v:101` lists 30. By number of hypotheses used, the goals split as follows: 0 for 19 goals, 1 for 77, 2 for 25, 3 for 15 and 4 for 2.

## The spike

`linarith_spike.py` is an untrusted generator, and `feijoa check` is the only judge.

1. **Polynomials.** It reads each hypothesis and the negated goal as a polynomial over the atoms. For each monomial `M` with a numeral inverse `inv_Q N`, it adds the field fact `N * M - M' = 0`, where `M'` is `M` without that factor.
2. **Certificate search.** An exact rational simplex (Phase I, Bland's rule) finds non-negative multipliers whose combination is a non-positive constant and strict somewhere. This is the linear Positivstellensatz certificate that Fourier–Motzkin elimination would also find. For all 138 goals the search takes 0.27 s in total.
3. **Proof.** The multipliers are scaled to integers and the generator prints a proof:
   - each hypothesis `a < b` becomes `0 < b - a` (`sub_pos_of_lt`), and `≤` or `=` becomes `0 ≤ b - a`;
   - each is scaled by its multiplier;
   - the scaled terms are summed (`lin_pos_pos` and the other sum lemmas);
   - the sum is carried along one identity, `sum = G * (s - t) + Σ μ_j * fact_j`, to `0 < G * (s - t)`. A goal `Empty` instead reaches a closed constant whose sign the kernel evaluates;
   - `G` is cancelled (`lin_pos_of_mul_pos`), and `lt_of_sub_pos` gives `t < s`.
4. **Closed goals.** A goal with no atom is proved as `<i> true`, because `lt_Q a b` is `Q_ltb a b = true` and the kernel evaluates `Q_ltb` on closed terms. With `--no-eval` the certificate path closes the same 13 goals, each file checking in 1.0 to 7.6 s with the baseline included.

**The last step is an identity.** As the issue asks, `ring` proves it. `ring iscommutativering_Q` proves the main identity, with each `inv_Q N` passed in as a variable. `ring isdecfield_Q, lin_ne_N` proves each field fact `N * (M * inv_Q N) + -M' = 0`, where `lin_ne_N : N = 0 -> Empty` comes from `ne_of_lt` and an evaluated `0 < N`. Running `ring F, h` on the whole identity cannot work. It cancels `inv_Q t` against `t` only inside one monomial, and a certificate needs `e * inv_Q 2 + e * inv_Q 2 = e`, which crosses monomials: the `CutsApprox.v:37` failure in the ring note.

### Measurements

Each time is the best of three wall-clock runs of `.lake/build/bin/feijoa check --root lib --root Feijoa/Experiments/Linarith` on one 4-core machine. The baseline is the module with the same imports and no goals. It re-checks the imported `lib/` modules and `LinarithLemmas` and takes 0.97 to 1.00 s.

| Measure | Result |
| --- | --- |
| Certificates found | 138 of 138 |
| Checked within 60 s | 134: 121 by certificate, 13 by evaluation |
| Checked only without the limit | `CutsConstructiveReals.v:173`, `:174`, `:176`, `:177`: 236 s, 301 s, 617 s and 144 s (one run each, four at once on 4 cores), all `ok` |
| Proof size, certificates | 314 to 4,650 characters, median 775, 133,503 in total |
| Proof size, evaluation | 63 to 183 characters |
| Check time, 93 goals with no inverse | 4.38 s against 0.98 s: 3.4 s, about 37 ms a goal |
| Check time, 28 goals with an inverse | 26.81 s against 0.98 s: 25.8 s, about 0.92 s a goal |
| Check time, 13 closed goals | 1.01 s against 0.98 s: within noise |
| All 134 in one module | 30.75 s against 0.97 s |

**Cost roughly follows the monomial copies of the last identity.** Count the monomials each side of the main identity expands to when a coefficient `n` is `n` copies. Over the 125 certificates with such an identity, the median is 6 copies and 3 distinct monomials. The times below are per file, baseline included.

- The 93 goals with no inverse have 2 to 18 copies and take 0.95 to 1.28 s.
- 24 of the 32 goals with an inverse also have 18 copies or fewer and take 0.97 to 1.64 s.
- `CutsConstructiveReals.v:118` and `:120` have 36 copies and take 6.7 to 7.7 s.
- `:140` and `:149` have 44 copies and take 3.6 s.
- The four goals that run out of time have 126 to 198 copies and 4 to 6 distinct monomials. The certificate for `:174` scales the goal by 8 and adds the field facts for `8` and `4` with multipliers 5 and 3. `ring` expands each of these products into that many copies of a monomial such as `e.1 * inv_Q 8`, and each copy is a separate monomial for its normalizer.

Checked alone, the main identity of `:174` takes 271 s and its two field facts take 0.05 s. With integer coefficients each of these four identities has at most 6 monomials. The estimate was that they would then check like the goals that take 1.0 to 1.6 s. Measured after #316, the files take 1.31 to 1.75 s.

## Clearing a denominator

**This comes with this design.** A numeral denominator is cleared by the same field fact that `linarith` uses for every `e / N`. `CutsApprox37.fj` proves `CutsApprox.v:37`, `e / (1 + 1) + e / (1 + 1) = e`, the identity #302 left open:

1. `ring iscommutativering_Q` proves `e * w + e * w = (1 + 1) * (e * w)`, where `w` stands for `inv_Q (1 + 1)`.
2. `ring isdecfield_Q, lin_ne_2` proves `(1 + 1) * (e * inv_Q (1 + 1)) = e`.

All four declarations check with `assumptions: []`. A compound denominator that is not a numeral, such as `/ (y - x)`, still needs `ring`'s own step from #302. The corpus has none: its only non-numeral inverses are `inv_Q K` and `inv_Q a`, and both stay atoms.

## Order lemmas `lib/` lacks

`LinarithLemmas.fj` proves them at `Q`. Every declaration has `assumptions: []`. `lib/` already has `sub_pos_of_lt`, `lt_of_sub_pos`, `plus_pos_nonneg`, `plus_nonneg_pos`, `ordered_ring_plus_nonneg`, `strict_ordered_ring_mult_pos`, `mult_pos_nonneg`, `le_lt_dec`, `strict_ordered_ring_lt_not_le` and `ne_of_lt` ([OrderedRing.fj](../../lib/Hierarchy/OrderedRing.fj), [OrderedField.fj](../../lib/Hierarchy/OrderedField.fj)). Missing, as generic lemmas over an ordered field:

| Spike lemma | Statement |
| --- | --- |
| `lin_sub_nonneg`, `lin_sub_nonneg_eq` | `x ≤ y → 0 ≤ y - x`, and the same from `x = y` |
| `lin_le_of_sub_nonneg` | `0 ≤ y - x → x ≤ y` |
| `lin_pos_pos` | `0 < x → 0 < y → 0 < x + y` |
| `lin_mul_le_l` | `0 < k → x ≤ y → k * x ≤ k * y`. `lib/` has only the strict form |
| `lin_pos_of_mul_pos`, `lin_nonneg_of_mul_nonneg` | `0 < k → 0 < k * x → 0 < x`, and the same with `≤` |

The tactic would take its ordered field explicitly, as `linarith OF` with `OF : IsOrderedField ...` ([ADR-19](../decisions.md#adr-19-explicit-structures-first-instance-search-gated-on-the-algebra-tower)). Its lemma module would sit beside `Hierarchy.RingTactic`. Over an abstract ordered field, `<i> true` cannot decide a closed goal, so those 13 goals would take the certificate path.

## What would change this

- A goal that needs an atom unfolded. None of the 138 does, but other Quince files may.
- A goal that needs case analysis on `Q_max` or `Q_min`. `linarith` does no case analysis, and every corpus goal that mentions them lists the bound hypotheses it needs.
- If step 1 leaves the four goals above about 2 s, the recommendation changes from building in two steps to building with a reflective certificate check ([ring note point 5](ring-automation.md#design)).
