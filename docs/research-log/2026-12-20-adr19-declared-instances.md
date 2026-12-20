# 2026-12-20 — ADR-19 Stage 3: Declared Instances Through the Real Elaborator (#385)

- **Change:** rule 4 and tiers 2 and 3 of rule 5 of [design/instance-args.md](../design/instance-args.md). `instance def` sets `V2Decl.isInstance` and `V2MetaEntry.isInstance`, and `instance` is a `V2` keyword. When no tier-1 candidate matches a slot, the elaborator's search tries the declared instances without instance binders (tier 2), then those with, each premise filled with a tier-1 candidate of its class (tier 3, one level), each with its parent projections. The validator's `V2InstFill` gains the case `inst`. The spike `Feijoa/Experiments/InstanceArgs/` is deleted: its three modules are now `tests/instance-args/Hierarchy/{Ring,OrderedRing,OrderedField}.fj`, byte for byte, and the elaborator replaces `instargs.py`.
- **Proofs:** `checkV2InstFill_sound` keeps its statement and covers the new case through `peelInstApp_sound` and `instArgsOk_sound`. `#print axioms`: `checkV2InstFill_sound` and `peelInstApp_sound` `[propext]`; `checkV2CharModules_sound` `[propext, Quot.sound]`.
- **Result:** the spike's three modules check through `feijoa check` unchanged. They import `Monoid` and `Group`, ported in `tests/instance-args/Hierarchy/` to take their class arguments as instance binders. Their conversions `iscommutativemonoid_isabgroup` and `iscommutativesemigroup_iscommutativemonoid`, and the example `isabgroup_xorb`, are declared instances. Every emitted `V1` statement equals the original's:

| Module | Statements equal | Bodies differing from the original (spike) | Fills with a declared instance | Check s, original / ported |
| --- | --- | --- | --- | --- |
| `Ring` | 52/52 | 1/52 (47/52) | 1, tier 3 | 0.150 / 0.206 |
| `OrderedRing` | 46/46 | 3/46 (36/46) | 0 | 0.376 / 0.588 |
| `OrderedField` | 14/14 | 8/14 (1/14) | 0 | 0.454 / 1.217 |
| `Monoid` (port) | 42/42 | 0/42 | 0 | 0.070 / 0.068 |
| `Group` (port) | 18/18 | 2/18 | 2: one tier 2, one tier 3 | 0.098 / 0.123 |

- **Definitions:**
  - A body differs when the text of its emitted `V1` differs from the original module's.
  - Fills with a declared instance are the uses, in emitted bodies, of an `instance def` that the search wrote, which it writes with the module name.
  - Check times are `feijoa check --root <lib> <module>`, best of 3, each module and its imports checked cold.
- **Code size and paths:** the three files are the spike's, so its table holds: 620 → 575 code lines, 1.42 → 1.32 per Rocq line, 96 → 42 hierarchy paths. The one tier-3 fill is `iscommutativemonoid_mult_iscommutativering C` in `cring_mult_interchange`, the fill the spike found.
- **Bodies:** fewer bodies differ from the original than in the spike, because the elaborator takes a shortest path first, which is usually the path the original wrote.
- **Run time:** the ported modules check slower than the originals; `OrderedField` takes 2.7 times as long. Stage 3 does not cause this. On `main` at `89b0567` (stage 2), the same stage-2 fixtures check in 1.240 s for `OrderedField`, 0.565 s for `OrderedRing` and 0.204 s for `Ring`; this branch takes 1.264, 0.560 and 0.184 s on them. The spike reported no difference because it timed the resolved `.fj`, not the search. The corpus (`scripts/compare-builds.py`, one repetition) checks 76/76 files with the same verdicts and `V1` as `main`, in 49.21 s against 49.31 s.
- **Not shown:** the spike checked all of `lib/` over its resolved modules. Here only the seven ported modules are checked. Other `lib/` modules, for example `Hierarchy.RingTactic`, still pass a group explicitly and would need porting before `Monoid` and `Group` change in `lib/`.
- **Found on the way:** a one-field structure is its field's type, which may be a `Pi`. Walking a declared instance's binder telescope with `whnf` alone unfolded such a class and read the field's binder as an explicit one, so the instance never matched. The walk now stops at the folded class first (`instApplyPremises`). `FeijoaTests/V2/InstanceDeclared.lean` covers tier 2 with a one-field class.
- **Replay:** from the repository root, after `lake build`, run `python3 tests/instance-args/check.py` for the statements. For the other columns, copy `lib/` to a scratch `L`, copy `tests/instance-args/Hierarchy/*.fj` into `L/Hierarchy/`, and compare `feijoa check --emit-v1` of each module under `--root lib` and `--root L`. Time the same two checks. The `main` baseline is a build of `89b0567` checked over its own `tests/instance-args/Hierarchy/*.fj`.
