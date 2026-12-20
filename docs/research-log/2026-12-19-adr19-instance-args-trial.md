# 2026-12-19 — ADR-19 Trial: Restricted Instance Arguments on lib/Hierarchy (#350)

- **Change:** none to the validator, the kernel or `lib/`. The spike `Feijoa/Experiments/InstanceArgs/` rewrites `Hierarchy.Ring`, `Hierarchy.OrderedRing` and `Hierarchy.OrderedField` in the form of [design/instance-args.md](../design/instance-args.md). The rewrite uses instance binders `[R : C …]`, methods, two `instance def`s and one explicit `{{…}}`. `instargs.py` stands in for the elaborator. It inserts a named hole at each instance slot and reads each hole's goal from the warm LSP daemon (`tools/feijoa-lsp-ctl.py goals --json`). It fills a hole when the first non-empty candidate tier has one match. It repeats until no hole is left, then checks the result with `feijoa check`. The search runs outside Feijoa and is not trusted; `feijoa check` checks what it writes.
- **Result:** every slot is resolved, and all of `lib/` checks over the three resolved modules: `ok`, 1,264 declarations, none with assumptions. Every statement of the emitted `V1` is identical to the original's (52/52, 46/46, 14/14). Some bodies differ (47/52, 36/46, 1/14), because the search reaches a law by another projection chain than the one the original wrote.

| Module | Rocq lines | Code lines before → after | Per Rocq line | Characters | Lemma applications with a path | Multi-hop field projections | All hierarchy paths |
| --- | ---: | --- | --- | --- | --- | --- | --- |
| `Ring` | 176 | 248 → 245 | 1.41 → 1.39 | 9,953 → 9,552 | 9/14 → 0/14 | 14/56 → 6/56 | 38 → 22 |
| `OrderedRing` | 165 | 228 → 217 | 1.38 → 1.32 | 11,762 → 11,084 | 3/12 → 1/12 | 17/70 → 4/69 | 35 → 20 |
| `OrderedField` | 96 | 144 → 113 | 1.50 → 1.18 | 6,523 → 4,922 | 4/20 → 0/20 | 14/42 → 0/33 | 23 → 0 |
| **Total** | **437** | **620 → 575** | **1.42 → 1.32** | **28,238 → 25,558** | **16/46 → 1/46** | **45/168 → 10/158** | **96 → 42** |

- **Definitions:**
  - Code lines exclude blank and comment lines.
  - Rocq lines are [M12.2's](../experiments/m12-2-algebra-tower.md) table 1.
  - A *lemma application* is a call to a declaration whose first explicit binder is a class. It *carries a path* when that argument is not a bare name.
  - A *multi-hop field projection* is a dot chain of two or more fields ending at a class field. A method call counts as a projection without a path.
  - *All hierarchy paths* counts every dot chain that crosses a structure: two or more hops, or one hop to a parent or class-typed field.
  - M12.2's counter was not kept, and these definitions are narrower: M12.2 also counted structure arguments outside the first explicit position. For these files M12.2 reported 17/23, 10/19 and 4/20 lemma applications with a path.
- **Where the 42 remaining paths are:**
  - 35 are in `ishprop_*` proofs, which take two hypotheses `p q` of one class, so the search may choose neither.
  - 2 are `Bool` constructor arguments.
  - 3 are `D.ring_plus_group.sg_set`: `isSet A` does not say which of the ring's two semigroups is meant, and two candidates match.
  - 2 are one-hop class fields passed to a constructor inside an `instance def`.

  Outside the `ishprop_*` proofs and the `Bool` constructors, paths fall from 59 to 5.
- **Search:**
  - 91 slots were resolved: 90 in tier 1 (hypotheses and their parent projections) and 1 in tier 3 (`iscommutativemonoid_mult_iscommutativering C`).
  - 2 slots in `OrderedRing` matched only up to conversion. Their goal index was `of_nat plus z o 0`, not `z`, so the script asks the checker whether each candidate fits.
  - It took one round per module, two for `OrderedRing`.
  - Under "exactly one candidate", 2 slots in `OrderedField.inv_pos` are a diamond: the two `IsRing` candidates come through `ordered_field_decfield` and `ordered_field_strict_ordered_ring` and have one type. Allowing overlap among equal types resolves them.
- **Run time (`feijoa check --root <lib> <module>`, best of 3, original / resolved):** `Ring` 0.178 / 0.165 s, `OrderedRing` 0.469 / 0.407 s, `OrderedField` 0.506 / 0.525 s. The runs show no difference beyond run-to-run spread.
- **Found on the way:** on `main` at `5be7bd1`, `feijoa check --goals` rejects `lib/Foundations/Naturals.fj` with `NON_STRUCTURAL_RECURSION` at `sub`, which batch `feijoa check` and the LSP accept. The goal pass `inspectV2DeclGoalsCore` (`Feijoa/Frontend/V2/Elab.lean`) differs from batch elaboration on a nested recursive `match`. A module holding only `def g (n m : Nat) : Nat := match n with | zero => zero | succ k => match m with | zero => succ k | succ j => g k j end end` reproduces it: `feijoa check` prints `ok` and `feijoa check --goals` exits 1. The spike therefore reads goals from the LSP daemon. This is not part of #350.
- **Conclusion:** the trial meets neither of the owner's stop conditions (#350, 2026-12-18): it needs no kernel change, and the path share moves from 34.8% to 2.2% of lemma applications and from 96 to 42 paths in all. The recommendation and the validator change are in [design/instance-args.md](../design/instance-args.md).
- **Replay:** from the repository root, after `lake build`, run `python3 Feijoa/Experiments/InstanceArgs/instargs.py DIR` for any scratch directory `DIR`. It copies `lib/` to `DIR/lib`, resolves the three modules in strict mode and then with overlap among equal types, and checks the result and `DIR/lib/Lib.fj`. It then prints the tables above; a run takes about 25 s. The spike is in the tree at `dd98d86`, the commit that closes #350; #403 deleted it.
