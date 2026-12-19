# 2026-12-19 — Spike: the Substitutions Without `MonadTick`, Measured (#367)

- **Change (spike, not merged):** commit `73b0e43ccd163b7e4fffcd0fd0a3e696bcf059c2` on branch `claude/subst-retire-spike`, built on `main` at `e89de2e`. It is the first parent of the commit that adds this entry, which reverts it. It makes the ten remaining `MonadTick` sources in `Feijoa/Syntax/FastSubst/Defs.lean` (`Cof.dshiftAt`, `{Ty,Tm}.shiftDT`, `{Cof,Ty,Tm}.dsubstFastAt`, `shiftTerm`, `FastTSub.applyVar`, `{Ty,Tm}.tsubstFastAt`) plain structural recursion under their production names. It also deletes:
  - `Feijoa/Cost/{Steps,Subst,Tick}.lean` and `Feijoa/Syntax/Tick.lean`;
  - the twelve `_cost`/`_val` pins in `Feijoa/Audit.lean` and `REQUIRED_THEOREMS`;
  - the counted-function and one-definition checks in `tools/EnvAudit.lean`, with their fixtures in `FeijoaTests/AuditFixtures.lean` and their cases in `scripts/test-verify-gates.sh`.

  The other checks of `feijoa-audit` are unchanged. The ten functions were already strict cost roots, so they are still checked for `0` forbidden constants and `0` `pap`.
- **Lines:** 1,073 added and 6,471 deleted, a net 5,398 fewer lines. Of these, 4,639 are under `Feijoa/`: `FastSubst/Defs.lean` goes from 1,553 to 1,110 lines, `FastSubst/Sound.lean` from 3,028 to 1,740, the four deleted files had 2,811 and the pins 97. The other 759 are audit tooling: `tools/EnvAudit.lean` goes from 1,394 to 1,029, `AuditFixtures.lean` from 555 to 241, and the gate scripts lose 80.
- **The `rfl` equation lemmas:** they go. `Sound.lean` loses 272 theorems (360 → 88). 271 of them are per-constructor `rfl` equations of the shift and the substitutions, and the other is `shiftTerm_run`. Their uses become `dsimp only [Tm.shiftDT, …]` on the definitions, which Lean now unfolds through its own equation lemmas within the default heartbeats. One, `Cof.dshiftAt_call`, was left in place by the script and could go the same way. No other proof changed.
- **Proofs:** all 283 `#print axioms` lines that both trees print are identical. The twelve removed pins all printed `[propext, Quot.sound]`. The headline count goes from `236/236` (`213` strict) to `224/224` (`201` strict). `bash scripts/verify.sh` passes on the spike, all seven gates.
- **Audit:** on `main`, `strict 77 roots (1125 constants, 0 forbidden; 201 IR declarations, 0 pap, 1 pinned ap) … counted 10 functions (492 callees checked; …)`. On the spike, `strict 77 roots (1112 constants, 0 forbidden; 194 IR declarations, 0 pap, 1 pinned ap)`, with no counted line. The kernel roots and the four ratchets are unchanged at `0`.
- **Compiled code:** `FastSubst/Defs.c` goes from 38,923 to 14,047 lines. The five `FastSubst` C files go from 48,549 to 23,673 lines, and `Syntax/Tick.c` (46 lines) goes. The `feijoa` binary grows by 10,984 bytes, from 14,102,672 to 14,113,656 (+0.08%).
- **Build time (4-core cloud machine, one clean `lake build Feijoa feijoa FeijoaCost FeijoaAudit` each, run one after the other):** `main` took 1,487 s wall and 3,559 s user, the spike 1,453 s wall and 3,525 s user. One run each, so the 34 s difference (2%) is within the spread. The affected modules' own times in those logs:

  | Module | `main` | spike |
  |---|---:|---:|
  | `FastSubst.Defs` (elaboration, C compile) | 5.1 s, 14 s | 3.0 s, 4.7 s |
  | `FastSubst.Sound` | 17 s | 15 s |
  | `Cost.Steps`, `Cost.Subst`, `Cost.Tick` | 30 s, 14 s, 0.4 s | deleted |
  | Total | 81 s | 23 s |

- **Run time:** `feijoa check --root lib lib/Lib.fj`, 7 alternating runs: `main` median 6.10 s (5.36–7.19 s), spike 5.59 s (4.81–6.98 s). The ranges overlap, and the output is identical. `--stats --json` reports 150,773,893 allocations on `main` and 150,773,941 on the spike.
- **The `[#125]` ladders:** every ladder in `tests/boundaries.sh` gives identical allocation counts at N, 2N and 4N on both binaries, and all pass. That covers `#97`, `#98`, `#249`, D17, D18, `#301h`, `#301s/#152`, `#258` and the extraction ladders for arity and `Q`. For example, `#97` gives 89,970, 324,394 and 1,400,218 on both.
- **The guarantee lost:** `{Ty,Tm}.tsubstFastAtM_cost_le` bounds the work by `size * (weight + 1)`. It is the only check that a substituted term is shifted once where it lands, and not once per binder above it (D17's second cause). The exact counts of the shift and the dimension substitution (`size + cofSize`) also go. What remains does not cover it:
  - `shiftDT_size_eq` and `tsubstFast_size_le` bound the output, and per-binder shifting gives the same output.
  - The strict-root audit sees first-order code either way.
  - The three `shiftTerm_*` lemmas, still proved by `rfl`, do pin `shiftTerm` to one `shiftDT` call. Nothing pins that `tsubstFastAt` carries `td` down instead of shifting the substitution at each binder.

  To test the ladders, a throwaway build of the spike made `shiftTerm` shift one binder at a time (`@[implemented_by]`, which the hygiene gate rejects, so this build was never committed). Under `td` binders that costs `td` passes over the substituted term instead of one. All ten ladders still pass. Their counts stay within 0.25% of the spike's (`#249` moves most; `#97` at 4N gives 1,400,410 instead of 1,400,218), and six ladders do not move at all. `lib/Lib.fj` gains 43,757 allocations (+0.03%).

  Two workloads written to substitute a term of size n under n binders gave identical counts with and without the plant at n = 16 to 400. One was a dependent function applied to an argument, the other a β-redex compared by conversion. So the kernel does not reach `tsubstFastAt` under deep binders on these shapes, and today the defect would be both unguarded and nearly invisible.
- **Replay:** `git fetch origin 73b0e43ccd163b7e4fffcd0fd0a3e696bcf059c2 && git worktree add ../spike 73b0e43`, then `lake build Feijoa feijoa FeijoaCost FeijoaAudit && bash scripts/verify.sh` in it. Build `main` (`e89de2e`) the same way, and from the spike tree run `python3 scripts/measure-subst-spike.py <main>/.lake/build/bin/feijoa .lake/build/bin/feijoa /tmp/m 7`. It prints the ladders, the `Lib.fj` timings and the allocation counts. Diff the sorted `lake env lean Feijoa/Audit.lean` output of the two trees for the axiom lines, and use `wc -l .lake/build/ir/Feijoa/Syntax/FastSubst/*.c` for the C sizes.
