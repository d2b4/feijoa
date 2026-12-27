# 2026-12-27 — The Extractor Doubled an Unreachable Tube at Each Nested `Glue` (#503)

- **Cause:** the one [found in the kernel for #493](2026-12-27-nested-glue-tubes.md). The extractor has its own reducer (`extWhnfTm`) and its own lowering, and both apply the `Glue` rule `comGlueReduct`, which puts its tube into the next composition twice. In a `coe` no face reaches the tube, so nothing evaluates it, but it is still substituted into and doubles with each nested `Glue`.
- **Change:** both places pass `extLiveTube φ u` to the `Glue` rule: `abort` if `φ` cannot hold, otherwise `u` unchanged. `comGlueReduct` and the kernel are as before.
- **Proofs:** the reduction relation `TmRed` has a new constructor, `com_glue_dead`: the `Glue` rule on a face that cannot hold, with `abort` for the tube. `TmRed.sound` proves that it keeps the value and the type, by `com_cong`, `absurd` and `com_glue`, and `TmRed.com_glue_live` proves that the extractor's step is either this one or the old one. The text of `extWhnfTm_red`, `lowerTmWith_sound` and `extractWith_sound` is unchanged, but the relation under their conclusions gained a rule (next bullet). `#print axioms` gives `[propext, Quot.sound]` for all five.
- **Audit:** seven pinned theorems conclude with `BigEval`, `ExtRel` or `ExtRelSh`, which say by which closed steps (`CSteps`) a source term reaches its value. Every `TmRed` step is a closed step, so those steps now include the `Glue` step that drops a tube no face reaches, and the seven say slightly less than before: `extractToIRWith_sound_erased`, `extractToIR_sound_erased`, `extractWith_sound`, `extract_sound`, `extractToIRWith_noPreconds_sound`, `CLI.extractSurfaceFromFiles_sound` and `CLI.runExtracted_extractSurfaceFromFiles_sound`. The proof needs the new step, because the old relation had none that drops such a tube at `Glue`. A first version of the constructor dropped such a tube at every type. The extractor does not need that, so it was narrowed to `Glue`. Beside each use of the steps, the relations also state that the two terms are equal by the rules (`TmEq`), and that part does not depend on `TmRed`. `CSteps.preserves`, which proves that every closed step is such an equality and keeps the type, is now pinned too, and gate 4 requires it (`[propext, Quot.sound]`).
- **Result:** `feijoa extract --json --stats --root lib` on `examples/surface/LoopSpace.fj` (`examples/v2/` at `df21819`) with `def w : Sum Nat Nat := winding (decodePos n)` appended, or `decodeNeg n`; one run each on a 4-core cloud machine. The cost now grows about quadratically.

| Entry | Allocations, `df21819` | Allocations, this change | Time and peak memory, `df21819` | Time and peak memory, this change |
| --- | --- | --- | --- | --- |
| `decodePos 4` | 3,377,643 | 1,799,728 | 0.08 s, 33 MB | 0.05 s, 23 MB |
| `decodePos 6` | 12,367,478 | 2,777,528 | 0.36 s, 98 MB | 0.07 s, 25 MB |
| `decodePos 8` | 48,907,405 | 4,101,032 | 1.75 s, 274 MB | 0.10 s, 27 MB |
| `decodePos 20` | not run | 19,301,841 | not run | 0.47 s, 41 MB |
| `decodeNeg 8` | 138,181,762 | 6,572,682 | 4.95 s, 1,008 MB | 0.15 s, 36 MB |

- **Output unchanged:** the generated Lean file was the same before and after for 0 to 8 loops in both directions. Over 26 files in `examples/`, all 1,161 entries tried gave the same output, messages and exit code; 214 extracted and 947 were refused. `Primes`, `FieldCorpus`, `RingCorpus`, `ExtractNumbers` and `LinarithCorpus` were left out because they are slow to check.
- **Ladder:** `tests/boundaries.sh` `[#125]` extracts the entry at 2, 4 and 8 loops in each direction, counted above 0 loops. `df21819` fails it: from 2 to 4 loops `decodePos` grows 6.4 times, against a bound of 5.
- **What remains (#517):** the kernel still copies a tube whose face can hold. The `live` theorem in the #493 entry had no verdict there after 10 s with two loops. That was only the time limit: it ends in the same refusal as with one loop, `PATH_BOUNDARY_MISMATCH`. One run each:

| Loops | `9ee2389` | With #505 merged |
| --- | --- | --- |
| 1 | 7,951,239 allocations, 0.19 s | 11,689,809 allocations, 0.22 s |
| 2 | 930,147,499 allocations, 19 s | 1,399,002,193 allocations, 33 s |

- **Replay:** append the entry to a copy of `examples/surface/LoopSpace.fj` and run the command above with `--entry Surface.LoopSpace.w --output w.lean`; for the ladder, `bash tests/boundaries.sh --filter '#125'`.
