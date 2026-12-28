# 2026-12-27 — The Kernel Doubled an Unreachable Tube at Each Nested `Glue` (#493)

- **Question:** checking `winding (decodePos n) = inl n` in `examples/v2/LoopSpace.fj` cost twice as much with each loop. Where does the doubling come from?
- **Cause:** `winding` is a `coe` along `helix (p @ i)`. For `n` nested compositions that type is `n` nested `Glue` types, one inside the base of the next. The rule for `com` in `Glue` (`comGlueReduct`) puts its tube `t` into the tube of the composition in the base twice: once as `t` and once inside the filler `fillT`. A `coe` starts with the tube `abort` on the face `⊥`, and no level makes the face satisfiable, so the kernel never evaluates the tube. It still substitutes into it, and its size doubles at each level.
- **Change:** `whnfTm` passes `liveTube Φ φ u` to the `Glue` rule: `abort` if `φ` cannot hold under `Φ`, otherwise `u` unchanged. The rules and `comGlueReduct` are as before. `com_liveTube` (`Feijoa/Kernel/Eval/Sound.lean`) proves that the composition keeps its value, by `com_cong` and `absurd`, and `whnfTm_sound` keeps its statement.
- **Result:** `feijoa check --json --stats --root lib` on that file with the theorem appended, one run each on a 4-core cloud machine. The cost now grows about quadratically.

| Loops | Allocations, `b779848` | Allocations, this change | Time and peak memory, `b779848` | Time and peak memory, this change |
| --- | --- | --- | --- | --- |
| 4 | 3,326,128 | 1,793,469 | 0.08 s, 42 MB | 0.04 s, 26 MB |
| 8 | 47,828,856 | 4,092,619 | 1.34 s, 470 MB | 0.09 s, 43 MB |
| 16 | not run | 12,858,218 | not run | 0.25 s, 100 MB |
| 20 | out of memory at 15 GB (#493) | 19,328,376 | | 0.38 s, 141 MB |

  Inverse loops (`decodeNeg 8`) went from 135,881,370 allocations and 1.5 GB to 6,556,939 and 70 MB.
- **Proofs:** `com_liveTube` is a new private lemma, and `whnfTm_sound` keeps its statement. `#print axioms` gives `[propext, Quot.sound]` for `whnfTm_sound`, `checkSig_sound` and `checkSig_complete`, and the same for `com_liveTube`.
- **What remains:**
  - **Extraction (#503, [closed on 2026-12-28](2026-12-27-extraction-glue-tubes.md)).** The extractor has its own reducer (`extWhnfTm`) and rule set with the same copying, and is unchanged: `feijoa extract` on `winding (decodePos n)` takes 3,377,665, 12,367,500 and 48,907,427 allocations at `n` = 4, 6 and 8.
  - **A tube whose face can hold.** The `Glue` rule still copies it twice. The theorem below composes along `n` nested `Glue` types with such a tube. With one loop the kernel refuses it (`PATH_BOUNDARY_MISMATCH`) after about 8.0 million allocations; with two it had no verdict after 10 s, before and after this change. Neither the refusal nor the cost is traced, so the copying may not be the whole cause.

    ```text
    theorem live : Path (Path (Sum Nat Nat) (inl 1) (inl 1))
      (<k> com (i. helix ((decodePos 1) @ i)) 0 1
             [k = 0 -> i. coe (m. helix ((decodePos 1) @ m)) 0 i int0] int0)
      (<k> inl 1) := <_> <k> inl 1
    ```
- **Ladder:** `tests/boundaries.sh` `[#125]` checks 2, 4 and 8 loops in each direction. `b779848` fails it, with ratios 6.4 and 19.2 for `decodePos` against a bound of 5.
- **Replay:** append `theorem w : winding (decodePos 8) = inl 8 := <_> inl 8` to a copy of `examples/v2/LoopSpace.fj` and run the command above; for the ladder, `bash tests/boundaries.sh --filter '#125'`.
