# 2026-12-28 — The Extractor Doubled an Unreachable Tube at Each Nested `Glue` (#503)

- **Cause:** the one [found in the kernel for #493](2026-12-27-nested-glue-tubes.md). The extractor has its own reducer (`extWhnfTm`) and its own lowering, and both apply the `Glue` rule `comGlueReduct`, which puts its tube into the next composition twice. In a `coe` no face reaches the tube, so nothing evaluates it, but it is still substituted into and doubles with each nested `Glue`.
- **Change:** both places pass `extLiveTube φ u` to the `Glue` rule: the small term `droppedTube` if `φ` cannot hold, otherwise `u` unchanged. The kernel and the rules are as before.
- **Terms that lost a tube are not compared:** dropping tubes can make two different terms equal. The extractor compares terms at `unglue` of `glueTm`, and `--lift-bool` asks whether a Bool depends on the dimension. Both now also require `whole`: no tube was dropped in the terms concerned. Without that check, `--lift-bool` accepts the entry `deadScr` in `tests/extraction.sh`, whose Bool has its only `i` in such a tube; `main` refuses it. A true comparison that fails `whole` is refused with `LIVE_CUBICAL_OP`, so an entry that `main` accepts could now be refused. None was found among the entries below.
- **Statements:** the pinned theorems and the definitions they rest on are the same as before, among them `TmRed`, `CSteps`, `BigEval` and `ExtRel`.
- **Proofs:** the reduction relation has no step that drops a tube, so the proofs follow two terms. `TmFills False t t'` (`Feijoa/Extract/Reduce/Fills/`) says that `t` is `t'` with each `droppedTube` replaced by some term. The program works on `t'`; `extWhnfTm_red` and `lowerTm_sound` show that `t` takes the matching steps of the old relation. At the start `t` and `t'` are the same term, so `extractWith_sound` keeps its statement. `#print axioms` gives `[propext, Quot.sound]`.
- **Tried first:** a new constructor of `TmRed`, the `Glue` step on a face that cannot hold, with `abort` for the tube. The proof was short, but seven pinned theorems conclude with a relation built from `TmRed` and would have said slightly less.
- **Result:** `feijoa extract --json --stats --root lib` on `examples/surface/LoopSpace.fj` with `def w : Sum Nat Nat := winding (decodePos n)` appended, or `decodeNeg n`; one run each on a 4-core cloud machine. The cost now grows about quadratically.

| Entry | Allocations, `5a19c29` | Allocations, this change | Time and peak memory, `5a19c29` | Time and peak memory, this change |
| --- | --- | --- | --- | --- |
| `decodePos 4` | 3,379,191 | 1,804,268 | 0.08 s, 32 MB | 0.04 s, 22 MB |
| `decodePos 6` | 12,369,026 | 2,783,564 | 0.33 s, 97 MB | 0.07 s, 24 MB |
| `decodePos 8` | 48,908,953 | 4,108,564 | 2.35 s, 265 MB | 0.09 s, 27 MB |
| `decodePos 20` | not run | 19,318,349 | not run | 0.43 s, 40 MB |
| `decodeNeg 8` | 138,183,310 | 6,583,986 | 4.84 s, 1,007 MB | 0.17 s, 36 MB |

- **Output unchanged:** `feijoa check --json` on 22 of the 27 files in `examples/` lists 569 different `def`s, 444 of them in `examples/` and the rest in the `lib/` modules they import. Extracting each one gave the same output, messages and exit code before and after: 116 extracted and 453 were refused; with `--lift-bool`, 117 and 452. `Primes`, `FieldCorpus`, `RingCorpus`, `ExtractNumbers` and `LinarithCorpus` were left out because they are slow to check.
- **Ladder:** `tests/boundaries.sh` `[#125]` extracts the entry at 2, 4 and 8 loops in each direction, counted above 0 loops. `df21819` fails it: from 2 to 4 loops `decodePos` grows 6.4 times, against a bound of 5.
- **What remains (#517):** the kernel still copies a tube whose face can hold. The `live` theorem in the #493 entry had no verdict there after 10 s with two loops. That was only the time limit: it ends in the same refusal as with one loop, `PATH_BOUNDARY_MISMATCH`. One run each:

| Loops | `9ee2389` | With #505 merged |
| --- | --- | --- |
| 1 | 7,951,239 allocations, 0.19 s | 11,689,809 allocations, 0.22 s |
| 2 | 930,147,499 allocations, 19 s | 1,399,002,193 allocations, 33 s |

- **Replay:** append the entry to a copy of `examples/surface/LoopSpace.fj` and run the command above with `--entry Surface.LoopSpace.w --output w.lean`; for the ladder, `bash tests/boundaries.sh --filter '#125'`.
