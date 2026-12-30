import Feijoa.Extract.Runtime
import Feijoa.Extract.CoreIR
import Feijoa.Extract.Reduce
import Feijoa.Extract.Residualize
import Feijoa.Extract.Codec
import Feijoa.Extract.EmitLean
import Feijoa.Extract.KernelRfl

/-!
# Feijoa Program Extraction (`Feijoa/Extract.lean`)

Re-exports the three-stage verified extraction pipeline:
0. `Feijoa.Extract.Runtime`: zero-import runtime types, tail-recursive fold
   combinators, and JSON boundary codec shared verbatim with standalone emission.
1. `Feijoa.Extract.CoreIR`: `Rep` representation relation and total
   intrinsically-typed `CoreIR` expressions + evaluator + `optCase`, `optNat` and `optDemand`.
2. `Feijoa.Extract.Residualize`: Stage 1 static cubical residualization and
   proof erasure with proved `extractToIR_sound_erased` and `extract_sound`.
3. `Feijoa.Extract.Codec`: unbounded JSON boundary round-trip proofs
   `decodeJsonChars_encodeJsonChars` and `decodeArgsChars_encodeArgsChars`.
4. `Feijoa.Extract.EmitLean`: Stage 3 self-certifying Lean 4 emitter.
5. `Feijoa.Extract.KernelRfl`: the kernel-only `kernel_rfl` tactic that `--verify` certificates
   import to close `exported_matches_ir` (issue #261).
-/
