import Feijoa.Extract.CoreIR
import Feijoa.Extract.Reduce
import Feijoa.Extract.Residualize
import Feijoa.Extract.Codec
import Feijoa.Extract.EmitLean

/-!
# Feijoa Program Extraction (`Feijoa/Extract.lean`)

Re-exports the three-stage verified extraction pipeline:
1. `Feijoa.Extract.CoreIR`: observable `DataTy` / `ExportSig` grammar, `Rep`,
   and total intrinsically-typed `CoreIR` expressions + evaluator.
2. `Feijoa.Extract.Residualize`: Stage 1 static cubical residualization and
   proof erasure with proved `extractToIR_sound_erased` and `extract_sound`.
3. `Feijoa.Extract.Codec`: total `List Char` JSON boundary encoder/decoder with
   unbounded round-trip theorems `decodeJsonChars_encodeJsonChars` and
   `decodeArgsChars_encodeArgsChars`.
4. `Feijoa.Extract.EmitLean`: Stage 3 self-certifying Lean 4 emitter.
-/
