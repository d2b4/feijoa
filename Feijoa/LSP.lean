import Feijoa.LSP.Protocol
import Feijoa.LSP.Goals
import Feijoa.LSP.ElabMemo
import Feijoa.LSP.Server
import Feijoa.LSP.Objects
import Feijoa.LSP.ObjectsSound
import Feijoa.LSP.IO
import Feijoa.LSP.IO.Sound
import Feijoa.LSP.BeqSound
import Feijoa.LSP.EntryEq
import Feijoa.LSP.ElabMemoSound
import Feijoa.LSP.Sound
import Feijoa.LSP.CheckpointElab
import Feijoa.LSP.Complete
import Feijoa.LSP.DeclSpan
import Feijoa.LSP.CompleteWarm

/-!
# Feijoa Total LSP 3.17 Server Barrel (`Feijoa.LSP`)

Re-exports Feijoa's agent server, a Language Server Protocol layer:
- `Feijoa.LSP.Protocol`: LSP 3.17 data types, JSON-RPC 2.0 builders, `Content-Length` framing, `file://` URI codecs
- `Feijoa.LSP.Goals`: the `feijoa/goals` response, every open goal of a document (no editor features: ADR-26)
- `Feijoa.LSP.Server`: pure stateful LSP server engine with verified module-prefix & declaration-prefix reuse and `lastGood` preservation
- `Feijoa.LSP.ElabMemo`, `Feijoa.LSP.EntryEq` & `Feijoa.LSP.ElabMemoSound`: elaborations of imports kept while an import changes, and the proof that they change no answer
- `Feijoa.LSP.IO`: thin total stdio transport & bounded workspace `.fj` scanner (`runLspServer`)
- `Feijoa.LSP.BeqSound` & `Feijoa.LSP.Sound`: end-to-end soundness of `SurfaceDecl.beqNoSpan`, `checkDepsPrefix`, `checkDeclsIncremental`, `analyzeDocument`, and `handleMessage` (Issue #138)
- `Feijoa.LSP.Complete`: cold completeness of the checked verdict: batch acceptance gives every step of the server's cold path, and `analyzeDocument` marks the document checked (Issue #205)
- `Feijoa.LSP.CheckpointElab`, `Feijoa.LSP.DeclSpan` & `Feijoa.LSP.CompleteWarm`: warm completeness: resuming from stored declaration checkpoints that hold the new text's declarations up to their spans accepts what batch accepts, since checking ignores declaration spans (Issues #416, #439)
-/
