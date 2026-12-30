import Feijoa.CLI.ObjectFiles
import Feijoa.LSP.Server

/-!
# Elaborations From Object Files (`Feijoa.LSP.Objects`)

A build with Bazel leaves the interface file and the core file of every module on disk. With them
`feijoa lsp` need not elaborate the imports of the first module that it checks. It matches and
kernel-checks what the files hold like any other core, so a wrong file cannot make it accept a
statement that is not proved (`Feijoa.LSP.handleMessage_checkedOk_sound` holds for all files).

`elabOfObject` turns the files of one module into an entry like those of `ServerState.elabMemo`.
`Feijoa.LSP.ObjectsSound` proves that the entry is what the elaborator gives, if this `feijoa` wrote the
core file.
`docs/design/object-files.md`, "The agent server", has the design.
-/

namespace Feijoa.LSP

open Feijoa.Frontend
open Feijoa.Frontend.Surface
open Feijoa.Frontend.ObjectFile
open Feijoa.CLI

/-- What a core file and the interface files say the module with source `cs` elaborates to, or `none`
    if they are not for this source or do not belong together. Each interface comes with the digest
    of its file. -/
def elabOfObject (interfaces : List (Interface × ByteArray)) (c : CoreFile)
    (cs : List Char) : Option ElabMemo := do
  guard (c.source = sourceDigest cs)
  let fileOf (m : ModName) (digest : ByteArray) : Option Interface :=
    (interfaces.find? fun (i, d) => i.name == m && decide (d = digest)).map Prod.fst
  let own ← fileOf c.module.name c.interface
  let used ← c.imports.mapM fun (m, digest) => fileOf m digest
  let surface ← (parseSurfaceChars cs).toOption
  let blocks := blocksFrom used
  some {
    fuel := c.fuel, surface, core := c.module, added := own.globals
    seen := globalsAt blocks (importClosure blocks (surface.imports.map Prod.snd)) }

end Feijoa.LSP
