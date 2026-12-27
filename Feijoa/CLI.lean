import Feijoa.CLI.Diagnostics
import Feijoa.CLI.Json
import Feijoa.CLI.Check
import Feijoa.CLI.ObjectFiles
import Feijoa.CLI.Import
import Feijoa.CLI.Cache
import Feijoa.CLI.Trust
import Feijoa.CLI.Extract

/-!
# Feijoa Pure CLI Layer (`Feijoa/CLI.lean`)

Re-exports structured human/JSON diagnostics, total RFC 8259 JSON, `checkFiles` /
`checkV2Files`, unified pure import resolution (`Import`), revalidated `.fjc` disk
caching (`Cache`), the opt-in `--trust-cache` checker (`Trust`), and `extractFromFiles` /
`extractV2FromFiles`.
-/
