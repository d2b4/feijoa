import Feijoa.CLI.Json
import Feijoa.CLI.Check
import Feijoa.CLI.Sha256
import Feijoa.Frontend.V2.PrettyV1Check

/-!
# Content-Addressed `.fjc` Disk Module Cache (`Feijoa.CLI.Cache`)

Implements Feijoa's Phase 7b (`V3`, ADR-16) revalidated checked-module disk cache, stored by
content (issue #57):
- **Keys.** A module's key is the SHA-256 of its cache inputs: the schema version, mode, `--fuel`,
  the checker's identity, the SHA-256 of the module's source bytes, and the keys of its direct
  imports in import order (`computeModuleKey`). A change to any input changes the key, and through
  the import keys every downstream key, as in a Merkle tree.
- **Storage.** An artifact lives at `<cache-dir>/objects/<key[0:2]>/<key>.fjc`
  (`cacheObjectPath`), so several versions of a module coexist and switching branches or worktrees
  evicts nothing. Writes go to a temporary file in the same directory and are renamed into place.
- **Integrity.** An artifact records the SHA-256 of its own payload (`payloadHash`). An artifact
  whose recorded fields or payload hash disagree with its key is tampered, never silently used.
- **Resolution.** `resolveCacheHints` turns matching artifacts into cached canonical `V1`
  `SModule` hints for the verified `checkV2CharModulesWithHints` /
  `checkV2CharModulesWithHintsStrict` gate.
- **Collection.** `collectCacheGarbageIO` removes objects older than a given age, stale temporary
  files, and `feijoa-cache-v1` files left by the previous layout (`feijoa cache gc`).

Trust boundary (ADR-16): disk `.fjc` files stay 100% OUTSIDE the soundness TCB.
Batch `feijoa check --cache-dir` always re-runs `Validate.lean` (`V2ModsMatch`) and
the verified `V1` kernel (`SigWf`), guaranteed by `checkV2CharModulesWithHints_sound`.
A cache hit saves `V2` elaboration only; it never stands in for a check. The one exception is
the opt-in `--trust-cache` (`trustedModulePaths` here, `Feijoa.CLI.Trust`), which counts
matching modules as checked and is covered by no soundness theorem.
-/

namespace Feijoa.CLI

open Feijoa.Frontend
open Feijoa.Frontend.V2

/-- Active `.fjc` artifact format schema identifier. Version 2 is the content-addressed layout
    with SHA-256 keys (issue #57); version-1 files are ignored and removed by `feijoa cache gc`. -/
def cacheSchemaVersion : String := "feijoa-cache-v2"

/-! ## 1. Keys -/

/-- The cache key of one module: the SHA-256 of one line per input. Every value is a lowercase hex
    digest, a decimal number, a mode word or a module path, none of which contains a newline, `=`
    or `:` beyond the first, so the encoding is unambiguous. -/
def computeModuleKey (mode : String) (fuel : Nat) (checkerId modName sourceHash : String)
    (importKeys : List (String × String)) : String :=
  let header := [s!"schema={cacheSchemaVersion}", s!"mode={mode}", s!"fuel={fuel}",
                 s!"checker={checkerId}", s!"module={modName}", s!"source={sourceHash}"]
  let imports := importKeys.map fun (m, k) => s!"import={m}:{k}"
  sha256HexOfString (String.join ((header ++ imports).map (· ++ "\n")))

/-! ## 2. `.fjc` Artifact Data Types & JSON Codec -/

structure CacheDeclSummary where
  name : String
  kind : String
  levelParams : List String
  declId : Nat
  line : Nat
  col : Nat
  assumptions : List String
  deriving DecidableEq, Repr

structure CacheArtifact where
  schemaVersion : String
  mode : String
  moduleName : String
  fuel : Nat
  checkerId : String
  sourceHash : String
  importKeys : List (String × String)
  key : String
  v1Source : String
  declarations : List CacheDeclSummary
  payloadHash : String
  deriving DecidableEq, Repr

def CacheDeclSummary.toJson (d : CacheDeclSummary) : JsonVal :=
  .obj [
    ("name", .str d.name),
    ("kind", .str d.kind),
    ("levelParams", .arr (d.levelParams.map .str)),
    ("declId", .int d.declId),
    ("line", .int d.line),
    ("col", .int d.col),
    ("assumptions", .arr (d.assumptions.map .str))
  ]

def CacheDeclSummary.fromJson? (j : JsonVal) : Option CacheDeclSummary := do
  let name ← j.getStr? "name"
  let kind ← j.getStr? "kind"
  let lpsArr ← j.getArr? "levelParams"
  let levelParams ← lpsArr.mapM JsonVal.asStr?
  let declId ← j.getNat? "declId"
  let line ← j.getNat? "line"
  let col ← j.getNat? "col"
  let assArr ← j.getArr? "assumptions"
  let assumptions ← assArr.mapM JsonVal.asStr?
  some { name, kind, levelParams, declId, line, col, assumptions }

/-- Every field of the artifact except `payloadHash`, in a fixed order. -/
private def CacheArtifact.payloadFields (a : CacheArtifact) : List (String × JsonVal) := [
  ("schemaVersion", .str a.schemaVersion),
  ("mode", .str a.mode),
  ("moduleName", .str a.moduleName),
  ("fuel", .int a.fuel),
  ("checkerId", .str a.checkerId),
  ("sourceHash", .str a.sourceHash),
  ("imports", .arr (a.importKeys.map fun (m, k) => .obj [("module", .str m), ("key", .str k)])),
  ("key", .str a.key),
  ("v1Source", .str a.v1Source),
  ("declarations", .arr (a.declarations.map CacheDeclSummary.toJson))
]

/-- The SHA-256 of the artifact's canonical rendering without `payloadHash`. -/
def CacheArtifact.computePayloadHash (a : CacheArtifact) : String :=
  sha256HexOfString (JsonVal.obj a.payloadFields).render

def CacheArtifact.toJson (a : CacheArtifact) : JsonVal :=
  .obj (a.payloadFields ++ [("payloadHash", .str a.payloadHash)])

def CacheArtifact.render (a : CacheArtifact) : String :=
  a.toJson.render

def CacheArtifact.fromJson? (j : JsonVal) : Option CacheArtifact := do
  let schemaVersion ← j.getStr? "schemaVersion"
  let mode ← j.getStr? "mode"
  let moduleName ← j.getStr? "moduleName"
  let fuel ← j.getNat? "fuel"
  let checkerId ← j.getStr? "checkerId"
  let sourceHash ← j.getStr? "sourceHash"
  let impsArr ← j.getArr? "imports"
  let importKeys ← impsArr.mapM fun ij => do
    let m ← ij.getStr? "module"
    let k ← ij.getStr? "key"
    some (m, k)
  let key ← j.getStr? "key"
  let v1Source ← j.getStr? "v1Source"
  let declsArr ← j.getArr? "declarations"
  let declarations ← declsArr.mapM CacheDeclSummary.fromJson?
  let payloadHash ← j.getStr? "payloadHash"
  some { schemaVersion, mode, moduleName, fuel, checkerId, sourceHash, importKeys, key,
         v1Source, declarations, payloadHash }

def CacheArtifact.parse? (raw : String) : Option CacheArtifact :=
  match parseJson raw (max 131072 (raw.length + 1)) with
  | .ok j => CacheArtifact.fromJson? j
  | .error _ => none

/-! ## 3. Object Paths & Pure Key / Hint Resolution -/

private def isLowerHex (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

/-- Whether `k` has the shape of a key (64 lowercase hex digits). Only such strings ever name an
    object, so a key can never steer a path outside the store. -/
def isCacheKey (k : String) : Bool :=
  k.length == 64 && k.all isLowerHex

/-- The object directory of a cache: `<cache-dir>/objects`. -/
def cacheObjectsDir (cacheDir : System.FilePath) : System.FilePath :=
  cacheDir / "objects"

/-- Where the artifact with key `key` lives: `<cache-dir>/objects/<key[0:2]>/<key>.fjc`. -/
def cacheObjectPath (cacheDir : System.FilePath) (key : String) : System.FilePath :=
  cacheObjectsDir cacheDir / String.ofList (key.toList.take 2) / s!"{key}.fjc"

/-- Computed key material for one module in a topologically ordered graph. -/
structure ComputedModKey where
  mod : ModName
  modPath : ModulePath
  sourceHash : String
  importKeys : List (String × String)
  key : String
  deriving DecidableEq, Repr

/-- Compute `(sourceHash, importKeys, key)` for a topologically ordered module list. -/
def computeGraphKeys (mode : String) (fuel : Nat) (checkerId : String)
    (files : ModulePath → Option String) (mods : List V2Module) : List ComputedModKey :=
  let rec go (acc : List ComputedModKey) : List V2Module → List ComputedModKey
    | [] => acc.reverse
    | m :: ms =>
        let mp := modNameToPath m.name
        let src := (files mp).getD ""
        let sh := sha256HexOfString src
        let impKs := (m.imports.map Prod.snd).map fun imp =>
          let impPath := modNameToPath imp
          let k :=
            match acc.find? (fun k => k.modPath == impPath) with
            | some k => k.key
            | none => "missing"
          (impPath, k)
        let key := computeModuleKey mode fuel checkerId mp sh impKs
        let ck : ComputedModKey :=
          { mod := m.name, modPath := mp, sourceHash := sh, importKeys := impKs, key := key }
        go (ck :: acc) ms
  go [] mods

/-- Outcome of matching disk `.fjc` artifacts against computed module graph keys. -/
structure CacheResolution where
  keys : List ComputedModKey
  hints : List (ModName × SModule)
  hitMods : List ModulePath
  missMods : List ModulePath
  tamperedMods : List (ModulePath × String)

def CacheResolution.lookupHint (res : CacheResolution) : ModName → Option SModule :=
  fun mn => (res.hints.find? (fun p => modNameEq p.1 mn)).map Prod.snd

/-- Why an artifact found at key `k`'s path cannot be used as that module's artifact, if it
    cannot. The store is addressed by key, so a disagreement here is never a stale version: it
    means the file was altered or corrupted. -/
def artifactMismatch (mode : String) (fuel : Nat) (checkerId : String) (k : ComputedModKey)
    (art : CacheArtifact) : Option String :=
  if art.payloadHash != art.computePayloadHash then
    some "payload hash does not match the artifact's contents"
  else if !(art.schemaVersion == cacheSchemaVersion && art.mode == mode && art.fuel == fuel &&
            art.checkerId == checkerId && art.moduleName == k.modPath &&
            art.sourceHash == k.sourceHash && art.importKeys == k.importKeys &&
            art.key == k.key) then
    some "recorded key inputs do not match the object's key"
  else none

/-- What the object store returned for a key: absent, present on disk but unreadable or malformed
    JSON, or a parsed `CacheArtifact`. Distinguishing `.corrupt` from `.missing` lets
    `--strict-cache` report on-disk corruption as `CACHE_TAMPERED` while default mode still heals
    it as a miss. -/
inductive DiskObject where
  | missing
  | corrupt (reason : String)
  | ok (art : CacheArtifact)
  deriving Repr

def DiskObject.toOption : DiskObject → Option CacheArtifact
  | .ok art => some art
  | _ => none

/-- Pure hint resolution. For each module, the artifact stored under its key (if any) must parse,
    carry exactly the key inputs and a correct payload hash, and have a `v1Source` that parses via
    verified `parseChars`; otherwise the module is recorded in `tamperedMods` (and treated as a
    miss). -/
def resolveCacheHintsWith (mode : String) (fuel : Nat) (checkerId : String)
    (keys : List ComputedModKey) (mods : List V2Module)
    (diskArtifacts : String → DiskObject) : CacheResolution :=
  let init : CacheResolution :=
    { keys := keys, hints := [], hitMods := [], missMods := [], tamperedMods := [] }
  keys.foldl (fun acc k =>
    match diskArtifacts k.key with
    | .missing => { acc with missMods := acc.missMods ++ [k.modPath] }
    | .corrupt why =>
        { acc with
          missMods := acc.missMods ++ [k.modPath]
          tamperedMods := acc.tamperedMods ++ [(k.modPath, why)] }
    | .ok art =>
        match artifactMismatch mode fuel checkerId k art with
        | some why =>
            { acc with
              missMods := acc.missMods ++ [k.modPath]
              tamperedMods := acc.tamperedMods ++ [(k.modPath, why)] }
        | none =>
          match parseChars art.v1Source.toList with
          | .ok sm =>
              let smAligned : SModule :=
                match mods.find? (fun vm => modNameEq vm.name k.mod) with
                | some vm =>
                    let imps' :=
                      if decide (sm.imports.map Prod.snd = vm.imports.map Prod.snd) then
                        vm.imports
                      else sm.imports
                    let decls' :=
                      if sm.decls.length == vm.decls.length then
                        (vm.decls.zip sm.decls).map fun (vd, sd) =>
                          if nameEq vd.name sd.name then { sd with span := vd.span } else sd
                      else sm.decls
                    { sm with imports := imps', decls := decls' }
                | none => sm
              { acc with
                hints := (k.mod, smAligned) :: acc.hints
                hitMods := acc.hitMods ++ [k.modPath] }
          | .error _ =>
              { acc with
                missMods := acc.missMods ++ [k.modPath]
                tamperedMods :=
                  acc.tamperedMods ++ [(k.modPath, "cached v1Source failed V1 parse")] }
  ) init

/-- `resolveCacheHintsWith` on the keys `computeGraphKeys` gives for `files` and `mods`. -/
def resolveCacheHints (mode : String) (fuel : Nat) (checkerId : String)
    (files : ModulePath → Option String) (mods : List V2Module)
    (diskArtifacts : String → DiskObject) : CacheResolution :=
  resolveCacheHintsWith mode fuel checkerId (computeGraphKeys mode fuel checkerId files mods) mods
    diskArtifacts

/-- The modules `feijoa check --trust-cache` may count as checked, in topological order: cache
    hits whose direct imports are all trusted too, so that everything a trusted module rests on
    came from the cache under keys that match the current sources. Nothing is trusted when the
    checker could not identify itself (`unidentified-checker`), since its keys would then not
    tell one build from another. -/
def trustedModulePaths (checkerId : String) (res : CacheResolution) : List ModulePath :=
  if !isCacheKey checkerId then []
  else
    res.keys.foldl (fun acc k =>
      if res.hitMods.any (· == k.modPath) && k.importKeys.all (fun (m, _) => acc.any (· == m))
      then acc ++ [k.modPath] else acc) []

/-- Build fresh `CacheArtifact`s for every checked module in `report`, ready to persist. -/
def buildCacheArtifacts (mode : String) (fuel : Nat) (checkerId : String)
    (files : ModulePath → Option String) (report : CheckV2Report) : List CacheArtifact :=
  let keys := computeGraphKeys mode fuel checkerId files report.v2Modules
  keys.filterMap fun k =>
    match report.v1Report.modules.find? (fun m => modNameEq m.name k.mod) with
    | none => none
    | some sm =>
      match prettySModuleChecked sm with
      | .error _ => none
      | .ok src =>
        let decls := report.v1Report.decls.filter (fun cd => modNameEq cd.mod k.mod)
        let summaries := decls.map fun cd =>
          { name := nameToString cd.source.name
            kind := declKindToString cd.source.kind
            levelParams := cd.source.levelParams.map nameToString
            declId := cd.declId
            line := cd.source.span.line
            col := cd.source.span.col
            assumptions := cd.assumptions.map (lookupDeclLabel report.v1Report.decls) }
        let art : CacheArtifact := {
          schemaVersion := cacheSchemaVersion
          mode := mode
          moduleName := k.modPath
          fuel := fuel
          checkerId := checkerId
          sourceHash := k.sourceHash
          importKeys := k.importKeys
          key := k.key
          v1Source := src
          declarations := summaries
          payloadHash := ""
        }
        some { art with payloadHash := art.computePayloadHash }

/-! ## 4. Thin IO Helpers: Checker Identity, Load, Save, Collect -/

/-- The checker's identity for cache keys: the SHA-256 of the running `feijoa` binary, so that a
    rebuilt or upgraded checker never reuses another build's artifacts.

    Hashing an 11 MB binary in pure Lean takes a few tenths of a second, so the digest is
    memoised under `<cache-dir>/checkers/`, keyed by the binary's path, size and modification
    time, and computed again whenever any of the three changes. Like everything in the store,
    the memo is an untrusted hint: a wrong memo can only make keys miss or hints be rejected by
    the verified validator.
    Falls back to the identity `unidentified-checker` if the binary cannot be read. -/
def checkerIdIO (cacheDir : System.FilePath) : IO String := do
  try
    let app ← IO.appPath
    let md ← app.metadata
    let stamp := s!"{app}\n{md.byteSize}\n{md.modified.sec}.{md.modified.nsec}\n"
    let memoDir := cacheDir / "checkers"
    let memoBase := sha256HexOfString stamp
    let memo := memoDir / s!"{memoBase}.id"
    let cached? ← try
        if ← memo.pathExists then
          let s := (← IO.FS.readFile memo).trimAscii.toString
          pure (if isCacheKey s then some s else none)
        else pure none
      catch _ => pure none
    match cached? with
    | some s => return s
    | none =>
        let digest := sha256Hex (← IO.FS.readBinFile app)
        try
          IO.FS.createDirAll memoDir
          let tmp := memoDir / s!"{memoBase}.id.tmp-{← IO.Process.getPID}"
          IO.FS.writeFile tmp (digest ++ "\n")
          IO.FS.rename tmp memo
        catch _ => pure ()
        return digest
  catch _ =>
    return "unidentified-checker"

/-- Read the artifacts stored under the given keys. Missing keys return `.missing`; an object
    present on disk that cannot be read or fails JSON parsing returns `.corrupt` (so
    `--strict-cache` reports `CACHE_TAMPERED` while default mode heals by overwriting it). -/
def loadDiskArtifactsIO (cacheDir : System.FilePath) (keys : List ComputedModKey) :
    IO (String → DiskObject) := do
  let mut loaded : List (String × DiskObject) := []
  for k in keys do
    if isCacheKey k.key then
      let p := cacheObjectPath cacheDir k.key
      if ← p.pathExists then
        try
          let raw ← IO.FS.readFile p
          match CacheArtifact.parse? raw with
          | some art => loaded := (k.key, .ok art) :: loaded
          | none => loaded := (k.key, .corrupt "cached object failed JSON parse") :: loaded
        catch e =>
          loaded := (k.key, .corrupt s!"failed to read cached object: {e}") :: loaded
  pure fun key => (loaded.find? (fun e => e.1 == key)).map Prod.snd |>.getD .missing

/-- Persist freshly verified artifacts, each under its key. Each artifact is written to a temporary
    file in its object directory and renamed into place, so a concurrent reader sees either no
    object or a complete one. -/
def writeDiskArtifactsIO (cacheDir : System.FilePath) (arts : List CacheArtifact) :
    IO (Except String Unit) := do
  try
    let pid ← IO.Process.getPID
    for a in arts do
      if isCacheKey a.key then
        let dest := cacheObjectPath cacheDir a.key
        let dir := dest.parent.getD (cacheObjectsDir cacheDir)
        IO.FS.createDirAll dir
        let tmp := dir / s!"{a.key}.fjc.tmp-{pid}"
        IO.FS.writeFile tmp a.render
        IO.FS.rename tmp dest
    return .ok ()
  catch e =>
    return .error s!"failed to write cache artifacts under '{cacheDir}': {e}"

/-- The current time, in seconds, on the clock of the file system that holds `dir`: the
    modification time of an empty file written for the purpose and removed again. Measuring "now"
    this way keeps it on the same clock as the modification times it is compared with. -/
private def fileClockNowIO (dir : System.FilePath) : IO Int := do
  let p := dir / s!".clock-{← IO.Process.getPID}"
  IO.FS.writeFile p ""
  let now := (← p.metadata).modified.sec
  IO.FS.removeFile p
  return now

/-- How long an object may go without being rewritten before a cache hit rewrites it: one day. -/
def cacheRefreshSecs : Nat := 86400

/-- Rewrite each of the given artifacts whose object was last written more than `cacheRefreshSecs`
    ago, so that the age `feijoa cache gc` sees is the time since the object was last used, to
    within a day, rather than the time since it was first stored. Best effort: a failed refresh on
    one object (e.g., concurrently removed by `feijoa cache gc`) does not block refreshing the
    remaining objects. -/
def refreshObjectsIO (cacheDir : System.FilePath) (arts : List CacheArtifact) : IO Unit := do
  if arts.isEmpty then return
  try
    let now ← fileClockNowIO (cacheObjectsDir cacheDir)
    let mut stale : Array CacheArtifact := #[]
    for a in arts do
      try
        let t := (← (cacheObjectPath cacheDir a.key).metadata).modified.sec
        if t + Int.ofNat cacheRefreshSecs < now then
          stale := stale.push a
      catch _ => pure ()
    unless stale.isEmpty do
      let _ ← writeDiskArtifactsIO cacheDir stale.toList
  catch _ => pure ()

/-- What `collectCacheGarbageIO` did. -/
structure CacheGcReport where
  removedObjects : Nat := 0
  keptObjects : Nat := 0
  removedTemporary : Nat := 0
  removedLegacy : Nat := 0
  removedCheckerMemos : Nat := 0
  deriving Repr

/-- Remove objects, temporary files (`.fjc.tmp-*`, `.clock-*`, `.id.tmp-*`) and checker memos
    last written at least `maxAgeSecs` seconds ago, and every `.fjc` file of the version-1 layout
    directly under `cacheDir`. A missing `cacheDir` is treated as an empty store; an existing
    non-directory path throws an `IO.Error`. A cache hit rewrites an object more than a day old
    (`refreshObjectsIO`), so an object's age is the time since it was last used, to within a day.
    With `maxAgeSecs = 0` the whole store is removed. A removed object is rebuilt by the next
    check that needs it. -/
def collectCacheGarbageIO (cacheDir : System.FilePath) (maxAgeSecs : Nat) : IO CacheGcReport := do
  let mut rep : CacheGcReport := {}
  if !(← cacheDir.isDir) then
    if ← cacheDir.pathExists then
      throw (IO.userError s!"'{cacheDir}' is not a directory")
    return rep
  let now ← fileClockNowIO cacheDir
  let expired (p : System.FilePath) : IO Bool := do
    let t := (← p.metadata).modified.sec
    return t + Int.ofNat maxAgeSecs ≤ now
  -- Version-1 layout: `<cache-dir>/<Mod.Name>.fjc`, plus any stray `.clock-*` files.
  for e in ← cacheDir.readDir do
    if !(← e.path.isDir) then
      if e.fileName.endsWith ".fjc" then
        IO.FS.removeFile e.path
        rep := { rep with removedLegacy := rep.removedLegacy + 1 }
      else if e.fileName.startsWith ".clock-" then
        if ← expired e.path then
          IO.FS.removeFile e.path
          rep := { rep with removedTemporary := rep.removedTemporary + 1 }
  let objs := cacheObjectsDir cacheDir
  if ← objs.isDir then
    for sub in ← objs.readDir do
      if ← sub.path.isDir then
        for e in ← sub.path.readDir do
          if (e.fileName.splitOn ".fjc.tmp-").length > 1 then
            if ← expired e.path then
              IO.FS.removeFile e.path
              rep := { rep with removedTemporary := rep.removedTemporary + 1 }
          else if e.fileName.endsWith ".fjc" then
            if ← expired e.path then
              IO.FS.removeFile e.path
              rep := { rep with removedObjects := rep.removedObjects + 1 }
            else
              rep := { rep with keptObjects := rep.keptObjects + 1 }
        -- An emptied shard directory goes too; the next write under it creates it again.
        if (← sub.path.readDir).isEmpty then
          try IO.FS.removeDir sub.path catch _ => pure ()
      else if sub.fileName.startsWith ".clock-" then
        if ← expired sub.path then
          IO.FS.removeFile sub.path
          rep := { rep with removedTemporary := rep.removedTemporary + 1 }
  let memos := cacheDir / "checkers"
  if ← memos.isDir then
    for e in ← memos.readDir do
      if !(← e.path.isDir) then
        if (e.fileName.splitOn ".id.tmp-").length > 1 then
          if ← expired e.path then
            IO.FS.removeFile e.path
            rep := { rep with removedTemporary := rep.removedTemporary + 1 }
        else if e.fileName.endsWith ".id" then
          if ← expired e.path then
            IO.FS.removeFile e.path
            rep := { rep with removedCheckerMemos := rep.removedCheckerMemos + 1 }
  return rep

/-! ## 5. Formal Codec, Integrity & Trust-Boundary Specifications (#139) -/

private theorem mapM_eq_some {α : Type} {f : α → Option α} (hf : ∀ x, f x = some x) :
    ∀ (xs : List α), xs.mapM f = some xs
  | [] => rfl
  | x :: xs => by
      simp [List.mapM_cons, hf x, mapM_eq_some hf xs]

private theorem getField_head {k : String} {v : JsonVal} {rest : List (String × JsonVal)} :
    (JsonVal.obj ((k, v) :: rest)).getField? k = some v := by
  simp [JsonVal.getField?, List.find?]

private theorem getField_tail {k1 k2 : String} {v1 : JsonVal} {rest : List (String × JsonVal)}
    (hne : (k1 == k2) = false) :
    (JsonVal.obj ((k1, v1) :: rest)).getField? k2 = (JsonVal.obj rest).getField? k2 := by
  simp [JsonVal.getField?, List.find?, hne]

theorem CacheDeclSummary.fromJson?_toJson (d : CacheDeclSummary) :
    CacheDeclSummary.fromJson? d.toJson = some d := by
  cases d
  unfold CacheDeclSummary.toJson CacheDeclSummary.fromJson?
  have hStr : ∀ x : String, (JsonVal.asStr? ∘ JsonVal.str) x = some x := fun _ => rfl
  simp [JsonVal.getStr?, JsonVal.getArr?, JsonVal.getNat?,
    getField_head, getField_tail, JsonVal.asStr?, JsonVal.asArr?, JsonVal.asNat?,
    mapM_eq_some hStr]

/-- `CacheArtifact.fromJson?` is a left inverse to `CacheArtifact.toJson` (issue #139). -/
theorem CacheArtifact.fromJson?_toJson (a : CacheArtifact) :
    CacheArtifact.fromJson? a.toJson = some a := by
  cases a
  unfold CacheArtifact.toJson CacheArtifact.payloadFields CacheArtifact.fromJson?
  have hImp : ∀ kv : String × String,
      ((fun ij : JsonVal =>
          ((ij.getField? "module").bind JsonVal.asStr?).bind fun m =>
            ((ij.getField? "key").bind JsonVal.asStr?).bind fun k => some (m, k)) ∘
        fun x : String × String => JsonVal.obj [("module", .str x.1), ("key", .str x.2)]) kv = some kv := by
    intro ⟨m, k⟩
    simp [Function.comp, getField_head, getField_tail, JsonVal.asStr?]
  have hDecl : ∀ d : CacheDeclSummary,
      (CacheDeclSummary.fromJson? ∘ CacheDeclSummary.toJson) d = some d :=
    CacheDeclSummary.fromJson?_toJson
  simp [List.cons_append, List.nil_append, JsonVal.getStr?, JsonVal.getArr?, JsonVal.getNat?,
    getField_head, getField_tail, JsonVal.asStr?, JsonVal.asArr?, JsonVal.asNat?,
    mapM_eq_some hImp, mapM_eq_some hDecl]

private theorem wfList_map_str : ∀ (xs : List String), JsonVal.wfList (xs.map .str) = true
  | [] => rfl
  | _ :: xs => by rw [List.map_cons, JsonVal.wfList]; exact wfList_map_str xs

private theorem declSummary_toJson_wf (d : CacheDeclSummary) : d.toJson.wf = true := by
  unfold CacheDeclSummary.toJson
  simp [JsonVal.wf, JsonVal.wfFields, wfList_map_str]

private theorem wfList_map_decl :
    ∀ (ds : List CacheDeclSummary), JsonVal.wfList (ds.map CacheDeclSummary.toJson) = true
  | [] => rfl
  | d :: ds => by
      rw [List.map_cons, JsonVal.wfList, declSummary_toJson_wf d, Bool.true_and]
      exact wfList_map_decl ds

private theorem wfList_map_imp :
    ∀ (iks : List (String × String)),
      JsonVal.wfList (iks.map fun (m, k) => .obj [("module", .str m), ("key", .str k)]) = true
  | [] => rfl
  | (m, k) :: iks => by
      rw [List.map_cons, JsonVal.wfList]
      have hHead : (JsonVal.obj [("module", .str m), ("key", .str k)]).wf = true := by
        simp [JsonVal.wf, JsonVal.wfFields]
      rw [hHead, Bool.true_and]
      exact wfList_map_imp iks

private theorem CacheArtifact.toJson_wf (a : CacheArtifact) : a.toJson.wf = true := by
  unfold CacheArtifact.toJson CacheArtifact.payloadFields
  simp [JsonVal.wf, JsonVal.wfFields, wfList_map_imp, wfList_map_decl]

/-- Full string codec round-trip: `CacheArtifact.parse?` inverts `CacheArtifact.render`
    for every `CacheArtifact` (issue #139). -/
theorem CacheArtifact.parse?_render (a : CacheArtifact) :
    CacheArtifact.parse? a.render = some a := by
  unfold CacheArtifact.parse? CacheArtifact.render
  have hwf := CacheArtifact.toJson_wf a
  have hMin := minFuel_le_render_len a.toJson hwf
  have hLen : a.toJson.render.length = a.toJson.render.toList.length := rfl
  rw [parseJson_render a.toJson (max 131072 (a.toJson.render.length + 1)) hwf (by omega)]
  exact CacheArtifact.fromJson?_toJson a

/-- Every freshly constructed `CacheArtifact` from `buildCacheArtifacts` passes
    `artifactMismatch` (`= none`) against its matching `computeGraphKeys` entry (issue #139). -/
theorem artifactMismatch_buildCacheArtifacts (mode : String) (fuel : Nat) (checkerId : String)
    (files : ModulePath → Option String) (report : CheckV2Report)
    {art : CacheArtifact}
    (hMem : art ∈ buildCacheArtifacts mode fuel checkerId files report) :
    ∃ k ∈ computeGraphKeys mode fuel checkerId files report.v2Modules,
      k.modPath = art.moduleName ∧
      artifactMismatch mode fuel checkerId k art = none := by
  unfold buildCacheArtifacts at hMem
  rw [List.mem_filterMap] at hMem
  obtain ⟨k, hkMem, hkSome⟩ := hMem
  cases hFind : report.v1Report.modules.find? (fun m => modNameEq m.name k.mod) with
  | none => simp [hFind] at hkSome
  | some sm =>
      cases hChk : prettySModuleChecked sm with
      | error _ => simp [hFind, hChk] at hkSome
      | ok src =>
          simp only [hFind, hChk, Option.some.injEq] at hkSome
          subst hkSome
          refine ⟨k, hkMem, rfl, ?_⟩
          unfold artifactMismatch CacheArtifact.computePayloadHash CacheArtifact.payloadFields
          simp

/-- Every artifact `buildCacheArtifacts` builds stores a `v1Source` that `parseChars` reads back
    as the module this run checked under the artifact's own key, up to source positions
    (issue #150). A module whose printed `V1` does not parse back gets no artifact. -/
theorem buildCacheArtifacts_v1Source_roundTrip (mode : String) (fuel : Nat) (checkerId : String)
    (files : ModulePath → Option String) (report : CheckV2Report)
    {art : CacheArtifact}
    (hMem : art ∈ buildCacheArtifacts mode fuel checkerId files report) :
    ∃ k ∈ computeGraphKeys mode fuel checkerId files report.v2Modules,
      k.modPath = art.moduleName ∧
      ∃ sm ∈ report.v1Report.modules, modNameEq sm.name k.mod = true ∧
        ∃ m', parseChars art.v1Source.toList = .ok m' ∧ eraseModSpans m' = eraseModSpans sm := by
  unfold buildCacheArtifacts at hMem
  rw [List.mem_filterMap] at hMem
  obtain ⟨k, hkMem, hkSome⟩ := hMem
  cases hFind : report.v1Report.modules.find? (fun m => modNameEq m.name k.mod) with
  | none => simp [hFind] at hkSome
  | some sm =>
      cases hChk : prettySModuleChecked sm with
      | error _ => simp [hFind, hChk] at hkSome
      | ok src =>
          simp only [hFind, hChk, Option.some.injEq] at hkSome
          subst hkSome
          have hName := List.find?_some hFind
          exact ⟨k, hkMem, rfl, sm, List.mem_of_find?_eq_some hFind, hName,
            prettySModuleChecked_roundTrip hChk⟩

private def trustStep (hitMods : List ModulePath) (acc : List ModulePath) (k : ComputedModKey) :
    List ModulePath :=
  if hitMods.any (· == k.modPath) && k.importKeys.all (fun (m, _) => acc.any (· == m))
  then acc ++ [k.modPath] else acc

private theorem trustStep_subset {hitMods : List ModulePath} {x : ModulePath} :
    ∀ (ks : List ComputedModKey) (acc : List ModulePath),
      x ∈ acc → x ∈ ks.foldl (trustStep hitMods) acc
  | [], acc, hx => hx
  | k :: ks, acc, hx => by
      simp only [List.foldl_cons]
      apply trustStep_subset ks
      unfold trustStep
      split
      · exact List.mem_append_left _ hx
      · exact hx

private theorem trustFold_new_spec {hitMods : List ModulePath} {mp : ModulePath} :
    ∀ (ks : List ComputedModKey) (acc : List ModulePath),
      mp ∈ ks.foldl (trustStep hitMods) acc →
      mp ∈ acc ∨
        (mp ∈ hitMods ∧
          ∃ k ∈ ks, k.modPath = mp ∧
            ∀ imp ∈ k.importKeys, imp.1 ∈ ks.foldl (trustStep hitMods) acc)
  | [], acc, hMem => Or.inl hMem
  | k :: ks, acc, hMem => by
      simp only [List.foldl_cons] at hMem ⊢
      rcases trustFold_new_spec ks (trustStep hitMods acc k) hMem with hInStep | ⟨hHit, k', hk'Mem, hk'Mod, hk'Imps⟩
      · unfold trustStep at hInStep
        split at hInStep
        · rename_i hCond
          rcases List.mem_append.mp hInStep with hInAcc | hSing
          · exact Or.inl hInAcc
          · simp only [List.mem_singleton] at hSing
            subst hSing
            have hCond' := hCond
            simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, beq_iff_eq] at hCond'
            obtain ⟨⟨hm, hmMem, rfl⟩, hAllImps⟩ := hCond'
            refine Or.inr ⟨hmMem, k, List.mem_cons_self .., rfl, ?_⟩
            intro imp himp
            obtain ⟨m', hm'Acc, hm'Eq⟩ := hAllImps imp himp
            subst hm'Eq
            exact trustStep_subset ks _ (by
              unfold trustStep
              simp only [hCond, ↓reduceIte]
              exact List.mem_append_left _ hm'Acc)
        · exact Or.inl hInStep
      · exact Or.inr ⟨hHit, k', List.mem_cons_of_mem k hk'Mem, hk'Mod, hk'Imps⟩

/-- Trust-boundary invariant for `trustedModulePaths` (`feijoa check --trust-cache`):
    every trusted module path requires a valid 64-hex `checkerId`, is a verified cache hit in
    `res.hitMods`, and comes from a key in `res.keys` whose direct imports are all also in
    `trustedModulePaths checkerId res` (issue #139). -/
theorem trustedModulePaths_spec {checkerId : String} {res : CacheResolution} {mp : ModulePath}
    (hMem : mp ∈ trustedModulePaths checkerId res) :
    isCacheKey checkerId = true ∧
    mp ∈ res.hitMods ∧
    ∃ k ∈ res.keys, k.modPath = mp ∧
      ∀ imp ∈ k.importKeys, imp.1 ∈ trustedModulePaths checkerId res := by
  unfold trustedModulePaths at hMem ⊢
  by_cases hKey : isCacheKey checkerId = true
  · have hFoldEq :
        res.keys.foldl (fun acc k =>
          if res.hitMods.any (· == k.modPath) && k.importKeys.all (fun (m, _) => acc.any (· == m))
          then acc ++ [k.modPath] else acc) [] =
        res.keys.foldl (trustStep res.hitMods) [] := rfl
    simp only [hKey, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hMem ⊢
    rw [hFoldEq] at hMem ⊢
    rcases trustFold_new_spec res.keys [] hMem with hNil | ⟨hHit, k, hkMem, hkMod, hkImps⟩
    · cases hNil
    · exact ⟨trivial, hHit, k, hkMem, hkMod, hkImps⟩
  · have hKeyF : isCacheKey checkerId = false := Bool.eq_false_iff.mpr hKey
    simp [hKeyF] at hMem

end Feijoa.CLI
