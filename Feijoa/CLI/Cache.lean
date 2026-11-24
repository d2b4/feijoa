import Feijoa.CLI.Json
import Feijoa.CLI.Check

/-!
# Content-Addressed `.fjc` Disk Module Cache (`Feijoa.CLI.Cache`)

Implements Feijoa's Phase 7b (`V3`, ADR-16) revalidated checked-module disk cache:
- Deterministic 64-bit FNV-1a content & transitive dependency fingerprinting (`fnv1a64`).
- Versioned `feijoa-cache-v1` `.fjc` JSON artifact serialization & parsing.
- Safe cache path sanitization (`cacheFilePath`).
- Pure hint-resolution pass (`resolveCacheHints`) verifying schema version, mode, fuel,
  exact `sourceHash`, exact transitive `depHashes`, `artifactHash`, and `parseChars`
  before supplying cached canonical `V1` `SModule` hints to the verified
  `checkV2CharModulesWithHints` / `checkV2CharModulesWithHintsStrict` gate.

Trust boundary (ADR-16): disk `.fjc` files stay 100% OUTSIDE the soundness TCB.
Batch `feijoa check --cache-dir` always re-runs `Validate.lean` (`V2ModsMatch`) and
the verified `V1` kernel (`SigWf`), guaranteed by `checkV2CharModulesWithHints_sound`.
-/

namespace Feijoa.CLI

open Feijoa.Frontend
open Feijoa.Frontend.V2

/-- Active `.fjc` artifact format schema identifier (pinned to frozen `F1`–`F5c`). -/
def cacheSchemaVersion : String := "feijoa-cache-v1"

/-! ## 1. Deterministic 64-Bit FNV-1a Fingerprinting -/

private def fnvOffsetBasis : UInt64 := 0xcbf29ce484222325
private def fnvPrime : UInt64 := 0x100000001b3

/-- Deterministic 64-bit FNV-1a hash over the UTF-8 bytes of `s`. -/
def fnv1a64 (s : String) : UInt64 :=
  s.toUTF8.foldl (fun h b => (h ^^^ b.toUInt64) * fnvPrime) fnvOffsetBasis

private def hexChar (n : Nat) : Char :=
  match n % 16 with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3' | 4 => '4'
  | 5 => '5' | 6 => '6' | 7 => '7' | 8 => '8' | 9 => '9'
  | 10 => 'a' | 11 => 'b' | 12 => 'c' | 13 => 'd' | 14 => 'e' | _ => 'f'

/-- Render a `UInt64` as a fixed-width 16-char lowercase hexadecimal string. -/
def uint64ToHex16 (x : UInt64) : String :=
  let rec go : Nat → UInt64 → List Char → String
    | 0, _, acc => String.ofList acc
    | n + 1, v, acc => go n (v >>> 4) (hexChar (v &&& 0xF).toNat :: acc)
  go 16 x []

/-- Content fingerprint combining 64-bit FNV-1a hash and exact character count. -/
def sourceFingerprint (src : String) : String :=
  s!"{uint64ToHex16 (fnv1a64 src)}:{src.length}"

/-- Deterministic transitive artifact hash over all cache-key inputs. -/
def computeArtifactHash (schemaVersion mode modName : String) (fuel : Nat)
    (sourceHash : String) (depHashes : List (String × String)) : String :=
  let depStr := String.intercalate ";" (depHashes.map fun (m, h) => s!"{m}={h}")
  let payload := s!"{schemaVersion}|{mode}|{modName}|{fuel}|{sourceHash}|{depStr}"
  uint64ToHex16 (fnv1a64 payload)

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
  sourceHash : String
  depHashes : List (String × String)
  artifactHash : String
  v1Source : String
  declarations : List CacheDeclSummary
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

def CacheArtifact.toJson (a : CacheArtifact) : JsonVal :=
  .obj [
    ("schemaVersion", .str a.schemaVersion),
    ("mode", .str a.mode),
    ("moduleName", .str a.moduleName),
    ("fuel", .int a.fuel),
    ("sourceHash", .str a.sourceHash),
    ("depHashes", .arr (a.depHashes.map fun (m, h) =>
      .obj [("module", .str m), ("artifactHash", .str h)])),
    ("artifactHash", .str a.artifactHash),
    ("v1Source", .str a.v1Source),
    ("declarations", .arr (a.declarations.map CacheDeclSummary.toJson))
  ]

def CacheArtifact.render (a : CacheArtifact) : String :=
  a.toJson.render

def CacheArtifact.fromJson? (j : JsonVal) : Option CacheArtifact := do
  let schemaVersion ← j.getStr? "schemaVersion"
  let mode ← j.getStr? "mode"
  let moduleName ← j.getStr? "moduleName"
  let fuel ← j.getNat? "fuel"
  let sourceHash ← j.getStr? "sourceHash"
  let depsArr ← j.getArr? "depHashes"
  let depHashes ← depsArr.mapM fun dj => do
    let m ← dj.getStr? "module"
    let h ← dj.getStr? "artifactHash"
    some (m, h)
  let artifactHash ← j.getStr? "artifactHash"
  let v1Source ← j.getStr? "v1Source"
  let declsArr ← j.getArr? "declarations"
  let declarations ← declsArr.mapM CacheDeclSummary.fromJson?
  some { schemaVersion, mode, moduleName, fuel, sourceHash, depHashes, artifactHash, v1Source, declarations }

def CacheArtifact.parse? (raw : String) : Option CacheArtifact :=
  match parseJson raw with
  | .ok j => CacheArtifact.fromJson? j
  | .error _ => none

/-! ## 3. Safe Cache File Naming & Pure Fingerprint / Hint Resolution -/

private def isSafeCacheChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '-' || c == '.'

/-- Map a dot-separated `ModulePath` to a safe flat `.fjc` filename inside `cacheDir`. -/
def cacheFileName (modPath : ModulePath) : String :=
  let cleaned := String.ofList (modPath.toList.map fun c => if isSafeCacheChar c then c else '_')
  let safe := if cleaned.isEmpty || cleaned == "." || cleaned == ".." then "_module" else cleaned
  s!"{safe}.fjc"

def cacheFilePath (cacheDir : System.FilePath) (modPath : ModulePath) : System.FilePath :=
  cacheDir / cacheFileName modPath

/-- Computed fingerprint metadata for one module in a topological graph. -/
structure ComputedModKey where
  mod : ModName
  modPath : ModulePath
  sourceHash : String
  depHashes : List (String × String)
  artifactHash : String
  deriving DecidableEq, Repr

/-- Compute deterministic `(sourceHash, depHashes, artifactHash)` for a topologically
    ordered module list. -/
def computeGraphKeys (mode : String) (fuel : Nat) (files : ModulePath → Option String)
    (mods : List V2Module) : List ComputedModKey :=
  let rec go (acc : List ComputedModKey) : List V2Module → List ComputedModKey
    | [] => acc.reverse
    | m :: ms =>
        let mp := modNameToPath m.name
        let src := (files mp).getD ""
        let sh := sourceFingerprint src
        let depHs := (m.imports.map Prod.snd).map fun imp =>
          let impPath := modNameToPath imp
          let h :=
            match acc.find? (fun k => k.modPath == impPath) with
            | some k => k.artifactHash
            | none => "missing"
          (impPath, h)
        let ah := computeArtifactHash cacheSchemaVersion mode mp fuel sh depHs
        let key : ComputedModKey :=
          { mod := m.name, modPath := mp, sourceHash := sh, depHashes := depHs, artifactHash := ah }
        go (key :: acc) ms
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

/-- Pure hint resolution: matches disk `.fjc` artifacts against `(schemaVersion, mode, fuel,
    sourceHash, depHashes, artifactHash)` and parses cached `v1Source` via verified `parseChars`.
    Records `tamperedMods` whenever a hash-matching artifact carries unparseable `v1Source`. -/
def resolveCacheHints (mode : String) (fuel : Nat) (files : ModulePath → Option String)
    (mods : List V2Module) (diskArtifacts : ModulePath → Option CacheArtifact) : CacheResolution :=
  let keys := computeGraphKeys mode fuel files mods
  let init : CacheResolution :=
    { keys := keys, hints := [], hitMods := [], missMods := [], tamperedMods := [] }
  keys.foldl (fun acc k =>
    match diskArtifacts k.modPath with
    | none => { acc with missMods := acc.missMods ++ [k.modPath] }
    | some art =>
        let headerMatch :=
          art.schemaVersion == cacheSchemaVersion &&
          art.mode == mode &&
          art.moduleName == k.modPath &&
          art.fuel == fuel &&
          art.sourceHash == k.sourceHash &&
          art.depHashes == k.depHashes &&
          art.artifactHash == k.artifactHash
        if !headerMatch then
          { acc with missMods := acc.missMods ++ [k.modPath] }
        else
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
                tamperedMods := acc.tamperedMods ++ [(k.modPath, "cached v1Source failed V1 parse")] }
  ) init

/-- Build fresh `CacheArtifact`s for every checked module in `report` ready to persist to disk. -/
def buildCacheArtifacts (mode : String) (fuel : Nat) (files : ModulePath → Option String)
    (report : CheckV2Report) : List CacheArtifact :=
  let keys := computeGraphKeys mode fuel files report.v2Modules
  keys.filterMap fun k =>
    match report.v1Report.modules.find? (fun m => modNameEq m.name k.mod) with
    | none => none
    | some sm =>
        let decls := report.v1Report.decls.filter (fun cd => modNameEq cd.mod k.mod)
        let summaries := decls.map fun cd =>
          { name := nameToString cd.source.name
            kind := declKindToString cd.source.kind
            levelParams := cd.source.levelParams.map nameToString
            declId := cd.declId
            line := cd.source.span.line
            col := cd.source.span.col
            assumptions := cd.assumptions.map (lookupDeclLabel report.v1Report.decls) }
        some {
          schemaVersion := cacheSchemaVersion
          mode := mode
          moduleName := k.modPath
          fuel := fuel
          sourceHash := k.sourceHash
          depHashes := k.depHashes
          artifactHash := k.artifactHash
          v1Source := prettySModule sm
          declarations := summaries
        }

/-! ## 4. Thin IO Cache Load / Save Helpers -/

/-- Read any existing `.fjc` artifacts for `mods` from `cacheDir` (missing or invalid files
    silently yield `none` so normal cache misses never fail). -/
def loadDiskArtifactsIO (cacheDir : System.FilePath) (mods : List V2Module) :
    IO (ModulePath → Option CacheArtifact) := do
  let mut loaded : List (ModulePath × CacheArtifact) := []
  for m in mods do
    let mp := modNameToPath m.name
    let p := cacheFilePath cacheDir mp
    if ← p.pathExists then
      try
        let raw ← IO.FS.readFile p
        match CacheArtifact.parse? raw with
        | some art => loaded := (mp, art) :: loaded
        | none => pure ()
      catch _ => pure ()
  pure fun mp => (loaded.find? (fun e => e.1 == mp)).map Prod.snd

/-- Persist freshly verified `.fjc` artifacts into `cacheDir` (creating the directory if needed). -/
def writeDiskArtifactsIO (cacheDir : System.FilePath) (arts : List CacheArtifact) :
    IO (Except String Unit) := do
  try
    IO.FS.createDirAll cacheDir
    for a in arts do
      IO.FS.writeFile (cacheFilePath cacheDir a.moduleName) a.render
    return .ok ()
  catch e =>
    return .error s!"failed to write cache artifacts under '{cacheDir}': {e}"

end Feijoa.CLI
