import Feijoa.CLI.Check.Defs

namespace Feijoa.CLI

open Feijoa.Frontend

/-! ## 1. Pure Data Structures & Candidate Paths -/

/-- A file found at a candidate path: its canonical `realPath` (after symlink resolution)
    and its readable content (`none` when reading failed). -/
structure FileEntry (RealPath : Type) where
  realPath : RealPath
  content? : Option String
  deriving DecidableEq, Repr

/-- Pure outcome of resolving one imported module `mod`. -/
inductive ResolveImportResult (Path RealPath Mod : Type) where
  | offered (path : Path) (entry : FileEntry RealPath)
  | nonOfferFallback (path : Path) (entry : FileEntry RealPath)
  | missing
  | ambiguous (mod : Mod) (first second : Path × FileEntry RealPath)
  deriving DecidableEq, Repr

/-- The paths at which an import of module `mp` is looked up under `dir`, in canonical order:
    `dir/A/B.fj`, `dir/B.fj`, `dir/A.B.fj`. Shared by batch (`Main.lean`), `feijoa lsp`, and
    `feijoa resolve`. -/
def candidatePathsIn (dir : System.FilePath) (mp : ModulePath) : List System.FilePath :=
  match (mp.splitOn ".").reverse with
  | [] => []
  | last :: revInit =>
      [(revInit.reverse.foldl (fun p seg => p / seg) dir) / s!"{last}.fj",
       dir / s!"{last}.fj", dir / s!"{mp}.fj"]

/-! ## 2. Pure Unified Import Resolution (`resolveImport`) -/

/-- An existing file offers module `mp` iff its header names `mp` or cannot be read (`none`).
    A file whose header names a different module is not an offer. -/
def isOfferFor {RealPath Mod : Type} [DecidableEq Mod]
    (headerOf : String → Option Mod) (mp : Mod) (e : FileEntry RealPath) : Bool :=
  match e.content?.bind headerOf with
  | some h => decide (h = mp)
  | none => true

/-- First candidate path in `cs` that exists in `files` and offers `mp`. -/
def firstOfferIn {Path RealPath Mod : Type} [DecidableEq Mod]
    (headerOf : String → Option Mod)
    (files : Path → Option (FileEntry RealPath)) (mp : Mod) :
    List Path → Option (Path × FileEntry RealPath)
  | [] => none
  | p :: ps =>
      match files p with
      | some e => if isOfferFor headerOf mp e then some (p, e) else firstOfferIn headerOf files mp ps
      | none => firstOfferIn headerOf files mp ps

/-- The file `dir` offers for module `mp`: its first existing candidate path whose header
    names `mp` or cannot be read. -/
def dirOffer {Dir Path RealPath Mod : Type} [DecidableEq Mod]
    (candidates : Dir → Mod → List Path)
    (headerOf : String → Option Mod)
    (files : Path → Option (FileEntry RealPath))
    (dir : Dir) (mp : Mod) : Option (Path × FileEntry RealPath) :=
  firstOfferIn headerOf files mp (candidates dir mp)

/-- Deduplicate candidate offers by `realPath`, preserving first occurrence order. -/
def dedupOffersByRealPathAux {Path RealPath : Type} [DecidableEq RealPath]
    (acc : List (Path × FileEntry RealPath)) :
    List (Path × FileEntry RealPath) → List (Path × FileEntry RealPath)
  | [] => acc
  | o :: os =>
      if acc.any (fun a => decide (a.2.realPath = o.2.realPath)) then
        dedupOffersByRealPathAux acc os
      else
        dedupOffersByRealPathAux (acc ++ [o]) os

/-- Deduplicate candidate offers by `realPath`. -/
def collectDistinctOffers {Path RealPath : Type} [DecidableEq RealPath]
    (offers : List (Path × FileEntry RealPath)) : List (Path × FileEntry RealPath) :=
  dedupOffersByRealPathAux [] offers

/-- First candidate path in `cs` that exists in `files` (regardless of its module header). -/
def firstExisting {Path RealPath : Type}
    (files : Path → Option (FileEntry RealPath)) :
    List Path → Option (Path × FileEntry RealPath)
  | [] => none
  | p :: ps =>
      match files p with
      | some e => some (p, e)
      | none => firstExisting files ps

/-- Unified pure import resolver for batch (`Main.lean`), `feijoa lsp`, and `feijoa resolve`. -/
def resolveImport {Dir Path RealPath Mod : Type} [DecidableEq RealPath] [DecidableEq Mod]
    (candidates : Dir → Mod → List Path)
    (headerOf : String → Option Mod)
    (roots : List Dir)
    (fallbackDir? : Option Dir)
    (files : Path → Option (FileEntry RealPath))
    (mp : Mod) : ResolveImportResult Path RealPath Mod :=
  let rawOffers := roots.filterMap (fun r => dirOffer candidates headerOf files r mp)
  match collectDistinctOffers rawOffers with
  | [(p, e)] => .offered p e
  | o1 :: o2 :: _ => .ambiguous mp o1 o2
  | [] =>
      match fallbackDir?.bind (fun fb => dirOffer candidates headerOf files fb mp) with
      | some (p, e) => .offered p e
      | none =>
          let searchDirs := match fallbackDir? with | some fb => roots ++ [fb] | none => roots
          let allCands := searchDirs.foldr (fun d acc => candidates d mp ++ acc) []
          match firstExisting files allCands with
          | some (p, e) => .nonOfferFallback p e
          | none => .missing


end Feijoa.CLI
