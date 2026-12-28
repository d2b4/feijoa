import Feijoa.Frontend.AST
import Feijoa.Frontend.Resolve.Graph
import Feijoa.Frontend.Surface.AST

/-!
# Checked interfaces

What the check of a module leaves for the checks of the modules that import it. `Link.View` puts
views together from these, and `ObjectFile.Checked` stores them in files.
-/

namespace Feijoa.Frontend

open Feijoa.Syntax

/-- What an importer's check needs to know of a declaration. `core` has no proof, and `axioms` are
    the axioms that the declaration rests on. -/
structure IfaceDecl where
  name : Name
  kind : SDeclKind
  core : Decl
  axioms : List DeclId
  deriving DecidableEq

/-- What the check of a module writes for the checks of its importers. The number `c` in it stands
    for the `c`-th name of `refs`, which are declarations of other modules, and after those for the
    module's own declarations in order. -/
structure CheckedInterface where
  name : ModName
  refs : List (ModName × Name)
  decls : List IfaceDecl
  deriving DecidableEq

namespace Surface

/-- What the matcher's check of a module writes for the checks of its importers: the modules it
    imports directly, and the entries of its declarations, the last one first. -/
structure MatchInterface where
  name : ModName
  imports : List ModName
  entries : SurfaceMetaEnv
  deriving DecidableEq

end Surface

end Feijoa.Frontend
