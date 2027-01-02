import FeijoaTests.Surface.Core
import FeijoaTests.Surface.InstanceSlotTypes
import FeijoaTests.Surface.TrailingImplicits
import FeijoaTests.Surface.ExpectedApp
import FeijoaTests.Surface.UninferableElim
import FeijoaTests.Surface.Hints
import FeijoaTests.Surface.Hygiene
import FeijoaTests.Surface.NamedTypes
import FeijoaTests.Surface.Numbered
import FeijoaTests.Surface.ImportLocality
import FeijoaTests.Surface.ObjectFile
import FeijoaTests.Surface.CheckedFile
import FeijoaTests.Surface.Join
import FeijoaTests.Surface.LevelEquality
import FeijoaTests.Surface.Features
import FeijoaTests.Surface.Recent
import FeijoaTests.Surface.InstanceArgs
import FeijoaTests.Surface.InstanceMethods
import FeijoaTests.Surface.InstanceDeclared
import FeijoaTests.Surface.InstanceClassName
import FeijoaTests.Surface.ErrorPositions
import FeijoaTests.Surface.TypeEquations
import FeijoaTests.Surface.TypeLevels
import FeijoaTests.Surface.TypeNames

/-!
# Surface Front-End Unit & Negative Test Barrel (`FeijoaTests.Surface`)

Re-exports the modular `FeijoaTests.Surface.{Core,Cache,Hygiene,Features,Recent}` shards
so `bash scripts/bazel.sh build //:FeijoaTests.Surface` checks all surface tests in parallel while individual
shards (`~550–1,400` LOC) rebuild in seconds during targeted iteration.
-/
