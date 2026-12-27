import FeijoaTests.V2.Core
import FeijoaTests.V2.InstanceSlotTypes
import FeijoaTests.V2.TrailingImplicits
import FeijoaTests.V2.ExpectedApp
import FeijoaTests.V2.UninferableElim
import FeijoaTests.V2.Hints
import FeijoaTests.V2.Hygiene
import FeijoaTests.V2.ImportLocality
import FeijoaTests.V2.ObjectFile
import FeijoaTests.V2.LevelEquality
import FeijoaTests.V2.Features
import FeijoaTests.V2.Recent
import FeijoaTests.V2.InstanceArgs
import FeijoaTests.V2.InstanceMethods
import FeijoaTests.V2.InstanceDeclared
import FeijoaTests.V2.InstanceClassName

/-!
# `V2` Front-End Unit & Negative Test Barrel (`FeijoaTests.V2`)

Re-exports the modular `FeijoaTests.V2.{Core,Cache,Hygiene,Features,Recent}` shards
so `bash scripts/bazel.sh build //:FeijoaTests.V2` checks all `V2` tests in parallel while individual
shards (`~550–1,400` LOC) rebuild in seconds during targeted iteration.
-/
