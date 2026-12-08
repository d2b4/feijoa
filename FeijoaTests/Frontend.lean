import FeijoaTests.Frontend.Basic
import FeijoaTests.Frontend.Multi
import FeijoaTests.Frontend.F2
import FeijoaTests.Frontend.F5b
import FeijoaTests.Frontend.F6

/-!
# `V1` Annotated Front-End Unit & Negative Test Barrel (`FeijoaTests.Frontend`)

Re-exports the modular `FeijoaTests.Frontend.{Basic,Multi,F2,F5b,F6}` shards so
`lake build FeijoaTests.Frontend` elaborates all `V1` kernel-checked (`by decide`)
and `#guard` suites in parallel across CPU cores (`~2×` faster full rebuilds and
`< 135 s` max single-module time, while preserving all kernel checks per issue #54)
and allows targeted `lake build FeijoaTests.Frontend.<Shard>` iteration (`~1.5 s`
for `F6`).
-/
