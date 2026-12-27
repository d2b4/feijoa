import FeijoaTests.Frontend.Basic
import FeijoaTests.Frontend.Multi
import FeijoaTests.Frontend.Link
import FeijoaTests.Frontend.LinkMatcher
import FeijoaTests.Frontend.F2
import FeijoaTests.Frontend.F5b
import FeijoaTests.Frontend.F6

/-!
# `V1` Annotated Front-End Unit & Negative Test Barrel (`FeijoaTests.Frontend`)

Re-exports the `FeijoaTests.Frontend.{Basic,Multi,Link,LinkMatcher,F2,F5b,F6}` shards. Their end-to-end
checks run as `#guard`s; `Basic` keeps one kernel-checked (`by decide`) witness
(docs/testing.md §6, issue #54).
-/
