# Programs that use ordered maps

An [ordered map](../../lib/Programs/OrderedMap.fj) supports queries about neighboring keys. For example, the booking system maps each start time to its end time. To check a proposed interval `[s,e)`, it suffices to inspect the last booking that starts before `e`. If that booking ends by `s`, every earlier booking does too.

| File | What to look for |
| --- | --- |
| [Bookings.fj](Bookings.fj) | `no_overlap` proves that the accepted bookings never overlap, for any sequence of requests. |
| [Leaderboard.fj](Leaderboard.fj) | Counts players in a score range and finds the highest score or the least score at or above a threshold. |
| [WrongMaps.fj](WrongMaps.fj) | Deliberately faulty implementations and the laws they violate. |
| [Runs.fj](Runs.fj) | Workloads for testing and timing insertion, deletion, lookup, and enumeration. |

## Check and run the booking system

After [building Feijoa](../../README.md#building), run the following commands from the repository root.

```sh
roots="--root lib --root examples/ordered_maps"
.bazel/bin/bin/feijoa check $roots examples/ordered_maps/Bookings.fj
.bazel/bin/bin/feijoa extract $roots examples/ordered_maps/Bookings.fj --entry OrderedExamples.Bookings.schedule_list \
  --run '[[[9,10],[13,15],[14,16],[10,12]]]'
```

The request `[14,16]` overlaps `[13,15]` and is rejected. The last request, `[10,12]`, starts exactly when `[9,10]` ends, so the system accepts it.

The proof applies to both `schedule_list` (an ordered list) and `schedule_tree` (a B-tree). Change the entry point to `OrderedExamples.Bookings.schedule_tree` to run the same workload with the tree. The [ordered map report](../../docs/experiments/m12-12-ordered-maps.md) compares the implementations.
