# Programs that use ordered maps

These programs use the maps of [`lib/Programs/`](../../lib/Programs/OrderedMap.fj) that keep their keys in order. Each takes the map as an argument, so its theorem holds for every implementation, and one line chooses the implementation that runs.

| File | What it has |
| --- | --- |
| [Bookings.fj](Bookings.fj) | Bookings of one room. A request is refused if it overlaps a booking, and looking at one entry of the map is enough to know. No two bookings overlap, whatever the requests were |
| [Leaderboard.fj](Leaderboard.fj) | Scores with the number of players that have each. It counts the players between two scores, and finds the best score and the nearest one at or above a given score |
| [WrongMaps.fj](WrongMaps.fj) | Ordered maps that are wrong on purpose, and the law that rejects each |
| [Runs.fj](Runs.fj) | Programs that write, delete, look up and list entries, for tests and timing |

Start with the first section of `Bookings.fj`, which is the program. Check a file, and run a program:

```sh
roots="--root lib --root examples/ordered_maps"
.bazel/bin/bin/feijoa check $roots examples/ordered_maps/Bookings.fj
.bazel/bin/bin/feijoa extract $roots examples/ordered_maps/Bookings.fj --entry OrderedExamples.Bookings.schedule_list \
  --run '[[[9,10],[13,15],[14,16],[10,12]]]'
```

There are four requests, from 9 to 10, from 13 to 15, from 14 to 16 and from 10 to 12. The third is refused, because it overlaps the second. `schedule_tree` is the same program with the fast map, whose code takes the C compiler longer.

The [report](../../docs/experiments/m12-12-ordered-maps.md) says what is proved, what is only tested, and how fast the map is.
