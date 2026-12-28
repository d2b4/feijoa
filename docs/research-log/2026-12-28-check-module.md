# 2026-12-28 — Checking every library module alone takes 13 s

- **Question:** does `feijoa check-module` accept every library module over the checked interfaces of its imports, and what does each check cost as a run of its own?
- **Method:** [check_modules.py](../experiments/object-files/check_modules.py) runs the command on the 132 modules, imports first, one at a time. Each run reads the files that the runs before it wrote. It checks every module a second time with the files given in reverse, and compares the bytes. One run on a 4-core cloud worker, on the change that added the command. The core files existed already.
- **Result:** all 132 modules pass, and the order of the files changes nothing.

| | Time |
| --- | ---: |
| All 132 checks, one after the other | 12.7 s |
| Slowest (`Numbers.CutsMinMax`) | 1.1 s |

- The times include starting the program, reading and writing the files, and the digests. The checked interfaces and check records take 3.0 MB together.
- **This is not yet a check of the library.** Nothing compares the records with each other, so a full check still runs.
- **The format version stayed 2,** although the change gave the check record three more fields. No command had written a check record before, so no file with the old fields exists.
- **Replay:** the first lines of the script say how.
