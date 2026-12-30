# 2026-12-30 — With Bazel's Files, the Server's First Check Takes 6 Instead of 39 Seconds

- **Question:** how long does an agent wait for the first check of a session, and how much of it goes away if `feijoa lsp` takes the elaborations of the imports from the files that Bazel made?
- **Change:** `feijoa lsp --objects DIR` reads the interface files and core files in `DIR` at the start. The matcher and the kernel still check everything. [The design](../design/object-files.md#step-2-read-the-files-that-bazel-made) has the reasons and the proofs.
- **How long it takes without files.** `feijoa check` ran once on modules at the quantiles of the library's 149 modules by size, on `b813dc5`: 0.1 s at one quarter (`Hierarchy.LatticeOfOrder`), 1.2 s at the middle, 14.1 s at three quarters (`Numbers.CutsMult`) and 37.2 s at nine tenths (`Reals.Inequalities`). The largest, `Analysis.IntermediateValue`, took 40.0 s.
- **Method:** one new server for each cell, on a 4-core cloud worker with nothing else running, each measured once. Both columns use the same build of `feijoa`. "Start" ends when the server has answered `initialize`. Memory is the resident size after the check.

  | Module | Imports | First check without files | Start with files | First check with files | Memory without and with |
  | --- | ---: | ---: | ---: | ---: | ---: |
  | `Analysis.IntermediateValue` | 85 | 39.3 s | 0.31 s | 6.0 s | 188 and 163 MB |
  | `Reals.Inequalities` | 69 | 36.3 s | 0.27 s | 5.3 s | 169 and 150 MB |
  | `Numbers.CutsMult` | 45 | 14.0 s | 0.27 s | 3.2 s | 87 and 100 MB |
  | `Numbers.CutsAdd` | 42 | 8.5 s | 0.27 s | 5.4 s | 88 and 108 MB |
  | `Hierarchy.LatticeOfOrder` | 8 | 0.1 s | 0.27 s | 0.1 s | 22 and 64 MB |

- **Small modules start later.** The server reads the files of all 150 modules (2.7 MB) whatever it is going to check, which costs 0.3 s and about 40 MB. A session pays this once.
- **The open module is what is left** of `Numbers.CutsAdd`: elaborating it alone takes 4.3 s ([earlier entry](2026-12-30-server-keeps-elaborations.md)).
- **Edits to an import** work as before. In one session of [server_times.py](../experiments/object-files/server_times.py) on `Analysis.IntermediateValue`, with edits in `Reals.Inequalities`, a check took 5.7 s after a comment in the import, 8.2 s after a new `def` and 7.3 s after a mistake.
- **Proofs:** `checkDepsPrefix_faithful` and `ObjectsWritten.faithful` print `[propext, Quot.sound]`.
- **Replay:** `bash scripts/bazel.sh build //lib/...`, then `python3 docs/experiments/object-files/server_times.py Analysis.IntermediateValue Reals.Inequalities`. For the time without files, copy `.bazel/bin/bin/feijoa` to a folder of its own and run the same script with `FEIJOA_BIN` set to the copy, because the tools look for the files beside the program. Its first line then says `'reusedDepElabs': 0`.
