# 2026-12-27 — Resolving Names Against Visible Symbols Only

- **Finding:** resolving names took more time than the kernel when the library's core was checked. Every name lookup scanned the whole symbol table. Scanning only the entries that a declaration can refer to more than halves that time.
- **Change:** `checkOneDecl` and `assumeOneDecl` pass `visibleSyms` to `elabDecl`: the entries of the declaration's own module and of its direct imports. `elabDecl_visibleSyms` proves that the result is the same, including the error.
- **Measured** on the 1,801 declarations of `lib/Lib.fj` and everything it imports, each stage timed per declaration and summed, in one process on a 4-core cloud container. Elaboration from source is not included.

  | Stage | Before | After |
  | --- | ---: | ---: |
  | Resolve names and build core | 4.0 s | 1.7 s |
  | Kernel | 3.4 s | unchanged |
  | Assumptions of each declaration | 0.9 s | unchanged |

  A second run on a slower moment of the same machine gave 5.4 s and 2.5 s. In it, building the visible lists took 0.3 s, and they held 35% of the entries.
- **What it is worth:** a check of the library from source takes about 60 s, nearly all of it in the elaborator, so it gains only about 2 s. The gain matters once elaborated modules are read from object files ([#457](https://github.com/d2b4/feijoa/pull/457)), because then these stages are most of the work.
- **Not done:** a table indexed by name would remove the scan altogether. It would replace the list in `ElaboratesDecl` and the proofs about it. What remains to be gained is at most the 1.7 s above.
