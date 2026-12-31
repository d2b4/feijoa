# 2026-12-27 — Resolving Names Against Visible Symbols Only

- **Finding:** resolving names took more time than the kernel when the library's core was checked. Every name lookup scanned the whole symbol table. Scanning only the entries that a declaration can refer to more than halves that time.
- **Change:** `checkOneDecl` and `assumeOneDecl` pass `visibleSyms` to `elabDecl`: the entries of the declaration's own module and of its direct imports. `elabDecl_visibleSyms` proves that the result is the same, including the error.
- **Proofs:** `#print axioms Feijoa.Frontend.elabDecl_visibleSyms` gives `[propext, Quot.sound]`.
- **Run time** on the 1,801 declarations of `lib/Lib.fj` and everything it imports, each stage timed per declaration and summed, in one process on a 4-core cloud container. The code is `3cf8a9d` of [#466](https://github.com/d2b4/feijoa/pull/466) on base `7bfb249`, with Lean 4.36.0. Elaboration from source is not included.

  | Stage | All symbols | Visible symbols |
  | --- | ---: | ---: |
  | Resolve names and build core | 3.7 s | 1.7 s |
  | Kernel | 3.2 s | not affected |
  | Assumptions of each declaration | 0.9 s | not affected |

  Two earlier runs of the same measurement gave 4.0 s and 1.7 s, and 5.4 s and 2.5 s at a slower moment. In the last one, building the visible lists took 0.3 s. They held 35% of the entries.
- **Since then** (2026-12-31, [#620](https://github.com/d2b4/feijoa/issues/620)): an index by name took the place of `visibleSyms`, which is gone. The replay below needs the commit named above.
- **Replay:** in a scratch copy of the repository, copy [`Stages.lean`](../experiments/visible-symbols/Stages.lean) to the root, add `[[lean_exe]]` with `name = "stages"` and `root = "Stages"` to `lakefile.toml`, and run `lake build stages && .lake/build/bin/stages Lib lib` (about a minute after the build). It also checks that both ways give the same core for every declaration.
- **What it is worth:** a check of the library from source takes about 60 s, nearly all of it in the elaborator, so it gains only about 2 s. The gain matters once elaborated modules are read from object files ([the design](../design/object-files.md)), because then these stages are most of the work.
- **Not done:**
  - *An index by name* would remove the scan altogether. As with `visibleSyms`, it needs only a proof that its lookup agrees with `resolveGlobal` and `resolveQualGlobal`; `ElaboratesDecl` and the proofs about it can stay. At most the 1.7 s above remains to be gained.
  - *Filtering once per module* instead of once per declaration would save at most the 0.3 s, and needs a second path through `checkOneDecl`.
