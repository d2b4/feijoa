# 2026-12-27 — Every library module passes when it is checked alone

- **Question:** do real modules pass when each is checked over the checked interfaces of its imports, and what do those files cost? The [design](../design/object-files.md) replaces the full check with such checks later.
- **Method:** a prototype ([CheckAlone.lean](../experiments/object-files/CheckAlone.lean)) takes the library's sources and core files, imports first. For each module it puts the view together from the files that it wrote for the imports (`viewOf`), runs name lookup, the kernel and the matcher on the module alone, writes the checked interface and reads it back. One process on a 4-core cloud worker, on the change that added the format.
- **Result:** all 132 modules pass, and each file reads back the same.

| Part | All 132 modules | Slowest module |
| --- | ---: | ---: |
| Put the view together | 150.7 s | 7.9 s (`Lib`, 2,741 declarations) |
| Name lookup, kernel and matcher | 8.2 s | 1.3 s (`Numbers.CutsMinMax`) |
| Make the file and compare it | 0.7 s | 0.02 s |
| Read the file | 0.1 s | 0.002 s |

- **The view is slow because of how it looks names up.** `viewOf` searches a list for every number in every term. It was written for the proofs. Before a command uses it, it needs a table, with a proof that the result is the same.
- **The files take 2.7 MB,** most of it the names that the numbers in a file stand for. `interfaceOf` lists every declaration that the check saw, used or not.
- **Replay:** copy `CheckAlone.lean` to `tools/`, add `"CheckAlone": "tools"` to the list of modules in `MODULE.bazel` and a `lean_binary` with `main = ":CheckAlone"` to `BUILD.bazel`, build it and `//lib:modules`, and run it with an output folder and the lines that `docs/experiments/object-files/check_order.py` prints.
