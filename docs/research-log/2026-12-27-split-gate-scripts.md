# 2026-12-27 — A library change runs only part of the two gate scripts again

- **Why:** `//:boundaries_test` and `//:extraction_test` declared all of `lib/`, so every change to the library ran both scripts from the start. Most of their sections read nothing there.
- **Change:** each script is now two Bazel tests. The 12 of 47 sections in `tests/boundaries.sh` and 12 of 34 in `tests/extraction.sh` whose first line is `# Reads lib/.` run in `//:boundaries_library_test` and `//:extraction_library_test`. All others run in the tests with the old names, where there is no `lib/`. The scripts still run every section, and `--filter` still searches all of them.
- **Inputs:** `//:extraction_library_test` declares only the library modules that its sections use, which Bazel takes from the imports of the `.fj` files. `//:boundaries_library_test` declares all of `lib/`, because `[#414]` checks all of it.
- **Run time**, on a 4-core cloud worker:

  | Test | Time | A library change runs it again |
  | --- | ---: | --- |
  | `//:boundaries_test` | 26 s | no |
  | `//:extraction_test` | 27 s | no |
  | `//:boundaries_library_test` | 99 s | yes |
  | `//:extraction_library_test` | 87 s | if its sections use the changed module |

- **Negative controls:** after an edit to `lib/OrderTheory/DCPOs.fj`, both tests without `lib/` are reported as `(cached)`. With the mark removed from the section on issue #97, `//:extraction_test` fails with `MISSING_MODULE`. So a section that needs `lib/` and is not marked cannot pass. A library module that is not declared fails too: a line added on `main` for `Combinatorics.InfinitePrimes` failed `//:extraction_library_test` until the module was declared.
- **Left to do:** `[#414]` goes through all of `lib/` three times, which is most of `//:boundaries_library_test`.
- **Replay:** `bash scripts/bazel.sh test //:boundaries_test //:boundaries_library_test //:extraction_test //:extraction_library_test`, and the edits above.
