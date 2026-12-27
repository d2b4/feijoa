# 2026-12-27 — Object Files: the `elaborate` Command and a Check From Core Files

- **Finding:** elaborating each of the library's 85 modules on its own, from its source and its imports' interface files, gives the same core and the same report as a check from source. Checking the library from the stored core takes about 9 s instead of about 63 s.
- **Change:** `feijoa elaborate` writes a module's interface file and core file. `feijoa check --core` runs the full check, matcher and kernel included, on core files. A missing or damaged file is an error and never makes Feijoa read the source instead. The [design](../design/object-files.md) says what the files hold.
- **Proofs:**
  - `checkFilesFromCore_sound`: whatever the core files hold, an accepted run establishes the seven clauses of `checkV2CharModules_sound`, and the core that was checked is the one in the files. Axioms `[propext, Quot.sound]`.
  - `checkFilesFromCore_agrees`: if the core files hold the core that an accepted check from source used, the report is the same. Axioms `[propext, Quot.sound]`.
  - `encodeCore_ok`: a core file that was written reads back as the module it was written from. It holds because `encodeCore` reads the file back and compares, and it also uses `Classical.choice`, through Lean's `HashMap`. It is not in the audited list. The interface file gets the same test, without a theorem.
- **Measurements**, one run each on a 4-core cloud container with Lean 4.36.0:

  | | `lib/Lib.fj` | A root that imports all of `lib/` and `examples/` |
  | --- | ---: | ---: |
  | Modules | 85 | 112, the root included |
  | Elaborate each module separately, 4 at a time | 33.0 s | 37.5 s |
  | Check from core files | 8.7 s | 22.9 s |
  | Check from source | 63.4 s | 99.9 s |
  | Size of the core files | 0.76 MB | 1.10 MB |
  | Size of the interface files | 0.40 MB | 0.50 MB |

  In both cases the two checks gave the same report and the same core. Times vary between runs: in three other runs with `lib/Lib.fj`, the check from core files took 7.7 to 11.6 s, and the check from source 53.6 to 88.0 s.
- **Tests:** [`FeijoaTests/V2/ObjectFile.lean`](../../FeijoaTests/Surface/ObjectFile.lean) stores every constructor, changes every byte of a small file, cuts it at every length, and elaborates small modules separately. [`tests/boundaries.sh`](../../tests/boundaries.sh) runs the commands.
- **Limits:** that separate elaboration agrees with a run from source is tested and not proved. A core file is not tied to its source: one made from an older source is refused only where the matcher sees a difference. The build has to pass files made from the present inputs, as Bazel does.
- **Replay:** after `bash scripts/bazel.sh build //:feijoa`, run `python3 docs/experiments/object-files/compare_library.py` for the first column (about 2 minutes) and add `--all` for the second (about 3 minutes).
