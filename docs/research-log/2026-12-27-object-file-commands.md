# 2026-12-27 — Object Files: the `elaborate` Command and a Check From Core Files

- **Finding:** elaborating each of the library's 85 modules on its own, from its source and its imports' interface files, gives the same core and the same report as a check from source. Checking the library from the stored core takes 8 s instead of 54 s.
- **Change:** `feijoa elaborate` writes a module's interface file and core file. `feijoa check --core` runs the full check, matcher and kernel included, on core files. A missing or damaged file is an error and never makes Feijoa read the source instead. The [design](../design/object-files.md) says what the files hold.
- **Proofs:**
  - `checkFilesFromCore_sound`: whatever the core files hold, an accepted run establishes the seven clauses of `checkV2CharModules_sound`, and the core that was checked is the one in the files. Axioms `[propext, Quot.sound]`.
  - `checkFilesFromCore_agrees`: if the core files hold the core that an accepted check from source used, the report is the same. Axioms `[propext, Quot.sound]`.
  - `encodeCore_ok`: a core file that was written reads back as the module it was written from. It holds because `encodeCore` reads the file back and compares, and it also uses `Classical.choice`, through Lean's `HashMap`. It is not in the audited list. The interface file gets the same test, without a theorem.
- **Measurements**, on a 4-core cloud container with Lean 4.36.0:

  | `lib/Lib.fj`, 85 modules | |
  | --- | ---: |
  | Elaborate each module separately, 4 at a time | 26.6 s |
  | Check from core files | 7.7 s |
  | Check from source | 53.6 s |

  All 111 modules of `lib/` and `examples/`, in one process, one after the other. Their core is the same as in a run from source here too:

  | | |
  | --- | ---: |
  | Elaborate against interfaces | 104 s |
  | Write the core files, and read back and compare | 3.2 s |
  | Write the interface files, and read back and compare | 0.2 s |
  | Read all core files | 50 ms |
  | Read all interface files | 54 ms |
  | Size of the core files | 1.10 MB |
  | Size of the interface files | 0.50 MB |

  `V2.LinarithCorpus` takes 28 s of the 104 s, and 1.7 s of the 3.2 s. It is a test of `linarith` in `examples/`.
- **Tests:** [`FeijoaTests/V2/ObjectFile.lean`](../../FeijoaTests/V2/ObjectFile.lean) stores every constructor, changes every byte of a small file, cuts it at every length, and elaborates small modules separately. [`tests/boundaries.sh`](../../tests/boundaries.sh) runs the commands.
- **Limits:** that separate elaboration agrees with a run from source is tested and not proved. A core file is not tied to its source: one made from an older source is refused only where the matcher sees a difference. The build has to pass files made from the present inputs, as Bazel does.
- **Replay:** after `lake build feijoa`, `python3 docs/experiments/object-files/compare_library.py` makes the first table and the comparison (about 90 s). The second table came from a throwaway program that was not kept.
