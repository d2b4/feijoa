# 2026-12-30 — After an Import Changes, the Server Checks in 1.8 Instead of 10.7 Seconds

- **Question:** where does `feijoa lsp` spend its time after an edit to an import, and how much does it save to keep what the modules elaborated to?
- **Change:** the server uses the elaboration of a module again when the module, the bound on recursion and the entries of its imports are the same. The matcher and the kernel still check everything. [The design](../design/object-files.md#the-agent-server) has the reasons and the proofs.
- **Method:** [server_times.py](../experiments/object-files/server_times.py) runs one session for each column, on a 4-core cloud worker with nothing else running. Each row is one request, made once, and starts from what the row above left in memory. "Before" is `3e396bc`, and "after" is this change on top of it.

  | `Numbers.CutsAdd`, 42 imports; edits in `Numbers.Rationals` | Before | After |
  | --- | ---: | ---: |
  | First check | 10.49 s | 9.46 s |
  | Nothing changed | 0.11 s | 0.08 s |
  | A comment at the end of the import | 10.65 s | 1.81 s |
  | A comment above its declarations | 11.29 s | 1.71 s |
  | A new `def` in the import | 11.46 s | 7.67 s |
  | A mistake in the import | 5.18 s | 1.98 s |
  | The mistake undone | 6.43 s | 6.00 s |

  | `Numbers.QIntervals`, 38 imports; edits in `Foundations.Quotient` | Before | After |
  | --- | ---: | ---: |
  | First check | 5.95 s | 5.88 s |
  | Nothing changed | 0.07 s | 0.07 s |
  | A comment at the end of the import | 6.31 s | 0.75 s |
  | A comment above its declarations | 6.15 s | 0.75 s |
  | A new `def` in the import | 6.13 s | 3.99 s |
  | A mistake in the import | 2.53 s | 0.66 s |
  | The mistake undone | 3.84 s | 3.66 s |

- **The first checks differ by chance.** This change does nothing for them, so the second that separates them on `Numbers.CutsAdd` shows how much single runs vary.
- **The open module is most of what is left** after a new `def`, and after the mistake was undone. Elaborating `Numbers.CutsAdd` alone takes 4.3 s, and `Numbers.QIntervals` 3.0 s. In the last row the server still had the checked imports from the first check, but had kept the open module's declarations only as they were with the new `def`.
- **Memory:** after the last row the process used 184 MB for `Numbers.CutsAdd` (212 MB before) and 119 MB for `Numbers.QIntervals` (143 MB before).
- **Proofs:** `elabDepModulesMemo_eq` and `checkDeclsKnown_eq` print `[propext, Quot.sound]`.
- **Replay:** the first lines of the script say how. For the first column, build `3e396bc` and copy the script there.
