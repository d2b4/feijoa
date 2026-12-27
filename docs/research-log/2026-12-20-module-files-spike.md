# 2026-12-20 — Lean `module` Files for `Feijoa/Syntax` and `Feijoa/Rules` (#413)

- **Change:** the 38 files of the two layers, the barrels `Feijoa/Syntax.lean` and `Feijoa/Rules.lean` included, are Lean 4.36.0 `module` files. Each starts with `module`, imports with `public import` and wraps its body in `@[expose] public section`, so importers see every definition body as before. [convert.py](../experiments/module-files-413/convert.py) does this.
- **What it costs (step 3):**
  - Annotations: 38 `module` lines, 71 `public import` lines and 38 `@[expose] public section` lines.
  - No `import all` and no per-declaration `@[expose]`.
  - No proof changed.
  - Two theorems became `private`: `Dim.dsubstFastAt_eq` and `Cof.dsubstFastAt_eq` in `FastSubst/Sound.lean`. Their statements name the private `DSub.liftN`, which a public statement may not do in a module file. Only that file uses them, and neither is pinned or printed in `Feijoa/Audit.lean`.
  - Every file above the two layers builds unchanged.
- **Clean build:** the 38 files at `78f333e^`, built on 4 cores, one run each. As plain files: 811 s wall and 926 s summed over modules. As module files: 821 s wall and 940 s summed, 1 % more, which is within the noise of one run.
- **Gates (step 5):**
  - `Feijoa/Audit.lean` is still an ordinary file, and an ordinary importer loads a module file's private data, proofs included. `lake build FeijoaAudit` prints the same 542 lines on `main` (`1254cdf`) and on this branch: every `#print axioms` line and all 126 "is proved by rfl" lines.
  - Planted in the converted `Dim.lean`, a public and a private `xs.head!` fail `feijoa-audit`, each at its compiled declaration. A closure (`some (Nat.add n)`) under `--strict-root` fails the cost audit with "1 IR closure allocation(s) (pap)".
  - In the converted `Shape.lean`, `Ty.tsubstFastAt_pi` proved by `Eq.trans rfl rfl` fails the `run_meta` rfl check, and a planted `Classical.choice` theorem prints `[Classical.choice]`.
  - `strictIrAllow`'s pin on `FastDSub.applyDim._redArg`, now compiled in a module file, still matches; a stale pin would fail the gate.
  - `feijoa-audit` passes with 0 violations on both sides, but its summary moves. It audits 43,383 compiled constants here against 43,268 on `main` (`56800b0`). The kernel roots' closure has 1,370 constants against 1,444. The rest of the two summary lines is equal: strict closure 1,114 constants, 194 IR declarations, 0 pap, 1 pinned ap, 0 pinned well-founded, ratchets `[Conv 0, Whnf 0, ValidateApp 0, ExtractReduce 0, Check 1]`.
    - Cause: in a module file Lean moves the proofs inside a definition's body into `_proof_N` theorems in larger pieces. That makes 115 more generated constants.
    - It also takes 75 constants out of the kernel closure, because `costClosure` does not enter theorems. They are the generated eliminators of `Cof`, `Lvl`, `Tm` and `Ty`: 58 `noConfusion`, 8 `.elim`, 4 `noConfusionType`, 2 `ctorElim` and 2 `ctorElimType`, together with `instReprLvl.repr.match_1`. One constant comes in: `Lvl.inScope.match_1`. `main` reached the eliminators only through the disequality proofs inside the derived `DecidableEq` bodies.
    - None of the 75 uses `WellFounded.fix` or `WellFounded.Nat.fix`, so the gate's verdict is unchanged. But the kernel gate now inspects 74 fewer constants. Under #413 that change goes to the owner.
- **Replay (step 2):** the last 12 commits on `main` that edit the two layers, replayed by [replay.py](../experiments/module-files-413/replay.py) on a Lake project that holds only these files.
  - The script builds the parent of the first commit from scratch. It then writes each commit's version of the files over the tree and builds again, as plain files and, through `convert.py`, as module files.
  - Lake reports each of the 38 files as `Built` with its seconds, or as `Replayed`.
  - The layers import nothing else, so the files change only at these commits.

| Commit | Edit | Plain: files, s | Module: files, s | No longer rebuilt |
| --- | --- | --- | --- | --- |
| `78f333e` | adds a file and definitions | 2, 52.0 | 2, 48.0 | — |
| `26c61a1` | changes definitions | 3, 2.1 | 3, 1.8 | — |
| `b35b01d` | adds definitions | 3, 2.1 | 3, 2.1 | — |
| `70850f0` | a module doc comment only | 5, 35.5 | 1, 6.0 | `FastSubst`, `FastSubst.Reducts`, `FastSubst.ReductsSound`, `TermEq` |
| `6440cf7` | a declaration's doc comment only | 3, 2.2 | 1, 0.6 | `CofDec`, `CofDec.Sound` |
| `9ee1bde` | adds definitions | 3, 2.4 | 3, 2.1 | — |
| `e7fa484` | a module doc comment only | 5, 36.2 | 1, 5.5 | `FastSubst`, `FastSubst.Reducts`, `FastSubst.ReductsSound`, `TermEq` |
| `797aa96` | a module doc comment, and removes definitions | 5, 37.2 | 4, 8.0 | `TermEq` |
| `9d651c1` | changes and moves definitions | 7, 72.7 | 7, 67.4 | — |
| `3a8c67b` | changes definitions | 3, 1.6 | 3, 1.5 | — |
| `300f4d4` | adds theorems to a file nothing imports | 1, 0.3 | 1, 0.3 | — |
| `a726863` | changes definitions | 7, 38.9 | 7, 38.3 | — |
| **Total** | | 48, 283.2 | 36, 181.6 | |

- **What saves time:** an edit that leaves the module's public data unchanged leaves module importers `Replayed`. That data holds the statements and the exposed definition bodies. In a scratch project this held for:
  - a theorem's proof;
  - a `private` definition's body;
  - a comment;
  - an edit that shifts the lines below it.

  Adding a declaration, or changing a definition's body or any statement, rebuilds every module importer, transitively. An ordinary file that imports a module file is rebuilt as before.
- **In this sample,** every saving came from a comment-only edit: 4 of the 12 commits. None of the 12 changed proofs only. The other 8 add or change definitions, so the conversion saves them nothing. Recent work in these layers changed what code runs (#124, #389), not its proofs.
- **The estimate (step 4):**
  - #317 and #314 both add public definitions: counted sources in `FastSubst/Counted.lean`, and in `FastSubst/Reducts.lean`. With every layer converted, each would still rebuild its 114 importers. The conversion saves nothing on them. The rule that puts new declarations in a new file (#331) is what saves there.
  - What converting every layer would save comes from comment-only and proof-only edits. [comment_only.py](../experiments/module-files-413/comment_only.py) finds the comment-only edits over the last 120 commits on `main`, from `1880a2f` (2026-12-03) to `1254cdf`. It counts each commit's rebuild with today's per-module build times.
  - 77 of those commits edit a `.lean` file under `Feijoa/`, and as plain files they rebuild 30,371 module-seconds. 12 of them include a comment-only file. As module files, those comment-only files would save 2,230 s, about 7 % of the total.
  - Most of the saving comes from three commits: `6440cf7` (161 files and 1,215 s, down to 27 files and 5 s), and `70850f0` and `e7fa484` (485 s each).
  - The seconds cover `Feijoa`, `FeijoaCost` and `FeijoaAudit`. `FeijoaTests` was not in the timed build, and as an ordinary file it is rebuilt either way.
  - This is a lower bound, since proof-only edits are not detected. In the 12 replayed commits there were none.
- **Order of the remaining layers:** a module file can import only module files, so the conversion follows the layer DAG of [organization.md](../organization.md#codebase-layout-and-dependency-direction), one follow-up issue and pull request each:
  1. `Kernel`, `Model` and `Extract`. Each imports only `Syntax`, `Rules` and itself. `Extract/KernelRfl.lean` imports `Lean`, which is a module file in 4.36.0.
  2. `Frontend`.
  3. `CLI`.
  4. `LSP`, `Bridge` and `Cost`.

  `Cubical` stands alone and can go at any time. `Main.lean`, `Feijoa/Audit.lean`, `FeijoaTests` and `tools` sit at the top of the DAG and stay ordinary files, so the estimate counts them as rebuilt; `Audit.lean` must stay one to read proofs. A layer saves time above itself only once everything above it is converted, so the 7 % arrives with step 4.
- **Recommendation:** convert the remaining layers in that order, and land these two now.
  - The conversion is mechanical: it changed no proof, no pin and no gate's verdict, and it costs about 1 % of clean-build time. Only `feijoa-audit`'s counts moved, as "Gates" says.
  - It cuts rebuilds after comment edits, which preference 6 asks for: invariants live in doc comments beside the code.
  - Each follow-up states its own replay and gate check. It stops and reports, as this issue asked, if a layer needs a proof change, `import all`, or a change to a pin, a `#print axioms` line or a gate.
- **What would change it:**
  - A layer whose conversion needs proof changes or narrower exposure to build.
  - A clean build more than a few percent slower.
  - Comment-only and proof-only edits falling well below 7 % of rebuild time over the next 100 commits. Reverting is then mechanical: remove the `module` line, the `public` of each import and the `@[expose] public section` line.
- **Not tried:** exposing only the bodies that importers unfold. Body-only edits of the other definitions would then also replay. But importers' proofs by `rfl`, `decide` and `simp [f]`, the `#guard` tests and the rfl shape pins unfold many definitions in these layers, and which ones was not measured.
- **Replay:** the conversion is on `main` in `9d338d6`, the merge of #438. `python3 docs/experiments/module-files-413/convert.py .` on `1254cdf` reproduces its 38 converted files byte for byte (checked again on 2026-12-27; `convert.py` itself is in `9d338d6`).
  - Replay table: `python3 docs/experiments/module-files-413/replay.py plain . /tmp/replay-plain 78f333e 26c61a1 b35b01d 70850f0 6440cf7 9ee1bde e7fa484 797aa96 9d651c1 3a8c67b 300f4d4 a726863`, then the same with `module` and `/tmp/replay-module`. It writes `results.json` there.
  - Comment-only estimate: `python3 docs/experiments/module-files-413/comment_only.py . 1254cdf 120 <log>`, where `<log>` is a `lake build` log of every module on this branch.
  - Gate comparison: `lake build FeijoaAudit` on `main` and on the branch, then compare the sorted "depends on axioms", "does not depend on any axioms" and "is proved by rfl" lines.
