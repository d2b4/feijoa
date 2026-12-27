# 2026-12-27 — Where the time of `verify.yml` goes

- **Finding:** a run on a pull request that changes `lib/` or `feijoa` takes 11 to 15 min on GitHub's 2-core machines. In [run 52069139074](https://github.com/d2b4/feijoa/actions/runs/52069139074) (11 min 10 s), the two scripts of gate `[6/7]` took 7 min, the downloads of Lean and of the cached build 1 min 50 s, `verify-lib.sh` 46 s, and the other gates and self-tests 1 min 20 s. With both scripts reused, a run takes 3 min 49 s ([run 52072670488](https://github.com/d2b4/feijoa/actions/runs/52072670488), which changed two files in `docs/`).
- **Repeated work:** one run went through all of `lib/` five times, about 50 s each on one core: three times in `[#414]` (`check`, and `check --goals`, which ends with a full check), once in `tests/lsp_root_precedence.py`, and once in `verify-lib.sh`.
- **Change 1, inputs:** `//lib:srcs` and `//examples:srcs`, which both scripts declare, held every file of the two directories. An edit to `lib/LEDGER.md` or `lib/README.md` ran both scripts again, 10 min in [run 52069208945](https://github.com/d2b4/feijoa/actions/runs/52069208945). They now hold the `.fj` files only. After a line is added to `lib/LEDGER.md`, both tests are reported as `(cached)`.
- **Change 2, `tests/lsp_root_precedence.py`:** it checked `lib/Lib.fj` to see that the server takes one import from the right directory. It now checks `lib/Foundations/Sums.fj`. A new control gives the server a root whose own copy of the import is false, and fails unless the importing module is rejected. With a defect like the original one put into `Feijoa/LSP/IO.lean`, where the directory of the document opened last replaces the roots, the test reports `REJECTED` and exits 1, as the old test does.
- **Change 3, downloads:** a download takes one of Bazel's jobs, and Bazel has as many as cores. `bazel/cache/relay.py` now asks for at least 16, or 64 with the storage API of [#504](https://github.com/d2b4/feijoa/pull/504).
- **Run time:** on 4-core cloud workers, before and after:

  | What | Before | After |
  | --- | ---: | ---: |
  | `tests/lsp_root_precedence.py` | 48 s | 1.4 s |
  | `//:lean_env` from the cache (317 steps, 569 MB), held to 2 cores | 113 s | 49 s |

  The review of this change measured 156 s and 66 s for the second row, on another worker. [Run 52076795726](https://github.com/d2b4/feijoa/actions/runs/52076795726) of `verify.yml` with these changes took 9 min 41 s. It had to run both scripts.
- **Replay:** after `bash scripts/bazel.sh build //:feijoa`, `time python3 tests/lsp_root_precedence.py .bazel/bin/bin/feijoa`, with this version of the script and with the one in `11c78a4`. For the downloads, once with `--jobs=2` and once with `--jobs=16`, each time with a new directory:

  ```sh
  FEIJOA_CACHE=read taskset -c 0,1 bash scripts/bazel.sh --output_base=<new directory> build --jobs=2 //:lean_env
  ```

- **Not changed:** the three passes of `[#414]`, and the parts of `verify.sh` and `verify-lib.sh` that are not Bazel tests and so always run.
