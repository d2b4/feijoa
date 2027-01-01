# Design Note: Shrinking What Native Extraction Trusts (#208)

**Status:** Design note; sections 1 to 4 changed no code, and section 5 measures the code #216 added. **Recommendation:** run the proved `CoreIR` evaluator inside the `feijoa` binary first (route D), then move the `main` wrapper into the verified runtime and check the shipped file (route B). The sponsor adopted the first step on 2026-12-18; it is `feijoa extract --run` (#216), measured in section 5.
**Facts checked on:** `main` at `80a210b`. **Related:** [extraction.md](extraction.md) (Stage 3 and the trust boundary), #151.

---

## 1. What a native program trusts today

[extraction.md](extraction.md) owns the current trusted base; this section summarizes it as of `80a210b` so the routes can be compared.

`feijoa extract` without `--verify` writes one standalone `.lean` file, and `lean -c` then `leanc` compile it (`tests/extraction.sh:94`). The file has three parts (`Feijoa/Extract/EmitLean/Defs.lean`, `emitLeanModuleWith`):

1. `Feijoa/Extract/Runtime.lean` embedded verbatim. `CoreIR.lean` and `Codec.lean` prove the fold and JSON codec theorems about these exact definitions (extraction.md, Stage 3).
2. `def exported`, printed from the extracted `prog.ir` by `emitIRExpr` (`Feijoa/Extract/EmitLean/Defs.lean`). Since #726, `abbrev`s for its larger types come before it ([what they stand for is proved](extraction.md#names-for-types-726)).
3. `def exportSig`, printed per program, and `def main`, fixed text (`emitLeanModuleWith` in the same file). `main` reads the arguments or standard input, decodes them, calls `evalArgs`, encodes the result and sets the exit code.

The proved guarantee stops at `CoreIR`: `CLI.extractSurfaceFromFiles_sound` relates the source entry to `prog.ir` and pins `out.leanSource` to `emitLeanModuleWith`. Past that point the trusted base for one program is:

- the printers: `emitIRExpr` and `emitTyRef` for `exported`, `emitTypeDefsAcc` for the names of its larger types, and the wrapper text;
- Lean's front end, which must elaborate that text into the terms the printer intended;
- the Lean compiler and runtime (`lean.h`, arbitrary-precision `Nat`, `IO`) for this program, `leanc` and the C library;
- the operating system and hardware.

`EmitLean.lean` declares no theorem. Method: `grep -c '^theorem\|^private theorem'` gives `0`, against `27` in `CoreIR.lean` and `19` in `Codec.lean`.

The `feijoa` binary itself is outside this list but is already trusted by every mode. It is compiled by the same Lean compiler, so the extraction theorems are about the Lean functions, not about the machine code that runs them. Routes below are judged by what they remove from the per-program list.

### What `--verify` covers and what it does not

`--verify` adds `exportedIR`, printed by `emitIRExprAST`, before it the names for its types (`T0.ir` and so on), printed by `emitTypeDefsAcc` and `emitTyRefAST`, and the theorem `exported_matches_ir : exported = IRExpr.eval exportedIR ()`, which the Lean kernel checks as an `Eq.refl` (`kernel_rfl`, `Feijoa/Extract/KernelRfl.lean`; emitted by `emitLeanModuleWith`). It leaves four gaps:

| Gap | What is unchecked |
| --- | --- |
| G1 | The checked file is not the shipped file. Verify mode imports `Feijoa.Extract.CoreIR` and `Codec`; standalone mode embeds `Runtime.lean`. `tests/extraction.sh` checks verify files with `lean` and compiles only standalone files. The same `exported` text is elaborated in two environments. Both take the runtime definitions from `Runtime.lean`, and `tests/extraction.sh` checks that the embedded copy is byte-identical, so the risk is small, but the shipped artifact itself is never checked. |
| G2 | `exportSig` and `main` are outside the `rfl`. Since B2 (#411), the emitted `main` is one call to `exportedMain` in `Runtime.lean`, whose pure step `runExportedChars` is the function `--run` calls and has a pinned theorem (`runExportedChars_ok`); what stays unchecked is `exportSig`'s printed text, the `IO` around the call, and the compiler. |
| G3 | `exportedIR` is printed from the same in-memory `prog.ir` and is never compared back to it. A bug that makes both printers agree on a wrong term passes. Kernel replay from source (`--verify-replay`) would close this; it was evaluated and rejected because kernel reduction takes seconds to minutes (extraction.md, "What remains in the emitter TCB"). |
| G4 | Nothing after elaboration: the compiler, the runtime, the C compiler, the OS. |

## 2. Routes

Costs are estimates in batches (one batch is one reviewed, gated pull request). No route was prototyped for this note.

### Route A: prove the printer (#151)

#151 proposes indexing the printer's name environment by the `CoreIR` context (`EnvNames Γ`), so an unbound or swapped binder name becomes a type error, and an accumulator printer with an equivalence theorem, which removes the measured quadratic copying.

- **Leaves the trusted base:** nothing, formally. Lean's parser and elaborator have no formal model inside Lean, so a theorem about printed text can only be stated against a grammar Feijoa writes itself. Route A removes one class of printer defect, not a component.
- **Stays:** G1–G4.
- **Prerequisites:** none.
- **Cost:** 1–2 batches for #151 as written. A round-trip theorem against a Feijoa-written parser for the emitted fragment adds an estimated 2–3 batches and still trusts Lean's real parser.

### Route B: extend per-program translation validation

Three independent steps, each closing one gap:

- **B1, check the shipped file (G1).** Move `IRExpr`, `IRMem`, `EnvIR` and `IRExpr.eval` into zero-import code embedded verbatim, as `Runtime.lean` (which already holds `IRTy`) is embedded today (extraction.md, Phase 11.1). The standalone file then carries `exportedIR` and `exported_matches_ir`, and `lean -c` checks the `rfl` in the file it compiles. Every native program would pay the kernel time `--verify` pays today. Cost: 1–2 batches.
- **B2, verify the wrapper (G2).** Move `main` into `Runtime.lean` as one definition whose pure part (decode, `evalArgs`, encode) has a theorem. The emitted `main` shrinks to one line naming `exportSig` and `exported`; the I/O around the pure part stays unproved. Cost: 1 batch. Done in #411: `exportedMain` and `runExportedChars` in `Runtime.lean`, with `runExportedChars_ok` and `runExportedChars_error` in `Feijoa/Extract/RunExported.lean`; `CLI.evalExtracted` is a call to `runExportedChars`.
- **B3, tie `exportedIR` to the source (G3).** This needs kernel replay of extraction fast enough to run per program. No issue tracks that speed-up; #54 records the related cost of kernel-evaluated tests. Cost: open-ended.

- **Leaves the trusted base after B1 and B2:** `emitIRExpr`, which is then checked for every shipped program rather than only under `--verify`, and most of the wrapper text.
- **Stays:** `emitIRExprAST`, `emitTypeDefsAcc` and `emitTyRefAST`, and Lean's elaborator on the `exportedIR` and theorem text (G3); the wrapper's I/O; Lean's compiler and runtime, `leanc`, the OS (G4).
- **Prerequisites:** none for B1 and B2; much faster kernel replay for B3.

### Route C: emit code for a verified compiler (CakeML)

CakeML is a subset of Standard ML whose compiler is verified in HOL4 and produces machine code for x86-64, ARMv6, ARMv8, MIPS-64 and RISC-V; its correctness theorem assumes that foreign-function calls behave as specified (from search-result summaries of [Verified Compilation of CakeML to Multiple Machine-Code Targets](../bibliography.md#fox-et-al-2017) and [the ICFP 2016 paper](../bibliography.md#tan-et-al-2016); the papers were not read for this note). Its license and the C code behind its FFI were not checked either, and the route's analysis below rests on these unchecked facts.

`CoreIR` maps naturally onto ML: booleans, naturals as arbitrary-precision integers, pairs, sums, lists, folds, `lam`, `app` and `let`.

- **Leaves the trusted base:** the Lean compiler and Lean runtime for the extracted program. A C compiler probably stays for CakeML's FFI stubs.
- **Enters it:** a new `CoreIR`-to-CakeML printer in place of `emitIRExpr`; a JSON codec and wrapper rewritten in CakeML, because the `Codec.lean` theorems are about Lean definitions and do not transfer; the gap between `IRExpr.eval` in Lean and CakeML's semantics in HOL4, which no proof connects; the HOL4 kernel; CakeML's FFI assumptions and stubs.
- **Stays:** the OS and hardware.
- **Prerequisites:** a CakeML compiler binary in the toolchain, which the build does not have today; a license check; for a proved printer, a Lean formalization of the CakeML subset's semantics.
- **Cost:** 4–6 batches for an unproved printer, wrapper and tests. A proved printer adds an estimated 10 or more batches and still leaves the cross-logic gap.

### Route D: run the proved evaluator inside `feijoa`

`IRExpr.eval` is the function the extraction theorems are about. Lean already compiles it, because the extractor imports `CoreIR`, but the linker drops it from the `feijoa` binary because nothing calls it (`nm` finds no `IRExpr_eval` symbol). It runs folds with the same `natFoldHost` and `listFoldHost` loops the standalone runtime uses (`CoreIR.lean:313`, `:324`). A command such as `feijoa extract --run` would decode the arguments, evaluate `prog.ir` in process and print the encoded result. A theorem would state that the pure function the command calls returns `encodeJsonChars` of `evalArgs … (prog.ir.eval ())`.

- **Leaves the trusted base,** for programs run this way: the per-program items in section 1. The printers, the emitted text, Lean's elaborator on it, the per-program compiler run and `leanc` all go.
- **Enters it, once:** the evaluator's machine code, which the binary does not contain today, and the new command's unproved I/O in `Main.lean` (arguments, standard input, printing, exit code), the same kind of gap as G2. The #202 audit checks the evaluator's compiled code for panicking calls.
- **Stays:** the rest of the `feijoa` binary, which every mode already trusts; the Lean compiler and runtime, once, for that binary; the OS.
- **Prerequisites:** none for the in-process step. Shipping a program without its source needs a serialized `CoreIR` with a proved decoder (`decode (encode e) = some e`). None exists: `Feijoa/Extract/` has no `CoreIR` decoder.
- **Cost:** 1 batch for the in-process command and its theorem; 1–2 more for serialization.
- **Run-time cost:** the evaluator dispatches on `IRExpr` nodes at every fold step, where native code runs compiled Lean, and each run re-checks and re-extracts the source. Neither is measured; the first batch measures them separately.
- **Scope:** route D makes no native program, so it does not shrink what a native binary trusts. It gives programs that can run inside `feijoa` a smaller trusted base than a native binary has.

## 3. Comparison

| Route | Per-program items removed | Items added | First useful step | Estimated total |
| --- | --- | --- | --- | --- |
| A, prove the printer | none; one defect class | none | #151 | 1–2 (3–5 with a parser round-trip) |
| B, translation validation | G1, most of G2; `emitIRExpr` checked per shipped program | kernel time per program | B2, 1 batch | 2–3 (B3 open-ended) |
| C, CakeML | Lean compiler, runtime, `leanc` | new printer, new codec, cross-logic gap, HOL4, CakeML FFI | toolchain and license check | 4–6 unproved, 14+ proved |
| D, evaluator in `feijoa` | the per-program items in section 1 | evaluator machine code and command I/O, once; interpretation and re-checking time | in-process run, 1 batch | 1 (2–3 with serialization) |

## 4. Recommendation

1. **Start with route D's in-process step.** For programs that can run inside `feijoa`, it removes the most per-program trust for one batch, and its measurement decides how much of the native path is still needed. Proposed as #216.
2. **Then B2 and B1** for programs that need a native binary. They are cheap and close G1 and most of G2 without new dependencies.
3. **Keep #151 (route A) as hardening.** It does not shrink the trusted base, but it turns a class of printer bug into a type error and fixes measured quadratic printing.
4. **Do not pursue route C now.** It swaps the Lean compiler for a new unproved printer, a rewritten codec and a cross-logic gap. Reconsider it only if a user needs verified machine code and accepts that gap.

## 5. Measurement of route D's first step (#216)

`feijoa extract <file> --entry <E> --run <json-args>` checks and extracts the entry, then runs `CLI.runExtracted`: it decodes the arguments, evaluates `prog.ir` (with `IRExpr.eval` when this was measured, and since #627 with `IRExpr.run`, which is proved equal to it) and prints the encoded result (`CLI.runExtracted_ok`, [compatibility.md §4.10](compatibility.md#410-feijoa-extract---run-json-args--issue-216)). `tests/extraction.sh` checks that its stdout and exit code equal the native binary's on 19 calls over 14 entries, including `Examples.ListOps.reverseNat` and `Examples.Univalence.negByUA`, and on `Examples.ListOps.mapSucc` with a 20,000-element list read from stdin.

Median of 5 wall-clock runs per cell, in milliseconds, measured on 2026-12-19 on a 4-vCPU cloud container (Intel Xeon @ 2.10 GHz), with `feijoa` built from `03ea913` on branch `claude/in-process-eval` (forked from `main` at `e7fa484`). Lake builds `feijoa` with `leanc -O3 -DNDEBUG`. Each native program was compiled twice from the same `lean -c` output: with `leanc` and no `-O` flag, as `tests/extraction.sh` compiles it, and with `leanc -O3`, the level of `feijoa` itself. Arguments go through stdin in every mode. The `extract` column runs `feijoa extract <file> --entry <E>` with the Lean text sent to a pipe: checking, extraction and printing. The `--run` column does the same work except printing, then evaluates, so their difference estimates decoding, evaluation and encoding; a value within a few milliseconds of zero is below the run-to-run noise. The native columns are the compiled program alone, process start included. Stdout was byte-identical across `--run` and both native builds on every row.

| Entry | Arguments | `extract` | `extract --run` | Difference (≈ evaluation) | Native, no `-O` | Native, `-O3` |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| `Examples.NatAdd.add` | `[500000, 1]` | 7 | 31 | 24 | 38 | 8 |
| `Examples.NatAdd.add` | `[5000000, 1]` | 7 | 225 | 218 | 309 | 29 |
| `Examples.BinNat.natAddViaParity` | `[500000, 1]` | 20 | 110 | 90 | 103 | 13 |
| `Examples.Univalence.negByUA` | `[true]` | 11 | 10 | ≈ 0 | 5 | 6 |
| `Examples.ListOps.reverseNat` | `[[10, 20, 30]]` | 9 | 9 | ≈ 0 | 5 | 6 |
| `Examples.ListOps.reverseNat` | `[[0, …, 19999]]` | 9 | 22,940 | 22,931 | 76,614 | 5,826 |
| `Examples.ListOps.mapSucc` | `[[0, …, 19999]]` | 8 | 22 | 14 | 69 | 18 |

Reproduce: build each native binary with `lean -c`, then `leanc` with and without `-O3`, from the `feijoa extract` output, and time the four commands on the same arguments.

**Findings.** Compiled at `-O3`, the level of `feijoa`, the native program is faster than the whole `--run` command on every long-running row, by 1.2 (`mapSucc`) to 8.5 (`natAddViaParity`) times; on `reverseNat` with 20,000 elements it takes 5.8 s against 22.9 s. The evaluation estimate alone is 3.0 to 7.5 times the `-O3` native time on the four rows whose evaluation takes more than 20 ms; on `mapSucc` (14 ms) it is below the `-O3` native time, which includes process start. Only against native programs compiled without optimisation, as `tests/extraction.sh` builds them for its output checks, is the evaluation estimate the faster one on every long row (1.1 to 4.9 times); that comparison measures the missing `-O` flag, not the evaluator. Checking and extraction add 7 to 20 ms to each `--run`. `reverseNat` is quadratic in the list length in every mode. The result does not support the condition that would undo #216 (an evaluation "so slow on the `tests/extraction.sh` entries that nobody would use it"): every row finishes, and the longest, `reverseNat` on 20,000 elements, takes about four times as long as the optimised native program. It would change if a larger or more first-order workload made the evaluator's per-node dispatch dominate. A user who needs speed should compile the native program at `-O3`; route D makes no native program, so B2 and B1 (section 4) remain the steps for programs that need one.
