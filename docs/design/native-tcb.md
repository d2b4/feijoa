# Design Note: Shrinking What Native Extraction Trusts (#208)

**Status:** Design note; no code changes. **Recommendation:** run the proved `CoreIR` evaluator inside the `feijoa` binary first (route D), then move the `main` wrapper into the verified runtime and check the shipped file (route B). Adoption is the owner's decision; the first step is proposed as #216.
**Facts checked on:** `main` at `80a210b`. **Related:** [extraction.md](extraction.md) (Stage 3 and the trust boundary), #151, #54.

---

## 1. What a native program trusts today

[extraction.md](extraction.md) owns the current trusted base; this section summarizes it as of `80a210b` so the routes can be compared.

`feijoa extract` without `--verify` writes one standalone `.lean` file, and `lean -c` then `leanc` compile it (`tests/extraction.sh:94`). The file has three parts (`Feijoa/Extract/EmitLean.lean`, `emitLeanModuleWith`):

1. `Feijoa/Extract/Runtime.lean` embedded verbatim (344 lines). `CoreIR.lean` and `Codec.lean` prove the fold and JSON codec theorems about these exact definitions (extraction.md, Stage 3).
2. `def exported`, printed from the extracted `prog.ir` by `emitIRExpr` (`EmitLean.lean:119`).
3. `def exportSig` and `def main`, a fixed wrapper printed as text (`EmitLean.lean:250–274`). It reads the arguments or standard input, decodes them, calls `evalArgs`, encodes the result and sets the exit code.

The proved guarantee stops at `CoreIR`: `CLI.extractFromFiles_sound` relates the source entry to `prog.ir` and pins `out.leanSource` to `emitLeanModuleWith`. Past that point the trusted base for one program is:

- the printers: `emitIRExpr` and `emitIRTy` for `exported`, and the wrapper text;
- Lean's front end, which must elaborate that text into the terms the printer intended;
- the Lean compiler and runtime (`lean.h`, arbitrary-precision `Nat`, `IO`) for this program, `leanc` and the C library;
- the operating system and hardware.

`EmitLean.lean` declares no theorem. Method: `grep -c '^theorem\|^private theorem'` gives `0`, against `27` in `CoreIR.lean` and `19` in `Codec.lean`.

The `feijoa` binary itself is outside this list but is already trusted by every mode. It is compiled by the same Lean compiler, so `extractFromFiles_sound` is a theorem about the Lean function, not about the machine code that runs it. Routes below are judged by what they remove from the per-program list.

### What `--verify` covers and what it does not

`--verify` adds `exportedIR`, printed by `emitIRExprAST`, and the theorem `exported_matches_ir : exported = IRExpr.eval exportedIR ()`, which the Lean kernel checks by `rfl` (`EmitLean.lean:240–249`). It leaves four gaps:

| Gap | What is unchecked |
| --- | --- |
| G1 | The checked file is not the shipped file. Verify mode imports `Feijoa.Extract.CoreIR` and `Codec`; standalone mode embeds `Runtime.lean`. `tests/extraction.sh` checks verify files with `lake env lean` and compiles only standalone files. The same `exported` text is elaborated in two environments. Both take the runtime definitions from `Runtime.lean`, and `tests/extraction.sh` checks that the embedded copy is byte-identical, so the risk is small, but the shipped artifact itself is never checked. |
| G2 | `exportSig` and `main` are outside the `rfl`. |
| G3 | `exportedIR` is printed from the same in-memory `prog.ir` and is never compared back to it. A bug that makes both printers agree on a wrong term passes. Kernel replay from source (`--verify-replay`) would close this; it was evaluated and rejected because kernel reduction takes seconds to minutes (extraction.md, "What remains in the emitter TCB"; #54). |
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

- **B1, check the shipped file (G1).** Make `IRTy`, `IRExpr` and `IRExpr.eval` zero-import and embed them verbatim, as `Runtime.lean` is embedded today (extraction.md, Phase 11.1). The standalone file then carries `exportedIR` and `exported_matches_ir`, and `lean -c` checks the `rfl` in the file it compiles. Every native program would pay the kernel time `--verify` pays today. Cost: 1–2 batches.
- **B2, verify the wrapper (G2).** Move the wrapper into `Runtime.lean` as one definition whose pure part (decode, `evalArgs`, encode) has a theorem. The emitted `main` shrinks to one line naming `exportSig` and `exported`. Cost: 1 batch.
- **B3, tie `exportedIR` to the source (G3).** This needs kernel replay of extraction, which is blocked on kernel reduction speed (#54). Cost: open-ended.

- **Leaves the trusted base after B1 and B2:** `emitIRExpr`, which is then checked for every shipped program rather than only under `--verify`, and the wrapper text.
- **Stays:** `emitIRExprAST` (G3), Lean's compiler and runtime, `leanc`, the OS (G4).
- **Prerequisites:** none for B1 and B2; #54 for B3.

### Route C: emit code for a verified compiler (CakeML)

CakeML is a subset of Standard ML whose compiler is verified in HOL4 and produces machine code for x86-64, ARMv6, ARMv8, MIPS-64 and RISC-V; its correctness theorem assumes that foreign-function calls behave as specified (Search only: [Verified Compilation of CakeML to Multiple Machine-Code Targets](https://www.repository.cam.ac.uk/handle/1810/262450), [the ICFP 2016 paper](https://www.cl.cam.ac.uk/~mom22/icfp16.pdf)). Its license and the C code behind its FFI were not checked for this note.

`CoreIR` maps naturally onto ML: booleans, naturals as arbitrary-precision integers, pairs, sums, lists, folds, `lam`, `app` and `let`.

- **Leaves the trusted base:** the Lean compiler, Lean runtime and `leanc` for the extracted program.
- **Enters it:** a new `CoreIR`-to-CakeML printer in place of `emitIRExpr`; a JSON codec and wrapper rewritten in CakeML, because the `Codec.lean` theorems are about Lean definitions and do not transfer; the gap between `IRExpr.eval` in Lean and CakeML's semantics in HOL4, which no proof connects; the HOL4 kernel; CakeML's FFI assumptions and stubs.
- **Stays:** the OS and hardware.
- **Prerequisites:** a CakeML compiler binary in the toolchain, which the build does not have today; a license check; for a proved printer, a Lean formalization of the CakeML subset's semantics.
- **Cost:** 4–6 batches for an unproved printer, wrapper and tests. A proved printer adds an estimated 10 or more batches and still leaves the cross-logic gap.

### Route D: run the proved evaluator inside `feijoa`

`IRExpr.eval` is the function the extraction theorems are about, and it is already compiled into `feijoa`, because the extractor imports `CoreIR`. It runs folds with the same `natFoldHost` and `listFoldHost` loops the standalone runtime uses (`CoreIR.lean:313`, `:324`). A command such as `feijoa extract --run` would decode the arguments, evaluate `prog.ir` in process and print the encoded result, with a theorem binding that output to `encodeJsonChars` of `evalArgs … (prog.ir.eval ())`.

- **Leaves the trusted base,** for programs run this way: every per-program item in section 1. The printers, the emitted text, Lean's elaborator on it, the per-program compiler run and `leanc` all go. What remains is the `feijoa` binary, which `feijoa check` and `feijoa extract` already trust and whose compiled code the #202 audit checks for panicking calls.
- **Stays:** the Lean compiler and runtime, once, for the fixed `feijoa` binary; the OS.
- **Prerequisites:** none for the in-process step. Shipping a program without its source needs a serialized `CoreIR` with a proved decoder (`decode (encode e) = some e`). None exists: `Feijoa/Extract/` has no `CoreIR` decoder.
- **Cost:** 1 batch for the in-process command and its theorem; 1–2 more for serialization.
- **Run-time cost:** the evaluator dispatches on `IRExpr` nodes at every fold step, where native code runs compiled Lean. The slowdown is not measured; the first batch measures it.

## 3. Comparison

| Route | Per-program items removed | Items added | First useful step | Estimated total |
| --- | --- | --- | --- | --- |
| A, prove the printer | none; one defect class | none | #151 | 1–2 (3–5 with a parser round-trip) |
| B, translation validation | G1, G2; `emitIRExpr` checked per shipped program | kernel time per program | B2, 1 batch | 2–3 (B3 open-ended) |
| C, CakeML | Lean compiler, runtime, `leanc` | new printer, new codec, cross-logic gap, HOL4, CakeML FFI | toolchain and license check | 4–6 unproved, 14+ proved |
| D, evaluator in `feijoa` | all of section 1 except `feijoa` itself | interpretation time | in-process run, 1 batch | 1–3 |

## 4. Recommendation

1. **Start with route D's in-process step.** It removes the most per-program trust for one batch, and its measurement decides how much of the native path is still needed. Proposed as #216.
2. **Then B2 and B1** for programs that need native speed. They are cheap and close G1 and G2 without new dependencies.
3. **Keep #151 (route A) as hardening.** It does not shrink the trusted base, but it turns a class of printer bug into a type error and fixes measured quadratic printing.
4. **Do not pursue route C now.** It swaps the Lean compiler for a new unproved printer, a rewritten codec and a cross-logic gap. Reconsider it only if a user needs verified machine code and accepts that gap.
