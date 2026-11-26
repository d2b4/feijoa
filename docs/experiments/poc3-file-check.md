# PoC 3 Report: End-to-End Verified `.fj` File Checking (`V1` Subset)

- **Date:** 2026-11-21
- **Artifact:** `Feijoa/Experiments/FileCheck.lean` *(retired to git history after graduation)*
- **Replay:** retained in Git history. `Feijoa/Experiments/FileCheck.lean` is in the tree at `50a425c` (the parent of the retirement commit `901d640`); build it there with `lake build FeijoaExperiments`.
- **Gated decision:** [ADR-07](../decisions.md#adr-07-surface-to-core-verification-boundary) (also yielded major evidence for [ADR-05](../decisions.md#adr-05-lean-axiom-policy))
- **Status:** Concluded (direct verified `V1` parser + elaborator succeeded cleanly, with two concrete architectural lessons)

## Findings and recommendation

1. **Direct end-to-end verification from raw `.fj` source text through lexing, parsing, 2-file import loading, elaboration, and kernel checking (`checkFiles_sound`) is straightforward and fast to compile (`4.88 s`) when structured as an LL(1) fuel-bounded parser with single-token dispatch.**
2. **Parser design lesson (LL(1) vs. multi-token lookahead):** An initial draft matched 3–4 tokens ahead in `parseTm`/`parseTy`, creating deeply nested fallback pyramids in `parseTm_sound`. Refactoring to single-token dispatch plus `expectTok`/`expectIdent` and a 3-line `except_bind_ok` inversion helper cut the parser soundness proof by ~250 lines, improved error messages, and kept the **entire independent grammar proof (`parseModuleTokens_sound`) at `[propext]` only (zero `Quot.sound`, zero `Classical.choice`)**.
3. **Structural bidirectional checker (`bidir`) eliminated `termination_by` completely.** Replacing mutual well-founded `inferType`/`checkType` with a single structurally recursive `bidir : Tm → Nat → Ctx → Option Ty × (Ty → Bool)` eliminated `WellFounded.fix`, simplified `bidir_sound` into one structural pass, and enabled direct kernel `rfl` evaluation on compact tests.
4. **Major surprise for ADR-05 (Lean `4.36.0` `String` axioms and kernel reduction speed):**
   - In Lean `4.36.0`, `String` is backed by `ByteArray` + `IsValidUTF8`, and **both `String.toList` and `String == String` (`ByteArray` equality) pull in `Classical.choice` from Lean's `Init` library**! (By contrast, `List Char == List Char` and `parseModuleTokens_sound` use zero `Classical.choice`.)
   - Furthermore, kernel `whnf` (`rfl`) reduction over 350-byte UTF-8 `String`s hits the default `maxHeartbeats` (`200000`) because `String.toList`/`String.beq` unfold `ByteArray` proofs inside the kernel, whereas compiled/bytecode evaluation (`#guard`, `lake exe`) runs in milliseconds.
5. **All six concrete positive and negative tests passed:**
   - 2-file positive check (`Prelude` + `Main`, tracking `Main.secret` in `AxiomsOf`): verified by `#guard` (full 350-byte example) and by kernel `rfl` (`test_two_file_mini_ok`).
   - Negative tests (all verified): syntax error with exact `2:17` line/col span (`rfl`), unbound identifier (`rfl`), false `PathP` boundary (`rfl`), **ill-typed final declaration** (`rfl`, guarding against skipping the last declaration), and **statement tampering** (`#guard`, mutating a theorem's claimed type while preserving its proof).

**Working preference:**
- **ADR-07:** Directly verify the `V1` annotated LL(1) parser and elaborator in `Feijoa/Frontend` for `F1`–`F3`, using single-token dispatch (`expectTok`/`expectIdent`) and `except_bind_ok`. Keep the certifying-front-end architecture (untrusted elaborator + verified core validator) ready for `V2` when implicit arguments and metavariables arrive.
- **ADR-05:** Refine the axiom preference to match Lean `4.36.0` reality: keep the **de Bruijn core kernel and token-stream parser** strictly `[propext, Quot.sound]` (zero `Classical.choice`), while explicitly documenting that UTF-8 `String`/`ByteArray` operations in Lean `4.36.0` `Init` introduce `Classical.choice` at the surface-string / global-name boundary (unless we represent internal names as `List Char` / `Nat` IDs).

## Measurements

- **Compile time (`lake env lean Feijoa/Experiments/FileCheck.lean`):** `4.88 s` real (0 warnings, 0 errors, 0 `sorry`).
- **Size breakdown (1,730 total / 1,573 code lines):**
  - Core syntax + substitutions (`Dim`, `Ty`, `Tm`): 157 total / 136 code
  - Conversion + fuel normalizer + soundness (`normTy_conv`, `normTm_conv`): 161 total / 141 code
  - Typing + `EnvValid` + structural `bidir` + `checkDecls_sound`: 348 total / 330 code
  - Total lexer with `Span`: 98 total / 88 code
  - Surface AST + independent inductive grammar (`ParseModule`, `ParseDecl`, `ParseTy`, `ParseTm`): 123 total / 107 code
  - Executable LL(1) parser + soundness proofs (`parseModule_sound`): 476 total / 449 code
  - Multi-file resolution, elaboration, and `checkFiles_sound`: 224 total / 206 code
  - Positive & negative regression tests (6 cases): 109 total / 88 code
- **Verified `#print axioms` output:**
  - `parseModuleTokens_sound`: `[propext]` (zero `Quot.sound`, zero `Classical.choice`!)
  - `lex`, `parseModule_sound`, `check_sound`, `checkFiles_sound`, `test_two_file_mini_ok`: `[propext, Classical.choice, Quot.sound]` (where `Classical.choice` enters exclusively from Lean 4.36.0's `String.toList` and `String == String`).

## Alternatives to keep on the table

- **Interning global names to `Nat` IDs (or `List Char`) inside the core kernel:** In PoC 3, `Tm.const (name : String)` caused `check_sound` to depend on `String == String` (hence `Classical.choice`). If `F1`'s core kernel indexes global declarations by `Nat` (environment index, like de Bruijn indices) rather than `String`, then **the entire `F1` core kernel stays strictly `[propext, Quot.sound]`** with zero `Classical.choice`, isolating `String` entirely to the lexer/resolver! That is a very clean improvement to adopt in `F1`.
- **Untrusted parser + verified canonical round-trip validator:** Although direct LL(1) verification cost only ~449 code lines for this `V1` subset, adding infix operators, precedence climbing, or `F2`/`F3` cofibration/system syntax could double that proof size. If `V1` parser proofs exceed ~1,000 lines in `F2`, switching to an untrusted parser + verified validator remains a clean fallback.
