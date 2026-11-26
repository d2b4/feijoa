# PoC 4 Report: Unbounded `Nat` Extraction, Proof Erasure, Self-Certifying Lean Emission, and Verified JSON Codec

- **Date:** 2026-11-21
- **Artifact:** `Feijoa/Experiments/NatExtract.lean` *(retired to git history after graduation)*
- **Replay:** retained in Git history. `Feijoa/Experiments/NatExtract.lean` is in the tree at `50a425c` (the parent of the retirement commit `901d640`); build it there with `lake build FeijoaExperiments`.
- **Gated decision:** [ADR-11](../decisions.md#adr-11-extraction-via-static-cubical-residualization-coreir-and-self-certifying-lean-emission)
- **Status:** Concluded (strong confirmation of `CoreIR` + self-certifying Lean emission)

## Findings and recommendation

1. **Self-certifying Lean emission worked far better than expected — the agreement theorem between emitted Lean code and `CoreIR.eval` held *by `rfl` for all unbounded `m n : Nat`* and compiled in `0.19 s`!**
   - `emitCertAddModule` generated a standalone Lean file containing native `def exported : Nat → Nat → Nat` plus:
     ```lean
     theorem exported_matches_ir (m n : Nat) : exported m n = certAddIR.eval () m n := rfl
     theorem exported_correct (m n : Nat) : exported m n = m + n := by
       rw [exported_matches_ir]
       exact certAdd_extract_sound m n
     ```
   - Because Lean's kernel typechecks `exported_matches_ir` before `lean -c` emits C, **the untrusted string pretty-printer is completely removed from the trusted computing base (TCB)** — any emission bug immediately fails Lean compilation!
2. **Real proof-field erasure worked cleanly with a logical relation (`ValRel`).** Lowering `feijoaCertAdd : Nat → Nat → (Nat × Prop)` stripped the `.prop` component completely (`eraseTy (.prod .nat .prop) = .nat`), producing a pure `Nat → Nat → Nat` IR function with zero runtime pair allocation and proving `certAdd_extract_sound : ∀ m n : Nat, certAddIR.eval () m n = m + n` with `[propext, Quot.sound]` only (zero `Classical.choice`, zero `sorry`).
3. **Lean `4.36.0` compiles `Nat.rec` to a stack-safe iterative C runtime primitive (`l_Nat_recCompiled___redArg`).** Running the natively compiled `extracted-add` binary on `{"a":500000,"b":1}` succeeded immediately with `{"sum":500001}` and zero stack overflow — while preserving definitional `rfl` reduction inside the kernel for `exported_matches_ir`!
4. **Verified unbounded JSON boundary codec succeeded (`decodePairChars_encodePairChars : ∀ a b : Nat, decodePairChars (encodePairChars a b) = .ok (a, b)`).** Native execution handled valid inputs (`0+0`, `17+25`, `10000+23456`, `123456+654321`, `500000+1`) and rejected malformed JSON (`{"a":17,"b":"oops"}`, `not json`, trailing garbage) with clean non-zero exit codes.

**Working preference:** Adopt `CoreIR` + proof-erasing lowering + **self-certifying Lean emission** + verified JSON boundary codecs (ADR-11) as Feijoa's standard `F1` extraction pipeline, and re-test scaling on nested recursion / `Glue` residualization in PoC 6 before `F3`.

## Measurements

- **Library compile time (`lake env lean Feijoa/Experiments/NatExtract.lean`):** `3.16 s` real (0 warnings, 0 errors, 0 `sorry`).
- **Emitted self-certifying file verification + C codegen (`lean -c`):** `0.192 s` real (0 warnings).
- **Native binary link (`leanc`):** `0.272 s` real.
- **Size breakdown (742 total / 670 code lines):**
  - Source calculus (`SrcTy`, `WTm`, `WTm.eval`): 59 total / 51 code
  - Typed `CoreIR` (`IRTy`, `IRExpr`, `IRExpr.eval`): 55 total / 48 code
  - Proof-erasing lowering + `lower_sound`: 226 total / 210 code
  - Unbounded `Nat` certified programs (`feijoaAdd`, `feijoaCertAdd`, `feijoaFstCertAdd`) + `extract_sound`: 45 total / 37 code
  - Verified total JSON codec (`Nat` decimal + `{"a":<a>,"b":<b>}`) + unbounded round-trip proof: 245 total / 223 code
  - Self-certifying Lean emitter (`emitIRExpr`, `emitCertAddModule`): 85 total / 78 code
- **Verified `#print axioms` output:**
  - `lower_sound`: `[propext, Quot.sound]`
  - `certAdd_extract_sound`: `[propext, Quot.sound]`
  - `fstCertAdd_extract_sound`: `[propext, Quot.sound]`
  - `exported_matches_ir` (inside generated `Extracted.lean`): `[propext]`
  - `exported_correct` (inside generated `Extracted.lean`): `[propext, Quot.sound]`
  - `decodePairChars_encodePairChars`: `[propext, Classical.choice, Quot.sound]` (Lean 4.36.0 `String` literal `.error "..."` in `Except String`; pure `Nat` codec itself uses zero `Classical.choice`).
- **Native binary runtime tests:**
  - `{"a":0,"b":0}` → `{"sum":0}` (exit 0)
  - `{"a":17,"b":25}` → `{"sum":42}` (exit 0)
  - `{"a":10000,"b":23456}` → `{"sum":33456}` (exit 0)
  - `{"a": 123456, "b": 654321}` → `{"sum":777777}` (exit 0)
  - `{"a":500000,"b":1}` → `{"sum":500001}` (exit 0; confirmed `l_Nat_recCompiled___redArg` in `Extracted.c`)
  - `{"a":17,"b":"oops"}` → exit 1 (`invalid JSON input: expected natural number for 'b'`)
  - `not json` → exit 1 (`invalid JSON input: expected '{'`)
  - `{"a":1,"b":2} extra` → exit 1 (`invalid JSON input: trailing garbage after JSON object`)

## Open questions and limitations to watch

- **Scaling `rfl` certification to larger functions and `let`-sharing (ANF):** For `certAddIR`, `exported_matches_ir` succeeded by `rfl` in 0.19 s because `emitIRExpr` mirrors `IRExpr.eval` constructor-for-constructor. When functions grow to hundreds of AST nodes or include `let`-shared cubical residualizations (PoC 6), we should test whether `rfl` remains fast or whether the emitter should generate structural `congr` / `simp` steps per `let`-binding.
- **Unpacking `.prod` case explosion in `ValRel` / `lowerPair`:** Matching on all `(A, B)` constructor pairs of `SrcTy` to erase `.prod A .prop` and `.prod .prop B` worked well for 5 `SrcTy` constructors, but scales quadratically as `SrcTy` grows (`Sum`, `List`, `Unit`). In `F1`, we should represent relevance explicitly (`isIrrelevant : SrcTy → Bool`) and define `eraseTy` / `lowerPair` by branching on `isIrrelevant A` and `isIrrelevant B` (linear in the number of constructors instead of quadratic!).
- **Self-contained vs. Feijoa-importing emitted files:** In PoC 4, `Extracted.lean` imported `Feijoa.Experiments.NatExtract` to state `exported_matches_ir` against `certAddIR.eval` and linked `NatExtract.c` for `decodePairChars`/`encodeSumJson`. For production `feijoa extract`, we can offer both: (a) a self-certifying module importing `Feijoa.Extract.Runtime` (compiled with `lake` or `-R`), and (b) a zero-dependency standalone Lean file with the runtime codec inlined after certification.
