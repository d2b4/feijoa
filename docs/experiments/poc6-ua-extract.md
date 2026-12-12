# PoC 6 Report: Computational Univalence Extraction (`ua` / `Glue`)

- **Date:** 2026-11-22
- **Artifacts:**
  - `Feijoa/Experiments/UAExtractCore.lean` *(retired to git history after graduation)* (well-scoped `F3` syntax `Bool`/`Nat`/`Pos`/`BinNat`/`Π`/`Σ`/`PathP`/`U 0`/`El`/`Glue`/`com`/`letIn`, zero-cast substitution algebra, real [Angiuli et al.](../bibliography.md#angiuli-et-al-2021) §2 / §2.11 `Glue`/`ua`/`com_glue` combinators, declarative `TyEq`/`TmEq`, and dimension/term substitution stability)
  - `Feijoa/Experiments/UAExtract.lean` *(retired to git history after graduation)* (host `PosHost`/`BinNatHost` with proved bijection `Nat ≃ BinNatHost`, typed `CoreIR`, fuel-bounded Stage 1 static cubical residualizer with ANF `letIn` sharing and optional finite-`Bool` branch lifting, `whnfSrc_sound`/`res_sound` + unbounded `extract_sound` proofs for Cases A, B1, B2, C, negative test, and Stage 3 self-certifying Lean emitter)
- **Replay:** retained in Git history. `Feijoa/Experiments/UAExtract{,Core}.lean` is in the tree at `50a425c` (the parent of the retirement commit `901d640`); build it there with `lake build FeijoaExperiments`.
- **Gated milestones / decisions:** [ADR-11](../decisions.md#adr-11-extraction-via-static-cubical-residualization-coreir-and-self-certifying-lean-emission) (`F3` extraction architecture, [Q4](../research-log.md#research-questions)), [ADR-06](../decisions.md#adr-06-binder-representation-in-core-syntax) (`Fin d`, `Fin n` stress test at `F3` `Glue` scale), [ADR-05](../decisions.md#adr-05-lean-axiom-policy) (axiom hygiene), [ADR-09](../decisions.md#adr-09-discrete-type-com-rules-without-equality-reflection) (constant-type `coe` elimination without equality reflection)
- **Status:** Concluded (all PoC 6 decision criteria passed: **`1.00×`** AST size on all 4 flagship cases vs. `≤ 3×` gate, **`1.00×–1.02×`** native speed on Boolean univalence transport, **`0` dependent casts** at `F3` `Glue` scale, and **`[propext, Quot.sound]`** max axioms with zero `Classical.choice` and zero `sorry`)

## Findings and recommendations

1. **Static cubical residualization over real [Angiuli et al.](../bibliography.md#angiuli-et-al-2021) §2.11 `com_glue` completely eliminates `ua`, `Glue`, `com`, and equivalence proofs (`sec`/`contr`) into `1.00×` hand-written `CoreIR`.**
   - Under `ua a b e` (`α = (i=0) ∨ (i=1)`), both endpoints `r' = 1` (forward `0 → 1`) and `r' = 0` (backward `1 → 0`) satisfy `α[r'/i] ≡ ⊤` and `(⊥ ∨ ∀ i. α) ∨ (r = r') ≡ ⊥`. Consequently:
     - `glue_face` immediately drops the `hcom B 1 0 ...` alignment term of `wglue`, and
     - `com_sigma` + constant-type `coe` elimination immediately drops `sec`, `contr`, and `glueToFiber` (the equivalence contractibility proofs never survive into `CoreIR`).
   - Across all four flagship cases—`negByUA : Bool → Bool` (`5/5`), `binSuccByUA : BinNat → BinNat` (`59/59`), `natAddViaUA : Nat → Nat → Nat` (`191/191`), and `dynUA : Bool → Bool → Bool` (`9/9`)—residualization succeeds **by kernel `rfl`** and matches hand-written `CoreIR` node-for-node (**`1.00×`**, well inside the `≤ 3×` gate).
2. **Constant-type `coe` elimination works cleanly in Stage 1 without adding equality reflection to the object theory ([ADR-09](../decisions.md#adr-09-discrete-type-com-rules-without-equality-reflection)).**
   - In Cartesian cubical type theory without equality reflection, `coe (_. Bool) r r' x` on a symbolic variable `x` stays a formal composition `fhcom`. Because `extract_sound` quantifies over closed canonical representations (`Rep D v h`), structural induction on `Rep` proves `coe_const_bool`, `coe_const_nat`, `coe_const_pos`, and `coe_const_binNat` directly from the discrete `com` rules (`com_bool_true`/`false`, `com_nat_zero`/`succ`, etc.). Stage 1 can therefore eliminate every constant-type `coe` soundly while keeping judgmental equality decidable.
3. **ANF `letIn` sharing in Stage 1 is essential and lightweight.**
   - Handling `.letIn` in `resCheck`/`resInfer` *before* calling `whnfSrc` preserved shared helpers (`toBin`, `fromBin`, `binAdd`) in `natAddViaUA`, cutting the residual AST from `204` nodes (unshared inline, `1.07×`) to **`191/191`** (`1.00×`) with zero duplication of `toBin` across its two call sites (`toBin m` and `toBin n`). In larger `F3` libraries with multi-step chains of `ua` transports, ANF sharing prevents exponential helper duplication.
4. **Dynamic universe paths split cleanly between finite-`Bool` branch lifting and exact `.liveCubicalOp` diagnostics.**
   - For `dynUA (flag x : Bool) := coe (i. El (if flag then ua idEquiv else ua negEquiv @ i)) 0 1 x`:
     - `strict` mode rejects deterministically with `.error (.liveCubicalOp .comStuckOnBoolRec)`.
     - `liftBool` mode lifts the `Bool` case split out of `com` (sound by `Bool` induction on canonical `RepBool` inputs), checks **by `rfl`**, produces `if flag then x else !x` (`9/9`, `1.00×`), and runs natively at **`4.56 ns/call`** (`1.00×` vs. hand-written Lean).
   - For an unbounded dynamic universe path (`neg_dynNatUA`, casing on `natRec` over `Nat`), **both** `strict` and `liftBool` modes reject cleanly with `.error (.liveCubicalOp .comStuckOnNatRec)`—confirming bounded termination and exact diagnostics when static residualization does not apply.
5. **Well-scoped `Fin d`, `Fin n` syntax passed the `F3` `Glue` stress test with ZERO dependent casts ([ADR-06](../decisions.md#adr-06-binder-representation-in-core-syntax)).**
   - Scaling well-scoped `Fin d`, `Fin n` to `10` `Ty` constructors and `33` `Tm` constructors—including `u0`, `el`, `glue`, `cGlue`, `glueTm`, `unglue`, `letIn`, `posRec`, `binRec`, and full [Angiuli et al.](../bibliography.md#angiuli-et-al-2021) §2.11 `comGlueReduct` (`hfiber`, `isContr`, `equivTy`, `ua`, `glueToFiber`, `contrExtend`, `wglue`, `icomGlue`)—still needed **`0` casts** (`0` uses of `▸`, `cast`, `Eq.rec`, `Eq.mp`, or `HEq`) across `3,571` lines. The fallback to unscoped `Nat` + `scoped` is no longer needed for `F3` `Glue`.
6. **Genuine data-refinement performance lesson for `F3` users (honest native timing finding):**
   - Transporting `binAdd : BinNat → BinNat → BinNat` back across `ua binNatEquiv` to `natAddViaUA : Nat → Nat → Nat` eliminates 100% of cubical overhead (`1.00×` AST), leaving `fun m n => fromBin (binAdd (toBin m) (toBin n))`.
   - On `1000 + 2000`, that residualized `Nat → Nat → Nat` function runs in **`329.81 µs`** vs. **`2.61 µs`** for unary `natFold` addition (because `toBin` and `fromBin` iterate $O(n)$ unary `Nat.succ` steps on every call, whereas Lean's built-in `Nat.add` runs in `3.14 ns` using GMP/machine ints).
   - **Takeaway:** Computational univalence extraction *does* make `natAddViaUA` executable and zero-overhead relative to the explicit isomorphism wrapper, but transporting an $O(\log n)$ algorithm *back* to unary `Nat` pays an $O(n)$ representation round-trip at every call. To get fast certified data refinement in `F3`, users should **keep runtime data in `BinNat`** (converting only at program I/O boundaries) and **use `ua` to transport specifications/proofs** from `Nat` to `BinNat` (which Stage 1 proof erasure deletes completely at zero runtime cost!).
7. **Two Lean `4.36.0` engineering discoveries for `F1`–`F3` extraction:**
   - *Avoid `WellFounded.fix` in residualizer helpers:* A single recursive function over one branch of a `mutual inductive` (`Tm.tryUnshiftDim?` on `Tm` inside `mutual inductive Ty / Tm`) compiles via `WellFounded.fix`, which blocks kernel `rfl`. Structural recursion on an explicit `fuel : Nat` (`tryUnshiftDimFuel`) restores instant kernel `rfl`.
   - *Use pattern-matching fold helpers for `CoreIR.eval`:* Lean `4.36.0`'s code generator rejects raw `PosHost.rec` / `BinNatHost.rec` in compiled code; small structural fold wrappers (`natFold`, `posFold`, `binFold`) compile cleanly to C with zero warnings and preserve `rfl` self-certification.

**Working preference (revisable):**
- **Validate [ADR-11](../decisions.md#adr-11-extraction-via-static-cubical-residualization-coreir-and-self-certifying-lean-emission) for `F3`:** Adopt Stage 1 static cubical residualization (with ANF `letIn` sharing, constant-type `coe` elimination over canonical `Rep`, optional finite-`Bool` branch lifting, and structured `.liveCubicalOp` diagnostics) + typed `CoreIR` + Stage 3 self-certifying Lean emission (`rfl` kernel-checked agreement). Defer the source-evaluator fallback backend unless real `F3` user workloads routinely require unbounded dynamic universe paths.
- **Lock well-scoped `Fin d`, `Fin n` ([ADR-06](../decisions.md#adr-06-binder-representation-in-core-syntax)) through `F3`:** Zero dependent casts across all 33 constructors and `com_glue` removes the `F3` `Glue` concern from PoC 2 and PoC 5.

---

## Architecture and code measurements

| Module | Total lines | Code lines | Dependent casts (`▸`/`cast`) | Clean compile (`lake env lean`) | Warnings / `sorry` / `partial` |
| --- | ---: | ---: | ---: | ---: | --- |
| `Feijoa/Experiments/UAExtractCore.lean` | 1,700 | 1,573 | **0** | `16.99 s` real | `0 / 0 / 0` |
| `Feijoa/Experiments/UAExtract.lean` | 1,871 | 1,720 | **0** | `10.77 s` real | `0 / 0 / 0` |
| **Total PoC 6** | **3,571** | **3,293** | **0** | `27.76 s` (sequential) | **`0 / 0 / 0`** |

Breakdown of `UAExtractCore.lean`:
- Well-scoped `F3` `Ty d n` (`10` constructors) and `Tm d n` (`33` constructors), zero-cast `dsubst`/`tren`/`tsubst`, and complete substitution algebra (`dsubst_id`/`comp`, `dsubst_tren_comm`, `tsubst_id`/`dsubst_comm`/`tren`/`tren_tsubst`/`comp`, `tsubst1_tsubst`, `pair2_tsubst`, `dsubst1_tsubst`, `dsubst1_dsubst`): 605 lines.
- Real [Angiuli et al.](../bibliography.md#angiuli-et-al-2021) §2 / §2.11 combinators (`hfiber`, `isContr`, `equivTy`, `idEquiv`, `ua`, `comPiReduct`, `comSigmaReduct`, `glueToFiber`, `contrExtend`, `wglue`, `icomGlue`, `comGlueReduct`) and their `tsubst`/`dsubst` commutation lemmas: 765 lines.
- Declarative `TyEq`/`TmEq` (including `com_pi`, `com_sigma`, `com_glue`, `glue_beta`, `glue_face`, discrete `com`, `letIn` beta) and substitution stability (`TyEq.tsubst`/`TmEq.tsubst`, `TyEq.dsubst`/`TmEq.dsubst`/`TmEq.dshift`): 330 lines.

Breakdown of `UAExtract.lean`:
- Host `PosHost`/`BinNatHost` + proved bijection `Nat ≃ BinNatHost` (`fromBin_toBin`, `toBin_fromBin`, `fromBin_binAdd_toBin`, `toBin_succ_fromBin`): 162 lines.
- Typed `CoreIR` (`IRTy`, `IRCtx`, `EnvIR`, `IRExpr`, total structural `eval` via `natFold`/`posFold`/`binFold`, `astSize`), canonical representations (`repBool`/`repNat`/`repPos`/`repBin`), logical relation `ValRel`/`EnvRel`, and constant-type `coe` elimination lemmas: 325 lines.
- Stage 1 fuel-bounded residualizer (`whnfTy`, `whnfSrc`, `tryUnshiftDimFuel`, `resCheckCore`/`resInferCore`, `resCheck`/`resInfer` with `letIn` sharing and `liftBool` mode) + `whnfSrc_sound`, `res_sound`, `resCheck_sound`: 715 lines.
- Object-level `F3` encodings (`negEquiv`, `idEquivBool`, `natBinEquiv`, `binNatEquiv`, Cases A/B1/B2/C, unshared Case B2, negative `neg_dynNatUA`), hand-written `CoreIR` references, `rfl` residualization theorems, unbounded `extract_sound` proofs, and 10 `#guard` checks: 598 lines.
- Stage 3 self-certifying Lean emitter (`emitIR`, `emitCertifiedUA`): 71 lines.

---

## Residualized `CoreIR` AST sizes and Stage 3 self-certification

Every flagship case residualizes **by kernel `rfl`** into exact `1.00×` hand-written `CoreIR` (zero `Glue`, zero `com`, zero `ua`, zero `sec`/`contr` proofs):

| Case | Object `F3` program | Mode | Residualized AST nodes | Hand-written `CoreIR` nodes | Ratio | `rfl` check? |
| --- | --- | --- | ---: | ---: | ---: | --- |
| **A** | `negByUA : Bool → Bool` (`coe` along `ua negEquiv`) | `strict` | **5** | 5 | **1.00×** | Yes (`rfl`) |
| **B1** | `binSuccByUA : BinNat → BinNat` (`coe` in `Π` along `ua natBinEquiv`) | `strict` | **59** | 59 | **1.00×** | Yes (`rfl`) |
| **B2 (shared)** | `natAddViaUA : Nat → Nat → Nat` (`coe` in `Π → Π` along `ua binNatEquiv`, ANF `letIn`) | `strict` | **191** | 191 | **1.00×** | Yes (`rfl`) |
| **B2 (inlined)** | `natAddViaUA` without outer `letIn` sharing (duplicates `toBin` across 2 calls) | `strict` | 204 | 191 | 1.07× | Yes (`rfl`) |
| **C (strict)** | `dynUA : Bool → Bool → Bool` (`if flag then ua idEquiv else ua negEquiv`) | `strict` | — | — | — | `.error (.liveCubicalOp .comStuckOnBoolRec)` |
| **C (`liftBool`)** | `dynUA : Bool → Bool → Bool` (finite-`Bool` branch lifting) | `liftBool` | **9** | 9 | **1.00×** | Yes (`rfl`) |
| **Negative** | `neg_dynNatUA` (unbounded `natRec` universe path) | `strict` & `liftBool` | — | — | — | `.error (.liveCubicalOp .comStuckOnNatRec)` |

**Stage 3 self-certifying emission (`emitCertifiedUA`):**
- Generated `ExtractedUA.lean` (`88` lines, `6,163` bytes) containing all four exported Lean functions (`exportedNegByUA`, `exportedBinSuccByUA`, `exportedNatAddViaUA`, `exportedDynUA`) plus four `rfl` kernel agreement theorems (`exported*_matches_ir`) and `exportedNatAddViaUA_correct` / `exportedNegByUA_correct`.
- **Lean kernel certification & C codegen (`lake env lean -c`):** **`1.34 s` real**, **0 errors**, **0 warnings**.
- **Native compilation (`lake env leanc -O2`):** **`4.47 s` real** (linking against Lake's generated `.c` files).

---

## Verbatim `#print axioms` audit

Every executable function, residualization theorem, unbounded extraction theorem, and emitted self-certification proof is completely free of `Classical.choice`, `sorryAx`, and `Lean.ofReduceBool`/`Lean.trustCompiler`:

```text
-- Feijoa.Experiments.UAExtract (executable core)
'Feijoa.Experiments.UAExtract.whnfTy' depends on axioms: [propext]
'Feijoa.Experiments.UAExtract.whnfSrc' depends on axioms: [propext]
'Feijoa.Experiments.UAExtract.resCheck' depends on axioms: [propext]
'Feijoa.Experiments.UAExtract.resInfer' depends on axioms: [propext]

-- Feijoa.Experiments.UAExtract (verified soundness & unbounded extraction theorems)
'Feijoa.Experiments.UAExtract.whnfSrc_sound' depends on axioms: [propext, Quot.sound]
'Feijoa.Experiments.UAExtract.res_sound' depends on axioms: [propext, Quot.sound]
'Feijoa.Experiments.UAExtract.negByUA_extract_sound' depends on axioms: [propext, Quot.sound]
'Feijoa.Experiments.UAExtract.binSuccByUA_extract_sound' depends on axioms: [propext, Quot.sound]
'Feijoa.Experiments.UAExtract.natAddViaUA_extract_sound' depends on axioms: [propext, Quot.sound]
'Feijoa.Experiments.UAExtract.dynUA_extract_sound' depends on axioms: [propext, Quot.sound]

-- Emitted self-certified ExtractedUA.lean (checked by Lean's kernel before leanc)
'exportedNegByUA_matches_ir' depends on axioms: [propext]
'exportedBinSuccByUA_matches_ir' depends on axioms: [propext]
'exportedNatAddViaUA_matches_ir' depends on axioms: [propext]
'exportedDynUA_matches_ir' depends on axioms: [propext]
'exportedNatAddViaUA_correct' depends on axioms: [propext, Quot.sound]
```

---

## Native compiled benchmarks (`leanc -O2`)

**Methodology:** Compiled the kernel-certified `ExtractedUA.lean` with `lake env lean -c` and linked a native benchmark driver with `lake env leanc -O2` on Lean `4.36.0` (Linux x86-64). All outputs passed functional verification (`CORRECTNESS_OK`) before timing.

| Benchmark | Iterations | Measured time / call | Comparison baseline | Ratio / interpretation |
| --- | ---: | ---: | --- | --- |
| `exportedNegByUA` (Case A: `ua negEquiv`) | 1,000,000 | **`4.39 ns`** | Hand-written Lean `Bool.not`: `4.32 ns` | **`1.02×`** (zero univalence overhead) |
| `exportedDynUA` (Case C: dynamic `Bool` `ua`, `liftBool`) | 1,000,000 | **`4.56 ns`** | Hand-written Lean `if f then x else !x`: `4.56 ns` | **`1.00×`** (zero univalence overhead) |
| `exportedBinSuccByUA (toBin 1000)` (Case B1: `ua natBinEquiv`) | 500 | **`87.70 µs`** | Round-trips `BinNat → Nat → BinNat` | $O(n)$ due to explicit `fromBin`/`toBin` wrapper |
| `exportedNatAddViaUA 1000 2000` (Case B2: `ua binNatEquiv`) | 500 | **`329.81 µs`** | Unary `handUnaryAdd`: `2.61 µs`; Lean `Nat.add`: `3.14 ns` | $O(n)$ `toBin`/`fromBin` round-trip dominates unary `natFold` |
| `exportedNatAddViaUA 10000 25000` (Case B2 scaling) | 10 | **`4.86 ms`** | Unary `handUnaryAdd`: `26.55 µs` | Confirms linear scaling in $m + n$ from unary `Nat` conversion |
| Direct `binAddHost (2^20) (2^20)` (no `Nat` round-trip) | 10,000 | `1.54 ns`* | — | *Note:* constant operand `p20` allows compiler hoisting/caching; genuine $O(\log n)$ scaling applies when data stays in `BinNat` and `ua` transports **proofs** rather than wrapping every call in `toBin`/`fromBin`. |

---

## Decision outcome & impact on `F1`–`F3`

1. **All Phase 0 / PoC gates (PoCs 1–6) are now concluded.** Static cubical residualization + typed `CoreIR` + self-certifying Lean emission passed every PoC 4 and PoC 6 criterion and is adopted as the working architecture for [ADR-11](../decisions.md#adr-11-extraction-via-static-cubical-residualization-coreir-and-self-certifying-lean-emission).
2. **Concrete design carry-overs into mainline `Feijoa/Extract/`:**
   - Preserve ANF `letIn` sharing in Stage 1 (`resCheck`/`resInfer` before `whnfSrc`) from `F1` onward.
   - Use structural `Nat`-fuel helpers (avoiding `WellFounded.fix` over `mutual inductive`) and pattern-matching fold combinators (`natFold`, etc.) in `CoreIR.eval` so Stage 3 self-certification stays `rfl`-fast and compiles cleanly with zero warnings.
   - Prefix emitted Lean binder names (`_v0`, `_v1`, …) so unused fold/lambda parameters produce zero Lean compiler warnings.
   - Expose `--lift-bool` (finite-`Bool` branch lifting) as an opt-in extraction flag alongside default `strict` mode, always reporting exact `.liveCubicalOp` diagnostics on unsupported dynamic universe paths.
   - Document the **proof-transport data refinement idiom** (keep runtime data in `BinNat`, transport theorems via `ua` and erase them) alongside the value-transport idiom (`natAddViaUA`) in `F3` user guides.
