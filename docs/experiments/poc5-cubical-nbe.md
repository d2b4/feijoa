# PoC 5 Report: Cartesian Cofibrations, Dependent `com`, and Fuel-Bounded Cubical Conversion

- **Date:** 2026-11-21
- **Artifacts:**
  - `Feijoa/Experiments/CubicalCof.lean` *(retired to git history after graduation)* (PoC 5A: well-scoped Cartesian cofibrations `=, ∨, ∧, ∀`, cube satisfaction, DNF normalizer, unifier, and verified sound & complete decider)
  - `Feijoa/Experiments/CubicalNbE.lean` *(retired to git history after graduation)* (PoC 5B: well-scoped `F2` syntax `Bool`/`Π`/`PathP`/`abort`/`split`/`com`/`fhcom`/`ann`, fuel-bounded face-aware conversion, structural bidirectional checker, `check_sound`, and 10 stress + 4 negative tests)
- **Replay:** retained in Git history. `Feijoa/Experiments/Cubical{Cof,NbE}.lean` is in the tree at `50a425c` (the parent of the retirement commit `901d640`); build it there with `lake build FeijoaExperiments`.
- **Gated milestones / decisions:** Phase 2 (`F2`) entry gate ([Q5](../research-log.md#active-research-questions)), [ADR-06](../decisions.md#adr-06-binder-representation-in-core-syntax) (`Fin d`, `Fin n` stress test), [ADR-05](../decisions.md#adr-05-lean-axiom-policy) (axiom hygiene), [ADR-08](../decisions.md#adr-08-include-cofibration-conjunction--from-f2) (`∧`/`∀` cofibrations), [ADR-09](../decisions.md#adr-09-discrete-type-com-rules-without-equality-reflection) (`fhcom` on `Bool`)
- **Status:** Concluded (all Phase 2 entry-gate criteria passed by >1,000× margin on native speed, with zero dependent casts and zero `Classical.choice`)

## Findings and recommendations

1. **Fuel-bounded face-aware cubical conversion is >1,000× faster than the 50 ms Phase 2 budget in compiled Lean.** After a 4-line face-context pruning optimization discovered by our scaling probes, every one of the 10 `F2` stress tests—including open `sym (sym p)`, `trans (sym p) p`, `sym (trans p q)` (exercising nested `com`-inside-`com` reduction), `coe` on `Π`/`PathP`, `Bool` `fhcom`, and a 3D cube boundary split—completes in **`0.6–48.8 µs`** (`< 0.05 ms` average; `< 0.063 ms` cold single-shot). Even a 5D cube boundary probe (`2^5 = 32` faces) completes in **`126.6 µs`** (`0.127 ms`).
2. **Soundness (`check_sound`) stays completely modular and decoupled from cubical normalization/completeness.** We proved `whnfTm_sound`, `convTy_sound`, `convTm_sound`, and `check_sound` over the full `F2` core fragment (`Bool`, `Π`, `PathP`, `abort`, `split`, `com`, `fhcom`, `ann`) in **1,654 total lines** (1,552 code lines; plus 1,230 lines for `CubicalCof.lean`, which also proves full cofibration completeness `entailsDec_complete` and cube-model completeness `models_iff_entails`).
3. **Well-scoped `Fin d`, `Fin n` syntax passed the `F2` stress test cleanly ([ADR-06](../decisions.md#adr-06-binder-representation-in-core-syntax)).** Adding `Cof d`, `abort`, `split`, `com`, `fhcom`, `ann`, `comPiReduct`, `comPathPReduct`, `DSub.insert1`, `DSub.swap01`, and `TSub.replace0` required **0 dependent casts** (`0` uses of `▸`, `cast`, `Eq.rec`, `Eq.mp`, or `HEq`). A standalone micro-benchmark on the 3+12-constructor dual-indexed `mutual inductive Ty / Tm` showed `deriving DecidableEq` elaborating in **`0.430 s`** vs. **`0.268 s`** for hand-written `BEq` (`1.6×`, only `0.16 s` delta)—confirming indexed `deriving DecidableEq` is *not* a compile-time bottleneck at `F2` scale.
4. **Zero `Classical.choice` across the entire 2,884-line `F2` kernel stack—after catching one new Lean `4.36.0` axiom gotcha ([ADR-05](../decisions.md#adr-05-lean-axiom-policy)).** Using structured `KernelErr` (instead of `String`) and `if m = n` (instead of `m == n` on `Fin d`) kept every executable function (`solve`: **no axioms**; `nf`, `entailsDec`, `whnfTm`, `convTy`, `convTm`, `inferType`, `checkType`: **`[propext]`** only) and every proof (`entailsDec_sound`, `entailsDec_complete`, `models_iff_entails`, `whnfTm_sound`, `convTy_sound`, `convTm_sound`, `check_sound`: **`[propext, Quot.sound]`**) completely free of `Classical.choice`, `sorryAx`, and `Lean.ofReduceBool`.
5. **Four engineering discoveries directly inform `F2` implementation:**
   - **Face-context pruning (`O(4^k) → O(2^k)` speedup):** In `convTy`/`convTm`, passing only the selected equation conjunction `C.map eqc` into `convTyFace`/`convTmFace` (instead of `C.map eqc ++ Φ`) and justifying it with a 1-line `.weaken` in soundness avoided re-expanding all $2^k$ DNF branches of `Φ` inside inner `whnfTm` `entailsDec` calls—speeding up 3D/4D/5D cube splits by **5.3×, 9.8×, and 17.9×** respectively.
   - **Lean `4.36.0` `Fin` `BEq` gotcha:** `m == n` on `Fin d` pulls in `Classical.choice` in Lean `4.36.0`, whereas `if m = n` (via `DecidableEq`) or `m.val == n.val` uses **zero axioms**. (On `Ty`/`Tm` with `deriving DecidableEq`, `A == B` dispatches through `DecidableEq` and stays `[propext]`.)
   - **Callback factoring avoids Lean 4 mutual-recursor timeouts:** A 5-way `mutual` recursion over conversion helpers (or a 12×12 overlapping `match t', u'`) took 17–19 s and hit `maxHeartbeats` during soundness proofs. Factoring non-recursive helpers (`convTmNeutral`, `convTmHeadR`, `convTmHead`) out of `mutual` with explicit callbacks (`ConvTyFn`, `ConvTmFn`) cut compile time to **`8.97 s`** with simple structural proofs.
   - **Two cubical reduction subtleties for [rule-sheet.md](../design/rule-sheet.md) / `F2`:**
     1. *Inconsistent tube under `coe` on discrete types (`Bool`, `Nat`, sums):* `coe Bool r r' b := com Bool r r' ⊥ abort b` has tube `abort` (which does not reduce to `tt`/`ff`), so `whnfTm` must test `entailsDec (d + 1) (φ.dshift :: FaceShift Φ) .cbot` first and discharge the tube side condition via `TmEq.absurd`.
     2. *Open `PathP` endpoint reduction requires threading `Γ` into `whnfTm`/`convTm`:* Checking open `sym p` and `trans p q` requires reducing `p @ 0 ↦ a0` and `p @ 1 ↦ a1` for `p : PathP A a0 a1`, which in turn requires applying the face unifier `Γ.dsubst θ` to the context when entering each DNF face branch. (PoC 5 handles neutral variables `x : PathP A a0 a1`; production `F2` should generalize this to any neutral `p` whose inferred type reduces to `PathP A a0 a1`.)

**Working preference (revisable):**
- **Clear the Phase 2 (`F2`) entry gate (`Q5`):** Keep explicit fuel-bounded face-aware conversion (`convTy`/`convTm` with face-context pruning `C.map eqc` and structured `CheckOutcome`/`KernelErr`) + soundness proved ahead of normalization/completeness. Do not add conversion memoization yet—revisit only if `F3` `Glue` face splits exceed ~5 ms on real benchmarks.
- **Retain well-scoped `Fin d`, `Fin n` ([ADR-06](../decisions.md#adr-06-binder-representation-in-core-syntax)) through `F1` and `F2`:** Zero casts and `0.43 s` `deriving DecidableEq` remove the main `F2` scaling worry from PoC 2. Keep the unscoped fallback documented only in case `F3` `Glue` systems introduce arithmetic telescope casts.
- **Keep `∧`/`∀` cofibrations ([ADR-08](../decisions.md#adr-08-include-cofibration-conjunction--from-f2)) and `fhcom` on discrete types ([ADR-09](../decisions.md#adr-09-discrete-type-com-rules-without-equality-reflection)):** Both worked smoothly in PoC 5 with zero friction.

---

## Architecture and code measurements

| Module | Total lines | Code lines | Dependent casts (`▸`/`cast`) | Clean compile (`lake env lean`) | Warnings / `sorry` / `partial` |
| --- | ---: | ---: | ---: | ---: | --- |
| `Feijoa/Experiments/CubicalCof.lean` | 1,230 | 1,119 | **0** | `0.65 s` real | `0 / 0 / 0` |
| `Feijoa/Experiments/CubicalNbE.lean` | 1,654 | 1,552 | **0** | `8.97 s` real | `0 / 0 / 0` |
| **Total PoC 5** | **2,884** | **2,671** | **0** | `9.62 s` (sequential) | **`0 / 0 / 0`** |

Breakdown of `CubicalCof.lean`:
- Dimensions, substitutions, and `Cof` syntax (`=, ∨, ∧, ∀, ⊥, ⊤`): 163 lines.
- Declarative `Entails` (all 12 Cartesian rules including `all_intro`, `all_elim`, `all_fresh`) + cube satisfaction `Sat`/`Models`: 280 lines.
- DNF normalizer `nf` (with `keep0`/`down0` quantifier elimination), `nf_equiv`, and `sat_nf`: 387 lines.
- Equation unifier `solve`, `choices`, `entailsDec`, `cofEqDec`, soundness (`entailsDec_sound`), completeness (`entailsDec_complete`), and cube-model completeness (`models_iff_entails`): 346 lines.
- Positive + mandatory negative `rfl` tests (including `test_reject_dim_em` rejecting `[] ⊢ i = 0 ∨ i = 1`): 38 lines.

Breakdown of `CubicalNbE.lean`:
- Structured `CheckOutcome`/`KernelErr`, well-scoped `Ty d n` (3 constructors) & `Tm d n` (13 constructors), zero-cast substitutions, and derived `comPiReduct` / `comPathPReduct`: 196 lines.
- Contexts `Ctx d n` (`dsubst`), declarative `TyEq`/`TmEq`/`HasType`, and DNF face-splitting helpers: 218 lines.
- Structural fuel-bounded `whnfTm` + `whnfTm_sound` (L2): 260 lines.
- Face-aware `convTy`/`convTm` (`convTmNeutral`/`convTmHeadR`/`convTmHead` + 2-way `mutual` `convTyFace`/`convTmFace`) + `convTy_sound`/`convTm_sound` (L3): 516 lines.
- Single-pass structural `bidir` (`inferType`/`checkType`) + `bidir_sound`/`check_sound` (L4): 294 lines.
- 10 stress tests + 4 negative tests + 14 `#guard` regression checks: 150 lines.

**Standalone `deriving DecidableEq` micro-benchmark (`F2` scale):**
- On the dual-indexed 3+12-constructor `mutual inductive Ty / Tm`: `deriving DecidableEq` elaborated in **`0.430 s`** vs. **`0.268 s`** for hand-written `BEq` (`+0.162 s`).

---

## Verbatim `#print axioms` audit

All executable definitions and proved theorems across both PoC 5 modules stay completely free of `Classical.choice`, `sorryAx`, and `Lean.ofReduceBool`/`Lean.trustCompiler`:

```text
-- Feijoa.Experiments.CubicalCof
'Feijoa.Experiments.CubicalCof.solve' does not depend on any axioms
'Feijoa.Experiments.CubicalCof.nf' depends on axioms: [propext]
'Feijoa.Experiments.CubicalCof.entailsDec' depends on axioms: [propext]
'Feijoa.Experiments.CubicalCof.test_reject_dim_em' depends on axioms: [propext]
'Feijoa.Experiments.CubicalCof.entailsDec_sound' depends on axioms: [propext, Quot.sound]
'Feijoa.Experiments.CubicalCof.entailsDec_complete' depends on axioms: [propext, Quot.sound]
'Feijoa.Experiments.CubicalCof.models_iff_entails' depends on axioms: [propext, Quot.sound]

-- Feijoa.Experiments.CubicalNbE (executable core)
'Feijoa.Experiments.CubicalNbE.whnfTm' depends on axioms: [propext]
'Feijoa.Experiments.CubicalNbE.convTy' depends on axioms: [propext]
'Feijoa.Experiments.CubicalNbE.convTm' depends on axioms: [propext]
'Feijoa.Experiments.CubicalNbE.inferType' depends on axioms: [propext]
'Feijoa.Experiments.CubicalNbE.checkType' depends on axioms: [propext]

-- Feijoa.Experiments.CubicalNbE (soundness theorems)
'Feijoa.Experiments.CubicalNbE.whnfTm_sound' depends on axioms: [propext, Quot.sound]
'Feijoa.Experiments.CubicalNbE.convTy_sound' depends on axioms: [propext, Quot.sound]
'Feijoa.Experiments.CubicalNbE.convTm_sound' depends on axioms: [propext, Quot.sound]
'Feijoa.Experiments.CubicalNbE.check_sound' depends on axioms: [propext, Quot.sound]
```

---

## Native compiled benchmarks (10 stress tests + 4 negative tests + 3 scaling probes)

**Methodology:** Compiled a native binary via `lake env lean -c` and `lake env leanc -O2`, linking directly against Lake's generated `.lake/build/ir/Feijoa/Experiments/CubicalCof.c` and `CubicalNbE.c` on Lean `4.36.0` (Linux x86-64). To prevent Lean's CAF memoization/hoisting across iterations, each benchmark function takes a runtime `fuel : Nat` parsed from CLI arguments (`128`), computes `fuel + (i - i)` inside the loop, and accumulates step counts into a printed checksum. Each row reports the cold single-shot time (`single_us`), steady-state average over `iters` runs (`avg_us`), exact step count returned by `CheckOutcome`, and outcome tag.

### Main PoC 5 suite (10 stress tests + 4 mandatory negative tests, `fuel = 128`, `500` iterations)

| Test | Description | Outcome | Steps | Cold (`µs`) | Avg (`µs`) | Budget (`50,000 µs`) |
| --- | --- | --- | ---: | ---: | ---: | --- |
| `stress1_openBoolComFace` | Open `com Bool 0 i (i=1) true true ≡ true` under `i=0 ∨ i=1` | `ok(true)` | 8 | `30.45` | **`1.45`** | Pass (34,000× under) |
| `stress2_diagonalPathCom` | Diagonal `⟨i⟩ com Bool 0 i (i=0) true true : PathP Bool true true` | `ok` | 16 | `14.42` | **`2.05`** | Pass (24,000× under) |
| `stress3_coePathP` | `coe (_. PathP Bool true true) 0 1 (⟨i⟩ true)` | `ok` | 9 | `3.58` | **`1.11`** | Pass (45,000× under) |
| `stress4_symAndSymSym` | Open `sym p` and nested `sym (sym p)` in `Bool` (`5`-var ctx) | `ok` | 131 | `60.62` | **`36.43`** | Pass (1,370× under) |
| `stress5_transPath` | Open `trans p q : PathP Bool a c` (`5`-var ctx) | `ok` | 42 | `12.34` | **`8.43`** | Pass (5,930× under) |
| `stress6_nestedPathCom` | Open `trans (sym p) p` and `sym (trans p q)` (nested `com` in `com`) | `ok` | 186 | `62.84` | **`48.81`** | Pass (1,020× under) |
| `stress7_comPi` | `(coe (_. Bool → Bool) 0 1 idBool) true ≡ true` (`com` in `Π`) | `ok(true)` | 10 | `7.25` | **`1.36`** | Pass (36,800× under) |
| `stress8_boolFhcom` | Matching `com Bool ↦ true` and non-matching `com Bool ↦ fhcom ≢ true` | `ok(true)` | 11 | `4.32` | **`1.26`** | Pass (39,700× under) |
| `stress9_cube3FaceSplit` | 3D cube boundary (`i, j, k` disjunctions, 8 faces) nested `split ≡ true` | `ok(true)` | 40 | `19.52` | **`16.31`** | Pass (3,060× under) |
| `stress10_outOfFuel` | `stress7` with `fuel = 1` (verifies clean fuel exhaustion) | `outOfFuel(norm)` | 0 | `6.28` | **`0.58`** | Pass (distinct outcome) |
| `neg1_badSplitOverlap` | Disagreeing overlap `(i=0 ↦ true \| j=0 ↦ false)` under `i=0 ∨ j=0` | `error(badOverlap)` | 0 | `7.05` | **`2.88`** | Rejected cleanly |
| `neg2_badComCap` | Mismatched `com` cap/tube (`tube = false`, `cap = true`) | `error(badCap)` | 0 | `4.07` | **`1.26`** | Rejected cleanly |
| `neg3_invalidDimCover` | Unentailed cover `[i=0 \| i=1]` in empty `Φ` (no dim EM) | `error(coverNotEntailed)` | 0 | `1.03` | **`0.48`** | Rejected cleanly |
| `neg4_falsePathEndpoint` | Checking `sym p : PathP Bool a a` instead of `PathP Bool b a` | `error(badEndpoint)` | 0 | `15.38` | **`7.03`** | Rejected cleanly |

### Additional scaling probes & face-context pruning before/after comparison

To test where naive DNF splitting degrades, we also benchmarked triple-nested `sym (sym (sym p))` (`probe1_sym3`, 100 iters) and 4D/5D cube boundary splits (`probe2_cube4` with 16 faces, 100 iters; `probe3_cube5` with 32 faces, 20 iters). The initial prototype passed `C.map eqc ++ Φ` into `convTmFace`, causing inner `whnfTm` `entailsDec` calls to re-expand all $2^k$ branches of `Φ` ($O(4^k)$ total work). Dropping the redundant `Φ` tail inside `convTy`/`convTm` (passing only the unified equation conjunction `C.map eqc`, justified by `.weaken` in `convTy_sound`/`convTm_sound`) eliminated the quadratic face blowup:

| Benchmark | Faces | Steps | Before (`C.map eqc ++ Φ`) avg (`µs`) | After (`C.map eqc`) avg (`µs`) | Speedup |
| --- | ---: | ---: | ---: | ---: | ---: |
| `stress4_symAndSymSym` | 2 | 131 | `50.19` | **`36.43`** | **1.4×** |
| `stress6_nestedPathCom` | 2 | 186 | `71.51` | **`48.81`** | **1.5×** |
| `stress9_cube3FaceSplit` | 8 | 40 | `86.41` | **`16.31`** | **5.3×** |
| `probe1_sym3` (`sym (sym (sym p))`) | 2 | 178 | `115.92` | **`68.40`** | **1.7×** |
| `probe2_cube4` (4D cube) | 16 | 84 | `454.60` | **`46.30`** | **9.8×** |
| `probe3_cube5` (5D cube) | 32 | 172 | `2,270.55` | **`126.59`** | **17.9×** |

---

## Scope left for full `F2` and `F3`

PoC 5 intentionally leaves the following to mainline `F2`/`F3` (and PoC 6):
- Full type-former coverage (`Empty`, `Unit`, `Nat`, `Sum`, `Σ`, global `Sig`, plus `com` rules for `Nat`, `Sum`, `Σ`) and type-formation judgments (`IsType`).
- General neutral `PathP` endpoint reduction (extending `papp_var_zero`/`papp_var_one` to arbitrary neutral `p` via inferred type, not just variables).
- Dimension-substitution stability lemmas (`TyEq`/`TmEq`/`HasType` stability under `DSub`) and semantic model soundness (`Feijoa/Model/`).
- Universes (`U l`), `Glue`, computational `ua` (tested next in PoC 6), and completeness/normalization proofs.
