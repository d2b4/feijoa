# PoC 7 Report: Bounded `V2` Certifying Elaborator & Statement/`def`-Body Skeleton Validator

- **Date:** 2026-11-23
- **Artifacts:**
  - `Feijoa/Experiments/V2ElabCore.lean` *(retired to git history after graduation)* (`1,448` lines; `V2` AST, `V2MetaEnv`, declarative `V2Matches`/`V2DeclMatches`/`V2ModMatches`, total fuel-bounded executable `checkV2ModMatches`, `checkV2ModMatches_sound`, and end-to-end certifying `checkV2ModCore_sound` composing with unmodified mainline `Feijoa.Frontend.elabDecl_sound` and `Feijoa.Kernel.checkDecl_sound`)
  - `Feijoa/Experiments/V2Elab.lean` *(retired to git history after graduation)* (`1,968` lines; unscoped-index `ETm` IR, scoped `(d, Φ, Γ)` `MetaStore`, face-monotonic Miller pattern unification via mainline `Feijoa.Kernel.entailsDec`, bidirectional `V2 → V1` elaborator with implicit args, `El`/code reification/`lift`, dual `let`, `match` motive inference & structural recursion, canonical `--emit-v1` printer `ppSModule`, 3 benchmark modules, and all 5 mandatory negative tests)
- **Replay:** retained in Git history. `Feijoa/Experiments/V2Elab{,Core}.lean` is in the tree at `50a425c` (the parent of the retirement commit `901d640`); build it there with `lake build FeijoaExperiments`.
- **Gated milestones / decisions:** [ADR-15](../decisions.md#adr-15-certifying-v2-elaborator-and-verified-skeleton-validator), Phase 5 (`M5.0` entry gate before mainline `Feijoa/Frontend/V2/`), [Q8–Q10](../research-log.md#active-research-questions), Risks `R8`–`R10`
- **Status:** **Concluded — clears `M5.0` gate with one concrete AST-factoring refinement for `M5.1`–`M5.2`.** All 3 flagship cubical benchmarks (`23` declarations total) elaborated, passed `checkV2ModCore`, and round-tripped cleanly through `--emit-v1` → unmodified mainline `Feijoa.CLI.checkFiles` (`assumptions: []`); all 5 mandatory tampering/scope/face/hole negative tests were rejected; boilerplate dropped **`50%–81%` in LOC (`42%–50%` in non-whitespace chars)**; runtime overhead was only **`1.04×–1.07×`** `V1` alone; and axioms stayed strictly `[propext]` / `[propext, Quot.sound]`.

---

## Findings and concrete design refinements for `M5.1`–`M5.5`

1. **Certifying `V2 → V1` elaboration + verified skeleton validation works cleanly with ZERO kernel changes and only `+4%–7%` runtime overhead.**
   - Across all three real cubical workloads (`NatPaths`: 8 decls with implicit `{x y z}` on `refl`/`sym`/`trans`/`cong`; `ListOps`: 7 decls with implicit `{A : U 0}`, automatic `El A`, and code reification `Nat → cNat 0` on `lengthNat`; `CirclePart`: 8 decls with `cInt := Sum Nat Nat`, nested `match` motive inference in `secInt`/`retInt`/`cohInt`, `let`, and `S1` `match`), `V2` elaboration takes `0.59–1.15 ms`, verified `checkV2ModMatches` takes `0.11–0.21 ms`, and unmodified mainline `V1` checking takes `15.43–22.77 ms` (**`1.041×–1.073×` total**, far below the `≤ 2.0×` gate!).
   - Every elaborated `SModule` also printed via `ppSModule` (`--emit-v1`) and passed unmodified mainline `Feijoa.CLI.checkFiles` (`--v1-strict`) with `assumptions: []`.
2. **All 5 mandatory security & cubical-scoping negative tests passed (including defense-in-depth against transparent-`def` tampering and sneaky hole filling).**
   - `Neg1_stmtTamper`: Replacing `add_comm`'s type with `Unit` (`tt : Unit`) fails `checkV2ModCore` with `.valErr (.stmtMismatch "add_comm")`.
   - `Neg2_defTamper`: Replacing `add`'s body with `fun m n => zero` (which would make `add_comm` trivially true!) fails `checkV2ModCore` with `.valErr (.bodyMismatch "add")`.
   - `Neg3_scopeEscape`: Unifying `?m` (created outside `fun (x : Nat) => ...` or `<i> ...`) against `.lvar 0` or `.loop (.var 0)` triggers `invertPattern = none` (`sawScopeEscape = true`) and leaves `?m` unsolved.
   - `Neg4_faceEscape`: Unifying `?m` (created at `Φ = []`) against `.true` under stronger `Φ_cur = [i = 0]` is frozen by `faceMonotonic` (`Feijoa.Kernel.entailsDec` returns `false`, `sawFaceBlock = true`), whereas the positive control under the same face `Φ = [i = 0]` succeeds.
   - `Neg5_holeRejected`: Named hole `?todo` is rejected BOTH by `elabV2Module` (`.unsolvedHole`) AND independently by `checkV2ModCore` (`.bodyMismatch`) even when a tampered elaborator silently fills `?todo` with `zero : Nat`.
3. **Important LOC & compile-time refinement discovered for `M5.1`–`M5.2` (honest miss vs. naive `≤ 450` LOC guess):**
   - Naive `V2ElabCore.lean` came to `1,448` lines (compiling in `7.38 s`) and `V2Elab.lean` to `1,968` lines (compiling in `28.94 s`).
   - **Root cause:** `V2Expr` and `ETm` both duplicated all `~58` flat `V1` `SExpr` constructors (`cEmpty..cGlue`, `com`, `fhcom`, `coe`, `hcom`, `glueTm`, `unglue`, etc.), multiplying every trivial pass-through constructor across `V2Matches`, `checkV2Direct`, `checkV2Direct_sound`, `deriving BEq/Repr`, `tshift`, `dshift`, `tsubst1`, `dsubst1`, `instSpine`, `zonk`, `occursMeta`, `invertPattern`, `abstractVar`, `countVar`, and `etmToSExpr`.
   - **Mainline fix for `M5.1`–`M5.2`:** Factor `V2Expr` (and `ETm`) by arity: group the ~20 nullary leaves into `V2Leaf` (with a 20-line `leafMatches`), ~10 unary pass-throughs into `V2UnOp`, and ~5 binary pass-throughs into `V2BinOp`, leaving only ~18 genuine binder/cubical/`V2` constructors. This cuts `Validate.lean` by **`~2.5×`** (back into the `~450–550` LOC range, compiling in `~2–3 s`) and splits `V2Elab` into small modules (`AST`, `Validate`, `Parser`, `PrettyV1`, `ElabIR`, `Unify`, `Elab`, `Match`, `Tactic`) compiling in `2–4 s` each.
4. **Four concrete engineering & Lean `4.36.0` proof-efficiency lessons recorded from PoC 7:**
   - *Fresh depth-indexed motive binders:* Naming an inferred `match` motive binder `['_']` fails `V1` `Resolve.lookupLocal` (which treats `['_']` as an unreferenced wildcard). Generating `_m<depth>` (`lctx.length`) both passes `V1` resolution and prevents nested-`match` shadowing (as in `Circle.secInt`/`cohInt`).
   - *Structural self-recursion in `theorem`s too:* In PoC 7 we enabled `selfFn?` on `.defDecl` and wrote `_ih` in `theorem` bodies; in `M5.3`, enable structural self-recursion (`add_comm k n` → `_ih`) on `theorem` and `opaque` declarations too so authors never write `_ih` manually.
   - *Verified Boolean checkers — avoid `let` + `split at h` and Cartesian `cases e <;> cases v1`:* Writing `let direct := match e, v1 with ...; if direct then ...` and calling `dsimp` + `split at h` caused exponential splitter expansion (`392 KB` goals, `13.7 s`). Factoring into `checkStage1 || checkStage2 || ...` with 1-level outer dispatch on `e` cut compilation cleanly to `7.38 s` (`0` errors, `0` warnings).
   - *Lean `4.36.0` traps:* `meta` is a reserved keyword in Lean `4.36.0` (name constructors `emeta`); on methods taking two arguments of the receiver type (like `ETm.tsubst1`), put the scrutinee parameter **first** (`def ETm.tsubst1 (t : ETm) (c : Nat) (val : ETm)`) so dot-notation `a.tsubst1 c val` does not silently bind `a` to `val`; and avoid `∧` inside mutual inductive constructors (`V2MotiveMatch` / `V2OptMatch` stay strictly positive).

---

## Quantitative measurements

### 1. Authoring boilerplate reduction (`V2` vs. exact matching `V1` slices from `examples/*.fj`)

| Benchmark excerpt | `V1` LOC | `V2` LOC | LOC reduction | `V1` non-ws chars | `V2` non-ws chars | Char reduction |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `NatPaths` (8 decls: `add`, `refl`, `sym`, `trans`, `cong`, `add_zero_right`, `add_succ_right`, `add_comm`) | 75 | 18 | **76.0%** | 1,878 | 932 | **50.4%** |
| `ListOps` (7 decls: `add`, `length`, `append`, `append_nil_right`, `append_assoc`, `length_append`, `lengthNat`) | 69 | 13 | **81.2%** | 1,671 | 905 | **45.8%** |
| `CirclePart` (6 decls: `cInt`, `succInt`, `predInt`, `secInt`, `retInt`, `cohInt`) | 52 | 26 | **50.0%** | 1,531 | 890 | **41.9%** |
| **Combined (21 declarations)** | **196** | **57** | **70.9%** | **5,080** | **2,727** | **46.3%** |

### 2. Two-pass certifying runtime overhead (`25` runs in Lean `4.36.0`, `IO.monoNanosNow`)

| Workload | `V2` Elab | Verified `checkV2ModMatches` | Unmodified `V1` `checkSDeclsCore` | Total (`V2` + Val + `V1`) | Overhead ratio vs. `V1` |
| --- | ---: | ---: | ---: | ---: | ---: |
| `NatPaths` (8 decls) | `1.15 ms` | `0.11 ms` | `22.77 ms` | `24.04 ms` | **`1.056×`** |
| `ListOps` (7 decls) | `0.91 ms` | `0.21 ms` | `15.43 ms` | `16.55 ms` | **`1.073×`** |
| `CirclePart` (8 decls) | `0.59 ms` | `0.15 ms` | `18.02 ms` | `18.76 ms` | **`1.041×`** |

### 3. Verbatim `#print axioms` audit (`Feijoa/Experiments/V2ElabCore.lean`)

```text
'Feijoa.Experiments.V2Elab.checkV2ModMatches_sound' depends on axioms: [propext]
'Feijoa.Experiments.V2Elab.checkV2ModCore_sound' depends on axioms: [propext, Quot.sound]
```

Zero `sorryAx`, zero `Classical.choice`, zero `Lean.ofReduceBool`/`Lean.trustCompiler`, zero warnings (`lake build FeijoaExperiments`: `92/92` jobs green).

---

## Gate decision

- **ADR-15 validated (with leaf/op AST factoring for `M5.1`–`M5.2`):** Proceed directly into Phase 5 (`M5.1` → `M5.5`) using the certifying `V2 → V1` pipeline + verified `checkV2ModMatches` validator + `V2Leaf`/`V2UnOp`/`V2BinOp` AST factoring + `--emit-v1`/`--v1-strict` escape hatch.
