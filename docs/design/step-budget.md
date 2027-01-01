# Design Note: Deterministic Kernel Step Budget (`D10` Follow-Up)

**Status:** Design note (`PLAN.md` Phase 11 follow-up; no kernel changes landed yet).  
**Related:** [`kernel.md`](kernel.md), [`agent-tooling.md`](agent-tooling.md), `Main.lean` (`--timeout-ms`, `--fuel`). [ADR-22](../decisions.md#adr-22-cost-proofs-on-a-single-monadic-source) (#124) rejected this note's Option 1 for cost proofs and proved per-function step counts on one monadic source instead; [ADR-25](../decisions/adr-25-retire-monadtick.md) (#389) retired those counts, and names a step budget built here as what would bring counting back.

---

## 1. Problem Statement

Feijoa currently enforces two distinct resource bounds on batch checking:

1. **Kernel recursion-depth `fuel : Nat` (`--fuel`, default `16384`, and `1024` when this was written):** threaded explicitly through every total kernel function (`whnfTy`, `whnfTm`, `convTy`, `convTm`, `checkTyWf`, `inferType`, `checkType`, `checkDecl`, `checkSig`). Returning `.outOfFuel` preserves soundness trivially and keeps all kernel definitions structurally recursive in Lean 4.
2. **External wall-clock `--timeout-ms N` (`Main.lean` `runWithTimeout`):** runs checking in a dedicated Lean task raced against `IO.sleep`, returning `TIMEOUT` (exit `3`) on expiry.

The 2026-11-26 full-repository review (`D10`) observed a structural gap between the two:

- **Depth `fuel` does not bound total work.** A term that calls a recursive helper twice at depth `k - 1` can perform $O(2^{\text{fuel}})$ work while staying inside a modest depth budget. (Pathological transparent-delta chains like `D18`'s `wrap^30` were eliminated algorithmically, but adversarial untrusted inputs can still construct exponential β/recursion trees within fixed depth.)
- **`--timeout-ms` bounds total wall-clock time, but is non-deterministic across hosts and load.** Two machines checking the same file with the same `--timeout-ms` can disagree on whether it succeeds or exits `3` (`TIMEOUT`), which is undesirable for reproducible proof archives and automated verification pipelines.

A **deterministic step budget** (`steps : Nat`) threaded through kernel normalization and conversion would bound total reduction/comparison steps identically on every host.

---

## 2. Current Kernel Surface & Proof Footprint

The verified kernel spanned **17 files** when this note was written (2026-11-29); the rows below sum to 17,213 lines. These figures date the note and are not maintained:

| Layer | Files | LOC | Role |
| --- | --- | ---: | --- |
| Outcomes & cofibrations | `Outcome.lean`, `Cof.lean` | 993 | `CheckOutcome`; face entailment, which has since moved to `Rules/CofDec.lean` (#197) |
| WHNF & literal eval | `Eval/{Base,LitBase,Lit,Sound,Mono,LitComplete}.lean`, `Eval.lean` | 3,601 | `whnfTy`, `whnfTm`, `evalNatLit` + soundness, monotonicity, completeness |
| Conversion | `Conv/{Core,Sound,SoundTm,Mono,CodeComplete}.lean`, `Conv.lean` | 6,114 | `convTy*`, `convTm*`, `convNeut*` + soundness, monotonicity, code completeness |
| Bidirectional checker | `Check.lean`, `Complete.lean` | 6,505 | `checkTyWf`, `inferType`, `checkType`, `checkDecl`, `checkSig` + soundness, monotonicity, completeness |
| **Total** | **17 files** | **17,213** | All theorems proved in `[propext, Quot.sound]`, pinned in `Feijoa/Audit.lean` |

Key verified signatures today:

```lean
-- Feijoa/Kernel/Eval/Base.lean
def whnfTy : Nat → Sig → {d n : Nat} → FaceCtx d → Ctx d n → Ty d n → CheckOutcome (Ty d n)
def whnfTm : Nat → Bool → Sig → {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → CheckOutcome (Tm d n)

-- Feijoa/Kernel/Check.lean
def checkDecl (fuel : Nat) (S : Sig) (d : Decl) : CheckOutcome Unit
def checkSig  (fuel : Nat) (S : Sig) : CheckOutcome Unit
```

Pinned downstream theorems depending on these signatures (in `Feijoa/Audit.lean` and `Feijoa/Frontend/`):
- `checkSig_sound`, `checkSig_mono` / `checkSig_mono_ok`, `checkSig_complete`, `canonSig_complete`
- `checkCoreModules_sound`, `checkCoreModules_resume_sound`, `checkDeclPrefix_resume_sound`
- `checkSurfaceCharModules_sound`, `checkSurfaceCharModulesWithHintsStrict_sound`
- `extractSurfaceFromFiles_sound`, the `Feijoa.Bridge` `extract*_semantic_adequacy` theorems

---

## 3. Candidate Architectures

### Option 1: Threaded Step Counter Inside `whnf` / `conv` / `check` (Explicit State Passing)

Keep depth `fuel : Nat` for structural termination in Lean's kernel, and thread a remaining step counter `steps : Nat` through `CheckOutcome`:

```lean
inductive StepOutcome (α : Type) where
  | ok (val : α) (remSteps : Nat)
  | error (err : CheckErr)
  | outOfFuel (stage : FuelStage)
```

Every `whnfTy`, `whnfTm`, `convTyStep`, `convTmStep`, `convNeutStep`, `checkTyWf`, `inferType`, and `checkType` decrements `steps` by `1` on entry (returning `.outOfFuel` when `steps = 0`) and passes the returned `remSteps` sequentially to the next recursive call.

- **Pros:**
  - Strictly deterministic across CPUs, OSes, and system load; bounds total kernel steps linearly ($O(\text{steps})$ calls, modulo single-step `FastSubst` / `entailsDec` cost).
  - Preserves Lean structural recursion on `fuel : Nat` (zero `WellFounded` overhead).
  - Soundness (`checkSig_sound`) remains straightforward: `.outOfFuel` is still rejected, and `.ok () _` proves `SigWf S`.
- **Cons:**
  - **High proof churn across ~18,000 LOC:**
    - Every `CheckOutcome` match in `Eval/`, `Conv/`, `Check.lean`, `Complete.lean`, `Frontend/Resolve/Check.lean`, `CLI/Check.lean`, and `LSP/Server.lean` changes to unpack `(val, remSteps)`.
    - **Monotonicity becomes 2-dimensional and subtler:** `f₁ ≤ f₂ ∧ s₁ ≤ s₂` implies not only that `.ok v s₁'` upgrades to `.ok v s₂'`, but also `s₁' ≤ s₂'` (required to chain sequential calls like `convAnd` and `checkDecl`!). Notice also that in `convTyDirect` / `convTmDirect` (fast-path fallback when `tryFast = true`), a branch that returns `.ok false` still consumes steps before falling back to `whnf`, so monotonicity must track `remSteps` on **both** `true` and `false` outcomes (or preserve `remSteps` invariants across every `convAnd`/`convBranches` combinator).
    - **Runtime allocation cost:** returning a boxed `(val, remSteps)` pair on every `whnfTm`/`convTm` call allocates in the hot loop (where Phase 11.3 just worked to remove allocations). Avoiding boxing requires `ExceptT`/`StateM` specialization or unboxed custom constructors (`StepOutcome`), which still allocates on every recursive step.
    - **Does not bound single-step work:** a single `FastTSub` over an exponentially shared AST (without hash-consing) or a large `entailsDec` cofibration can still exceed a step budget unless substitution itself also threads steps.

### Option 2: Declaration-Level / Top-Level Step Counter via `StateM` Wrapper Only at `conv`/`whnf` Entry Points

Keep `whnfTy` / `whnfTm` / `conv*` internal helpers unchanged, and only bill steps at top-level `checkTyWf` / `inferType` / `checkType` / `convTy` / `convTm` boundaries.

- **Pros:** smaller diff in `Eval/` and `Conv/`.
- **Cons:** **defeats the purpose** — a single `whnfTm` or `convTm` call on a diverging/exponential β-reduction or `natRec` tree can still spin inside `Eval/Base.lean` or `Conv/Core.lean` without ever returning to `Check.lean`.

### Option 3: Keep Verified Depth `fuel` + Host `--timeout-ms` Now; Defer Full Step Threading Until/Unless Untrusted Multi-Tenant Checking Requires It

Retain:
- Verified depth `fuel : Nat` (`--fuel`) for Lean totality and soundness;
- Algorithmic complexity defenses (`D18` non-exponential mismatch fallback, `FastTSub.spine`, `evalNatLit`) to eliminate accidental blowups on honest libraries;
- External `--timeout-ms` (`D10`) for bounding wall-clock time on untrusted inputs.

Add an optional step counter **only** if a concrete workload requires deterministic cross-host step limits (for example, deterministic proof-checking SLAs or public online proof-checking services), and if so, land Option 1 as a dedicated multi-PR kernel milestone with:
1. A microbenchmark measuring `StepOutcome` allocation overhead against the Phase 11.3 baseline (`lib/Lib.fj` `745 ms`, `EckmannHiltonSquares.fj` `619 ms` `--v1-strict`);
2. A single-step complexity audit of `FastSubst` and `entailsDec` so the step counter cannot be bypassed by one giant substitution;
3. Explicit compatibility wrappers keeping existing pinned `checkSig_sound` / `checkSig_mono` theorems (or bumping their pinned signatures by a design proposal).

---

## 4. Concrete Recommendation

**Recommend Option 3 for Phase 11 (do not churn the kernel right now).**

1. **Cost/benefit today:** Threading `remSteps` through all 17 kernel files touches `Eval/Mono.lean`, `Conv/Mono.lean`, `Complete.lean`, `Eval/Sound.lean`, `Conv/Sound*.lean`, `Check.lean`, and all downstream `Audit.lean` pins, and risks regressing the Phase 11.3 cold-batch speedups via extra allocations on every `whnf`/`conv` call. Meanwhile, all real libraries (`lib/` 13 modules in `1.21 s` by default / `745 ms` `--v1-strict`, all 12 `examples/surface/` modules) check comfortably inside the default depth `fuel = 1024`, and `--timeout-ms` already protects callers against adversarial inputs.
2. **Trigger to revisit (implement Option 1):** Revisit when Feijoa needs deterministic, host-independent rejection of adversarial inputs (e.g., an untrusted web playground, automated grading harness, or cross-host proof-checking benchmark requiring reproducible resource limits). When triggered, follow the Option 1 checklist above (`StepOutcome` with `s₁' ≤ s₂'` monotonicity invariant, plus step accounting inside `whnfTm` and `convTmStep`).
