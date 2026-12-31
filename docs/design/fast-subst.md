# Verified Fast Substitution and Conversion Dispatch (`M10.0d`, issue #2, defect `D17`)

This note specifies the verified kernel optimization that closes defect `D17`
([defect history](../defect-history.md), issue #2): eliminating the exponential
checking cost on higher-path proofs without altering declarative syntax, rules, model semantics,
or any previously pinned theorem statement.

## 1. Problem and root-cause measurements

The `M12.1` library pilot ([pilot report](../experiments/m12-1-library-pilot.md#d17-what-makes-file-5-slow))
stopped on its 10-minute gate-time stop condition when checking
`lib/SyntheticHomotopy/EckmannHiltonSquares.fj` (~900 s for one check, vs. ~1 s for
`lib/Foundations/Identity.fj`). The same cost appeared on the two-path `concat` probe
`Probe/PP.fj` (2.2 kB emitted core), where the default mode and `--v1-strict` took identical time,
isolating 100% of the cost to the verified core kernel.

Profiling `origin/main` (`42faf75`) with `valgrind --tool=callgrind`, fuel-scaling sweeps, and
term-size slices identified **three** distinct, compounding causes in the compiled Lean `4.36.0`
kernel:

### 1.1 Cause 1 (dominant — exponential $\binom{i + k}{k}$): `Fin.cases` inside `lift`

Lean `4.36.0` defines `Fin.cases` via `Fin.induction`:

```lean
def Fin.cases zero succ i := Fin.induction zero (fun i _ => succ i) i
```

Under strict call-by-value evaluation, `Fin.induction.go` loops from `0` up to `i`, evaluating
`succ 0`, `succ 1`, …, `succ (i - 1)` and discarding every earlier result before returning
`succ (i - 1)`. Because `TSub.lift γ := Fin.cases (.var 0) (fun x => (γ x).tren TRen.shift)`
(`Feijoa/Syntax/Subst.lean`) wraps one `Fin.cases` per binder crossed during `tsubst` (and
similarly for `TRen.lift` and `DSub.lift`), evaluating `(TSub.lift^k γ) i` at binder depth `k`
on variable index `i` invokes `Fin.induction.go` and `TSub.lift`/`Tm.tren`
$O\!\left(\binom{i + k}{k}\right)$ times for a *single* `.var` node.

In a 16-variable context (`concat_square_vert`) under 8–12 nested `Pi` or `idRec` binders, a
single variable lookup triggers hundreds of thousands to tens of millions of wasted recursive
evaluations.

### 1.2 Cause 2 (quadratic + allocation): repeated shifts in `tsubst`, `Ctx.lookup`, and `closedShift`

Even with an $O(1)$ case split on `Fin`:

- Closure-based `TSub.lift` allocates one closure per binder crossed, walks `k` closures on every
  `.var`, and shifts a substituted term `u` **`k` separate times** (`((u.tren shift).tren shift)…`)
  when `u` occurs at binder depth `k`.
- `Ctx.lookup` (`Feijoa/Syntax/Subst.lean`) shifts a variable's type one binder at a time
  (`(Γ.lookup k).tshift`), rebuilding variable `k`'s type **`k + 1` separate times** instead of
  once with shift `k + 1`.
- `Ty.closedShift` / `Tm.closedShift` (`(A.dsubst DSub.closed).tren TRen.closed`) runs two full
  AST traversals with lifted `DSub.closed`/`TRen.closed` closures on every `.const` lookup, even
  though a closed declaration has zero free variables and needs at most one zero-closure
  reindexing pass (and $O(1)$ identity when `d = 0, n = 0`).

### 1.3 Cause 3 ($O(\text{fuel})$ per conversion call): eager `convAll` closure tower

`convAll` (`Feijoa/Kernel/Conv/Core.lean`) is strict in `fuel`:

```lean
def convAll : Nat → Sig → ConvFns
  | 0, _ => ...
  | fuel + 1, S =>
      let prev := convAll fuel S
      { ty := convTyStep fuel S prev.ty prev.tm prev.neut, ... }
```

Every call to `convTy 1024` or `convTm 1024` (invoked by `finish` on every `.var`, `.const`,
`.app`, `.lam`, and `.idRec`) eagerly allocates and immediately frees **1,024 `ConvFns` structs
and 3,072 closures** before even checking syntactic equality `if A = B then .ok true`.

### 1.4 Measured before/after results (`origin/main` `42faf75` vs. `M10.0d`, development container)

Best of 3 wall-clock runs (except the pilot's ~900 s baseline on full `EckmannHiltonSquares.fj`):

| Workload | Before (`42faf75`, `--fuel 32`) | Before (`42faf75`, `--fuel 1024`) | After (`M10.0d`, `--fuel 1024`) | Speedup (`--fuel 1024`) | Notes |
| --- | ---: | ---: | ---: | ---: | --- |
| `Probe/PP.fj` (default) | — | 23.33 s | **23.0 ms** | **1,014×** | 2-path `concat` + `concat_pp_p` (2,225 B emitted core) |
| `Probe/PP.fj` (`--v1-strict`) | 22.17 s | 23.34 s | **16.7 ms** (17.1 ms at fuel 32) | **1,398×** | Fuel-independent; ~1.4 s `convAll` overhead gone |
| `PP_small.v1.fj` (`concat_1p`/`p1`) | — | 127 ms | **8.0 ms** | **15.9×** | `convAll` + `lean_del_core_other` eliminated |
| `PP_diag.v1.fj` (`just_ty` + `just_base`) | 26 ms | 137 ms | **5.1 ms** (8.0 ms at fuel 32) | **26.9×** | 5.3× fuel-1024 `convAll` penalty eliminated |
| `EH_1_app.fj` (one 8-arg `concat_pp_p` under 16 vars, `--v1-strict`) | 2.96 s | — | **23.9 ms** (at fuel 32) | **124×** (at fuel 32) | Includes `Foundations.Identity` |
| `EH_mini.fj` (`concat_square_vert` alone, `--v1-strict`) | 10.75 s | 11.82 s | **25.9 ms** (32.0 ms at fuel 32) | **456×** | 16 vars, 5 `concat`s, zero `idRec` reductions |
| `EckmannHiltonSquares` lines 1..111 (`rlucancel_sVs_1_pp_ty`, default) | — | 81.94 s | **134.4 ms** | **610×** | `rlucancel_sVs_1_pp_ty` dropped from 54.5 s to <100 ms |
| Full `EckmannHiltonSquares.fj` (default, 38 decls, pre-cleanup one-sided `concat`) | — | ~900 s (pilot) | **1.21 s** | **~745×** | Apples-to-apples before removing `lib/` workarounds |
| Full `EckmannHiltonSquares.fj` (`--v1-strict`, 38 decls, pre-cleanup) | — | ~900 s (pilot) | **696.3 ms** | **~1,290×** | Pure verified core kernel time (38 decls) |
| Full `EckmannHiltonSquares.fj` (default, 34 decls, two-sided `concat`) | — | (blocked by `D17`) | **1.81 s** (`51.5 ms/decl`) | — | Current `lib/` (4 `*_base` helpers removed, `scripts/bench.sh` §6) |
| Full `EckmannHiltonSquares.fj` (`--v1-strict`, 34 decls, two-sided `concat`) | — | (blocked by `D17`) | **1.29 s** | — | Pure verified core kernel time on current `lib/` (`scripts/bench.sh` §6) |
| `examples/surface/Identity.fj` (default / core only, 110 decls, `bench.sh`) | — | 1,184 ms (default) | **283.2 ms** / **129.6 ms** | **4.2×** (default) | Broader win across existing libraries (`LoopSpace`: 327 → 126 ms) |

**Post-fix callgrind (`EckmannHiltonSquares.fj`, default mode, 38-decl pre-cleanup version):** the entire 38-declaration file
now executes **8.46 G instructions total** (vs. 64 G for a 4-second slice before the fix).
`Fin.induction.go`, `Fin.cases`, `TSub.lift`, `Tm.tren`, and `convAll` are at **0.00%**. Self
instruction share is flat across elaboration (`List.beq` on `List Char` identifiers ~9.8%,
`zonkStep` 3.9%, `ETm.tsubst1`/`tshift` 4.8%) and the verified core kernel (`Sig.len` 6.4%,
`Tm.tsubstFastAt` 5.4%, `FastTSub.applyVar` 3.4%, `Tm.shiftDT` 1.7%), with no dominant secondary
bottleneck.

## 2. Requirements

From issue #2 and the `M12.1` pilot stop condition:

1. Close `D17`: checking `Probe/PP.fj` and `lib/SyntheticHomotopy/EckmannHiltonSquares.fj`
   (both the default mode and `--v1-strict` on emitted core) is no longer exponential in context
   length or binder depth, and `bash scripts/verify-lib.sh` passes with
   `SyntheticHomotopy.EckmannHiltonSquares` imported by `lib/Lib.fj` comfortably inside its
   600 s budget.
2. **Zero weakening of specifications or trust boundary:** every theorem pinned in
   `Feijoa/Audit.lean` keeps its exact statement; all new kernel/syntax proofs remain strictly
   within `[propext, Quot.sound]`; zero `sorry`, `partial`, `unsafe`, `implemented_by`, `extern`,
   `csimp`, or `opaque`.
3. **Preserve profiling probes** (at least `Probe/PP.fj` / two-path `concat` and
   `EckmannHiltonSquares.fj`) with reproducible before/after timings for both the default mode and
   `--v1-strict`.
4. **Remove the `D17` deferral** of `SyntheticHomotopy.EckmannHiltonSquares` from `lib/Lib.fj`
   and `lib/LEDGER.md` in a separate `lib/`-only commit (`lib/README.md`).

## 3. Alternatives considered

| | Approach | Trade-offs |
| --- | --- | --- |
| A | **Replace `Fin.cases` with $O(1)$ `finCases` only** (keep function-based `TSub`/`TRen`/`DSub`). | Removes the exponential $\binom{i+k}{k}$ blowup, but leaves per-binder closure allocation, $k$ repeated `Tm.tren` passes on substituted terms at depth $k$, $k+1$ repeated `tshift` passes in `Ctx.lookup`, double traversal in `closedShift`, and $O(\text{fuel})$ allocation in `convAll`. Also touches `Dim.lean`/`Subst.lean` at the root of the DAG. |
| B | **Replace `DSub`/`TRen`/`TSub` with inductive explicit substitutions everywhere** (`Syntax`, `Rules`, `Model`, `Kernel`, `Extract`). | High churn across `SubstLaws.lean` (2,746 LOC), all of `Rules/`, `Model/`, and `Extract/`, and alters the types of pinned theorems (`Ty.dsubst_comp`, `Tm.tsubst_comp`, `HasType.tren`, `HasType.tsubst`) in `Feijoa/Audit.lean`. |
| C | **Environment-based NbE / closure evaluator** in `Feijoa/Kernel/`. | Avoids substitution during evaluation, but requires re-proving evaluator soundness, monotonicity, and completeness (`L1`–`L5`) over closure values and readback, and still needs fast substitution during bidirectional typechecking unless the checker itself moves to semantic types. |
| D | **Verified zero-closure `FastSubst` proved equal (`=`) to `Subst`, plus direct mutual `convTy`/`convTm`/`convNeut`** *(chosen)*. | Eliminates all three measured causes (exponential `Fin.cases`, quadratic repeated shifting & closure allocation in `tsubst`/`Ctx.lookup`/`closedShift`, and eager `convAll` closure towers) while leaving `Syntax/SubstLaws.lean`, `Rules/`, `Model/`, `Extract/`, and every pinned theorem signature 100% untouched. |

## 4. Design

### 4.1 Verified fast substitution module (`Feijoa/Syntax/FastSubst.lean`)

A new module in layer `Syntax` (importing `Feijoa.Syntax.SubstLaws`, imported by `Feijoa/Kernel/`
and never by `Feijoa/Rules/` so `Rules` and `Model` do not recompile) defines total, zero-closure,
integer-indexed operations and proves each one propositionally equal (`=`) to the corresponding
specification in `Feijoa/Syntax/Subst.lean`:

1. **Combined single-pass zero-closure shift (`Dim.dshiftAt`, `Cof.dshiftAt`, `Ty.shiftDT`, `Tm.shiftDT`):**
   ```lean
   def Ty.shiftDT {d d' n n' : Nat}
       (dcut ddelta : Nat) (hd : d + ddelta ≤ d')
       (tcut tdelta : Nat) (hn : n + tdelta ≤ n') : Ty d n → Ty d' n'
   ```
   - Increments `dcut` under dimension binders and `tcut` under term binders with plain `Nat`
     addition—zero closures, zero `Fin.cases`, zero dependent casts on `Ty`/`Tm`.
   - **One pass per node (issue #389, [ADR-25](../decisions/adr-25-retire-monadtick.md)):**
     `shiftDT` and `Cof.dshiftAt` are plain structural recursion, compiled to closure-free code
     that the strict cost audit checks. Every case is stated as an equation in
     [`FastSubst/Shape.lean`](../../Feijoa/Syntax/FastSubst/Shape.lean) (`Ty.shiftDT_sum`, …;
     `Cof.dshiftAt_call` is in `FastSubst/Sound.lean`) and pinned in `Feijoa/Audit.lean`, which
     requires each to be proved by `rfl`: each field is shifted by one recursive call, so a
     definition that visits a node twice fails the gate. From #124 to #389 the traversal was the
     `Id` run of a `MonadTick` source whose step count `shiftDTM_cost` proved instead.
   - At `.var x`: if `x.val < tcut` returns `.var ⟨x.val, _⟩`, else `.var ⟨x.val + tdelta, _⟩`.
   - **Equivalence (`Ty.shiftDT_eq`, `Tm.shiftDT_eq`):**
     ```lean
     A.shiftDT dcut ddelta hd tcut tdelta hn =
       (A.dsubst (DSub.shiftAt dcut ddelta hd)).tren (TRen.shiftAt tcut tdelta hn)
     ```
   - **Specializations (all 1-line corollaries of `shiftDT_eq`):**
     - `tshiftFast` (`= tshift`), `dshiftFast` (`= dshift`),
     - `closedShiftFast` (`= closedShift`: $O(1)$ identity when `d = 0 ∧ n = 0`; single pass
       via `shiftDT` otherwise),
     - `Ctx.lookupFast` (`= Ctx.lookup`: walks `x.val` `snoc` pointers and calls `shiftDT` once
       with `tdelta = x.val + 1`),
     - `Ctx.dshiftFast` (`= Ctx.dshift`).

2. **Defunctionalized zero-closure parallel term substitution (`FastTSub`, `Ty.tsubstFast`, `Tm.tsubstFast`):**
   ```lean
   inductive FastTSub : Nat → Nat → Nat → Type where
     | single (u : Tm d n) : FastTSub d n (n + 1)
     | pair2 (u1 u0 : Tm d n) : FastTSub d n (n + 2)
     | pair3 (u2 u1 u0 : Tm d n) : FastTSub d n (n + 3)
     | replace0 (u : Tm d (n + 1)) : FastTSub d (n + 1) (n + 1)
     | natStep : FastTSub d (n + 2) (n + 1)
     | listStep : FastTSub d (n + 3) (n + 1)
     | inlSub : FastTSub d (n + 1) (n + 1)
     | inrSub : FastTSub d (n + 1) (n + 1)
     | inTruncSub : FastTSub d (n + 1) (n + 1)
     | quotInSub : FastTSub d (n + 1) (n + 1)
     | head (k : Nat) (u : Tm d (n + k + 1)) : FastTSub d (n + k + 1) (n + 1)  -- 0 ↦ u, x + 1 ↦ x + 1 + k
     | spine (args : Array (Tm d m)) (hlen : args.size = k) : FastTSub d m (m + k)
   ```
   - `Ty.tsubstFastAt` / `Tm.tsubstFastAt` carry plain integer `(ddepth tdepth : Nat)` binder
     depths (with proof-irrelevant bounds `d0 + ddepth = d`, `n0 + tdepth = n`).
   - At `.var x`: if `x.val < tdepth` keeps `.var ⟨x.val, _⟩`; if `x.val` hits a substituted slot,
     shifts the substituted term once via `shiftTerm` ($O(1)$ identity when `ddepth = 0 ∧ tdepth = 0`,
     single `shiftDT` pass otherwise); otherwise shifts the outer variable by an integer offset in
     $O(1)$.
   - **Shape (issues #387, #389):** `Feijoa/Audit.lean` pins the binder and variable equations of
     `tsubstFastAt` and the hits of `FastTSub.applyVar` (both in [`FastSubst/Shape.lean`](../../Feijoa/Syntax/FastSubst/Shape.lean))
     and the cases of `shiftTerm`, and requires each to be proved by `rfl`. They state the
     once-per-term shift without counting steps. Until #389 the step count
     `tsubstFastAtM_cost_le` bounded the work by `size * (FastTSub.weight s + 1)` as well. The
     non-binder cases are not pinned, so a second pass over a field there is unguarded ([ADR-25](../decisions/adr-25-retire-monadtick.md)).
   - **Equivalence (`Ty.tsubstFast_eq`, `Tm.tsubstFast_eq`):**
     `A.tsubstFast s = A.tsubst s.toTSub` and `t.tsubstFast s = t.tsubst s.toTSub`, with direct
     corollaries for `tsubst1Fast`, `tsubst2Fast`, `tsubst3Fast`, and each eliminator substitution.

3. **Zero-closure dimension substitution (`FastDSub`, `dsubstFast`, `dsubst1Fast`) and `listMotiveFast`:**
   - `FastDSub.single r` (`dsubst1Fast`), `FastDSub.wk1` and `FastDSub.swap01` (`dwk1Fast`,
     `dswap01Fast`, for the Kan/HIT reducts, issue #125) and `FastDSub.fn θ` (for the
     unifiers `θ : DSub` that `faceSubsts` reads from its arrays)
     thread an integer `ddepth : Nat` with zero `DSub.lift` closures and zero `Fin.cases` under
     binders, proved equal (`Ty.dsubstFast_eq`, `Tm.dsubstFast_eq`, `Ctx.dsubstFast_eq`) to
     `dsubst` / `dsubst1`.
   - `{Cof,Ty,Tm}.dsubstFastAt` are plain structural recursion. Until #389 a step count
     (`dsubstFastAtM_cost`) proved one step per node; their cases are not pinned since
     ([ADR-25](../decisions/adr-25-retire-monadtick.md)).
   - `Ty.listMotiveFast` specializes `shiftDT` (`tcut = 1, tdelta = 1`) with zero closures, proved
     equal (`Ty.listMotiveFast_eq`) to `Ty.tren TRen.listMotive`.

### 4.2 Direct mutual `convTy` / `convTm` / `convNeut` (`Feijoa/Kernel/Conv/Core.lean`)

Replace the strict closure-tower `convAll : Nat → Sig → ConvFns` with direct mutual structural
recursion on `fuel : Nat` (`termination_by structural fuel`):

```lean
mutual
  def convTyWith (tryFast : Bool) (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
      (A B : Ty d n) : CheckOutcome Bool :=
    match fuel with
    | 0 => .outOfFuel .conv
    | fuel + 1 =>
        convTyStep tryFast fuel S
          (convTyWith tryFast fuel S) (convTyWith false fuel S)
          (convTmWith tryFast fuel S) (convTmWith false fuel S)
          (convNeutWith tryFast fuel S) (convNeutWith false fuel S) Φ Γ A B
  termination_by structural fuel
  ...
end

```

Since [ADR-44](../decisions/adr-44-conversion-table.md) the checker runs the same steps with a table of answers, and `convTyWith`, `convTmWith` and `convNeutWith` are their specification ([design](conversion-table.md)). `convTy` and `convTm` are the versions with the table. The steps therefore take their recursive calls in any type that can pass on an outcome (the class `Steps`).

Since `D18`, the step functions take a `tryFast` flag and a second, non-fast recursive call for each judgment form (`Feijoa/Kernel/Conv/Core.lean`); `convTy` answers what `convTyWith true` answers.

- Using `termination_by structural fuel` compiles via `Nat.brecOn` rather than
  `@[irreducible] WellFounded.fix` + `PSum`/`PSigma` boxing, so both Lean kernel `rfl`/`decide`
  reduction (`Feijoa/Kernel/Complete.lean`, `FeijoaTests/*`) and direct zero-boxing C code
  generation work cleanly.
- Each level checks syntactic equality (`if A = B` / `if t = u`) once inside `convTyStep` /
  `convTmStep`, allocating recursive partial-application callbacks only for the actual recursion
  depth visited (typically 1–10), never `fuel = 1024` levels up front.
- `convTyStep`, `convTmStep`, `convNeutStep`, and their soundness/monotonicity step proofs stay
  intact; only the outer induction wrappers `conv_sound_all` (`Conv/Sound.lean`) and
  `convAll_mono` (`Conv/Mono.lean`) switch from `(convAll fuel S).{ty,tm,neut}` to
  `conv{Ty,Tm,Neut} fuel S`.

### 4.3 Wiring the kernel (`Feijoa/Kernel/`)

- `Feijoa/Kernel/{Eval/Base, Eval/Lit, Conv/Core, Check}.lean` call the `*Fast` operations
  (`lookupFast`, `closedShiftFast`, `tshiftFast`, `dshiftFast`, `tsubst1Fast`, `tsubst2Fast`,
  `tsubst3Fast`, `tsubstFast`, `dsubst1Fast`, `dsubstFast`, `listMotiveFast`).
- Because every `*Fast` operation is proved propositionally equal (`=`) to its `Subst.lean`
  counterpart, `whnfTy_sound`, `whnfTm_sound`, `evalNatLit_sound`, `convTy_sound`,
  `convTm_sound`, `checkTyWf_sound`, `bidir_sound`, `checkDecl_sound`, `checkSig_sound`, fuel
  monotonicity (`Mono.lean`), and Layer `L5` completeness (`Complete.lean`) keep their exact
  statements and discharge the fast calls via the `unfold_fast` tactic macro defined in
  `FastSubst.lean`.
- Because those existing pinned kernel theorems (`Feijoa/Audit.lean` holds the live count) are proved
  directly through the `FastSubst` equivalence lemmas (`Ty.shiftDT_eq`, `Tm.shiftDT_eq`,
  `Ctx.lookupFast_eq`, `Ty.tsubstFast_eq`, `Tm.tsubstFast_eq`, `Ty.dsubstFast_eq`,
  `Tm.dsubstFast_eq`, `Ctx.dsubstFast_eq`), they transitively audit both their statements and
  their `[propext, Quot.sound]` axiom footprint without adding eight extra rows to `Audit.lean`.
- **Remaining closure-based paths (documented scope):** the declarative Kan reduct helpers in
  `Feijoa/Syntax/Subst.lean` stay the specification, so `Rules/` and `Model/` remain untouched.
  Since issue #125 (#279), the audited roots `whnfTm`/`whnfTy` (`Whnf`), `convTy`/`convTm`/`convNeut`
  (`Conv`) build the reducts, the premise types and
  `Φ.dshift` through `Feijoa/Syntax/FastSubst/Reducts.lean`, each proved equal to its declarative
  counterpart. Since issue #412 the bidirectional checker in `Feijoa/Kernel/Check/Defs.lean` does
  the same for `Φ.dshift`, `equivTy`, `truncSqTy`, `quotEqTy`, `quotSetTy` and `Tm.reflId`, and the
  `Check` ratchet in `tools/EnvAudit.lean` roots it (`checkTyWf`, `bidir`, `inferType`, `checkType`,
  `checkDecl`, `checkSig`). Before, checking a `truncRec`, `quotRec` or `Glue` cost about twice as
  much per binder of the motive or the glued type: `34.0M` allocations at `24` binders for
  `truncRec`, `135M` for `quotRec`, and `18 s` for `Glue`, whose `equivTy` work did not allocate
  (`tests/boundaries.sh` `[#125]` and `[#412]`).

## 5. Verification and test plan

1. **Formal equivalence & axiom audit:** all existing pins in `Feijoa/Audit.lean` keep
   their exact statements and `[propext, Quot.sound]` core axiom policy (transitively auditing all
   `FastSubst` equivalence lemmas); Gate `[5/7]` confirms zero escape hatches.
2. **Unit & differential tests (`FeijoaTests/Core.lean`):** test every `FastSubst` operation
   (`shiftDT`, `tshiftFast`, `dshiftFast`, `closedShiftFast`, `Ctx.lookupFast`, `Ctx.dshiftFast`,
   `tsubst1Fast`, `tsubst2Fast`, `tsubst3Fast`, `tsubstFast` for every `FastTSub` constructor (13 since `quotInSub`, `spine` and `head` were added),
   `dsubst1Fast`, `dsubstFast` including `wk1`/`swap01`, `listMotiveFast`) under nested term and dimension binders,
   confirming concrete agreement with `Subst.lean`.
3. **Profiling probes & regression checks (`scripts/bench.sh`, `tests/boundaries.sh`):** preserve
   the `Probe/PP.fj` two-path `concat` probe and verify both `Probe/PP.fj` and
   `lib/SyntheticHomotopy/EckmannHiltonSquares.fj` in the default mode and `--v1-strict`
   (`scripts/bench.sh` §6), plus fuel independence (`--fuel 32` vs. `--fuel 8192`), `< 1 s` wall
   budget, and a negative control in `tests/boundaries.sh` `[D17]`.
4. **Post-fix callgrind check:** profile `EckmannHiltonSquares.fj` after the fix to confirm no
   secondary bottleneck dominates (§1.4: 8.46 G instructions total, flat profile).
5. **Library gate (`lib/` separate commit):** remove the `D17` deferral of
   `SyntheticHomotopy.EckmannHiltonSquares` from `lib/Lib.fj` and `lib/LEDGER.md`, and run both
   `bash scripts/verify.sh` and `bash scripts/verify-lib.sh --bench`.
