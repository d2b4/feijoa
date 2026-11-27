# Verified Fast Substitution and Conversion Dispatch (`M10.0d`, issue #2, defect `D17`)

This note specifies the verified kernel optimization that closes defect `D17`
([capability map](../capability-map.md#4-open-defects), issue #2): eliminating the exponential
checking cost on higher-path proofs without altering declarative syntax, rules, model semantics,
or any previously pinned theorem statement.

## 1. Problem and root-cause measurements

The `M12.1` library pilot ([pilot report](../experiments/m12-1-library-pilot.md#d17-what-makes-file-5-slow))
stopped on its 10-minute gate-time stop condition when checking
`lib/SyntheticHomotopy/EckmannHiltonSquares.fj` (~900 s for one check, vs. ~1 s for
`lib/Foundations/Identity.fj`). The same cost appeared on the two-path `concat` probe
`Probe/PP.fj` (2.2 kB emitted `V1`), where default `V2` and `--v1-strict` took identical time,
isolating 100% of the cost to the verified `V1` kernel.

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

### 1.4 Measured baseline (`origin/main` `42faf75`, development container)

| Workload | `--fuel 32` | `--fuel 1024` (default) | Notes |
| --- | ---: | ---: | --- |
| `Probe/PP.fj` (`V2` default) | — | 23.33 s | 2-path `concat` + `concat_pp_p` (2,225 B emitted `V1`) |
| `Probe/PP.fj` (`--v1-strict`) | 22.17 s | 23.34 s | 94% fuel-independent (`Fin.cases`/subst); ~1.4 s `convAll` |
| `PP_small.v1.fj` (`concat_1p`/`p1`) | — | 0.127 s | Callgrind: ~75% in `convAll` + `lean_del_core_other` |
| `PP_diag.v1.fj` (`just_ty` + `just_base`) | 0.026 s | 0.137 s | 5.3× fuel-1024 overhead purely from `convAll` |
| `EH_1_app.fj` (one 8-arg `concat_pp_p` under 16 vars, `--v1-strict`) | 2.96 s | — | 0.96 s `Foundations.Identity` + **2.00 s** for one 8-arg app |
| `EH_mini.fj` (`concat_square_vert` alone, `--v1-strict`) | 10.75 s | 11.82 s | 16 vars, 5 `concat`s, zero `idRec` reductions |
| `EckmannHiltonSquares` lines 1..111 (through `rlucancel_sVs_1_pp_ty`) | — | 81.94 s | 54.5 s for `rlucancel_sVs_1_pp_ty` alone |
| Full `EckmannHiltonSquares.fj` (38 decls) | — | ~900 s (pilot) | Deferred in `lib/LEDGER.md` while `D17` is open |

*(After-measurements will be recorded here and in [research-log.md](../research-log.md) upon
completion of the implementation.)*

## 2. Requirements

From issue #2 and the `M12.1` pilot stop condition:

1. Close `D17`: checking `Probe/PP.fj` and `lib/SyntheticHomotopy/EckmannHiltonSquares.fj`
   (both default `V2` and `--v1-strict` on emitted `V1`) is no longer exponential in context
   length or binder depth, and `bash scripts/verify-lib.sh` passes with
   `SyntheticHomotopy.EckmannHiltonSquares` imported by `lib/Lib.fj` comfortably inside its
   600 s budget.
2. **Zero weakening of specifications or trust boundary:** every theorem pinned in
   `Feijoa/Audit.lean` keeps its exact statement; all new kernel/syntax proofs remain strictly
   within `[propext, Quot.sound]`; zero `sorry`, `partial`, `unsafe`, `implemented_by`, `extern`,
   `csimp`, or `opaque`.
3. **Preserve profiling probes** (at least `Probe/PP.fj` / two-path `concat` and
   `EckmannHiltonSquares.fj`) with reproducible before/after timings for both default `V2` and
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
   - At `.var x`: if `x.val < tcut` returns `.var ⟨x.val, _⟩`, else `.var ⟨x.val + tdelta, _⟩`.
   - When `ddelta = 0 ∧ tdelta = 0 ∧ d = d' ∧ n = n'`, returns the input in $O(1)$ without
     traversing the AST.
   - **Equivalence (`Ty.shiftDT_eq`, `Tm.shiftDT_eq`):**
     ```lean
     A.shiftDT dcut ddelta hd tcut tdelta hn =
       (A.dsubst (DSub.shiftAt dcut ddelta hd)).tren (TRen.shiftAt tcut tdelta hn)
     ```
   - **Specializations (all 1-line corollaries of `shiftDT_eq`):**
     - `tshiftFast` (`= tshift`), `dshiftFast` (`= dshift`),
     - `closedShiftFast` (`= closedShift`: single pass for `Ty 0 0 → Ty d n` / `Tm 0 0 → Tm d n`,
       $O(1)$ identity when `d = 0 ∧ n = 0`),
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
     | suspMerid : FastTSub (d + 1) (n + 1) (n + 1)
     | inTruncSub : FastTSub d (n + 1) (n + 1)
   ```
   - `Ty.tsubstFastAt` / `Tm.tsubstFastAt` carry plain integer `(ddepth tdepth : Nat)` binder
     depths (with proof-irrelevant bounds `d0 + ddepth = d`, `m0 + tdepth = m`, `n0 + tdepth = n`).
   - At `.var x`: if `x.val < tdepth` keeps `.var ⟨x.val, _⟩`; if `x.val` hits a substituted slot,
     shifts the substituted term once via `shiftDT 0 ddepth 0 tdepth` (returning it untouched in
     $O(1)$ when `ddepth = 0 ∧ tdepth = 0`); otherwise shifts the outer variable by an integer
     offset in $O(1)$.
   - **Equivalence (`Ty.tsubstFast_eq`, `Tm.tsubstFast_eq`):**
     `A.tsubstFast s = A.tsubst s.toTSub` and `t.tsubstFast s = t.tsubst s.toTSub`, with direct
     corollaries for `tsubst1Fast`, `tsubst2Fast`, `tsubst3Fast`, and each eliminator substitution.

3. **Zero-closure dimension substitution (`FastDSub`, `dsubstFast`, `dsubst1Fast`) and renaming (`trenAt`):**
   - `FastDSub.single r` (`dsubst1Fast`) and `FastDSub.fn θ` (for `cofSolve` unifiers `θ : DSub`)
     thread an integer `ddepth : Nat` with zero `DSub.lift` closures and zero `Fin.cases` under
     binders, proved equal (`dsubstFast_eq`, `dsubst1Fast_eq`, `Ctx.dsubstFast_eq`) to `dsubst` /
     `dsubst1`.
   - `listMotiveFast` applies `TRen.listMotive` with integer `tdepth : Nat` and zero closures,
     proved equal (`listMotiveFast_eq`) to `Ty.tren TRen.listMotive`.

### 4.2 Direct mutual `convTy` / `convTm` / `convNeut` (`Feijoa/Kernel/Conv/Core.lean`)

Replace the strict closure-tower `convAll : Nat → Sig → ConvFns` with direct mutual structural
recursion on `fuel : Nat`:

```lean
mutual
  def convTy : Nat → Sig → {d n : Nat} → FaceCtx d → Ctx d n → Ty d n → Ty d n → CheckOutcome Bool
    | 0, _, _, _, _, _, _, _ => .outOfFuel .conv
    | fuel + 1, S, _, _, Φ, Γ, A, B =>
        if A = B then .ok true
        else convTyStep fuel S (convTy fuel S) (convTm fuel S) (convNeut fuel S) Φ Γ A B
  ...
end
```

- Syntactically equal types and terms return `.ok true` immediately with **zero** closure
  allocations.
- Non-equal comparisons allocate callback closures only for the actual recursion depth visited
  (typically 1–10), never `fuel = 1024` levels up front.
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
  statements and discharge the fast calls via `rw [*Fast_eq]`.
- `Feijoa/Audit.lean` and `scripts/verify.sh` pin the headline `FastSubst` equivalence theorems
  (`Ty.shiftDT_eq`, `Tm.shiftDT_eq`, `Ty.tsubstFast_eq`, `Tm.tsubstFast_eq`, `Ctx.lookupFast_eq`)
  and audit them strictly within `[propext, Quot.sound]`.

## 5. Verification and test plan

1. **Formal equivalence & axiom audit:** `Feijoa/Audit.lean` pins the five `FastSubst`
   equivalence theorems and keeps all existing pins unchanged; Gate `[4/7]` verifies strictly
   `[propext, Quot.sound]` with zero `Classical.choice` and zero escape hatches (Gate `[5/7]`).
2. **Unit & differential tests (`FeijoaTests/Core.lean`):** test every `FastSubst` operation
   (`shiftDT`, `tshiftFast`, `dshiftFast`, `closedShiftFast`, `Ctx.lookupFast`, `tsubst1Fast`,
   `tsubst2Fast`, `tsubst3Fast`, `tsubstFast` for every `FastTSub` constructor, `dsubst1Fast`,
   `dsubstFast`, `listMotiveFast`) under nested term and dimension binders, confirming concrete
   agreement with `Subst.lean`.
3. **Profiling probes & regression checks (`scripts/bench.sh`, `tests/boundaries.sh`):** preserve
   the `Probe/PP.fj` two-path `concat` probe and verify both `Probe/PP.fj` (default `V2` and
   `--v1-strict`) and `lib/SyntheticHomotopy/EckmannHiltonSquares.fj` check fast under default
   fuel.
4. **Post-fix callgrind check:** profile `EckmannHiltonSquares.fj` and `Probe/PP.fj` after the
   fix to confirm no secondary bottleneck dominates (e.g., `checkAll`, `Sig.lookup`, or
   structural equality).
5. **Library gate (`lib/` separate commit):** remove the `D17` deferral of
   `SyntheticHomotopy.EckmannHiltonSquares` from `lib/Lib.fj` and `lib/LEDGER.md`, and run both
   `bash scripts/verify.sh` and `bash scripts/verify-lib.sh --bench`.
