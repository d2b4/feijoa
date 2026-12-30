# Program Extraction from a Cubical Theory

`Feijoa/Extract` compiles a checked Feijoa definition into a standalone executable artifact (or callable Lean module) whose runtime output preserves Feijoa's semantics for every valid input supplied **after** compilation.

This document specifies the export contract, the three-stage compilation pipeline (static cubical residualization → typed `CoreIR` → dual-mode Lean emission), the handling of proof erasure, caller obligations, and computational univalence (`transport` along `ua`), and the exact compiler-correctness theorems and TCB boundaries.

## Why extraction from cubical HoTT is non-trivial

Extracting from a cubical type theory faces two problems beyond ordinary MLTT/CIC extraction:

1. **Unbounded data vs. finite tabulation.** The `F0` prototype ([prototype.md](../prototype.md)) extracts unary Boolean functions by evaluating both inputs (`false`, `true`) at compile time into a 2-row `Table`. That cannot handle `Nat`, `List`, or trees, whose inputs arrive at runtime at arbitrary size.
2. **Proof-relevant paths and computational univalence.** In Lean or Rocq (`Prop`), equality proofs are irrelevant and always erased. In HoTT, paths carry computational data: `transport (i ↦ El (ua negEquiv @ i)) b` computes `not b` even though `Bool` is both the source and destination type! An extractor that blindly erases paths or `Glue` produces wrong answers; an extractor that preserves every cubical operation naively at runtime pays massive overhead.

Feijoa answers both problems with **static cubical residualization into a first-order-boundary typed IR (`CoreIR`)** backed by Lean soundness theorems (`extract_sound`, `extractToIR_sound_erased`), lowered to **standalone Lean code (with a `--verify` printed-form `rfl` check)**.

## The export contract

> **Which declaration is extracted.** Extraction starts from the checked core declaration. For a source file that is the module `feijoa check --emit-core` prints, which matches the author's text on its skeleton ([correctness.md](correctness.md#why-the-elaborator-is-checked-not-verified)). Before milestone `M10.0r` a variable capture in the surface front end could make that declaration compute something other than the text (defects `D4`/`D5`, [defect-history.md](../defect-history.md)); the extraction theorems were unaffected, because they relate `CoreIR` to the checked declaration.

### Supported observable interfaces (v1)

An export names a closed checked declaration `f : A → B` (or multi-argument curried function `A₁ → … → Aₖ → B`) in a [checked signature](README.md#central-interface-the-checked-signature). Every exported input and output type must belong to the observable data grammar:

```text
DataTy ::= Unit | Bool | Nat | Pair DataTy DataTy | Sum DataTy DataTy | List DataTy
```

(Polymorphic and higher-order functions may be used freely *inside* `f`'s implementation; they are specialized or beta-reduced before reaching the host boundary. `List` enters the export grammar in `F4`; `Unit`, `Bool`, `Nat`, `Pair`, `Sum` enter in `F1`.)

### Representation relations and verified codecs

For each observable type `D : DataTy`, Feijoa defines:
- A Lean runtime type `HostTy D` (`Unit`, `Bool`, `Nat`, `HostTy A × HostTy B`, `HostTy A ⊕ HostTy B`, `List (HostTy A)`). Note that `Nat` keeps unbounded mathematical range (executed natively on Lean's GMP-backed `Nat`, never silently truncated to machine integers unless a bounded wrapper is explicitly proved).
- An inductive representation relation `Rep D (v_src : Tm 0 0) (v_host : HostTy D) : Prop`, defined structurally by constructors (`zero ↔ 0`, `succ n ↔ k + 1`, `true ↔ true`, etc.).
- Total JSON encoder/decoder functions `encodeJsonChars D` and `decodeJsonChars D` enforcing strict [RFC 8259](../bibliography.md#rfc-8259) §6 unsigned natural numbers (rejecting leading zeros such as `00` and `[03, 09]` consistently in both `Codec.lean` and the standalone emitter prelude), with proved round-trip theorems `decodeJsonChars_encodeJsonChars` and `decodeArgsChars_encodeArgsChars`.

### Export admissibility checks

Before compiling `entry`, `Feijoa.Extract` lowers `entry`'s body and rejects (with a structured diagnostic naming the offending declaration and dependency chain) if:
- **Transitive assumption in entry (including erased proof fields):** By default (`allowErasedAssumptions = false`), `Feijoa.CLI.extractSurfaceFromFiles` rejects any entry whose checked declaration ledger `entryDecl.assumptions` is non-empty (`ENTRY_HAS_ASSUMPTIONS`), catching axioms appearing even inside erased `PathP` fields (such as `def witness : Sigma (s : Nat) * PathP (_. Nat) s (succ zero) := (zero, premise)`). Unrelated axioms elsewhere in the same module (e.g., `Conditional.clean` in the same file as `premise`) and separate classical theorems proved about an assumption-free `def` remain permitted. Passing `--allow-erased-assumptions` opts in to extracting erased-proof-assumption entries while still recording `assumptions` in the emitted header and `--json` metadata, and still rejecting any live computational reachability of an `axiom` (`DEPENDS_ON_AXIOM`).
- **Unimplemented assumption in live computation:** `entry` transitively reaches an `axiom` declaration during live lowering (`DEPENDS_ON_AXIOM`, rejected even under `--allow-erased-assumptions`).
- **Inaccessible opaque body:** `entry` calls an `opaque` declaration in live computation (`DEPENDS_ON_OPAQUE`).
- **Unsupported live cubical operation:** After static residualization, a `papp` on a variable, `abort`, or stuck `split`/`com`/`fhcom` (or in `F3`, `Glue`/`unglue`/`ua`) remains with no executable lowering rule (`LIVE_CUBICAL_OP`).

## Three-stage compilation pipeline

```mermaid
flowchart LR
    Checked["Checked Feijoa Core\n(f : A → B in a checked signature)"]
    Resid["Stage 1: Static Cubical Residualizer\n(symbolic input x : A;\nnormalize PathP, com, Glue, ua,\ninline/specialize higher-order args)"]
    IR["Stage 2: Typed CoreIR\n(algebraic data, first-order defs,\nlet-sharing, match, structural rec;\nzero cubical primitives)"]
    Emit["Stage 3: Self-Certifying Lean Emitter\n(emits def exported +\nJSON CLI wrapper; with --verify,\na Lean-checked agreement theorem)"]
    Native["Pinned Lean 4 Compiler\n(lean -c + leanc → native binary)"]

    Checked --> Resid --> IR --> Emit --> Native
```

### Stage 1: Static cubical residualization (`Feijoa/Extract/Reduce.lean`, `Feijoa/Extract/Residualize/*`, verified for `F1`–`F6b`)

Given a checked closed export `entry` in signature `S` (`extractToIRWith fuel S entry liftBool`, with `extractToIR` = `liftBool = false`):
1. Normalize the declared core entry type via `extNormTy fuel S A` (decoding `El`/codes/`lift` and static `Glue` faces with the kernel's evaluator, leaving `F2` skeletons untouched), erase via `eraseCoreTy A'` (stripping `PathP` arguments and `PathP` fields inside `Σ` types—so `Sigma (s : Nat) * PathP ...` erases to `Nat` and `Pi (p : PathP ...) -> B` drops `p`—erasing `Empty` the same way ([below](#empty-refutations-and-decisions-410)), while rejecting unreduced `F3` type heads with `LIVE_CUBICAL_OP`, and pure-proof exports with `ERASED_EXPORT_TYPE`), and verify that the erased type matches a first-order curried `ExportSig` (`irTyToExportSig`).
2. Lower the body via structural fuel-bounded `lowerTm` (factored through non-recursive `lowerTmWith` so Lean compiles fast and kernel `rfl`/`decide` reduce directly):
   - **Evaluation with the kernel's evaluator (`Feijoa/Extract/Reduce/`, [ADR-30](../decisions/adr-30-one-evaluator.md)):** `extWhnfTm` and `extWhnfTy` call the kernel's `whnfTm` and `whnfTy` with an empty list of faces and with `def`s unfolded. They let an `unglue` compute on a `glueTm` when the annotations agree after evaluation ([how](kernel.md#when-unglue-computes-on-glue)), and so the extractor computes what the kernel computes. `extNormTy` decodes `El`/static `Glue` heads inside expected types, declaration types, eliminator motives, lambda domains, and `com` type lines; `extWhnfTm` symbolically evaluates the heads of `.app`, `.fst`/`.snd` (directly projecting equivalence pairs without lowering contractibility proofs!), `.papp`, and `.unglue`.
   - **Complete cofibration satisfaction & refutation (`extCofSatBool`, `extCofEval0`, `isRefutable0`):** `extCofSatBool DSub.id` decides empty-context entailment `[] ⊢ φ` in linear `O(|φ|)` time at arbitrary dimension `d` (`extCofSatBool_id_iff`, `extCofEval0_iff`), and `isRefutable0 φ := entailsDec 0 [φ] .cbot` decides 0-dimensional refutation `[φ] ⊢ ⊥` via the shared `Rules`-layer decider `Feijoa.Rules.CofDec` (`isRefutable0_iff`), constructively refuting universal boundary cofibrations (including conjunctions and nested quantifiers) emitted inside [Angiuli et al.](../bibliography.md#angiuli-et-al-2021) §2.11 `comGlueReduct` while reducing in Lean's kernel by `rfl`.
   - **Static cubical & `Glue`/`ua` residualization:** Reduces `papp (plam body) r`, `split` under statically true faces (`extCofEval0`), `glueTm`/`unglue` face & β-rules, `com`/`fhcom` endpoint-reflexivity (`r = r'`) and true tube faces (`extCofEval0 φ`), **refutable-tube `com`/`fhcom` restricted strictly to `A'.isF2Skeleton = true`** (`com_refutable_extRelSh` indexed by `EShape`, so `El (ua e @ i)` is NEVER erroneously erased!), and symbolic `com` on `.glue` (`comGlueReduct`), `.pi` (`comPiReduct`), `.sigma` (`comSigmaReduct`), and `.u l` (`comUReduct`).
   - **ANF `letIn` sharing & opt-in `--lift-bool`:** Computational `.app (.lam A body) u` redexes lower to `IRExpr.letIn irU eB` (preventing exponential subterm duplication in `natAddViaParity`, while falling back to static β-reduction on `.cannotInfer` or `.liveCubicalOp`). When `--lift-bool` (`liftBool = true`) is passed, refutable-tube `com` over `.el (.papp (.boolRec C scr p1 p2) (.var 0))` with dimension-independent `scr` (`tryUnshiftTm0`) and non-dependent motive `C` (`tryUnshiftTyVar0`) hoists `scr0` into `IRExpr.ite` and lowers both branches independently, backed by `liftBool_com_branch_hasType` and `extractToIRWith_sound_erased` / `extractWith_sound` strictly within `[propext, Quot.sound]`.
   - Unfolds transparent `def` declarations (rejecting reachable `axiom` with `DEPENDS_ON_AXIOM` and reachable `opaque` with `DEPENDS_ON_OPAQUE`—while ignoring `axiom`/`opaque` occurrences inside erased `PathP` proofs or `com` type lines!).
   - Lowers `boolRec`, `natRec`, `sumRec`, `lam`/`app`, and `pair`/`fst`/`snd` into intrinsically typed `CoreIR`.
3. Any remaining unreduced cubical operation (`papp` on a variable, `abort`, stuck `split`/`com`/`fhcom`/`glueTm`/`unglue`, runtime `dynUA` in strict mode, or unbounded `dynNatUA` in both strict and `--lift-bool` modes) returns `.error (.liveCubicalOp chain)` (`LIVE_CUBICAL_OP`).
4. **Hardened CLI export contract (`Feijoa/Audit.lean`):** `Feijoa.CLI.extractSurfaceFromFiles` rejects non-empty `entryDecl.assumptions` by default (`ENTRY_HAS_ASSUMPTIONS`, opt-in `--allow-erased-assumptions`), accept `--lift-bool`, derive `hasErasedInputPreconds` from the exact `extNormTy`-decoded `ExtractedProg.shape` (`EShape.hasErasedInput`, proved meaningful by `extractToIRWith_noPreconds_sound`), emit entry name / assumption list / erased-input-precondition metadata in generated headers (`emitLeanModuleWith`) and `--json`, and prove `extractSurfaceFromFiles_sound` universally over `liftBool` (see `Feijoa/Audit.lean` for live clauses).

**Worked examples (verified end-to-end in `F2`–`F3`):**
- **`F2` (`examples/NatPaths.fj`):** `certAddComm` constructs `(add m n, refl (add m n))` and transports it via **dependent `coe`** along the cubical proof `add_comm m n` to return `Sigma (s : Nat) * PathP (_. Nat) (add n m) s`. Stage 1 erases both `coe` and `PathP` (with zero erased input preconditions), yielding a zero-overhead `Nat → Nat → Nat` executable running `[500000, 1] -> 500001`.
- **`F3` (`examples/Univalence.fj`):** Both forward `negByUA : Bool → Bool` (`coe 0 1` along `ua negEquiv`) and reverse `negByUARev : Bool → Bool` (`coe 1 0`, exercising `comGlueReduct` contraction/fiber projection) check with empty assumptions `[]`, residualize in strict mode (`liftBool = false`) straight down to Boolean negation (`1.80 ns/call` vs. `1.78 ns/call` for direct `notBool`, **`1.01×`**), verify `--verify` (`rfl`), and flip both Boolean bits in standalone zero-import native binaries. `dynUA` fails with `LIVE_CUBICAL_OP` in strict mode and hoists cleanly under `--lift-bool` (`[true, true] -> true`, `[false, true] -> false`, etc.); `dynNatUA` fails with `LIVE_CUBICAL_OP` in both modes.
- **`F3` (`examples/BinNat.fj`):** `natAddViaParity : Nat → Nat → Nat` transports `parityAdd : ParityNat → ParityNat → ParityNat` across `ua parityEquiv : PathP (_. U 0) ParityNat Nat` (built from full half-adjoint equivalence `haEquiv`, `secParity`, `retParity`, `cohParity`). Stage 1 completely eliminates all `Glue`/`com`/equivalence proofs, leaving `fromParity (parityAdd (toParity m) (toParity n))` running `[500000, 1] -> 500001` in `4.82 ms` standalone native C!
- **`F4`–`F5c` verified (`examples/List.fj`, `examples/Circle.fj`, `examples/surface/{Suspension,Truncation,UniversePoly,Identity}.fj`):** `List A` lowers to `DataTy.list`, `IRTy.list`, `CoreIR.{nil,cons,listFold}` (backed by tail-recursive `listFoldHost`), and verified JSON array `[...]` codecs for unbounded list extraction (`certAppend`, `reverseNat`, `mapSucc` on 20,000-element JSON lists with O(1) stack, `flattenNat`); `S¹`, `Susp A`, `Trunc A` (incl. `coeSusp`/`coeTrunc`), and Swan's `Id A a₀ a₁` (erased in `eraseCoreShape` alongside `PathP`, with static `idRec`/`coeId` reduction) stay inside static cubical residualization so all `Circle.wind*`, `Surface.LoopSpace.windDecode*`, `Surface.Suspension.certSuspEmptyBit`, Singleton-extracted `Surface.Truncation.certTrunc{Bit,Two}`, and Swan-`Id` `Surface.Identity.certIdAdd` & `Surface.Identity.certIdNotByUA` (lowering `transportId` through `J` on `uaId notEquivPoly`!) pass `--verify` (`rfl`) and run natively (while live `Circle.winding`, `windRoundTrip`, `openSuspBit`, `openTruncUnit`, and `openIdUse` are rejected with `LIVE_CUBICAL_OP`). In `F5b`, exported entries must be monomorphic (`levelParams = 0`; polymorphic entries like `Surface.UniversePoly.liftOut` are rejected with `NON_DATA_EXPORT_TYPE`), while calls to universe- and type-polymorphic helpers instantiate to ground levels and monomorphize cleanly via `Residualize/`'s `.app` whnf fallback (`Surface.UniversePoly.certPolyUA` through polymorphic `ua.{0}` and `Surface.UniversePoly.certPolyLiftNat` through polymorphic `Lift.{0, 1}` pass `--verify` `rfl` and run natively).

### Stage 2: Typed intermediate language (`Feijoa/Extract/CoreIR.lean`, verified for `F1`–`F6b`)

`CoreIR` is an intrinsically typed (`IRExpr : List IRTy → IRTy → Type`), strictly terminating functional language in Lean:

```text
IRTy   ::= unit | bool | nat | pair IRTy IRTy | sum IRTy IRTy | arr IRTy IRTy
         | list IRTy                              (* F4 *)
IRExpr ::= var m | unitLit | bLit b | nLit n | succ e
         | natOp o a b                            (* o = add, sub or mul on Lean's binary Nat, via optNat *)
         | ite c t f
         | natFold z s n                          (* tail-recursive natFoldHost: O(1) stack in C *)
         | natFoldFun z s n                       (* a fold to functions, run from n down, via optNat *)
         | natCase z s n                          (* M9.3 verified O(1) non-recursive Nat.casesOn via optCase *)
         | pair a b | fst p | snd p | inl a | inr b
         | sumCase u v s
         | lam body | app f u                     (* internal higher-order; first-order DataTy at export boundary *)
         | letIn e1 e2                            (* F3 ANF sharing — verified *)
         | nil | cons h t | listFold z c l        (* F4 tail-recursive listFoldHost *)
         | listCase z c l                         (* M9.3 verified O(1) non-recursive List.casesOn via optCase *)
```

Because `CoreIR` allows only structural folds (`natFold` backed by tail-recursive `natFoldLoop` / `natFoldHost`, and `listFold`), non-recursive `O(1)` case splits (`natCase`/`listCase` via built-in `Nat.casesOn`/`List.casesOn`, specialized automatically by the verified pass `IRExpr.optCase` + `IRExpr.eval_optCase` strictly within `[propext, Quot.sound]` to eliminate exponential blowup on simultaneous-recursion extractions such as `Surface.Hedberg.certDecEqNat`), and simply typed β-normalizing functions, **every well-typed `CoreIR` expression terminates on all inputs by structural recursion**, with a tiny total evaluator `IRExpr.eval`.

#### Folds over `Nat` (#568)

**The problem.** A library function of two numbers usually recurses on the first and has a function of the second as its value. `pos_sub` in `Foundations.Integers`, which every comparison of integers uses, is one, and so are `sub`, `nat_dec_paths`, `nat_min` and `nat_div`. `natFold` starts at 0, so it builds one closure for each unit of the first number before it looks at the second. Comparing two numbers near 2 · 10⁸, for the fourth decimal of √2, took 8.9 GB and ended in a stack overflow.

**What the extractor does.** After `optCase`, the pass `IRExpr.optNat` rewrites these folds, from the inside out:

| The step of the fold | Result |
| --- | --- |
| `succ ih` | `natOp add`: the number of steps plus the starting value |
| `a + ih` or `ih + a`, where `a` uses neither `ih` nor the counter | `natOp mul`, then `natOp add` unless the starting value is the literal 0 |
| `fun b => match b with \| zero => u \| succ b' => ih b'`, where `u` does not use `ih` | Two `natOp sub`, which say how far apart the numbers are, and one case split |
| the same with `succ (ih b')`, as in `nat_min` | The same with one `natOp add` in each branch, for the steps that were counted |
| any other `fun a => ...` | `natFoldFun`, which starts at `n` and makes the recursive call only where the step makes it |

Two small rewrites let these shapes appear: applying a function that only does one operation becomes the operation, and a case split that puts a `Sum Unit Unit` together again is dropped, since that is what erasing the proofs of a decision leaves in `nat_dec_paths`. `IRExpr.eval_optNat` (`[propext, Quot.sound]`) proves that the pass keeps the value of every expression, so the extraction theorems keep their statements. The emitted program calls `Nat.add`, `Nat.sub` and `Nat.mul`, whose compiled form was already trusted with the Lean compiler.

**What it does not do.**

- `natFoldFun` takes one step at a time. `nat_div 1000000000 3` takes 1.8 s, and 9 MB, because each step ends with the recursive call. A step that does work after the call still needs stack in proportion to the smaller number. Under `extract --run` that is more stack than before the pass: a minimum that adds two at each step ran on 3,000,000 twice and now overflows the stack, though it still runs on 2,000,000 twice ([log](../research-log/2026-12-29-folds-over-nat.md)). The compiled program needs less memory than before.
- A step that is not written as a `fun` keeps its fold. It may compute something once and use it in every call, and running it from the top could compute it once for each call.
- `nat_pow` multiplies once for each unit of the exponent. Folds over lists are unchanged, and a function that recurses on two lists at once still builds a closure for each element.
- The kernel does not use this. Its [literal evaluator](numerals.md#62-the-literal-evaluator) has a closed form for steps that add a constant to the recursive result and for steps that ignore it, and none for multiplication or comparison.

**What others do.** Every system we looked at represents numbers in binary and replaces the arithmetic functions:

- Rocq leaves it to the user. The library file [`ExtrOcamlNatInt`](../bibliography.md#rocq-extraction-of-nat) maps `nat` to OCaml's `int` with "efficient (but uncertified)" replacements for named functions, and warns that the mapping alone "does not change the complexity of functions".
- [Lean](../bibliography.md#lean-4-natural-numbers) and [Agda](../bibliography.md#agda-built-in-naturals) replace named functions, in Agda those that the user binds with a pragma.
- [Idris 2](../bibliography.md#idris-2-naturals) replaces its own `plus`, `mult`, `minus`, `equalNat` and `compareNat` by name, and recognizes conversions between `Nat` and `Integer` by the shape of their definition.
- For exact real numbers, [Krebbers and Spitters](../bibliography.md#krebbers-and-spitters-2013) made the operations 100 times faster with rationals over fast integers, which they write as a separate implementation behind an interface.

**Alternatives.**

- *Bind library names to operations,* as those systems do. It is simpler, and a library's `add` would be fast however it is written. But the extractor would depend on names in `lib/`, and each binding would need a proof about that definition. `optNat` recognizes the shape, as the kernel's literal evaluator does, and one proof covers every definition. The cost is that a definition of another shape stays slow without a warning.
- *Write the integers of `lib/` in binary.* That would help the kernel too. It changes statements ported from Quince, and unary programs in other libraries would keep the problem.
- *Only run folds to functions from the top.* That bounds the memory, but the fourth decimal of √2 would take 14 s and each further one 100 times longer.
- *Document the limit.* The owner asked on 2026-12-29 for the cause to be fixed.

**What would change this:** a program people want whose recursion has none of these shapes. A binding from names to operations could then be added beside the pass. [Measurements](../research-log/2026-12-29-folds-over-nat.md).

### Stage 3: Dual-mode Lean emission & exact trust boundary (`Feijoa/Extract/EmitLean.lean`)

`EmitLean.lean` emits identical `def exported` and `def main` bodies in two modes. The emitted `main` is one line, `Feijoa.Extract.exportedMain exportSig exported args`, which calls the wrapper defined once in `Runtime.lean` (#411). Its pure step, `runExportedChars` (decode the arguments, `evalArgs`, encode the result), is the function `feijoa extract --run` calls through `CLI.evalExtracted`; `runExportedChars_ok` and `runExportedChars_error` (`Feijoa/Extract/RunExported.lean`, within `[propext]`) state what it returns, so `CLI.runExtracted_ok` and the two theorems of #386 describe the step every native program runs. Trusted around that step: `exportedMain`'s `IO` (reading the argument or standard input, printing, the exit code), the printed text of `exportSig`, which must denote the `ExportSig` of `prog`, and the Lean compiler. `tests/extraction.sh` checks that no emitted file names the three steps outside the embedded runtime and that its `main` is the one-line call, with two negative controls.

1. **Standalone zero-import emission (default):** Emits a self-contained `.lean` file embedding the zero-import verified module [`Feijoa/Extract/Runtime.lean`](../../Feijoa/Extract/Runtime.lean) **verbatim at compile time** (`standaloneRuntimePrelude := (include_str "Runtime.lean") ++ "\n"`), eliminating manual prelude string duplication by construction: `CoreIR.lean` and `Codec.lean` import `Feijoa.Extract.Runtime` and prove all fold and strict-JSON codec theorems directly about those exact definitions (`tests/extraction.sh` additionally checks zero-import compilation of `Runtime.lean`, byte-for-byte identity with `standaloneRuntimePrelude`, and sibling-namespace parity across all 6 `DataTy`s). The wrapper catches `IO.Error` on stdin reads (e.g., invalid UTF-8 → exit `1` with `feijoa-extracted: input error:`), and compiles with `unset LEAN_PATH LEAN_SRC_PATH && lean -c && leanc` into a relocatable native binary.
2. **Verification-mode emission (`--verify`):** Emits `import Feijoa.Extract.CoreIR` + `import Feijoa.Extract.Codec` + `import Feijoa.Extract.KernelRfl`, both `def exported` and `def exportedIR`, and `theorem exported_matches_ir : exported = Feijoa.Extract.IRExpr.eval exportedIR () := by kernel_rfl`. [`kernel_rfl`](../../Feijoa/Extract/KernelRfl.lean) hands `Eq.refl exported` to the kernel without the elaborator's `isDefEq`, which exceeded the default heartbeats on entries that compute through the `Q` quotient (#261); the kernel still checks the equation, so a mismatch fails there.
   - **What `--verify` certifies:** Checking this file with `lean` ([recipe](../testing.md#3-standalone-compilation--native-verification-recipe)) verifies that the printed Lean term `exported` evaluates identically to the printed `CoreIR` term `exportedIR`, catching syntax, precedence, or binder-shadowing bugs in `emitIRExpr` relative to `emitIRExprAST`.
   - **What remains in the emitter TCB:** While `extractSurfaceFromFiles_sound` binds `out.leanSource = emitLeanModuleWith ... verify out.prog` for the requested qualified entry and standalone mode embeds the exact verified `Runtime.lean` source verbatim, both `exported` and `exportedIR` are still printed from the same in-memory `prog.ir` inside `emitLeanModuleWith`. An independent Lean-kernel source-replay check (`--verify-replay` re-running `extractSurfaceFromFiles` by `rfl` on `.fj` source) was evaluated in Phase 11 and intentionally not added: Lean's uncompiled kernel reducer takes seconds even on 2-declaration `NatAdd.fj` and minutes on multi-module cubical libraries (tracked separately under Issue #54). Consequently, **source-to-`CoreIR` (`extract_sound` / `extractToIR_sound_erased` / `Feijoa.Bridge.extractSurfaceCharModules_semantic_adequacy`) is the strongest proved extraction guarantee**, while using a standalone binary adds trust in the expression printer (`emitIRExpr`), the printed `exportSig`, the `IO` in `exportedMain`, `lean -c`/`leanc`, and the OS runtime. [native-tcb.md](native-tcb.md) compares routes to shrink this (#208). `feijoa extract --run` (#216) evaluates the entry inside `feijoa` with `IRExpr.eval` instead, so a run that way trusts none of the per-program printer, elaboration or compilation steps, only the `feijoa` binary and its unproved I/O (`CLI.runExtracted_ok`).

## Proof erasure policy & caller obligations (`F1`–`F6b`)

Object-level HoTT propositions (`isProp P := Π x y : P, PathP (_. P) x y`) express path-connectedness, **not** an automatic compiler erasure rule. Erasing an argument, pair field, or `coe` is permitted only when justified by a proved soundness lemma against our logical relation `ExtRel S A t e v` (implemented via `EShape`-indexed `ExtRelSh`):

1. **`PathP` & `Id` erasure and verified caller-obligation metadata (`F1`–`F6b`, `M4.7b`/`M6.12` verified):** `eraseCoreShape` computes the decoded `EShape` on the exact `extNormTy`-normalized entry type `A'`, stripping `PathP` and Swan `Id` witnesses from `Σ` pairs (e.g., `certAdd`, `certAddComm`, `certIdAdd`) and dropping `PathP`/`Id` parameters from `Π` types (e.g., `transportCert`) when no live cubical `papp`/`idRec` observes them. `ExtractedProg.hasErasedInputPreconds := shape.hasErasedInput` derives caller-obligation metadata from that exact decoded shape (so `El (cPi ...)` and direct `Pi` spellings agree, nested `.piDrop` inside returned `Sigma`s is flagged, and `El (cBool 0) -> Bool` is not false-flagged), and **`extractToIRWith_noPreconds_sound`** (threaded into `extractSurfaceFromFiles_sound`) proves its meaning:
   - *Verified zero-precondition exports (`hasErasedInputPreconds = false`, header `erased-input-preconditions: none`):* `add`, `certAdd`, `certAddComm`, `negByUA`, `negByUARev`, `natAddViaParity`, `dynUA`, `ListOps.*`, `Circle.wind*`, `Surface.Identity.certIdAdd`/`certIdNotByUA`, and `El`-decoded equivalents (`boolIdIndirect`, `boolIdCode`). By `extractToIRWith_noPreconds_sound`, **every** valid runtime JSON input tuple applies via `ApplyNoPrecond` with zero caller proof obligations and matches `CoreIR` via `ExtRelSh`.
   - *Erased-precondition exports (`hasErasedInputPreconds = true`, header `erased-input-preconditions: yes`):* `transportCert`, `Review.direct`, `Review.indirect` (`El (cPi ...)`), and `Review.sneaky` (nested `.piDrop` inside `Sigma`). Warns that the runtime JSON interface cannot check erased proof arguments; callers remain responsible for supplying inputs for which those proofs exist.
2. **Dependent `F2`-skeleton `coe`/refutable-tube erasure (`F2`–`F6b` verified):** `com_refutable_extRelSh` proves that every `com`/`fhcom` with `isRefutable0 φ = true` and `A'.isF2Skeleton = true` (no `U l`, `El`, `Glue`, `S¹`, `Susp`, `Trunc`, `Quot`, or `Pushout` heads outside erased `PathP`/`Id`) preserves `ExtRelSh` identically—erasing both constant-type and dependent-type `F2` `coe` at zero runtime cost without equality reflection, while `F3` universe/`Glue` lines (`El (ua e @ i)`) reduce through `comGlueReduct` / `comPiReduct` / `comSigmaReduct` / `comUReduct` so computational univalence is preserved faithfully.
3. **General parametricity / `isProp` erasure (v2+):** Dropping arbitrary non-`PathP`/non-`Id` `isProp` fields remains deferred until justified by a parametricity proof.

### `Empty`, refutations and decisions (#410)

[ADR-35](../decisions/adr-35-finite-types-as-numbers.md) decides that a live `emptyRec` will be lowered, in files without an axiom. This section describes the extractor until that is built.

`eraseShape` maps `Empty` to `.erased`, as it does `PathP`, so a refutation `A -> Empty` erases completely and a decision `Sum P (P -> Empty)` lowers to `IRTy.sum T .unit`, where `T` is `P`'s erasure, or `.unit` when `P` is a path: one bit. Until #410 a syntactic check refused every type that mentioned `Empty` outside a `PathP`, which blocked every entry that computes through `int_dec_paths` and other decision procedures. The four questions #410 set:

- **`ExtRel` at `Empty` and `A -> Empty`.** Both get the `.erased` shape, whose relation is `HasType S [] .nil t A` and nothing more. The relation is not empty at `Empty`. It does not need to be, because no lowered program inspects a value of type `Empty`: an `emptyRec` whose motive erases is erased with the rest of its term, and any other `emptyRec` is refused (next point). The fundamental lemma (`lowerTm_sound`, `lowerRes_ir_extRelSh`) never used the check. Removing it removed hypotheses from private lemmas in `Feijoa/Extract/Residualize/Entry.lean`, and `dataTy_eq_of_noErased` now rules `Empty` out through `hasErased`. No statement among `extractToIRWith_sound_erased`, `extract_sound`, `extractToIRWith_noPreconds_sound`, `CLI.extractSurfaceFromFiles_sound` and the `Bridge` adequacy theorems changed its text, and the definitions they mention (`ExtRel`, `Rep`, `ApplyNoPrecond`, `EShape.hasErasedInput`) were unchanged by that change. The extractor accepts more programs and states the same guarantee about each.
- **What an entry still may not do.** An entry of type `Empty` or `A -> Empty` erases completely and fails with `ERASED_EXPORT_TYPE`, as a pure `PathP` entry does. A live `emptyRec`, one whose motive has runtime data, still fails with `UNSUPPORTED_EMPTY_TYPE`, now the only source of that code. Lowering it would need every closed `e : Empty` reaching it to be absurd. An axiom reached only through erased positions breaks that under `--allow-erased-assumptions`, since axiom detection skips erased subterms. Without axioms, the proof would need the model's consistency, and `Extract` does not import `Model`. `Empty` in a data position of an output, as in `Sum Nat Empty`, encodes that side as `unit`, exactly as `Sum Nat (PathP ...)` does.
- **What the caller must supply.** An input whose type contains `Empty`, such as `A -> Empty` or `Sum Nat Empty`, has an erased component, so `EShape.hasErasedInput` is true and the header and `--json` report `erased-input-preconditions: yes`, as for a `PathP` input. The runtime cannot check that a refutation exists, and the result is proved only for arguments for which one does.
- **Alternatives.** (a) A library workaround: a `Bool`-valued decision next to each `Sum`-valued one, with a proof that the two agree. That costs a second definition and an agreement lemma per decision procedure, and a rewrite of every caller and of the caller's proofs, as for `frac_eqb` on `int_dec_paths`, and later for the `DecidablePseudoOrder` and `CutsBoxDecide` ports (#405). (b) A new `EShape` whose relation is `False` at `Empty`, which would make `emptyRec` lowerable. Refutations would then be live, so their bodies would have to lower. `int_dec_paths` builds its refutations from `intEncode`, a `coe` whose type line is stuck on `p @ i` for a path variable `p`, which lowering refuses as `LIVE_CUBICAL_OP`. (b) would also touch every case analysis on `EShape`. It was reasoned through, not built.

**Recommendation, taken in mainline:** erase `Empty`, and keep refusing a live `emptyRec`. The change needs no owner decision, because no pinned extraction or `Bridge` theorem changed its statement or the definitions it states ([organization.md](../organization.md#how-preferences-and-decisions-evolve)). What would change it: a library entry that needs a live `emptyRec`, which would need a consistency hypothesis on the extraction theorems (an owner question), or a pinned theorem that has to mention `Empty`. Evidence: [research log, 2026-12-20](../research-log/2026-12-20-empty-erased-decisions-extract.md).

## The extraction correctness theorems (`Feijoa/Audit.lean`, `[propext, Quot.sound]`)

The theorems below are pinned in [Feijoa/Audit.lean](../../Feijoa/Audit.lean). They say which value a program returns: the source term equals it by the rules (`TmEq`), and `ExtRel` says this for programs that take or return functions and proofs. They do not say by which steps the source term reaches that value ([ADR-30](../decisions/adr-30-one-evaluator.md) has the reasons). For a source without assumptions, the theorems of `Feijoa/Bridge.lean` (item 5) do speak of evaluation, as the model defines it.

In detail:

1. **General proof-erased soundness (`Feijoa.Extract.extractToIRWith_sound_erased` and `Feijoa.Extract.extractToIR_sound_erased`):**
   Cover direct `DataTy` functions, proof-carrying certified functions (`certAdd`, `transportCert`, `certAddComm`, `certIdAdd`), `F3` `Glue`/`ua` transports (`negByUA`, `negByUARev`, `natAddViaParity`, `certPolyUA`, `certIdNotByUA`), and opt-in `--lift-bool` hoisting (`dynUA`) via `ExtRel S A (.const entry []) (some prog.sig.toIRTy) (prog.ir.eval ())`.
2. **Direct multi-argument `ExportSig` soundness (`Feijoa.Extract.extractWith_sound` and `Feijoa.Extract.extract_sound`):**
   Quantify over **all** curried runtime inputs `(xs_host : HostArgs es.inputs)` and canonical source terms `(xs_src : SrcArgs es.inputs)` with `RepArgs xs_src xs_host` (in both strict mode and `--lift-bool`):
   ```lean
   ∃ (v_src : Tm 0 0),
     TmEq S [] .nil (applyArgs (.const entry []) xs_src) v_src es.output.toTy ∧
     Rep es.output v_src (evalArgs es.inputs es.output ((hSigEq ▸ prog.ir).eval ()) xs_host)
   ```
3. **Unbounded JSON codec round-trips (`Feijoa.Extract.Codec`):**
   `decodeJsonChars_encodeJsonChars` and `decodeArgsChars_encodeArgsChars` prove round-trip correctness over `List Char` for all 6 `DataTy`s (`Unit`, `Bool`, `Nat`, `Pair`, `Sum`, `List`) and arbitrary argument lists directly over `Feijoa.Extract.Runtime`.
4. **Top-level CLI composition (`Feijoa.CLI.extractSurfaceFromFiles_sound` — 11 clauses — pinned in `Feijoa/Audit.lean`):**
   Connect raw `.fj` source files (universally over `liftBool : Bool`) directly to `SurfaceModuleGraphValid`/`ParsesSurfaceCharSource`/`SurfaceModsMatch`, `SigWf`, `out.entryDecl ∈ out.report.decls`, `parseQualifiedEntry entry = some (out.entryDecl.mod, out.entryDecl.source.name)`, `out.report.sig.lookup out.entryDecl.declId = some out.entryDecl.core`, `ExtRel` for `out.entryDecl` and `out.prog.ir`, `allowErasedAssumptions = false → out.entryDecl.assumptions = []`, `out.hasErasedInputPreconds = false → ApplyNoPrecond` unconditional input validity, and `out.leanSource = emitLeanModuleWith { entry, assumptions := out.assumptions, hasErasedInputPreconds := out.hasErasedInputPreconds } verify out.prog`.
5. **End-to-end semantic extraction bridge (`Feijoa/Bridge.lean`, verified in `M9.4`):**
   Pinned in `Feijoa/Audit.lean` as a top-level DAG leaf strictly above `Model` and `CLI` (`CLI`/`LSP` never import `Bridge`/`Model`), composing `extractWith_sound` / `checkSurfaceCharModules_sound` / `CLI.extractSurfaceFromFiles_sound` with `Feijoa.Model.adequacy_obs_eq` and `evalObs_det`:
   - `Feijoa.Bridge.extractWith_semantic_adequacy` (`[propext, Quot.sound]`)
   - `Feijoa.Bridge.extractSurfaceCharModules_semantic_adequacy` (`[propext, Quot.sound]`)
   - `Feijoa.Bridge.extractSurfaceFromFiles_semantic_adequacy` (allowlisted `String` CLI boundary)
   Together these prove that for any assumption-free well-formed program and any observable `DataTy` input tuple `xs_host` / `xs_src`, the extracted `CoreIR` host value is the **unique** canonical operational normal form (`Feijoa.Model.EvalObs`) of `applyArgs (.const entry []) xs_src` under `Feijoa.Model`'s small-step semantics.

Notice two essential properties of `extract_sound`:
- **No partial-correctness loophole:** Both source evaluation and target evaluation must terminate. Because `CoreIR.eval` is total by structural recursion, target termination holds unconditionally; on the source side, the soundness theorems say that the source term equals a canonical value, and for a source without assumptions `extractWith_semantic_adequacy` says that evaluation, as the model defines it, reaches that value.
- **Transferring source theorems to extracted code:** If an author also proved an assumption-free Feijoa theorem `p : ∀ x : A, Spec x (f x)` and `Spec` respects `Rep A` / `Rep B` (via `Feijoa.Model` adequacy), `extractWith_semantic_adequacy` transfers `Spec` directly to `CoreIR.eval ir x_host` (and, subject to the Stage 3 emitter/runtime TCB above, to the compiled Lean `exported` binary).

### Completed trust-boundary tightenings (Phase 11.1 & #151)

- **Stage 3 standalone prelude deduplication (`Phase 11.1`):** Extracted zero-import [`Feijoa/Extract/Runtime.lean`](../../Feijoa/Extract/Runtime.lean) imported by `CoreIR.lean` and `Codec.lean`, and embedded it verbatim in `EmitLean/Defs.lean` via `include_str "../Runtime.lean"` (eliminating the ~180-line manual prelude copy). Evaluated `--verify-replay` and kept `--verify` (`exported_matches_ir`, an `Eq.refl` the kernel checks) as the practical kernel check on printed expressions.
- **Typed `EnvNames Γ` binder scoping & linear difference-list emission (`#151`):** `EmitLean/{Defs,Sound}.lean` indexes local variable environments over `Γ : List IRTy` (`EnvNames Γ`, eliminating the untyped `"_unbound"` fallback and statically checking multi-binder context order across `natFold`, `listCase`, and `listFold`), proves constructive binder freshness and non-shadowing (`lookupVarName_ne_fresh_ge`, `lookupVarName_idx_injective`, `emitIRExpr_allSubenvsFresh`), and emits `exported` and `exportedIR` in linear time via proved difference-list accumulators (`emitIRExpr_eq_spec`, `emitIRExprAST_eq_spec`).

### Alternative fallback backend (source-evaluator packaging)

If a future workload genuinely requires **dynamic (runtime-input-dependent) cubical transport or `Glue`**, Feijoa can optionally package the verified `Feijoa.Kernel` evaluator as an interpreter backend for that entry point—paying runtime interpretation cost while preserving the exact same `Rep A` / `Rep B` contract. In v1, static residualization + `CoreIR` is the primary backend, and live unresidualized cubical operations are diagnosed clearly at export time.
